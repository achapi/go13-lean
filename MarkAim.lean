import LocalNet
open Go13
namespace GoMap.Sweep
open GoMap.Lattice
def focus (p x y : Pt) := point (2*(p.val%13)-x.val%13,2*(p.val/13)-y.val/13)
def eyeSide (z p u : Pt) := adj p u ∧ ¬adj z u
instance (z p u) : Decidable (eyeSide z p u) := by unfold eyeSide; infer_instance
def geomOK (p x y : Pt) :=
  let z := focus p x y
  let a := upOne z p
  let v := leftOne z p
  p ∈ diagonal z ∧ adj p a ∧ adj p v ∧ a ≠ x ∧ a ≠ y ∧ v ≠ x ∧ v ≠ y ∧
    ((a,v) ∈ X.diags ∧ X.across (a,v) = p ∧ X.vert (a,v) = z) ∧
    ∀ u : Pt, eyeSide z p u → u = x ∨ u = y
instance (p x y) : Decidable (geomOK p x y) := by unfold geomOK; infer_instance
local instance nbOnly (s : Finset Pt) (P : Pt → Prop) [DecidablePred P] :
    Decidable (∀ x ∈ s, P x) := Finset.decidableDforallFinset
theorem focus_geom : ∀ p : Pt, ¬boundary p → ∀ x ∈ around p, ∀ y ∈ around p,
    horiz p x → ¬horiz p y → geomOK p x y := by native_decide

def blocked (z p q : Pt) := q = p ∨ ∃ t : Pt, eyeSide z p t ∧ adj t q
instance (z p q) : Decidable (blocked z p q) := by unfold blocked; infer_instance
def deadEnd (z p u : Pt) (d : Dir) :=
  ∀ w ∈ around u, rank d w < rank d z → blocked z p w
instance (z p u d) : Decidable (deadEnd z p u d) := by unfold deadEnd; infer_instance

theorem mark_geometry : ∀ z, ∀ p ∈ diagonal z, ¬ boundary p → ∀ d : Dir, ahead d z p →
    upOne z p ≠ leftOne z p ∧ (deadEnd z p (upOne z p) d ∨ deadEnd z p (leftOne z p) d) := by
  native_decide
noncomputable section
open scoped Classical
variable {b : Colour} {z p x y : Pt} {d : Dir} {c : Club b}
theorem from_spot (s : Spot c p x y) (nc : ¬byCross c) (np : ¬boundary p) :
    markAt b (focus p x y) p := by
  obtain ⟨diag,a,v,ax,ay,vx,vy,⟨e,h,k⟩,eyes⟩ := focus_geom p np x
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s.px⟩) y
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s.py⟩) s.horizontal s.vertical
  have na := s.alone _ a
  have nv := s.alone _ v
  have nz : ¬ b (focus p x y) := by
    intro bz
    apply nc
    refine ⟨_,X.slot_mem.mpr ⟨e,not_or.mpr ⟨na,s.other _ a ax ay⟩,
      not_or.mpr ⟨nv,s.other _ v vx vy⟩,?_,?_⟩,?_⟩
    · rw [h]; exact s.stone.black
    · rwa [k]
    · rw [h]; exact s.stone
  refine ⟨⟨nz,s.stone.black,diag,na,nv⟩,np,?_⟩
  intro u eu ne
  rcases eyes u ⟨eu,ne⟩ with rfl|rfl
  · exact s.east
  · exact s.south

theorem mark_exists (m : c ∈ insideMarks b) :
    ∃ p z, InClub c p ∧ markAt b z p := by
  have v := (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
  obtain ⟨o,nc⟩ := Finset.mem_filter.mp v
  obtain ⟨t,nr⟩ := Finset.mem_filter.mp o
  obtain ⟨p,x,y,s⟩ := marked_spot (Finset.mem_filter.mp t).2
  exact ⟨p,_,s.stone,from_spot s nc (fun bd => nr ⟨p,s.stone,bd⟩)⟩

theorem blocked_black (m : markAt b z p) {q : Pt} (h : blocked z p q) : b q := by
  rcases h with rfl|⟨t,⟨a,k⟩,e⟩
  · exact m.1.2.1
  · exact (m.2.2 t a k).2 _ e

theorem path_leaves {s : Colour} {a u : Pt} (t : Path s a u) (ne : a ≠ u) :
    ∃ w, adj a w ∧ s w := by
  induction t with
  | start => exact (ne rfl).elim
  | @step x w p e k ih =>
    by_cases h : a = x
    · exact ⟨w,h.symm ▸ e,k⟩
    · exact ih h

theorem mark_merge (m : markAt b z p) (h : ahead d z p) : merge b (rank d) z := by
  obtain ⟨⟨nz,_,diag,na,nv⟩,np,_⟩ := m
  obtain ⟨a,c,la,lc,_⟩ := aim_test z p diag d h
  refine ⟨_,nbr_iff.mpr ⟨nz,na,a⟩,_,nbr_iff.mpr ⟨nz,nv,c⟩,la,lc,?_⟩
  intro t
  have stop {u v} (dead : deadEnd z p u d) (ne : u ≠ v)
      (path : Path (below b (rank d) (rank d z)) u v) : False := by
    obtain ⟨w,e,n,l⟩ := path_leaves path ne
    exact n (blocked_black ⟨⟨nz,by assumption,diag,na,nv⟩,np,by assumption⟩
      (dead w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩) l))
  obtain ⟨ne,l|r⟩ := mark_geometry z p diag np d h
  · exact stop l ne t
  · exact stop r ne.symm t.rev
end
end GoMap.Sweep
