import Separation
open Go13
namespace GoMap
noncomputable section
open scoped Classical
open GoMap.Lattice
variable {b : Colour} {r : Zone b} {v x y : Pt} {c d : Club b}

def InZone (r : Zone b) (x : Pt) := ∃ n : ¬b x, zone n = r
def InClub (c : Club b) (x : Pt) := ∃ h : b x, owner h = c
def bordering (c : Club b) (x : Pt) := ∃ z, adj x z ∧ InClub c z

theorem InZone.empty (h : InZone r x) : ¬b x := h.choose
theorem InClub.black (h : InClub c x) : b x := h.choose
theorem InClub.same (h : InClub c x) (k : InClub d x) : c = d :=
  h.choose_spec.symm.trans k.choose_spec
theorem InZone.reach (h : InZone r x) (k : InZone r y) : Go13.region b x y :=
  (zone_eq h.empty k.empty).mp (h.choose_spec.trans k.choose_spec.symm)
theorem InZone.step (h : InZone r x) (e : adj x y) (n : ¬b y) : InZone r y :=
  ⟨n,((zone_eq n h.empty).mpr (.step (.start n) (flipAdj e) h.empty)).trans h.choose_spec⟩
theorem user_touches (m : c ∈ users r) (h : InZone r x) : bordering c x := by
  obtain ⟨_,_,p,z,hp,eye,o,eq,_⟩ := Finset.mem_filter.mp m
  obtain ⟨w,path,a⟩ := (eye.2 x (InZone.reach ⟨eye.1,eq⟩ h)).2
  exact ⟨w,flipAdj a,path.last,((owner_eq hp path.last).mpr path).symm.trans o⟩

theorem InClub.connect (h : InClub c x) (k : InClub c y) : Path (InClub c) x y := by
  have path := (owner_eq h.black k.black).mp (h.choose_spec.trans k.choose_spec.symm)
  clear k
  induction path with
  | start => exact .start h
  | step p e hy ih =>
    have hx := ih.last
    exact .step ih e ⟨hy,((owner_eq p.last hy).mpr (.step (.start p.last) e hy)).symm.trans
      hx.choose_spec⟩

theorem reach_black (m : c ∈ users r) (h : InZone r x) (k : InClub c y) :
    Path (fun z => z = x ∨ InClub c z) x y := by
  obtain ⟨a,e,own⟩ := user_touches m h
  exact (Path.step (.start (.inl rfl)) e (.inr own)).extend
    ((own.connect k).lift (fun _ t => .inr t))

theorem bent_cross {a d' : Pt} (vx : adj v x) (vy : adj v y) (va : adj v a) (vd : adj v d')
    (hx : horiz v x) (hy : ¬horiz v y) (ha : horiz v a) (hd : ¬horiz v d')
    (center : InZone r v) (ex : InZone r x) (ey : InZone r y)
    (mc : c ∈ users r) (md : d ∈ users r) (ne : c ≠ d)
    (ca : InClub c a) (dd : InClub d d') : False := by
  have xy : x ≠ y := fun k => hy (k ▸ hx)
  have xa : x ≠ a := fun k => ex.empty (k.symm ▸ ca.black)
  have yd : y ≠ d' := fun k => ey.empty (k.symm ▸ dd.black)
  apply no_cross vx va vy vd hx ha hy hd xa yd (reach_black mc ex ca) (reach_black md ey dd)
  · rintro (e|k)
    · subst x; unfold adj at vx; omega
    · exact center.empty k.black
  · rintro (e|k)
    · subst y; unfold adj at vy; omega
    · exact center.empty k.black
  · rintro z (rfl|h) (e|k)
    · exact xy e.symm
    · exact ey.empty k.black
    · exact ex.empty (e ▸ h.black)
    · exact ne (k.same h)

local instance short (s : Finset Pt) (P : Pt → Prop) [DecidablePred P] :
    Decidable (∀ x ∈ s, P x) := Finset.decidableDforallFinset
theorem four_dirs : ∀ v, ∀ x ∈ around v, ∀ y ∈ around v, ∀ a ∈ around v, ∀ d ∈ around v,
    horiz v x → ¬horiz v y → x ≠ a → x ≠ d → y ≠ a → y ≠ d → a ≠ d →
    (horiz v a ∧ ¬horiz v d) ∨ (horiz v d ∧ ¬horiz v a) := by native_decide

theorem no_bend (share : 2 ≤ (users r).card) (center : InZone r v)
    (ex : InZone r x) (ey : InZone r y) (vx : adj v x) (vy : adj v y)
    (hx : horiz v x) (hy : ¬horiz v y) : False := by
  obtain ⟨c,mc,d,md,ne⟩ := Finset.one_lt_card.mp share
  obtain ⟨a,va,ca⟩ := user_touches mc center
  obtain ⟨w,vw,dw⟩ := user_touches md center
  have near (u) (e : adj v u) : u ∈ around v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
  have diff {i j : Pt} {k : Club b} (e : InZone r i) (h : InClub k j) : i ≠ j :=
    fun t => e.empty (t.symm ▸ h.black)
  rcases four_dirs v x (near _ vx) y (near _ vy) a (near _ va) w (near _ vw) hx hy
    (diff ex ca) (diff ex dw) (diff ey ca) (diff ey dw) (fun t => ne (ca.same (t.symm ▸ dw)))
    with ⟨ha,hw⟩|⟨hw,ha⟩
  · exact bent_cross vx vy va vw hx hy ha hw center ex ey mc md ne ca dw
  · exact bent_cross vx vy vw va hx hy hw ha center ex ey md mc ne.symm dw ca
end
end GoMap
