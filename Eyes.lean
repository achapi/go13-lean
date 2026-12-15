import White
import Black
namespace Go13

/-- The entire empty region containing q is a liberty of the component at p. -/
def Eye (b : Colour) (p q : Pt) :=
  ¬ b q ∧ ∀ z, region b q z → border (Path b p) z

variable {b : Colour} {p q : Pt}

theorem frontier_empty {x} (f : border (Path b p) x) : ¬ b x := by
  obtain ⟨n,y,t,e⟩ := f
  exact fun blk => n (.step t e blk)

theorem dead_eye (h : Dead (border (Path b p)) b q) :
    Eye b p q ∧ ∀ z, region b q z → Path (border (Path b p)) q z := by
  have path (z) (t : region b q z) : Path (border (Path b p)) q z := by
    induction t with
    | start => exact .start h.1
    | @step x y _ e ny ih =>
      apply Path.step ih e
      exact Classical.byContradiction fun f => h.2 ⟨y,f,ny,x,ih,e⟩
  exact ⟨⟨frontier_empty h.1,fun z t => (path z t).last⟩,path⟩

theorem eye_dead (h : Eye b p q) : Dead (border (Path b p)) b q := by
  refine ⟨h.2 q (.start h.1),?_⟩
  rintro ⟨y,nf,ny,x,t,d⟩
  have r : region b q x := t.lift (fun _ a => frontier_empty a)
  exact nf (h.2 _ (.step r d ny))

theorem safety_iff_eyes :
    Safe b (fun _ => False) p ↔ ∃ x y, Eye b p x ∧ Eye b p y ∧ ¬region b x y := by
  unfold Safe
  rw [boundary_eq]
  constructor
  · rintro ⟨x,y,a,d,sep⟩
    exact ⟨x,y,(dead_eye a).1,(dead_eye d).1,fun h => sep ((dead_eye a).2 _ h)⟩
  · rintro ⟨x,y,a,d,sep⟩
    exact ⟨x,y,eye_dead a,eye_dead d,fun h => sep (h.lift (fun _ f => frontier_empty f))⟩

theorem single_stone (alone : ∀ z, adj p z → ¬b z)
    (h : Eye b p q) : adj p q ∧ (¬b q ∧ ∀ z, adj q z → b z) := by
  have one : ∀ z, Path b p z → z = p := by
    intro z r
    induction r with
    | start => rfl
    | step _ e s ih => exact (alone _ (ih ▸ e) s).elim
  have all : ∀ z, region b q z → adj p z := by
    intro z r
    obtain ⟨u,k,e⟩ := (h.2 _ r).2
    exact one u k ▸ e
  have pq := all q (.start h.1)
  refine ⟨pq,h.1,?_⟩
  intro z e
  apply Classical.byContradiction
  intro n
  have pz := all z (.step (.start h.1) e n)
  have bip : ∀ i j, adj i j → parity i ≠ parity j ∧ parity i < 2 ∧ parity j < 2 := by
    native_decide
  have := bip p q pq
  have := bip p z pz
  have := bip q z e
  omega
end Go13