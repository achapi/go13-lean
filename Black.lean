import Board
namespace Go13

/-- The frontier and the condition used by the small-component CNF gates. -/
def border (c : Colour) : Colour :=
  fun y => ¬ c y ∧ ∃ z, c z ∧ adj z y
def gate (b c : Colour) (q : Pt) : Prop :=
  border c q ∧ ∀ z, Path (border c) q z → ∀ y, adj z y → ¬c y → ¬border c y → b y

variable {b : Colour} {p : Pt}
theorem boundary_eq :
    Filled b (fun _ => False) p = border (Path b p) := by
  funext y
  apply propext
  constructor
  · rintro (a|⟨h,_,e⟩)
    · contradiction
    · exact ⟨fun t => h t.last,e⟩
  · rintro ⟨h,x,r,d⟩
    exact Or.inr ⟨fun a => h (.step r d a),id,x,r,d⟩

theorem gate_iff (q : Pt) :
    Dead (border (Path b p)) b q ↔ gate b (Path b p) q := by
  constructor
  · rintro ⟨start,dead⟩
    refine ⟨start,?_⟩
    intro z r y e _ outside
    exact Classical.byContradiction fun h => dead ⟨y,outside,h,z,r,e⟩
  · rintro ⟨start,closed⟩
    refine ⟨start,?_⟩
    rintro ⟨y,nf,nb,z,r,e⟩
    exact nb (closed z r y e (fun h => nb h.last) nf)

/-- For any maximal black component, deleting one frontier component
still leaves a component with the closed-boundary gate set. -/
theorem black_clause (perfect : Perfect b) (hp : b p) (drop : Pt) :
    ∃ z, gate b (Path b p) z ∧ ¬ Path (border (Path b p)) drop z := by
  have safe := perfect.1 p hp
  unfold Safe at safe
  rw [boundary_eq] at safe
  obtain ⟨x,y,a,c,n⟩ := safe
  by_cases h : Path (border (Path b p)) drop x
  · exact ⟨y,(gate_iff _).mp c,fun t => n (h.rev.extend t)⟩
  · exact ⟨x,(gate_iff _).mp a,h⟩
end Go13