import Double
open Go13
namespace GoMap
noncomputable section
open scoped Classical

theorem actual_shape {b : Colour} (c : Club b) : (groupAt allowance c).Shape := by
  obtain ⟨lo,hi⟩ := touch_bounds c
  have seats := seat_bound c
  have angles := triple_bound c
  have no := no_double c
  have small : eyeCount c ≤ 2 → contactCount c ≤ 3 → doubleCount c ≤ 1 :=
    fun v u => (double_small c v u).1
  simp only [groupAt,Go13.Group.Shape]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · intro hv
    specialize no (by omega)
    omega
  · intro hv
    refine ⟨?_,?_,by omega,by omega⟩
    · intro hu
      specialize small (by omega) (by omega)
      omega
    · intro hu
      refine ⟨by omega,?_⟩
      intro hl
      specialize small (by omega) (by omega)
      omega
  · unfold allowance
    split_ifs <;> omega

theorem all_shapes (b : Colour) : ∀ g ∈ groups (allowance (b := b)), g.Shape := by
  intro g m
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
  exact actual_shape c
end
end GoMap
