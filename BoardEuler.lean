import Stencil
import Regions
open FourColor Go13 Relation
namespace GoMap
noncomputable section
set_option maxRecDepth 600

theorem pinned (b : Colour) {v : Corner} (hv : v ∈ unused b) {d : Dart} (hd : corner d = v) :
    (blackMap b).edge d = d := by
  have h := (Finset.mem_filter.mp hv).2
  have sub := Finset.card_le_card (Finset.filter_subset
    (fun d => pair (color b) true d = true) (fan v))
  have deg := degree v
  change w b v ≤ _ at sub
  have eq : w b v = (fan v).card := by omega
  have take := Finset.card_filter_eq_iff.mp (show
    ((fan v).filter (fun d => pair (color b) true d = true)).card = (fan v).card from eq)
    d (Finset.mem_filter.mpr ⟨Finset.mem_univ d,hd⟩)
  rw [pair_keep] at take
  change (G.edge * ((selection b).perm plain)⁻¹) d = d
  rw [Mask.compl]
  change (selection b).other.step d = d
  simp [Mask.step,Mask.other,take]

theorem isolated (b : Colour) {v : Corner} (hv : v ∈ unused b) {i j : Corner}
    (h : EqvGen (arc (blackMap b) corner) i j) : i = v ↔ j = v := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh
  | rel _ _ e =>
    obtain ⟨d,rfl,rfl⟩ := e
    constructor
    · intro eq; rw [pinned b hv eq,eq]
    · intro eq
      have fix := pinned b hv eq
      have inv : (blackMap b).edge ((blackMap b).edge d) = d := by
        change (G.edge * ((selection b).perm plain)⁻¹)
          ((G.edge * ((selection b).perm plain)⁻¹) d) = d
        rw [Mask.compl]
        exact (selection b).other.twice plain d
      rw [fix] at inv
      rwa [inv] at eq

theorem outer (b : Colour) : 0 ∉ unused b := by
  intro h
  have h₁ := (Finset.mem_filter.mp h).2
  have h₂ := Finset.card_le_card (Finset.filter_subset
    (fun d => pair (color b) true d = true) (fan 0))
  change w b 0 ≤ _ at h₂
  rw [degree0] at h₂
  omega

theorem count_pinned (b : Colour) :
    (unused b).card + 1 ≤ components (arc (blackMap b) corner) := by
  let S := compSetoid (arc (blackMap b) corner)
  let mk := Quotient.mk S
  let f : Option ↥(unused b) → Quotient S
    | none => mk 0
    | some v => mk v.val
  have single (v : ↥(unused b)) (j : Corner) (h : mk v.val = mk j) : j = v.val :=
    (isolated b v.property (i := v.val) (j := j) (Quotient.exact h)).mp rfl
  have ne (v : ↥(unused b)) : mk v.val ≠ mk 0 :=
    fun h => outer b ((single v 0 h).symm ▸ v.property)
  have inj : Function.Injective f := by
    rintro (_|x) (_|y) h
    · rfl
    · exact (ne y h.symm).elim
    · exact (ne x h).elim
    · exact congrArg some (Subtype.ext (single x y.val h).symm)
  have t := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := Option _),Fintype.card_option,Fintype.card_coe] at t
  exact t

/-- Count the complementary components after discarding isolated unused corners
and the component of the exterior. No identification with 8-paths is needed. -/
def surplus (b : Colour) :=
  components (arc (blackMap b) corner) - ((unused b).card + 1)

/-- Discrete Euler identity for the actual vacant regions, with singleton eyes filled.
All side incidences and boundary changes are counted in half units. -/
theorem board_euler (b : Colour) [DecidablePred b] :
    2 * regions b + 2 * Count b + 2 * blocks (paint b) =
      2 + 2 * surplus (paint b) + doubleEdges (paint b) +
      2 * crosses (paint b) + changes (paint b) := by
  have eq := splitGrid (paint b)
  have same : whiteMap (paint b) = whiteMap b := by unfold whiteMap; rw [unchanged]
  rw [same,white_count] at eq
  have local_counts := local_sum (paint b)
  have bound := count_pinned (paint b)
  unfold surplus
  omega
end
end GoMap