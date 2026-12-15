import EyeCapacity
import Shapes
import RimBound
open Go13
namespace GoMap
noncomputable section
open scoped Classical
variable {b : Colour}

theorem incidence_sum (b : Colour) :
    (∑ c : Club b, (used c).card) = ∑ r : Zone b, (users r).card := by
  simp only [used,users,Finset.card_filter]
  rw [Finset.sum_comm]

theorem pay_once (b : Colour) :
    3 * (∑ c : Club b, (used c).card) ≤ 4 * (usedZones b).card + sharedExtra b := by
  rw [incidence_sum]
  unfold usedZones sharedExtra
  rw [Finset.card_filter,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  split
  · omega
  · rename_i h
    have t : (users r).card = 0 := by
      by_contra n
      exact h (Finset.card_ne_zero.mp n)
    omega

theorem demand (hp : Perfect b) (bonus : Club b → ℤ) :
    total (groups bonus) Go13.Group.need ≤ ((∑ c : Club b, (used c).card : ℕ) : ℤ) := by
  rw [groups_total,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro c _
  have := enough hp c
  change max 0 (2 - (eyeCount c : ℤ)) ≤ _
  omega

theorem eye_budget (hp : Perfect b) [DecidablePred b] (d : Distribution b) :
    3*total (statistics b d).gs Go13.Group.need ≤
      2*(statistics b d).V + sharedExtra b := by
  have := demand hp (allowance (b := b))
  have := capacity hp
  have := pay_once b
  simp only [Stats.V,statistics]
  omega

/-- Shared-eye reservations are fixed by the board. Only the allocation of marks remains. -/
structure MarkPlan where
  patterns : List ℕ
  atRim : ℕ
  cross : ℕ
  inside : ℕ
  edge : ℕ

def allocate (b : Colour) (d : MarkPlan) : Distribution b where
  patterns := d.patterns
  sharedRim := (rimDues b).card
  eyeH := (coreDues b).card
  eyeX := 3 * (thirdDues b).card
  atRim := d.atRim
  cross := d.cross
  inside := d.inside
  edge := d.edge

structure Charges (b : Colour) [DecidablePred b] (d : MarkPlan) : Prop where
  parts : total (groups (allowance (b := b))) Go13.Group.mark =
    (d.atRim : ℤ) + d.cross + d.inside + d.edge + d.patterns.length
  boundary : (d.atRim : ℤ) ≤ (statistics b (allocate b d)).p + total (groups (allowance (b := b))) Go13.Group.bonus
  diagonals : d.cross + 3*(thirdDues b).card ≤ 2*crosses (paint b)
  internal : (d.inside : ℤ) + starCost b ≤
    2*((statistics b (allocate b d)).H-(coreDues b).card+Zlocal b)
  edges : (d.edge : ℤ) ≤ 2*((rim b : ℤ) - ((changes b / 2 : ℕ) : ℤ))
  locations : Locations b d.patterns

theorem assigned [DecidablePred b] {d : MarkPlan} (hp : Perfect b)
    (h : Charges b d) : (statistics b (allocate b d)).Allocation := by
  refine ⟨?_,h.parts,?_,h.boundary,?_,?_,h.edges,?_,?_⟩
  · exact all_shapes b
  · have u := eye_budget hp (allocate b d)
    rw [shared_cost] at u
    change _ ≤ 2*(statistics b (allocate b d)).V + 2*((rimDues b).card : ℤ) + 2*(coreDues b).card + ((3*(thirdDues b).card : ℕ) : ℤ)
    omega
  · change (d.cross : ℤ) + ((3*(thirdDues b).card : ℕ) : ℤ) ≤ 2*(crosses (paint b) : ℤ)
    have := h.diagonals
    omega
  · change (d.inside : ℤ) + starCost b ≤ 2*((statistics b (allocate b d)).H - (coreDues b).card + Zlocal b - 0)
    rw [sub_zero]
    exact h.internal
  · exact Int.ofNat_le.mpr (show (rimDues b).card ≤ longRim b by have := open_card b; omega)
  · intro k
    have hk : 0 < (d.patterns.length : ℤ) := k
    have := open_pos h.locations (by omega)
    have := open_card b
    change ((rimDues b).card : ℤ) < longRim b
    omega
end
end GoMap