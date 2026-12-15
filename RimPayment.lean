import RimGrant
import Routing
open Go13
namespace GoMap
noncomputable section
open scoped Classical

theorem claims_per_eye (b : Colour) (x : Pt) :
    (rimClaims b x).card ≤ (if isEye b x then yes (rimBit x) else 0) +
      (if isEye b x then yes (tipBit x) else 0) + (grantsAt b x).card := by
  by_cases h : isEye b x ∧ boundary x
  · have sub : rimClaims b x ⊆ (around x).filter boundary := by
      rw [rimClaims,ite_eq_left h]
      intro y m
      obtain ⟨a,e,_⟩ := Finset.mem_filter.mp m
      exact Finset.mem_filter.mpr ⟨a,e⟩
    have bound := Finset.card_le_card sub
    rw [rim_neighbors x h.2] at bound
    have bit : yes (rimBit x) = 1 := by
      change (if decide (boundary x) then 1 else 0) = 1
      simp [h.2]
    rw [ite_eq_left h.1,ite_eq_left h.1,bit]
    by_cases tip : x ∈ tips
    · rw [show yes (tipBit x) = 1 by simp [yes,tipBit,tip]]
      omega
    · have := pay_middle h.1 h.2 tip
      omega
  · rw [rimClaims,ite_eq_right h,Finset.card_empty]
    omega

theorem grants_total (b : Colour) :
    (∑ x, (grantsAt b x).card) = ∑ c : Club b, issued c := by
  unfold grantsAt issued
  simp only [Finset.card_filter]
  rw [Finset.sum_comm,Finset.sum_comm (γ := Club b)]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : b p
  · simp only [hp,true_and,←Finset.sum_mul,credit_sum hp,one_mul]
    rw [←Finset.card_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  · simp [hp,credit]

theorem pay_rim (b : Colour) : ((rimMarks b).card : ℤ) ≤ rimBudget b := by
  have a := (rim_total_claims b).trans (Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => claims_per_eye b x))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,grants_total] at a
  change (rimMarks b).card ≤ rim (isEye b) + tipsCount (isEye b) + ∑ c : Club b, issued c at a
  have u := Finset.sum_le_sum (s := Finset.univ) (fun c (_ : c ∈ (Finset.univ : Finset (Club b))) =>
    covered_grants c)
  rw [←Nat.cast_sum] at u
  rw [rimBudget,groups_total]
  have bonus (f : Club b → ℤ) (c : Club b) : (groupAt f c).bonus = f c := rfl
  simp only [bonus]
  omega
end
end GoMap
