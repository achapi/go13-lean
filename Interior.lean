import Demand
open Go13
namespace GoMap.Sweep
noncomputable section
open scoped Classical
variable {b : Colour}
def Border (b : Colour) := ∀ z, boundary z → nbr b z = around z →
  0 < (demands b z).card → 2 ≤ (joined b z).card

theorem local_pay (border : Border b) (z : Pt) :
    ((demands b z).card : ℤ) + charge b z ≤ 2 * net b z := by
  have h := demand_le_joined b z
  have j := demand_le_marks b z
  unfold charge
  by_cases k : b z
  · have zero : (demands b z) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun _ m => (Finset.mem_filter.mp m).2.1.1.1 k
    simp [zero,stone_score k,turns,k]
  rw [base_score k]
  obtain ⟨lo,neg⟩ := base_table _ _ (Finset.mem_powerset.mpr (nbr_sub b z))
  have bad : excessAt z (nbr b z) < 0 → ¬eligible b z →
      (if boundary z then 1 else 2) ≤ (joined b z).card :=
    fun l => cut_split k (neg l)
  split
  · next t =>
      obtain ⟨nb,p,turn,w⟩ := t
      obtain ⟨d,hd⟩ := dir_exists _ _ turn.2.2.1
      have pos : 0 < (joined b z).card := Finset.card_pos.mpr
        ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,wired_merge turn w hd⟩⟩
      rw [ite_eq_right nb] at bad
      split <;> by_cases x : excessAt z (nbr b z) < 0 <;> first | omega | have := bad x (by assumption); omega
  · by_cases x : excessAt z (nbr b z) < 0
    · split
      · omega
      · next no =>
          have cut := bad x no
          split at cut
          · next bd =>
              by_cases pos : 0 < (demands b z).card
              · have := border z bd (neg x) pos
                omega
              · omega
          · omega
    · split <;> omega

theorem interior_of_border [DecidablePred b] (border : Border b) :
    ((insideMarks b).card : ℤ) + starCost b ≤ interiorBudget b := by
  refine le_trans ?_ (net_bound b)
  rw [star_sum,Finset.mul_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => local_pay border x)
  rw [Finset.sum_add_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
  have := total_demands b
  omega
end
end GoMap.Sweep
