import EyeBudget
import EdgePay
open Go13
namespace GoMap
noncomputable section
open scoped Classical

def routing (b : Colour) (xs : List ℕ) : MarkPlan :=
  ⟨xs,(rimMarks b).card,(xMarks b).card,(insideMarks b).card,(edgeMarks b).card⟩

def rimBudget (b : Colour) : ℤ :=
  (rim (isEye b) : ℤ) + tipsCount (isEye b) +
    total (groups (allowance (b := b))) Go13.Group.bonus

def interiorBudget (b : Colour) : ℤ :=
  2*(Qlocal b + rim (eligible b) - (48 - (rim b : ℤ) - 2*((changes b/2 : ℕ) : ℤ) +
    ((longRim b : ℤ) + rim (isEye b))) - (coreDues b).card + Zlocal b)

/-- Two remaining geometric estimates for fixed sets, without any choices of allocations. -/
structure Remaining (b : Colour) : Prop where
  rim : ((rimMarks b).card : ℤ) ≤ rimBudget b
  interior : ((insideMarks b).card : ℤ) + starCost b ≤ interiorBudget b

theorem routing_correct {b : Colour} [DecidablePred b] (g : Remaining b) :
    ∃ d : MarkPlan, Charges b d := by
  obtain ⟨xs,loc,size⟩ := choose_patterns b
  refine ⟨routing b xs,?_,g.rim,cross_budget b,?_,edge_cost b,loc⟩
  · change _ = ((rimMarks b).card : ℤ) + (xMarks b).card + (insideMarks b).card +
      (edgeMarks b).card + xs.length
    rw [size]
    exact partition_marks b
  · have h := g.interior
    unfold interiorBudget at h
    change ((insideMarks b).card : ℤ) + starCost b ≤ 2*(Qlocal b + 0 + rim (eligible b) -
      (48 - (rim b : ℤ) - 2*((changes b/2 : ℕ) : ℤ) +
      ((longRim b : ℤ) + rim (isEye b))) - (coreDues b).card + Zlocal b)
    rw [add_zero]
    exact h
end
end GoMap
