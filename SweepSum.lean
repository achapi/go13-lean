import WireMerge
import Routing
open Go13
namespace GoMap.Sweep
noncomputable section
open scoped Classical

def bornAt (b : Colour) (x : Pt) := Finset.univ.filter (fun d => birth b (rank d) x)
def joined (b : Colour) (x : Pt) := Finset.univ.filter (fun d => merge b (rank d) x)
def budget (b : Colour) (x : Pt) : ℤ :=
  (if b x then 0 else 3) - ((nbr b x).card : ℤ) + (if eligible b x then 1 else 0) -
    (bornAt b x).card + (joined b x).card + (if isEye b x then 1 else 0)

theorem four_ranks (b : Colour) :
    4*regions b + (∑ x, (joined b x).card) ≤ ∑ x, (bornAt b x).card := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun d _ => sweep b (rank d) (rank_inj d))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Dir,Fintype.card_fin,smul_eq_mul] at h
  have eq (pred : Dir → Pt → Prop) :
      (∑ d, (Finset.univ.filter (pred d)).card) =
      ∑ x, (Finset.univ.filter (fun d => pred d x)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  unfold merges births at h
  rw [eq (fun d => merge b (rank d)),eq (fun d => birth b (rank d))] at h
  exact h

theorem budget_sum (b : Colour) [DecidablePred b] :
    (∑ x, budget b x) + ((regions b : ℤ) - num (isEye b)) ≤
      Qlocal b + Zlocal b + rim (eligible b) := by
  have base (P : Colour) : (∑ x, if P x then (0 : ℤ) else 3) = 3*(169 - (num P : ℤ)) := by
    have piece (x) : (if P x then (0 : ℤ) else 3) =
        3 - 3*((if P x then 1 else 0 : ℕ) : ℤ) := by split <;> simp
    simp only [piece,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Pt,
      Fintype.card_fin,←Finset.mul_sum,←Nat.cast_sum]
    have t : (169 : ℕ) • (3 : ℤ) = 507 := by decide
    have k : (∑ x, if P x then 1 else 0) = num P := by
      unfold num; apply Finset.sum_congr rfl; intro x _; split <;> simp_all
    rw [k]; omega
  have tally (P : Colour) : (∑ x, if P x then (1 : ℤ) else 0) = num P := by
    unfold num
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have h := four_ranks b
  have g := block_formula b
  have := num_eq b
  simp only [budget,Finset.sum_add_distrib,Finset.sum_sub_distrib,base,
    ←Nat.cast_sum,degree_sum,tally]
  omega
end
end GoMap.Sweep
