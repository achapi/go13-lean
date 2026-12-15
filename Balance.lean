import BoardEuler
open FourColor Go13
namespace GoMap
set_option maxRecDepth 600
def yes (p : Bool) : ℕ := if p then 1 else 0
def valid (d : Dart) : Bool := cell d != 169 && cell (gmedge d) != 169
def ends (b : Cell → Bool) (d : Dart) := if b (cell d) then 0 else yes (valid d)
def rimBit (p : Pt) : Bool := decide (p.val / 13 = 0 ∨ p.val / 13 = 12 ∨
  p.val % 13 = 0 ∨ p.val % 13 = 12)
def tips : Finset Pt := [0,12,156,168].toFinset
def tipBit (p : Pt) : Bool := decide (p ∈ tips)
def valency (x : Cell) := ∑ d : Dart with cell d = x, yes (valid d)
theorem directions : ∀ p : Pt, valency (incl p) + yes (rimBit p) + yes (tipBit p) = 4 := by
  native_decide
theorem exterior : valency 169 = 0 := by native_decide
theorem directed : (∑ d : Dart, yes (valid d)) = 624 := by native_decide

theorem count_pair (c : Cell → Bool) (a : Bool) :
    (∑ v, tally c a v) = ∑ d, yes (pair c a d) := by
  simpa only [tally,Finset.card_filter,fan,yes] using
    Finset.sum_fiberwise Finset.univ corner (fun d => yes (pair c a d))

theorem pair_identity (c : Cell → Bool) (d : Dart) :
    yes (pair c true d) + ends c d + ends c (gmedge d) =
      yes (valid d) + yes (pair c false d) := by
  have e : gmedge (gmedge d) = d := plain.edge_edge d
  unfold ends pair valid
  rw [e]
  cases c (cell d) <;> cases c (cell (gmedge d)) <;>
    cases (cell d != 169) <;> cases (cell (gmedge d) != 169) <;> decide

noncomputable section
open scoped Classical
def num (b : Colour) := ∑ p, if b p then 1 else 0
def rim (b : Colour) := ∑ p, if b p then yes (rimBit p) else 0
def tipsCount (b : Colour) := ∑ p, if b p then yes (tipBit p) else 0
theorem num_eq (b : Colour) [DecidablePred b] : num b = Count b := by
  rw [← stones,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  unfold num
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

theorem tips_eq (b : Colour) : tipsCount b = corners b := by
  have h : ([0,12,156,168] : List Pt).Nodup := by decide
  unfold corners sumIf
  rw [←List.toFinset_card_of_nodup (h.filter _),List.toFinset_filter,Finset.card_filter]
  change _ = ∑ i ∈ tips, if decide (b i) = true then 1 else 0
  have e := Finset.sum_ite_mem Finset.univ tips (fun i => if b i then (1 : ℕ) else 0)
  rw [Finset.univ_inter] at e
  simp only [decide_eq_true_eq]
  rw [← e]
  unfold tipsCount
  apply Finset.sum_congr rfl
  intro i _
  by_cases x : b i <;> simp [x,yes,tipBit]

theorem color_in (b : Colour) (p : Pt) : color b (incl p) = true ↔ ¬ b p := by
  rw [color,decide_eq_true_iff]
  constructor
  · rintro ⟨q,h,k⟩
    have eq : q = p := Fin.ext h
    rwa [←eq]
  · exact fun h => ⟨p,rfl,h⟩

theorem ends_sum (b : Colour) :
    (∑ d, ends (color b) d) + rim b + tipsCount b = 4 * num b := by
  have piece (i : Cell) :
      (∑ d : Dart with cell d = i, ends (color b) d) =
        if color b i then 0 else valency i := by
    unfold valency
    split <;> rename_i h
    · apply Finset.sum_eq_zero
      intro d hd
      simp [ends,(Finset.mem_filter.mp hd).2,h]
    · apply Finset.sum_congr rfl
      intro d hd
      simp [ends,(Finset.mem_filter.mp hd).2,h]
  rw [←Finset.sum_fiberwise Finset.univ cell (ends (color b))]
  simp only [piece]
  rw [Fin.sum_univ_castSucc]
  have E : valency (Fin.last 169) = 0 := exterior
  simp only [E,ite_self,add_zero]
  unfold rim tipsCount num
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have h : color b p.castSucc = true ↔ ¬b p := color_in b p
  by_cases k : b p
  · simp only [h,k,not_true_eq_false,ite_false,ite_true,mul_one]
    exact directions p
  · simp [h,k]

theorem edge_balance (b : Colour) :
    (selection b).active.card + 8 * num b =
    624 + doubleEdges b + 2 * (rim b + tipsCount b) := by
  have s := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun d _ => pair_identity (color b) d)
  have rev : (∑ d, ends (color b) (gmedge d)) = ∑ d, ends (color b) d :=
    Equiv.sum_comp G.edge (ends (color b))
  simp only [Finset.sum_add_distrib,rev,directed] at s
  rw [whites]
  unfold w doubleEdges z
  rw [count_pair,count_pair]
  have t := ends_sum b
  omega

theorem additive (b : Colour) (f : Pt → ℕ) :
    (∑ p, if paint b p then f p else 0) = (∑ p, if b p then f p else 0) +
      ∑ p, if isEye b p then f p else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : b p
  · have k : ¬isEye b p := fun e => e.1 h
    simp [paint,h,k]
  · simp [paint,h]

theorem painted_edges (b : Colour) :
    doubleEdges (paint b) + 2 * (rim (isEye b) + tipsCount (isEye b)) =
      doubleEdges b + 8 * num (isEye b) := by
  have h := edge_balance (paint b)
  have t := edge_balance b
  rw [unchanged] at h
  have n : num (paint b) = num b + num (isEye b) := additive b (fun _ => 1)
  have r : rim (paint b) = rim b + rim (isEye b) := additive b (fun p => yes (rimBit p))
  have c : tipsCount (paint b) = tipsCount b + tipsCount (isEye b) :=
    additive b (fun p => yes (tipBit p))
  omega
end
end GoMap