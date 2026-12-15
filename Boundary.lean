import Balance
open FourColor Go13
namespace GoMap
set_option maxRecDepth 1200
def ports (v : Corner) := if (fan v).card = 3 then (stencil v).erase 169 else ∅
def rimW (v : Corner) (n : ℕ) := if (fan v).card = 3 then 2*n else 0
def endCount (v : Corner) (c : Cell → Bool) := ∑ i ∈ ports v, if c i then 0 else 1
def rule (v : Corner) (c : Cell → Bool) := decide
  (rimW v (tally c true v) + turn (fan v).card (tally c true v) (tally c false v) +
     endCount v c = (ports v).card)
theorem table_rim : ∀ v : Corner, ((stencil v).powerset.filter
    (fun t => rule v (fun i => decide (i ∈ t)) ≠ true)) = ∅ := by native_decide
def portTable := Array.ofFn ports
def lookup (v : Corner) := portTable[v.val]'(by simp [portTable])
theorem lookup_eq (v : Corner) : lookup v = ports v := by simp [lookup,portTable]
theorem multiplicity : ∀ p : Pt, (∑ v, if incl p ∈ ports v then 1 else 0) =
    2 * yes (rimBit p) := by
  have t : ∀ p : Pt, (∑ v, if incl p ∈ lookup v then 1 else 0) =
      2 * yes (rimBit p) := by native_decide
  simpa only [lookup_eq] using t
theorem noExterior (v) : (169 : Cell) ∉ ports v := by unfold ports; split <;> simp

set_option linter.constructorNameAsVariable false in
theorem law_rim (v : Corner) (c : Cell → Bool) : rule v c = true := by
  let t := (stencil v).filter (fun i => c i = true)
  have ht : t ∈ (stencil v).powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have good : rule v (fun i => decide (i ∈ t)) = true := by
    by_contra h
    have k : t ∈ (stencil v).powerset.filter (fun s => rule v (fun i => decide (i ∈ s)) ≠ true) :=
      Finset.mem_filter.mpr ⟨ht,h⟩
    rw [table_rim] at k
    exact Finset.notMem_empty _ k
  have eq (i) (hi : i ∈ stencil v) : decide (i ∈ t) = c i := by simp [t,hi]
  have same (a : Bool) : tally (fun i => decide (i ∈ t)) a v = tally c a v := by
    unfold tally
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro d hd
    have h₁ : cell d ∈ stencil v := Finset.mem_image_of_mem cell hd
    have h₂ := reverse_in d
    rw [(Finset.mem_filter.mp hd).2] at h₂
    simp only [pair,eq _ h₁,eq _ h₂]
  have ends_eq : endCount v (fun i => decide (i ∈ t)) = endCount v c := by
    apply Finset.sum_congr rfl
    intro i hi
    have mem : i ∈ stencil v := by
      unfold ports at hi
      split at hi
      · exact (Finset.mem_erase.mp hi).2
      · exact (Finset.notMem_empty _ hi).elim
    simp only [eq i mem]
  simpa only [rule,same,ends_eq] using good

noncomputable section
open scoped Classical
theorem endpoints (b : Colour) : (∑ v, endCount v (color b)) = 2 * rim b := by
  have decomp (v) : endCount v (color b) =
      ∑ i : Cell, if i ∈ ports v then (if color b i then 0 else 1) else 0 := by
    rw [Finset.sum_ite_mem,Finset.univ_inter]; rfl
  simp only [decomp]
  rw [Finset.sum_comm,Fin.sum_univ_castSucc]
  have ext (v) : Fin.last 169 ∉ ports v := noExterior v
  simp only [ext,ite_false,Finset.sum_const_zero,add_zero]
  unfold rim
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have h : color b p.castSucc = true ↔ ¬b p := color_in b p
  by_cases k : b p
  · simp only [h,k,not_true_eq_false,ite_false,ite_true]; exact multiplicity p
  · simp [h,k]

theorem rim_balance (b : Colour) :
    (∑ v, rimW v (w b v)) + changes b + 2 * rim b = ∑ v, (ports v).card := by
  rw [←endpoints]
  unfold changes
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => of_decide_eq_true (law_rim v (color b)))

theorem painted_changes (b : Colour) :
    changes (paint b) + 2 * rim (isEye b) = changes b := by
  have eq (v) : w (paint b) v = w b v := by
    unfold w tally
    simp only [pair_keep,unchanged]
  have u := rim_balance (paint b)
  have t := rim_balance b
  have r : rim (paint b) = rim b + rim (isEye b) := additive b (fun p => yes (rimBit p))
  simp only [eq] at u
  omega
end
end GoMap
