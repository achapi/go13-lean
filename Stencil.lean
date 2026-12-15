import Grid13
open FourColor Go13
namespace GoMap
set_option maxRecDepth 600
def fan (v : Corner) := Finset.univ.filter (fun d : Dart => corner d = v)
def stencil (v : Corner) := (fan v).image cell
def pair (c : Cell → Bool) (a : Bool) (d : Dart) : Bool :=
  cell d != 169 && cell (gmedge d) != 169 && c (cell d) == a && c (cell (gmedge d)) == a
def tally (c : Cell → Bool) (a : Bool) (v : Corner) :=
  ((fan v).filter (fun d => pair c a d = true)).card
def alt (n w b : ℕ) := if n = 4 ∧ w+b = 0 then 1 else 0
def turn (n w b : ℕ) := if n = 3 ∧ w+b = 0 then 1 else 0
def full (n : ℕ) := if n = 4 then 1 else 0
def law (n w b : ℕ) : Bool :=
  decide (w+b+2*alt n w b+turn n w b = n-2+2*full w+2*full b)
theorem reverse_in : ∀ d : Dart, cell (gmedge d) ∈ stencil (corner d) := by native_decide
theorem degree : ∀ v : Corner, (fan v).card ≤ 4 := by native_decide
theorem degree0 : (fan 0).card = 2 := by native_decide
theorem degrees : (∑ v : Corner, ((fan v).card - 2)) = 336 := by native_decide
def test (v : Corner) (t : Finset Cell) :=
  law (fan v).card (tally (fun i => decide (i ∈ t)) true v)
      (tally (fun i => decide (i ∈ t)) false v)
theorem tables : ∀ v : Corner, ((stencil v).powerset.filter (fun t => test v t ≠ true)) = ∅ := by
  native_decide
theorem local_table : ∀ v : Corner, ∀ t ∈ (stencil v).powerset,
    law (fan v).card (tally (fun i => decide (i ∈ t)) true v)
      (tally (fun i => decide (i ∈ t)) false v) = true := by
  intro v t ht
  change test v t = true
  by_contra h
  have bad : t ∈ (stencil v).powerset.filter (fun t => test v t ≠ true) := Finset.mem_filter.mpr ⟨ht,h⟩
  rw [tables] at bad
  exact Finset.notMem_empty t bad

theorem local_law (v : Corner) (c : Cell → Bool) :
    law (fan v).card (tally c true v) (tally c false v) = true := by
  let t := (stencil v).filter (fun i => c i = true)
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
  simpa only [same] using local_table v t (Finset.mem_powerset.mpr (Finset.filter_subset _ _))

noncomputable section
open scoped Classical
def color (b : Colour) (i : Cell) := decide (freeCell b i)
theorem out (b : Colour) : ¬freeCell b 169 := by
  rintro ⟨k,h,_⟩
  change k.val = 169 at h
  omega
theorem pair_keep (b : Colour) (d : Dart) :
    pair (color b) true d = (selection b).take d := by
  change _ = decide (keep b d)
  by_cases p : cell d = 169
  · simp [pair,keep,p,out]
  by_cases q : cell (gmedge d) = 169
  · simp [pair,keep,q,out]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  simp [pair,keep,color,p,q]

def w (b : Colour) := tally (color b) true
def z (b : Colour) := tally (color b) false
def doubleEdges (b : Colour) := ∑ v, z b v
def crosses (b : Colour) := ∑ v, alt (fan v).card (w b v) (z b v)
def changes (b : Colour) := ∑ v, turn (fan v).card (w b v) (z b v)
def blocks (b : Colour) := ∑ v, full (z b v)
def unused (b : Colour) := Finset.univ.filter (fun v => w b v = 4)

theorem whites (b : Colour) : (selection b).active.card = ∑ v, w b v := by
  rw [Finset.card_eq_sum_card_fiberwise (f := corner) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  simp only [Mask.active,w,tally,fan,Finset.filter_filter,pair_keep,and_comm]

theorem local_sum (b : Colour) :
    (selection b).active.card + doubleEdges b + 2*crosses b + changes b =
    336 + 2*(unused b).card + 2*blocks b := by
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun v _ => of_decide_eq_true (local_law v (color b)))
  rw [whites,←degrees]
  unfold doubleEdges crosses changes unused blocks w z
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,full,Finset.card_filter] at *
  exact h
end
end GoMap