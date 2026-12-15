import Accounting
import GroupCounts
open Go13
namespace GoMap
noncomputable section
open scoped Classical
theorem port_total : (∑ v : Corner, (ports v).card) = 96 := by native_decide
theorem even_changes (b : Colour) : 2 * (changes b / 2) = changes b := by
  have e := rim_balance b
  have k : (∑ v, rimW v (w b v)) =
      2 * ∑ v, if (fan v).card = 3 then w b v else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    unfold rimW
    split <;> omega
  rw [k,port_total] at e
  omega

/-- Regions meeting the boundary after removing singleton regions. -/
def longRim (b : Colour) : ℕ :=
  Nat.card {c : Quotient (vacancies b) // ∃ x : {p // ¬b p},
    Quotient.mk (vacancies b) x = c ∧ boundary x.val ∧ ¬ isEye b x.val}

/-- The largest allowance admitted by the four cases of Group.Shape. -/
def allowance {b : Colour} (c : Club b) : ℤ :=
  if 3 ≤ eyeCount c then
    if contactCount c = 3 ∧ doubleCount c = 2 then 1
    else if contactCount c = 4 ∧ doubleCount c = 4 then 2
    else if contactCount c = 5 ∧ tripleCount c ≤ 2 then 2
    else if 6 ≤ contactCount c then (doubleCount c : ℤ) / 2
    else 0
  else 0

/-- Only allocation choices, with all graph statistics determined by b. -/
structure Distribution (b : Colour) where
  patterns : List ℕ
  sharedRim : ℕ
  eyeH : ℕ
  eyeX : ℕ
  atRim : ℕ
  cross : ℕ
  inside : ℕ
  edge : ℕ

/-- T cancels from H + Z - T. The field eyeH records the reserved part. -/
def statistics (b : Colour) [DecidablePred b] (d : Distribution b) : Stats where
  gs := groups (allowance (b := b))
  patterns := d.patterns
  e := whiteEdges b
  c := (whiteEdges (emptyAt b) : ℤ) - Count b + regions (emptyAt b)
  r := regions b
  rt := (longRim b : ℤ) + rim (isEye b)
  s := rim b
  g := ((changes b / 2 : ℕ) : ℤ)
  bc := corners b
  Q := Qlocal b
  Z := Zlocal b
  T := 0
  F := num (eligible b)
  Fb := rim (eligible b)
  m := num (isEye b)
  p := (rim (isEye b) : ℤ) + tipsCount (isEye b)
  a := squares b
  R := Rcount b
  D := Dcount b
  X := crosses (paint b)
  t := longRim b
  q := d.sharedRim
  star := starCost b
  eyeH := d.eyeH
  eyeX := d.eyeX
  rim := d.atRim
  cross := d.cross
  inside := d.inside
  edge := d.edge

theorem board_data (b : Colour) [DecidablePred b] (d : Distribution b) :
    (statistics b d).BoardData b := by
  refine ⟨rfl,?_,?_,?_,rfl,?_,rfl,?_,rfl,?_,rfl,rfl,rfl,rfl⟩
  · change 2*(whiteEdges b : ℤ) = _
    have := white_edge_count b
    omega
  · unfold Stats.k
    change ((groups (allowance (b := b))).length : ℤ) = _
    rw [groups_length]
  · have h := white_edge_count (emptyAt b)
    rw [(swap_counts b).1] at h
    simp only [statistics,Stats.k,groups_length]
    omega
  · change 2 * ((changes b / 2 : ℕ) : ℤ) = _
    have := even_changes b
    omega
  · simp only [statistics,add_sub_cancel_left]
  · simp only [statistics]
    have := squares_split b
    omega

theorem all_local (b : Colour) [DecidablePred b] (d : Distribution b) :
    (statistics b d).LocalCounts b :=
  ⟨board_data b d,block_formula b,contacts_total (allowance (b := b)),triples_total (allowance (b := b)),doubles_total (allowance (b := b))⟩

/-- No assumption of perfection, allocation correctness, or SAT satisfiability. -/
theorem board_counts (b : Colour) [DecidablePred b] (d : Distribution b) :
    (statistics b d).Counts (Count b) := Stats.counted (all_local b d)
end
end GoMap
