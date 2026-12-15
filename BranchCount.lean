import Branches
open Go13
namespace GoMap
noncomputable section
open scoped Classical
def eligible (b : Colour) : Colour := fun x => Candidate b x x
def freq (b : Colour) (x : Pt) (n : ℕ) :=
  ((branches b x).filter (fun c => c.card = n)).card
def excess (b : Colour) := ∑ x, ((branches b x).card - 1)
def Qlocal (b : Colour) : ℤ := (regions b : ℤ) - num (isEye b) + excess b
def Zlocal (b : Colour) : ℤ :=
  (∑ x, freq b x 2 : ℕ) + 2 * (∑ x, freq b x 1 : ℕ) - 4 * Qlocal b

theorem count_at_four (b : Colour) (x : Pt) :
    freq b x 4 = if eligible b x ∧ ¬boundary x then 1 else 0 := by
  have eq (c : Finset Pt) (hc : c ∈ branches b x) (n : c.card = 4) : c = nbr b x := by
    have h := (Finset.card_le_card (nbr_sub b x)).trans (around_card x).1
    exact Finset.eq_of_subset_of_card_le (sizes hc).2.2 (by omega)
  unfold freq
  split
  · rename_i h
    obtain ⟨c,hc,n⟩ := (size_four b x).mpr h
    apply Finset.card_eq_one.mpr
    refine ⟨c,?_⟩
    ext a
    rw [Finset.mem_singleton]
    constructor
    · intro ha
      obtain ⟨k,l⟩ := Finset.mem_filter.mp ha
      exact (eq a k l).trans (eq c hc n).symm
    · rintro rfl; exact Finset.mem_filter.mpr ⟨hc,n⟩
  · rename_i h
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    exact h ((size_four b x).mp ⟨c,Finset.mem_filter.mp hc⟩)

theorem local_degrees (b : Colour) (x : Pt) :
    3 * (branches b x).card + freq b x 4 =
      (nbr b x).card + 2 * freq b x 1 + freq b x 2 := by
  have e (c : Finset Pt) (h : c ∈ branches b x) :
      3 + (if c.card = 4 then 1 else 0) =
        c.card + 2 * (if c.card = 1 then 1 else 0) + (if c.card = 2 then 1 else 0) := by
    obtain ⟨l,u,_⟩ := sizes h
    split_ifs <;> omega
  have t := Finset.sum_congr rfl e
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul,
    branch_sum,Finset.sum_boole,Nat.cast_id] at t
  unfold freq
  rw [Nat.mul_comm 3]
  exact t

theorem branch_presence (b : Colour) (x : Pt) :
    (branches b x).card + (if b x then 1 else 0) + (if isEye b x then 1 else 0) =
      ((branches b x).card - 1) + 1 := by
  by_cases hx : b x
  · have empty : nbr b x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun _ h => (nbr_iff.mp h).1 hx)
    simp [branches,empty,hx,isEye]
  by_cases he : isEye b x
  · have empty : nbr b x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro y h
      obtain ⟨_,n,a⟩ := nbr_iff.mp h
      exact n (he.2 y a))
    simp [branches,empty,hx,he]
  have pos : 0 < (branches b x).card := by
    by_contra h
    refine he ⟨hx,?_⟩
    intro y a
    by_contra h'
    have k : y ∈ nbr b x := nbr_iff.mpr ⟨hx,h',a⟩
    exact h (Finset.card_pos.mpr ⟨branch b x y,Finset.mem_image_of_mem _ k⟩)
  simp only [hx,he,ite_false]
  omega

theorem sum_branches (b : Colour) :
    (∑ x, (branches b x).card) + num b + num (isEye b) = excess b + 169 := by
  have t := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun x _ => branch_presence b x)
  simpa only [num,excess,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
    mul_one,Finset.card_univ,Pt,Fintype.card_fin] using t

theorem count_free (b : Colour) :
    (∑ x, freq b x 4) + rim (eligible b) = num (eligible b) := by
  unfold rim num
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have bd : rimBit x = true ↔ boundary x := by simp [rimBit,boundary]
  rw [count_at_four]
  by_cases e : eligible b x <;> by_cases h : boundary x <;> simp [e,h,yes,bd]

/-- Block accounting computed by partitioning the actual neighbours after deletion. -/
theorem block_formula (b : Colour) [DecidablePred b] :
    3*(169-(Count b : ℤ))-2*(whiteEdges b : ℤ)+num (eligible b)-rim (eligible b) =
      Qlocal b+3*(regions b : ℤ)+Zlocal b := by
  have t := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun x _ => local_degrees b x)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,degree_sum] at t
  have u := sum_branches b
  rw [num_eq] at u
  have e := count_free b
  unfold Zlocal Qlocal
  omega
end
end GoMap
