import Contacts
open Go13
namespace GoMap
noncomputable section
open scoped Classical

/-- One charge to the connected triple, and one to each black corner of a double. -/
def tripleCount {b : Colour} (c : Club b) :=
  ∑ i : Fin 144, if triple b i then credit (rowStone b i 0) c else 0
def doubleCount {b : Colour} (c : Club b) :=
  ∑ i : Fin 144, if twoEyes b i then
    credit (rowStone b i 0) c + credit (rowStone b i 1) c else 0

theorem triple_sum (b : Colour) : (∑ c : Club b, tripleCount c) = Rcount b := by
  unfold tripleCount Rcount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : triple b i
  · simp only [h,ite_true]
    exact credit_sum (row_black h.1.1 (rows_adj i).1)
  · simp [h]

theorem double_sum (b : Colour) : (∑ c : Club b, doubleCount c) = 2 * Dcount b := by
  unfold doubleCount Dcount
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : twoEyes b i
  · simp only [h,ite_true,Finset.sum_add_distrib]
    rw [credit_sum (row_black h.1.1 (rows_adj i).1),credit_sum (row_black h.1.2 (rows_adj i).2.1)]
    decide
  · simp [h]

def groupAt {b : Colour} (bonus : Club b → ℤ) (c : Club b) : Go13.Group :=
  ⟨contactCount c,eyeCount c,tripleCount c,doubleCount c,bonus c⟩
def groups {b : Colour} (bonus : Club b → ℤ) :=
  (Finset.univ : Finset (Club b)).toList.map (groupAt bonus)

theorem groups_length {b : Colour} (bonus : Club b → ℤ) :
    (groups bonus).length = regions (emptyAt b) := by
  rw [groups,List.length_map,Finset.length_toList,Finset.card_univ,← Nat.card_eq_fintype_card]
  rfl

theorem groups_total {b : Colour} (bonus : Club b → ℤ) (f : Go13.Group → ℤ) :
    total (groups bonus) f = ∑ c : Club b, f (groupAt bonus c) := by
  unfold total groups
  rw [List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  rfl

theorem contacts_total {b : Colour} (bonus : Club b → ℤ) :
    total (groups bonus) Go13.Group.u =
      4*(num (isEye b) : ℤ) - ((rim (isEye b) : ℤ) + tipsCount (isEye b)) := by
  rw [groups_total]
  change (∑ c : Club b, (contactCount c : ℤ)) = _
  rw [←Nat.cast_sum]
  have := contact_sum b
  omega

theorem triples_total {b : Colour} (bonus : Club b → ℤ) :
    total (groups bonus) Go13.Group.l = Rcount b := by
  rw [groups_total]
  change (∑ c : Club b, (tripleCount c : ℤ)) = _
  rw [←Nat.cast_sum,triple_sum]

theorem doubles_total {b : Colour} (bonus : Club b → ℤ) :
    total (groups bonus) Go13.Group.d = 2 * (Dcount b : ℤ) := by
  rw [groups_total]
  change (∑ c : Club b, (doubleCount c : ℤ)) = _
  rw [←Nat.cast_sum,double_sum]
  omega
end
end GoMap
