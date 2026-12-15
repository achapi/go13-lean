import Marks
import Third
open Go13
namespace GoMap
noncomputable section
open scoped Classical
variable {b : Colour} {c : Club b}
def sees (b : Colour) (p : Pt) := (around p).filter (isEye b)
def bends (p : Pt) (s : Finset Pt) := ∑ i, (angle p s i).toNat
def grants (p : Pt) (s : Finset Pt) :=
  s.filter (fun x => boundary x ∧ x ∉ tips ∧
    2 ≤ (s.filter (fun y => decide (Lattice.horiz p x) ≠ decide (Lattice.horiz p y))).card)
local instance setsNear (s : Finset (Finset Pt)) (P : Finset Pt → Prop) [DecidablePred P] :
    Decidable (∀ x ∈ s, P x) := Finset.decidableDforallFinset
theorem grant_table : ∀ p : Pt, ∀ s ∈ (around p).powerset,
    2*(grants p s).card ≤ bends p s ∧
    (0 < (grants p s).card → 3 ≤ s.card ∧
      ((s.card = 3 ∧ bends p s = 2) ∨ (s.card = 4 ∧ bends p s = 4))) := by native_decide

theorem credit_one {p} (h : InClub c p) : credit p c = 1 := by
  simp [credit,h.black,h.choose_spec]
theorem contacts_by_stone (c : Club b) :
    contactCount c = ∑ p, credit p c * (sees b p).card := by
  have eq (x) : touches c x = ∑ p, if x ∈ sees b p then credit p c else 0 := by
    have test (p) : x ∈ sees b p ↔ p ∈ around x ∧ isEye b x := by
      simp only [sees,around,Finset.mem_filter,Finset.mem_univ,true_and]
      exact and_congr_left' ⟨flipAdj,flipAdj⟩
    simp only [test]
    by_cases h : isEye b x <;> simp [touches,h,Finset.sum_ite_mem]
  rw [contactCount]
  simp only [eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp [Finset.sum_ite_mem,mul_comm]

theorem angle_square (p : Pt) (i : Fin 144) :
    angle p (sees b p) i = true ↔
    (twoEyes b i ∧ (p = rowStone b i 0 ∨ p = rowStone b i 1)) := by
  obtain ⟨ab,de,ad,be⟩ := rows_adj i
  have near (x y) (e : adj x y) : y ∈ sees b x ↔ isEye b y := by simp [sees,around,e]
  have fromAD (ha : isEye b (left i 0)) (he : isEye b (right i 1)) :
      twoEyes b i := by
    have hb := ha.2 _ ab
    have hd := ha.2 _ ad
    exact ⟨⟨⟨.inr ha,.inl hb⟩,.inl hd,.inr he⟩,fun t => ha.1 t.1,fun t => he.1 t.2⟩
  have fromBD (hb : isEye b (right i 0)) (hd : isEye b (left i 1)) :
      twoEyes b i :=
    ⟨⟨⟨.inl (hb.2 _ (flipAdj ab)),.inr hb⟩,.inr hd,.inl (hb.2 _ be)⟩,
      fun t => hb.1 t.2,fun t => hd.1 t.1⟩
  simp only [angle,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro (⟨⟨rfl|rfl,m⟩,n⟩|⟨⟨rfl|rfl,m⟩,n⟩)
    · have t := (near _ _ ab).mp m
      exact ⟨fromBD t ((near _ _ ad).mp n),.inl (by simp [rowStone,t.2 _ (flipAdj ab)])⟩
    · have t := (near _ _ (flipAdj de)).mp n
      exact ⟨fromBD ((near _ _ (flipAdj be)).mp m) t,.inr (by simp [rowStone,t.1])⟩
    · have t := (near _ _ (flipAdj ab)).mp m
      exact ⟨fromAD t ((near _ _ be).mp n),.inl (by simp [rowStone,t.1])⟩
    · have t := (near _ _ (flipAdj ad)).mp m
      exact ⟨fromAD t ((near _ _ de).mp n),.inr (by simp [rowStone,t.2 _ ad])⟩
  · rintro ⟨t,rfl|rfl⟩ <;> rcases opposite t with ⟨a,b',d,e⟩|⟨a,b',d,e⟩
    · simp only [rowStone,a,ite_true]
      exact .inl ⟨⟨.inl trivial,(near _ _ ab).mpr b'⟩,(near _ _ ad).mpr d⟩
    · simp only [rowStone,a.1,ite_false]
      exact .inr ⟨⟨.inl trivial,(near _ _ (flipAdj ab)).mpr a⟩,(near _ _ be).mpr e⟩
    · simp only [rowStone,d.1,ite_false]
      exact .inl ⟨⟨.inr trivial,(near _ _ (flipAdj be)).mpr b'⟩,(near _ _ (flipAdj de)).mpr d⟩
    · simp only [rowStone,d,ite_true]
      exact .inr ⟨⟨.inr trivial,(near _ _ (flipAdj ad)).mpr a⟩,(near _ _ de).mpr e⟩

theorem doubles_by_stone (c : Club b) :
    doubleCount c = ∑ p, credit p c * bends p (sees b p) := by
  simp only [bends,Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have diff : rowStone b i 0 ≠ rowStone b i 1 := by
    have t : ∀ i, left i 0 ≠ left i 1 ∧ left i 0 ≠ right i 1 ∧
        right i 0 ≠ left i 1 ∧ right i 0 ≠ right i 1 := by native_decide
    have := t i
    unfold rowStone
    split_ifs <;> tauto
  have item (p) : credit p c * (angle p (sees b p) i).toNat =
      if twoEyes b i then
        ((if p = rowStone b i 0 then credit p c else 0) +
          (if p = rowStone b i 1 then credit p c else 0)) else 0 := by
    have eq (a : Bool) : a.toNat = if a = true then 1 else 0 := by cases a <;> rfl
    simp only [eq,angle_square]
    split_ifs <;> first | simp; done | grind
  by_cases t : twoEyes b i <;> simp [item,t,Finset.sum_add_distrib]
end
end GoMap
