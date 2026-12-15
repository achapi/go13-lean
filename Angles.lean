import Seats
open Go13
namespace GoMap
noncomputable section
open scoped Classical
variable {b : Colour} (c : Club b)
def linked (x : Pt) : Finset Pt :=
  if isEye b x then (around x).filter (fun y => credit y c = 1) else ∅
theorem unit_credit (x : Pt) : credit x c ≤ 1 := by
  unfold credit
  split_ifs <;> omega
theorem linked_card (x : Pt) : (linked c x).card = touches c x := by
  unfold linked touches
  split
  · rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro y _
    have := unit_credit c y
    split <;> omega
  · rfl
theorem linked_sub (x : Pt) : linked c x ⊆ around x := by
  unfold linked
  split
  · exact Finset.filter_subset _ _
  · exact Finset.empty_subset _
theorem touch_link {x y : Pt} (eye : isEye b x) (e : adj x y) (hy : credit y c = 1) :
    y ∈ linked c x := by
  rw [linked,ite_eq_left eye]
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,hy⟩

def angle (x : Pt) (s : Finset Pt) (i : Fin 144) :=
  let a := left i 0
  let b := right i 0
  let d := left i 1
  let e := right i 1
  ((x == a || x == e) && decide (b ∈ s) && decide (d ∈ s)) ||
  ((x == b || x == d) && decide (a ∈ s) && decide (e ∈ s))
local instance bounded (s : Finset (Finset Pt)) (p : Finset Pt → Prop)
    [DecidablePred p] : Decidable (∀ x ∈ s, p x) := Finset.decidableDforallFinset
theorem local_angle : ∀ x, ∀ s ∈ (around x).powerset,
    3 * (∑ i : Fin 144, (angle x s i).toNat) + 4 * (if 0 < s.card then 1 else 0) ≤
    4 * s.card := by native_decide

theorem touch_bounds : eyeCount c ≤ contactCount c ∧ contactCount c ≤ 4*eyeCount c := by
  have small (x) : touches c x ≤ 4 := by
    rw [←linked_card]
    exact (Finset.card_le_card (linked_sub c x)).trans (around_card x).1
  unfold eyeCount contactCount
  rw [Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro x _ <;> have := small x <;> split <;> omega

theorem triple_has_angle (i : Fin 144) (h : triple b i) (one : credit (rowStone b i 0) c = 1) :
    ∃ x, angle x (linked c x) i = true := by
  obtain ⟨ab,de,ad,be⟩ := rows_adj i
  obtain ⟨⟨⟨a,b'⟩,d,e⟩,miss,s⟩ := h
  rcases s with ⟨ha,hb⟩|⟨hd,he⟩
  · simp only [rowStone,ha,ite_true] at one
    have ob := (same_credit c ha hb ab).symm.trans one
    by_cases hd : b (left i 1)
    · have eye := e.resolve_left (fun he => miss ⟨⟨ha,hb⟩,hd,he⟩)
      have od := (same_credit c ha hd ad).symm.trans one
      exact ⟨right i 1, by simp [angle,touch_link c eye (flipAdj be) ob,touch_link c eye (flipAdj de) od]⟩
    · have eye := d.resolve_left hd
      have oe := (same_credit c hb (eye.2 _ de) be).symm.trans ob
      exact ⟨left i 1,by simp [angle,touch_link c eye (flipAdj ad) one,touch_link c eye de oe]⟩
  · by_cases ha : b (left i 0)
    · simp only [rowStone,ha,ite_true] at one
      have eye := b'.resolve_left (fun hb => miss ⟨⟨ha,hb⟩,hd,he⟩)
      have oe := (same_credit c hd he de).symm.trans ((same_credit c ha hd ad).symm.trans one)
      exact ⟨right i 0,by simp [angle,touch_link c eye (flipAdj ab) one,touch_link c eye be oe]⟩
    · simp only [rowStone,ha,ite_false] at one
      have eye := a.resolve_left ha
      have oe := (same_credit c (eye.2 _ ab) he be).symm.trans one
      have od := (same_credit c hd he de).trans oe
      exact ⟨left i 0,by simp [angle,touch_link c eye ab one,touch_link c eye ad od]⟩

theorem triple_bound : 3*tripleCount c + 4*eyeCount c ≤ 4*contactCount c := by
  have a : tripleCount c ≤ ∑ x, ∑ i : Fin 144, (angle x (linked c x) i).toNat := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    split
    · rename_i h
      by_cases one : credit (rowStone b i 0) c = 1
      · obtain ⟨x,hx⟩ := triple_has_angle c i h one
        have t := Finset.single_le_sum (f := fun z => (angle z (linked c z) i).toNat)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        simpa only [one,hx,Bool.toNat_true] using t
      · have := unit_credit c (rowStone b i 0)
        omega
    · exact Nat.zero_le _
  have k := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => local_angle x (linked c x) (Finset.mem_powerset.mpr (linked_sub c x)))
  simp only [linked_card,Finset.sum_add_distrib,←Finset.mul_sum] at k
  unfold eyeCount contactCount
  omega
end
end GoMap
