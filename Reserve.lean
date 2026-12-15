import PointPay
open Go13
namespace GoMap
noncomputable section
open scoped Classical
variable {b : Colour} {c : Club b} {p : Pt}
def extra (p z : Pt) (s : Finset Pt) :=
  s.filter (fun x => (((around x).erase p) ∩ around z).Nonempty)
local instance smallCollection (s : Finset (Finset Pt)) (P : Finset Pt → Prop) [DecidablePred P] :
    Decidable (∀ x ∈ s, P x) := Finset.decidableDforallFinset
local instance smallPoints (s : Finset Pt) (P : Pt → Prop) [DecidablePred P] :
    Decidable (∀ x ∈ s, P x) := Finset.decidableDforallFinset
theorem extra_bound : ∀ p, ∀ s ∈ (around p).powerset, 3 ≤ s.card →
    ∀ z ∈ around p, z ∉ s → 2 ≤ (extra p z s).card := by native_decide

theorem at_least_eyes (h : InClub c p) : (sees b p).card ≤ eyeCount c := by
  rw [as_card]
  apply Finset.card_le_card
  intro x m
  obtain ⟨a,e⟩ := Finset.mem_filter.mp m
  have t := touch_link c e (flipAdj (Finset.mem_filter.mp a).2) (credit_one h)
  rw [Finset.mem_filter,← linked_card]
  exact ⟨Finset.mem_univ _,Finset.card_pos.mpr ⟨_,t⟩⟩

theorem extra_contacts (h : InClub c p) (large : 3 ≤ (sees b p).card) {z}
    (a : adj p z) (bz : b z) : 5 ≤ contactCount c := by
  let s := sees b p
  have inc : s ⊆ around p := Finset.filter_subset _ _
  have zm : z ∉ s := fun t => (Finset.mem_filter.mp t).2.1 bz
  have two := extra_bound p s (Finset.mem_powerset.mpr inc) large z
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩) zm
  change 3 ≤ s.card at large
  suffices s.card + (extra p z s).card ≤ contactCount c by omega
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (f := touches c)
    (Finset.subset_univ s) (fun _ _ _ => Nat.zero_le _)
  apply le_trans _ sub
  rw [extra,Finset.card_filter,Finset.card_eq_sum_ones s,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x m
  obtain ⟨xp,eye⟩ := Finset.mem_filter.mp m
  have t := touch_link c eye (flipAdj (Finset.mem_filter.mp xp).2) (credit_one h)
  rw [←linked_card]
  split
  · rename_i k
    obtain ⟨w,mw⟩ := k
    obtain ⟨e,u⟩ := Finset.mem_inter.mp mw
    obtain ⟨ne,mx⟩ := Finset.mem_erase.mp e
    have xw := (Finset.mem_filter.mp mx).2
    have own := club_step (club_step h a bz) (Finset.mem_filter.mp u).2 (eye.2 _ xw)
    exact Finset.one_lt_card.mpr ⟨w,touch_link c eye xw (credit_one own),p,t,ne⟩
  · exact Finset.card_pos.mpr ⟨p,t⟩

theorem single_stat (h : InClub c p) (large : 3 ≤ (sees b p).card)
    (small : contactCount c ≤ 4) (f : Pt → ℕ) :
    (∑ q, credit q c * f q) = f p := by
  have only {q} (hp : Path (InClub c) p q) : q = p := by
    induction hp with
    | start => rfl
    | step _ e a ih =>
      have := extra_contacts h large (ih ▸ e) a.black
      omega
  rw [Finset.sum_eq_single p,credit_one h,one_mul]
  · intro q _ ne
    have z : credit q c = 0 := by
      have u := unit_credit c q
      by_contra n
      exact ne (only (h.connect (credit_club (by omega))))
    rw [z,zero_mul]
  · simp

def issued (c : Club b) := ∑ p, credit p c * (grants p (sees b p)).card
theorem covered_grants (c : Club b) : (issued c : ℤ) ≤ allowance c := by
  have table (p) := grant_table p (sees b p) (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  have t : 2*issued c ≤ doubleCount c := by
    rw [issued,Finset.mul_sum,doubles_by_stone]
    apply Finset.sum_le_sum
    intro p _
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (table p).1
  by_cases pos : 0 < issued c
  · obtain ⟨p,_,paid⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt pos : issued c ≠ 0)
    have n : credit p c ≠ 0 := left_ne_zero_of_mul paid
    have k : 0 < (grants p (sees b p)).card := Nat.pos_of_ne_zero (right_ne_zero_of_mul paid)
    have own : InClub c p := credit_club (by have := unit_credit c p; omega)
    obtain ⟨large,info⟩ := (table p).2 k
    have v := large.trans (at_least_eyes own)
    have lim := seat_bound c
    have ang := triple_bound c
    by_cases small : contactCount c ≤ 4
    · have su := (contacts_by_stone c).trans (single_stat own large small _)
      have sd := (doubles_by_stone c).trans (single_stat own large small _)
      unfold allowance
      split_ifs <;> omega
    · unfold allowance
      split_ifs <;> omega
  · unfold allowance
    split_ifs <;> omega
end
end GoMap
