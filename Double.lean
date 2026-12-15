import Angles
open Go13
namespace GoMap
noncomputable section
open scoped Classical
variable {b : Colour} (c : Club b)
def touched := Finset.univ.filter fun x => 0 < touches c x
def diagPair (i : Fin 144) (p : Bool) : Finset Pt :=
  if p then {left i 0,right i 1} else {right i 0,left i 1}
theorem diag_unique : ∀ i j p q, diagPair i p = diagPair j q → i = j := by native_decide
theorem distinct_rows : ∀ i, left i 0 ≠ right i 1 ∧ right i 0 ≠ left i 1 := by native_decide
def cornersPaid (i : Fin 144) :=
  if twoEyes b i then credit (rowStone b i 0) c + credit (rowStone b i 1) c else 0

theorem touched_pair {x y z w : Pt} (hx : isEye b x) (hy : isEye b y) (ne : x ≠ y)
    (nw : z ≠ w) (xz : adj x z) (xw : adj x w) (yz : adj y z) (yw : adj y w)
    (paid : 0 < credit z c + credit w c) :
    {x,y} ⊆ touched c ∧ (2 ≤ credit z c + credit w c → 4 ≤ contactCount c) := by
  have cz := unit_credit c z
  have cw := unit_credit c w
  have get (u) (hu : isEye b u) (uz : adj u z) (uw : adj u w) :
      credit z c + credit w c ≤ touches c u := by
    rw [touches,ite_eq_left hu]
    have sub : ({z,w} : Finset Pt) ⊆ around u := by
      simp [Finset.insert_subset_iff,around,uz,uw]
    have t := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => credit p c)
      sub (fun _ _ _ => Nat.zero_le _)
    simpa [nw] using t
  have px := get x hx xz xw
  have py := get y hy yz yw
  constructor
  · simp [Finset.insert_subset_iff,touched,show 0 < touches c x by omega,
      show 0 < touches c y by omega]
  · intro both
    have t := Finset.sum_le_sum_of_subset_of_nonneg (f := touches c)
      (Finset.subset_univ ({x,y} : Finset Pt)) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at t
    unfold contactCount
    omega

theorem paid_pair (i : Fin 144) (pos : 0 < cornersPaid c i) :
    (∃ p, diagPair i p ⊆ touched c ∧ (diagPair i p).card = 2) ∧
    (2 ≤ cornersPaid c i → 4 ≤ contactCount c) := by
  obtain ⟨ab,de,ad,be⟩ := rows_adj i
  obtain ⟨ae,bd⟩ := distinct_rows i
  unfold cornersPaid at *
  split at pos
  · rename_i h
    rw [ite_eq_left h]
    rcases opposite h with ⟨a,b',d,e⟩|⟨a,b',d,e⟩
    · simp only [rowStone,a,d.1,ite_true,ite_false] at pos ⊢
      obtain ⟨sub,large⟩ := touched_pair c b' d bd ae (flipAdj ab) be (flipAdj ad) de pos
      exact ⟨⟨false,sub,by simp [diagPair,bd]⟩,large⟩
    · simp only [rowStone,a.1,d,ite_true,ite_false] at pos ⊢
      obtain ⟨sub,large⟩ := touched_pair c a e ae bd ab ad (flipAdj be) (flipAdj de) pos
      exact ⟨⟨true,sub,by simp [diagPair,ae]⟩,large⟩
  · omega

theorem double_small (hv : eyeCount c ≤ 2) (hu : contactCount c ≤ 3) :
    doubleCount c ≤ 1 ∧ (eyeCount c ≤ 1 → doubleCount c = 0) := by
  have cnt : (touched c).card = eyeCount c := (as_card c).symm
  have eq (i) (h : 0 < cornersPaid c i) : ∃ p, diagPair i p = touched c := by
    obtain ⟨p,s,k⟩ := (paid_pair c i h).1
    exact ⟨p,Finset.eq_of_subset_of_card_le s (by omega)⟩
  change (∑ i, cornersPaid c i) ≤ 1 ∧ (eyeCount c ≤ 1 → (∑ i, cornersPaid c i) = 0)
  by_cases t : ∃ i, 0 < cornersPaid c i
  · obtain ⟨i,h⟩ := t
    obtain ⟨p,ei⟩ := eq i h
    have unique (j) (_ : j ∈ Finset.univ) (ne : j ≠ i) : cornersPaid c j = 0 := by
      by_contra n
      obtain ⟨q,ej⟩ := eq j (Nat.pos_of_ne_zero n)
      exact ne (diag_unique j i q p (ej.trans ei.symm))
    rw [Finset.sum_eq_single i unique (by simp)]
    obtain ⟨⟨q,s,k⟩,large⟩ := paid_pair c i h
    have := Finset.card_le_card s
    omega
  · push Not at t
    have zero : ∀ i, cornersPaid c i = 0 := fun i => Nat.eq_zero_of_le_zero (t i)
    simp [zero]

theorem no_double (hv : eyeCount c ≤ 1) : doubleCount c = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  change cornersPaid c i = 0
  by_contra n
  obtain ⟨p,s,k⟩ := (paid_pair c i (Nat.pos_of_ne_zero n)).1
  have cnt : (touched c).card = eyeCount c := (as_card c).symm
  have := Finset.card_le_card s
  omega
end
end GoMap
