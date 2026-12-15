import Frames
open Go13 FourColor
namespace GoMap.Sweep.Edge
noncomputable section
open scoped Classical
set_option maxRecDepth 2400
attribute [local irreducible] ports
variable {b : Colour} {i : Frame} {c : Club b}
theorem cover (k : 0 < j i) (s : InClub c (P i)) (y : b (Y i)) (t : b (T i)) :
    coveredEnd c := by
  obtain ⟨v,f,a,d,ne,target⟩ := port_witness i k
  rw [lookup_eq] at a d
  refine ⟨(v,f),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
    Finset.mem_univ _⟩,_,target,s⟩
  change 2 ≤ endCount v (color b)
  unfold endCount
  have sub : {incl (Y i),incl (T i)} ⊆ ports v := by
    intro q h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  rw [Finset.sum_pair ne]
  simp [color_in,y,t]

theorem third_eye (hp : Perfect b) (s : InClub c (P i)) (nc : ¬coveredEnd c)
    (e : isEye b (A i)) (u : ¬b (U i)) (z : ¬b (Z i)) : 0 < j i ∧ isEye b (T i) := by
  obtain ⟨_,_,ay,zu,_,near,_⟩ := layout i
  have y := e.2 _ ay
  have alone : ∀ q, adj (Y i) q → ¬b q := by
    intro q h
    rcases near q h with rfl|rfl|⟨k,rfl⟩
    · exact e.1
    · exact u
    · exact fun t => nc (cover k s y t)
  have alt {q} (eye : Eye b (Y i) q) : q = A i ∨ (0 < j i ∧ isEye b (T i)) := by
    obtain ⟨a,v⟩ := single_stone alone eye
    rcases near q a with rfl|rfl|⟨k,rfl⟩
    · exact Or.inl rfl
    · exact (z (v.2 _ (flipAdj zu))).elim
    · exact Or.inr ⟨k,v⟩
  obtain ⟨q,r,eq,er,sep⟩ := safety_iff_eyes.mp (hp.1 _ y)
  rcases alt eq with rfl|ok
  · rcases alt er with rfl|ok
    · exact (sep (.start e.1)).elim
    · exact ok
  · exact ok
end
end GoMap.Sweep.Edge
