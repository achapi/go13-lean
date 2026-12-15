import Gaps
open Go13
namespace GoMap
noncomputable section
open scoped Classical
open GoMap.Lattice
variable {b : Colour} {i j k : Nat}

theorem alternating : ∀ i j k : Fin 48, j.val < i.val → (k.val ≤ j.val ∨ i.val < k.val) →
    rimPt j.val ≠ gap i.val → rimPt j.val ≠ gap k.val →
    rimPt i.val ≠ gap i.val → rimPt i.val ≠ gap k.val →
    (cut (rimPt j.val) (gap i.val) ^^ cut (rimPt j.val) (gap k.val)) ≠
    (cut (rimPt i.val) (gap i.val) ^^ cut (rimPt i.val) (gap k.val)) := by native_decide

theorem reverse_link {p q} (h : Link b p q) : Link b q p := by
  induction h with
  | self => exact .self
  | step _ a c e ih =>
    exact ih.prepend (.step .self c a (by unfold near8 at *; omega))

def starts (b : Colour) := (Finset.range 48).filter (rootAt b)
theorem start_spec : i ∈ starts b ↔ i < 48 ∧ rootAt b i := by
  rw [starts,Finset.mem_filter,Finset.mem_range]
theorem size_starts (b : Colour) : (starts b).card = rootCount b := by
  unfold rootCount sumIf
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_filter,List.toFinset_range]
  simp only [starts,decide_eq_true_eq]
def heads (b : Colour) := (Finset.range 48).filter (selected b)
theorem size_heads (b : Colour) : (heads b).card = classCount b := by
  unfold classCount sumIf
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_filter,List.toFinset_range]
  simp only [heads,decide_eq_true_eq]

theorem distinct_gaps (hi : i ∈ starts b) (hj : j ∈ starts b) (hk : k ∈ starts b)
    (ji : j < i) (ord : k ≤ j ∨ i < k) (lk : Link b (rimPt j) (rimPt i))
    (t : Go13.region b (gap i) (gap k)) : False := by
  obtain ⟨bi,ri⟩ := start_spec.mp hi
  obtain ⟨bj,rj⟩ := start_spec.mp hj
  obtain ⟨bk,rk⟩ := start_spec.mp hk
  have pi := root_black bi ri
  have pj := root_black bj rj
  have ni : ¬b (gap i) := ri.2.1
  have nk : ¬b (gap k) := rk.2.1
  have diff {p q : Pt} (a : b p) (c : ¬b q) : p ≠ q := fun e => c (e ▸ a)
  exact alternating ⟨i,bi⟩ ⟨j,bj⟩ ⟨k,bk⟩ ji ord (diff pj ni) (diff pj nk) (diff pi ni)
    (diff pi nk) (cut_const (rim_local ⟨i,bi⟩).2.1 (rim_local ⟨k,bk⟩).2.1 t lk pj pi
      (rim_local ⟨j,bj⟩).1 (rim_local ⟨i,bi⟩).1)

def repeats (b : Colour) (i : ℕ) := ∃ j ∈ starts b, j < i ∧ Link b (rimPt j) (rimPt i)
def firsts (b : Colour) := (starts b).filter (fun i => ¬repeats b i)
def later (b : Colour) := (starts b).filter (repeats b)

theorem first_le (b : Colour) : (firsts b).card ≤ classCount b := by
  rw [←size_heads]
  have rep (i) (h : i ∈ firsts b) : ∃ j, Roots b (rimPt i) j ∧ selected b j := by
    obtain ⟨n,t⟩ := start_spec.mp (Finset.mem_filter.mp h).1
    exact representative_exists n t
  choose! f hf using rep
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hf i hi).1.1,(hf i hi).2⟩
  · intro i hi j hj eq
    have path : Link b (rimPt i) (rimPt j) :=
      (reverse_link (hf j hj).1.2.2).prepend (eq ▸ (hf i hi).1.2.2)
    obtain ⟨mi,ni⟩ := Finset.mem_filter.mp hi
    obtain ⟨mj,nj⟩ := Finset.mem_filter.mp hj
    exact le_antisymm (le_of_not_gt fun h => ni ⟨j,mj,h,reverse_link path⟩)
      (le_of_not_gt fun h => nj ⟨i,mi,h,path⟩)
end
end GoMap
