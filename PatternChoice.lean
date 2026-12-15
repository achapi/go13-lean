import MarkSplit
open Go13
namespace GoMap
noncomputable section
open scoped Classical

/-- Select one matching pattern per eligible marked stone, and sort by DIMACS index. -/
theorem choose_patterns (b : Colour) :
    ∃ xs, Locations b xs ∧ xs.length = (patternMarks b).card := by
  have pick (c) (m : c ∈ patternMarks b) : ∃ i < 80, Matches b i ∧ InClub c (site i) :=
    (Finset.mem_filter.mp m).2
  choose! f hf using pick
  let ids := (patternMarks b).image f
  let xs := (List.range 80).filter fun i => decide (i ∈ ids)
  have valid {i} (m : i ∈ xs) : i ∈ ids := of_decide_eq_true (List.mem_filter.mp m).2
  have bound {i} (m : i ∈ ids) : i < 80 := by
    obtain ⟨c,mc,rfl⟩ := Finset.mem_image.mp m
    exact (hf c mc).1
  have matched (i) (m : i ∈ xs) : Matches b i := by
    obtain ⟨c,mc,rfl⟩ := Finset.mem_image.mp (valid m)
    exact (hf c mc).2.1
  have inj : Set.InjOn f ↑(patternMarks b) := by
    intro c mc d md eq
    exact (hf c mc).2.2.same (eq.symm ▸ (hf d md).2.2)
  have nd : xs.Nodup := List.nodup_range.filter _
  refine ⟨xs,⟨List.filter_sublist,matched,?_⟩,?_⟩
  · apply nd.pairwise_of_forall_ne
    intro i mi j mj ne
    have diff : site i ≠ site j := by
      intro eq
      obtain ⟨c,mc,rfl⟩ := Finset.mem_image.mp (valid mi)
      obtain ⟨d,md,rfl⟩ := Finset.mem_image.mp (valid mj)
      exact ne (congrArg f ((hf c mc).2.2.same (eq.symm ▸ (hf d md).2.2)))
    exact ⟨different_z (bound (valid mi)) (bound (valid mj)) (matched i mi) (matched j mj) diff,
      fun e => diff (congrArg point e)⟩
  · have eq : xs.toFinset = ids := by
      apply Finset.ext
      intro i
      rw [List.mem_toFinset]
      exact ⟨valid,fun h => List.mem_filter.mpr ⟨List.mem_range.mpr (bound h),decide_eq_true h⟩⟩
    rw [←List.toFinset_card_of_nodup nd,eq]
    exact Finset.card_image_of_injOn inj
end
end GoMap
