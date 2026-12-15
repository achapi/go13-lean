import RimOrder
open Go13
namespace GoMap
noncomputable section
open scoped Classical

/-- The gap of each repeated start is isolated from all later gaps and
from the gap at the first start. -/
theorem later_bound (b : Colour) (pos : 0 < (openZones b).card) :
    (later b).card + 1 ≤ (openZones b).card := by
  by_cases roots : (starts b).Nonempty
  · let m := (starts b).min' roots
    have hm : m ∈ starts b := Finset.min'_mem _ _
    have early (j) (hj : j ∈ starts b) : m ≤ j := Finset.min'_le _ j hj
    have fresh : m ∉ later b := by
      intro h
      obtain ⟨_,j,hj,lt,_⟩ := Finset.mem_filter.mp h
      exact (early j hj).not_gt lt
    let ids := insert m (later b)
    have original (i) (mi : i ∈ ids) : i ∈ starts b := by
      rcases Finset.mem_insert.mp mi with rfl|r
      · exact hm
      · exact (Finset.mem_filter.mp r).1
    have pick (i) (mi : i ∈ ids) : ∃ r ∈ openZones b, InZone r (gap i) := by
      obtain ⟨n,t⟩ := start_spec.mp (original i mi)
      exact root_gap n t
    have inst : Nonempty (Zone b) := ⟨(pick m (Finset.mem_insert_self ..)).choose⟩
    choose! f hf using pick
    have different (i k) (hi : i ∈ ids) (hk : k ∈ ids) (lt : i < k) :
        f i ≠ f k := by
      intro eq
      have path := (hf i hi).2.reach (eq.symm ▸ (hf k hk).2)
      rcases Finset.mem_insert.mp hi with isFirst|laterI
      · have neq : k ≠ m := by omega
        obtain ⟨_,j,hj,small,link⟩ :=
          Finset.mem_filter.mp ((Finset.mem_insert.mp hk).resolve_left neq)
        exact distinct_gaps (original k hk) hj (original i hi) small
          (.inl (isFirst ▸ early j hj)) link path.rev
      · obtain ⟨_,j,hj,small,link⟩ := Finset.mem_filter.mp laterI
        exact distinct_gaps (original i hi) hj (original k hk) small (.inr lt) link path
    rw [←Finset.card_insert_of_notMem fresh]
    apply Finset.card_le_card_of_injOn (s := ids) f (fun i mi => (hf i mi).1)
    intro i hi j hj eq
    exact le_antisymm (le_of_not_gt (fun t => different j i hj hi t eq.symm))
      (le_of_not_gt (fun t => different i j hi hj t eq))
  · have e := Finset.not_nonempty_iff_eq_empty.mp roots
    simpa [later,e] using pos

theorem rim_bound {b : Colour} {xs} (h : Locations b xs) (pos : 0 < xs.length) :
    (rootCount b : ℤ) - classCount b ≤ (longRim b : ℤ) - (rimDues b).card - 1 := by
  have a := first_le b
  have t := later_bound b (open_pos h pos)
  have add : (later b).card + (firsts b).card = (starts b).card :=
    Finset.card_filter_add_card_filter_not (repeats b)
  rw [size_starts] at add
  have := open_card b
  omega
end
end GoMap
