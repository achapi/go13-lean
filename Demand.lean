import MarkAim
open Go13
namespace GoMap.Sweep
noncomputable section
open scoped Classical
variable {b : Colour} {z p : Pt}
def demands (b : Colour) (z : Pt) :=
  (diagonal z).toFinset.filter fun p => markAt b z p ∧ ∃ c ∈ insideMarks b, InClub c p

theorem demand_le_marks (b : Colour) (z : Pt) :
    (demands b z).card ≤ sumIf (diagonal z) (markAt b z) := by
  unfold sumIf
  refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
  intro p m
  obtain ⟨v,t,_⟩ := Finset.mem_filter.mp m
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp v,decide_eq_true t⟩)

theorem demand_le_joined (b : Colour) (z : Pt) :
    (demands b z).card ≤ (joined b z).card := by
  choose! f hf using (fun p (m : p ∈ demands b z) =>
    dir_exists z p (List.mem_toFinset.mp (Finset.mem_filter.mp m).1))
  apply Finset.card_le_card_of_injOn f
  · intro p m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mark_merge (Finset.mem_filter.mp m).2.1 (hf p m)⟩
  · intro p mp q mq e
    exact ahead_unique (hf p mp) (e.symm ▸ hf q mq)

theorem total_demands (b : Colour) : (insideMarks b).card ≤ ∑ z, (demands b z).card := by
  choose! f hf using (fun c (m : c ∈ insideMarks b) => mark_exists m)
  choose! g hg using hf
  have eq : (insideMarks b).card = ∑ z, ((insideMarks b).filter fun c => g c = z).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  rw [eq]
  apply Finset.sum_le_sum
  intro z _
  apply Finset.card_le_card_of_injOn f
  · intro c m
    obtain ⟨mc,e⟩ := Finset.mem_filter.mp m
    obtain ⟨s,t⟩ := hg c mc
    subst z
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr t.1.2.2.1,t,c,mc,s⟩
  · intro c mc d md eq
    exact (hg c (Finset.mem_filter.mp mc).1).1.same (eq.symm ▸ (hg d (Finset.mem_filter.mp md).1).1)

theorem star_sum (b : Colour) : starCost b = ∑ z, charge b z := by
  rw [starCost,←List.sum_toFinset _ (List.nodup_finRange 169),List.toFinset_finRange]
end
end GoMap.Sweep
