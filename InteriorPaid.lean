import EdgePattern
open Go13
namespace GoMap.Sweep
open Edge
noncomputable section
open scoped Classical
variable {b : Colour}

theorem border_paid (hp : Perfect b) : Border b := by
  intro z bd all pos
  obtain ⟨p,mp⟩ := Finset.card_pos.mp pos
  obtain ⟨_,m,c,mc,s⟩ := Finset.mem_filter.mp mp
  obtain ⟨mu,nc⟩ := Finset.mem_filter.mp mc
  have np := (Finset.mem_filter.mp mu).2
  obtain ⟨i,rfl,rfl⟩ := normalize z bd p m.1.2.2.1 m.2.1
  obtain ⟨a,d,_,zu,_,_,_⟩ := layout i
  have ea := m.2.2 _ a.1 a.2
  have eb := m.2.2 _ d.1 d.2
  have clear (q) (e : adj (Z i) q) : ¬b q := by
    have n : q ∈ nbr b (Z i) := by
      rw [all]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
    exact (nbr_iff.mp n).2.1
  obtain ⟨k,et⟩ := third_eye hp s nc ea (clear _ zu) m.1.1
  by_contra small
  exact np (matches_site k s et ea eb m.1.1 clear (fun l t => small (two_merges m all eb l t)))

theorem interior_paid [DecidablePred b] (hp : Perfect b) :
    ((insideMarks b).card : ℤ) + starCost b ≤ interiorBudget b :=
  interior_of_border (border_paid hp)
end
end GoMap.Sweep
