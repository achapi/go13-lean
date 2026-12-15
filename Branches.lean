import VacantGraph
open Go13
namespace GoMap
noncomputable section
open scoped Classical
def around (x : Pt) := Finset.univ.filter (fun y => adj x y)
theorem around_card : ∀ x : Pt, (around x).card ≤ 4 ∧
    ((around x).card = 4 ↔ rimBit x = false) := by native_decide

theorem nbr_sub (b : Colour) (x : Pt) : nbr b x ⊆ around x := by
  intro y h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (nbr_iff.mp h).2.2⟩

theorem four_nbr (b : Colour) (x : Pt) :
    (nbr b x).card = 4 ↔ Clear b x ∧ ¬boundary x := by
  have h := around_card x
  have bd : rimBit x = false ↔ ¬boundary x := by simp [rimBit,boundary]
  have sub := nbr_sub b x
  constructor
  · intro n
    have eq := Finset.eq_of_subset_of_card_le sub (n.symm ▸ h.1 : (around x).card ≤ (nbr b x).card)
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (nbr b x).card by omega)
    refine ⟨⟨(nbr_iff.mp hy).1,fun z a => ?_⟩,bd.mp (h.2.mp (eq ▸ n))⟩
    have mem : z ∈ around x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩
    exact (nbr_iff.mp (eq.symm ▸ mem : z ∈ nbr b x)).2.1
  · rintro ⟨⟨hx,hall⟩,hb⟩
    have eq : nbr b x = around x := by
      refine Finset.Subset.antisymm sub ?_
      intro y hy
      have a := (Finset.mem_filter.mp hy).2
      exact nbr_iff.mpr ⟨hx,hall y a,a⟩
    rw [eq]; exact h.2.mpr (bd.mpr hb)

def avoid (b : Colour) (x : Pt) : Colour := fun z => region b x z ∧ z ≠ x
def branch (b : Colour) (x y : Pt) := (nbr b x).filter (fun z => Path (avoid b x) y z)
def branches (b : Colour) (x : Pt) := (nbr b x).image (branch b x)
variable {b : Colour} {x y z : Pt}
theorem near_avoid (h : y ∈ nbr b x) : avoid b x y := by
  obtain ⟨hx,hy,a⟩ := nbr_iff.mp h
  exact ⟨.step (.start hx) a hy,by intro t; subst y; unfold adj at a; omega⟩

theorem same_branch (_hy : y ∈ nbr b x) (hz : z ∈ nbr b x) :
    branch b x z = branch b x y ↔ Path (avoid b x) y z := by
  constructor
  · intro e
    have k : z ∈ branch b x z := Finset.mem_filter.mpr ⟨hz,.start (near_avoid hz)⟩
    rw [e] at k
    exact (Finset.mem_filter.mp k).2
  · intro t
    apply Finset.filter_congr
    exact fun _ _ => ⟨fun p => t.extend p,fun p => t.rev.extend p⟩

theorem branch_sum (b : Colour) (x : Pt) :
    (∑ c ∈ branches b x, c.card) = (nbr b x).card := by
  have f : Set.MapsTo (branch b x) ↑(nbr b x) ↑(branches b x) :=
    fun _ h => Finset.mem_image_of_mem _ h
  rw [Finset.card_eq_sum_card_fiberwise f]
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hc
  apply congrArg Finset.card
  apply Finset.filter_congr
  exact fun _ hz => (same_branch hy hz).symm

theorem sizes {c : Finset Pt} (hc : c ∈ branches b x) :
    1 ≤ c.card ∧ c.card ≤ 4 ∧ c ⊆ nbr b x := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hc
  have sub : branch b x y ⊆ nbr b x := Finset.filter_subset _ _
  exact ⟨Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,.start (near_avoid hy)⟩⟩,
    (Finset.card_le_card (sub.trans (nbr_sub b x))).trans (around_card x).1,sub⟩

theorem approach (h : region b x y) (ne : y ≠ x) :
    ∃ a ∈ nbr b x, Path (avoid b x) a y := by
  induction h with
  | start => exact (ne rfl).elim
  | @step k t p e v ih =>
    have ht : avoid b x t := ⟨.step p e v,ne⟩
    by_cases eq : k = x
    · exact ⟨t,nbr_iff.mpr ⟨p.rev.last,v,eq ▸ e⟩,.start ht⟩
    · obtain ⟨a,m,u⟩ := ih eq
      exact ⟨a,m,.step u e ht⟩

theorem size_four (b : Colour) (x : Pt) :
    (∃ c ∈ branches b x, c.card = 4) ↔ Candidate b x x ∧ ¬boundary x := by
  constructor
  · rintro ⟨c,hc,n⟩
    have sub := (sizes hc).2.2
    have le := (Finset.card_le_card (nbr_sub b x)).trans (around_card x).1
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    have four := (four_nbr b x).mp (eq ▸ n)
    refine ⟨⟨.start four.1.1,four.1,?_⟩,four.2⟩
    intro i j hi hj ni nj
    obtain ⟨a,ha,pa⟩ := approach hi ni
    obtain ⟨d,hd,pd⟩ := approach hj nj
    rw [← eq] at ha hd
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hc
    have u := (Finset.mem_filter.mp ha).2
    have v := (Finset.mem_filter.mp hd).2
    exact (pa.rev.extend (u.rev.extend v)).extend pd
  · rintro ⟨⟨_,cl,h⟩,bd⟩
    have four := (four_nbr b x).mpr ⟨cl,bd⟩
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (nbr b x).card by omega)
    refine ⟨branch b x y,Finset.mem_image_of_mem _ hy,?_⟩
    rw [←four]
    apply Finset.card_filter_eq_iff.mpr
    intro z hz
    exact h y z (near_avoid hy).1 (near_avoid hz).1 (near_avoid hy).2 (near_avoid hz).2
end
end GoMap
