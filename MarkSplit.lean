import ThirdCost
open Go13
namespace GoMap
noncomputable section
open scoped Classical
variable {b : Colour}
def onRim (c : Club b) := ∃ p, InClub c p ∧ boundary p
def byCross (c : Club b) := ∃ e ∈ X.slots b, InClub c (X.across e)
def rimMarks (b : Colour) := (marked b).filter onRim
def offRim (b : Colour) := (marked b).filter (fun c => ¬onRim c)
def xMarks (b : Colour) := (offRim b).filter byCross
def vacantMarks (b : Colour) := (offRim b).filter (fun c => ¬byCross c)

theorem cross_budget (b : Colour) :
    (xMarks b).card + 3*(thirdDues b).card ≤ 2*crosses (paint b) := by
  have find (c) (mc : c ∈ xMarks b) : ∃ e ∈ X.slots b, InClub c (X.across e) :=
    (Finset.mem_filter.mp mc).2
  choose! f hf using find
  have incl : X.setAside b ⊆ X.slots b := by
    intro e m
    obtain ⟨_,_,k⟩ := Finset.mem_biUnion.mp m
    exact (Finset.mem_filter.mp k).1
  have room : (xMarks b).card ≤ (X.slots b \ X.setAside b).card := by
    apply Finset.card_le_card_of_injOn f
    · intro c mc
      obtain ⟨a,h⟩ := hf c mc
      have mm := (Finset.mem_filter.mp (Finset.mem_filter.mp mc).1).1
      exact Finset.mem_sdiff.mpr ⟨a,fun k => X.reserve_unmarked k h (Finset.mem_filter.mp mm).2⟩
    · intro c hc d hd eq
      exact (hf c hc).2.same (eq.symm ▸ (hf d hd).2)
  rw [Finset.card_sdiff_of_subset incl] at room
  have := Finset.card_le_card incl
  have := X.slots_bound b
  have := X.separate_reserves b
  omega

theorem split_marks (b : Colour) :
    (marked b).card = (rimMarks b).card + (xMarks b).card + (vacantMarks b).card := by
  have t : (rimMarks b).card + (offRim b).card = (marked b).card :=
    Finset.card_filter_add_card_filter_not onRim
  have k : (xMarks b).card + (vacantMarks b).card = (offRim b).card :=
    Finset.card_filter_add_card_filter_not byCross
  omega

def site (i : ℕ) := point (Rim.pattern i).x
def pickedBy (c : Club b) := ∃ i < 80, Matches b i ∧ InClub c (site i)
def patternMarks (b : Colour) := (vacantMarks b).filter pickedBy
def unpicked (b : Colour) := (vacantMarks b).filter (fun c => ¬pickedBy c)

theorem unique_z : ∀ i j : Fin 80, (Rim.pattern i.val).z = (Rim.pattern j.val).z →
    site i.val = site j.val ∨
    ∃ a ∈ (Rim.pattern i.val).cells, ∃ d ∈ (Rim.pattern j.val).cells,
      a.1 = d.1 ∧ a.2 ≠ d.2 := by native_decide

theorem different_z {i j} (hi : i < 80) (hj : j < 80) (mi : Matches b i) (mj : Matches b j)
    (ne : site i ≠ site j) : (Rim.pattern i).z ≠ (Rim.pattern j).z := by
  intro eq
  obtain ⟨a,ha,d,hd,e,n⟩ := (unique_z ⟨i,hi⟩ ⟨j,hj⟩ eq).resolve_left ne
  exact n ((mi _ ha).symm.trans ((congrArg (cellCode b) e).trans (mj _ hd)))
end
end GoMap
