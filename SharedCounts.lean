import Straight
import ClauseTools
open Go13
namespace GoMap
noncomputable section
open scoped Classical
variable {b : Colour} {r : Zone b} {x y : Pt}

def RimDuo (r : Zone b) :=
  2 ≤ (users r).card ∧ ∃ x y, InZone r x ∧ InZone r y ∧ adj x y ∧ boundary x ∧ boundary y

def rimDues (b : Colour) := Finset.univ.filter (fun r : Zone b => RimDuo r)
def coreDues (b : Colour) := Finset.univ.filter (fun r : Zone b => 2 ≤ (users r).card ∧ ¬RimDuo r)
def thirdDues (b : Colour) := Finset.univ.filter (fun r : Zone b => (users r).card = 3)
def rimZones (b : Colour) := Finset.univ.filter (fun r : Zone b =>
  ∃ x, InZone r x ∧ boundary x ∧ ¬ isEye b x)
def openZones (b : Colour) := rimZones b \ rimDues b

theorem long_card (b : Colour) : (rimZones b).card = longRim b := by
  rw [longRim,Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply congrArg Finset.card
  apply Finset.ext
  intro r
  rw [rimZones,Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,Subtype.exists,InZone]
  exact ⟨fun ⟨x,⟨h,e⟩,w⟩ => ⟨x,h,e,w⟩,fun ⟨x,h,e,w⟩ => ⟨x,⟨h,e⟩,w⟩⟩

theorem due_sub (b : Colour) : rimDues b ⊆ rimZones b := by
  intro r m
  obtain ⟨_,s,x,y,hx,_,_,bx,_⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,bx,active_not_eye (by omega) hx⟩

theorem open_card (b : Colour) : (openZones b).card + (rimDues b).card = longRim b := by
  rw [openZones,Finset.card_sdiff_of_subset (due_sub b),
    Nat.sub_add_cancel (Finset.card_le_card (due_sub b)),long_card]

theorem shared_cost (b : Colour) : sharedExtra b =
    2*(rimDues b).card + 2*(coreDues b).card + 3*(thirdDues b).card := by
  unfold sharedExtra rimDues coreDues thirdDues
  simp only [Finset.card_filter,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have lim := user_limit r
  by_cases h : RimDuo r
  · have := h.1
    simp only [h,ite_true,not_true_eq_false,and_false,ite_false]
    split <;> omega
  · simp only [h,ite_false,not_false_eq_true,and_true]
    split_ifs <;> omega

theorem only_neighbor (hx : InZone r x) (hy : InZone r y) (a : adj x y)
    (h : (nbr b x).card ≤ 1) : ∀ z, adj x z → z ≠ y → b z := by
  intro z e ne
  by_contra n
  have t := (Finset.one_lt_card (s := nbr b x)).mpr
    ⟨z,nbr_iff.mpr ⟨hx.empty,n,e⟩,y,nbr_iff.mpr ⟨hx.empty,hy.empty,a⟩,ne⟩
  omega
theorem just_two (hx : InZone r x) (hy : InZone r y) (a : adj x y)
    (h : (nbr b x).card ≤ 1) (k : (nbr b y).card ≤ 1) :
    ∀ z, InZone r z → z = x ∨ z = y := by
  have walk {z} (p : Go13.region b x z) : z = x ∨ z = y := by
    induction p with
    | start => exact .inl rfl
    | @step u v _ e n ih =>
      rcases ih with rfl|rfl
      · exact .inr (by_contra fun f => n (only_neighbor hx hy a h v e f))
      · exact .inl (by_contra fun f => n (only_neighbor hy hx (flipAdj a) k v e f))
  exact fun _ hz => walk (hx.reach hz)

theorem small_rim (s : 2 ≤ (users r).card) (h : InZone r x) (bd : boundary x) :
    (nbr b x).card ≤ 1 := by
  have k := degree_users h
  have e : (around x).card ≤ 3 := by
    have : ∀ t : Pt, boundary t → (around t).card ≤ 3 := by native_decide
    exact this x bd
  omega

theorem duo_points (h : RimDuo r) :
    ∃ x y, InZone r x ∧ InZone r y ∧ adj x y ∧ boundary x ∧ boundary y ∧
      ∀ z, InZone r z → z = x ∨ z = y := by
  obtain ⟨s,x,y,hx,hy,a,bx,by'⟩ := h
  exact ⟨x,y,hx,hy,a,bx,by',just_two hx hy a (small_rim s hx bx) (small_rim s hy by')⟩

theorem third_interior (h : (users r).card = 3) (hx : InZone r x) :
    ¬boundary x ∧ (nbr b x).card = 1 := by
  obtain ⟨y,hy,a⟩ := active_adj (by omega) hx
  have p : 0 < (nbr b x).card :=
    Finset.card_pos.mpr ⟨y,nbr_iff.mpr ⟨hx.empty,hy.empty,a⟩⟩
  have k := degree_users hx
  have t := (around_card x).1
  have eq : (around x).card = 4 := by omega
  have bd := (around_card x).2.mp eq
  exact ⟨by simpa [boundary,rimBit] using bd,by omega⟩

theorem third_pair (h : (users r).card = 3) :
    ∃ x y, InZone r x ∧ InZone r y ∧ adj x y ∧ ¬boundary x ∧ ¬boundary y ∧
      ∀ z, InZone r z → z = x ∨ z = y := by
  obtain ⟨x,hx⟩ := zone_point r
  obtain ⟨y,hy,a⟩ := active_adj (by omega) hx
  obtain ⟨bx,cx⟩ := third_interior h hx
  obtain ⟨by',cy⟩ := third_interior h hy
  exact ⟨x,y,hx,hy,a,bx,by',just_two hx hy a cx.le cy.le⟩
end
end GoMap
