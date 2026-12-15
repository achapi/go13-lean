import Shared
open Go13
namespace GoMap
noncomputable section
open scoped Classical
open GoMap.Lattice
variable {b : Colour} {r : Zone b} {v x y : Pt}

theorem zone_point (r : Zone b) : ∃ x, InZone r x := by
  obtain ⟨⟨x,h⟩,e⟩ := Quotient.exists_rep r
  exact ⟨x,h,e⟩

theorem active_not_eye (act : 0 < (users r).card) (hx : InZone r x) : ¬isEye b x := by
  obtain ⟨c,m⟩ := Finset.card_pos.mp act
  obtain ⟨_,_,p,z,hp,eye,_,eq,no⟩ := Finset.mem_filter.mp m
  intro h
  have e := zone_single h (hx.reach ⟨eye.1,eq⟩)
  exact no (e.symm ▸ h)

theorem active_adj (act : 0 < (users r).card) (hx : InZone r x) :
    ∃ y, InZone r y ∧ adj x y := by
  by_contra n
  apply active_not_eye act hx
  refine ⟨hx.empty,?_⟩
  intro y e
  by_contra hy
  exact n ⟨y,hx.step e hy,e⟩

theorem degree_users (h : InZone r x) :
    (users r).card + (nbr b x).card ≤ (around x).card := by
  have take : ∀ c ∈ users r, ∃ y, adj x y ∧ InClub c y :=
    fun _ m => user_touches m h
  choose! f hf using take
  have inj : Set.InjOn f (users r : Set (Club b)) := by
    intro c m d n e
    exact (hf c m).2.same (e.symm ▸ (hf d n).2)
  have sub : Set.MapsTo f (users r : Set (Club b)) ↑(around x \ nbr b x) := by
    intro c m
    obtain ⟨e,p⟩ := hf c m
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,
      fun k => (nbr_iff.mp k).2.1 p.black⟩
  have t := Finset.card_le_card_of_injOn f sub inj
  have incl := nbr_sub b x
  rw [Finset.card_sdiff_of_subset incl] at t
  have := Finset.card_le_card incl
  omega

theorem user_limit (r : Zone b) : (users r).card ≤ 3 := by
  by_cases pos : 0 < (users r).card
  · obtain ⟨x,hx⟩ := zone_point r
    obtain ⟨y,hy,e⟩ := active_adj pos hx
    have := degree_users hx
    have := (around_card x).1
    have := Finset.card_pos.mpr (show (nbr b x).Nonempty from ⟨y,nbr_iff.mpr ⟨hx.empty,hy.empty,e⟩⟩)
    omega
  · omega

def fixedCoord (horizontal : Bool) (p : Pt) :=
  if horizontal then p.val / 13 else p.val % 13
theorem parallel_coord : ∀ x y, adj x y →
    fixedCoord (decide (horiz x y)) x = fixedCoord (decide (horiz x y)) y := by native_decide

theorem same_axis (s : 2 ≤ (users r).card) (hv : InZone r v)
    (hx : InZone r x) (hy : InZone r y) (a : adj v x) (e : adj v y) :
    horiz v x ↔ horiz v y :=
  ⟨fun h => by_contra fun n => no_bend s hv hx hy a e h n,
    fun h => by_contra fun n => no_bend s hv hy hx e a h n⟩

theorem straight (s : 2 ≤ (users r).card) (hx : InZone r x) (hy : InZone r y)
    (e : adj x y) : ∀ z, InZone r z →
      fixedCoord (decide (horiz x y)) x = fixedCoord (decide (horiz x y)) z := by
  let dir := decide (horiz x y)
  have aux {z} (t : Go13.region b x z) : InZone r z ∧ fixedCoord dir x = fixedCoord dir z ∧
      ∀ w, InZone r w → adj z w → dir = decide (horiz z w) := by
    induction t with
    | start =>
      refine ⟨hx,rfl,fun w hw a => ?_⟩
      simp only [dir,same_axis s hx hy hw e a]
    | @step u z _ a n ih =>
      obtain ⟨hu,eq,h⟩ := ih
      have hz := hu.step a n
      have orient := h z hz a
      refine ⟨hz,eq.trans ?_,fun w hw f => ?_⟩
      · rw [orient]; exact parallel_coord _ _ a
      · have flip : horiz u z ↔ horiz z u := eq_comm
        simp only [orient,flip,same_axis s hz hu hw (flipAdj a) f]
  exact fun _ hz => (aux (hx.reach hz)).2.1

theorem shared_straight (s : 2 ≤ (users r).card) :
    ∃ axis : Bool, ∃ i, ∀ z, InZone r z → fixedCoord axis z = i := by
  obtain ⟨x,hx⟩ := zone_point r
  obtain ⟨y,hy,e⟩ := active_adj (by omega) hx
  exact ⟨decide (horiz x y),_,fun z hz => (straight s hx hy e z hz).symm⟩
end
end GoMap
