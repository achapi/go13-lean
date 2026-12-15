import Marks
open Go13
namespace GoMap
noncomputable section
open scoped Classical
variable {b : Colour} {r : Zone b} {x y a d : Pt} {c : Club b}
def blackNear (b : Colour) (x : Pt) := (around x).filter b

theorem third_bijection (n : (users r).card = 3) (h : InZone r x) :
    ∃ f : Club b → Pt, (∀ c ∈ users r, InClub c (f c)) ∧
      (users r).image f = blackNear b x := by
  have cover (c) (m : c ∈ users r) : ∃ p, adj x p ∧ InClub c p := user_touches m h
  choose! f hf using cover
  refine ⟨f,fun c m => (hf c m).2,?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro z mz
    obtain ⟨c,m,rfl⟩ := Finset.mem_image.mp mz
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hf c m).1⟩,
      (hf c m).2.black⟩
  · have incl : blackNear b x ⊆ around x \ nbr b x := by
      intro z m
      obtain ⟨k,t⟩ := Finset.mem_filter.mp m
      exact Finset.mem_sdiff.mpr ⟨k,fun p => (nbr_iff.mp p).2.1 t⟩
    have sub := Finset.card_le_card incl
    rw [Finset.card_sdiff_of_subset (nbr_sub b x),(third_interior n h).2] at sub
    have inj : Set.InjOn f (users r : Set (Club b)) := by
      intro c m d k e
      exact (hf c m).2.same (e.symm ▸ (hf d k).2)
    rw [Finset.card_image_of_injOn inj,n]
    have := (around_card x).1
    omega

theorem third_owner (n : (users r).card = 3) (h : InZone r x) (ax : adj x a) (ba : b a) :
    ∃ c ∈ users r, InClub c a := by
  obtain ⟨f,t,eq⟩ := third_bijection n h
  have m : a ∈ blackNear b x :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ax⟩,ba⟩
  rw [←eq] at m
  obtain ⟨c,k,rfl⟩ := Finset.mem_image.mp m
  exact ⟨c,k,t _ k⟩

theorem third_unique (n : (users r).card = 3) (h : InZone r x)
    (ax : adj x a) (dx : adj x d) (ha : InClub c a) (hd : InClub c d) : a = d := by
  obtain ⟨f,t,eq⟩ := third_bijection n h
  have pick {p} (e : adj x p) (k : InClub c p) : f c = p := by
    have m : p ∈ blackNear b x :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,k.black⟩
    rw [←eq] at m
    obtain ⟨j,mj,rfl⟩ := Finset.mem_image.mp m
    rw [k.same (t j mj)]
  exact (pick ax ha).symm.trans (pick dx hd)

theorem active_unmarked (m : c ∈ users r) : ¬Marked c := by
  have k := (Finset.mem_filter.mp m).2.1
  exact fun h => (by omega : eyeCount c ≠ 2) h.2.1

theorem club_step (ha : InClub c a) (e : adj a d) (hd : b d) : InClub c d :=
  ⟨hd,((owner_eq ha.black hd).mpr (.step (.start ha.black) e hd)).symm.trans ha.choose_spec⟩
end
end GoMap
