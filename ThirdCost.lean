import Fringe
open Go13
namespace GoMap.X
noncomputable section
open scoped Classical
variable {b : Colour} {r : Zone b} {x y : Pt} {c : Club b}

theorem other_black (t : (users r).card = 3) (hx : InZone r x) (hy : InZone r y)
    (xy : adj x y) : ∀ z, adj x z → z ≠ y → b z :=
  only_neighbor hx hy xy (third_interior t hx).2.le

theorem end_owner (t : (users r).card = 3) (hx : InZone r x) (hy : InZone r y)
    (xy : adj x y) :
    ∃ c ∈ users r, InClub c (cap x y) ∧ InClub c (cap y x) := by
  obtain ⟨a,ne,k,_⟩ := shape xy (third_interior t hx).1 (third_interior t hy).1
  obtain ⟨c,m,hc⟩ := third_owner t hx a (other_black t hx hy xy _ a ne)
  refine ⟨c,m,hc,?_⟩
  obtain ⟨w,yw,cw⟩ := user_touches m hy
  suffices w = cap y x by rwa [←this]
  by_contra n
  obtain ⟨z,xz,zy,nz,wz⟩ := k w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yw⟩)
    (fun e => hx.empty (e ▸ cw.black)) n
  exact nz (third_unique t hx xz a (club_step cw wz (other_black t hx hy xy z xz zy)) hc)

def reserved (r : Zone b) := (slots b).filter (fun e => InZone r e.1)
theorem earned {e : Slot} (t : (users r).card = 3) (hx : InZone r x) (hy : InZone r y)
    (xy : adj x y) (hc : InClub c (cap x y)) (m : e ∈ fringe x y) :
    e ∈ reserved r ∨ e.2 ∈ touched c := by
  have k := shape xy (third_interior t hx).1 (third_interior t hy).1
  obtain ⟨eq,d,a,v,ae,ve,na,nv,ne,ce⟩ := k.2.2.2.1 e m
  have ba := other_black t hx hy xy _ a na
  have bv := other_black t hx hy xy _ v nv
  have empty : ¬b e.2 := by
    intro blk
    have i := club_step (c := owner ba) ⟨ba,rfl⟩ ae blk
    have j := club_step i (flipAdj ve) bv
    exact ne (third_unique t hx a v ⟨ba,rfl⟩ j)
  by_cases eye : isEye b e.2
  · right
    have one : credit (cap x y) c = 1 := by simp [credit,hc.black,hc.choose_spec]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [←linked_card]
    exact Finset.card_pos.mpr ⟨_,touch_link c eye (flipAdj ce) one⟩
  · left
    have p : InZone r e.1 := eq.symm ▸ hx
    have clear : ¬paint b e.1 := not_or.mpr ⟨p.empty,active_not_eye (by omega) p⟩
    exact Finset.mem_filter.mpr ⟨slot_mem.mpr ⟨d,clear,not_or.mpr ⟨empty,eye⟩,ba,bv⟩,p⟩

theorem reserve_three (t : (users r).card = 3) : 3 ≤ (reserved r).card := by
  obtain ⟨x,y,hx,hy,xy,nx,ny,_⟩ := third_pair t
  obtain ⟨c,m,hc,kc⟩ := end_owner t hx hy xy
  let f := fringe x y ∪ fringe y x
  have card : f.card = 4 := (shape xy nx ny).2.2.2.2.1
  have inj : Set.InjOn Prod.snd (f : Set Slot) :=
    Finset.card_image_iff.mp ((shape xy nx ny).2.2.2.2.2.trans card.symm)
  have lost : (f \ reserved r).card ≤ (touched c).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro e em
      obtain ⟨mem,not⟩ := Finset.mem_sdiff.mp em
      rcases Finset.mem_union.mp mem with u|u
      · exact (earned t hx hy xy hc u).resolve_left not
      · exact (earned t hy hx (flipAdj xy) kc u).resolve_left not
    · exact inj.mono (fun _ h => (Finset.mem_sdiff.mp h).1)
  have n : (touched c).card < 2 := by
    rw [show (touched c).card = eyeCount c from (as_card c).symm]
    exact (Finset.mem_filter.mp m).2.1
  have : f.card ≤ (f \ reserved r).card + (reserved r).card := Finset.card_le_card_sdiff_add_card
  omega

def setAside (b : Colour) := (thirdDues b).biUnion reserved
theorem separate_reserves (b : Colour) : 3*(thirdDues b).card ≤ (setAside b).card := by
  have dis : (↑(thirdDues b) : Set (Zone b)).PairwiseDisjoint reserved := by
    intro r _ s _ ne
    apply Finset.disjoint_left.mpr
    intro e a d
    obtain ⟨_,⟨h,f⟩⟩ := Finset.mem_filter.mp a
    obtain ⟨_,⟨k,g⟩⟩ := Finset.mem_filter.mp d
    exact ne (f.symm.trans g)
  rw [setAside,Finset.card_biUnion dis,mul_comm,← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum (fun _ m => reserve_three (Finset.mem_filter.mp m).2)

theorem reserve_unmarked {e : Slot} (m : e ∈ setAside b) (he : InClub c (across e)) :
    ¬Marked c := by
  obtain ⟨r,hr,k⟩ := Finset.mem_biUnion.mp m
  obtain ⟨u,h⟩ := Finset.mem_filter.mp k
  have near : ∀ q ∈ diags, adj q.1 (across q) := by native_decide
  obtain ⟨d,hd,v⟩ := third_owner (Finset.mem_filter.mp hr).2 h
    (near _ (slot_mem.mp u).diag) he.black
  rw [he.same v]
  exact active_unmarked hd
end
end GoMap.X
