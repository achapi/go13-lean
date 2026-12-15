import SharedCounts
import Double
open Go13
namespace GoMap
noncomputable section
open scoped Classical
open GoMap.Lattice
variable {b : Colour} {p x y : Pt} {c : Club b}
def Marked (c : Club b) := contactCount c = 2 ∧ eyeCount c = 2 ∧ doubleCount c = 1
def marked (b : Colour) := Finset.univ.filter (fun c : Club b => Marked c)

theorem mark_total (b : Colour) :
    total (groups (allowance (b := b))) Go13.Group.mark = ((marked b).card : ℤ) := by
  rw [groups_total,marked,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (if (contactCount c : ℤ) = 2 ∧ (eyeCount c : ℤ) = 2 ∧ (doubleCount c : ℤ) = 1
    then (1:ℤ) else 0) = ((if Marked c then 1 else 0 : ℕ) : ℤ)
  unfold Marked
  split_ifs <;> simp <;> omega

theorem paid_corner (h : Marked c) :
    ∃ p x y, credit p c = 1 ∧ isEye b x ∧ isEye b y ∧ adj p x ∧ adj p y ∧
      horiz p x ∧ ¬horiz p y := by
  have he : ∃ i, 0 < cornersPaid c i := by
    by_contra n
    have z : doubleCount c = 0 := Finset.sum_eq_zero fun i _ =>
      Nat.eq_zero_of_not_pos (fun pos => n ⟨i,pos⟩)
    exact (by decide : (0 : Nat) ≠ 1) (z.symm.trans h.2.2)
  obtain ⟨i,pos⟩ := he
  have geom : ∀ i, horiz (left i 0) (right i 0) ∧ horiz (right i 0) (left i 0) ∧
      horiz (left i 1) (right i 1) ∧ horiz (right i 1) (left i 1) ∧
      ¬horiz (left i 0) (left i 1) ∧ ¬horiz (left i 1) (left i 0) ∧
      ¬horiz (right i 0) (right i 1) ∧ ¬horiz (right i 1) (right i 0) := by native_decide
  obtain ⟨ab,ba,de,ed,ad,da,be,eb⟩ := geom i
  obtain ⟨ab',de',ad',be'⟩ := rows_adj i
  unfold cornersPaid at pos
  split at pos
  · rename_i k
    have pick {u v : Pt} (t : 0 < credit u c + credit v c) : credit u c = 1 ∨ credit v c = 1 := by
      have := unit_credit c u
      have := unit_credit c v
      omega
    rcases opposite k with ⟨a,b',d,e⟩|⟨a,b',d,e⟩
    · simp only [rowStone,a,d.1,ite_true,ite_false] at pos
      rcases pick pos with l|l
      · exact ⟨_,_,_,l,b',d,ab',ad',ab,ad⟩
      · exact ⟨_,_,_,l,d,b',flipAdj de',flipAdj be',ed,eb⟩
    · simp only [rowStone,a.1,d,ite_true,ite_false] at pos
      rcases pick pos with l|l
      · exact ⟨_,_,_,l,a,e,flipAdj ab',be',ba,be⟩
      · exact ⟨_,_,_,l,e,a,de',flipAdj ad',de,da⟩
  · omega

theorem credit_club (h : credit p c = 1) : InClub c p := by
  unfold credit at h
  split at h
  · rename_i t
    split at h
    · exact ⟨t,by assumption⟩
    · contradiction
  · contradiction

local instance nearbyOnly (s : Finset Pt) (P : Pt → Prop) [DecidablePred P] :
    Decidable (∀ x ∈ s, P x) := Finset.decidableDforallFinset
theorem turn_neighbor : ∀ p, ∀ x ∈ around p, ∀ y ∈ around p,
    horiz p x → ¬horiz p y → ∀ z ∈ around p, z ≠ x → z ≠ y →
    ∃ w : Pt, adj z w ∧ w ≠ p ∧ (adj x w ∨ adj y w) := by native_decide

structure Spot (c : Club b) (p x y : Pt) : Prop where
  stone : InClub c p
  east : isEye b x
  south : isEye b y
  px : adj p x
  py : adj p y
  horizontal : horiz p x
  vertical : ¬horiz p y
  alone : ∀ z, adj p z → ¬b z
  other : ∀ z, adj p z → z ≠ x → z ≠ y → ¬isEye b z

theorem marked_spot (h : Marked c) : ∃ p x y, Spot c p x y := by
  obtain ⟨p,x,y,l,hx,hy,px,py,ex,ey⟩ := paid_corner h
  have ne : x ≠ y := fun k => ey (k ▸ ex)
  have a := touch_link c hx (flipAdj px) l
  have d := touch_link c hy (flipAdj py) l
  have low (z) (m : p ∈ linked c z) : 0 < touches c z := by
    rw [←linked_card]; exact Finset.card_pos.mpr ⟨_,m⟩
  have tx := low x a
  have ty := low y d
  have add : touches c x + touches c y ≤ contactCount c := by
    have t := Finset.sum_le_sum_of_subset_of_nonneg (f := touches c)
      (Finset.subset_univ ({x,y} : Finset Pt)) (fun _ _ _ => Nat.zero_le _)
    rwa [Finset.sum_pair ne] at t
  have cnt := h.1
  have unique {u w : Pt} (hu : isEye b u) (pu : adj p u) (t : touches c u ≤ 1)
      (wu : adj u w) (nw : w ≠ p) (k : credit w c = 1) : False := by
    have big := (Finset.one_lt_card (s := linked c u)).mpr
      ⟨w,touch_link c hu wu k,p,touch_link c hu (flipAdj pu) l,nw⟩
    rw [linked_card] at big
    omega
  refine ⟨p,x,y,credit_club l,hx,hy,px,py,ex,ey,?_,?_⟩
  · intro z pz bz
    have near (u) (e : adj p u) : u ∈ around p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
    obtain ⟨w,zw,nw,edge⟩ := turn_neighbor p x (near _ px) y (near _ py) ex ey z (near _ pz)
      (fun e => hx.1 (e ▸ bz)) (fun e => hy.1 (e ▸ bz))
    have bw : b w := edge.elim (hx.2 _) (hy.2 _)
    have cz := (same_credit c (credit_club l).black bz pz).symm.trans l
    have cw := (same_credit c bz bw zw).symm.trans cz
    exact edge.elim (fun e => unique hx px (by omega) e nw cw)
      (fun e => unique hy py (by omega) e nw cw)
  · intro z pz nx ny ez
    have tz := low z (touch_link c ez (flipAdj pz) l)
    have t : (touched c).card = 2 := (as_card c).symm.trans h.2.1
    have sub : ({x,y} : Finset Pt) ⊆ touched c := by
      simp [Finset.insert_subset_iff,touched,tx,ty]
    have eq := Finset.eq_of_subset_of_card_le sub (by simp [ne,t])
    have mz : z ∈ touched c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,tz⟩
    rw [←eq] at mz
    simp [nx,ny] at mz

theorem Spot.singleton (s : Spot c p x y) {z} (m : InClub c z) : z = p := by
  have path := s.stone.connect m
  clear m
  induction path with
  | start => rfl
  | step _ e k ih => exact (s.alone _ (ih ▸ e) k.black).elim
end
end GoMap
