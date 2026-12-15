import PatternChoice
open Go13
namespace GoMap
noncomputable section
open scoped Classical

def blackEdges (b : Colour) := Finset.univ.filter fun v => 2 ≤ endCount v (color b)
theorem port_count : ∀ v, (ports v).card = if (fan v).card = 3 then 2 else 0 := by native_decide

theorem edge_limit (b : Colour) : 2*(blackEdges b).card + changes b ≤ 2*rim b := by
  rw [←endpoints,blackEdges,Finset.card_filter,Finset.mul_sum,changes,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  have law := of_decide_eq_true (law_rim v (color b))
  rw [port_count] at law
  unfold w z
  unfold rimW turn at *
  split_ifs at * <;> omega

/-- For a rim edge, the two payment positions are one step beyond its two
ends, shifted one step inwards. Positions outside the board are omitted. -/
def targetPos (v : Corner) (forward : Bool) : Option Pt :=
  let x := v.val % 14
  let y := v.val / 14
  let make (u j : ℕ) (horizontal : Bool) :=
    if (if forward then u ≤ 11 else 2 ≤ u) then
      let i := if forward then u+1 else u-2
      some (if horizontal then point (i,j) else point (j,i))
    else none
  if y = 0 ∨ y = 13 then make x (if y = 0 then 1 else 11) true
  else if x = 0 ∨ x = 13 then make y (if x = 0 then 1 else 11) false
  else none

def edgePool (b : Colour) := blackEdges b ×ˢ (Finset.univ : Finset Bool)
def coveredEnd {b : Colour} (c : Club b) :=
  ∃ e ∈ edgePool b, ∃ p, targetPos e.1 e.2 = some p ∧ InClub c p
def edgeMarks (b : Colour) := (unpicked b).filter coveredEnd
def insideMarks (b : Colour) := (unpicked b).filter (fun c => ¬coveredEnd c)
theorem edge_cost (b : Colour) :
    ((edgeMarks b).card : ℤ) ≤ 2*((rim b : ℤ)-((changes b/2 : ℕ) : ℤ)) := by
  have pick (c) (m : c ∈ edgeMarks b) :
      ∃ e ∈ edgePool b, ∃ p, targetPos e.1 e.2 = some p ∧ InClub c p :=
    (Finset.mem_filter.mp m).2
  generalize eqPool : edgePool b = pool at pick
  choose! f hf using pick
  have h : (edgeMarks b).card ≤ pool.card := by
    apply Finset.card_le_card_of_injOn f
    · intro c m
      change f c ∈ pool
      change c ∈ edgeMarks b at m
      have hc := hf c m
      exact hc.left
    intro c mc d md eq
    obtain ⟨p,pe,pc⟩ := (hf c mc).2
    obtain ⟨q,qe,qd⟩ := (hf d md).2
    rw [eq,qe] at pe
    exact pc.same (Option.some.inj pe ▸ qd)
  rw [←eqPool] at h
  have sz : (edgePool b).card = (blackEdges b).card * 2 := by simp [edgePool]
  have := edge_limit b
  have := even_changes b
  omega

theorem partition_marks (b : Colour) :
    total (groups (allowance (b := b))) Go13.Group.mark =
    ((rimMarks b).card : ℤ) + (xMarks b).card + (insideMarks b).card +
      (edgeMarks b).card + (patternMarks b).card := by
  rw [mark_total]
  have a := split_marks b
  have u : (patternMarks b).card + (unpicked b).card = (vacantMarks b).card :=
    Finset.card_filter_add_card_filter_not pickedBy
  have v : (edgeMarks b).card + (insideMarks b).card = (unpicked b).card :=
    Finset.card_filter_add_card_filter_not coveredEnd
  omega
end
end GoMap
