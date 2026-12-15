import InteriorPaid
import RimPayment
import CompleteSAT
import Upper
namespace Go13
open GoMap
/-- Interior accounting for a potential counterexample. -/
def Geometry : Prop :=
  ∀ b : Colour, ∀ [DecidablePred b], Perfect b → Count b ≤ 55 →
    ((insideMarks b).card : ℤ) + starCost b ≤ interiorBudget b

theorem semantic_reduction {b : Colour} [DecidablePred b]
    (geo : Geometry) (hp : Perfect b) (few : Count b ≤ 55) :
    ∃ xs : List Nat, 4 ≤ xs.length ∧ xs.length ≤ 12 ∧
      Conditions b xs (rimLabel b) (whiteLabel b) := by
  obtain ⟨d,h⟩ := routing_correct (b := b) ⟨pay_rim b,geo b hp few⟩
  let s := statistics b (allocate b d)
  have c : s.Counts (Count b) := board_counts b (allocate b d)
  have a : s.Allocation := assigned hp h
  have loc : Locations b s.patterns := h.locations
  obtain ⟨lo,hi,budget⟩ := s.range_cost c a (packed loc) few
  have pos : 0 < d.patterns.length := Nat.lt_of_lt_of_le (by decide : 0 < 4) lo
  have loss : (rootCount b : Int) - classCount b ≤ s.t - s.q - 1 := rim_bound h.locations pos
  have bound := loss_bound b
  have bc : s.bc = corners b := rfl
  have sq : s.a = squares b := rfl
  have star : s.star = starCost b := rfl
  refine ⟨s.patterns,lo,hi,few,loc,stable,?_,fun p m drop => black_clause hp m drop,
    fun _ _ _ e x y => white_same e x y,fun _ t => white_forced hp t⟩
  unfold Stats.cost Stats.K at budget
  omega

/-- Consequence of all nine SAT refutations, independent of Geometry. -/
theorem sat_limit {b : Colour} [DecidablePred b] (hp : Perfect b) (few : Count b ≤ 55)
    {xs : List Nat} (loc : Locations b xs) {r : Nat} (w : Encode.Winner xs r) :
    xs.length ≤ Encode.expense (Encode.orient b r) + 3 := by
  classical
  by_contra bad
  have lo : 4 ≤ xs.length := by omega
  have hi := Rim.bound (packed loc)
  have finalFew : Count (Encode.orient b r) ≤ 55 := (Encode.moved_count w.1).trans_le few
  obtain ⟨aux,rest⟩ := Encode.encode_aux lo hi rfl w.1 loc.ordered finalFew (by omega)
  exact Encode.residual_unsat lo hi hp w loc (by omega) aux rest

/-- Once the geometric accounting is available, the SAT proof needs no extra premise. -/
theorem lower_of_geometry (geo : Geometry)
    (b : Colour) [DecidablePred b] (hp : Perfect b) : 56 ≤ Count b := by
  classical
  by_cases h : Count b ≤ 55
  · obtain ⟨s,hs,heavy⟩ := Encode.most_expensive b
    have hp' := Encode.perfect_move hs hp
    have few : Count (Encode.orient b s) ≤ 55 := (Encode.moved_count hs).trans_le h
    obtain ⟨xs,lo,hi,t⟩ := semantic_reduction geo hp' few
    obtain ⟨r,w⟩ := Encode.winner xs
    have small := (sat_limit hp' few t.sites w).trans (Nat.add_le_add_right (heavy r w.1) 3)
    have cost : Encode.expense (Encode.orient b s) ≤ xs.length - 4 := t.expense
    omega
  · omega

def Minimum (n : Nat) : Prop :=
  (∃ b : Colour, ∃ inst : DecidablePred b, Perfect b ∧ @Count b inst = n) ∧
  (∀ b : Colour, ∀ [DecidablePred b], Perfect b → n ≤ Count b)

/-- Conditional theorem. The geometric bound is an explicit hypothesis. -/
theorem minimum_of_geometry (geo : Geometry) : Minimum 56 :=
  ⟨⟨board,inferInstance,upper⟩,fun b _ good => lower_of_geometry geo b good⟩

theorem geometry : Geometry := fun _ _ hp _ => GoMap.Sweep.interior_paid hp

/-- Every perfect 13×13 board needs at least 56 stones. -/
theorem lower (b : Colour) [DecidablePred b] (hp : Perfect b) : 56 ≤ Count b :=
  lower_of_geometry geometry b hp

/-- Exact minimum, including the verified witness and the universal lower bound. -/
theorem minimum : Minimum 56 := minimum_of_geometry geometry

#print axioms GoMap.Sweep.interior_paid
#print axioms lower
#print axioms minimum
#check GoMap.board_counts
#check GoMap.capacity
#check GoMap.pay_rim
#print axioms GoMap.pay_rim
#check GoMap.marked_spot
#check GoMap.cross_budget
#check GoMap.edge_cost
#check GoMap.choose_patterns
#check GoMap.routing_correct
#print axioms GoMap.routing_correct
#check GoMap.shared_straight
#check GoMap.third_pair
#check GoMap.shared_cost
#check GoMap.rim_bound
#print axioms GoMap.shared_straight
#print axioms GoMap.rim_bound
#check GoMap.eye_budget
#check GoMap.actual_shape
#print axioms GoMap.actual_shape
#check sat_limit
#print axioms sat_limit
#check Encode.small_ok
#check Encode.winner
#check Encode.perfect_move
#check Encode.split_file
#check Encode.encode_aux
#print axioms Encode.encode_aux
#check Encode.restore
#check Encode.residual_unsat
#print axioms GoMap.board_counts
#print axioms Encode.restore
#check GoMap.reach_iff
#check GoMap.board_euler
#check GoMap.cycle_bound
#check Stats.euler_equation
#print axioms GoMap.Mask.euler
#print axioms GoMap.board_euler
#print axioms Stats.counted
#print axioms upper
#print axioms Rim.bound
#print axioms cases_unsat
#print axioms minimum_of_geometry
end Go13
#check Go13.board_matches_file
#check Go13.safety_iff_eyes
#check Go13.candidates_clique
#check Go13.upper
#check Go13.cases_unsat
#check Go13.minimum_of_geometry
#check Go13.minimum
