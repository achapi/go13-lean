import Mathlib.Data.Fintype.Card
import ClauseTools
namespace Go13.Encode
def eyeRows (p : Pt) := gateRows (M p) (neg (B p) :: (ns p).map B)
def wireRows (p : Pt) : Rows :=
  (if boundary p then [[neg (B p),(W p,true)]] else []) ++
  ((points.filter (fun q => decide (near8 p q ∧ p ≠ q))).map
    (fun q => [(W p,false),neg (B q),(W q,true)]))
def front := points.flatMap eyeRows ++ points.flatMap wireRows

variable {b : Colour} {a : Val}
theorem front_ok (h : Basic b a) : good a front := by
  rw [front,app]
  constructor
  · apply flat
    intro p _
    apply gate_ok
    rw [h.eye,List.forall_mem_cons,neg_iff,stone_ok h,map_ok h]
    simp only [isEye,ns_spec]
  · apply flat
    intro p _
    rw [wireRows,app]
    constructor
    · split
      · rename_i d
        rw [one,cons,last,neg_iff,stone_ok h]
        exact or_iff_not_imp_left.mpr fun t => (h.wired p).mpr (.edge p (not_not.mp t) d)
      · simp [good]
    · intro r m
      obtain ⟨q,k,rfl⟩ := List.mem_map.mp m
      have near := (of_decide_eq_true (List.mem_filter.mp k).2).1
      rw [cons,cons,last,neg_iff,stone_ok h]
      by_cases t : a (W p) = true
      · by_cases s : b q
        · exact .inr (.inr ((h.wired q).mpr (.step ((h.wired p).mp t) near s)))
        · exact .inr (.inl s)
      · exact .inl (Bool.eq_false_iff.mpr t)

def whiteVar (base r : Nat) (p : Pt) (j : Nat) := base + (169*r+idx p)*8 + j
def blackVar (base : Nat) (p : Pt) (j : Nat) := base + 2848 + idx p * 6 + j
def ds (p : Pt) := points.filter (fun q => decide (q ∈ diagonal p))
def omissions (p : Pt) :=
  if (ds p).length == 4 then (ds p).map (fun q => (ds p).erase q) else [ds p]
theorem omit_ok : ∀ p : Pt, ∀ d ∈ omissions p, ∃ t ∈ choices p, ∀ z ∈ t, z ∈ d := by
  native_decide
def whitePair (base r : Nat) (p q : Pt) :=
  (List.range 8).flatMap fun j => equalRows [B p,B q] (whiteVar base r p j) (whiteVar base r q j)
def force (base r : Nat) (p : Pt) (d : List Pt) : Rows :=
  (List.range 8).map fun j =>
    ((p :: ns p ++ d).map B) ++ [(whiteVar base r p j,(varId p).testBit j)]
def whiteRows (base : Nat) : Rows :=
  [0,1].flatMap fun r => points.flatMap fun p =>
    ((ns p).filter (fun q => decide (idx p < idx q))).flatMap (whitePair base r p) ++
    (if parity p = r then (omissions p).flatMap (force base r p) else [])
def blackRows (base : Nat) : Rows :=
  points.flatMap fun p =>
    (points.filter (fun q => decide (near8 p q ∧ idx p < idx q))).flatMap fun q =>
      (List.range 6).flatMap fun j =>
        equalRows [neg (B p),neg (B q)] (blackVar base p j) (blackVar base q j)

structure Labels (b : Colour) (lab : Pt → Nat) (wl : Nat → Pt → Nat) : Prop where
  same : ∀ r p q, adj p q → ¬b p → ¬b q → wl r p = wl r q
  forced : ∀ p, LocalClear b p → wl (parity p) p = varId p
  stable : constant8 b lab
structure Bits (base : Nat) (lab : Pt → Nat) (wl : Nat → Pt → Nat) (a : Val) : Prop where
  white : ∀ r, r < 2 → ∀ p j, j < 8 → a (whiteVar base r p j) = (wl r p).testBit j
  black : ∀ p j, j < 6 → a (blackVar base p j) = (lab p).testBit j

variable {base : Nat} {lab : Pt → Nat} {wl : Nat → Pt → Nat}
theorem white_ok (h : Basic b a) (l : Labels b lab wl) (t : Bits base lab wl a) :
    good a (whiteRows base) := by
  apply flat
  intro r hr
  have bound : r < 2 := by simp at hr; omega
  apply flat
  intro p _
  rw [app]
  constructor
  · apply flat
    intro q hq
    have e := (ns_spec p q).mp (List.mem_filter.mp hq).1
    apply flat
    intro j hj
    apply equal_ok
    intro bad
    rw [cons,last,stone_ok h,stone_ok h] at bad
    have same := l.same r p q e (fun y => bad (.inl y)) (fun y => bad (.inr y))
    rw [t.white r bound _ _ (List.mem_range.mp hj),t.white r bound _ _ (List.mem_range.mp hj),same]
  · split
    · rename_i eq
      apply flat
      intro d hd row m
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
      rw [disj,last]
      apply or_iff_not_imp_left.mpr
      intro bad
      have f := (no_stone h _).mp bad
      have cl : LocalClear b p := by
        obtain ⟨u,k,s⟩ := omit_ok p d hd
        refine ⟨⟨f p (by simp),fun y hy => f y ?_⟩,u,k,fun z hz => f z ?_⟩
        · simp [(ns_spec p y).mpr hy]
        · simp [s z hz]
      change a (whiteVar base r p j) = _
      rw [t.white r bound _ _ (List.mem_range.mp hj),←eq,l.forced p cl]
    · simp [good]

theorem black_ok (h : Basic b a) (l : Labels b lab wl) (t : Bits base lab wl a) :
    good a (blackRows base) := by
  apply flat
  intro p _
  apply flat
  intro q hq
  have e := (of_decide_eq_true (List.mem_filter.mp hq).2).1
  apply flat
  intro j hj
  apply equal_ok
  intro bad
  rw [cons,last,neg_iff,neg_iff,stone_ok h,stone_ok h] at bad
  have eq := l.stable p q (not_not.mp (fun y => bad (.inl y)))
    (not_not.mp (fun y => bad (.inr y))) e
  rw [t.black _ _ (List.mem_range.mp hj),t.black _ _ (List.mem_range.mp hj),eq]
end Go13.Encode
