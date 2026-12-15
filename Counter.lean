import ClauseTools
import Mathlib.Data.Finset.Max
namespace Go13.Encode
def litValue (a : Val) (l : Lit) := a l.1 == l.2
def weight (a : Val) (xs : Row) := xs.countP (litValue a)
theorem lit_spec (a : Val) (l : Lit) : litValue a l = true ↔ holds a l := by
  simp [litValue,holds]

structure Span where
  lo : Nat
  hi : Nat
  level : Nat
  deriving Inhabited, Repr
structure Step where
  x : Nat
  y : Option Nat
  out : Option Nat
  deriving Inhabited, Repr
structure Counter where
  width : Nat
  cap : Nat
  regs : Array Span
  steps : List Step

namespace Counter
variable (c : Counter)
def size := c.width + c.regs.size
def span (i : Nat) : Span :=
  if i < c.width then ⟨i,i+1,1⟩ else c.regs[i-c.width]?.getD default
def src (base : Nat) (xs : Array Lit) (i : Nat) : Lit :=
  if i < c.width then xs[i]?.getD (0,false) else (base+(i-c.width),true)
def goal (s : Step) : Span :=
  match s.out with
  | none => ⟨0,c.width,c.cap+1⟩
  | some i => c.span i
def inside (t u : Span) := decide (u.lo ≤ t.lo ∧ t.hi ≤ u.hi)
def checkStep (s : Step) : Bool :=
  let t := c.span s.x
  let u := c.goal s
  decide (s.x < c.size) && (match s.out with | none => true | some j => decide (j < c.size)) &&
  inside t u &&
  match s.y with
  | none => decide (u.level ≤ t.level)
  | some j =>
    let v := c.span j
    decide (j < c.size) && inside v u && decide (t.hi ≤ v.lo ∨ v.hi ≤ t.lo) &&
      decide (u.level ≤ t.level + v.level)
def valid := c.steps.all c.checkStep

def tailRow (base : Nat) (xs : Array Lit) (s : Step) : Row :=
  match s.out with
  | none => []
  | some i => [c.src base xs i]
def row (base : Nat) (xs : Array Lit) (s : Step) : Row :=
  neg (c.src base xs s.x) :: (match s.y with
  | none => c.tailRow base xs s
  | some j => neg (c.src base xs j) :: c.tailRow base xs s)
def rows (base : Nat) (xs : Row) : Rows := c.steps.map (c.row base xs.toArray)

def score (a : Val) (xs : Row) (j : Nat) := weight a (xs.take j)
def reached (f : Nat → Nat) (t : Span) := f t.lo + t.level ≤ f t.hi
def output (a : Val) (xs : Row) (j : Nat) :=
  let t := c.span (c.width+j)
  decide (score a xs t.lo + t.level ≤ score a xs t.hi)
def Values (base : Nat) (a : Val) (xs : Row) : Prop :=
  ∀ j < c.regs.size, a (base+j) = c.output a xs j

theorem mono (a : Val) (xs : Row) : Monotone (score a xs) := by
  intro i j h
  have k := List.take_prefix i (xs.take j)
  rw [List.take_take,min_eq_left h] at k
  exact k.countP_le

theorem src_spec {base : Nat} {a : Val} {xs : Row} (len : xs.length = c.width)
    (h : c.Values base a xs) (i : Nat) (bound : i < c.size) :
    holds a (c.src base xs.toArray i) ↔ reached (score a xs) (c.span i) := by
  unfold src span
  by_cases p : i < c.width
  · have m : i < xs.length := by omega
    have m' : i < xs.toArray.size := by simpa using m
    rw [ite_eq_left p,ite_eq_left p,Array.getElem?_eq_getElem m']
    simp only [Option.getD_some,List.getElem_toArray,reached,score,weight,
      List.take_succ_eq_append_getElem m,List.countP_append,List.countP_cons,List.countP_nil,
      lit_spec]
    rw [← lit_spec]
    split <;> rename_i e <;> simp [e]
  · rw [ite_eq_right p,ite_eq_right p]
    unfold size at bound
    change a (base+(i-c.width)) = true ↔ _
    rw [h _ (by omega)]
    simp only [output,show c.width + (i-c.width) = i by omega,span,ite_eq_right p,
      decide_eq_true_eq,reached]

theorem step_ok {base : Nat} {a : Val} {xs : Row} (len : xs.length = c.width)
    (vals : c.Values base a xs) (cap : weight a xs ≤ c.cap)
    (s : Step) (valid : c.checkStep s = true) : ok a (c.row base xs.toArray s) := by
  simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq,inside] at valid
  obtain ⟨⟨⟨hx,ho⟩,hl,hr⟩,test⟩ := valid
  have finish (k : reached (score a xs) (c.goal s)) : ok a (c.tailRow base xs.toArray s) := by
    unfold goal at k
    unfold tailRow
    cases t : s.out with
    | none =>
      rw [t] at k
      have high : score a xs c.width = weight a xs := by rw [score,←len,List.take_length]
      change score a xs 0 + (c.cap+1) ≤ score a xs c.width at k
      omega
    | some j =>
      rw [t] at k ho
      rw [last,c.src_spec len vals _ (of_decide_eq_true ho)]
      exact k
  have inc := mono a xs
  rw [row,cons,neg_iff,c.src_spec len vals _ hx]
  apply or_iff_not_imp_left.mpr
  intro hn
  have first := not_not.mp hn
  have left := inc hl
  have right := inc hr
  cases hy : s.y with
  | none =>
    rw [hy] at test
    simp only [decide_eq_true_eq] at test
    apply finish
    unfold reached at *
    omega
  | some j =>
    rw [hy] at test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨hj,vl,vr⟩,sep⟩,bound⟩ := test
    rw [cons,neg_iff,c.src_spec len vals _ hj]
    apply or_iff_not_imp_left.mpr
    intro hn'
    have second := not_not.mp hn'
    apply finish
    have l := inc vl
    have r := inc vr
    unfold reached at *
    rcases sep with sep|sep <;> have := inc sep <;> omega

theorem correct {base : Nat} {a : Val} {xs : Row} (len : xs.length = c.width)
    (h : c.Values base a xs) (cap : weight a xs ≤ c.cap) (check : c.valid = true) :
    good a (c.rows base xs) := by
  intro row m
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp m
  exact c.step_ok len h cap s (List.all_eq_true.mp check _ hs)
end Counter
end Go13.Encode
