import Model
import Cert
open Std.Sat
namespace Go13.Encode
abbrev Lit := Literal Nat
abbrev Row := CNF.Clause Nat
abbrev Rows := List Row
abbrev Val := Nat → Bool
def holds (a : Val) (l : Lit) := a l.1 = l.2
def ok (a : Val) (r : Row) := ∃ l ∈ r, holds a l
def good (a : Val) (rs : Rows) := ∀ r ∈ rs, ok a r
theorem sat_iff (a : Val) (f : CNF Nat) :
    f.Sat a ↔ good a f.clauses.toList := by
  rw [CNF.sat_def,CNF.eval,←Array.all_toList,List.all_eq_true]
  simp only [good,ok,CNF.Clause.eval,List.any_eq_true,beq_iff_eq,holds]

variable {a : Val}
theorem app {s t : Rows} : good a (s ++ t) ↔ good a s ∧ good a t := by
  simp only [good,List.mem_append,or_imp,forall_and]
theorem flat {α} {xs : List α} {f : α → Rows} (h : ∀ x ∈ xs, good a (f x)) :
    good a (xs.flatMap f) := by
  intro r hr
  obtain ⟨x,m,k⟩ := List.mem_flatMap.mp hr
  exact h x m r k
theorem one {r : Row} : good a [r] ↔ ok a r := by simp [good]
theorem cons {l : Lit} {r : Row} : ok a (l :: r) ↔ holds a l ∨ ok a r := by
  simp [ok]
theorem last {l : Lit} : ok a [l] ↔ holds a l := by simp [ok]
theorem disj {s t : Row} : ok a (s ++ t) ↔ ok a s ∨ ok a t := by
  simp [ok,List.mem_append,or_and_right,exists_or]
def neg (l : Lit) : Lit := (l.1,!l.2)
theorem neg_iff (l : Lit) : holds a (neg l) ↔ ¬holds a l := by
  unfold holds neg
  cases a l.1 <;> cases l.2 <;> simp

def gateRows (g : Nat) (inputs : Row) : Rows :=
  inputs.map (fun l => [(g,false),l]) ++ [(g,true) :: inputs.map neg]

theorem gate_ok {g : Nat} {xs : Row} (h : a g = true ↔ ∀ l ∈ xs, holds a l) :
    good a (gateRows g xs) := by
  rw [gateRows,app,one,cons]
  constructor
  · intro r hr
    obtain ⟨l,m,rfl⟩ := List.mem_map.mp hr
    rw [cons,last]
    cases t : a g with
    | false => exact .inl t
    | true => exact .inr (h.mp t l m)
  · by_cases z : a g = true
    · exact .inl z
    · right
      apply Classical.byContradiction
      intro fail
      apply z
      apply h.mpr
      intro l m
      apply Classical.byContradiction
      intro bad
      exact fail ⟨neg l,List.mem_map.mpr ⟨l,m,rfl⟩,(neg_iff _).mpr bad⟩

def equalRows (guard : Row) (i j : Nat) : Rows :=
  [guard ++ [(i,true),(j,false)],guard ++ [(i,false),(j,true)]]
theorem equal_ok {guard : Row} {i j : Nat} (h : ¬ok a guard → a i = a j) :
    good a (equalRows guard i j) := by
  intro r hr
  simp only [equalRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> rw [disj,cons,last] <;>
    by_cases u : ok a guard
  · exact .inl u
  · right; unfold holds; simp only [h u]; cases a j <;> simp
  · exact .inl u
  · right; unfold holds; simp only [h u]; cases a j <;> simp

def points := (List.finRange 169).map (fun p => point (p.val/13,p.val%13))
def idx (p : Pt) := varId p - 1
def B (p : Pt) : Lit := (idx p,true)
def M (p : Pt) := 169 + idx p
def W (p : Pt) := 338 + idx p
def ns (x : Pt) := points.filter (fun y => decide (adj x y))
theorem ns_spec : ∀ x y, y ∈ ns x ↔ adj x y := by native_decide
instance (p : Pt) : Decidable (boundary p) := by unfold boundary; infer_instance
instance (x y : Pt) : Decidable (near8 x y) := by unfold near8; infer_instance

structure Basic (b : Colour) (a : Val) : Prop where
  stone : ∀ p, a (idx p) = true ↔ b p
  eye : ∀ p, a (M p) = true ↔ isEye b p
  wired : ∀ p, a (W p) = true ↔ Wired b p

variable {b : Colour}
theorem stone_ok (h : Basic b a) (p : Pt) : holds a (B p) ↔ b p := h.stone p
theorem map_ok (h : Basic b a) (xs : List Pt) :
    (∀ l ∈ xs.map B, holds a l) ↔ ∀ p ∈ xs, b p := by
  simp only [List.forall_mem_map,stone_ok h]
theorem no_stone (h : Basic b a) (xs : List Pt) :
    ¬ok a (xs.map B) ↔ ∀ p ∈ xs, ¬b p := by
  constructor
  · intro t p m hp
    exact t ⟨B p,List.mem_map.mpr ⟨p,m,rfl⟩,(stone_ok h p).mpr hp⟩
  · rintro t ⟨l,m,e⟩
    obtain ⟨p,k,rfl⟩ := List.mem_map.mp m
    exact t p k ((stone_ok h p).mp e)
end Go13.Encode
