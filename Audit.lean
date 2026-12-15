import Go13
import Lean.Util.CollectAxioms
namespace Go13.Encode
/-- Control using the single stone at 47 and its four neighbours. -/
example : validItem (parseItem "34|47|34 60 48 46|1 2 3") = true := by native_decide
/-- Removing a required alternative makes this hint invalid. -/
example : validItem (parseItem "34|47|34 60 48 46|1 2") = false := by native_decide
/-- A proposed frontier missing a neighbour cannot certify a maximal group. -/
example : validItem (parseItem "34|47|34 60 48|1 2 3") = false := by native_decide
/-- Out-of-range auxiliary gate. -/
example : validItem (parseItem "3357") = false := by native_decide

/-- Two disjoint true inputs may force a register with threshold two. -/
private def demo : Counter := ⟨2,1,#[⟨0,2,2⟩],[]⟩
example : demo.checkStep ⟨0,some 1,some 2⟩ = true := by native_decide
/-- Reusing the same input twice is unsound. -/
example : demo.checkStep ⟨0,some 0,some 2⟩ = false := by native_decide
/-- A single input cannot imply threshold two. -/
example : demo.checkStep ⟨0,none,some 2⟩ = false := by native_decide
/-- Reject an output index outside the register table. -/
example : demo.checkStep ⟨0,some 1,some 3⟩ = false := by native_decide
/-- A conflict is justified precisely when the two inputs exceed the cap. -/
example : demo.checkStep ⟨0,some 1,none⟩ = true := by native_decide
example : ({demo with cap := 2} : Counter).checkStep ⟨0,some 1,none⟩ = false := by native_decide
end Go13.Encode

-- Pin the public statement independently of the reduction lemmas.
example : (∃ b : Go13.Colour, ∃ inst : DecidablePred b,
      Go13.Perfect b ∧ @Go13.Count b inst = 56) ∧
    (∀ b : Go13.Colour, ∀ [DecidablePred b], Go13.Perfect b → 56 ≤ Go13.Count b) :=
  Go13.minimum

open Lean in
run_cmd do
  let deps ← collectAxioms ``Go13.minimum
  let native := deps.filter fun n => n.toString.contains "._native.native_decide.ax_"
  let other := deps.filter fun n =>
    !([``propext, ``Classical.choice, ``Quot.sound].contains n) && !native.contains n
  unless other.isEmpty do
    throwError "Unexpected proof dependencies {other}"
  logInfo m!"Go13.minimum passed the dependency check ({native.size} native checks)"
