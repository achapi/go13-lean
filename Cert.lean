import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser
open Std.Sat Std.Tactic.BVDecide
namespace Go13
def parseCnf (text : String) : CNF Nat :=
  ⟨(((text.splitOn "\n").drop 1).filterMap fun line =>
    if line.isEmpty then none else
    some (((line.splitOn " ").dropLast).map fun s =>
      let v := s.toInt!
      (v.natAbs - 1, decide (v > 0)))).toArray⟩
def actions (s : String) : Array LRAT.IntAction :=
  match LRAT.parseLRATProof s.toUTF8 with
  | .ok a => a
  | .error _ => #[]
end Go13