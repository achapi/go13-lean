import Cert
open Std.Sat Std.Tactic.BVDecide
namespace Go13
def f9 : CNF Nat := parseCnf (include_str "cnf/9.cnf")
private def cert9 := actions (include_str "proof9.txt")
theorem unsat9 : f9.Unsat := by
  apply LRAT.check_sound cert9
  native_decide
end Go13
