import Cert
open Std.Sat Std.Tactic.BVDecide
namespace Go13
def f5 : CNF Nat := parseCnf (include_str "cnf/5.cnf")
private def cert5 := actions (include_str "proof5.txt")
theorem unsat5 : f5.Unsat := by
  apply LRAT.check_sound cert5
  native_decide
end Go13
