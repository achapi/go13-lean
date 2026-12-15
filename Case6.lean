import Cert
open Std.Sat Std.Tactic.BVDecide
namespace Go13
def f6 : CNF Nat := parseCnf (include_str "cnf/6.cnf")
private def cert6 := actions (include_str "proof6.txt")
theorem unsat6 : f6.Unsat := by
  apply LRAT.check_sound cert6
  native_decide
end Go13
