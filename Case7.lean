import Cert
open Std.Sat Std.Tactic.BVDecide
namespace Go13
def f7 : CNF Nat := parseCnf (include_str "cnf/7.cnf")
private def cert7 := actions (include_str "proof7.txt")
theorem unsat7 : f7.Unsat := by
  apply LRAT.check_sound cert7
  native_decide
end Go13
