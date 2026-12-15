import Cert
open Std.Sat Std.Tactic.BVDecide
namespace Go13
def f4 : CNF Nat := parseCnf (include_str "cnf/4.cnf")
private def cert4 := actions (include_str "proof4.txt")
theorem unsat4 : f4.Unsat := by
  apply LRAT.check_sound cert4
  native_decide
end Go13
