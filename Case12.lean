import Cert
open Std.Sat Std.Tactic.BVDecide
namespace Go13
def f12 : CNF Nat := parseCnf (include_str "cnf/12.cnf")
private def cert12 := actions (include_str "proof12.txt")
theorem unsat12 : f12.Unsat := by
  apply LRAT.check_sound cert12
  native_decide
end Go13
