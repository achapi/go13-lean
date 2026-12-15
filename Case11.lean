import Cert
open Std.Sat Std.Tactic.BVDecide
namespace Go13
def f11 : CNF Nat := parseCnf (include_str "cnf/11.cnf")
private def cert11 := actions (include_str "proof11.txt")
theorem unsat11 : f11.Unsat := by
  apply LRAT.check_sound cert11
  native_decide
end Go13
