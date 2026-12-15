import Cert
open Std.Sat Std.Tactic.BVDecide
namespace Go13
def f8 : CNF Nat := parseCnf (include_str "cnf/8.cnf")
private def cert8 := actions (include_str "proof8.txt")
theorem unsat8 : f8.Unsat := by
  apply LRAT.check_sound cert8
  native_decide
end Go13
