import Cert
open Std.Sat Std.Tactic.BVDecide
namespace Go13
def f10 : CNF Nat := parseCnf (include_str "cnf/10.cnf")
private def cert10 := actions (include_str "proof10.txt")
theorem unsat10 : f10.Unsat := by
  apply LRAT.check_sound cert10
  native_decide
end Go13
