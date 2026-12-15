import Case4
import Case5
import Case6
import Case7
import Case8
import Case9
import Case10
import Case11
import Case12
open Std.Sat
namespace Go13

def formula : Nat → CNF Nat
  | 4 => f4
  | 5 => f5
  | 6 => f6
  | 7 => f7
  | 8 => f8
  | 9 => f9
  | 10 => f10
  | 11 => f11
  | 12 => f12
  | _ => .empty

theorem cases_unsat (k : Nat) (lo : 4 ≤ k) (hi : k ≤ 12) : (formula k).Unsat := by
  have options : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact unsat4
  · exact unsat5
  · exact unsat6
  · exact unsat7
  · exact unsat8
  · exact unsat9
  · exact unsat10
  · exact unsat11
  · exact unsat12

end Go13
