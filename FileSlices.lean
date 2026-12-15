import RootRows
import Formulas
import PatternRows
import MinorProof
namespace Go13.Encode
/-- All offsets and variable IDs below are zero-based, matching Std.Sat.CNF. -/
def startRow (k : Nat) :=
  let n := k-4
  64061 + 1664*n - 2*n*(n-1)
def startVar (k : Nat) :=
  let n := k-4
  7364 + 833*n - n*(n-1)
def labelRows (k : Nat) :=
  let v := startVar k
  whiteRows v ++ rootRows v ++ blackRows v ++ lossRows v
def raw (k : Nat) := (formula k).clauses.toList
def siteStart (k : Nat) := startRow k - 35070
def early (k : Nat) := ((raw k).take (siteStart k)).drop 2210

def late (k : Nat) := ((raw k).take ((raw k).length - 1687)).drop (startRow k + 22392)
def remaining (k : Nat) := early k ++ late k
def rebuild (k : Nat) :=
  front ++ early k ++ sitesRows k ++ tenRows k ++ smallRows k ++ labelRows k ++ late k ++ leadRows k
def matchesFile (k : Nat) := raw k == rebuild k
def layout (k : Nat) : Prop :=
  507 ≤ aBase k ∧ aBase k + 80 + 3357 = startVar k ∧ startVar k + 3910 ≤ leaderBase k
instance (k) : Decidable (layout k) := by unfold layout; infer_instance

theorem file_check : ∀ n : Fin 9, let k := n.val + 4; matchesFile k = true ∧ layout k ∧ (raw k).length = (remaining k).length + 61359 := by
  native_decide

theorem split_file {k : Nat} (lo : 4 ≤ k) (hi : k ≤ 12) :
    raw k = rebuild k ∧ layout k ∧ (raw k).length = (remaining k).length + 61359 := by
  have e := file_check ⟨k-4,by omega⟩
  simp only [Nat.sub_add_cancel lo,matchesFile,beq_iff_eq] at e
  exact e
end Go13.Encode
