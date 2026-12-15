import Counter
import Restore
namespace Go13.Encode
def readNode (s : String) : Span :=
  match numbers s with
  | [l,r,t] => ⟨l,r,t⟩
  | _ => default
def readStep (s : String) : Step :=
  match numbers s with
  | [a,b,c] => ⟨a,some b,some c⟩
  | [a,c] => ⟨a,none,some c⟩
  | [a] => ⟨a,none,none⟩
  | _ => default
def stonesNet : Counter :=
  ⟨169,55,(((include_str "tree-nodes.txt").splitOn "\n").map readNode).toArray,
    ((include_str "tree-steps.txt").splitOn "\n").map readStep⟩
def seqNet (n k : Nat) : Counter :=
  let pos := fun i j : Nat =>
    n + (if i < 2 then 2*j+i else i*k+j)
  let regs := Array.ofFn (fun l : Fin ((n-k)*k) =>
    let i := if l.val < 2*k then l.val%2 else l.val/k
    let j := if l.val < 2*k then l.val/2 else l.val%k
    (⟨0,i+j+1,j+1⟩ : Span))
  let steps := (List.range (n-k)).flatMap fun i =>
    (List.range (k+1)).flatMap fun j =>
      let y := if j = 0 then none else some (pos i (j-1))
      let out := if j < k then some (pos i j) else none
      (⟨i+j,y,out⟩ : Step) ::
        (if i+1 < n-k ∧ j < k then [⟨pos i j,none,some (pos (i+1) j)⟩] else [])
  ⟨n,k,regs,steps⟩
def orderA : List Nat :=
  [39,49,48,47,0,46,1,45,2,44,3,43,4,42,5,41,6,40,7,8,9,59,58,57,10,56,11,55,
   12,54,13,53,14,52,15,51,16,50,17,18,19,69,68,67,20,66,21,65,22,64,23,63,24,62,
   25,61,26,60,27,28,29,79,78,77,30,76,31,75,32,74,33,73,34,72,35,71,36,70,37,38]
def patternInput (k : Nat) := orderA.map fun i => neg (flag k i)
def stoneInput := points.map B
def firstNet (k : Nat) := seqNet 834 (k-4)
def lastNet (k : Nat) := seqNet 930 (k-4)
def siteNet (k : Nat) := seqNet 80 (80-k)
def priceStart := 2662
def stoneStart (k : Nat) := priceStart + (firstNet k).regs.size
def finalStart (k : Nat) := startVar k + 3910
def siteCounterStart (k : Nat) := finalStart k + (lastNet k).regs.size

theorem treeCheck : stonesNet.valid = true := by native_decide
theorem netsCheck : ∀ n : Fin 9, let k := n.val + 4;
    (firstNet k).valid = true ∧ (lastNet k).valid = true ∧ (siteNet k).valid = true ∧
    stoneStart k + stonesNet.regs.size = aBase k ∧
    siteCounterStart k + (siteNet k).regs.size = leaderBase k := by native_decide

theorem checked {k : Nat} (lo : 4 ≤ k) (hi : k ≤ 12) :
    (firstNet k).valid = true ∧ (lastNet k).valid = true ∧ (siteNet k).valid = true ∧
    stoneStart k + stonesNet.regs.size = aBase k ∧
    siteCounterStart k + (siteNet k).regs.size = leaderBase k := by
  simpa only [Nat.sub_add_cancel lo] using netsCheck ⟨k-4,by omega⟩
end Go13.Encode
