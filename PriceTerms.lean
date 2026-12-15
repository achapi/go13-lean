import Prices
namespace Go13.Encode
open Circuit
def baseL (z u : Pt) : Row :=
  [neg (B z), neg (B (point (u.val%13,z.val/13))), neg (B (point (z.val%13,u.val/13))), B u]
def outs (z u : Pt) :=
  [point (2*(u.val%13)-z.val%13,u.val/13),point (u.val%13,2*(u.val/13)-z.val/13)]
def turnTerm (z u : Pt) := conj (((baseL z u) ++ [(W u,true)]).map atom)
def markTerm (z u : Pt) := conj (((baseL z u) ++ ((outs z u).map fun p => (M p,true))).map atom)
def nearMarks (z : Pt) := (ds z).filter (fun u => decide (¬ boundary u))
def pairTerms : List Circuit → List Circuit
  | [] => []
  | x::xs => xs.map (fun y => inv (conj [x,y])) ++ pairTerms xs
def hasTurn (z : Pt) := inv (conj ((ds z).map fun u => inv (turnTerm z u)))
def marks (z : Pt) := (nearMarks z).map (markTerm z)
def starTerms (z : Pt) : List Circuit :=
  if boundary z then [] else
  [conj [hasTurn z,conj ((marks z).map inv)],conj [hasTurn z,conj (pairTerms (marks z))]]
def sqTerm (i : Nat) :=
  let x := i / 12
  let y := i % 12
  conj (([point (x,y),point (x+1,y),point (x,y+1),point (x+1,y+1)]).map fun p => atom (B p))
def expectedTerms :=
  ([0,156,12,168] : List Pt).flatMap (fun p => List.replicate 4 (atom (B p))) ++
  points.flatMap starTerms ++
  (List.range 144).flatMap (fun i => List.replicate 4 (sqTerm i))
theorem expand_price : costInput.map (expand 6) = expectedTerms := by native_decide
theorem pts_perm : points.Perm (List.finRange 169) := by native_decide
theorem ds_perm (z : Pt) : (ds z).Perm (diagonal z) := by
  unfold ds
  apply (pts_perm.filter _).trans
  have eq : ((List.finRange 169).filter fun q => decide (q ∈ diagonal z)) = diagonal z := by
    unfold diagonal
    simp [List.mem_finRange]
  rw [eq]
theorem out_spec : ∀ z : Pt, ¬boundary z → ∀ u ∈ diagonal z, ¬boundary u →
    ∀ q, q ∈ outs z u ↔ adj u q ∧ ¬adj z q := by native_decide
theorem site_perm : ∀ r : Fin 8, (orderA.map (perm r.val)).Perm (List.range 80) := by native_decide
end Go13.Encode
