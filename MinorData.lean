import LexRows
namespace Go13.Encode
def numbers (s : String) := ((s.splitOn " ").filter (· != "")).map (·.toNat!)
def asPt (n : Nat) : Pt := ⟨n%169,Nat.mod_lt _ (by decide)⟩
def asPoints (s : String) := (numbers s).map asPt
def gateTable : Array (List Pt) :=
  (((include_str "small-gates.txt").splitOn "\n").map asPoints).toArray
def targets (g : Nat) := gateTable[g]?.getD []
structure Minor where
  drop : Pt
  core : List Pt
  bd : List Pt
  gates : List Nat

abbrev Item := Sum Nat Minor
def parseItem (s : String) : Item :=
  match s.splitOn "|" with
  | [d,c,v,g] => .inr ⟨asPt d.toNat!,asPoints c,asPoints v,numbers g⟩
  | _ => .inl s.toNat!
def items := ((include_str "small-rows.txt").splitOn "\n").map parseItem

def minorBase (k : Nat) := aBase k+80
def minorVar (k g : Nat) := minorBase k + g
def minorRow (k : Nat) (m : Minor) : Row :=
  m.core.map (fun x => neg (B x)) ++ m.bd.map B ++ m.gates.map (fun g => (minorVar k g,true))
def expandItem (k : Nat) : Item → Rows
  | .inl g => gateRows (minorVar k g) ((targets g).map B)
  | .inr m => [minorRow k m]
def smallRows (k : Nat) := items.flatMap (expandItem k)

def adjTable := Array.ofFn neighbours
def nextTo (x : Pt) := adjTable[x.val]'(by simp [adjTable])
theorem nextTo_eq (x : Pt) : nextTo x = neighbours x := by simp [nextTo,adjTable]

def links (m : Minor) (z : Pt) : Bool :=
  let s := spread m.bd z 4
  s.contains m.drop || m.gates.any fun g =>
    (targets g).all fun t =>
      !(m.core.contains t) && !(m.bd.contains t) && s.any (fun u => decide (adj u t))

def validMinor (m : Minor) : Bool :=
  let p := m.core.headD 0
  let s := spread m.core p 4
  m.core.contains p && m.gates.all (· < 3357) &&
    m.core.all (fun x => s.contains x &&
      (nextTo x).all (fun y => m.core.contains y || m.bd.contains y)) &&
    m.bd.all (fun z => m.core.any (fun x => decide (adj x z)) && links m z)
def validItem : Item → Bool
  | .inl g => decide (g < 3357)
  | .inr m => validMinor m

theorem check_minor : items.all validItem = true := by native_decide
end Go13.Encode
