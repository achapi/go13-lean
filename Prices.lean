import Networks
namespace Go13.Encode
inductive Circuit where
  | atom (l : Lit)
  | top
  | both (x y : Circuit)
  | inv (x : Circuit)
  deriving DecidableEq

def ev (a : Val) : Circuit → Bool
  | .atom l => litValue a l
  | .top => true
  | .both x y => ev a x && ev a y
  | .inv x => !(ev a x)
def conj (xs : List Circuit) := xs.foldr Circuit.both .top
def pack (p : Bool) (xs : List Circuit) := if p then conj xs else .inv (conj xs)
theorem ev_conj (a : Val) (xs : List Circuit) : ev a (conj xs) = xs.all (ev a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [conj,ev] at ih ⊢; rw [ih]
theorem ev_pack (a : Val) (p : Bool) (xs : List Circuit) :
    ev a (pack p xs) = (xs.all (ev a) == p) := by
  cases p <;> simp [pack,ev,ev_conj]
def priceTable : Array Row :=
  (((early 4).take 10485).filterMap fun row => match row with
    | (_,true)::xs => some (xs.map neg)
    | _ => none).toArray
def args (j : Nat) := priceTable[j]?.getD []
def priceRows := (List.range 2155).flatMap fun j => gateRows (507+j) (args j)
def costInput := ((early 4).drop 10485 |>.take 834).map fun r => neg (r.headD (0,false))
def lossInputs (k : Nat) := (List.range 48).flatMap fun i =>
  List.replicate 2 (lossVar (startVar k) i,true)
def fullInput (k : Nat) := costInput ++ lossInputs k
def expand : Nat → Lit → Circuit
  | 0, l => .atom l
  | t+1, l => if l.1 < 507 then .atom l else pack l.2 ((args (l.1-507)).map (expand t))
def priceVal (a : Val) (j : Nat) := (args j).all fun l => ev a (expand 5 l)

def totalRows (k : Nat) :=
  priceRows ++ (firstNet k).rows priceStart costInput ++
  stonesNet.rows (stoneStart k) stoneInput ++
  (lastNet k).rows (finalStart k) (fullInput k) ++
  (siteNet k).rows (siteCounterStart k) (patternInput k)
def inputRange (k : Nat) (l : Lit) := l.1 < 2662 ∨ aBase k ≤ l.1 ∧ l.1 < finalStart k
instance (k : Nat) (l : Lit) : Decidable (inputRange k l) := by unfold inputRange; infer_instance
def allInputs (k : Nat) := fullInput k ++ stoneInput ++ patternInput k

theorem price_check :
    (∀ j ∈ List.range 2155, ∀ l ∈ args j, l.1 < 2662 ∧ expand 6 l = expand 5 l) ∧
    (∀ l ∈ costInput, l.1 < 2662) ∧ costInput.length = 834 ∧ stoneInput.length = 169 := by
  native_decide
theorem row_check : ∀ n : Fin 9, let k := n.val + 4;
    (remaining k == totalRows k) = true ∧ (∀ l ∈ allInputs k, inputRange k l) ∧
    (fullInput k).length = 930 ∧ (patternInput k).length = 80 := by native_decide
end Go13.Encode
