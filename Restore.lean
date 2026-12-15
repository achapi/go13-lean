import FileSlices
import Assign
import RimLabels
namespace Go13.Encode
noncomputable section
open scoped Classical
def extend (k : Nat) (xs : List Nat) (r : Nat) (aux : Val) (n : Nat) : Bool :=
  if aBase k ≤ n ∧ n < aBase k + 80 then pick xs r (n - aBase k)
  else if leaderBase k ≤ n then
    let m := n - leaderBase k
    decide (agrees xs r (m/81+1) (m%81))
  else aux n

def minorAux (k : Nat) (b : Colour) (aux : Val) (n : Nat) : Bool :=
  if minorBase k ≤ n ∧ n < startVar k then
    decide (∀ t ∈ targets (n - minorBase k), b t)
  else aux n

def assignment (k : Nat) (b : Colour) (xs : List Nat) (r : Nat) (aux : Val) :=
  let c := orient b r
  write (startVar k) c (rimLabel c) (whiteLabel c) (extend k xs r (minorAux k c aux))
variable {k : Nat} {xs : List Nat} {r : Nat} {b : Colour} {aux : Val}

theorem flag_write (loc : layout k) :
    Flags k xs r (assignment k b xs r aux) := by
  obtain ⟨ea,ab,bc⟩ := loc
  constructor
  · intro i hi
    change write (startVar k) _ _ _ _ (aBase k+i) = true ↔ _
    rw [write,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),extend,ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · intro s ls hs i hi
    change write (startVar k) _ _ _ _ (linkVar k s i) = true ↔ _
    unfold linkVar
    generalize hn : leaderBase k + 81*(s-1)+i = n
    rw [write,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),extend,ite_eq_right (by omega),
      ite_eq_left (by omega)]
    simp only [show (n-leaderBase k)/81+1 = s by omega,
      show (n-leaderBase k)%81 = i by omega,decide_eq_true_eq]

theorem gate_write (loc : layout k) :
    GateValues k (orient b r) (assignment k b xs r aux) := by
  obtain ⟨ea,ab,bc⟩ := loc
  intro g hg
  change write (startVar k) _ _ _ _ (minorBase k+g) = true ↔ _
  have eq : minorBase k = aBase k+80 := rfl
  rw [write,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left (by omega),extend,ite_eq_right (by omega),ite_eq_right (by omega),
    minorAux,ite_eq_left (by omega),Nat.add_sub_cancel_left,decide_eq_true_iff]

theorem labels_of_perfect (hp : Perfect b) : Labels b (rimLabel b) (whiteLabel b) :=
  ⟨fun _ _ _ e x y => white_same e x y,fun _ t => white_forced hp t, stable⟩

theorem restore (lo : 4 ≤ k) (hi : k ≤ 12) (hp : Perfect b)
    (w : Winner xs r) (loc : Locations b xs) (pos : 0 < xs.length)
    (rest : good (assignment k b xs r aux) (remaining k)) :
    (formula k).Sat (assignment k b xs r aux) := by
  obtain ⟨eq,lay,_⟩ := split_file lo hi
  have low : 507 ≤ startVar k := by obtain ⟨s,t,_⟩ := lay; omega
  let c := orient b r
  let a := assignment k b xs r aux
  have base : Basic c a := basic_write _ _ _ _
  have bits : Bits (startVar k) (rimLabel c) (whiteLabel c) a := bits_write _ _ _ _ low
  have rim : RimBits (startVar k) c (rimLabel c) a := rim_write _ _ _ _ low
  have flags : Flags k xs r a := flag_write lay
  have labels := labels_of_perfect (perfect_move w.1 hp)
  have m : good a (smallRows k) := small_ok (perfect_move w.1 hp) base (gate_write lay)
  obtain ⟨e,l⟩ := (show good a (early k) ∧ good a (late k) by
    simpa only [remaining,app] using rest)
  have zone : good a (labelRows k) := by
    unfold labelRows
    rw [app,app,app]
    exact ⟨⟨⟨white_ok base labels bits,roots_ok base rim⟩,black_ok base labels bits⟩,losses_ok bits rim⟩
  rw [sat_iff]
  change good a (raw k)
  rw [eq,rebuild,app,app,app,app,app,app,app]
  exact ⟨⟨⟨⟨⟨⟨⟨front_ok base,e⟩,sites_ok base flags w loc⟩,
    ten_ok w flags loc.ordered pos⟩,m⟩,zone⟩,l⟩,lead_ok w flags⟩

theorem residual_unsat (lo : 4 ≤ k) (hi : k ≤ 12) (hp : Perfect b)
    (w : Winner xs r) (loc : Locations b xs) (pos : 0 < xs.length) (aux : Val) :
    ¬ good (assignment k b xs r aux) (remaining k) := by
  intro g
  have sat := restore lo hi hp w loc pos g
  exact Bool.false_ne_true (((cases_unsat k lo hi) _).symm.trans sat)
end
end Go13.Encode
