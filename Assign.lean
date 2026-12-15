import RootRows
namespace Go13.Encode
noncomputable section
open scoped Classical
def readPt (n : Nat) := point (n/13,n%13)
theorem read_id : ∀ p : Pt, readPt (idx p) = p ∧ idx p < 169 := by native_decide
def write (base : Nat) (b : Colour) (lab : Pt → Nat) (wl : Nat → Pt → Nat)
    (aux : Val) (n : Nat) : Bool :=
  if n < 169 then decide (b (readPt n))
  else if n < 338 then decide (isEye b (readPt (n-169)))
  else if n < 507 then decide (Wired b (readPt (n-338)))
  else if n < base then aux n
  else if n < base+2704 then
    (wl ((n-base)/1352) (readPt (((n-base)/8)%169))).testBit ((n-base)%8)
  else if n < base+2848 then
    let i := (n-base-2704)/3
    let j := (n-base-2704)%3
    if j = 0 then decide (¬ b (rimPt i) ∧ ¬isEye b (rimPt i))
    else if j = 1 then decide (covered b i)
    else decide (rootAt b i)
  else if n < base+3862 then
    (lab (readPt ((n-base-2848)/6))).testBit ((n-base-2848)%6)
  else if n < base+3910 then
    let i := n-base-3862
    decide (rootAt b i ∧ lab (rimPt i) ≠ grey i)
  else aux n
variable {base : Nat} (b : Colour) (lab : Pt → Nat) (wl : Nat → Pt → Nat) (aux : Val)
theorem basic_write : Basic b (write base b lab wl aux) := by
  constructor <;> intro p <;> obtain ⟨e,h⟩ := read_id p
  · rw [write,ite_eq_left h,e,decide_eq_true_iff]
  · unfold M
    rw [write,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left,e,decide_eq_true_iff]
  · unfold W
    rw [write,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      Nat.add_sub_cancel_left,e,decide_eq_true_iff]
theorem bits_write (baseOk : 507 ≤ base) : Bits base lab wl (write base b lab wl aux) := by
  constructor
  · intro r hr p j hj
    obtain ⟨e,h⟩ := read_id p
    unfold whiteVar
    generalize hn : base + (169*r+idx p)*8 + j = n
    rw [write,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_left (by omega),
        show (n-base)/1352 = r by omega,show (n-base)/8%169 = idx p by omega,
        show (n-base)%8 = j by omega,e]
  · intro p j hj
    obtain ⟨e,h⟩ := read_id p
    unfold blackVar
    generalize hn : base + 2848 + idx p*6 + j = n
    rw [write,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_left (by omega),show (n-base-2848)/6 = idx p by omega,
        show (n-base-2848)%6 = j by omega,e]

theorem rim_write (baseOk : 507 ≤ base) : RimBits base b lab (write base b lab wl aux) := by
  have row (i j : Nat) (hi : i < 48) (hj : j < 3) :
      write base b lab wl aux (rootVar base i+j) =
      if j = 0 then decide (¬ b (rimPt i) ∧ ¬isEye b (rimPt i))
      else if j = 1 then decide (covered b i) else decide (rootAt b i) := by
    unfold rootVar
    generalize hn : base + 2704 + 3*i + j = n
    rw [write,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    simp only [show (n-base-2704)/3 = i by omega,show (n-base-2704)%3 = j by omega]
  constructor
  · intro i hi
    rw [show rootVar base i = rootVar base i+0 by rfl,row i 0 hi (by decide)]
    simp
  · intro i hi
    rw [row i 1 hi (by decide)]; simp
  · intro i hi
    rw [row i 2 hi (by decide)]; simp
  · intro i hi
    unfold lossVar
    generalize hn : base + 3862 + i = n
    rw [write,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_left (by omega)]
    simp only [show n-base-3862 = i by omega,decide_eq_true_eq]
end
end Go13.Encode
