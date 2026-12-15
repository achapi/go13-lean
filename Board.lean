import Data
namespace Go13
abbrev Colour := Pt → Prop

def adj (x y : Pt) : Prop :=
  (x.val / 13 = y.val / 13 ∧ (x.val + 1 = y.val ∨ y.val + 1 = x.val)) ∨
  (x.val + 13 = y.val ∨ y.val + 13 = x.val)
instance (x y : Pt) : Decidable (adj x y) := by unfold adj; infer_instance
theorem flipAdj {x y} (h : adj x y) : adj y x := by unfold adj at *; omega

/-- The component of p in the induced graph on s. -/
inductive Path (s : Colour) (p : Pt) : Pt → Prop where
  | start : s p → Path s p p
  | step {x y} : Path s p x → adj x y → s y → Path s p y

variable {s t : Colour} {p x y : Pt}
theorem Path.last (h : Path s p x) : s x := by cases h <;> assumption
theorem Path.extend (h : Path s p x) (k : Path s x y) : Path s p y := by
  induction k with
  | start => exact h
  | step _ e a ih => exact .step ih e a
theorem Path.rev (h : Path s p x) : Path s x p := by
  induction h with
  | start a => exact .start a
  | step h e a ih => exact (Path.step (.start a) (flipAdj e) h.last).extend ih
theorem Path.lift (h : Path s p x) (inc : ∀ i, s i → t i) : Path t p x := by
  induction h with
  | start a => exact .start (inc _ a)
  | step _ e a ih => exact .step ih e (inc _ a)

/-- s is the player under test, t the opponent. -/
def Liberty (s t : Colour) (p y : Pt) : Prop :=
  ¬s y ∧ ¬t y ∧ ∃ x, Path s p x ∧ adj x y
def Filled (s t : Colour) (p : Pt) : Colour :=
  fun y => t y ∨ Liberty s t p y
def Dead (s t : Colour) (p : Pt) : Prop :=
  s p ∧ ¬ ∃ y, Liberty s t p y
def Safe (s t : Colour) (p : Pt) : Prop :=
  ∃ x y, Dead (Filled s t p) s x ∧ Dead (Filled s t p) s y ∧
    ¬ Path (Filled s t p) x y
def LegalWhite (b w : Colour) : Prop :=
  (∀ p, w p → ¬b p) ∧ (∃ p, w p) ∧
  ∀ p, w p → (∃ y, Liberty w b p y) ∧ Safe w b p
def Perfect (b : Colour) : Prop :=
  (∀ p, b p → Safe b (fun _ => False) p) ∧ ∀ w, ¬ LegalWhite b w
def Count (b : Colour) [DecidablePred b] : Nat :=
  ((List.finRange 169).filter (fun p => decide (b p))).length
def board : Colour := fun p => bits.testBit p.val = true
instance : DecidablePred board := fun _ => inferInstanceAs (Decidable (_ = true))
def Single (q : Pt) := ¬board q ∧ ∀ i, adj q i → board i
def Free (q : Pt) := ¬board q ∧ ∀ i, adj q i → ¬board i
def Side (q i : Pt) := (shore q).testBit i.val = true
instance (q : Pt) : Decidable (Single q) := by unfold Single; infer_instance
instance (q : Pt) : Decidable (Free q) := by unfold Free; infer_instance
instance (q i : Pt) : Decidable (Side q i) := by unfold Side; infer_instance
end Go13