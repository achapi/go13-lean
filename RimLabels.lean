import Model
namespace Go13
inductive Link (b : Colour) (p : Pt) : Pt → Prop where
  | self : Link b p p
  | step {x y} : Link b p x → b x → b y → near8 x y → Link b p y

variable {b : Colour} {p q : Pt}
theorem Link.prepend {x} (t : Link b p q) (a : Link b x p) : Link b x q := by
  induction t with
  | self => exact a
  | step _ u v e ih => exact .step ih u v e

/-- Root indices in a component. -/
def Roots (b : Colour) (p : Pt) (i : Nat) : Prop :=
  i < 48 ∧ rootAt b i ∧ Link b p (rimPt i)

theorem sameRoots (bp : b p) (bq : b q) (adjacent : near8 p q) :
    Roots b p = Roots b q := by
  have rev : near8 q p := by unfold near8 at *; omega
  funext i
  apply propext
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.prepend (.step .self bq bp rev)⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.prepend (.step .self bp bq adjacent)⟩⟩

noncomputable def representative (b : Colour) (p : Pt) : Nat := by
  classical
  exact if h : ∃ i, Roots b p i then h.choose else 0
noncomputable def rimLabel (b : Colour) (p : Pt) := grey (representative b p)
theorem stable : constant8 b (rimLabel b) := by
  intro p q bp bq e
  unfold rimLabel representative
  rw [sameRoots bp bq e]

theorem grey_lt : ∀ i : Fin 48, grey i.val < 64 := by native_decide
theorem label_fits (b : Colour) (p : Pt) : rimLabel b p < 64 := by
  unfold rimLabel representative
  split
  · rename_i h
    exact grey_lt ⟨_,h.choose_spec.1⟩
  · decide

def selected (b : Colour) (i : Nat) :=
  rootAt b i ∧ representative b (rimPt i) = i
noncomputable def rootCount (b : Colour) := sumIf (List.range 48) (rootAt b)
noncomputable def classCount (b : Colour) := sumIf (List.range 48) (selected b)

private theorem filter_bound (l : List Nat) (r a d : Nat → Prop)
    (ha : ∀ i, a i → r i) (hd : ∀ i, d i → r i) (dis : ∀ i, a i → ¬d i) :
    sumIf l a + sumIf l d ≤ sumIf l r := by
  classical
  unfold sumIf
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases x : a i
    · simp [x,ha i x,dis i x]; omega
    · by_cases y : d i
      · simp [x,y,hd i y]; omega
      · by_cases z : r i <;> simp [x,y,z] <;> omega

theorem loss_bound (b : Colour) :
    losses b (rimLabel b) + classCount b ≤ rootCount b := by
  apply filter_bound
  · exact fun _ h => h.1
  · exact fun _ h => h.1
  · intro i h k
    exact h.2 (congrArg grey k.2)

theorem representative_exists {i : Nat} (hi : i < 48) (h : rootAt b i) :
    ∃ j, Roots b (rimPt i) j ∧ selected b j := by
  have ex : ∃ j, Roots b (rimPt i) j := ⟨i,hi,h,.self⟩
  let j := representative b (rimPt i)
  have hj : Roots b (rimPt i) j := by
    unfold j representative
    rw [dite_eq_left ex]; exact ex.choose_spec
  have eq : Roots b (rimPt i) = Roots b (rimPt j) := by
    have aux {x y} (a : Link b x y) : Roots b x = Roots b y := by
      induction a with
      | self => rfl
      | step _ u v e ih => exact ih.trans (sameRoots u v e)
    exact aux hj.2.2
  refine ⟨j,hj,hj.2.1,?_⟩
  change representative b (rimPt j) = representative b (rimPt i)
  unfold representative
  rw [eq]
end Go13