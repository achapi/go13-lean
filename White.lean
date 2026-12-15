import Board
namespace Go13
def emptyAt (b : Colour) : Colour := fun i => ¬b i
def region (b : Colour) (p : Pt) : Colour := Path (emptyAt b) p
def Clear (b : Colour) (x : Pt) := ¬ b x ∧ ∀ y, adj x y → ¬ b y
/-- Deleting x leaves all the other vertices of the region connected. -/
def Candidate (b : Colour) (p x : Pt) : Prop :=
  region b p x ∧ Clear b x ∧ ∀ i j, region b p i → region b p j →
    i ≠ x → j ≠ x → Path (fun z => region b p z ∧ z ≠ x) i j

def exceptPair (b : Colour) (p x y : Pt) : Colour :=
  fun z => region b p z ∧ z ≠ x ∧ z ≠ y

variable {b : Colour} {p x y i : Pt}
private theorem touches {s w : Colour} (h : Path s i y) (hi : w i) (hne : i ≠ y)
    (inc : ∀ z, s z → z ≠ y → w z) : ∃ z, Path w i z ∧ adj z y := by
  have help {k : Pt} (a : Path s i k) :
      Path w i k ∨ ∃ z, Path w i z ∧ adj z y := by
    induction a with
    | start => exact Or.inl (.start hi)
    | @step j k _ e t ih =>
      rcases ih with q|q
      · by_cases eq : k = y
        · exact Or.inr ⟨j,q,eq ▸ e⟩
        · exact Or.inl (.step q e (inc k t eq))
      · exact Or.inr q
  cases h with
  | start =>
    exact False.elim (hne rfl)
  | @step j _ a e _ =>
    rcases help a with q|q
    · exact ⟨j,q,e⟩
    · exact q

private theorem witness {w : Colour} (clear : Clear b x)
    (nw : ¬w x) (near : ∀ z, adj x z → w z)
    (e : ∃ z, Path w i z ∧ adj z x) :
    Liberty w b i x ∧ Dead (Filled w b i) w x ∧
    ∀ z, Path (Filled w b i) x z → z = x := by
  have lib : Liberty w b i x := ⟨nw,clear.1,e⟩
  have only : ∀ z, Path (Filled w b i) x z → z = x := by
    intro z a
    induction a with
    | start => rfl
    | step _ h t ih =>
      subst_vars
      exact False.elim (t.elim (clear.2 _ h) (fun a => a.1 (near _ h)))
  refine ⟨lib,⟨Or.inr lib,?_⟩,only⟩
  rintro ⟨q,_,n,z,a,d⟩
  exact n (near q (only z a ▸ d))

theorem candidates_clique (P : Perfect b) (A : Candidate b p x)
    (B : Candidate b p y) (ne : x ≠ y) : adj x y := by
  apply Classical.byContradiction
  intro far
  let w := exceptPair b p x y
  have edgeX : ∀ z, adj x z → w z := by
    intro z d
    refine ⟨.step A.1 d (A.2.1.2 _ d),?_,?_⟩
    · intro eq; subst z; unfold adj at d; omega
    · exact fun eq => far (eq ▸ d)
  have edgeY : ∀ z, adj y z → w z := by
    intro z d
    refine ⟨.step B.1 d (B.2.1.2 _ d),?_,?_⟩
    · exact fun eq => far (flipAdj (eq ▸ d))
    · intro eq; subst z; unfold adj at d; omega
  apply P.2 w
  refine ⟨fun _ h => h.1.last,?_,?_⟩
  · have grid : ∀ i : Pt, ∃ z, adj i z := by native_decide
    obtain ⟨z,d⟩ := grid x
    exact ⟨z,edgeX z d⟩
  intro i hi
  have px := B.2.2 i x hi.1 A.1 hi.2.2 ne
  have py := A.2.2 i y hi.1 B.1 hi.2.1 ne.symm
  have tx := touches px hi hi.2.1 (fun _ a n => ⟨a.1,n,a.2⟩)
  have ty := touches py hi hi.2.2 (fun _ a n => ⟨a.1,a.2,n⟩)
  obtain ⟨l,d,h⟩ := witness A.2.1 (fun a => a.2.1 rfl) edgeX tx
  obtain ⟨_,d',_⟩ := witness B.2.1 (fun a => a.2.2 rfl) edgeY ty
  exact ⟨⟨x,l⟩,x,y,d,d',fun u => ne (h y u).symm⟩

def parity (i : Pt) := (i.val / 13 + i.val % 13) % 2
theorem parity_unique (P : Perfect b) (A : Candidate b p x)
    (B : Candidate b p y) (eq : parity x = parity y) : x = y := by
  have chess : ∀ a b, adj a b → parity a ≠ parity b := by native_decide
  exact Classical.byContradiction fun h => chess x y (candidates_clique P A B h) eq
end Go13