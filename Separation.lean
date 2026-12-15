import EyeOwners
open Go13
namespace GoMap.Lattice

/-- The horizontal ray starts just to the right and below the test point. -/
def ray (p x y : Pt) :=
  decide (p.val%13 < x.val%13 ∧ x.val%13 = y.val%13 ∧
    min (x.val/13) (y.val/13) = p.val/13)
def strip (p q x : Pt) :=
  decide (p.val%13 = q.val%13 ∧ p.val%13 < x.val%13 ∧
    max (p.val/13) (q.val/13) = x.val/13)
def darts := (List.finRange 169).flatMap fun p =>
  ((List.finRange 169).filter fun q => decide (adj p q)).map fun q => (p,q)
theorem dart {x y : Pt} (e : adj x y) : (x,y) ∈ darts := by
  exact List.mem_flatMap.mpr ⟨x,List.mem_finRange _,List.mem_map.mpr
    ⟨y,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true e⟩,rfl⟩⟩

/-- Moving a ray across a single disjoint edge changes its parity by the
two endpoint contributions. This identity telescopes along a path. -/
def edgeLaw (a b : Pt × Pt) :=
    a.1 ≠ b.1 → a.1 ≠ b.2 → a.2 ≠ b.1 → a.2 ≠ b.2 →
    (ray a.1 b.1 b.2 ^^ ray a.2 b.1 b.2) =
    (strip a.1 a.2 b.1 ^^ strip a.1 a.2 b.2)
instance (a b) : Decidable (edgeLaw a b) := by unfold edgeLaw; infer_instance
theorem edge_test : ∀ a ∈ darts, ∀ b ∈ darts, edgeLaw a b := by
  have ok : (darts.all fun a => darts.all fun b => decide (edgeLaw a b)) = true := by native_decide
  simpa only [List.all_eq_true,decide_eq_true_eq] using ok

def witness (s : Colour) (x y : Pt) (f : Pt → Bool) :=
  ∀ p q, adj p q → ¬s p → ¬s q → (f p ^^ f q) = (strip p q x ^^ strip p q y)

theorem combine (a b c d u v w : Bool)
    (h : (a ^^ b) = (u ^^ v)) (k : (c ^^ d) = (v ^^ w)) :
    ((a ^^ c) ^^ (b ^^ d)) = (u ^^ w) := by
  rw [Bool.xor_assoc, Bool.xor_left_comm c b, ←Bool.xor_assoc a b, h,k,
    Bool.xor_assoc,←Bool.xor_assoc v v,Bool.xor_self,Bool.false_xor]

variable {x y v p q : Pt} {s t : Colour}
theorem path_parity (h : Path s x y) : ∃ f, witness s x y f := by
  induction h with
  | start => exact ⟨fun _ => false,fun p q _ _ _ => by simp⟩
  | @step z y h e sy ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨fun p => f p ^^ ray p z y,?_⟩
    intro p q d hp hq
    exact combine _ _ _ _ _ _ _ (hf p q d hp hq) (edge_test _ (dart d) _ (dart e)
      (fun k => hp (Eq.mpr (congrArg s k) h.last)) (fun k => hp (Eq.mpr (congrArg s k) sy))
      (fun k => hq (Eq.mpr (congrArg s k) h.last)) (fun k => hq (Eq.mpr (congrArg s k) sy)))

theorem along (h : Path t p q) (dis : ∀ z, t z → ¬ s z) (f : Pt → Bool)
    (flat : ∀ a b, adj a b → ¬ s a → ¬ s b → f a = f b) : f p = f q := by
  induction h with
  | start => rfl
  | step h e hy ih => exact ih.trans (flat _ _ e (dis _ h.last) (dis _ hy))

def horiz (v a : Pt) := v.val/13 = a.val/13
instance (v a : Pt) : Decidable (horiz v a) := by unfold horiz; infer_instance
def jump (v p x y : Pt) :=
  strip v p x ^^ strip v p y ^^ (ray p v x ^^ ray p y v)
local instance short (s : Finset Pt) (P : Pt → Prop) [DecidablePred P] :
    Decidable (∀ x ∈ s, P x) := Finset.decidableDforallFinset
theorem jumps : ∀ v : Pt, ∀ x ∈ around v, ∀ y ∈ around v, ∀ p ∈ around v, ∀ q ∈ around v,
    horiz v x → horiz v y → ¬horiz v p → ¬horiz v q → x ≠ y → p ≠ q →
    jump v p x y ≠ jump v q x y := by native_decide

theorem equals_of_xor {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Opposite pairs of neighbours cannot be joined by disjoint paths that
both avoid the central point. The paths are allowed to repeat vertices. -/
theorem no_cross (left : adj v x) (right : adj v y) (up : adj v p) (down : adj v q)
    (hx : horiz v x) (hy : horiz v y) (hp : ¬horiz v p) (hq : ¬horiz v q)
    (xy : x ≠ y) (pq : p ≠ q) (red : Path s x y) (blue : Path t p q)
    (sv : ¬s v) (tv : ¬t v) (dis : ∀ z, t z → ¬s z) : False := by
  obtain ⟨f,hf⟩ := path_parity red
  let g := fun z => f z ^^ (ray z v x ^^ ray z y v)
  have same : g p = g q := by
    apply along (s := fun z => s z ∨ z = v) blue
    · rintro z hz (k|rfl)
      · exact dis z hz k
      · exact tv hz
    intro a b e na nb
    have av : a ≠ v := fun h => na (.inr h)
    have bv : b ≠ v := fun h => nb (.inr h)
    have ns : ¬s a := fun h => na (.inl h)
    have nt : ¬s b := fun h => nb (.inl h)
    have ax : a ≠ x := fun h => ns (h.symm ▸ red.rev.last)
    have bx : b ≠ x := fun h => nt (h.symm ▸ red.rev.last)
    have ay : a ≠ y := fun h => ns (h.symm ▸ red.last)
    have by' : b ≠ y := fun h => nt (h.symm ▸ red.last)
    have r := edge_test _ (dart e) _ (dart left) av ax bv bx
    have l := edge_test _ (dart e) _ (dart (flipAdj right)) ay av by' bv
    have mid := combine _ _ _ _ _ _ _ l r
    rw [Bool.xor_comm (ray a y v),Bool.xor_comm (ray b y v)] at mid
    have z := combine _ _ _ _ _ _ _ (hf a b e ns nt) mid
    rw [Bool.xor_self] at z
    exact equals_of_xor z
  have diff (z) (e : adj v z) (hz : t z) : jump v z x y = (f v ^^ g z) := by
    unfold jump g
    rw [←hf _ _ e sv (dis _ hz),Bool.xor_assoc]
  have near (u) (e : adj v u) : u ∈ around v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
  apply jumps v _ (near _ left) _ (near _ right) _ (near _ up) _ (near _ down) hx hy hp hq xy pq
  rw [diff p up blue.rev.last,diff q down blue.last,same]
end GoMap.Lattice
