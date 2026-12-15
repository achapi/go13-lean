import Masks
open FourColor Equiv Equiv.Perm Relation
namespace GoMap
variable {D V : Type} [Fintype D]

/-- Collapse the darts at a vertex, keeping the links due to the edge permutation. -/
def arc (g : Hypermap D) (tag : D → V) (i j : V) : Prop :=
  ∃ x, tag x = i ∧ tag (g.edge x) = j

noncomputable def components (r : V → V → Prop) : ℕ :=
  Nat.card (Quotient (compSetoid r))

omit [Fintype D] in
theorem projection (g : Hypermap D) (tag : D → V)
    (onto : Function.Surjective tag)
    (fiber : ∀ x y, tag x = tag y → g.gcompSetoid x y)
    (uniform : (∀ x, tag (g.node x) = tag x) ∨ (∀ x, tag (g.face x) = tag x)) :
    g.compCount = components (arc g tag) := by
  let r := arc g tag
  have pair (x : D) : EqvGen r (tag x) (tag (g.edge x)) :=
    .rel _ _ ⟨x,rfl,rfl⟩
  have node (x : D) : EqvGen r (tag x) (tag (g.node x)) := by
    rcases uniform with h|h
    · rw [h]; exact .refl _
    · have k := h (g.edge (g.node x))
      rw [g.nodeK] at k
      exact .symm _ _ (k.symm ▸ pair (g.node x))
  have face (x : D) : EqvGen r (tag x) (tag (g.face x)) := by
    rcases uniform with h|h
    · have k := h (g.face x)
      have t := pair (g.node (g.face x))
      rw [g.faceK,k] at t
      exact .symm _ _ t
    · rw [h]; exact .refl _
  have forwards {a b} (t : g.gcompSetoid a b) : EqvGen r (tag a) (tag b) := by
    change EqvGen g.GLink a b at t
    induction t with
    | rel x y e =>
      rcases e with e|e|e
      · subst y; exact pair x
      · subst y; exact node x
      · subst y; exact face x
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ h k => exact .trans _ _ _ h k
  have backwards {i j} (t : EqvGen r i j) :
      ∀ a b, tag a = i → tag b = j → g.gcompSetoid a b := by
    induction t with
    | rel i j e =>
      obtain ⟨x,h,k⟩ := e
      intro a b u v
      exact g.gcompSetoid.trans' (fiber a x (u.trans h.symm))
        (g.gcompSetoid.trans' (.rel _ _ (g.glink_edge x)) (fiber _ _ (k.trans v.symm)))
    | refl i => exact fun a b u v => fiber a b (u.trans v.symm)
    | symm _ _ _ ih => exact fun a b u v => g.gcompSetoid.symm' (ih b a v u)
    | trans i j k _ _ ih jk =>
      obtain ⟨x,hx⟩ := onto j
      exact fun a b u v => g.gcompSetoid.trans' (ih a x u hx) (jk x b hx v)
  let f : Quotient g.gcompSetoid → Quotient (compSetoid r) :=
    Quotient.lift (fun x => Quotient.mk _ (tag x)) (fun _ _ h => Quotient.sound (forwards h))
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro a b
    refine Quotient.inductionOn₂ a b fun x y t => ?_
    exact Quotient.sound (backwards (i := tag x) (j := tag y)
      (Quotient.exact (s := compSetoid r) t) x y rfl rfl)
  · intro b
    refine Quotient.inductionOn b fun i => ?_
    obtain ⟨x,rfl⟩ := onto i
    exact ⟨Quotient.mk _ x,rfl⟩

theorem fibersOfCount (p : Perm D) (tag : D → V)
    (onto : Function.Surjective tag) (step : ∀ d, tag (p d) = tag d)
    (count : cycleCount p = Nat.card V) :
    ∀ x y, tag x = tag y → p.SameCycle x y := by
  have const {x y} (t : p.SameCycle x y) : tag x = tag y := by
    rw [sameCycle_iff_reflTransGen] at t
    induction t with
    | refl => rfl
    | tail _ h ih => rw [h,step]; exact ih
  let f : Quotient (SameCycle.setoid p) → V :=
    Quotient.lift tag (fun _ _ t => const t)
  have sur : Function.Surjective f := by
    intro v
    obtain ⟨x,rfl⟩ := onto v
    exact ⟨Quotient.mk _ x,rfl⟩
  have bij := (Nat.bijective_iff_surjective_and_card f).mpr ⟨sur,count⟩
  exact fun x y e => Quotient.exact (bij.1 (a₁ := Quotient.mk _ x) (a₂ := Quotient.mk _ y) e)

theorem nodeFiber (g : Hypermap D) {x y} (h : g.node.SameCycle x y) :
    g.gcompSetoid x y := by
  rw [sameCycle_iff_reflTransGen] at h
  induction h with
  | refl => exact .refl _
  | tail _ e ih => exact .trans _ _ _ ih (.rel _ _ (Or.inr (Or.inl e)))

theorem faceFiber (g : Hypermap D) {x y} (h : g.face.SameCycle x y) :
    g.gcompSetoid x y := by
  rw [sameCycle_iff_reflTransGen] at h
  induction h with
  | refl => exact .refl _
  | tail _ e ih => exact .trans _ _ _ ih (.rel _ _ (Or.inr (Or.inr e)))
end GoMap