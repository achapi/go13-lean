import FourColor.Euler
/-!
Euler duality for complementary selections of edges of a connected planar map.
Uses the hypermap conventions and proofs of Chris Emery's FourColor development.
Unlike deleting darts, splitting the edge involution keeps isolated vertices.
-/
open FourColor Equiv Equiv.Perm
namespace GoMap

variable {D : Type} [Fintype D]

noncomputable def classes (a : Setoid D) := Nat.card (Quotient a)
def Refines (a b : Setoid D) := ∀ x y, a x y → b x y

theorem classes_anti {a b : Setoid D} (le : Refines a b) :
    classes b ≤ classes a := by
  let f : Quotient a → Quotient b := Quotient.lift (Quotient.mk b)
    (fun x y h => Quotient.sound (le x y h))
  apply Nat.card_le_card_of_surjective f
  intro q
  induction q using Quotient.inductionOn with
  | _ x => exact ⟨Quotient.mk a x,rfl⟩

def Joined (a b : Setoid D) := ∀ r : Setoid D, Refines a r → Refines b r → ∀ x y, r x y

/-- Each merger of two b-classes along an a-edge consumes a distinct merger
of classes of their common refinement. -/
theorem incidence (a b c : Setoid D) (ca : Refines c a) (cb : Refines c b)
    (join : Joined a b) : classes a + classes b ≤ classes c + 1 := by
  classical
  by_cases le : Refines a b
  · have h := join b le (fun _ _ k => k)
    have : Subsingleton (Quotient b) := by
      constructor
      intro x y
      induction x using Quotient.inductionOn with
      | _ i =>
        induction y using Quotient.inductionOn with
        | _ j => exact Quotient.sound (h _ _)
    have small : classes b ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr (by assumption)
    exact Nat.add_le_add (classes_anti ca) small
  · unfold Refines at le
    simp only [not_forall] at le
    obtain ⟨x,y,hxy,nxy⟩ := le
    let b' := FourColor.Setoid.adjoin b x y
    let c' := FourColor.Setoid.adjoin c x y
    have hb : classes b' + 1 = classes b :=
      FourColor.Setoid.card_quotient_adjoin_of_not nxy
    have hc : classes c' + 1 = classes c :=
      FourColor.Setoid.card_quotient_adjoin_of_not (fun h => nxy (cb _ _ h))
    have ca' : Refines c' a := fun _ _ k => FourColor.Setoid.adjoin_le ca hxy k
    have cb' : Refines c' b' := fun _ _ k =>
      FourColor.Setoid.adjoin_le (fun u v z => FourColor.Setoid.le_adjoin b x y (cb u v z))
        (FourColor.Setoid.adjoin_rel b x y) k
    have join' : Joined a b' := fun r ar br =>
      join r ar (fun _ _ k => br _ _ (FourColor.Setoid.le_adjoin b x y k))
    have ih := incidence a b' c' ca' cb' join'
    omega
termination_by classes b
decreasing_by exact Nat.lt_of_succ_le hb.le

/-- The two maps share a boundary permutation, with opposite orientations. -/
def first (G : Hypermap D) (p : Perm D) : Hypermap D :=
  ⟨p, G.node, G.node⁻¹ * p⁻¹, by rw [← mul_assoc, mul_inv_cancel, one_mul, inv_mul_cancel]⟩
def second (G : Hypermap D) (p : Perm D) : Hypermap D :=
  ⟨G.edge * p⁻¹, p * G.node, G.face, by
    rw [← mul_assoc, mul_assoc p G.node G.face, mul_assoc p (G.node * G.face), G.node_face_edge, mul_one, mul_inv_cancel]⟩

theorem boundary_incidence (G : Hypermap D) (conn : G.Connected) (p : Perm D) :
    (first G p).compCount + (second G p).compCount ≤ cycleCount (first G p).face + 1 := by
  apply incidence (first G p).gcompSetoid (second G p).gcompSetoid
    (SameCycle.setoid (first G p).face)
  · intro x y h
    change (first G p).face.SameCycle x y at h
    rw [sameCycle_iff_reflTransGen] at h
    induction h with
    | refl => exact .refl _
    | @tail u v _ e ih => exact .trans _ _ _ ih (.rel _ _ (Or.inr (Or.inr e)))
  · intro x y h
    have eq : (first G p).face = (second G p).node⁻¹ := by
      change G.node⁻¹ * p⁻¹ = (p * G.node)⁻¹
      rw [mul_inv_rev]
    change (first G p).face.SameCycle x y at h
    rw [eq,sameCycle_inv,sameCycle_iff_reflTransGen] at h
    induction h with
    | refl => exact .refl _
    | @tail u v _ e ih => exact .trans _ _ _ ih (.rel _ _ (Or.inr (Or.inl e)))
  · intro r ar br x y
    have path := G.connected_clink conn x y
    induction path with
    | refl => exact r.refl' _
    | @tail u v _ e ih =>
      apply r.trans' ih
      rcases e with h|h
      · exact r.symm' (ar v u (.rel _ _ (Or.inr (Or.inl h))))
      · exact br u v (.rel _ _ (Or.inr (Or.inr h.symm)))

/-- Euler's formula on both sides forces equality in the incidence bound. -/
theorem complementary (G : Hypermap D) (conn : G.Connected) (plan : G.Planar)
    (p : Perm D) (split : cycleCount p + cycleCount (G.edge * p⁻¹) =
      Nat.card D + cycleCount G.edge) :
    (first G p).Planar ∧ (second G p).Planar ∧
    (first G p).compCount + (second G p).compCount = cycleCount (first G p).face + 1 ∧
    (first G p).compCount + Nat.card D =
      (second G p).compCount + cycleCount G.node + cycleCount p - 1 := by
  have hu := boundary_incidence G conn p
  have he := G.evenGenus
  have ha := (first G p).evenGenus
  have hb := (second G p).evenGenus
  have eq : cycleCount (second G p).node = cycleCount (first G p).face := by
    change cycleCount (p * G.node) = cycleCount (G.node⁻¹ * p⁻¹)
    rw [← mul_inv_rev,cycleCount_inv]
  unfold Hypermap.EvenGenus Hypermap.EulerLhs Hypermap.EulerRhs at he ha hb
  rw [eq] at hb
  change G.compCount = 1 at conn
  change G.genus = 0 at plan
  change 2 * (first G p).compCount + Nat.card D = 2 * (first G p).genus +
    (cycleCount p + (cycleCount G.node + cycleCount (first G p).face)) at ha
  change 2 * (second G p).compCount + Nat.card D = 2 * (second G p).genus +
    (cycleCount (G.edge * p⁻¹) + (cycleCount (first G p).face + cycleCount G.face)) at hb
  unfold Hypermap.Planar
  omega
end GoMap