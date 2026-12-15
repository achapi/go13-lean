import Separation
import RimLabels
import ClauseTools
open Go13
namespace GoMap.Lattice

def leaps := (List.finRange 169).flatMap fun p =>
  ((List.finRange 169).filter fun q => decide (near8 p q)).map fun q => (p,q)
theorem leap {x y : Pt} (e : near8 x y) : (x,y) ∈ leaps := by
  exact List.mem_flatMap.mpr ⟨x,List.mem_finRange _,List.mem_map.mpr
    ⟨y,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true e⟩,rfl⟩⟩

def sweep (p q x : Pt) :=
  let z := if p.val/13 < q.val/13 then q else p
  decide (p.val/13 ≠ q.val/13 ∧ z.val/13 = x.val/13 ∧ z.val%13 < x.val%13)
def rayEnd (p x : Pt) := if p.val%13 = 0 then decide (p.val/13 < x.val/13)
  else decide (p.val/13 = 0 ∧ x.val/13 = 0 ∧ p.val%13 < x.val%13)
def sweepEnd (x p : Pt) := if x.val%13 = 12 then decide (x.val/13 ≤ p.val/13)
  else decide (x.val/13 = 12 ∧ p.val/13 = 12 ∧ p.val%13 < x.val%13)
def cut (p x : Pt) := rayEnd p x ^^ sweepEnd x p

def leapLaw (a b : Pt × Pt) :=
  a.1 ≠ b.1 → a.1 ≠ b.2 → a.2 ≠ b.1 → a.2 ≠ b.2 →
  (ray a.1 b.1 b.2 ^^ ray a.2 b.1 b.2) =
    (sweep a.1 a.2 b.1 ^^ sweep a.1 a.2 b.2)
instance (a b) : Decidable (leapLaw a b) := by unfold leapLaw; infer_instance
theorem leap_test : ∀ a ∈ leaps, ∀ b ∈ darts, leapLaw a b := by
  have ok : (leaps.all fun a => darts.all fun b => decide (leapLaw a b)) = true := by native_decide
  simpa only [List.all_eq_true,decide_eq_true_eq] using ok

theorem ray_ends : ∀ p : Pt, boundary p → ∀ e ∈ darts, p ≠ e.1 → p ≠ e.2 →
    ray p e.1 e.2 = (rayEnd p e.1 ^^ rayEnd p e.2) := by
  have ok : ∀ p : Pt, boundary p → (darts.all fun e => decide (p ≠ e.1 → p ≠ e.2 →
    ray p e.1 e.2 = (rayEnd p e.1 ^^ rayEnd p e.2))) = true := by native_decide
  simpa only [List.all_eq_true,decide_eq_true_eq] using ok
theorem sweep_ends : ∀ x : Pt, boundary x → ∀ e ∈ leaps, e.1 ≠ x → e.2 ≠ x →
    sweep e.1 e.2 x = (sweepEnd x e.1 ^^ sweepEnd x e.2) := by
  have ok : ∀ x : Pt, boundary x → (leaps.all fun e => decide (e.1 ≠ x → e.2 ≠ x →
    sweep e.1 e.2 x = (sweepEnd x e.1 ^^ sweepEnd x e.2))) = true := by native_decide
  simpa only [List.all_eq_true,decide_eq_true_eq] using ok

variable {b : Colour} {x y p q : Pt}
theorem white_ray (path : Go13.region b x y) :
    ∃ f : Pt → Bool, (∀ p q, near8 p q → b p → b q →
      (f p ^^ f q) = (sweep p q x ^^ sweep p q y)) ∧
    (∀ p, boundary p → b p → f p = (rayEnd p x ^^ rayEnd p y)) := by
  induction path with
  | start => exact ⟨fun _ => false,by intros; simp,by intros; simp⟩
  | @step z y h e ny ih =>
    obtain ⟨f,hf,ends⟩ := ih
    have nz : ¬b z := h.last
    have avoid {a : Pt} (h : b a) {w : Pt} (n : ¬b w) : a ≠ w := fun k => n (k ▸ h)
    refine ⟨fun p => f p ^^ ray p z y,?_,?_⟩
    · intro p q a u v
      exact combine _ _ _ _ _ _ _ (hf p q a u v) (leap_test _ (leap a) _ (dart e)
        (avoid u nz) (avoid u ny) (avoid v nz) (avoid v ny))
    · intro p a u
      have k : ray p z y = _ := ray_ends p a _ (dart e) (avoid u nz) (avoid u ny)
      dsimp only
      rw [ends p a u,k]
      dsimp only
      simp only [Bool.xor_assoc,←Bool.xor_assoc (rayEnd p z) (rayEnd p z),Bool.xor_self,Bool.false_xor]

private theorem cancel (a b c d : Bool) (e : (a ^^ b) = (c ^^ d)) :
    (a ^^ c) = (b ^^ d) := by revert e; decide +revert

theorem cut_const (hx : boundary x) (hy : boundary y) (path : Go13.region b x y)
    (path' : Link b p q) (bp : b p) (bq : b q) (hp : boundary p) (hq : boundary q) :
    (cut p x ^^ cut p y) = (cut q x ^^ cut q y) := by
  obtain ⟨f,hf,ends⟩ := white_ray path
  let g := fun z => f z ^^ (sweepEnd x z ^^ sweepEnd y z)
  have nx : ¬b x := path.rev.last
  have ny : ¬b y := path.last
  have walk {a z : Pt} (t : Link b a z) : g a = g z := by
    induction t with
    | self => rfl
    | @step u v _ bu bv e ih =>
      apply ih.trans
      have avoid {a : Pt} (h : b a) {w : Pt} (n : ¬b w) : a ≠ w := fun k => n (k ▸ h)
      have r := hf u v e bu bv
      have l : sweep u v x = _ := sweep_ends x hx _ (leap e) (avoid bu nx) (avoid bv nx)
      have k : sweep u v y = _ := sweep_ends y hy _ (leap e) (avoid bu ny) (avoid bv ny)
      rw [l,k] at r
      dsimp only at r
      rw [Bool.xor_assoc,Bool.xor_left_comm (sweepEnd x v),←Bool.xor_assoc] at r
      exact cancel _ _ _ _ r
  have rim (z) (e : boundary z) (h : b z) : g z = (cut z x ^^ cut z y) := by
    unfold g cut
    rw [ends z e h,Bool.xor_assoc,Bool.xor_left_comm (rayEnd z y),←Bool.xor_assoc]
  rw [←rim p hp bp,←rim q hq bq,walk path']
end GoMap.Lattice
