import Sweep
import RotateBoard
import RimSeparation
open Go13 Go13.Encode
namespace GoMap.Sweep
abbrev Dir := Fin 4
def view (d : Dir) := move d.val
def height (p : Pt) := 13 * (p.val / 13 + p.val % 13) + p.val % 13
def rank (d : Dir) (p : Pt) := height (view d p)
def ahead (d : Dir) (z p : Pt) :=
  (view d p).val%13 + 1 = (view d z).val%13 ∧ (view d p).val/13 + 1 = (view d z).val/13
instance (d z p) : Decidable (ahead d z p) := by unfold ahead; infer_instance
theorem rank_inj (d : Dir) : Function.Injective (rank d) := by
  have t : ∀ d : Dir, ∀ x y : Pt, rank d x = rank d y → x = y := by native_decide
  exact t d
theorem view_inj (d : Dir) : Function.Injective (view d) :=
  move_inj (by omega : d.val < 8)
theorem view_adj (d : Dir) (x y : Pt) : adj (view d x) (view d y) ↔ adj x y :=
  isometry ⟨d.val,by omega⟩ x y
theorem view_near : ∀ d : Dir, ∀ x y : Pt, near8 x y → near8 (view d x) (view d y) := by native_decide
theorem view_rim : ∀ d : Dir, ∀ x : Pt, boundary x → boundary (view d x) := by native_decide
theorem dir_exists : ∀ z, ∀ p ∈ diagonal z, ∃ d : Dir, ahead d z p := by native_decide
theorem ahead_unique {d z p q} (a : ahead d z p) (k : ahead d z q) : p = q := by
  apply view_inj d
  apply Fin.ext
  unfold ahead at *
  omega

def west (p : Pt) := point (p.val%13,p.val/13-1)
def north (p : Pt) := point (p.val%13-1,p.val/13)
def upOne (z p : Pt) := point (z.val%13,p.val/13)
def leftOne (z p : Pt) := point (p.val%13,z.val/13)
theorem aim_test : ∀ z, ∀ p ∈ diagonal z, ∀ d, ahead d z p →
    let a := upOne z p
    let c := leftOne z p
    adj z a ∧ adj z c ∧ rank d a < rank d z ∧ rank d c < rank d z ∧
    (Lattice.ray (view d p) (view d a) (view d z) ^^
      Lattice.ray (view d p) (view d z) (view d c)) = true := by native_decide
theorem ray_block : ∀ d : Dir, ∀ z, ∀ p ∈ diagonal z, ahead d z p →
    ∀ e ∈ Lattice.darts, rank d e.1 < rank d z → rank d e.2 < rank d z →
    Lattice.ray (view d p) (view d e.1) (view d e.2) = false := by
  have f : ∀ d : Dir, ∀ z, ∀ p ∈ diagonal z, ahead d z p →
      (Lattice.darts.all fun e => decide (rank d e.1 < rank d z → rank d e.2 < rank d z →
        Lattice.ray (view d p) (view d e.1) (view d e.2) = false)) = true := by native_decide
  simpa only [List.all_eq_true,decide_eq_true_eq] using f
end GoMap.Sweep
