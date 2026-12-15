import Interior
open Go13 FourColor
namespace GoMap.Sweep.Edge
abbrev Frame := Fin 88
def j (i : Frame) := i.val % 11
def atXY (i : Frame) (u v : ℕ) := point (Rim.tr (i.val/11) (u,v))
def Y (i : Frame) := atXY i (j i) 0
def A (i : Frame) := atXY i (j i) 1
def B (i : Frame) := atXY i (j i+1) 2
def P (i : Frame) := atXY i (j i+1) 1
def Z (i : Frame) := atXY i (j i+2) 0
def U (i : Frame) := atXY i (j i+1) 0
def V (i : Frame) := atXY i (j i+2) 1
def W (i : Frame) := atXY i (j i+3) 0
def D (i : Frame) := atXY i (j i+3) 1
def T (i : Frame) := atXY i (j i-1) 0
def idx (i : Frame) := 10*(i.val/11)+j i-1

theorem normalize : ∀ z, boundary z → ∀ p ∈ diagonal z, ¬boundary p →
    ∃ i : Frame, Z i = z ∧ P i = p := by native_decide

theorem layout : ∀ i, eyeSide (Z i) (P i) (A i) ∧ eyeSide (Z i) (P i) (B i) ∧
    adj (A i) (Y i) ∧ adj (Z i) (U i) ∧ adj (Z i) (V i) ∧
    (∀ t, adj (Y i) t → t = A i ∨ t = U i ∨ (0 < j i ∧ t = T i)) ∧
    (j i < 10 → adj (Z i) (W i) ∧ adj (V i) (D i) ∧ V i ≠ W i ∧
      ∀ t, adj (V i) t → t = Z i ∨ t = P i ∨ t = D i ∨ adj (B i) t) := by native_decide

theorem second_dir : ∀ i, j i < 10 → ∀ d, ahead d (Z i) (P i) →
    ∃ d' : Dir, d' ≠ d ∧ rank d' (W i) < rank d' (Z i) ∧ rank d' (V i) < rank d' (Z i) := by
  native_decide

attribute [local irreducible] ports
theorem port_witness : ∀ i, 0 < j i → ∃ v : Corner, ∃ f : Bool,
    incl (Y i) ∈ lookup v ∧ incl (T i) ∈ lookup v ∧ incl (Y i) ≠ incl (T i) ∧
    targetPos v f = some (P i) := by native_decide

theorem fits : ∀ i, 0 < j i → idx i < 80 ∧ site (idx i) = P i ∧
    ∀ a ∈ (Rim.pattern (idx i)).cells,
    (a.2 = 'B' ∧ (adj (T i) (point a.1) ∨ adj (A i) (point a.1) ∨ adj (B i) (point a.1))) ∨
    (a.2 = 'M' ∧ (point a.1 = T i ∨ point a.1 = A i ∨ point a.1 = B i)) ∨
    (a.2 = 'a' ∧ (point a.1 = Z i ∨ point a.1 = U i ∨ point a.1 = V i ∨
      (j i < 10 ∧ (point a.1 = W i ∨ point a.1 = D i)))) := by native_decide
end GoMap.Sweep.Edge
