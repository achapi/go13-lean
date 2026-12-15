import Slots
import Third
open Go13
namespace GoMap.X
def cap (x y : Pt) := point (2*(x.val%13) - y.val%13,2*(x.val/13) - y.val/13)
def fringe (x y : Pt) := ((diagonal x).filter fun z =>
    decide (across (x,z) = cap x y ∨ vert (x,z) = cap x y)).toFinset.image (fun z => (x,z))

local instance nearOnly (s : Finset Pt) (P : Pt → Prop) [DecidablePred P] :
    Decidable (∀ x ∈ s, P x) := Finset.decidableDforallFinset
local instance edgesOnly (s : Finset Slot) (P : Slot → Prop) [DecidablePred P] :
    Decidable (∀ x ∈ s, P x) := Finset.decidableDforallFinset

def config (x y : Pt) :=
  adj x (cap x y) ∧ cap x y ≠ y ∧
  (∀ w ∈ around y, w ≠ x → w ≠ cap y x →
    ∃ z : Pt, adj x z ∧ z ≠ y ∧ z ≠ cap x y ∧ adj w z) ∧
  (∀ e ∈ fringe x y,
    e.1 = x ∧ e ∈ diags ∧ adj x (across e) ∧ adj x (vert e) ∧
    adj (across e) e.2 ∧ adj (vert e) e.2 ∧ across e ≠ y ∧ vert e ≠ y ∧
    across e ≠ vert e ∧ adj (cap x y) e.2) ∧
  (fringe x y ∪ fringe y x).card = 4 ∧
  ((fringe x y ∪ fringe y x).image Prod.snd).card = 4
set_option synthInstance.maxSize 4096 in
instance (x y : Pt) : Decidable (config x y) := by unfold config; infer_instance
theorem shape {x y} (a : adj x y) (hx : ¬boundary x) (hy : ¬boundary y) : config x y := by
  have t : (Lattice.darts.all fun e =>
      decide (¬boundary e.1 → ¬boundary e.2 → config e.1 e.2)) = true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp t _ (Lattice.dart a)) hx hy
end GoMap.X
