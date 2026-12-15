import Reserve
import MarkSplit
open Go13
namespace GoMap
noncomputable section
open scoped Classical
open GoMap.Lattice
variable {b : Colour} {x y z : Pt}
def orth (z x y : Pt) := decide (horiz z x) ≠ decide (horiz z y)
instance (z x y : Pt) : Decidable (orth z x y) := by unfold orth; infer_instance

def rimClaims (b : Colour) (x : Pt) :=
  if isEye b x ∧ boundary x then
    (around x).filter fun z => boundary z ∧ ∃ y, adj z y ∧ orth z x y ∧ isEye b y
  else ∅
def grantsAt (b : Colour) (x : Pt) :=
  Finset.univ.filter fun p => b p ∧ x ∈ grants p (sees b p)

local instance nearSide (s : Finset Pt) (P : Pt → Prop) [DecidablePred P] :
    Decidable (∀ x ∈ s, P x) := Finset.decidableDforallFinset

theorem rim_direction : ∀ z, boundary z → ∀ x ∈ around z, ∀ y ∈ around z,
    orth z x y → boundary x ∨ boundary y := by native_decide
theorem rim_neighbors : ∀ x, boundary x → ((around x).filter boundary).card = 2 := by native_decide

def inwardPt (x : Pt) := point (min 11 (max 1 (x.val%13)),min 11 (max 1 (x.val/13)))
def shiftedPt (x z : Pt) :=
  if horiz x z then point (z.val%13,(inwardPt x).val/13)
  else point ((inwardPt x).val%13,z.val/13)
theorem inward_dir : ∀ x, boundary x → x ∉ tips →
    adj x (inwardPt x) ∧ (∀ z ∈ around x, boundary z →
      adj (inwardPt x) (shiftedPt x z) ∧ orth (inwardPt x) x (shiftedPt x z) ∧
      (∀ y ∈ around z, orth z x y → shiftedPt x z = y) ∧
      ∀ w ∈ around x, boundary w → shiftedPt x z = shiftedPt x w → z = w) := by native_decide

theorem rim_to_claim {c : Club b} (m : c ∈ rimMarks b) :
    ∃ x, ∃ p ∈ rimClaims b x, InClub c p := by
  obtain ⟨k,q,hq,bq⟩ := Finset.mem_filter.mp m
  obtain ⟨p,x,y,s⟩ := marked_spot (Finset.mem_filter.mp k).2
  have bp : boundary p := s.singleton hq ▸ bq
  have near {u v} (e : adj u v) : v ∈ around u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
  have o : orth p x y := by simp [orth,s.horizontal,s.vertical]
  rcases rim_direction p bp x (near s.px) y (near s.py) o with bx|by'
  · refine ⟨x,p,?_,s.stone⟩
    rw [rimClaims,ite_eq_left ⟨s.east,bx⟩]
    exact Finset.mem_filter.mpr ⟨near (flipAdj s.px),bp,y,s.py,o,s.south⟩
  · refine ⟨y,p,?_,s.stone⟩
    rw [rimClaims,ite_eq_left ⟨s.south,by'⟩]
    exact Finset.mem_filter.mpr ⟨near (flipAdj s.py),bp,x,s.px,Ne.symm o,s.east⟩

theorem rim_total_claims (b : Colour) : (rimMarks b).card ≤ ∑ x, (rimClaims b x).card := by
  choose! f hf using (fun c (m : c ∈ rimMarks b) => rim_to_claim m)
  choose! g hg using hf
  have eq : (rimMarks b).card = ∑ x, ((rimMarks b).filter fun c => f c = x).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  rw [eq]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.card_le_card_of_injOn g
  · intro c m
    obtain ⟨mc,e⟩ := Finset.mem_filter.mp m
    exact e ▸ (hg c mc).1
  · intro c mc d md eq
    exact (hg c (Finset.mem_filter.mp mc).1).2.same (eq.symm ▸ (hg d (Finset.mem_filter.mp md).1).2)

theorem pay_middle (eye : isEye b x) (bd : boundary x) (nt : x ∉ tips)
    (two : 2 ≤ (rimClaims b x).card) : 0 < (grantsAt b x).card := by
  obtain ⟨inside,step⟩ := inward_dir x bd nt
  apply Finset.card_pos.mpr
  refine ⟨inwardPt x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eye.2 _ inside,?_⟩⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,flipAdj inside⟩,eye⟩,
    bd,nt,le_trans two ?_⟩
  rw [rimClaims,ite_eq_left ⟨eye,bd⟩]
  apply Finset.card_le_card_of_injOn (shiftedPt x)
  · intro z m
    obtain ⟨a,k,y,e,o,t⟩ := Finset.mem_filter.mp m
    obtain ⟨i,d,eq,_⟩ := step z a k
    have same := eq y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩) o
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,i⟩,same.symm ▸ t⟩,d⟩
  · intro z mz w mw e
    obtain ⟨a,k,_⟩ := Finset.mem_filter.mp mz
    obtain ⟨d,l,_⟩ := Finset.mem_filter.mp mw
    exact (step z a k).2.2.2 w d l e
end
end GoMap
