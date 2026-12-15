import Model
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Lex
namespace Go13.Encode
def comp (r s : Nat) :=
  (r%4 + (if r < 4 then s%4 else 4-s%4)) % 4 +
    (if (r < 4) = (s < 4) then 0 else 4)
def perm (r i : Nat) := 10 * comp r (i/10) + i%10
def move (r : Nat) (p : Pt) := point (Rim.tr r (p.val%13,p.val/13))
def orient (b : Colour) (r : Nat) : Colour := fun p => b (move r p)
def pick (xs : List Nat) (r i : Nat) := xs.contains (perm r i)
def score (xs : List Nat) (r : Nat) :=
  (List.range 80).map (fun i => (pick xs r i).toNat)
theorem composition : ∀ r s : Fin 8, comp r.val s.val < 8 ∧
    ∀ i : Fin 80, perm (comp r.val s.val) i.val = perm r.val (perm s.val i.val) := by
  native_decide
theorem perm_ok : ∀ r : Fin 8, ∀ i : Fin 80, perm r.val i.val < 80 ∧
    (∀ j : Fin 80, perm r.val i.val = perm r.val j.val → i = j) := by native_decide
theorem shift : ∀ i : Fin 80, perm (i.val/10) (i.val%10) = i.val := by native_decide
def Winner (xs : List Nat) (r : Nat) :=
  r < 8 ∧ ∀ s < 8, score xs s ≤ score xs r
theorem winner (xs : List Nat) : ∃ r, Winner xs r := by
  obtain ⟨r,m,h⟩ := Finset.exists_max_image (Finset.range 8) (score xs)
    ⟨0,Finset.mem_range.mpr (by decide)⟩
  exact ⟨r,Finset.mem_range.mp m,fun s hs => h s (Finset.mem_range.mpr hs)⟩
variable {xs : List Nat} {r : Nat}
theorem wins (h : Winner xs r) {s i : Nat} (hs : s < 8) (hi : i < 80)
    (eq : ∀ j < i, pick xs r j = pick xs s j)
    (one : pick xs s i = true) : pick xs r i = true := by
  by_contra n
  apply (not_lt_of_ge (h.2 s hs))
  apply List.lt_iff_exists.mpr
  right
  refine ⟨i,by simp [score,hi],by simp [score,hi],?_,?_⟩
  · intro j hj
    simp only [score,List.getElem_map,List.getElem_range,eq j hj]
  · simp [score,Bool.eq_false_iff.mpr n,one]

theorem first_ten (h : Winner xs r) (site : xs.Sublist (List.range 80))
    (pos : 0 < xs.length) : ∃ j ∈ List.range 10, pick xs r j = true := by
  obtain ⟨i,mi⟩ := List.exists_mem_of_length_pos pos
  have hi := List.mem_range.mp (site.subset mi)
  let s := i / 10
  have hs : s < 8 := by unfold s; omega
  have ex : ∃ j, j < 10 ∧ pick xs s j = true := by
    refine ⟨i%10,by omega,List.contains_iff_mem.mpr ?_⟩
    have eq : perm s (i%10) = i := shift ⟨i,hi⟩
    rwa [eq]
  let a := Nat.find ex
  obtain ⟨ha,pa⟩ := Nat.find_spec ex
  change a < 10 at ha
  change pick xs s a = true at pa
  by_contra fail
  have none (j) (k : j < 10) : pick xs r j = false :=
    Bool.eq_false_iff.mpr (fun m => fail ⟨j,List.mem_range.mpr k,m⟩)
  have w := wins h hs (i := a) (by omega) (fun j hj => by
    rw [none j (by omega)]
    exact (Bool.eq_false_iff.mpr (fun e => Nat.find_min ex hj ⟨by omega,e⟩)).symm) pa
  exact Bool.false_ne_true ((none a ha).symm.trans w)

def agrees (xs : List Nat) (r s i : Nat) : Prop :=
  ∀ j < i, pick xs r j = pick xs r (perm s j)
theorem lead (h : Winner xs r) {s i : Nat} (hs : s < 8) (hi : i < 80)
    (a : agrees xs r s i) (yes : pick xs r (perm s i) = true) :
    pick xs r i = true := by
  have co := composition ⟨r,h.1⟩ ⟨s,hs⟩
  have e (j : Nat) (k : j < 80) :
      pick xs (comp r s) j = pick xs r (perm s j) :=
    congrArg xs.contains (co.2 ⟨j,k⟩)
  exact wins h co.1 hi (fun j hj => (a j hj).trans (e j (by omega)).symm) ((e i hi).trans yes)
end Go13.Encode
