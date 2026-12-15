import RotateBoard
import ClauseTools
namespace Go13.Encode
def aBase (k : Nat) :=
  let n := k-4
  3927 + 833*n - n*(n-1)
def leaderBase (k : Nat) :=
  let n := k-4
  11578+1833*n-3*n*(n-1)
def flag (k i : Nat) : Lit := (aBase k + i,true)
def linkVar (k s i : Nat) := leaderBase k + 81*(s-1) + i
def leadRows (k : Nat) : Rows :=
  (List.range 7).flatMap fun t =>
    let s := t+1
    [(linkVar k s 0,true)] :: (List.range 80).flatMap fun i =>
      let x := flag k i
      let y := flag k (perm s i)
      let u := (linkVar k s i,false)
      let v := (linkVar k s (i+1),true)
      [[u,x,neg y],[u,neg x,neg y,v],[u,x,y,v]]
def tenRows (k : Nat) : Rows := [(List.range 10).map (flag k)]
structure Flags (k : Nat) (xs : List Nat) (r : Nat) (a : Val) : Prop where
  bit : ∀ i, i < 80 → (holds a (flag k i) ↔ pick xs r i = true)
  link : ∀ s, 1 ≤ s → s < 8 → ∀ i, i ≤ 80 →
    (a (linkVar k s i) = true ↔ agrees xs r s i)

variable {xs : List Nat} {k r : Nat} {a : Val}
theorem ten_ok (w : Winner xs r) (h : Flags k xs r a)
    (sub : xs.Sublist (List.range 80)) (pos : 0 < xs.length) : good a (tenRows k) := by
  obtain ⟨j,m,v⟩ := first_ten w sub pos
  exact one.mpr ⟨_,List.mem_map.mpr ⟨j,m,rfl⟩,(h.bit j (by have := List.mem_range.mp m; omega)).mpr v⟩

theorem lead_ok (w : Winner xs r) (h : Flags k xs r a) : good a (leadRows k) := by
  apply flat
  intro t ht
  have bound := List.mem_range.mp ht
  let s := t+1
  have ls : 1 ≤ s := by unfold s; omega
  have hs : s < 8 := by unfold s; omega
  have start : a (linkVar k s 0) = true :=
    (h.link s ls hs 0 (by decide)).mpr (by intro j hj; omega)
  intro row m
  rcases List.mem_cons.mp m with e|e
  · subst row; exact last.mpr start
  obtain ⟨i,mi,p⟩ := List.mem_flatMap.mp e
  have hi := List.mem_range.mp mi
  have hj : perm s i < 80 := (perm_ok ⟨s,hs⟩ ⟨i,hi⟩).1
  have no : holds a (linkVar k s i,false) ↔ ¬agrees xs r s i := by
    change a (linkVar k s i) = false ↔ _
    rw [Bool.eq_false_iff,ne_eq,h.link s ls hs i (by omega)]
  have next (u : agrees xs r s i) (eq : pick xs r i = pick xs r (perm s i)) :
      holds a (linkVar k s (i+1),true) := by
    apply (h.link s ls hs _ (by omega)).mpr
    intro j hj
    by_cases t : j = i
    · subst j; exact eq
    · exact u j (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl|rfl
  · rw [cons,cons,last,neg_iff,no,h.bit i hi,h.bit _ hj]
    by_cases u : agrees xs r s i
    · exact .inr (or_iff_not_imp_right.mpr (fun f => lead w hs hi u (not_not.mp f)))
    · exact .inl u
  · rw [cons,cons,cons,last,neg_iff,neg_iff,no,h.bit i hi,h.bit _ hj]
    apply or_iff_not_imp_left.mpr
    intro u
    apply or_iff_not_imp_left.mpr
    intro x
    apply or_iff_not_imp_left.mpr
    intro y
    exact next (not_not.mp u) ((not_not.mp x).trans (not_not.mp y).symm)
  · rw [cons,cons,cons,last,no,h.bit i hi,h.bit _ hj]
    apply or_iff_not_imp_left.mpr
    intro u
    apply or_iff_not_imp_left.mpr
    intro x
    apply or_iff_not_imp_left.mpr
    intro y
    exact next (not_not.mp u) ((Bool.eq_false_iff.mpr x).trans (Bool.eq_false_iff.mpr y).symm)
end Go13.Encode
