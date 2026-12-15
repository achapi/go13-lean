import Std
namespace Go13.Rim
abbrev XY := Nat × Nat
def rotate (p : XY) : XY := (12 - p.2, p.1)
def tr (r : Nat) (p : XY) : XY :=
  let q := if r ≥ 4 then (12-p.1,p.2) else p
  match r % 4 with
  | 0 => q
  | 1 => rotate q
  | 2 => rotate (rotate q)
  | _ => rotate (rotate (rotate q))

structure Pattern where
  cells : List (XY × Char)
  z : XY
  x : XY
  y : XY

def pattern (idx : Nat) : Pattern :=
  let i := idx % 10 + 1
  let f := tr (idx / 10)
  let rows := ["MBaaa","BMBaa"," BMB ","  B  "]
  let cells := rows.zipIdx.flatMap fun (row,b) =>
    row.toList.zipIdx.filterMap fun (c,a) =>
      if c == ' ' || a+i-1 ≥ 13 then none else some (f (a+i-1,b), c)
  let cells := if i ≥ 2 then (f (i-2,0),'B') :: cells else cells
  ⟨cells, f (i+2,0), f (i+1,1), f (i,0)⟩

def compatible (i j : Nat) : Bool :=
  let a := pattern i
  let b := pattern j
  a.z != b.z && a.x != b.x && a.x != b.y && b.x != a.y &&
    a.cells.all (fun (p,c) => b.cells.all fun (q,d) => p != q || c == d)

def table := ((List.range 80).map fun i =>
  ((List.range 80).map (compatible i)).toArray).toArray
def ok (i j : Nat) : Bool := table[i]![j]!
theorem table_correct : ∀ i j : Fin 80, ok i.val j.val = compatible i.val j.val := by
  native_decide

/-- Branch on the first remaining candidate. The fuel bounds the recursion depth. -/
def atMost : Nat → List Nat → Nat → Bool
  | 0, l, n => decide (l.length ≤ n)
  | _+1, [], _ => true
  | f+1, i::l, n =>
    if l.length < n then true else
    match n with
    | 0 => false
    | k+1 => atMost f l (k+1) && atMost f (l.filter (ok i)) k

theorem sound {f : Nat} {l s : List Nat} {n : Nat}
    (h : atMost f l n = true) (sub : s.Sublist l)
    (pair : s.Pairwise (fun i j => ok i j = true)) : s.length ≤ n := by
  induction f generalizing l s n with
  | zero =>
    simp [atMost] at h
    exact Nat.le_trans sub.length_le h
  | succ f ih =>
    cases l with
    | nil => simpa using Nat.le_trans sub.length_le (Nat.zero_le n)
    | cons i l =>
      simp only [atMost] at h
      split at h
      · have := sub.length_le
        simp at this
        omega
      · cases n with
        | zero => contradiction
        | succ k =>
          obtain ⟨drop,take⟩ := Bool.and_eq_true_iff.mp h
          rcases List.sublist_cons_iff.mp sub with hsub|⟨r,rfl,hsub⟩
          · exact ih drop hsub pair
          · obtain ⟨first,rest⟩ := List.pairwise_cons.mp pair
            have incl := hsub.filter (ok i)
            rw [List.filter_eq_self.mpr first] at incl
            exact Nat.succ_le_succ (ih take incl rest)

def Packing (s : List Nat) : Prop :=
  s.Sublist (List.range 80) ∧ s.Pairwise (fun i j => compatible i j = true)

theorem bound {s : List Nat} (h : Packing s) : s.length ≤ 12 := by
  have checked : atMost 80 (List.range 80) 12 = true := by native_decide
  apply sound checked h.1
  have aux (l : List Nat) (sub : l.Sublist (List.range 80))
      (pair : l.Pairwise (fun i j => compatible i j = true)) :
      l.Pairwise (fun i j => ok i j = true) := by
    induction l with
    | nil => exact .nil
    | cons i l ih =>
      obtain ⟨a,b⟩ := List.pairwise_cons.mp pair
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih ((List.sublist_cons_self i l).trans sub) b⟩
      intro j hj
      have hi := List.mem_range.mp (sub.subset (List.mem_cons_self ..))
      have hj' := List.mem_range.mp (sub.subset (List.mem_cons_of_mem _ hj))
      exact (table_correct ⟨i,hi⟩ ⟨j,hj'⟩).trans (a j hj)
  exact aux s h.1 h.2

theorem attained : ∃ s, Packing s ∧ s.length = 12 := by
  refine ⟨[0,7,15,20,27,35,45,50,57,65,70,77],?_,rfl⟩
  unfold Packing
  native_decide
end Go13.Rim