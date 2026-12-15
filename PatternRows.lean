import LabelRows
import LexRows
namespace Go13.Encode
def cellsInFile (i : Nat) :=
  let cs := (Rim.pattern i).cells
  if i%10 = 0 then cs else cs.drop 1 ++ cs.take 1

def encoding (p : Rim.XY × Char) : Lit :=
  let x := point p.1
  if p.2 = 'B' then B x else if p.2 = 'M' then (M x,true) else neg (B x)

def sitesRows (k : Nat) : Rows :=
  (List.range 80).flatMap fun i =>
    ((cellsInFile i).map (fun p => [neg (flag k i),encoding p])) ++
    (((List.range 80).filter (fun j => decide (i < j) && !(Rim.ok i j))).map
      (fun j => [neg (flag k i),neg (flag k j)]))

theorem move_sites : ∀ r : Fin 8, ∀ i : Fin 80, ∀ p ∈ cellsInFile i.val,
    ∃ q ∈ (Rim.pattern (perm r.val i.val)).cells,
      move r.val (point p.1) = point q.1 ∧ p.2 = q.2 := by native_decide
theorem compat : ∀ r : Fin 8, ∀ i j : Fin 80,
    Rim.ok (perm r.val i.val) (perm r.val j.val) = Rim.ok i.val j.val ∧
    Rim.ok i.val j.val = Rim.ok j.val i.val := by native_decide

theorem fits_pair {xs : List Nat} (pk : Rim.Packing xs) {i j : Nat}
    (m : i ∈ xs) (n : j ∈ xs) (ne : i ≠ j) : Rim.ok i j = true := by
  induction xs with
  | nil => simp at m
  | cons a xs ih =>
    obtain ⟨sub,pair⟩ := pk
    obtain ⟨hd,tl⟩ := List.pairwise_cons.mp pair
    have hi := List.mem_range.mp (sub.subset m)
    have hj := List.mem_range.mp (sub.subset n)
    rcases List.mem_cons.mp m with rfl|mi <;> rcases List.mem_cons.mp n with e|nj
    · exact (ne e.symm).elim
    · exact (Rim.table_correct ⟨_,hi⟩ ⟨_,hj⟩).trans (hd _ nj)
    · subst a
      exact (compat 0 ⟨i,hi⟩ ⟨j,hj⟩).2.trans
        ((Rim.table_correct ⟨_,hj⟩ ⟨_,hi⟩).trans (hd _ mi))
    · exact ih ⟨(List.sublist_cons_self _ _).trans sub,tl⟩ mi nj

variable {b : Colour} {xs : List Nat} {k r : Nat} {a : Val}
theorem code_ok (h : Basic b a) (p : Rim.XY × Char)
    (e : cellCode b p.1 = p.2) : holds a (encoding p) := by
  unfold encoding
  simp only [← e,cellCode]
  by_cases u : b (point p.1)
  · simp [u,stone_ok h]
  by_cases v : isEye b (point p.1)
  · simp only [u,v,ite_false,ite_true]
    exact (h.eye _).mpr v
  · simp [u,v,neg_iff,stone_ok h]

theorem sites_ok (h : Basic (orient b r) a) (f : Flags k xs r a)
    (w : Winner xs r) (loc : Locations b xs) : good a (sitesRows k) := by
  apply flat
  intro i hi
  have u := List.mem_range.mp hi
  rw [app]
  constructor
  · intro row m
    obtain ⟨p,t,rfl⟩ := List.mem_map.mp m
    rw [cons,last,neg_iff,f.bit i u]
    by_cases on : pick xs r i = true
    · right
      obtain ⟨q,hq,eq,same⟩ := move_sites ⟨r,w.1⟩ ⟨i,u⟩ p t
      exact code_ok h p ((cell_move w.1 b p.1 q.1 eq).trans
        ((loc.fits _ (List.contains_iff_mem.mp on) q hq).trans same.symm))
    · exact .inl on
  · intro row m
    obtain ⟨j,t,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,k⟩ := List.mem_filter.mp t
    have z := List.mem_range.mp v
    simp only [Bool.and_eq_true,decide_eq_true_eq] at k
    obtain ⟨lt',n⟩ := k
    rw [cons,last,neg_iff,neg_iff,f.bit i u,f.bit j z]
    by_cases on : pick xs r i = true
    · right
      intro on'
      have ne : perm r i ≠ perm r j := by
        intro e
        have eq := (perm_ok ⟨r,w.1⟩ ⟨i,u⟩).2 ⟨j,z⟩ e
        exact (Nat.ne_of_lt lt') (congrArg Fin.val eq)
      have ok := fits_pair (packed loc) (List.contains_iff_mem.mp on)
        (List.contains_iff_mem.mp on') ne
      have conflict : Rim.ok i j = true :=
        (compat ⟨r,w.1⟩ ⟨i,u⟩ ⟨j,z⟩).1.symm.trans ok
      simp [conflict] at n
    · exact .inl on
end Go13.Encode
