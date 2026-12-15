import White
namespace Go13

def neighbours (x : Pt) := (List.finRange 169).filter fun y => decide (adj x y)
def oneApart (x y : Nat) := (x+1 == y || y+1 == x)
def diagonal (x : Pt) := (List.finRange 169).filter fun y =>
  oneApart (x.val / 13) (y.val / 13) && oneApart (x.val % 13) (y.val % 13)
def choices (x : Pt) : List (List Pt) :=
  let ds := diagonal x
  if ds.length == 4 then ds.map (fun y => ds.erase y) else [ds]
def LocalClear (b : Colour) (x : Pt) := Clear b x ∧
  ∃ d ∈ choices x, ∀ z ∈ d, ¬ b z

def grow (l s : List Pt) : List Pt :=
  l.filter fun y => s.contains y || s.any (fun x => decide (adj x y))
def spread (l : List Pt) (a : Pt) : Nat → List Pt
  | 0 => [a]
  | n+1 => grow l (spread l a n)
def test (x : Pt) : Bool :=
  let ns := neighbours x
  (choices x).all fun ds =>
    let l := ns ++ ds
    !(l.contains x) && ns.all (fun a =>
      let s := spread l a 6
      ns.all fun c => s.contains c)
theorem gridTest : ∀ x, test x = true := by native_decide
theorem nb_iff : ∀ a b, b ∈ neighbours a ↔ adj a b := by native_decide

theorem spread_ok {s : Colour} {a : Pt} {l : List Pt}
    (ha : s a) (inc : ∀ i ∈ l, s i) (n : Nat) (z) (h : z ∈ spread l a n) :
    Path s a z := by
  induction n generalizing z with
  | zero => simp [spread] at h; subst z; exact .start ha
  | succ n ih =>
    simp only [spread,grow,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem,
      List.any_eq_true,decide_eq_true_eq] at h
    obtain ⟨hz,h⟩ := h
    rcases h with h|h
    · exact ih z h
    · obtain ⟨y,m,e⟩ := h
      exact .step (ih y m) e (inc z (by assumption))

variable {b : Colour} {p x : Pt}

theorem bypass (hx : LocalClear b x) (reg : region b p x)
    {a c : Pt} (ha : adj x a) (hc : adj x c) :
    Path (fun z => region b p z ∧ z ≠ x) a c := by
  obtain ⟨⟨_,safe⟩,d,hd,good⟩ := hx
  have t := gridTest x
  unfold test at t
  have f := List.all_eq_true.mp t d hd
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at f
  have ma := (nb_iff _ _).mpr ha
  have mc := (nb_iff _ _).mpr hc
  have done := List.all_eq_true.mp (List.all_eq_true.mp f.2 a ma) c mc
  let s := fun z => ¬ b z ∧ z ≠ x
  have inc : ∀ i ∈ neighbours x ++ d, s i := by
    intro i hi
    refine ⟨?_,fun eq => Bool.false_ne_true (f.1.symm.trans (List.contains_iff_mem.mpr (eq ▸ hi)))⟩
    rcases List.mem_append.mp hi with m|m
    · exact safe _ ((nb_iff _ _).mp m)
    · exact good i m
  have reach := spread_ok (inc a (List.mem_append_left _ ma)) inc 6 c
    (List.contains_iff_mem.mp done)
  have start : region b p a := .step reg ha (safe _ ha)
  clear done mc hc
  induction reach with
  | start u => exact .start ⟨start,u.2⟩
  | step _ e u ih => exact .step ih e ⟨.step ih.last.1 e u.1,u.2⟩

private theorem startsNear (reg : region b p x) {j} (rj : region b p j)
    (ne : j ≠ x) :
    ∃ a, adj x a ∧ Path (fun z => region b p z ∧ z ≠ x) a j := by
  have path := reg.rev.extend rj
  clear rj
  revert ne
  induction path with
  | start => intro bad; exact (bad rfl).elim
  | @step k z h e r ih =>
    intro nz
    have rz : region b p z := .step (reg.extend h) e r
    by_cases he : k = x
    · exact ⟨z,he ▸ e,.start ⟨rz,nz⟩⟩
    · obtain ⟨a,d,t⟩ := ih he
      exact ⟨a,d,.step t e ⟨rz,nz⟩⟩

theorem local_candidate (hx : LocalClear b x) (reg : region b p x) :
    Candidate b p x := by
  refine ⟨reg,hx.1,?_⟩
  intro i j ri rj ni nj
  obtain ⟨a,ha,u⟩ := startsNear reg ri ni
  obtain ⟨c,hc,v⟩ := startsNear reg rj nj
  exact (u.rev.extend (bypass hx reg ha hc)).extend v

/-- Two locally forced points of the same parity in one region are equal. -/
theorem label_consistent (perfect : Perfect b) {y} (hx : LocalClear b x)
    (hy : LocalClear b y) (r : region b x y) (e : parity x = parity y) : x = y :=
  parity_unique perfect (local_candidate hx (.start hx.1.1)) (local_candidate hy r) e
end Go13