import Local
import Black
import Count
namespace Go13

/-- Row major in the Lean board, column major for DIMACS variables. -/
def point (p : Rim.XY) : Pt := ⟨(13*p.2 + p.1) % 169, Nat.mod_lt _ (by decide)⟩
def varId (p : Pt) := 13 * (p.val % 13) + p.val / 13 + 1
theorem ids_fit : ∀ i : Pt, 1 ≤ varId i ∧ varId i < 256 := by native_decide

def isEye (b : Colour) (p : Pt) := ¬b p ∧ ∀ q, adj p q → b q
noncomputable def cellCode (b : Colour) (p : Rim.XY) : Char := by
  classical
  exact if b (point p) then 'B' else if isEye b (point p) then 'M' else 'a'

def Matches (b : Colour) (i : Nat) :=
  ∀ a ∈ (Rim.pattern i).cells, cellCode b a.1 = a.2

structure Locations (b : Colour) (l : List Nat) : Prop where
  ordered : l.Sublist (List.range 80)
  fits : ∀ i ∈ l, Matches b i
  distinct : l.Pairwise (fun i j =>
    (Rim.pattern i).z ≠ (Rim.pattern j).z ∧ (Rim.pattern i).x ≠ (Rim.pattern j).x)

theorem rim_separation : ∀ i j : Fin 80, (Rim.pattern i.val).x ≠ (Rim.pattern j.val).y := by
  native_decide

theorem packed {b l} (h : Locations b l) : Rim.Packing l := by
  refine ⟨h.ordered,?_⟩
  have aux (xs : List Nat) (g : Locations b xs) :
      xs.Pairwise (fun i j => Rim.compatible i j = true) := by
    induction xs with
    | nil => exact .nil
    | cons i xs ih =>
      obtain ⟨a,d⟩ := List.pairwise_cons.mp g.distinct
      refine List.pairwise_cons.mpr ⟨?_,ih ⟨(List.sublist_cons_self _ _).trans g.ordered,
        fun j hj => g.fits j (List.mem_cons_of_mem _ hj), d⟩⟩
      intro j hj
      have mi : i ∈ i::xs := List.mem_cons_self ..
      have mj := List.mem_cons_of_mem i hj
      have bi := List.mem_range.mp (g.ordered.subset mi)
      have bj := List.mem_range.mp (g.ordered.subset mj)
      unfold Rim.compatible
      simp only [Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
      refine ⟨⟨⟨⟨(a j hj).1,(a j hj).2⟩,rim_separation ⟨i,bi⟩ ⟨j,bj⟩⟩,
        rim_separation ⟨j,bj⟩ ⟨i,bi⟩⟩,?_⟩
      rintro ⟨p,c⟩ m ⟨q,e⟩ n
      by_cases eq : p=q
      · subst q
        exact Or.inr ((g.fits i mi _ m).symm.trans (g.fits j mj _ n))
      · exact Or.inl eq
  exact aux l h

def whiteTargets (b : Colour) (r : Nat) (p : Pt) (z : Pt) :=
  region b p z ∧ LocalClear b z ∧ parity z = r
noncomputable def whiteLabel (b : Colour) (r : Nat) (p : Pt) : Nat := by
  classical
  exact if h : ∃ z, whiteTargets b r p z then varId h.choose else 0

theorem white_same {b r p q} (e : adj p q) (a : ¬ b p) (d : ¬ b q) :
    whiteLabel b r p = whiteLabel b r q := by
  have path : region b p q := .step (.start a) e d
  have eq : whiteTargets b r p = whiteTargets b r q := by
    funext z
    apply propext
    exact ⟨fun h => ⟨path.rev.extend h.1,h.2⟩,fun h => ⟨path.extend h.1,h.2⟩⟩
  unfold whiteLabel
  rw [eq]

theorem white_forced {b p} (good : Perfect b) (h : LocalClear b p) :
    whiteLabel b (parity p) p = varId p := by
  have t : ∃ z, whiteTargets b (parity p) p z := ⟨p,.start h.1.1,h,rfl⟩
  unfold whiteLabel
  rw [dite_eq_left t]
  obtain ⟨r,c,e⟩ := t.choose_spec
  exact congrArg varId (label_consistent good h c r e.symm).symm

def near8 (p q : Pt) : Prop :=
  let a := p.val / 13
  let b := p.val % 13
  let c := q.val / 13
  let d := q.val % 13
  a ≤ c+1 ∧ c ≤ a+1 ∧ b ≤ d+1 ∧ d ≤ b+1
def boundary (p : Pt) := p.val / 13 = 0 ∨ p.val / 13 = 12 ∨
  p.val % 13 = 0 ∨ p.val % 13 = 12
inductive Wired (b : Colour) : Pt → Prop where
  | edge (p) : b p → boundary p → Wired b p
  | step {p q} : Wired b p → near8 p q → b q → Wired b q

noncomputable def sumIf {α} (xs : List α) (p : α → Prop) : Nat := by
  classical
  exact (xs.filter fun i => decide (p i)).length

noncomputable def corners (b : Colour) := sumIf [0,12,156,168] b
noncomputable def squares (b : Colour) := sumIf (List.range 144) fun i =>
  let x := i / 12
  let y := i % 12
  b (point (x,y)) ∧ b (point (x+1,y)) ∧ b (point (x,y+1)) ∧ b (point (x+1,y+1))

def turns (b : Colour) (z u : Pt) :=
  ¬b z ∧ b u ∧ u ∈ diagonal z ∧
  ¬b (point (z.val%13,u.val/13)) ∧ ¬b (point (u.val%13,z.val/13))
def markAt (b : Colour) (z u : Pt) :=
  turns b z u ∧ ¬boundary u ∧ ∀ v, adj u v → ¬ adj z v → isEye b v
noncomputable def charge (b : Colour) (z : Pt) : Nat := by
  classical
  exact if ¬boundary z ∧ ∃ u, turns b z u ∧ Wired b u then
    2 - sumIf (diagonal z) (markAt b z) else 0
noncomputable def starCost (b : Colour) := ((List.finRange 169).map (charge b)).sum

def rimPt (i : Nat) := point (Rim.tr ((i % 48)/12) (i%12,0))
def rootAt (b : Colour) (i : Nat) : Prop :=
  let p := rimPt i
  let v := rimPt (i+47)
  let u := rimPt (i+46)
  (b p ∨ isEye b p) ∧ ¬b v ∧ ¬isEye b v ∧
  ¬(b (rimPt (i+45)) ∧ ¬b u ∧ b p ∧
    ∀ w, (w=u ∨ w=v) → ∀ x, adj w x → ¬boundary x → b x)

def grey (i : Nat) := i ^^^ (i >>> 1)
noncomputable def losses (b : Colour) (label : Pt → Nat) :=
  sumIf (List.range 48) fun i => rootAt b i ∧ label (rimPt i) ≠ grey i
def constant8 (b : Colour) (label : Pt → Nat) :=
  ∀ p q, b p → b q → near8 p q → label p = label q

/-- The unencoded SAT side: no mention of Perfect or a lower bound. -/
structure Conditions (b : Colour) [DecidablePred b] (xs : List Nat)
    (lab : Pt → Nat) (wl : Nat → Pt → Nat) : Prop where
  cardinal : Count b ≤ 55
  sites : Locations b xs
  wiredLabels : constant8 b lab
  expense : 2*losses b lab + 4*corners b + 4*squares b + starCost b ≤ xs.length - 4
  black : ∀ p, b p → ∀ drop, ∃ z, gate b (Path b p) z ∧ ¬Path (border (Path b p)) drop z
  same : ∀ r p q, adj p q → ¬b p → ¬b q → wl r p = wl r q
  forced : ∀ p, LocalClear b p → wl (parity p) p = varId p
end Go13