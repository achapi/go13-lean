import Packing
namespace Go13
/-- Contact counts of one black component. All charges use half units. -/
structure Group where
  u : Int
  v : Int
  l : Int
  d : Int
  bonus : Int

def Group.need (g : Group) := max 0 (2 - g.v)
def Group.mark (g : Group) : Int := if g.u = 2 ∧ g.v = 2 ∧ g.d = 1 then 1 else 0
def Group.balance (g : Group) := 3*(g.u-2) + 3*g.need - 2*g.l - g.d

/-- Incidence bounds and the cases reserving extra credit for rim eyes. -/
def Group.Shape (g : Group) : Prop :=
  0 ≤ g.v ∧ g.v ≤ g.u ∧ 0 ≤ g.l ∧ 0 ≤ g.d ∧ g.l + g.d ≤ g.u ∧
  (g.v = 0 → g.u = 0) ∧
  (g.v = 1 → g.d = 0 ∧ g.u ≤ 4 ∧ (g.u < 4 → g.l < g.u)) ∧
  (2 ≤ g.v → ((g.u = 2 → g.l = 0 ∧ g.d ≤ 1) ∧
    (g.u = 3 → g.l ≤ 1 ∧ (g.l = 1 → g.d ≤ 1)) ∧
    (g.u = 4 → g.l ≤ 2) ∧ (g.u = 5 → g.l ≤ 4))) ∧
  (g.bonus = 0 ∨ (3 ≤ g.v ∧
    ((g.u = 3 ∧ g.d = 2 ∧ g.bonus = 1) ∨
     (g.u = 4 ∧ g.d = 4 ∧ g.bonus ≤ 2) ∨
     (g.u = 5 ∧ g.l ≤ 2 ∧ g.bonus ≤ 2) ∨
     (6 ≤ g.u ∧ 2*g.bonus ≤ g.d))))

theorem group_bound (g : Group) (h : g.Shape) :
    g.bonus ≤ g.balance + g.mark := by
  unfold Group.Shape at h
  unfold Group.balance Group.need Group.mark
  obtain ⟨a,b,c,d,e,f,j,k,m⟩ := h
  by_cases v : g.v ≥ 2
  · specialize k v
    split <;> omega
  · have low : g.v = 0 ∨ g.v = 1 := by omega
    rcases low with v0|v1
    · specialize f v0; split <;> omega
    · specialize j v1; split <;> omega

def total (gs : List Group) (f : Group → Int) : Int := (gs.map f).sum
theorem sum_bound (gs : List Group) (h : ∀ g ∈ gs, g.Shape) :
    total gs Group.bonus ≤ 3 * (total gs Group.u - 2 * gs.length) +
      3 * total gs Group.need - 2 * total gs Group.l - total gs Group.d +
      total gs Group.mark := by
  induction gs with
  | nil => simp [total]
  | cons g gs ih =>
    have one := group_bound g (h _ (by simp))
    unfold Group.balance at one
    specialize ih (fun t ht => h t (by simp [ht]))
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one] at *
    omega

/-- Names follow equations (1)–(8) of Proof.md. -/
structure Stats where
  gs : List Group
  patterns : List Nat
  e : Int
  c : Int
  r : Int
  rt : Int
  s : Int
  g : Int
  bc : Int
  Q : Int
  Z : Int
  T : Int
  F : Int
  Fb : Int
  m : Int
  p : Int
  a : Int
  R : Int
  D : Int
  X : Int
  t : Int
  q : Int
  star : Int
  eyeH : Int
  eyeX : Int
  rim : Int
  cross : Int
  inside : Int
  edge : Int

namespace Stats
variable (s : Stats)
def k : Int := s.gs.length
def K : Int := s.patterns.length
def H := s.Q + s.T + s.Fb - (48 - s.s - 2*s.g + s.rt)
def V := 2*(s.r-s.m)-s.F
def U := 4*s.m-s.p-2*s.k
def cost := 2*(s.t-s.q-1)+4*s.bc+4*s.a+s.star

structure Counts (b : Nat) : Prop where
  blocks : 3*(169-(b:Int))-2*s.e+s.F-s.Fb = s.Q+3*s.r+s.Z
  edges : 4*(169-(b:Int))-2*s.e-52+s.s+s.bc = 2*(b:Int)+2*s.k-2*s.c-s.s-s.bc
  euler : s.r-s.m ≥ 1+s.c-s.k+3*s.m-s.p-s.a-s.R-s.D+s.X+s.g-(s.rt-s.t)
  contacts : total s.gs Group.u = 4*s.m-s.p
  triples : total s.gs Group.l = s.R
  corners : total s.gs Group.d = 2*s.D
  cycles : s.a ≤ s.c
  positive : 0 ≤ s.a ∧ 0 ≤ s.bc ∧ 0 ≤ s.star

structure Allocation : Prop where
  shapes : ∀ g ∈ s.gs, g.Shape
  parts : total s.gs Group.mark = s.rim+s.cross+s.inside+s.edge+s.K
  eyes : 3*total s.gs Group.need ≤ 2*s.V + 2*s.q + 2*s.eyeH + s.eyeX
  boundary : s.rim ≤ s.p + total s.gs Group.bonus
  diagonals : s.cross + s.eyeX ≤ 2*s.X
  internal : s.inside + s.star ≤ 2*(s.H-s.eyeH+s.Z-s.T)
  edges : s.edge ≤ 2*(s.s-s.g)
  eye_limit : s.q ≤ s.t
  extra : 0 < s.K → s.q < s.t

theorem identity_bound {b} (h : s.Counts b) :
    2*(3*(b:Int)-165) ≥ 2+2*s.t+2*(s.s-s.g)+4*s.bc+6*s.c-2*s.a+
    2*s.H+2*(s.Z-s.T)+2*s.V+s.p+3*s.U-2*s.R-2*s.D+2*s.X := by
  unfold H V U
  have := h.blocks
  have := h.edges
  have := h.euler
  omega

theorem inequality {b} (c : s.Counts b) (a : s.Allocation) :
    2*(3*(b:Int)-165) ≥ 2+2*(s.t-s.q)+4*s.bc+4*s.a+s.star-s.K := by
  have main := s.identity_bound c
  have agg := sum_bound s.gs a.shapes
  rw [c.contacts,c.triples,c.corners] at agg
  unfold U k at main
  have := c.cycles
  have := c.positive
  rcases a with ⟨_,parts,eyes,rim,cross,inside,edge,pos,_⟩
  omega

theorem range_cost {b} (c : s.Counts b) (a : s.Allocation) (pk : Rim.Packing s.patterns) (few : b ≤ 55) :
    4 ≤ s.patterns.length ∧ s.patterns.length ≤ 12 ∧ s.cost ≤ s.K-4 := by
  have h := s.inequality c a
  have pos := c.positive
  have := a.eye_limit
  have ext := a.extra (by omega)
  have top := Rim.bound pk
  unfold cost K at *
  omega
end Stats
end Go13
