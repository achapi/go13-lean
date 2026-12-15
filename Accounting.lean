import Boundary
import Cycles
open GoMap
namespace Go13.Stats

/-- These fields specify the statistics of the board. The two global counting
equations for edges and Euler are consequences, not fields. -/
structure BoardData (s : Stats) (b : Colour) [DecidablePred b] : Prop where
  regions_eq : s.r = regions b
  white_edges : 2*s.e = (selection b).active.card
  groups : s.k = regions (emptyAt b)
  cycle_rank : 2*(s.c + (Count b : Int) - s.k) = doubleEdges b
  boundary_size : s.s = GoMap.rim b
  boundary_changes : 2*s.g = changes b
  singletons : s.m = num (isEye b)
  rim_eyes : s.rt - s.t = GoMap.rim (isEye b)
  missing : s.p = (GoMap.rim (isEye b) : Int) + tipsCount (isEye b)
  painted_blocks : s.a + s.R + s.D = squares (paint b)
  alternations : s.X = crosses (paint b)
  black_corners : s.bc = corners b
  black_squares : s.a = squares b
  star_cost : s.star = starCost b

/-- The block and contact arguments still needed from the geometric proof. -/
structure LocalCounts (s : Stats) (b : Colour) [DecidablePred b] : Prop extends s.BoardData b where
  blocks : 3*(169-(Count b : Int))-2*s.e+s.F-s.Fb = s.Q+3*s.r+s.Z
  contacts : total s.gs Group.u = 4*s.m-s.p
  triples : total s.gs Group.l = s.R
  corners : total s.gs Group.d = 2*s.D

variable {s : Stats} {b : Colour} [DecidablePred b]

theorem edge_equation (d : s.BoardData b) :
    4*(169-(Count b : Int))-2*s.e-52+s.s+s.bc =
    2*(Count b : Int)+2*s.k-2*s.c-s.s-s.bc := by
  have eq := edge_balance b
  rw [num_eq,tips_eq] at eq
  have := d.white_edges
  have := d.cycle_rank
  have := d.boundary_size
  have := d.black_corners
  omega

theorem euler_equation (d : s.BoardData b) :
    s.r-s.m = 1+(surplus (paint b) : Int)+s.c-s.k+3*s.m-s.p-s.a-s.R-s.D+s.X+s.g-(s.rt-s.t) := by
  have := board_euler b
  have := painted_edges b
  have := painted_changes b
  have := d.regions_eq
  have := d.cycle_rank
  have := d.boundary_changes
  have := d.singletons
  have := d.rim_eyes
  have := d.missing
  have paint_eq := d.painted_blocks
  rw [square_count,(swap_counts _).2] at paint_eq
  have := d.alternations
  omega

theorem counted (d : s.LocalCounts b) : s.Counts (Count b) := by
  refine ⟨d.blocks,edge_equation d.toBoardData,?_,d.contacts,d.triples,d.corners,?_,?_⟩
  · have := euler_equation d.toBoardData
    omega
  · have := cycle_bound b
    have := d.groups
    have := d.cycle_rank
    have := d.black_squares
    omega
  · have := d.black_corners
    have := d.black_squares
    have := d.star_cost
    omega
end Go13.Stats
