import Directions
open Go13 GoMap.Lattice
namespace GoMap.Sweep
variable {b : Colour} {z p x y : Pt} {d : Dir}
def traceRay (d : Dir) (x y p : Pt) := ray (view d p) (view d x) (view d y)
def traceStrip (d : Dir) (x y p : Pt) := GoMap.Lattice.sweep (view d x) (view d y) (view d p)
def traceEnd (d : Dir) (p x : Pt) := rayEnd (view d p) (view d x)

structure Integral (b : Colour) (d : Dir) (x y : Pt) (f : Pt → Bool) : Prop where
  diff : ∀ a c, near8 a c → b a → b c → (f a ^^ f c) =
    (traceStrip d a c x ^^ traceStrip d a c y)
  edge : ∀ a, boundary a → b a → f a = (traceEnd d a x ^^ traceEnd d a y)

theorem one_edge (e : adj x y) (nx : ¬ b x) (ny : ¬ b y) :
    Integral b d x y (traceRay d x y) := by
  have avoid {a u : Pt} (h : b a) (n : ¬b u) : view d a ≠ view d u :=
    fun eq => n (view_inj d eq ▸ h)
  have k := dart ((view_adj d x y).mpr e)
  exact ⟨fun a c near ha hc =>
    leap_test _ (leap (view_near d _ _ near)) _ k (avoid ha nx) (avoid ha ny)
      (avoid hc nx) (avoid hc ny),
    fun a bd ha => ray_ends _ (view_rim d a bd) _ k (avoid ha nx) (avoid ha ny)⟩

theorem Integral.add {f g : Pt → Bool} (a : Integral b d x y f) (t : Integral b d y z g) :
    Integral b d x z (fun u => f u ^^ g u) := by
  constructor
  · intro u v e h k
    exact combine _ _ _ _ _ _ _ (a.diff u v e h k) (t.diff u v e h k)
  · intro u bd h
    rw [a.edge _ bd h,t.edge _ bd h,Bool.xor_assoc,
      ←Bool.xor_assoc (traceEnd d u y),Bool.xor_self,Bool.false_xor]

theorem Integral.closed {f : Pt → Bool} (a : Integral b d z z f) (t : Wired b p) :
    f p = false := by
  have dark {w} (h : Wired b w) : b w := by cases h <;> assumption
  induction t with
  | edge v h bd => rw [a.edge v bd h,Bool.xor_self]
  | @step u v h e k ih =>
    have t := a.diff u v e (dark h) k
    rw [ih,Bool.false_xor,Bool.xor_self] at t
    exact t

theorem lower_trace (hd : ahead d z p) (diag : p ∈ diagonal z)
    (t : Path (below b (rank d) (rank d z)) x y) :
    ∃ f, Integral b d x y f ∧ f p = false := by
  induction t with
  | start => exact ⟨fun _ => false,⟨by intros; simp,by intros; simp⟩,rfl⟩
  | @step u v h e k ih =>
    obtain ⟨f,hf,off⟩ := ih
    refine ⟨_,hf.add (one_edge e h.last.1 k.1),?_⟩
    rw [off,Bool.false_xor]
    have t := (ray_block d z p diag hd (u,v) (dart e))
    dsimp only at t
    exact t h.last.2 k.2

theorem wired_merge (t : turns b z p) (wired : Wired b p) (hd : ahead d z p) :
    merge b (rank d) z := by
  obtain ⟨nz,_,diag,na,nc⟩ := t
  obtain ⟨a,c,la,lc,hit⟩ := aim_test z p diag d hd
  refine ⟨_,nbr_iff.mpr ⟨nz,na,a⟩,_,nbr_iff.mpr ⟨nz,nc,c⟩,la,lc,?_⟩
  intro path
  obtain ⟨f,hf,off⟩ := lower_trace hd diag path
  have zero := (((one_edge (flipAdj a) na nz).add (one_edge c nz nc)).add
    (show Integral b d (leftOne z p) (upOne z p) f from by
      constructor
      · intro u v e h k
        rw [hf.diff u v e h k,Bool.xor_comm]; rfl
      · intro u bd h
        rw [hf.edge u bd h,Bool.xor_comm]; rfl)).closed wired
  dsimp only [traceRay] at zero
  rw [off,Bool.xor_false] at zero
  exact Bool.false_ne_true (zero.symm.trans hit)
end GoMap.Sweep
