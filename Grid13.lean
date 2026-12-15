import Project
import FourColor.GridMap
import Model
open FourColor Equiv Equiv.Perm
namespace GoMap
def box : GRect := ⟨0,13,0,13⟩
abbrev Dart := GmDart box
noncomputable abbrev G := gmdartMap box
theorem proper : box.Proper := by decide
theorem plain : G.Plain := plain_gmdartMap box
theorem conn : G.Connected := gmdart_connected proper
theorem planar : G.Planar := gmdart_planar proper
theorem jordan : G.Jordan := planar.jordan

theorem darts : Nat.card Dart = 728 := (card_gmdart proper).trans (by decide)
theorem faces : cycleCount G.face = 196 := (fcard_gmface proper).trans (by decide)
theorem nodes : cycleCount G.node = 170 := by
  have h := G.evenGenus
  have e := plain.card_eq
  have c : G.compCount = 1 := conn
  have p : G.genus = 0 := planar
  unfold Hypermap.EvenGenus Hypermap.EulerLhs Hypermap.EulerRhs at h
  rw [c,p,darts,faces] at h
  rw [darts] at e
  omega

abbrev Cell := Fin 170
abbrev Corner := Fin 196
def cell (d : Dart) : Cell :=
  let (x,y) := halfg d.val
  if 0 ≤ x ∧ x < 13 ∧ 0 ≤ y ∧ y < 13 then
    ⟨(13*y.toNat+x.toNat)%169,by omega⟩ else 169

def corner (d : Dart) : Corner :=
  let (x,y) := end0g d.val
  ⟨(14*y.toNat+x.toNat)%196,by omega⟩

set_option maxRecDepth 400
theorem cellOnto : Function.Surjective cell := by
  unfold Function.Surjective
  native_decide
theorem cornerOnto : Function.Surjective corner := by
  unfold Function.Surjective
  native_decide
theorem innerStep {d : Dart} (h : GmInner box d) : GmInner box (G.node d) :=
  by rw [gmdartMap_node]; exact gmInner_gmnode h
theorem innerBack {d : Dart} (h : GmInner box (G.node d)) : GmInner box d := by
  have r := (G.cnode_node d).symm
  rw [sameCycle_iff_reflTransGen] at r
  suffices ∀ a b : Dart, Relation.ReflTransGen (fun i j => j = G.node i) a b →
      GmInner box a → GmInner box b from this _ _ r h
  intro a b path ha
  induction path with
  | refl => exact ha
  | tail _ e ih => rw [e]; exact innerStep ih

theorem cellStep (d : Dart) : cell (G.node d) = cell d := by
  by_cases h : GmInner box d
  · have eq : halfg (G.node d).val = halfg d.val := by
      rw [gmdartMap_node, gmnode_val_of_inner h, halfg_gedge_gnode]
    unfold cell; rw [eq]
  · have ext := mt (@innerBack d) h
    have out (x : Dart) (hx : ¬ GmInner box x) : cell x = 169 := by
      simp only [GmInner,GRect.mem_toRegion,box] at hx
      simp only [cell,ite_eq_right hx]
    exact (out _ ext).trans (out d h).symm

theorem cornerStep (d : Dart) : corner (G.face d) = corner d := by
  have e : end0g (G.face d).val = end0g d.val := end0g_gmface d
  unfold corner; rw [e]

def freeCell (b : Go13.Colour) (i : Cell) : Prop :=
  ∃ k : Go13.Pt, k.val = i.val ∧ ¬ b k
def keep (b : Go13.Colour) (d : Dart) : Prop :=
  freeCell b (cell d) ∧ freeCell b (cell (gmedge d))

noncomputable def selection (b : Go13.Colour) : Mask G := by
  classical
  refine ⟨fun d => decide (keep b d),?_⟩
  intro d
  have e : gmedge (gmedge d) = d := plain.edge_edge d
  change decide (keep b (gmedge d)) = decide (keep b d)
  apply decide_eq_decide.mpr; simp only [keep,e,and_comm]

noncomputable def whiteMap (b : Go13.Colour) := first G ((selection b).perm plain)
noncomputable def blackMap (b : Go13.Colour) := second G ((selection b).perm plain)

theorem cellComponents (b : Go13.Colour) :
    (whiteMap b).compCount = components (arc (whiteMap b) cell) := by
  refine projection (whiteMap b) cell cellOnto ?_ (.inl cellStep)
  exact fun x y h => nodeFiber _ (fibersOfCount G.node cell cellOnto cellStep
    (nodes.trans (by simp [Cell])) x y h)
theorem cornerComponents (b : Go13.Colour) :
    (blackMap b).compCount = components (arc (blackMap b) corner) := by
  refine projection (blackMap b) corner cornerOnto ?_ (.inr cornerStep)
  exact fun x y h => faceFiber _ (fibersOfCount G.face corner cornerOnto cornerStep
    (faces.trans (by simp [Corner])) x y h)

theorem splitGrid (b : Go13.Colour) :
    2 * components (arc (whiteMap b) cell) + (selection b).active.card =
      2 * components (arc (blackMap b) corner) + 338 := by
  have h := (selection b).euler plain planar conn
  change 2 * (whiteMap b).compCount + (selection b).active.card + 2 =
    2 * (blackMap b).compCount + 2 * cycleCount G.node at h
  rw [nodes,cellComponents,cornerComponents] at h
  omega
end GoMap