import Balance
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
open FourColor Go13
namespace GoMap
noncomputable section
open scoped Classical
set_option maxRecDepth 800
/-- Occupied points are isolated, so they contribute zero to every degree sum. -/
def vacantGraph (b : Colour) : SimpleGraph Pt where
  Adj x y := ¬b x ∧ ¬b y ∧ adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,flipAdj h.2.2⟩⟩
  loopless := ⟨fun _ h => by have := h.2.2; unfold adj at this; omega⟩

def nbr (b : Colour) (x : Pt) := (vacantGraph b).neighborFinset x
theorem nbr_iff {b : Colour} {x y : Pt} :
    y ∈ nbr b x ↔ ¬ b x ∧ ¬ b y ∧ adj x y := by
  rw [nbr,SimpleGraph.mem_neighborFinset]; rfl

theorem unique_side : ∀ d e : Dart, cell d ≠ 169 → cell (gmedge d) ≠ 169 →
    cell d = cell e → cell (gmedge d) = cell (gmedge e) → d = e := by native_decide

theorem active_iff {b : Colour} {d : Dart} : d ∈ (selection b).active ↔ keep b d := by
  rw [Mask.active,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  exact decide_eq_true_iff

theorem dart_match (b : Colour) :
    (selection b).active.card = Fintype.card (vacantGraph b).Dart := by
  let A := (selection b).active
  have key (d : ↥A) : (vacantGraph b).Adj (idx (cell d.val)) (idx (cell (gmedge d.val))) := by
    obtain ⟨p,q,e,f,h,k,t⟩ := unpack (active_iff.mp d.property)
    rw [e,f,back,back]
    exact ⟨h,k,t⟩
  let f : ↥A → (vacantGraph b).Dart :=
    fun d => ⟨(idx (cell d.val), idx (cell (gmedge d.val))), key d⟩
  have endpoints (d : ↥A) :
      cell d.val = incl (f d).fst ∧ cell (gmedge d.val) = incl (f d).snd := by
    obtain ⟨p,q,e,k,_⟩ := unpack (active_iff.mp d.property)
    simp only [f,e,k,back,and_self]
  have inj : Function.Injective f := by
    intro d e h
    obtain ⟨u,v⟩ := endpoints d
    obtain ⟨w,t⟩ := endpoints e
    apply Subtype.ext
    apply unique_side
    · rw [u]; exact inside _
    · rw [v]; exact inside _
    · rw [u,w,h]
    · rw [v,t,h]
  have onto : Function.Surjective f := by
    rintro ⟨⟨p,q⟩,hp,hq,h⟩
    obtain ⟨d,u,v⟩ := realize p q h
    have k : keep b d := by rw [keep,u,v]; exact ⟨⟨p,rfl,hp⟩,q,rfl,hq⟩
    refine ⟨⟨d,active_iff.mpr k⟩,SimpleGraph.Dart.ext _ _ ?_⟩
    simp only [f,u,v,back]
  simpa only [Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)

def whiteEdges (b : Colour) := (vacantGraph b).edgeFinset.card

theorem white_edge_count (b : Colour) : (selection b).active.card = 2 * whiteEdges b :=
  (dart_match b).trans (vacantGraph b).dart_card_eq_twice_card_edges

theorem degree_sum (b : Colour) : ∑ x, (nbr b x).card = 2 * whiteEdges b := by
  simp only [nbr,SimpleGraph.card_neighborFinset_eq_degree]
  exact (vacantGraph b).sum_degrees_eq_twice_card_edges
end
end GoMap
