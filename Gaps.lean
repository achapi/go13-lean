import SharedCounts
import RimSeparation
open Go13
namespace GoMap
noncomputable section
open scoped Classical
variable {b : Colour} {i : Nat} {r : Zone b}

def gap (i : Nat) := rimPt (i+47)
def prev (i : Nat) := rimPt (i+46)
def before (i : Nat) := rimPt (i+45)
theorem rim_local : ∀ i : Fin 48, let j := i.val;
    boundary (rimPt j) ∧ boundary (gap j) ∧ boundary (prev j) ∧
    adj (rimPt j) (gap j) ∧ adj (gap j) (prev j) ∧
    adj (prev j) (before j) ∧ before j ≠ gap j ∧
    ∀ z, boundary z → adj (gap j) z → z = rimPt j ∨ z = prev j := by native_decide

theorem root_black (hi : i < 48) (h : rootAt b i) : b (rimPt i) := by
  have a := (rim_local ⟨i,hi⟩).2.2.2.1
  exact h.1.resolve_right fun e => h.2.1 (e.2 _ a)

theorem root_gap (hi : i < 48) (h : rootAt b i) :
    ∃ r ∈ openZones b, InZone r (gap i) := by
  obtain ⟨bp,bg,bu,pg,gu,uw,ne,near⟩ := rim_local ⟨i,hi⟩
  have hp := root_black hi h
  let r := zone h.2.1
  have vg : InZone r (gap i) := ⟨h.2.1,rfl⟩
  refine ⟨r,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,gap i,vg,bg,h.2.2.1⟩,?_⟩,vg⟩
  intro m
  have duo := (Finset.mem_filter.mp m).2
  obtain ⟨s,x,y,hx,hy,a,bx,by'⟩ := duo
  have unique := just_two hx hy a (small_rim s hx bx) (small_rim s hy by')
  have vu : InZone r (prev i) := by
    have take {z : Pt} (hz : InZone r z) (bd : boundary z) (e : adj (gap i) z) :
        InZone r (prev i) := by
      rcases near z bd e with e'|e'
      · exact (hz.empty (e'.symm ▸ hp)).elim
      · exact e' ▸ hz
    rcases unique _ vg with e|e
    · exact take hy by' (e.symm ▸ a)
    · exact take hx bx (e.symm ▸ flipAdj a)
  have ug := only_neighbor vu vg (flipAdj gu) (small_rim s vu bu)
  have gv := only_neighbor vg vu gu (small_rim s vg bg)
  apply h.2.2.2
  refine ⟨ug _ uw ne,vu.empty,hp,?_⟩
  rintro w (rfl|rfl) z e n
  · exact ug z e (fun k => n (k.symm ▸ bg))
  · exact gv z e (fun k => n (k.symm ▸ bu))

def patLoc (i a d : Nat) := Rim.tr (i/10) (i%10+a,d)
theorem pat_empty : ∀ i : Fin 80, let j := i.val;
    (patLoc j 2 0,'a') ∈ (Rim.pattern j).cells ∧
    (patLoc j 3 0,'a') ∈ (Rim.pattern j).cells ∧
    (patLoc j 3 1,'a') ∈ (Rim.pattern j).cells ∧
    boundary (point (patLoc j 3 0)) ∧
    adj (point (patLoc j 3 0)) (point (patLoc j 2 0)) ∧
    adj (point (patLoc j 3 0)) (point (patLoc j 3 1)) ∧
    point (patLoc j 2 0) ≠ point (patLoc j 3 1) := by native_decide

theorem open_pos {xs} (h : Locations b xs) (pos : 0 < xs.length) : 0 < (openZones b).card := by
  obtain ⟨i,m⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨a,d,e,bd,za,ze,ne⟩ := pat_empty ⟨i,List.mem_range.mp (h.ordered.subset m)⟩
  have empty {p} (u : (p,'a') ∈ (Rim.pattern i).cells) : ¬ b (point p) ∧ ¬isEye b (point p) := by
    have val : cellCode b p = 'a' := h.fits i m _ u
    unfold cellCode at val
    split_ifs at val
    · exact False.elim ((by decide : ('B' : Char) ≠ 'a') val)
    · exact False.elim ((by decide : ('M' : Char) ≠ 'a') val)
    · exact ⟨by assumption,by assumption⟩
  have na := (empty a).1
  obtain ⟨nz,notEye⟩ := empty d
  have ne' := (empty e).1
  let r := zone nz
  have hz : InZone r (point (patLoc i 3 0)) := ⟨nz,rfl⟩
  apply Finset.card_pos.mpr
  refine ⟨r,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,hz,bd,notEye⟩,?_⟩⟩
  intro k
  have t := small_rim (Finset.mem_filter.mp k).2.1 hz bd
  have big := (Finset.one_lt_card (s := nbr b (point (patLoc i 3 0)))).mpr
    ⟨_,nbr_iff.mpr ⟨nz,na,za⟩,_,nbr_iff.mpr ⟨nz,ne',ze⟩,ne⟩
  omega
end
end GoMap
