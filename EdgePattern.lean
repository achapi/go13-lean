import EdgeEye
open Go13
namespace GoMap.Sweep.Edge
noncomputable section
open scoped Classical
variable {b : Colour} {i : Frame} {c : Club b}
theorem matches_site (k : 0 < j i) (s : InClub c (P i))
    (et : isEye b (T i)) (ea : isEye b (A i)) (eb : isEye b (B i))
    (nz : ¬b (Z i)) (clear : ∀ q, adj (Z i) q → ¬b q)
    (nd : j i < 10 → ¬b (D i)) : pickedBy c := by
  obtain ⟨lt,eq,each⟩ := fits i k
  obtain ⟨_,_,_,zu,zv,_,rest⟩ := layout i
  refine ⟨idx i,lt,?_,eq.symm ▸ s⟩
  intro a h
  rcases each a h with ⟨ch,black⟩|⟨ch,eye⟩|⟨ch,white⟩
  · have stone : b (point a.1) := by
      rcases black with m|m|m
      · exact et.2 _ m
      · exact ea.2 _ m
      · exact eb.2 _ m
    simp [cellCode,stone,ch]
  · have yes : isEye b (point a.1) := by
      rcases eye with m|m|m <;> rw [m] <;> assumption
    simp [cellCode,yes.1,yes,ch]
  · have pair {x y} (nx : ¬b x) (ny : ¬b y) (a : adj x y) : ¬b x ∧ ¬isEye b x :=
      ⟨nx,fun e => ny (e.2 _ a)⟩
    have both : ¬b (point a.1) ∧ ¬isEye b (point a.1) := by
      rcases white with m|m|m|⟨l,m|m⟩ <;> rw [m]
      · exact pair nz (clear _ zu) zu
      · exact pair (clear _ zu) nz (flipAdj zu)
      · exact pair (clear _ zv) nz (flipAdj zv)
      · exact pair (clear _ (rest l).1) nz (flipAdj (rest l).1)
      · exact pair (nd l) (clear _ zv) (flipAdj (rest l).2.1)
    simp [cellCode,both.1,both.2,ch]

theorem two_merges (m : markAt b (Z i) (P i)) (all : nbr b (Z i) = around (Z i))
    (eb : isEye b (B i)) (l : j i < 10) (bd : b (D i)) :
    2 ≤ (joined b (Z i)).card := by
  obtain ⟨_,_,_,_,zv,_,rest⟩ := layout i
  obtain ⟨zw,_,ne,barrier⟩ := rest l
  obtain ⟨d,hd⟩ := dir_exists _ _ m.1.2.2.1
  obtain ⟨r,diff,lw,lv⟩ := second_dir i l d hd
  have near {t} (a : adj (Z i) t) : t ∈ nbr b (Z i) := by
    rw [all]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩
  have other : merge b (rank r) (Z i) := by
    refine ⟨_,near zv,_,near zw,lv,lw,?_⟩
    intro path
    obtain ⟨t,e,n,low⟩ := path_leaves path ne
    rcases barrier t e with rfl|rfl|rfl|a
    · exact (lt_irrefl _ low)
    · exact n m.1.2.1
    · exact n bd
    · exact n (eb.2 _ a)
  exact Finset.one_lt_card.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,other⟩,
    d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mark_merge m hd⟩,diff⟩
end
end GoMap.Sweep.Edge
