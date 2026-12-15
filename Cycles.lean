import Balance
open FourColor Go13
namespace GoMap
set_option maxRecDepth 800
def center (i : ℕ) : Corner := ⟨((i%12+1)*14+i/12+1)%196,by omega⟩
def quad (i : ℕ) : Finset Cell :=
  let x := i / 12
  let y := i % 12
  {incl (point (x,y)),incl (point (x+1,y)),incl (point (x,y+1)),incl (point (x+1,y+1))}
theorem shape : ∀ i : Fin 144, (fan (center i.val)).card = 4 ∧
    stencil (center i.val) = quad i.val := by native_decide
theorem centers : ∀ i j : Fin 144, center i.val = center j.val → i = j := by native_decide
theorem cover : ∀ v : Corner, (fan v).card = 4 → ∃ i : Fin 144, center i.val = v := by
  native_decide

noncomputable section
open scoped Classical
theorem cell_black (b : Colour) (p : Pt) : freeCell (emptyAt b) (incl p) ↔ b p := by
  change (∃ q : Pt, q.val = p.val ∧ ¬¬b q) ↔ b p
  constructor
  · rintro ⟨q,h,k⟩
    have e : q = p := Fin.ext h
    exact e ▸ not_not.mp k
  · exact fun h => ⟨p,rfl,not_not.mpr h⟩

theorem all_four (b : Colour) (v : Corner) :
    v ∈ unused b ↔ (fan v).card = 4 ∧ ∀ i ∈ stencil v, freeCell b i := by
  rw [unused,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  unfold w tally
  constructor
  · intro h
    have le := Finset.card_le_card (Finset.filter_subset
      (fun d => pair (color b) true d = true) (fan v))
    have top := degree v
    have n : (fan v).card = 4 := by omega
    refine ⟨n,?_⟩
    intro i hi
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hi
    rw [←n] at h
    have take := Finset.card_filter_eq_iff.mp h d hd
    rw [pair_keep] at take
    have k : keep b d := of_decide_eq_true take
    exact k.1
  · rintro ⟨n,all⟩
    rw [←n]
    apply Finset.card_filter_eq_iff.mpr
    intro d hd
    rw [pair_keep]
    have e := reverse_in d
    rw [(Finset.mem_filter.mp hd).2] at e
    have k : keep b d := ⟨all _ (Finset.mem_image_of_mem cell hd),all _ e⟩
    exact decide_eq_true k

theorem square_count (b : Colour) : squares b = (unused (emptyAt b)).card := by
  let P (i : ℕ) :=
    let x := i / 12
    let y := i % 12
    b (point (x,y)) ∧ b (point (x+1,y)) ∧ b (point (x,y+1)) ∧ b (point (x+1,y+1))
  have test (i : ℕ) (hi : i < 144) : center i ∈ unused (emptyAt b) ↔ P i := by
    have sh := shape ⟨i,hi⟩
    change (fan (center i)).card = 4 ∧ stencil (center i) = quad i at sh
    rw [all_four,sh.1,sh.2]
    simp [quad,P,cell_black]
  unfold squares sumIf
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_filter,List.toFinset_range]
  simp only [decide_eq_true_eq]
  apply Finset.card_bij (fun i _ => center i)
  · intro i hi
    obtain ⟨k,h⟩ := Finset.mem_filter.mp hi
    exact (test i (Finset.mem_range.mp k)).mpr h
  · intro i hi j hj eq
    exact congrArg Fin.val (centers ⟨i,Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩
      ⟨j,Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩ eq)
  · intro v hv
    obtain ⟨i,rfl⟩ := cover v ((all_four _ _).mp hv).1
    exact ⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
      (test i.val i.isLt).mp hv⟩,rfl⟩

theorem swap_pair (b : Colour) (d : Dart) :
    pair (color (emptyAt b)) true d = pair (color b) false d := by
  have flip (i : Cell) (h : i ≠ 169) : color (emptyAt b) i = !(color b i) := by
    have l : i.val ≠ 169 := fun e => h (Fin.ext e)
    let p : Pt := ⟨i.val,by omega⟩
    change color (emptyAt b) (incl p) = !(color b (incl p))
    apply Bool.eq_iff_iff.mpr
    rw [color_in,Bool.not_eq_true',← Bool.not_eq_true,color_in]
    simp [emptyAt]
  unfold pair
  by_cases h : cell d = 169
  · simp [h]
  by_cases k : cell (gmedge d) = 169
  · simp [k]
  simp only [flip _ h,flip _ k]
  cases color b (cell d) <;> cases color b (cell (gmedge d)) <;> simp

theorem swap_counts (b : Colour) : (selection (emptyAt b)).active.card = doubleEdges b ∧
    (unused (emptyAt b)).card = blocks b := by
  have eq (v) : w (emptyAt b) v = z b v := by simp only [w,z,tally,swap_pair]
  rw [whites]
  simp only [doubleEdges,unused,blocks,full,Finset.card_filter,eq,and_self]

theorem cycle_bound (b : Colour) [DecidablePred b] :
    2*squares b + 2*Count b ≤ doubleEdges b + 2*regions (emptyAt b) := by
  let inst : DecidablePred (emptyAt b) := fun i => inferInstanceAs (Decidable (¬b i))
  have card : Count (emptyAt b) + Count b = 169 := by
    rw [← stones,← stones,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    change Fintype.card {p // ¬b p} + Fintype.card {p // b p} = 169
    rw [Fintype.card_subtype_compl]
    have l := Fintype.card_le_of_injective (fun x : {p // b p} => x.val) Subtype.val_injective
    simp only [Pt,Fintype.card_fin] at *
    omega
  have h := splitGrid (emptyAt b)
  rw [white_count,(swap_counts b).1] at h
  have z := count_pinned (emptyAt b)
  rw [square_count]
  omega
end
end GoMap
