import TaxSum
open Go13
namespace GoMap.Sweep
noncomputable section
open scoped Classical
variable {b : Colour} {z : Pt}
def initDirs (z : Pt) (s : Finset Pt) :=
  Finset.univ.filter fun d : Dir => ∀ y ∈ s, rank d z ≤ rank d y
def fee (z : Pt) (s : Finset Pt) :=
  boundary z ∧ ∀ y ∈ around z, boundary y → y ∈ s
instance (z s) : Decidable (fee z s) := by unfold fee; infer_instance
def excessAt (z : Pt) (s : Finset Pt) : ℤ :=
  3 - (s.card : ℤ) - (initDirs z s).card + (if s = ∅ then 1 else 0) -
    (if fee z s then 1 else 0)
local instance nearSets (s : Finset (Finset Pt)) (P : Finset Pt → Prop) [DecidablePred P] :
    Decidable (∀ t ∈ s, P t) := Finset.decidableDforallFinset
theorem base_table : ∀ z, ∀ s ∈ (around z).powerset,
    -1 ≤ excessAt z s ∧ (excessAt z s < 0 → s = around z) := by native_decide

theorem base_score (h : ¬b z) :
    net b z = excessAt z (nbr b z) + (if eligible b z then 1 else 0) + ((joined b z).card : ℤ) := by
  have born : bornAt b z = initDirs z (nbr b z) := by
    simp only [bornAt,initDirs,birth,h,not_false_eq_true,true_and]
  have d : debit b z ↔ fee z (nbr b z) := by
    simp only [debit,fee,around,Finset.mem_filter,Finset.mem_univ,true_and,h,not_false_eq_true,nbr_iff]
    exact and_congr_right' (forall_congr' fun y =>
      ⟨fun f a t => ⟨f a t,a⟩,fun f a t => (f a t).1⟩)
  have e : isEye b z ↔ nbr b z = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    simp only [nbr_iff,isEye,h,not_false_eq_true,true_and]
    exact forall_congr' fun y => by tauto
  simp only [net,budget,excessAt,born,d,e,h,ite_false]
  omega
theorem stone_score (h : b z) : net b z = 0 := by
  have n : nbr b z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ m => (nbr_iff.mp m).1 h
  have no : ¬eligible b z := fun k => k.2.1.1 h
  have e : ¬isEye b z := fun k => k.1 h
  have nt : ¬debit b z := fun k => k.2.1 h
  simp [net,budget,h,n,no,e,nt,bornAt,birth,joined,merge]

def splitDirs (z : Pt) (t : Finset Pt) :=
  Finset.univ.filter fun d : Dir =>
    ((around z).filter fun x => x ∈ t ∧ rank d x < rank d z).Nonempty ∧
    ((around z).filter fun y => y ∉ t ∧ rank d y < rank d z).Nonempty
theorem split_table : ∀ z, ∀ t ∈ (around z).powerset, t.Nonempty → t ≠ around z →
    (if boundary z then 1 else 2) ≤ (splitDirs z t).card := by native_decide

theorem cut_split (h : ¬b z) (all : nbr b z = around z) (no : ¬eligible b z) :
    (if boundary z then 1 else 2) ≤ (joined b z).card := by
  have near (x) (e : adj z x) : x ∈ nbr b z := by
    rw [all]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
  have clear : Clear b z := ⟨h,fun x e => (nbr_iff.mp (near x e)).2.1⟩
  have diff : ∃ x ∈ nbr b z, ∃ y ∈ nbr b z, ¬Path (avoid b z) x y := by
    by_contra n
    apply no
    refine ⟨.start h,clear,?_⟩
    intro i j pi pj ni nj
    obtain ⟨x,hx,px⟩ := approach pi ni
    obtain ⟨y,hy,py⟩ := approach pj nj
    have join : Path (avoid b z) x y := by_contra fun t => n ⟨x,hx,y,hy,t⟩
    exact (px.rev.extend join).extend py
  obtain ⟨x,hx,y,hy,n⟩ := diff
  let t := branch b z x
  have incl : t ⊆ around z := (Finset.filter_subset _ _).trans (nbr_sub b z)
  have proper : t ≠ around z := by
    intro eq
    have m : y ∈ t := eq.symm ▸ (nbr_sub b z hy)
    exact n (Finset.mem_filter.mp m).2
  have pos : t.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,.start (near_avoid hx)⟩⟩
  apply (split_table _ t (Finset.mem_powerset.mpr incl) pos proper).trans
  apply Finset.card_le_card
  intro d m
  obtain ⟨_,⟨a,aa⟩,⟨u,uu⟩⟩ := Finset.mem_filter.mp m
  obtain ⟨ma,at',la⟩ := Finset.mem_filter.mp aa
  obtain ⟨mu,nu,lu⟩ := Finset.mem_filter.mp uu
  have na : a ∈ nbr b z := by rwa [all]
  have un : u ∈ nbr b z := by rwa [all]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,na,u,un,la,lu,?_⟩
  intro path
  have lift {w} (p : Path (below b (rank d) (rank d z)) a w) : Path (avoid b z) a w := by
    induction p with
    | start => exact .start (near_avoid na)
    | step _ e v ih =>
      exact .step ih e ⟨.step ih.last.1 e v.1,fun k => v.2.ne (congrArg _ k)⟩
  exact nu (Finset.mem_filter.mpr ⟨un,((Finset.mem_filter.mp at').2).extend (lift path)⟩)
end
end GoMap.Sweep
