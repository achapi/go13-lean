import RimTax
open Go13
namespace GoMap.Sweep
noncomputable section
open scoped Classical
theorem tax_bound (b : Colour) :
    48 + (credits b).card + rim (isEye b) ≤ rim b + changes b + (debits b).card := by
  have k := Finset.sum_le_sum (s := Finset.univ) (fun x _ => local_debit b x)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,ends_count,← Finset.card_filter,
    ← Finset.card_filter,←Finset.card_filter] at k
  have u : (Finset.univ.filter (fun x => ¬paint b x ∧ boundary x)).card + rim (paint b) = 48 := by
    have all : (∑ x : Pt, yes (rimBit x)) = 48 := by native_decide
    rw [←all,rim,Finset.card_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have test : rimBit x = true ↔ boundary x := by simp [rimBit,boundary]
    by_cases p : paint b x <;> simp [p,yes,test]
  have w : ∑ v, rimW v (GoMap.w (paint b) v) = ∑ v, rimW v (GoMap.w b v) := by
    unfold GoMap.w tally
    simp only [pair_keep,unchanged]
  have eq := rim_balance (paint b)
  rw [w,port_total] at eq
  have r : rim (paint b) = rim b + rim (isEye b) := additive b (fun p => yes (rimBit p))
  have := painted_changes b
  have c : (credits b).card = (∑ x, if isolatedEnd b x then 1 else 0) := by rw [credits,Finset.card_filter]
  have d : (debits b).card = (∑ x, if debit b x then 1 else 0) := by rw [debits,Finset.card_filter]
  rw [c,d]
  simp only [Finset.card_filter] at k u
  omega

def singles (b : Colour) := Finset.univ.filter (fun r : Zone b => ∃ x, InZone r x ∧ isEye b x)
def rest (b : Colour) := Finset.univ \ (singles b ∪ rimZones b)
theorem split_zones (b : Colour) :
    (rest b).card + num (isEye b) + longRim b = regions b := by
  have size : (singles b).card = num (isEye b) := by
    let g := fun x : {p // isEye b p} => zone x.property.1
    have inj : Function.Injective g := by
      intro x y e
      exact Subtype.ext (zone_single x.property ((zone_eq x.property.1 y.property.1).mp e)).symm
    have eq : singles b = Finset.univ.image g := by
      ext r
      rw [singles,Finset.mem_filter,Finset.mem_image]
      constructor
      · rintro ⟨_,x,⟨n,h⟩,eye⟩
        exact ⟨⟨x,eye⟩,Finset.mem_univ _,h⟩
      · rintro ⟨x,_,rfl⟩
        exact ⟨Finset.mem_univ _,x,⟨x.property.1,rfl⟩,x.property⟩
    rw [eq,Finset.card_image_of_injective _ inj,Finset.card_univ,← Nat.card_eq_fintype_card,num_card]
  have diff : Disjoint (singles b) (rimZones b) := by
    apply Finset.disjoint_left.mpr
    intro r m n
    obtain ⟨_,x,a,k⟩ := Finset.mem_filter.mp m
    obtain ⟨_,y,d,_,no⟩ := Finset.mem_filter.mp n
    exact no ((zone_single k (a.reach d)).symm ▸ k)
  have t := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (singles b ∪ rimZones b))
  rw [Finset.card_union_of_disjoint diff,size,long_card,Finset.card_univ,
    ←Nat.card_eq_fintype_card] at t
  rw [rest,add_assoc]
  exact t

theorem reserve_bound (b : Colour) :
    (coreDues b).card ≤ (rest b).card + (credits b).card := by
  have eligibleEnd (r) (m : r ∈ coreDues b \ rest b) : ∃ x ∈ credits b, InZone r x := by
    obtain ⟨c,n⟩ := Finset.mem_sdiff.mp m
    obtain ⟨_,s,no⟩ := Finset.mem_filter.mp c
    have o : r ∈ singles b ∪ rimZones b :=
      by_contra fun k => n (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,k⟩)
    rcases Finset.mem_union.mp o with a|a
    · obtain ⟨_,x,h,e⟩ := Finset.mem_filter.mp a
      exact (active_not_eye (by omega) h e).elim
    obtain ⟨_,x,h,bd,ne⟩ := Finset.mem_filter.mp a
    refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bd,not_or.mpr ⟨h.empty,ne⟩,?_⟩,h⟩
    intro y e d
    by_contra ny
    exact no ⟨s,x,y,h,h.step e ny,e,bd,d⟩
  choose! f hf using eligibleEnd
  have room : (coreDues b \ rest b).card ≤ (credits b).card := by
    apply Finset.card_le_card_of_injOn f
    · intro r m
      exact (hf r m).1
    · intro r m s n e
      have h : InZone s (f r) := e.symm ▸ (hf s n).2
      exact (hf r m).2.choose_spec.symm.trans h.choose_spec
  have : (coreDues b).card ≤ (coreDues b \ rest b).card + (rest b).card :=
    Finset.card_le_card_sdiff_add_card
  omega

def net (b : Colour) (x : Pt) : ℤ := budget b x - (if debit b x then 1 else 0)

theorem net_bound (b : Colour) [DecidablePred b] :
    2 * (∑ x, net b x) ≤ interiorBudget b := by
  have t : (∑ x, net b x) = (∑ x, budget b x) - ((debits b).card : ℤ) := by
    simp only [net,Finset.sum_sub_distrib,Finset.sum_boole,debits]
  have := reserve_bound b
  have := split_zones b
  have := even_changes b
  have := tax_bound b
  have := budget_sum b
  unfold interiorBudget
  omega
end
end GoMap.Sweep
