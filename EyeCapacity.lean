import EyeOwners
open Go13
namespace GoMap
noncomputable section
open scoped Classical
variable {b : Colour}
theorem num_card (f : Colour) : Nat.card {x // f x} = num f := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]; rfl

theorem used_spec (r : ↥(usedZones b)) :
    ∃ p x, ∃ e : Eye b p x, zone e.1 = r.val ∧ ¬ isEye b x := by
  obtain ⟨c,hc⟩ := (Finset.mem_filter.mp r.property).2
  obtain ⟨_,p,x,_,e,_,h,k⟩ := (Finset.mem_filter.mp hc).2
  exact ⟨p,x,e,h,k⟩

theorem eye_excludes {x y p : Pt} (h : eligible b y) (e : Eye b p x) :
    ¬ Go13.region b x y := by
  intro t
  obtain ⟨z,w,a⟩ := (e.2 y t).2
  exact h.2.1.2 z (flipAdj a) w.last

theorem capacity (h : Perfect b) :
    num (eligible b) + 2 * (num (isEye b) + (usedZones b).card) ≤ 2 * regions b := by
  let A := {x // eligible b x}
  let B := {x // isEye b x}
  let C := ↥(usedZones b)
  let pos : B ⊕ C → Zone b := Sum.elim (fun x => zone x.property.1) (fun r => r.val)
  have sep (x : B) (r : C) : zone x.property.1 ≠ r.val := by
    obtain ⟨_,y,e,u,n⟩ := used_spec r
    intro t
    have v := zone_single x.property ((zone_eq x.property.1 e.1).mp (t.trans u.symm))
    exact n (v.symm ▸ x.property)
  have mono : Function.Injective pos := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (Subtype.ext
        (zone_single x.property ((zone_eq x.property.1 y.property.1).mp e)).symm)
    · exact (sep x y e).elim
    · exact (sep y x e.symm).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  let free : A → Zone b × Fin 2 := fun x =>
    (zone x.property.2.1.1,⟨parity x.val,Nat.mod_lt _ (by decide)⟩)
  have free_inj : Function.Injective free := by
    intro x y e
    have p := (zone_eq x.property.2.1.1 y.property.2.1.1).mp (congrArg Prod.fst e)
    have k : Candidate b x.val y.val := by
      refine ⟨p,y.property.2.1,?_⟩
      intro i j u v n m
      exact (y.property.2.2 i j (p.rev.extend u) (p.rev.extend v) n m).lift
        (fun _ w => ⟨p.extend w.1,w.2⟩)
    exact Subtype.ext (parity_unique h x.property k (congrArg Fin.val (congrArg Prod.snd e)))
  have diff (x : A) (u : B ⊕ C) : (free x).1 ≠ pos u := by
    cases u with
    | inl y =>
      intro e
      have t := zone_single y.property ((zone_eq y.property.1 x.property.2.1.1).mp e.symm)
      obtain ⟨z,a⟩ := (show ∀ p : Pt, ∃ q, adj p q by native_decide) x.val
      exact x.property.2.1.2 z a (y.property.2 z (t ▸ a))
    | inr r =>
      obtain ⟨_,y,k,u,_⟩ := used_spec r
      intro e
      exact eye_excludes x.property k ((zone_eq k.1 x.property.2.1.1).mp (u.trans e.symm))
  let f : A ⊕ (B ⊕ C) × Fin 2 → Zone b × Fin 2 :=
    Sum.elim free (fun z => (pos z.1,z.2))
  have inj : Function.Injective f := by
    rintro (x|⟨u,i⟩) (y|⟨v,j⟩) e
    · exact congrArg Sum.inl (free_inj e)
    · exact (diff x v (congrArg Prod.fst e)).elim
    · exact (diff y u (congrArg Prod.fst e.symm)).elim
    · exact congrArg Sum.inr (Prod.ext (mono (congrArg Prod.fst e)) (congrArg (@Prod.snd (Zone b) (Fin 2)) e))
  have t := Nat.card_le_card_of_injective f inj
  have ca : Nat.card A = num (eligible b) := num_card _
  have cb : Nat.card B = num (isEye b) := num_card _
  have cc : Nat.card C = (usedZones b).card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have cr : Nat.card (Zone b) = regions b := rfl
  rw [Nat.card_sum,Nat.card_prod,Nat.card_sum,Nat.card_prod,ca,cb,cc,cr] at t
  simp only [Nat.card_fin] at t
  omega
end
end GoMap
