import Marks
open Go13 FourColor
namespace GoMap.X
abbrev Slot := Pt × Pt
def diags : List Slot := (List.finRange 169).flatMap fun x => (diagonal x).map fun z => (x,z)
def across (e : Slot) := point (e.2.val%13,e.1.val/13)
def vert (e : Slot) := point (e.1.val%13,e.2.val/13)
def middle (e : Slot) : Corner :=
  ⟨(14 * max (e.1.val/13) (e.2.val/13) + max (e.1.val%13) (e.2.val%13))%196,by omega⟩
def side (e : Slot) := decide (e.1.val%13 < e.2.val%13)
def validFan (e : Slot) (F : Finset Dart) :=
  F.card = 4 ∧ ∀ d ∈ F,
    let a := cell d
    let f := cell (gmedge d)
    ((a = incl e.1 ∨ a = incl e.2) ∧ (f = incl (across e) ∨ f = incl (vert e))) ∨
    ((f = incl e.1 ∨ f = incl e.2) ∧ (a = incl (across e) ∨ a = incl (vert e)))
instance (e F) : Decidable (validFan e F) := by unfold validFan; infer_instance
def fans (v : Corner) := (Array.ofFn fan)[v.val]'(by simp)
theorem square_fan : ∀ e ∈ diags, validFan e (fan (middle e)) := by
  have t : (diags.all fun e => decide (validFan e (fans (middle e)))) = true := by native_decide
  have eq : fans = fan := by funext v; simp [fans]
  simpa only [List.all_eq_true,decide_eq_true_eq,eq] using t
theorem uniqueness : ∀ e ∈ diags, ∀ f ∈ diags,
    middle e = middle f → side e = side f → e = f ∨ e.1 = vert f := by
  have t : (diags.all fun e => diags.all fun f => decide (middle e = middle f →
    side e = side f → e = f ∨ e.1 = vert f)) = true := by native_decide
  simpa only [List.all_eq_true,decide_eq_true_eq] using t
noncomputable section
open scoped Classical
variable {b : Colour} {e : Slot}
structure Alt (b : Colour) (e : Slot) : Prop where
  diag : e ∈ diags
  first : ¬paint b e.1
  second : ¬paint b e.2
  h : b (across e)
  v : b (vert e)
def slots (b : Colour) := diags.toFinset.filter (Alt b)
theorem slot_mem : e ∈ slots b ↔ Alt b e := by
  rw [slots,Finset.mem_filter,List.mem_toFinset]
  exact ⟨And.right,fun t => ⟨t.diag,t⟩⟩
def crossed (b : Colour) := Finset.univ.filter (fun v => (fan v).card = 4 ∧ w b v + z b v = 0)
theorem crossed_size (b : Colour) : (crossed b).card = crosses b := by
  rw [crossed,Finset.card_filter]; rfl

theorem read_color (b : Colour) (p : Pt) : color b (incl p) = true ↔ ¬b p := by
  rw [color,decide_eq_true_iff]
  change (∃ q : Pt, q.val = p.val ∧ ¬b q) ↔ _
  exact ⟨fun ⟨q,e,h⟩ => (Fin.ext e : q = p) ▸ h,fun h => ⟨p,rfl,h⟩⟩
theorem Alt.cross (t : Alt b e) : middle e ∈ crossed (paint b) := by
  obtain ⟨n,h⟩ := square_fan _ t.diag
  have vac (i) (hi : i = incl e.1 ∨ i = incl e.2) : color (paint b) i = true := by
    rcases hi with rfl|rfl
    · exact (read_color _ _).mpr t.first
    · exact (read_color _ _).mpr t.second
  have blk (i) (hi : i = incl (across e) ∨ i = incl (vert e)) : color (paint b) i = false := by
    apply Bool.eq_false_iff.mpr
    rcases hi with rfl|rfl
    · exact fun f => (read_color _ _).mp f (.inl t.h)
    · exact fun f => (read_color _ _).mp f (.inl t.v)
  have zero (a : Bool) : tally (color (paint b)) a (middle e) = 0 := by
    rw [tally,Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro d m
    obtain ⟨md,p⟩ := Finset.mem_filter.mp m
    rcases h d md with ⟨u,v⟩|⟨u,v⟩
    · cases a <;> simp [pair,vac _ u,blk _ v] at p
    · cases a <;> simp [pair,vac _ u,blk _ v] at p
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,n,by rw [w,z,zero,zero]⟩

theorem slots_bound (b : Colour) : (slots b).card ≤ 2*crosses (paint b) := by
  have t : (slots b).card ≤ ((Finset.univ : Finset Bool) ×ˢ crossed (paint b)).card := by
    apply Finset.card_le_card_of_injOn (fun e => (side e,middle e))
    · intro e m
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,(slot_mem.mp m).cross⟩
    · intro e he f hf eq
      have a := slot_mem.mp he
      have d := slot_mem.mp hf
      exact (uniqueness _ a.diag _ d.diag (congrArg Prod.snd eq) (congrArg Prod.fst eq)).resolve_right
        (fun k => a.first (.inl (k.symm ▸ d.v)))
  simpa [Finset.card_product,crossed_size] using t
end
end GoMap.X
