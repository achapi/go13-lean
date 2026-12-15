import Grid13
open FourColor Go13 Relation
namespace GoMap
set_option maxRecDepth 600
def incl (p : Pt) : Cell := p.castSucc
def idx (x : Cell) : Pt := ⟨x.val % 169, Nat.mod_lt _ (by decide)⟩
theorem back (p : Pt) : idx (incl p) = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
theorem actual : ∀ d : Dart, cell d ≠ 169 → cell (gmedge d) ≠ 169 →
    adj (idx (cell d)) (idx (cell (gmedge d))) := by native_decide
theorem realize : ∀ p q : Pt, adj p q → ∃ d : Dart,
    cell d = incl p ∧ cell (gmedge d) = incl q := by native_decide
theorem inside (p : Pt) : incl p ≠ 169 := by
  intro h
  have u : p.val = 169 := congrArg Fin.val h
  omega
theorem unpack {b : Colour} {d : Dart} (h : keep b d) :
    ∃ p q : Pt, cell d = incl p ∧ cell (gmedge d) = incl q ∧ ¬ b p ∧ ¬ b q ∧ adj p q := by
  obtain ⟨⟨p,u,hp⟩,q,v,hq⟩ := h
  have e : cell d = incl p := Fin.ext u.symm
  have f : cell (gmedge d) = incl q := Fin.ext v.symm
  refine ⟨p,q,e,f,hp,hq,?_⟩
  have k := actual d (e ▸ inside p) (f ▸ inside q)
  rwa [e,f,back,back] at k

def paint (b : Colour) : Colour := fun p => b p ∨ isEye b p

/-- Filling isolated eyes changes no edge joining two vacant points. -/
theorem unchanged (b : Colour) : selection (paint b) = selection b := by
  have same (d : Dart) : keep (paint b) d ↔ keep b d := by
    constructor
    · rintro ⟨⟨p,u,hp⟩,q,v,hq⟩
      exact ⟨⟨p,u,fun h => hp (.inl h)⟩,q,v,fun h => hq (.inl h)⟩
    · intro h
      obtain ⟨p,q,e,f,hp,hq,a⟩ := unpack h
      rw [keep,e,f]
      exact ⟨⟨p,rfl,fun t => t.elim hp (fun i => hq (i.2 q a))⟩,
        q,rfl,fun t => t.elim hq (fun i => hp (i.2 p (flipAdj a)))⟩
  have e : (selection (paint b)).take = (selection b).take :=
    funext fun d => decide_eq_decide.mpr (same d)
  exact (show ∀ a c : Mask G, a.take = c.take → a = c by
    rintro ⟨a,h⟩ ⟨c,k⟩ e; cases e; rfl) _ _ e

abbrev Reach (b : Colour) := EqvGen (arc (whiteMap b) cell)
def Walk (b : Colour) (x y : Cell) : Prop :=
  x = y ∨ ∃ p q, x = incl p ∧ y = incl q ∧ Go13.Path (emptyAt b) p q
open scoped Classical in
theorem whiteEdge (b : Colour) (d : Dart) :
    (whiteMap b).edge d = if keep b d then gmedge d else d := by
  change (selection b).step d = _
  unfold Mask.step
  have e : (selection b).take d = true ↔ keep b d := decide_eq_true_iff
  simp only [e]
  rfl

theorem walk_of_reach {b : Colour} {x y : Cell} (h : Reach b x y) : Walk b x y := by
  classical
  induction h with
  | refl => exact .inl rfl
  | rel _ _ e =>
    obtain ⟨d,rfl,rfl⟩ := e
    rw [whiteEdge]
    split
    · rename_i k
      obtain ⟨p,q,u,v,hp,hq,a⟩ := unpack k
      exact .inr ⟨p,q,u,v,.step (.start hp) a hq⟩
    · exact .inl rfl
  | symm _ _ _ ih =>
    rcases ih with e|⟨p,q,u,v,k⟩
    · exact .inl e.symm
    · exact .inr ⟨q,p,v,u,k.rev⟩
  | trans _ _ _ _ _ ih jh =>
    rcases ih with rfl|⟨p,q,u,v,k⟩
    · exact jh
    rcases jh with rfl|⟨s,t,e,f,l⟩
    · exact .inr ⟨p,q,u,v,k⟩
    have h : q = s := Fin.ext (congrArg (@Fin.val 170) (v.symm.trans e))
    subst s
    exact .inr ⟨p,t,u,f,k.extend l⟩

theorem reach_of_path {b : Colour} {p q : Pt} (h : Go13.Path (emptyAt b) p q) :
    Reach b (incl p) (incl q) := by
  classical
  induction h with
  | start => exact .refl _
  | @step x y t a hy ih =>
    obtain ⟨d,u,v⟩ := realize x y a
    have k : keep b d := by
      rw [keep,u,v]; exact ⟨⟨x,rfl,t.last⟩,y,rfl,hy⟩
    refine .trans _ _ _ ih (.rel _ _ ⟨d,u,?_⟩)
    rw [whiteEdge,ite_eq_left k,v]

theorem reach_iff {b : Colour} {p q : Pt} (hp : ¬b p) :
    Reach b (incl p) (incl q) ↔ Go13.Path (emptyAt b) p q := by
  refine ⟨fun h => ?_,reach_of_path⟩
  rcases walk_of_reach h with e|⟨x,y,u,v,k⟩
  · have h : p = q := Fin.ext (congrArg (@Fin.val 170) e)
    subst q; exact .start hp
  · have a : p = x := Fin.ext (congrArg (@Fin.val 170) u)
    have c : q = y := Fin.ext (congrArg (@Fin.val 170) v)
    rwa [a,c]
def vacancies (b : Colour) : Setoid {p // ¬b p} where
  r x y := Go13.Path (emptyAt b) x.val y.val
  iseqv := ⟨fun p => .start p.property,fun k => k.rev,fun h k => h.extend k⟩
noncomputable def regions (b : Colour) := Nat.card (Quotient (vacancies b))

theorem stones (b : Colour) [DecidablePred b] : Nat.card {p // b p} = Count b := by
  unfold Count
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 169).filter _),
    List.toFinset_filter,List.toFinset_finRange,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

/-- Each occupied point and the exterior contributes one isolated cell. -/
theorem white_count (b : Colour) [DecidablePred b] :
    components (arc (whiteMap b) cell) = regions b + (Count b + 1) := by
  let S := compSetoid (arc (whiteMap b) cell)
  let mk := Quotient.mk S
  let empty : Quotient (vacancies b) → Quotient S :=
    Quotient.lift (fun p => mk (incl p.val)) (fun _ _ h => Quotient.sound (reach_of_path h))
  let tag : Option {p // b p} → Cell
    | none => 169
    | some p => incl p.val
  have dis (p : Option {p // b p}) (q : Pt) (h : ¬b q) : tag p ≠ incl q := by
    cases p with
    | none => exact (inside q).symm
    | some p =>
      intro e
      have u : p.val = q := Fin.ext (congrArg (@Fin.val 170) e)
      exact h (u ▸ p.property)
  have inj : Function.Injective tag := by
    intro p q e
    cases p <;> cases q
    · rfl
    · exact False.elim ((inside _).symm e)
    · exact False.elim (inside _ e)
    · exact congrArg some (Subtype.ext (Fin.ext (congrArg (@Fin.val 170) e)))
  have fixed (p : Option {p // b p}) (y : Cell) (e : mk (tag p) = mk y) : tag p = y := by
    rcases walk_of_reach (b := b) (x := tag p) (y := y) (Quotient.exact e) with u|⟨i,j,a,_,k⟩
    · exact u
    · exact (dis p i k.rev.last a).elim
  have diff (p) (q) : mk (tag p) ≠ empty q := by
    refine Quotient.inductionOn q fun i h => ?_
    exact dis p i.val i.property (fixed p (incl i.val) h)
  let f : Quotient (vacancies b) ⊕ Option {p // b p} → Quotient S :=
    Sum.elim empty (fun p => mk (tag p))
  have mono : Function.Injective f := by
    rintro (a|a) (c|c) h
    · refine congrArg Sum.inl ?_
      revert h
      refine Quotient.inductionOn₂ a c fun i j h => ?_
      exact Quotient.sound ((reach_iff i.property).mp (Quotient.exact h))
    · exact (diff c a h.symm).elim
    · exact (diff a c h).elim
    · exact congrArg Sum.inr (inj (fixed a _ h))
  have onto : Function.Surjective f := by
    intro q
    refine Quotient.inductionOn q fun x => ?_
    by_cases h : x = 169
    · subst x; exact ⟨.inr none,rfl⟩
    have hx : x.val ≠ 169 := fun e => h (Fin.ext e)
    let p : Pt := ⟨x.val,by omega⟩
    have e : incl p = x := rfl
    rw [←e]
    by_cases hp : b p
    · exact ⟨.inr (some ⟨p,hp⟩),rfl⟩
    · exact ⟨.inl (Quotient.mk _ ⟨p,hp⟩),rfl⟩
  have t := (Nat.card_congr (Equiv.ofBijective f ⟨mono,onto⟩)).symm
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Option _),Fintype.card_option,
      ← Nat.card_eq_fintype_card, stones] at t
  exact t
end GoMap