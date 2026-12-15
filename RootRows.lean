import LabelRows
namespace Go13.Encode
def rootVar (base i : Nat) := base + 2704 + 3*i
def lossVar (base i : Nat) := base + 3862 + i
def inward (x : Pt) := (ns x).filter (fun y => decide (¬boundary y))
def covered (b : Colour) (i : Nat) :=
  let p := rimPt i
  let u := rimPt (i+46)
  let v := rimPt (i+47)
  b (rimPt (i+45)) ∧ ¬b u ∧ b p ∧
    ∀ w, (w=u ∨ w=v) → ∀ x, adj w x → ¬boundary x → b x
def rootRows (base : Nat) : Rows :=
  (List.range 48).flatMap fun i =>
    let p := rimPt i
    let u := rimPt (i+46)
    let v := rimPt (i+47)
    let g := rootVar base i
    gateRows g [neg (B p),(M p,false)] ++
    gateRows (g+1) ([B (rimPt (i+45)),neg (B u),B p] ++ (inward u ++ inward v).map B) ++
    gateRows (g+2) [(g,false),neg (B v),(M v,false),(g+1,false)]
def lossRows (base : Nat) : Rows :=
  (List.range 48).flatMap fun i => (List.range 6).map fun j =>
    [(rootVar base i + 2,false),(lossVar base i,true),
      (blackVar base (rimPt i) j,(grey i).testBit j)]

structure RimBits (base : Nat) (b : Colour) (lab : Pt → Nat) (a : Val) : Prop where
  clear : ∀ i, i < 48 → (a (rootVar base i) = true ↔ ¬b (rimPt i) ∧ ¬isEye b (rimPt i))
  cover : ∀ i, i < 48 → (a (rootVar base i + 1) = true ↔ covered b i)
  root : ∀ i, i < 48 → (a (rootVar base i + 2) = true ↔ rootAt b i)
  loss : ∀ i, i < 48 → (a (lossVar base i) = true ↔ rootAt b i ∧ lab (rimPt i) ≠ grey i)
variable {base : Nat} {b : Colour} {lab : Pt → Nat} {a : Val}
theorem inward_spec (u v : Pt) :
    (∀ p ∈ inward u ++ inward v, b p) ↔
    ∀ w, (w=u ∨ w=v) → ∀ x, adj w x → ¬boundary x → b x := by
  simp only [inward,List.mem_append,List.mem_filter,ns_spec,decide_eq_true_eq]
  constructor
  · rintro h _ (rfl|rfl) x t e
    · exact h x (.inl ⟨t,e⟩)
    · exact h x (.inr ⟨t,e⟩)
  · rintro h x (⟨t,e⟩|⟨t,e⟩)
    · exact h u (.inl rfl) x t e
    · exact h v (.inr rfl) x t e

theorem f_iff {i : Nat} {p : Prop} (e : a i = true ↔ p) :
    holds a (i,false) ↔ ¬p := by
  change a i = false ↔ ¬p
  rw [←e,Bool.eq_false_iff]

theorem roots_ok (h : Basic b a) (r : RimBits base b lab a) :
    good a (rootRows base) := by
  apply flat
  intro i k
  have m := List.mem_range.mp k
  dsimp only
  rw [app,app]
  refine ⟨⟨gate_ok ?_,gate_ok ?_⟩,gate_ok ?_⟩
  · simp only [r.clear i m,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true,neg_iff,stone_ok h,f_iff (h.eye _)]
  · rw [r.cover i m,List.forall_mem_append,map_ok h,inward_spec]
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
      and_true,neg_iff,stone_ok h,covered,and_assoc]
  · rw [r.root i m]
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
      and_true,neg_iff,stone_ok h,f_iff (h.eye _),f_iff (r.clear i m),f_iff (r.cover i m)]
    change ((b (rimPt i) ∨ isEye b (rimPt i)) ∧ _ ∧ _ ∧ ¬covered b i) ↔ _
    have de (p q : Prop) : ¬(¬p ∧ ¬q) ↔ p ∨ q := by rw [←not_or,not_not]
    rw [de]

theorem losses_ok {wl} (t : Bits base lab wl a) (r : RimBits base b lab a) :
    good a (lossRows base) := by
  apply flat
  intro i k row m
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
  have e := List.mem_range.mp k
  rw [cons,cons,last,f_iff (r.root i e)]
  by_cases v : rootAt b i
  · right
    by_cases eq : lab (rimPt i) = grey i
    · right
      change a (blackVar base (rimPt i) j) = _
      rw [t.black _ _ (List.mem_range.mp hj),eq]
    · exact .inl ((r.loss i e).mpr ⟨v,eq⟩)
  · exact .inl v
end Go13.Encode
