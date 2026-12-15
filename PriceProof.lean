import Prices
namespace Go13.Encode
structure Priced (a f : Val) : Prop where
  low : ∀ n < 507, a n = f n
  gates : ∀ j < 2155, a (507+j) = priceVal f j

variable {a f : Val}
theorem read_exp (h : Priced a f) (l : Lit) (hl : l.1 < 2662) :
    holds a l ↔ ev f (expand 6 l) = true := by
  rw [expand]
  split
  · rename_i e
    rw [ev,lit_spec,holds,holds,h.low _ e]
  · rename_i e
    have q := h.gates (l.1 - 507) (by omega)
    rw [Nat.add_sub_cancel' (by omega : 507 ≤ l.1)] at q
    rw [holds,q,ev_pack,beq_iff_eq,List.all_map]
    rfl

theorem price_good (h : Priced a f) : good a priceRows := by
  apply flat
  intro j mj
  apply gate_ok
  rw [h.gates j (List.mem_range.mp mj),priceVal,List.all_eq_true]
  apply forall_congr'
  intro l
  apply forall_congr'
  intro ml
  obtain ⟨bound,eq⟩ := price_check.1 j mj l ml
  rw [read_exp h _ bound,eq]

theorem cost_read (h : Priced a f) :
    weight a costInput = (costInput.map (expand 6)).countP (ev f) := by
  rw [weight,List.countP_map]
  exact List.countP_congr fun l m => (lit_spec a l).trans (read_exp h l (price_check.2.1 l m))

theorem repeated {α β : Type} (xs : List α) (g : α → β) (p : β → Bool) (P : α → Prop)
    (n : Nat) (spec : ∀ x ∈ xs, p (g x) = true ↔ P x) :
    (xs.flatMap fun x => List.replicate n (g x)).countP p = n * sumIf xs P := by
  classical
  unfold sumIf
  rw [←List.countP_eq_length_filter]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.countP_append,List.countP_replicate,
      ih (fun y m => spec y (List.mem_cons_of_mem x m)),List.countP_cons]
    simp only [spec x (List.mem_cons_self ..),decide_eq_true_iff]
    by_cases hx : P x <;> simp [hx,Nat.mul_add,Nat.add_comm]

theorem loss_weight {k : Nat} {b : Colour} (h : RimBits (startVar k) b (rimLabel b) a) :
    weight a (lossInputs k) = 2 * losses b (rimLabel b) := by
  unfold weight lossInputs losses
  apply repeated _ (fun i => (lossVar (startVar k) i,true))
  intro i m
  rw [lit_spec]
  exact h.loss _ (List.mem_range.mp m)
end Go13.Encode
