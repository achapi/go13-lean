import PriceTerms
import PriceProof
namespace Go13.Encode
open Circuit
variable {a : Val} {b : Colour} {z u : Pt}
theorem ev_atom (a : Val) (l : Lit) : ev a (atom l) = true ↔ holds a l := lit_spec _ _
theorem eval_row (a : Val) (xs : Row) :
    ev a (conj (xs.map atom)) = true ↔ ∀ l ∈ xs, holds a l := by
  simp only [ev_conj,List.all_eq_true,List.forall_mem_map,ev_atom]
theorem base_spec (h : Basic b a) (hu : u ∈ diagonal z) :
    (∀ l ∈ baseL z u, holds a l) ↔ turns b z u := by
  simp only [baseL,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,
    neg_iff,stone_ok h,turns,hu]
  tauto
theorem has_spec (h : Basic b a) (z : Pt) :
    ev a (hasTurn z) = true ↔ ∃ u, turns b z u ∧ Wired b u := by
  have turn (u : Pt) (m : u ∈ ds z) :
      ev a (turnTerm z u) = true ↔ turns b z u ∧ Wired b u := by
    rw [turnTerm,eval_row,List.forall_mem_append,base_spec h ((ds_perm z).mem_iff.mp m)]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    exact and_congr_right' (h.wired u)
  simp only [hasTurn,ev,ev_conj,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.all_eq_true,List.forall_mem_map]
  constructor
  · intro hn
    by_contra no
    apply hn
    intro u m yes
    exact no ⟨u,(turn u m).mp yes⟩
  · rintro ⟨u,t,w⟩ no
    have m := (ds_perm z).mem_iff.mpr t.2.2.1
    exact no u m ((turn u m).mpr ⟨t,w⟩)
theorem mark_spec (h : Basic b a) (hz : ¬boundary z) (hu : u ∈ diagonal z) (he : ¬boundary u) :
    ev a (markTerm z u) = true ↔ markAt b z u := by
  rw [markTerm,eval_row,List.forall_mem_append,base_spec h hu,List.forall_mem_map]
  have t (v : Pt) : holds a (M v,true) ↔ isEye b v := h.eye v
  simp only [out_spec z hz u hu he,markAt,he,t,and_imp]
  tauto

theorem mark_count (h : Basic b a) (hz : ¬boundary z) :
    (marks z).countP (ev a) = sumIf (diagonal z) (markAt b z) := by
  classical
  rw [marks,nearMarks,List.countP_map,List.countP_filter,List.Perm.countP_eq _ (ds_perm z),
    sumIf,← List.countP_eq_length_filter]
  apply List.countP_congr
  intro u m
  simp only [Function.comp_apply,Bool.and_eq_true,decide_eq_true_eq]
  by_cases e : boundary u
  · simp [e,markAt]
  · simp [mark_spec h hz m e,e]

theorem no_pairs (a : Val) (xs : List Circuit) :
    ev a (conj (pairTerms xs)) = true ↔ xs.countP (ev a) ≤ 1 := by
  induction xs with
  | nil => simp [pairTerms,ev_conj]
  | cons x xs ih =>
    rw [ev_conj] at ih
    rw [ev_conj,pairTerms,List.all_append,Bool.and_eq_true,ih,List.countP_cons]
    cases ex : ev a x with
    | false => simp [List.all_eq_true,ev,ev_conj,ex]
    | true => simp [List.all_eq_true,ev,ev_conj,ex]
              intro none
              have zero : xs.countP (ev a) = 0 := List.countP_eq_zero.mpr
                (fun x m => Bool.eq_false_iff.mp (none x m))
              omega

theorem star_spec (h : Basic b a) (z : Pt) :
    (starTerms z).countP (ev a) = charge b z := by
  classical
  by_cases hz : boundary z
  · simp [starTerms,charge,hz]
  have zero : ev a (conj ((marks z).map inv)) = true ↔ (marks z).countP (ev a) = 0 := by
    simp [ev_conj,List.all_eq_true,ev,List.countP_eq_zero]
  have two (x y : Circuit) : ev a (conj [x,y]) = true ↔ ev a x = true ∧ ev a y = true := by
    simp [ev_conj]
  simp only [starTerms,hz,ite_false,List.countP_cons,List.countP_nil,two,zero,no_pairs,
    has_spec h,charge,not_false_eq_true,true_and,mark_count h hz]
  by_cases t : ∃ u, turns b z u ∧ Wired b u
  · simp only [t,true_and,ite_true]
    split_ifs <;> omega
  · simp [t]

theorem price_weight {f : Val} (hp : Priced a f) (h : Basic b f) :
    weight a costInput = 4*corners b + starCost b + 4*squares b := by
  rw [cost_read hp,expand_price,expectedTerms,List.countP_append,List.countP_append]
  apply congrArg₂ Nat.add
  · apply congrArg₂ Nat.add
    · have order : ([0,156,12,168] : List Pt).Perm [0,12,156,168] := by native_decide
      rw [repeated _ (fun p => atom (B p)) _ b _ (fun p _ => (ev_atom _ _).trans (stone_ok h p))]
      unfold corners sumIf
      rw [(order.filter _).length_eq]
    · rw [List.countP_flatMap,starCost,←(pts_perm.map (charge b)).sum_nat]
      exact congrArg List.sum (List.map_congr_left fun z _ => star_spec h z)
  · unfold squares
    apply repeated _ sqTerm
    intro i _
    simp only [sqTerm,ev_conj,List.all_eq_true,List.forall_mem_map,
      List.forall_mem_cons,ev_atom,stone_ok h,List.not_mem_nil,false_implies,forall_const,and_true]
end Go13.Encode
