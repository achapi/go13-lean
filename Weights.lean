import Star
namespace Go13.Encode
variable {b : Colour} {a : Val} {k r : Nat} {xs : List Nat}

theorem stone_weight [DecidablePred b] (h : Basic b a) :
    weight a stoneInput = Count b := by
  rw [weight,stoneInput,List.countP_map,List.Perm.countP_eq _ pts_perm,
    Count,←List.countP_eq_length_filter]
  apply List.countP_congr
  intro p _
  exact (lit_spec _ _).trans ((stone_ok h p).trans decide_eq_true_iff.symm)

theorem complement_count {α} (p : α → Bool) (l : List α) :
    l.countP (fun i => !(p i)) + l.countP p = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases t : p x <;> simp [t] <;> omega

theorem pattern_weight (h : Flags k xs r a) (hr : r < 8)
    (sub : xs.Sublist (List.range 80)) :
    weight a (patternInput k) = 80-xs.length := by
  have ok : ∀ i ∈ orderA, i < 80 := by native_decide
  have order : (orderA.map (perm r)).Perm (List.range 80) := site_perm ⟨r,hr⟩
  have selected : ((List.range 80).filter (fun i => xs.contains i)).Perm xs := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_range.sublist sub)).mpr
    intro i
    simp only [List.mem_filter,List.contains_iff_mem]
    exact ⟨And.right,fun m => ⟨sub.subset m,m⟩⟩
  have pos : orderA.countP (pick xs r) = xs.length := by
    have e := List.Perm.countP_eq (fun i => xs.contains i) order
    rw [List.countP_map,List.countP_eq_length_filter (l := List.range 80),selected.length_eq] at e
    exact e
  have negCount : weight a (patternInput k) = orderA.countP (fun i => !(pick xs r i)) := by
    rw [weight,patternInput,List.countP_map]
    apply List.countP_congr
    intro i mi
    simp only [Function.comp_apply,lit_spec,neg_iff,h.bit i (ok i mi),Bool.not_eq_true',Bool.eq_false_iff]
  rw [negCount]
  have len : orderA.length = 80 := by native_decide
  have := complement_count (pick xs r) orderA
  omega

theorem move_perm : ∀ s : Fin 8, ((List.finRange 169).map (move s.val)).Perm
    (List.finRange 169) := by native_decide
theorem moved_count [DecidablePred b] (hr : r < 8) [DecidablePred (orient b r)] :
    Count (orient b r) = Count b := by
  unfold Count
  rw [←List.countP_eq_length_filter,←List.countP_eq_length_filter,
    ←List.Perm.countP_eq (fun p => decide (b p)) (move_perm ⟨r,hr⟩),List.countP_map]
  apply List.countP_congr
  intro p _
  simp only [Function.comp_apply,decide_eq_true_eq]
  try rfl

noncomputable def expense (b : Colour) :=
  2 * losses b (rimLabel b) + 4*corners b + 4*squares b + starCost b
theorem move_comp : ∀ s r : Fin 8, ∀ p : Pt,
    move s.val (move r.val p) = move (comp s.val r.val) p := by native_decide
theorem most_expensive (b : Colour) :
    ∃ s < 8, ∀ r < 8, expense (orient (orient b s) r) ≤ expense (orient b s) := by
  obtain ⟨s,m,h⟩ := Finset.exists_max_image (Finset.range 8) (fun i => expense (orient b i))
    ⟨0,Finset.mem_range.mpr (by decide)⟩
  have hs := Finset.mem_range.mp m
  refine ⟨s,hs,?_⟩
  intro r hr
  have eq : orient (orient b s) r = orient b (comp s r) := by
    funext p
    exact congrArg b (move_comp ⟨s,hs⟩ ⟨r,hr⟩ p)
  rw [eq]
  exact h _ (Finset.mem_range.mpr (composition ⟨s,hs⟩ ⟨r,hr⟩).1)
end Go13.Encode
