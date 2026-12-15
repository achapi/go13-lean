import Fill
namespace Go13.Encode
noncomputable section
open scoped Classical
variable {k r : Nat} {b : Colour} {xs : List Nat}

set_option maxHeartbeats 1200000 in
theorem encode_aux (lo : 4 ≤ k) (hi : k ≤ 12) (size : xs.length = k)
    (hr : r < 8) (ordered : xs.Sublist (List.range 80))
    [DecidablePred (orient b r)] (few : Count (orient b r) ≤ 55)
    (budget : expense (orient b r) ≤ k-4) :
    ∃ u : Val, good (assignment k b xs r u) (remaining k) := by
  let c := orient b r
  let f := assignment k b xs r (fun _ => false)
  let g := assignment k b xs r (fun n => priceVal f (n-507))
  let a := assignment k b xs r (fill k f g)
  refine ⟨fill k f g,?_⟩
  change good a (remaining k)
  obtain ⟨eq,zone,len,plen⟩ := row_spec lo hi
  have lay := (split_file lo hi).2.1
  obtain ⟨low,mid,top⟩ := (split_file lo hi).2.1
  obtain ⟨first,last,sites,endS,endA⟩ := checked lo hi
  have bound : priceStart + (firstNet k).regs.size = stoneStart k := rfl
  have bound' : finalStart k + (lastNet k).regs.size = siteCounterStart k := rfl
  have fst : finalStart k = startVar k + 3910 := rfl
  have start : priceStart = 2662 := rfl
  have priced : Priced a f := by
    refine ⟨fun _ h => equal_low h,?_⟩
    intro j hj
    unfold a
    rw [raw_aux (n := 507+j) lay (.inl ⟨by omega,by omega⟩),fill,ite_eq_left (by omega),Nat.add_sub_cancel_left]
  have agr (l : Lit) (m : l ∈ allInputs k) : a l.1 = g l.1 := by
    rcases zone l m with h|⟨h,t⟩
    · by_cases z : l.1 < 507
      · exact equal_low z
      have inZone : 507 ≤ l.1 ∧ l.1 < aBase k := by omega
      unfold a g
      rw [raw_aux lay (.inl inZone),raw_aux lay (.inl inZone),fill,ite_eq_left (by omega)]
    · exact equal_mid lay h t
  have allF (l : Lit) (m : l ∈ fullInput k) : a l.1 = g l.1 :=
    agr l (List.mem_append_left _ (List.mem_append_left _ m))
  have vals₁ : (firstNet k).Values priceStart a costInput := by
    intro j hj
    change assignment k b xs r (fill k f g) _ = _
    rw [raw_aux (n := priceStart+j) lay (.inl ⟨by omega,by omega⟩),fill,ite_eq_right (by omega),
      ite_eq_left (by omega),Nat.add_sub_cancel_left]
    exact output_eq _ (fun l m => allF l (List.mem_append_left _ m)) j
  have vals₂ : stonesNet.Values (stoneStart k) a stoneInput := by
    intro j hj
    change assignment k b xs r (fill k f g) _ = _
    rw [raw_aux (n := stoneStart k+j) lay (.inl ⟨by omega,by omega⟩),fill,ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
    exact output_eq _ (fun l m => agr l (List.mem_append_left _ (List.mem_append_right _ m))) j
  have vals₃ : (lastNet k).Values (finalStart k) a (fullInput k) := by
    intro j hj
    change assignment k b xs r (fill k f g) _ = _
    rw [raw_aux (n := finalStart k+j) lay (.inr ⟨by omega,by omega⟩),fill,ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
    exact output_eq _ allF j
  have vals₄ : (siteNet k).Values (siteCounterStart k) a (patternInput k) := by
    intro j hj
    change assignment k b xs r (fill k f g) _ = _
    rw [raw_aux (n := siteCounterStart k+j) lay (.inr ⟨by omega,by omega⟩),fill,ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]
    exact output_eq _ (fun l m => agr l (List.mem_append_right _ m)) j
  have base : Basic c f := basic_write _ _ _ _
  have actual : Basic c a := basic_write _ _ _ _
  have rim : RimBits (startVar k) c (rimLabel c) a := rim_write _ _ _ _ (by omega)
  have flags : Flags k xs r a := flag_write lay
  have cost := price_weight priced base
  have twice := loss_weight rim
  change expense c ≤ k-4 at budget
  unfold expense at budget
  rw [eq,totalRows,app,app,app,app]
  refine ⟨⟨⟨⟨price_good priced,(firstNet k).correct price_check.2.2.1 vals₁ ?_ first⟩,
    stonesNet.correct price_check.2.2.2 vals₂ ?_ treeCheck⟩,
    (lastNet k).correct len vals₃ ?_ last⟩,(siteNet k).correct plen vals₄ ?_ sites⟩
  · change weight a costInput ≤ k-4
    omega
  · rw [stone_weight actual]
    exact few
  · change weight a (costInput ++ lossInputs k) ≤ k-4
    have add (x y : Row) : weight a (x ++ y) = weight a x + weight a y := List.countP_append
    rw [add]
    omega
  · rw [pattern_weight flags hr ordered,size]
    exact Nat.le_refl _
end
end Go13.Encode
