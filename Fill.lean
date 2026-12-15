import Weights
namespace Go13.Encode
noncomputable section
open scoped Classical
variable {k r : Nat} {b : Colour} {xs : List Nat} {u v : Val}

theorem raw_aux (lay : layout k) {n : Nat}
    (zone : 507 ≤ n ∧ n < aBase k ∨ finalStart k ≤ n ∧ n < leaderBase k) :
    assignment k b xs r u n = u n := by
  obtain ⟨x,y,z⟩ := lay
  have e : minorBase k = aBase k + 80 := rfl
  unfold finalStart at zone
  unfold assignment
  rw [write,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  rcases zone with h|h
  · rw [ite_eq_left (by omega),extend,ite_eq_right (by omega),ite_eq_right (by omega),
      minorAux,ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),extend,ite_eq_right (by omega),
      ite_eq_right (by omega),minorAux,ite_eq_right (by omega)]

theorem equal_low {n : Nat} (low : n < 507) :
    assignment k b xs r u n = assignment k b xs r v n := by
  unfold assignment write
  dsimp only
  split_ifs <;> rfl

theorem equal_mid (lay : layout k) {n : Nat} (l : aBase k ≤ n) (h : n < finalStart k) :
    assignment k b xs r u n = assignment k b xs r v n := by
  obtain ⟨x,y,z⟩ := lay
  have e : minorBase k = aBase k + 80 := rfl
  unfold finalStart at h
  unfold assignment write extend minorAux
  dsimp only
  split_ifs <;> first | rfl | omega

def fill (k : Nat) (f g : Val) (n : Nat) :=
  if n < priceStart then priceVal f (n-507)
  else if n < stoneStart k then (firstNet k).output g costInput (n-priceStart)
  else if n < aBase k then stonesNet.output g stoneInput (n-stoneStart k)
  else if n < siteCounterStart k then (lastNet k).output g (fullInput k) (n-finalStart k)
  else (siteNet k).output g (patternInput k) (n-siteCounterStart k)

theorem output_eq (c : Counter) {a g : Val} {ys : Row}
    (agr : ∀ l ∈ ys, a l.1 = g l.1) (j : Nat) :
    c.output g ys j = c.output a ys j := by
  have eq : Counter.score g ys = Counter.score a ys := by
    funext t
    apply List.countP_congr
    intro l m
    rw [lit_spec,lit_spec,holds,holds,agr l (List.mem_of_mem_take m)]
  unfold Counter.output
  rw [eq]

theorem row_spec (lo : 4 ≤ k) (hi : k ≤ 12) :
    remaining k = totalRows k ∧ (∀ l ∈ allInputs k, inputRange k l) ∧
    (fullInput k).length = 930 ∧ (patternInput k).length = 80 := by
  simpa only [Nat.sub_add_cancel lo,beq_iff_eq] using row_check ⟨k-4,by omega⟩
end
end Go13.Encode
