import EyeOwners
open Go13
namespace GoMap
noncomputable section
open scoped Classical
variable {b : Colour} (c : Club b)
def sides (i : Fin 144) : List (Pt × Pt) :=
  let a := left i 0
  let b := right i 0
  let d := left i 1
  let e := right i 1
  [(a,b),(b,a),(d,e),(e,d),(a,d),(d,a),(b,e),(e,b)]
def mass (e : Pt × Pt) := if isEye b e.1 then credit e.2 c else 0
def seats (i : Fin 144) := ((sides i).map (mass c)).sum

theorem side_adj : ∀ i, ∀ e ∈ sides i, adj e.1 e.2 := by native_decide
theorem sideMultiplicity : ∀ x : Pt, ∀ y ∈ around x,
    ∑ i : Fin 144, (sides i).count (x,y) ≤ 2 := by native_decide

theorem weighted (es : List (Pt × Pt)) (ok : ∀ e ∈ es, adj e.1 e.2) :
    (es.map (mass c)).sum = ∑ x : Pt, ∑ y ∈ around x, es.count (x,y) * mass c (x,y) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rcases e with ⟨p,q⟩
    have m : q ∈ around p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok _ (List.mem_cons_self ..)⟩
    rw [List.map_cons,List.sum_cons,ih (fun e me => ok e (List.mem_cons_of_mem _ me))]
    simp only [List.count_cons,beq_iff_eq,Nat.add_mul,Finset.sum_add_distrib,
      Prod.mk.injEq,ite_mul,one_mul,zero_mul]
    simp [ite_and,m,Nat.add_comm]

theorem seats_le : (∑ i, seats c i) ≤ 2 * contactCount c := by
  have slot (i : Fin 144) := weighted c (sides i) (side_adj i)
  unfold seats contactCount
  simp only [slot]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.sum_comm]
  by_cases h : isEye b x
  · simp only [touches,h,ite_true,Finset.mul_sum,mass]
    apply Finset.sum_le_sum
    intro y m
    rw [←Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (sideMultiplicity x y m)
  · simp [touches,h,mass]

theorem same_credit {x y : Pt} (hx : b x) (hy : b y) (e : adj x y) :
    credit x c = credit y c := by
  have eq := (owner_eq hx hy).mpr (Path.step (.start hx) e hy)
  simp only [credit,dite_eq_left hx,dite_eq_left hy,eq]

theorem one_square (i : Fin 144) :
    2 * ((if triple b i then credit (rowStone b i 0) c else 0) +
      (if twoEyes b i then credit (rowStone b i 0) c + credit (rowStone b i 1) c else 0))
      ≤ seats c i := by
  obtain ⟨ab,de,ad,be⟩ := rows_adj i
  by_cases t : triple b i
  · have n : ¬twoEyes b i := fun h => t.2.2.elim h.2.1 h.2.2
    rw [ite_eq_left t,ite_eq_right n,add_zero]
    obtain ⟨⟨⟨a,b'⟩,d,e⟩,miss,s⟩ := t
    rcases s with ⟨ha,hb⟩|⟨hd,he⟩
    · by_cases hd : b (left i 1)
      · have eye := e.resolve_left (fun he => miss ⟨⟨ha,hb⟩,hd,he⟩)
        have q := same_credit c ha hb ab
        have r := same_credit c ha hd ad
        simp only [seats,sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
          mass,rowStone,ha,eye,ite_true]
        omega
      · have eye := d.resolve_left hd
        have he := eye.2 _ de
        have q := same_credit c ha hb ab
        have r := same_credit c hb he be
        simp only [seats,sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
          mass,rowStone,ha,eye,ite_true]
        omega
    · by_cases ha : b (left i 0)
      · have eye := b'.resolve_left (fun hb => miss ⟨⟨ha,hb⟩,hd,he⟩)
        have q := same_credit c ha hd ad
        have r := same_credit c hd he de
        simp only [seats,sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
          mass,rowStone,ha,eye,ite_true]
        omega
      · have eye := a.resolve_left ha
        have hb := eye.2 _ ab
        have q := same_credit c hb he be
        have r := same_credit c hd he de
        simp only [seats,sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
          mass,rowStone,ha,eye,ite_true,ite_false]
        omega
  · rw [ite_eq_right t,zero_add]
    split
    · rename_i h
      rcases opposite h with ⟨a,b',d,e⟩|⟨a,b',d,e⟩
      · simp only [seats,sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
          mass,rowStone,a,b',d,d.1,ite_true,ite_false]
        omega
      · simp only [seats,sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
          mass,rowStone,a,a.1,d,e,ite_true,ite_false]
        omega
    · simp

theorem seat_bound : tripleCount c + doubleCount c ≤ contactCount c := by
  have h := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => one_square c i)).trans (seats_le c)
  rw [←Finset.mul_sum, Finset.sum_add_distrib] at h
  unfold tripleCount doubleCount
  omega
end
end GoMap
