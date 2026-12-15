import BranchCount
open Go13
namespace GoMap
noncomputable section
open scoped Classical
abbrev Club (b : Colour) := Quotient (vacancies (emptyAt b))
noncomputable instance clubFinite (b : Colour) : Fintype (Club b) :=
  Fintype.ofFinite _
def owner {b : Colour} {p : Pt} (h : b p) : Club b :=
  Quotient.mk _ ⟨p,fun n => n h⟩
def credit {b : Colour} (p : Pt) (c : Club b) : ℕ :=
  if h : b p then (if owner h = c then 1 else 0) else 0

theorem credit_sum {b : Colour} {p : Pt} (h : b p) : ∑ c : Club b, credit p c = 1 := by
  simp [credit,h]

def touches {b : Colour} (c : Club b) (x : Pt) : ℕ :=
  if isEye b x then ∑ y ∈ around x, credit y c else 0
def contactCount {b : Colour} (c : Club b) := ∑ x, touches c x
def eyeCount {b : Colour} (c : Club b) := ∑ x, if 0 < touches c x then 1 else 0

theorem near_count : ∀ x : Pt,
    (around x).card + yes (rimBit x) + yes (tipBit x) = 4 := by native_decide

theorem single_contacts (b : Colour) (x : Pt) :
    (∑ c : Club b, touches c x) + (if isEye b x then yes (rimBit x) else 0)
      + (if isEye b x then yes (tipBit x) else 0) = 4 * (if isEye b x then 1 else 0) := by
  by_cases h : isEye b x
  · simp only [touches,h,ite_true,mul_one]
    rw [Finset.sum_comm]
    have all (y) (hy : y ∈ around x) : (∑ c : Club b, credit y c) = 1 :=
      credit_sum (h.2 y (Finset.mem_filter.mp hy).2)
    rw [Finset.sum_congr rfl all,←Finset.card_eq_sum_ones]
    exact near_count x
  · simp [touches,h]

theorem contact_sum (b : Colour) :
    (∑ c : Club b, contactCount c) + rim (isEye b) + tipsCount (isEye b) =
      4 * num (isEye b) := by
  unfold contactCount rim tipsCount num
  rw [Finset.sum_comm,←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => single_contacts b x)

def left (i : Fin 144) (r : ℕ) := point (i.val/12,i.val%12 + r)
def right (i : Fin 144) (r : ℕ) := point (i.val/12+1,i.val%12 + r)
def solid (b : Colour) (i : Fin 144) (r : ℕ) := b (left i r) ∧ b (right i r)
def complete (b : Colour) (i : Fin 144) := solid b i 0 ∧ solid b i 1
def triple (b : Colour) (i : Fin 144) :=
  complete (paint b) i ∧ ¬complete b i ∧ (solid b i 0 ∨ solid b i 1)
def twoEyes (b : Colour) (i : Fin 144) :=
  complete (paint b) i ∧ ¬solid b i 0 ∧ ¬solid b i 1
def rowStone (b : Colour) (i : Fin 144) (r : ℕ) :=
  if b (left i r) then left i r else right i r

theorem rows_adj : ∀ i : Fin 144, adj (left i 0) (right i 0) ∧ adj (left i 1) (right i 1) ∧
    adj (left i 0) (left i 1) ∧ adj (right i 0) (right i 1) := by native_decide

theorem row_black {b : Colour} {i : Fin 144} {r : ℕ}
    (p : solid (paint b) i r) (a : adj (left i r) (right i r)) : b (rowStone b i r) := by
  unfold rowStone
  split
  · assumption
  · rename_i h
    exact (p.1.resolve_left h).2 _ a

theorem opposite {b : Colour} {i : Fin 144} (h : twoEyes b i) :
    (b (left i 0) ∧ isEye b (right i 0) ∧ isEye b (left i 1) ∧ b (right i 1)) ∨
    (isEye b (left i 0) ∧ b (right i 0) ∧ b (left i 1) ∧ isEye b (right i 1)) := by
  obtain ⟨ha,hb,hc,hd⟩ := rows_adj i
  rcases h with ⟨⟨⟨p,q⟩,u,v⟩,n,m⟩
  by_cases l : b (left i 0)
  · have rq := q.resolve_left (fun t => n ⟨l,t⟩)
    have rv := rq.2 _ hd
    exact .inl ⟨l,rq,u.resolve_left (fun t => m ⟨t,rv⟩),rv⟩
  · have lp := p.resolve_left l
    have lu := lp.2 _ hc
    exact .inr ⟨lp,lp.2 _ ha,lu,v.resolve_left (fun t => m ⟨lu,t⟩)⟩

def Rcount (b : Colour) := ∑ i, if triple b i then 1 else 0
def Dcount (b : Colour) := ∑ i, if twoEyes b i then 1 else 0

theorem squares_as_sum (b : Colour) :
    squares b = ∑ i, if complete b i then 1 else 0 := by
  unfold squares sumIf
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_filter,List.toFinset_range,Finset.card_filter,Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [decide_eq_true_eq,complete,solid,left,right,Nat.add_zero,and_assoc]

theorem squares_split (b : Colour) :
    squares b + Rcount b + Dcount b = squares (paint b) := by
  rw [squares_as_sum,squares_as_sum]
  unfold Rcount Dcount
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have sub : complete b i → complete (paint b) i :=
    fun h => ⟨⟨.inl h.1.1,.inl h.1.2⟩,.inl h.2.1,.inl h.2.2⟩
  by_cases a : complete (paint b) i
  · by_cases u : solid b i 0 <;> by_cases v : solid b i 1 <;>
      simp only [triple,twoEyes,a,ite_true] <;> simp [complete,u,v]
  · have k := mt sub a
    simp [triple,twoEyes,k,a]
end
end GoMap
