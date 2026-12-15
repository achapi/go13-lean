import SweepSum
open Go13
namespace GoMap.Sweep
noncomputable section
open scoped Classical
set_option maxRecDepth 1400
attribute [local irreducible] ports
set_option linter.constructorNameAsVariable false
def debit (b : Colour) (x : Pt) :=
  boundary x ∧ ¬b x ∧ ∀ y, adj x y → boundary y → ¬b y
def isolatedEnd (b : Colour) (x : Pt) :=
  boundary x ∧ ¬paint b x ∧ ∀ y, adj x y → boundary y → b y
def debits (b : Colour) := Finset.univ.filter (debit b)
def credits (b : Colour) := Finset.univ.filter (isolatedEnd b)
def portSites (v : Corner) := Finset.univ.filter (fun x => incl x ∈ ports v)
def bothOpen (b : Colour) (v : Corner) := 0 < rimW v (w b v)
def usedEnds (b : Colour) (x : Pt) :=
  Finset.univ.filter (fun v => incl x ∈ ports v ∧ bothOpen b v)
def allEnds (x : Pt) := Finset.univ.filter (fun v => incl x ∈ ports v)

theorem equal_port (v : Corner) : (portSites v).card = (ports v).card := by
  have t : ∀ v, (Finset.univ.filter (fun x => incl x ∈ lookup v)).card = (lookup v).card := by
    native_decide
  simpa only [portSites,lookup_eq] using t v
theorem port_adjacent (v : Corner) (x y : Pt) (a : incl x ∈ ports v) (d : incl y ∈ ports v)
    (ne : x ≠ y) : adj x y ∧ boundary x ∧ boundary y := by
  have t : ∀ v, ∀ x : Pt, incl x ∈ lookup v → ∀ y : Pt, incl y ∈ lookup v → x ≠ y →
      adj x y ∧ boundary x ∧ boundary y := by native_decide
  rw [←lookup_eq] at a d
  exact t v x a y d ne
theorem port_for (x y : Pt) (a : adj x y) (h : boundary x) (k : boundary y) :
    ∃ v, incl x ∈ ports v ∧ incl y ∈ ports v := by
  have t : ∀ x y : Pt, adj x y → boundary x → boundary y →
      ∃ v, incl x ∈ lookup v ∧ incl y ∈ lookup v := by native_decide
  simpa only [lookup_eq] using t x y a h k

variable {b : Colour} {x : Pt} {v : Corner}
theorem port_info (m : bothOpen b v) :
    rimW v (w b v) = 2 ∧ (ports v).card = 2 ∧ endCount v (color b) = 0 := by
  have law := of_decide_eq_true (law_rim v (color b))
  rw [port_count] at law ⊢
  unfold bothOpen w rimW at *
  split_ifs at * <;> omega

theorem port_white (m : bothOpen b v) (a : incl x ∈ ports v) : ¬b x := by
  have t := (port_info m).2.2
  generalize eq : ports v = pool at a
  have le := Finset.single_le_sum (f := fun i => if color b i then 0 else (1:ℕ))
    (fun _ _ => Nat.zero_le _) a
  unfold endCount at t
  rw [eq] at t
  rw [t] at le
  by_contra h
  simp [color_in,h] at le

theorem port_pair (m : bothOpen b v) (a : incl x ∈ ports v) :
    ∃ y, adj x y ∧ boundary x ∧ boundary y ∧ ¬b y := by
  have card := (equal_port v).trans (port_info m).2.1
  obtain ⟨p,hp,q,hq,ne⟩ := (Finset.one_lt_card (s := portSites v)).mp (by omega)
  have other : ∃ y ∈ portSites v, x ≠ y := by
    by_cases e : x = p
    · exact ⟨q,hq,e.symm ▸ ne⟩
    · exact ⟨p,hp,e⟩
  obtain ⟨y,hy,d⟩ := other
  have u := (Finset.mem_filter.mp hy).2
  obtain ⟨adj,h,k⟩ := port_adjacent _ _ _ a u d
  exact ⟨y,adj,h,k,port_white m u⟩

theorem ends_count (b : Colour) :
    (∑ x, (usedEnds b x).card) = ∑ v, rimW v (w b v) := by
  simp only [usedEnds,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : bothOpen b v
  · simp only [h,and_true,←Finset.card_filter]
    exact (equal_port v).trans ((port_info h).2.1.trans (port_info h).1.symm)
  · have k : rimW v (w b v) = 0 := Nat.eq_zero_of_not_pos h
    simp [h,k]

theorem local_debit (b : Colour) (x : Pt) :
    (usedEnds b x).card + (if isolatedEnd b x then 1 else 0) ≤
      (if ¬paint b x ∧ boundary x then 1 else 0) + (if debit b x then 1 else 0) := by
  by_cases ex : (usedEnds b x).Nonempty
  · obtain ⟨v,m⟩ := ex
    obtain ⟨_,a,op⟩ := Finset.mem_filter.mp m
    obtain ⟨y,e,bx,by',ny⟩ := port_pair (x := x) (v := v) op a
    have nx := port_white op a
    have clear : ¬paint b x := not_or.mpr ⟨nx,fun h => ny (h.2 _ e)⟩
    have ni : ¬isolatedEnd b x := fun h => ny (h.2.2 _ e by')
    rw [ite_eq_right ni,ite_eq_left (show ¬paint b x ∧ boundary x from ⟨clear,bx⟩)]
    have sub : usedEnds b x ⊆ allEnds x := fun _ h =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.1⟩
    have size : (allEnds x).card = 2 := by
      rw [allEnds,Finset.card_filter,multiplicity]
      have : rimBit x = true := decide_eq_true bx
      simp [yes,this]
    have le := Finset.card_le_card sub
    by_cases k : (usedEnds b x).card = 2
    · have eq := Finset.eq_of_subset_of_card_le sub (by omega)
      have db : debit b x := by
        refine ⟨bx,nx,?_⟩
        intro z xz bz
        obtain ⟨u,l,r⟩ := port_for _ _ xz bx bz
        have k : u ∈ allEnds x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩
        rw [←eq] at k
        exact port_white (Finset.mem_filter.mp k).2.2 r
      rw [ite_eq_left db]; omega
    · split <;> omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp ex,Finset.card_empty]
    by_cases k : isolatedEnd b x
    · rw [ite_eq_left k,ite_eq_left (show ¬paint b x ∧ boundary x from ⟨k.2.1,k.1⟩)]; split_ifs <;> omega
    · rw [ite_eq_right k]; omega
end
end GoMap.Sweep
