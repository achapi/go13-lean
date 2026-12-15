import Split
import FourColor.Geometry
open FourColor Equiv Equiv.Perm
namespace GoMap
variable {D : Type} [Fintype D]

/-- Keep a whole edge or turn its two darts into fixed points. -/
structure Mask (G : Hypermap D) where
  take : D → Bool
  inv : ∀ d, take (G.edge d) = take d

variable {G : Hypermap D}
def Mask.step (m : Mask G) (x : D) := if m.take x then G.edge x else x

omit [Fintype D] in
theorem Mask.twice (m : Mask G) (plain : G.Plain) (x : D) : m.step (m.step x) = x := by
  unfold step
  cases h : m.take x <;> simp [m.inv,h,plain.edge_edge]

def Mask.perm (m : Mask G) (plain : G.Plain) : Perm D :=
  ⟨m.step,m.step,m.twice plain,m.twice plain⟩

def Mask.other (m : Mask G) : Mask G := ⟨fun x => !(m.take x),fun x => by rw [m.inv]⟩

omit [Fintype D] in
theorem Mask.compl (m : Mask G) (plain : G.Plain) :
    G.edge * (m.perm plain)⁻¹ = m.other.perm plain := by
  ext x
  change G.edge (m.step x) = m.other.step x
  cases h : m.take x <;> simp [step,other,h,plain.edge_edge]

/-- Version of FourColor.Geometry.card_eq_mul_cycleCount allowing fixed darts. -/
theorem half_support [DecidableEq D] (p : Perm D) (inv : ∀ x, p (p x) = x) :
    2 * cycleCount p + p.support.card = 2 * Nat.card D := by
  have hp : p ^ 2 = 1 := by ext x; rw [pow_two]; exact inv x
  have hm : ∀ n ∈ p.cycleType, n = 2 := by
    intro n hn
    have hd : n ∣ 2 := (Perm.dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one hp)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h|h
    · have := Perm.two_le_of_mem_cycleType hn; omega
    · exact h
  have hrep := Multiset.eq_replicate_card.mpr hm
  have hsum : p.cycleType.sum = Multiset.card p.cycleType * 2 := by
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, Multiset.card_replicate]
  have sub := Finset.card_le_univ p.support
  rw [cycleCount_eq',Nat.card_eq_fintype_card]
  rw [Perm.sum_cycleType] at *
  omega

def Mask.active (m : Mask G) := Finset.univ.filter (fun d => m.take d = true)

theorem Mask.count (m : Mask G) (plain : G.Plain) :
    2 * cycleCount (m.perm plain) + m.active.card = 2 * Nat.card D := by
  classical
  have eq : (m.perm plain).support = m.active := by
    ext x
    simp only [Perm.mem_support,active,Finset.mem_filter,Finset.mem_univ,true_and]
    change m.step x ≠ x ↔ _
    cases h : m.take x <;> simp [step,h,plain.edge_ne]
  rw [← eq]
  exact half_support _ (m.twice plain)

theorem Mask.split_count (m : Mask G) (plain : G.Plain) :
    cycleCount (m.perm plain) + cycleCount (G.edge * (m.perm plain)⁻¹) =
      Nat.card D + cycleCount G.edge := by
  rw [m.compl plain]
  have a := m.count plain
  have b := m.other.count plain
  have c := plain.card_eq
  have d : m.active.card + m.other.active.card = Nat.card D := by
    rw [Nat.card_eq_fintype_card,← Finset.card_univ]
    simpa [active,other] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D))
        (fun x => m.take x = true))
  omega

theorem Mask.euler (m : Mask G) (plain : G.Plain) (plan : G.Planar) (conn : G.Connected) :
    2 * (first G (m.perm plain)).compCount + m.active.card + 2 =
    2 * (second G (m.perm plain)).compCount + 2 * cycleCount G.node := by
  have h := (complementary G conn plan _ (m.split_count plain)).2.2.2
  have a := m.count plain
  have one : 0 < Nat.card D := by
    have ne : Nonempty (Quotient G.gcompSetoid) :=
      (Nat.card_eq_one_iff_unique.mp conn).2
    obtain ⟨u⟩ := ne
    obtain ⟨x,_⟩ := Quotient.exists_rep u
    exact Nat.card_pos_iff.mpr ⟨⟨x⟩,inferInstance⟩
  omega
end GoMap