import BoardStats
import Eyes
open Go13
namespace GoMap
noncomputable section
open scoped Classical
abbrev Zone (b : Colour) := Quotient (vacancies b)
def zone {b : Colour} {x : Pt} (n : ¬b x) : Zone b := Quotient.mk _ ⟨x,n⟩
variable {b : Colour} {x y p : Pt}
theorem zone_eq (h : ¬b x) (k : ¬b y) :
    zone h = zone k ↔ Go13.region b x y :=
  ⟨fun e => Quotient.exact e, fun t => Quotient.sound t⟩

theorem owner_eq {p q : Pt} (hp : b p) (hq : b q) :
    owner hp = owner hq ↔ Path b p q := by
  have t : emptyAt (emptyAt b) = b := by funext x; simp [emptyAt]
  constructor
  · intro e
    have u : Path (emptyAt (emptyAt b)) p q := Quotient.exact e
    rwa [t] at u
  · intro u
    apply Quotient.sound
    change Path (emptyAt (emptyAt b)) p q
    rwa [t]

theorem zone_single (a : isEye b x) (path : Go13.region b x y) : y = x := by
  induction path with
  | start => rfl
  | step _ e n ih => exact (n (a.2 _ (ih ▸ e))).elim

theorem contact_eye (hp : b p) (e : Eye b p x) (a : isEye b x) :
    0 < touches (owner hp) x := by
  obtain ⟨y,t,d⟩ := (e.2 x (.start e.1)).2
  have eq := (owner_eq hp t.last).mpr t
  have mem : y ∈ around x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,flipAdj d⟩
  unfold touches
  rw [ite_eq_left a]
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨y,mem,by simp [credit,t.last,eq.symm]⟩

/-- Count every non-singleton eye of a group that still needs eyes. -/
def usesEye (c : Club b) (r : Zone b) : Prop :=
  eyeCount c < 2 ∧ ∃ p x : Pt, ∃ hp : b p, ∃ e : Eye b p x,
    owner hp = c ∧ zone e.1 = r ∧ ¬ isEye b x
def used (c : Club b) : Finset (Zone b) := Finset.univ.filter (usesEye c)
def users (r : Zone b) : Finset (Club b) := Finset.univ.filter (fun c => usesEye c r)
def sharedExtra (b : Colour) := ∑ r : Zone b, (3 * (users r).card - 4)
def usedZones (b : Colour) := Finset.univ.filter (fun r : Zone b => (users r).Nonempty)

theorem as_card (c : Club b) :
    eyeCount c = (Finset.univ.filter (fun x => 0 < touches c x)).card := by
  rw [eyeCount,Finset.card_filter]

theorem enough (perfect : Perfect b) (c : Club b) :
    2 ≤ eyeCount c + (used c).card := by
  by_cases lo : eyeCount c < 2
  · obtain ⟨⟨p,np⟩,eq⟩ := Quotient.exists_rep c
    have hp : b p := not_not.mp np
    have h : owner hp = c := eq
    obtain ⟨x,y,u,v,ne⟩ := safety_iff_eyes.mp (perfect.1 p hp)
    let ones := Finset.univ.filter (fun z => 0 < touches c z)
    have one (z) (e : Eye b p z) (k : isEye b z) : z ∈ ones := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,h ▸ contact_eye hp e k⟩
    have many (z) (e : Eye b p z) (k : ¬ isEye b z) : zone e.1 ∈ used c :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,lo,p,z,hp,e,h,rfl,k⟩
    have sizes : eyeCount c = ones.card := as_card _
    by_cases a : isEye b x <;> by_cases d : isEye b y
    · have big := (Finset.one_lt_card (s := ones)).mpr
        ⟨x,one x u a,y,one y v d,fun t => ne (by rw [← t]; exact .start u.1)⟩
      omega
    · have := (Finset.card_pos (s := ones)).mpr ⟨_,one x u a⟩
      have := (Finset.card_pos (s := used c)).mpr ⟨_,many y v d⟩
      omega
    · have := (Finset.card_pos (s := ones)).mpr ⟨_,one y v d⟩
      have := (Finset.card_pos (s := used c)).mpr ⟨_,many x u a⟩
      omega
    · have := (Finset.one_lt_card (s := used c)).mpr
        ⟨_,many x u a,_,many y v d,fun t => ne ((zone_eq u.1 v.1).mp t)⟩
      omega
  · omega
end
end GoMap
