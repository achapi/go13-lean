import SharedCounts
open Go13
namespace GoMap.Sweep
noncomputable section
open scoped Classical
abbrev Order := Pt → ℕ
def below (b : Colour) (f : Order) (n : ℕ) : Colour := fun x => ¬b x ∧ f x < n
def birth (b : Colour) (f : Order) (x : Pt) :=
  ¬b x ∧ ∀ y ∈ nbr b x, f x ≤ f y
def merge (b : Colour) (f : Order) (z : Pt) :=
  ∃ x ∈ nbr b z, ∃ y ∈ nbr b z, f x < f z ∧ f y < f z ∧
    ¬Path (below b f (f z)) x y
def dies (b : Colour) (f : Order) (z x : Pt) :=
  ¬b x ∧ f x < f z ∧
  (∀ w, Path (below b f (f z)) x w → f x ≤ f w) ∧
  ∃ w, Path (below b f (f z+1)) x w ∧ f w < f x
def births (b : Colour) (f : Order) := Finset.univ.filter (birth b f)
def merges (b : Colour) (f : Order) := Finset.univ.filter (merge b f)
variable {b : Colour} {f : Order} {x y z : Pt}

theorem minimum_in {s : Colour} (a : s x) (f : Order) :
    ∃ u, Path s x u ∧ ∀ w, Path s u w → f u ≤ f w := by
  let comp := Finset.univ.filter (Path s x)
  obtain ⟨u,m,low⟩ := Finset.exists_min_image comp f
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.start a⟩⟩
  have path := (Finset.mem_filter.mp m).2
  exact ⟨u,path,fun w h => low w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,path.extend h⟩)⟩

theorem dies.born (h : dies b f z x) : birth b f x := by
  obtain ⟨nx,l,low,_⟩ := h
  refine ⟨nx,?_⟩
  intro u m
  obtain ⟨_,nu,a⟩ := nbr_iff.mp m
  by_contra n
  exact n (low _ (.step (.start ⟨nx,l⟩) a ⟨nu,by omega⟩))

theorem dies.once (hx : dies b f x z) (hy : dies b f y z) : f y ≤ f x := by
  obtain ⟨_,_,_,w,p,l⟩ := hx
  by_contra n
  have := hy.2.2.1 w (p.lift fun a h => ⟨h.1,lt_of_lt_of_le h.2 (by omega)⟩)
  omega

theorem lost_at (inj : Function.Injective f) (h : merge b f z) : ∃ u, dies b f z u := by
  obtain ⟨x,mx,y,my,lx,ly,no⟩ := h
  obtain ⟨nz,nx,zx⟩ := nbr_iff.mp mx
  obtain ⟨_,ny,zy⟩ := nbr_iff.mp my
  obtain ⟨a,pa,la⟩ := minimum_in (s := below b f (f z)) (x := x) ⟨nx,lx⟩ f
  obtain ⟨d,pd,ld⟩ := minimum_in (s := below b f (f z)) (x := y) ⟨ny,ly⟩ f
  have ne : f a ≠ f d := fun e => no (pa.extend (inj e ▸ pd.rev))
  have up : ∀ i, below b f (f z) i → below b f (f z+1) i :=
    fun _ t => ⟨t.1,Nat.lt_succ_of_lt t.2⟩
  have path : Path (below b f (f z+1)) a d :=
    (Path.step (Path.step (pa.rev.lift up) (flipAdj zx) ⟨nz,Nat.lt_succ_self _⟩)
      zy (up _ pd.rev.last)).extend (pd.lift up)
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨d,pd.last.1,pd.last.2,ld,a,path.rev,l⟩
  · exact ⟨a,pa.last.1,pa.last.2,la,d,path,l⟩

def finalMin (b : Colour) (f : Order) (x : Pt) :=
  ¬b x ∧ ∀ y, Go13.region b x y → f x ≤ f y
theorem final_count (b : Colour) (f : Order) :
    regions b ≤ (Finset.univ.filter (finalMin b f)).card := by
  have pick (r : Zone b) : ∃ p, InZone r p ∧ finalMin b f p := by
    obtain ⟨q,hq⟩ := zone_point r
    obtain ⟨p,t,l⟩ := minimum_in (s := emptyAt b) (x := q) hq.empty f
    exact ⟨p,⟨t.last,((zone_eq t.last hq.empty).mpr t.rev).trans hq.choose_spec⟩,t.last,l⟩
  choose g hg using pick
  change Nat.card (Zone b) ≤ _
  rw [Nat.card_eq_fintype_card,←Finset.card_univ]
  apply Finset.card_le_card_of_injOn g
  · exact fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hg r).2⟩
  · intro r _ s _ e
    have h : InZone s (g r) := e.symm ▸ (hg s).1
    exact (hg r).1.choose_spec.symm.trans h.choose_spec

/-- A component keeps one minimum. Each merger eliminates a different earlier minimum. -/
theorem sweep (b : Colour) (f : Order) (inj : Function.Injective f) :
    regions b + (merges b f).card ≤ (births b f).card := by
  let final := Finset.univ.filter (finalMin b f)
  have sub : final ⊆ births b f := by
    intro x m
    obtain ⟨_,nx,low⟩ := Finset.mem_filter.mp m
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,nx,?_⟩
    intro y my
    obtain ⟨_,ny,e⟩ := nbr_iff.mp my
    exact low y (.step (.start nx) e ny)
  have chooseDead (z) (m : z ∈ merges b f) := lost_at inj (Finset.mem_filter.mp m).2
  choose! g hg using chooseDead
  have dead : (merges b f).card ≤ (births b f \ final).card := by
    apply Finset.card_le_card_of_injOn g
    · intro z m
      have h := hg z m
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.born⟩,?_⟩
      intro k
      obtain ⟨w,p,l⟩ := h.2.2.2
      exact l.not_ge ((Finset.mem_filter.mp k).2.2 w (p.lift fun _ t => t.1))
    · intro x mx y my e
      have h : dies b f y (g x) := e.symm ▸ hg y my
      exact inj (le_antisymm (h.once (hg x mx)) ((hg x mx).once h))
  rw [Finset.card_sdiff_of_subset sub] at dead
  have k : regions b ≤ final.card := final_count b f
  have := Finset.card_le_card sub
  omega
end
end GoMap.Sweep
