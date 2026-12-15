import OrbitChoice
namespace Go13.Encode
def undo (r : Nat) := if r < 4 then (4-r)%4 else r
theorem inverse : ∀ r : Fin 8, ∀ p, move r.val (move (undo r.val) p) = p ∧
    move (undo r.val) (move r.val p) = p := by native_decide
theorem isometry : ∀ r : Fin 8, ∀ p q, adj (move r.val p) (move r.val q) ↔ adj p q := by
  native_decide
variable {r : Nat} (hr : r < 8)
include hr
theorem onto_move (p : Pt) : ∃ q, move r q = p := ⟨_,(inverse ⟨r,hr⟩ p).1⟩
theorem move_inj : Function.Injective (move r) := by
  intro p q h
  exact (inverse ⟨r,hr⟩ p).2.symm.trans ((congrArg (move (undo r)) h).trans
    (inverse ⟨r,hr⟩ q).2)
theorem path_move (s : Colour) (p q : Pt) :
    Path (orient s r) p q ↔ Path s (move r p) (move r q) := by
  constructor
  · intro t
    induction t with
    | start h => exact .start h
    | step _ a h ih => exact .step ih ((isometry ⟨r,hr⟩ _ _).mpr a) h
  · have aux {z} (t : Path s (move r p) z) : ∀ y, move r y = z → Path (orient s r) p y := by
      induction t with
      | start h =>
        intro y e
        rw [move_inj hr e]
        exact .start h
      | @step x z _ a h ih =>
        intro y e
        obtain ⟨w,f⟩ := onto_move hr x
        apply Path.step (ih w f)
        · apply (isometry ⟨r,hr⟩ w y).mp
          change adj (move r w) (move r y)
          rwa [f,e]
        · change s (move r y); rwa [e]
    exact fun t => aux t q rfl

theorem liberty_move (s t : Colour) (p q : Pt) :
    Liberty (orient s r) (orient t r) p q ↔ Liberty s t (move r p) (move r q) := by
  constructor
  · rintro ⟨n,m,x,h,a⟩
    exact ⟨n,m,_,(path_move hr _ _ _).mp h,(isometry ⟨r,hr⟩ _ _).mpr a⟩
  · rintro ⟨n,m,x,h,a⟩
    obtain ⟨z,rfl⟩ := onto_move hr x
    exact ⟨n,m,z,(path_move hr _ _ _).mpr h,(isometry ⟨r,hr⟩ _ _).mp a⟩

theorem dead_move (s t : Colour) (p : Pt) :
    Dead (orient s r) (orient t r) p ↔ Dead s t (move r p) := by
  constructor
  · rintro ⟨h,n⟩
    refine ⟨h,?_⟩
    rintro ⟨x,k⟩
    obtain ⟨y,rfl⟩ := onto_move hr x
    exact n ⟨y,(liberty_move hr _ _ _ _).mpr k⟩
  · rintro ⟨h,n⟩
    exact ⟨h,fun ⟨_,k⟩ => n ⟨_,(liberty_move hr _ _ _ _).mp k⟩⟩
theorem safe_move (s t : Colour) (p : Pt) :
    Safe (orient s r) (orient t r) p ↔ Safe s t (move r p) := by
  have e : Filled (orient s r) (orient t r) p = orient (Filled s t (move r p)) r := by
    funext y
    exact propext (or_congr Iff.rfl (liberty_move hr s t p y))
  unfold Safe
  rw [e]
  constructor
  · rintro ⟨x,y,h,k,n⟩
    exact ⟨_,_,(dead_move hr _ _ _).mp h,(dead_move hr _ _ _).mp k,
      fun t => n ((path_move hr _ _ _).mpr t)⟩
  · rintro ⟨x,y,h,k,n⟩
    obtain ⟨u,rfl⟩ := onto_move hr x
    obtain ⟨v,rfl⟩ := onto_move hr y
    exact ⟨u,v,(dead_move hr _ _ _).mpr h,(dead_move hr _ _ _).mpr k,
      fun a => n ((path_move hr _ _ _).mp a)⟩

theorem perfect_move {b : Colour} (hp : Perfect b) : Perfect (orient b r) := by
  constructor
  · intro p h
    exact (safe_move hr b (fun _ => False) p).mpr (hp.1 _ h)
  · intro w hw
    let t := orient w (undo r)
    have e : w = orient t r := by
      funext p
      exact congrArg w (inverse ⟨r,hr⟩ p).2.symm
    rw [e] at hw
    apply hp.2 t
    obtain ⟨n,⟨z,k⟩,u⟩ := hw
    refine ⟨?_,⟨move r z,k⟩,?_⟩
    · intro x
      obtain ⟨y,rfl⟩ := onto_move hr x
      exact n y
    · intro x
      obtain ⟨p,rfl⟩ := onto_move hr x
      intro h
      obtain ⟨⟨y,l⟩,s⟩ := u p h
      exact ⟨⟨_,(liberty_move hr _ _ _ _).mp l⟩,(safe_move hr _ _ _).mp s⟩

theorem cell_move (b : Colour) (u v : Rim.XY) (a : move r (point u) = point v) :
    cellCode (orient b r) u = cellCode b v := by
  classical
  let p := point u
  have e : isEye (orient b r) p ↔ isEye b (move r p) := by
    constructor
    · rintro ⟨n,t⟩
      refine ⟨n,?_⟩
      intro y
      obtain ⟨z,rfl⟩ := onto_move hr y
      exact fun a => t z ((isometry ⟨r,hr⟩ _ _).mp a)
    · rintro ⟨n,t⟩
      exact ⟨n,fun z a => t _ ((isometry ⟨r,hr⟩ _ _).mpr a)⟩
  unfold cellCode
  rw [←a]
  change (if orient b r p then _ else if isEye (orient b r) p then _ else _) = _
  by_cases h : b (move r p)
  · have k : orient b r p := h
    rw [ite_eq_left k,ite_eq_left h]
  · have k : ¬orient b r p := h
    rw [ite_eq_right k,ite_eq_right h]
    by_cases t : isEye (orient b r) p
    · rw [ite_eq_left t,ite_eq_left (e.mp t)]
    · rw [ite_eq_right t,ite_eq_right (mt e.mpr t)]
end Go13.Encode
