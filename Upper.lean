import Board
namespace Go13
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem count56 : Count board = 56 := by native_decide

def Route (eye parent : Pt → Pt) (dist : Pt → Nat) : Prop :=
  ∀ p, board p → Single (eye p) ∧
    (adj p (eye p) ∨ (board (parent p) ∧ adj p (parent p) ∧
    eye (parent p) = eye p ∧ dist (parent p) < dist p))

theorem routeA : Route eyeA nextA distA := by unfold Route; native_decide
theorem routeB : Route eyeB nextB distB := by unfold Route; native_decide
theorem diff : ∀ p, board p → eyeA p ≠ eyeB p := by native_decide

theorem accessEye {e n d} (r : Route e n d) (p : Pt) (hp : board p) :
    ∃ x, Path board p x ∧ adj x (e p) := by
  rcases (r p hp).2 with h|⟨a,b,c,f⟩
  · exact ⟨p,.start hp,h⟩
  · obtain ⟨x,hx,h⟩ := accessEye r (n p) a
    exact ⟨x, (Path.step (.start hp) b a).extend hx, c ▸ h⟩
termination_by d p

abbrev noneB : Colour := fun _ => False
theorem locked {q : Pt} (h : Single q) {s : Colour} (hs : ∀ i, s i → ¬board i)
    {x : Pt} (a : Path s q x) : x = q := by
  induction a with
  | start => rfl
  | step _ e b ih => exact False.elim (hs _ b (h.2 _ (ih ▸ e)))

theorem blackEye {p q : Pt} (a : Single q) (e : ∃ x, Path board p x ∧ adj x q) :
    Dead (Filled board noneB p) board q := by
  refine ⟨Or.inr ⟨a.1, id, e⟩, ?_⟩
  rintro ⟨y,_,hy,x,hx,he⟩
  have eq := locked a (s := Filled board noneB p)
    (fun _ h => h.elim False.elim (fun t => t.1)) hx
  exact hy (a.2 _ (eq ▸ he))
theorem blackSafe (p) (hp : board p) : Safe board noneB p := by
  refine ⟨eyeA p,eyeB p,blackEye (routeA p hp).1 (accessEye routeA p hp),
    blackEye (routeB p hp).1 (accessEye routeB p hp),fun h => ?_⟩
  exact diff p hp (locked (routeA p hp).1 (s := Filled board noneB p)
    (fun _ a => a.elim False.elim (fun t => t.1)) h).symm

variable {w : Colour} (hw : LegalWhite board w)
include hw
theorem noSingle {q} (h : Single q) : ¬w q := by
  intro a
  obtain ⟨_,_,b,_,c,d⟩ := (hw.2.2 q a).1
  exact b (h.2 _ (locked h hw.1 c ▸ d))

theorem noFill {p q} (h : Single q) : ¬Filled w board p q := by
  rintro (a|⟨_,_,x,hx,e⟩)
  · exact h.1 a
  · exact hw.1 x hx.last (h.2 _ (flipAdj e))

theorem notOld {p q x} (a : Dead (Filled w board p) w q)
    (h : Path (Filled w board p) q x) : ¬board x := by
  intro b
  have e := (routeA x b).1
  obtain ⟨z,hz,ez⟩ := accessEye routeA x b
  exact a.2 ⟨eyeA x,noFill hw e,noSingle hw e,z,
    h.extend (hz.lift (fun _ t => Or.inl t)),ez⟩

def Possible (s : Colour) (q : Pt) := ∃ p, s p ∧ Dead (Filled s board p) s q
theorem undominated {q} (a : Possible w q) : Free q := by
  obtain ⟨_,_,h⟩ := a
  have b := Path.start h.1
  exact ⟨notOld hw h b,fun _ e c => notOld hw h (.step b e (Or.inl c)) c⟩
theorem newStone {p q} (a : Dead (Filled w board p) w q) :
    Liberty w board p q :=
  a.1.resolve_left (notOld hw a (.start a.1))

omit hw in
theorem peel : ∀ q, Free q → 0 < rank q →
    adj q (tip q) ∧ Side q (tip q) ∧
    (∀ x, Side q x → Free x → rank x < rank q ∧ 0 < rank x) ∧
    (∀ x, Side q x → ∀ y, adj x y → ¬board y → y ≠ q → Side q y) := by
  native_decide
omit hw in
theorem finalPair : ∀ x y, Free x → Free y → rank x = 0 → rank y = 0 →
    x = y ∨ adj x y := by native_decide

theorem rankZero {q} (a : Possible w q) : rank q = 0 := by
  by_cases b : 0 < rank q
  · obtain ⟨e,s,low,closed⟩ := peel q (undominated hw a) b
    obtain ⟨p,_,dead⟩ := a
    have nq := (newStone hw dead).1
    have inside : ∃ v, w v ∧ Side q v := by
      by_cases wtip : w (tip q)
      · exact ⟨_,wtip,s⟩
      · have h : Filled w board p (tip q) := by
          apply Classical.byContradiction; intro no
          exact dead.2 ⟨_,no,wtip,q,.start dead.1,e⟩
        obtain ⟨_,_,v,hv,d⟩ := h.resolve_left (notOld hw dead (.step (.start dead.1) e h))
        exact ⟨v,hv.last,closed _ s _ (flipAdj d) (hw.1 _ hv.last)
          (fun eq => nq (eq ▸ hv.last))⟩
    obtain ⟨v,hv,sv⟩ := inside
    have stays : ∀ x, Path w v x → Side q x := by
      intro x h
      induction h with
      | start => exact sv
      | step _ ed u ih => exact closed _ ih _ ed (hw.1 _ u) (fun eq => nq (eq ▸ u))
    obtain ⟨x,y,hx,hy,hne⟩ := (hw.2.2 v hv).2
    have other : ∃ z, Dead (Filled w board v) w z ∧ z ≠ q := by
      by_cases h : x = q
      · exact ⟨y,hy,fun eq => hne (by rw [eq,← h]; exact .start hx.1)⟩
      · exact ⟨x,hx,h⟩
    obtain ⟨z,hz,nz⟩ := other
    obtain ⟨_,nb,i,hi,d⟩ := newStone hw hz
    have poss : Possible w z := ⟨v,hv,hz⟩
    obtain ⟨lt,pos⟩ := low z (closed _ (stays i hi) _ d nb nz) (undominated hw poss)
    have recEq := rankZero poss
    omega
  · omega
termination_by rank q

theorem noWhite : False := by
  obtain ⟨p,hp⟩ := hw.2.1
  obtain ⟨x,y,a,b,h⟩ := (hw.2.2 p hp).2
  have s : Possible w x := ⟨_,hp,a⟩
  have t : Possible w y := ⟨_,hp,b⟩
  apply h
  rcases finalPair x y (undominated hw s) (undominated hw t)
    (rankZero hw s) (rankZero hw t) with eq|e
  · subst y; exact .start a.1
  · exact .step (.start a.1) e b.1

omit hw in
theorem upper : Perfect board ∧ Count board = 56 :=
  ⟨⟨blackSafe,fun _ h => noWhite h⟩,count56⟩
end Go13
namespace Go13
def diagram := (include_str "q_56.txt").toList.filter (fun c => c == 'B' || c == '.')
theorem board_matches_file :
    diagram.length = 169 ∧ ∀ p : Pt, (board p ↔ diagram[p.val]? = some 'B') := by
  native_decide
end Go13
