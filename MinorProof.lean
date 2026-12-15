import MinorData
import LabelRows
namespace Go13.Encode
open Go13
variable {b : Colour} {k : Nat} {a : Val}
def GateValues (k : Nat) (b : Colour) (a : Val) :=
  ∀ g < 3357, a (minorVar k g) = true ↔ ∀ t ∈ targets g, b t

theorem minor_ok (hp : Perfect b) (base : Basic b a) (values : GateValues k b a)
    (m : Minor) (cert : validMinor m = true) : ok a (minorRow k m) := by
  rw [minorRow,disj,disj]
  by_cases denied : ok a (m.core.map (fun x => neg (B x)))
  · exact .inl (.inl denied)
  by_cases edge : ok a (m.bd.map B)
  · exact .inl (.inr edge)
  right
  have black (x) (hx : x ∈ m.core) : b x := by
    by_contra n
    exact denied ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,(neg_iff _).mpr (mt (stone_ok base x).mp n)⟩
  have empty := (no_stone base m.bd).mp edge
  let p := m.core.headD 0
  simp only [validMinor,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,
    decide_eq_true_eq,nextTo_eq,nb_iff,List.any_eq_true,Bool.or_eq_true] at cert
  obtain ⟨⟨⟨start,ids⟩,core⟩,bd⟩ := cert
  have bp : b p := black p start
  have join (x) (hx : x ∈ m.core) : Path b p x :=
    spread_ok bp black 4 x (core x hx).1
  have inside {x} (h : Path b p x) : x ∈ m.core := by
    induction h with
    | start => exact start
    | @step x y _ e t ih =>
      rcases (core x ih).2 y e with u|v
      · exact u
      · exact (empty y v t).elim
  have outer {x} (h : border (Path b p) x) : x ∈ m.bd := by
    obtain ⟨n,y,t,e⟩ := h
    exact ((core y (inside t)).2 x e).resolve_left (fun u => n (join x u))
  have on_edge (x) (hx : x ∈ m.bd) : border (Path b p) x := by
    obtain ⟨u,hu,e⟩ := (bd x hx).1
    exact ⟨fun t => empty x hx t.last,u,join u hu,e⟩
  obtain ⟨z,gate,far⟩ := black_clause hp bp m.drop
  have hz := outer gate.1
  have reach := spread_ok gate.1 on_edge 4
  have l := (bd z hz).2
  simp only [links,Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,
    List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_eq] at l
  rcases l with bad|⟨g,mg,okg⟩
  · exact (far (reach _ bad).rev).elim
  refine ⟨_,List.mem_map.mpr ⟨g,mg,rfl⟩,(values g (ids g mg)).mpr ?_⟩
  intro t ht
  obtain ⟨⟨n,v⟩,u,hu,e⟩ := okg t ht
  exact gate.2 u (reach u hu) t e (fun h => (Bool.eq_false_iff.mp n) (List.contains_iff_mem.mpr (inside h)))
    (fun h => (Bool.eq_false_iff.mp v) (List.contains_iff_mem.mpr (outer h)))

theorem small_ok (hp : Perfect b) (base : Basic b a) (values : GateValues k b a) :
    good a (smallRows k) := by
  apply flat
  intro i hi
  have h := List.all_eq_true.mp check_minor i hi
  cases i with
  | inl g =>
    have t : g < 3357 := of_decide_eq_true h
    apply gate_ok
    rw [map_ok base]
    exact values g t
  | inr m => exact one.mpr (minor_ok hp base values m h)
end Go13.Encode
