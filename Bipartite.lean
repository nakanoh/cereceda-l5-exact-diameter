module
public import Classification

/-! # Passing to a spanning tree preserves every endpoint distance
A lift on the tree of a proper colouring of the larger graph differs
from a global lift by a constant. Two-colour gates persist because the
bipartition of the spanning tree is unique. -/
@[expose] public section
namespace Cereceda.Bipartite
open Height Gates
variable {n r m : ℕ} {G T : SimpleGraph (Fin n)} {s : Fin n → Bool}
variable {x y : State r (Fin n)}

theorem extend_slope (ht : T.IsTree) (le : T ≤ G) (hl : Lifts G)
    {h : Fin n → ℤ} (hh : Slope T h) (hp : IsProper G (tone h)) : Slope G h := by
  obtain ⟨k,hk,eq⟩ := hl _ hp
  have diff {i j : Fin n} (p : T.Walk i j) : h i-k i = h j-k j := by
    induction p with
    | nil => rfl
    | @cons i j l e _ ih =>
      have a := hh e
      have b := hk (le e)
      have c := (same_tone i).mp (congrFun eq i)
      have d := (same_tone j).mp (congrFun eq j)
      omega
  intro i j e
  have := diff (ht.connected i j).some
  have := hk e
  omega

theorem extend_fixed (ht : T.IsTree) (le : T ≤ G) (hl : Lifts G)
    (hx : IsProper (join r G) x) (hy : IsProper (join r G) y)
    (f : FrozenBound T x y m) : FrozenBound G x y m := by
  obtain ⟨eq,p,h,k,z,a,b,c,u,v,l⟩ := f
  exact ⟨eq,p,h,k,z,extend_slope ht le hl a (u.symm ▸ proper_read p hx rfl),
    extend_slope ht le hl b (v.symm ▸ proper_read p hy eq),c,u,v,l⟩

theorem join_le (r : ℕ) (le : T ≤ G) : join r T ≤ join r G := by
  rintro (i|i) (j|j) a
  · exact a
  · trivial
  · trivial
  · exact le a

theorem via_tree (hn : 2 ≤ n) (hc : G.Connected) (hs : SplitSide G s)
    (hm : Mixing G 3) (ht : T.IsTree) (le : T ≤ G)
    (hx : IsProper (join r G) x) (hy : IsProper (join r G) y) :
    ReachableIn (join r G) x y m ↔ ReachableIn (join r T) x y m := by
  constructor
  · rintro ⟨f,a,b,c,d⟩
    exact ⟨f,a,b,fun i u v e => c i u v (join_le r le e),d⟩
  have st : SplitSide T s := fun i j e => hs i j (le e)
  obtain ⟨u,v,e,hu,hv⟩ := oriented_edge st (has_edge hn ht)
  have x' : IsProper (join r T) x := fun i j p => hx i j (join_le r le p)
  have y' : IsProper (join r T) y := fun i j p => hy i j (join_le r le p)
  have lift := (lifts_iff hc hs).mpr hm
  have gate (a : State r (Fin n)) (ga : Gate T a) : Gate G a := by
    have b := realize_gate (place_inj ga e) (le e) hs hu hv
    rwa [realize_place (aligned ht.connected ga e st hu)] at b
  rw [join_toll ht x' y' e st hu,bipartite_toll hc hm hx hy (le e) hs hu]
  rintro (f|⟨ne,a,b,i,k,ga,gb,p,q,mx⟩)
  · exact .inl (extend_fixed ht le lift hx hy f)
  have u' := gate a ga
  have v' := gate b gb
  exact .inr ⟨ne,a,b,i,k,u',v',extend_fixed ht le lift hx u'.1 p,
    extend_fixed ht le lift v'.1 hy q,mx⟩

theorem bounded (hn : 2 ≤ n) (hc : G.Connected) (hs : SplitSide G s)
    (hm : Mixing G 3) (ht : T.IsTree) (le : T ≤ G) (d : Bounded T r m) :
    Bounded G r m := fun x y hx hy =>
  (via_tree hn hc hs hm ht le hx hy).mpr (d x y
    (fun i j e => hx i j (join_le r le e)) (fun i j e => hy i j (join_le r le e)))

theorem upper (hn : 5 ≤ n) (hr : 1 ≤ r) (hc : G.Connected) (hs : SplitSide G s)
    (hm : Mixing G 3) : ∃ d ≤ high n r, Diameter G r d := by
  obtain ⟨T,le,ht⟩ := hc.exists_isTree_le
  obtain ⟨m,hd,_,h,_⟩ := sharp_tree hn ht hr
  have ex : ∃ j, Bounded G r j := ⟨m,bounded (by omega) hc hs hm ht le hd.1⟩
  classical
  exact ⟨Nat.find ex, (Nat.find_min' ex (bounded (by omega) hc hs hm ht le hd.1)).trans h,
    Nat.find_spec ex,fun _ b => Nat.find_min' ex b⟩

theorem necessary (hn : 5 ≤ n) (hr : 1 ≤ r) (hc : G.Connected) (hs : SplitSide G s)
    (hm : Mixing G 3) (hd : Diameter G r (high n r)) (ht : T.IsTree) (le : T ≤ G) :
    MaximumShape T r := by
  obtain ⟨m,d,_,h,_,eq⟩ := sharp_tree hn ht hr
  exact eq.mp (Nat.le_antisymm h (hd.2 m (bounded (by omega) hc hs hm ht le d.1)))

theorem attained (hn : 5 ≤ n) (hr : 1 ≤ r) :
    ∃ (G : SimpleGraph (Fin n)) (s : Fin n → Bool),
      G.Connected ∧ SplitSide G s ∧ Mixing G 3 ∧ Diameter G r (high n r) := by
  obtain ⟨G,ht,d⟩ := high_attained hn hr
  obtain ⟨s,hs⟩ := tree_split ht
  exact ⟨G,s,ht.connected,hs,fun _ _ => connected_three ht,d⟩

end Cereceda.Bipartite
