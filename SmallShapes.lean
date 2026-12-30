module
public import Results

/-! # Trees of orders two to four

If a tree is not a star then every vertex starts a path of length two.
Starting again from the middle vertex gives four consecutive distinct vertices.
At order four these edges already form a spanning tree.
-/
@[expose] public section
namespace Cereceda
open Centroid SimpleGraph

theorem two_adj_iff {T : SimpleGraph (Fin 2)} (ht : T.IsTree) (u v : Fin 2) :
    T.Adj u v ↔ u ≠ v := by
  refine ⟨fun adj => adj.ne,fun ne => ?_⟩
  obtain ⟨w,uw⟩ := ht.connected.preconnected.exists_adj_of_nontrivial u
  have : w = v := by have := uw.ne; omega
  exact this ▸ uw

theorem three_star {T : SimpleGraph (Fin 3)} (ht : T.IsTree) : Star T := by
  by_contra ns
  obtain ⟨s,hs⟩ := tree_split ht
  obtain ⟨l,r⟩ := parts_two (by decide) ht ns hs
  have := side_count s
  omega

namespace SmallShapes
variable {n : ℕ} {T : SimpleGraph (Fin n)}

theorem extend (ht : T.IsTree) (ns : ¬Star T) (o : Fin n) :
    ∃ a b, T.Adj o a ∧ T.Adj a b ∧ b ≠ o := by
  by_contra! no
  have near {i j : Fin n} (p : T.Walk i j) :
      j = o ∨ T.Adj o j → i = o ∨ T.Adj o i := by
    induction p with
    | nil => exact id
    | @cons u v w edge _ ih =>
      intro hw
      rcases ih hw with rfl|ov
      · exact .inr edge.symm
      · exact .inl (no v u ov edge.symm)
  apply ns
  apply star_of_singleton ht o
  intro i j ij
  rcases near (ht.connected i o).some (.inl rfl) with e|oi
  · exact .inl e
  exact .inr (no i j oi ij)

theorem chain (ht : T.IsTree) (ns : ¬Star T) (o : Fin n) :
    ∃ a b c d, T.Adj a b ∧ T.Adj b c ∧ T.Adj c d ∧ a ≠ c ∧ b ≠ d ∧ a ≠ d := by
  obtain ⟨b,p,ob,bp,po⟩ := extend ht ns o
  obtain ⟨c,d,bc,cd,db⟩ := extend ht ns b
  obtain ⟨a,ab,ac⟩ : ∃ a, T.Adj a b ∧ a ≠ c := by
    by_cases oc : o = c
    · exact ⟨p,bp.symm,oc ▸ po⟩
    exact ⟨o,ob,oc⟩
  refine ⟨a,b,c,d,ab,bc,cd,ac,db.symm,?_⟩
  obtain ⟨s,hs⟩ := tree_split ht
  have x := hs _ _ ab
  have y := hs _ _ bc
  have z := hs _ _ cd
  intro ad
  subst d
  cases ha : s a <;> cases hb : s b <;> cases hc : s c <;> simp_all

def order (a b c d i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | _ => d

theorem span {G : SimpleGraph (Fin 4)} (ht : G.IsTree) (a b c d : Fin 4)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ac : a ≠ c) (bd : b ≠ d) (ad : a ≠ d) : Path G := by
  let f := order a b c d
  have all (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 :=
    (by decide : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3) i
  have inj : Function.Injective f := by
    have x := ab.ne
    have y := bc.ne
    have z := cd.ne
    intro i j h
    rcases all i with rfl|rfl|rfl|rfl <;> rcases all j with rfl|rfl|rfl|rfl <;>
      first | rfl | contradiction | (symm at h; contradiction)
  let e := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
  have step (i j : Fin 4) (lt : i.val < j.val) (eq : j.val-1 = i.val) :
      G.Adj (f i) (f j) := by
    have alt : (i=0 ∧ j=1) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=3) := by omega
    rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ab
    · exact bc
    · exact cd
  have le : parentGraph 4 (fun i => i-1) ≤ G.comap e := by
    intro i j edge
    rcases edge with ⟨l,m⟩|⟨l,m⟩
    · exact step i j l m
    exact (step j i l m).symm
  have tr : (G.comap e).IsTree := (Iso.comap e G).isTree_iff.mpr ht
  have con := (parent_tree (by decide : 0 < 4) (fun i => i-1) (by intros; omega)).connected
  have eq := le_antisymm le ((isTree_iff_minimal_connected.mp tr).2 con le)
  unfold Path
  rw [eq]
  exact ⟨(Iso.comap e G).symm⟩
end SmallShapes

theorem four_path_of_not_star {T : SimpleGraph (Fin 4)} (ht : T.IsTree)
    (ns : ¬Star T) : Path T := by
  obtain ⟨a,b,c,d,ab,bc,cd,ac,bd,ad⟩ := SmallShapes.chain ht ns 0
  exact SmallShapes.span ht a b c d ab bc cd ac bd ad

theorem four_star_or_path {T : SimpleGraph (Fin 4)} (ht : T.IsTree) :
    Star T ∨ Path T :=
  or_iff_not_imp_left.mpr (four_path_of_not_star ht)


/-- The two end edges of a path on four vertices have no common vertex. -/
theorem four_not_star_of_path {T : SimpleGraph (Fin 4)} (hp : Path T) : ¬Star T := by
  rintro st
  obtain ⟨o,hub⟩ := StarProof.has_hub (by decide) st
  obtain ⟨e⟩ := hp
  have pair (i j : Fin 4) (lt : i.val < j.val) (adj : j.val-1 = i.val) :
      i = e o ∨ j = e o := by
    have edge : T.Adj (e.symm i) (e.symm j) :=
      e.symm.map_rel_iff.mpr (.inl ⟨lt,adj⟩)
    rcases (hub _ _).mp edge with ⟨h,_⟩|⟨_,h⟩
    · left
      rw [← h,RelIso.apply_symm_apply]
    · right
      rw [← h,RelIso.apply_symm_apply]
  have := pair 0 1 (by decide) rfl
  have := pair 2 3 (by decide) rfl
  omega

theorem four_path_iff {T : SimpleGraph (Fin 4)} (ht : T.IsTree) :
    Path T ↔ ¬Star T :=
  ⟨four_not_star_of_path,four_path_of_not_star ht⟩

end Cereceda
