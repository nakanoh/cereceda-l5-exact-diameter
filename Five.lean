module
public import Results

/-! # Two marked colours at order five
A non-star has a bipartition of sizes two and three. The two vertices on
the small side share a neighbour, and the remaining two attachments
distinguish the path from the fork. -/
@[expose] public section
namespace Cereceda
open Finset Centroid SimpleGraph
variable {T : SimpleGraph (Fin 5)} {s : Fin 5 → Bool}

namespace Five

def place (a b c d e i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | _ => e

theorem ordered (ht : T.IsTree) (l a m b r : Fin 5)
    (all : ∀ i, i = l ∨ i = a ∨ i = m ∨ i = b ∨ i = r)
    (la : T.Adj l a) (am : T.Adj a m) (mb : T.Adj m b)
    (tail : T.Adj b r ∨ T.Adj a r) : MaxTwo T := by
  let f := place l a m b r
  have sur : Function.Surjective f := by
    intro i
    rcases all i with e|e|e|e|e
    · exact ⟨0,e.symm⟩
    · exact ⟨1,e.symm⟩
    · exact ⟨2,e.symm⟩
    · exact ⟨3,e.symm⟩
    · exact ⟨4,e.symm⟩
  let e := Equiv.ofBijective f ((Finite.surjective_iff_bijective).mp sur)
  have iso (p : ℕ → ℕ) (hp : ∀ i, 0 < i → i < 5 → p i < i)
      (last : Fin 5) (h : T.Adj (f last) r)
      (edge : ∀ i j : Fin 5, i.val < j.val → p j.val = i.val →
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = last ∧ j = 4)) :
      Nonempty (T ≃g parentGraph 5 p) := by
    have sub (i j : Fin 5) (hi : i.val < j.val) (hj : p j.val = i.val) :
        T.Adj (f i) (f j) := by
      rcases edge i j hi hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact la
      · exact am
      · exact mb
      · exact h
    have le : parentGraph 5 p ≤ T.comap e := by
      intro i j t
      rcases t with ⟨x,y⟩|⟨x,y⟩
      · exact sub i j x y
      · exact (sub j i x y).symm
    have tr : (T.comap e).IsTree := (Iso.comap e T).isTree_iff.mpr ht
    have con := (parent_tree (by decide : 0 < 5) p hp).connected
    have eq := le_antisymm le ((isTree_iff_minimal_connected.mp tr).2 con le)
    rw [eq]
    exact ⟨(Iso.comap e T).symm⟩
  rcases tail with t|t
  · exact .inl (iso (fun i ↦ i-1) (by intros; omega) 3 t (by decide))
  exact .inr ⟨rfl, iso (forkParent 5) (by intros; unfold forkParent; split <;> omega)
    1 t (by decide)⟩

theorem common (ht : T.IsTree) (hs : SplitSide T s) {a b : Fin 5} (ab : a ≠ b)
    (small : ∀ i, s i = true ↔ i = a ∨ i = b) : ∃ m, T.Adj a m ∧ T.Adj m b := by
  have ha := (small a).mpr (.inl rfl)
  have hb := (small b).mpr (.inr rfl)
  by_contra! no
  have walk {i j : Fin 5} (p : T.Walk i j) :
      j = a ∨ T.Adj a j → i = a ∨ T.Adj a i := by
    induction p with
    | nil => exact id
    | @cons i j k edge _ ih =>
      intro h
      rcases ih h with rfl|adj
      · exact .inr edge.symm
      have hj : s j ≠ true := by rw [←ha]; exact hs j _ adj.symm
      have hi := hs i j edge
      have si : s i = true := by cases eq : s j <;> simp_all
      rcases (small i).mp si with t|rfl
      · exact .inl t
      exact False.elim (no j adj edge.symm)
  rcases walk (ht.connected b a).some (.inl rfl) with e|e
  · exact ab e.symm
  exact hs _ _ e (ha.trans hb.symm)

theorem shape (ht : T.IsTree) (hs : SplitSide T s) (part : partSize s = 2) :
    MaxTwo T := by
  unfold partSize at part
  obtain ⟨a,b,ab,p⟩ := card_eq_two.mp part
  have small (i : Fin 5) : s i = true ↔ i = a ∨ i = b := by
    simpa using (Finset.ext_iff.mp p i)
  obtain ⟨m,am,mb⟩ := common ht hs ab small
  have sm : m ∈ sideB s := by
    apply mem_filter.mpr
    exact ⟨mem_univ _,fun hm ↦ hs _ _ am (((small a).mpr (.inl rfl)).trans hm.symm)⟩
  have card : ((sideB s).erase m).card = 2 := by
    have cnt := side_count s
    unfold partSize at cnt
    rw [card_erase_of_mem sm]
    omega
  obtain ⟨l,r,_,eq⟩ := card_eq_two.mp card
  have big (i : Fin 5) : i ≠ m ∧ s i ≠ true ↔ i = l ∨ i = r := by
    simpa [sideB] using (Finset.ext_iff.mp eq i)
  have all (i : Fin 5) : i = l ∨ i = a ∨ i = m ∨ i = b ∨ i = r := by
    have := small i
    have := big i
    grind
  have attach (i : Fin 5) (hi : i = l ∨ i = r) : T.Adj i a ∨ T.Adj i b := by
    have si := ((big i).mpr hi).2
    obtain ⟨j,ij⟩ := ht.connected.preconnected.exists_adj_of_nontrivial i
    have ne := hs i j ij
    have sj : s j = true := by cases h : s i <;> simp_all
    rcases (small j).mp sj with rfl|rfl
    · exact .inl ij
    exact .inr ij
  have end' := attach r (.inr rfl)
  rcases attach l (.inl rfl) with la|lb
  · exact ordered ht l a m b r all la am mb (end'.symm.imp Adj.symm Adj.symm)
  apply ordered ht l b m a r _ lb mb.symm am.symm (end'.imp Adj.symm Adj.symm)
  intro i
  have := all i
  tauto

end Five

theorem five_two_necessary (ht : T.IsTree) (hs : SplitSide T s)
    (e : F T s 2 = U2 5) : MaxTwo T := by
  have ns : ¬Star T := by
    intro st
    obtain ⟨_,hub⟩ := StarProof.has_hub (by decide) st
    have t := StarProof.F_bound ht hub hs (by decide) 2 (by decide)
    rw [e] at t
    exact (by decide : ¬U2 5 ≤ StarProof.cap (5-1) 2) t
  obtain ⟨a,b⟩ := parts_two (by decide) ht ns hs
  have cnt := side_count s
  by_cases sm : partSize s = 2
  · exact Five.shape ht hs sm
  have flip : SplitSide T (fun i ↦ !(s i)) := by
    intro i j h
    simpa using hs i j h
  apply Five.shape ht flip
  have card : partSize (fun i ↦ !(s i)) = (sideB s).card := by
    simp [partSize,sideB]
  omega

end Cereceda
