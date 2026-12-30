module
public import Pairing

/-! # The individual diameter and the recurrence
The chain contraction and sharp clique coefficients apply to either
orientation of the bipartition, without further hypotheses. -/
@[expose] public section
namespace Cereceda
variable {n r : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool}

theorem tree_split (ht : T.IsTree) : ∃ s, SplitSide T s := by
  let c := ht.coloringTwo
  refine ⟨fun i => decide ((c i).val = 0),?_⟩
  intro i j e eq
  have h : c i ≠ c j := c.valid e
  simp only [decide_eq_decide] at eq
  omega

theorem positive_sides (hn : 2 ≤ n) (ht : T.IsTree) (hs : SplitSide T s) :
    1 ≤ partSize s ∧ 1 ≤ n-partSize s := by
  obtain ⟨i,j,_,hi,hj⟩ := oriented_edge hs (has_edge hn ht)
  have hb := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun w => s w = true)
  rw [Finset.card_univ,Fintype.card_fin] at hb
  have lo : 0 < (Finset.univ.filter fun w => ¬s w = true).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [hi]⟩⟩
  exact ⟨Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩,
    by unfold partSize; omega⟩

theorem normalize_tree (hn : 2 ≤ n) (ht : T.IsTree) (hr : 1 ≤ r) (hs : SplitSide T s) :
    Normalization T s r := by
  obtain ⟨ha,hb⟩ := positive_sides hn ht hs
  exact normalization ht hs (has_edge hn ht) hr (Pairing.contraction r ha hb)

theorem tree_score (hn : 2 ≤ n) (ht : T.IsTree) (hr : 1 ≤ r) (hs : SplitSide T s) :
    Diameter T r (score (values T s) r) :=
  score_exact hn ht hr hs (normalize_tree hn ht hr hs)

theorem tree_recurrence (hn : 2 ≤ n) (ht : T.IsTree) (hr : 3 ≤ r) :
    ∀ d, Diameter T r d ↔ Diameter T (r+2) (d+3) := by
  obtain ⟨s,hs⟩ := tree_split ht
  exact recurrence hn ht hr hs (normalize_tree hn ht (by omega) hs)
    (normalize_tree hn ht (by omega) hs)

def Remaining (T : SimpleGraph (Fin n)) : Prop :=
  ∃ s : Fin n → Bool, SplitSide T s ∧
    (Star T → ∀ r, 1 ≤ r → ∀ m, Bounded T r m ↔ leafBudget (n-1) r m) ∧
    LowerProfiles T s ∧ UpperProfiles T s

theorem classification (hn : 5 ≤ n) (hr : 1 ≤ r)
    (assumptions : ∀ G : SimpleGraph (Fin n), G.IsTree → Remaining G) :
    ExactExtrema n r := by
  apply extrema hn hr
  intro G ht
  obtain ⟨s,hs,rest⟩ := assumptions G ht
  exact ⟨s,hs,fun _ hr' => normalize_tree (by omega) ht hr' hs,rest⟩

end Cereceda
