module
public import Model

/-! # Labelled witnesses for the extremal classes
Every non-root vertex has a parent of smaller index. The families below are
predicates up to graph isomorphism, including the small exceptional trees.
-/

@[expose] public section
namespace Cereceda
open SimpleGraph
variable {n : ℕ}

def parentGraph (n : ℕ) (p : ℕ → ℕ) : SimpleGraph (Fin n) where
  Adj x y := (x.val < y.val ∧ p y.val = x.val) ∨ (y.val < x.val ∧ p x.val = y.val)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => h.elim (fun k => (lt_irrefl x.val) k.1) (fun k => (lt_irrefl x.val) k.1)⟩

theorem parent_tree (hn : 0 < n) (p : ℕ → ℕ) (hp : ∀ i, 0 < i → i < n → p i < i) :
    (parentGraph n p).IsTree := by
  let z : Fin n := ⟨0, hn⟩
  let pred (v : Fin n) : Fin n := if hv : 0 < v.val then
    ⟨p v, lt_trans (hp v hv v.isLt) v.isLt⟩ else z
  have step (v : Fin n) (h : 0 < v.val) : (parentGraph n p).Adj (pred v) v := by
    left
    simp only [pred, dite_eq_left h]
    exact ⟨hp _ h v.isLt,trivial⟩
  have root (k : ℕ) : ∀ v : Fin n, v.val = k → (parentGraph n p).Reachable z v := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rintro v rfl
      by_cases hv : 0 < v.val
      · have less : (pred v).val < v.val := by
          simp only [pred, dite_eq_left hv]
          exact hp _ hv v.isLt
        exact (ih _ less _ rfl).trans (step v hv).reachable
      · have e : v = z := Fin.ext (Nat.eq_zero_of_not_pos hv)
        rw [e]
  have : Nonempty (Fin n) := ⟨z⟩
  have con : (parentGraph n p).Connected :=
    ⟨fun v w => (root _ v rfl).symm.trans (root _ w rfl)⟩
  refine isTree_iff_connected_and_card.mpr ⟨con,le_antisymm ?_
    con.card_vert_le_card_edgeSet_add_one⟩
  classical
  let edges := (Finset.univ.erase z).image fun v => s(pred v,v)
  have sub : (parentGraph n p).edgeFinset ⊆ edges := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeSet] at he
      rcases he with ⟨h,e⟩|⟨h,e⟩
      · have hy : 0 < y.val := Nat.zero_lt_of_lt h
        have ep : pred y = x := by apply Fin.ext; simp [pred, hy, e]
        have nz : y ≠ z := fun a => (ne_of_gt hy) (congrArg Fin.val a)
        exact Finset.mem_image.mpr ⟨y,Finset.mem_erase.mpr ⟨nz, Finset.mem_univ _⟩,by rw [ep]⟩
      · have hx : 0 < x.val := Nat.zero_lt_of_lt h
        have ep : pred x = y := by apply Fin.ext; simp [pred, hx, e]
        have nz : x ≠ z := fun a => (ne_of_gt hx) (congrArg Fin.val a)
        exact Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨nz, Finset.mem_univ _⟩,
          by rw [ep]; exact Sym2.eq_swap⟩
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin] at le
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

def Star (T : SimpleGraph (Fin n)) := Nonempty (T ≃g parentGraph n (fun _ => 0))
def Path (T : SimpleGraph (Fin n)) := Nonempty (T ≃g parentGraph n (fun i => i-1))
def forkParent (n i : ℕ) := if i + 1 = n then 1 else i - 1
def Fork (T : SimpleGraph (Fin n)) := Nonempty (T ≃g parentGraph n (forkParent n))

/-- Indices 1, 2 are the two hubs. Each has k leaves. The optional last leaf meets 0. -/
def twinParent (k i : ℕ) :=
  if i ≤ 2 then 0 else if i ≤ k+2 then 1 else if i ≤ 2*k+2 then 2 else 0

def Twin (T : SimpleGraph (Fin n)) : Prop :=
  ∃ k s : ℕ, 1 ≤ k ∧ s ≤ 1 ∧ n = 2*k+3+s ∧ Nonempty (T ≃g parentGraph n (twinParent k))

def DoubleSix (T : SimpleGraph (Fin n)) : Prop :=
  n = 6 ∧ Nonempty (T ≃g parentGraph n (fun i => if i ≤ 3 then 0 else 1))

/-- At order seven, the arms at vertex 0 have lengths 1,1,1,3 or 1,2,3. -/
def Seven (T : SimpleGraph (Fin n)) : Prop :=
  n = 7 ∧ (Nonempty (T ≃g parentGraph n (fun i => if i ≤ 4 then 0 else i-1)) ∨
    Nonempty (T ≃g parentGraph n (fun i => if i ≤ 2 ∨ i = 4 then 0 else i-1)))

def MaxOne (T : SimpleGraph (Fin n)) : Prop :=
  (n = 5 ∧ Fork T) ∨ (6 ≤ n ∧ Path T) ∨ DoubleSix T ∨ Seven T
def MaxTwo (T : SimpleGraph (Fin n)) : Prop := Path T ∨ (n%4 = 1 ∧ Fork T)
def MaxMany (T : SimpleGraph (Fin n)) : Prop := Path T ∨ (n%4 = 0 ∧ Fork T)
def MinimumShape (T : SimpleGraph (Fin n)) (r : ℕ) : Prop := Star T ∨ (r = 1 ∧ Twin T)
def MaximumShape (T : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  if r = 1 then MaxOne T else if r = 2 then MaxTwo T else MaxMany T

theorem exists_min_shape (hn : 5 ≤ n) (r : ℕ) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ MinimumShape T r :=
  ⟨_,parent_tree (by omega) (fun _ => 0) (fun _ h _ => h),Or.inl ⟨Iso.refl⟩⟩

theorem exists_max_shape (hn : 5 ≤ n) (r : ℕ) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ MaximumShape T r := by
  by_cases h : r = 1 ∧ n = 5
  · refine ⟨_,parent_tree (by omega) (forkParent n) ?_, ?_⟩
    · intro i hi hj
      unfold forkParent
      split <;> omega
    · simp only [MaximumShape,h.1, ite_true]
      exact Or.inl ⟨h.2,⟨Iso.refl⟩⟩
  refine ⟨_,parent_tree (by omega) (fun i => i-1) (by intros; omega), ?_⟩
  unfold MaximumShape
  split
  · exact Or.inr (Or.inl ⟨by omega,⟨Iso.refl⟩⟩)
  split <;> exact Or.inl ⟨Iso.refl⟩
end Cereceda
