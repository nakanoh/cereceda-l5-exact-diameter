module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
The first two definitions follow FormalConjectures/Wikipedia/CerecedaConjecture.lean
at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63, Copyright 2026 The Formal
Conjectures Authors, Apache-2.0. The join and least-bound predicate are local.
-/
@[expose] public section
namespace Cereceda

variable {V : Type*}

def IsProper (G : SimpleGraph V) {ℓ : ℕ} (α : V → Fin ℓ) : Prop :=
  ∀ u v, G.Adj u v → α u ≠ α v

def ReachableIn (G : SimpleGraph V) {ℓ : ℕ} (α β : V → Fin ℓ) (m : ℕ) : Prop :=
  ∃ f : Fin (m + 1) → V → Fin ℓ, f 0 = α ∧ f (Fin.last m) = β ∧ (∀ i, IsProper G (f i)) ∧
    ∀ i : Fin m, ∀ u v, f i.castSucc u ≠ f i.succ u → f i.castSucc v ≠ f i.succ v → u = v

def join (r : ℕ) (T : SimpleGraph V) : SimpleGraph (Fin r ⊕ V) where
  Adj x y := match x,y with
    | .inl i, .inl j => i ≠ j
    | .inr u, .inr v => T.Adj u v
    | _, _ => True
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact Ne.symm h
    · trivial
    · trivial
    · exact T.symm.symm _ _ h
  loopless := by
    constructor
    intro x
    cases x
    · exact fun h => h rfl
    · exact T.loopless.irrefl _

def Bounded (T : SimpleGraph V) (r m : ℕ) : Prop :=
  ∀ α β : Fin r ⊕ V → Fin (r+3), IsProper (join r T) α → IsProper (join r T) β →
    ReachableIn (join r T) α β m

def Diameter (T : SimpleGraph V) (r m : ℕ) : Prop :=
  Bounded T r m ∧ ∀ k, Bounded T r k → m ≤ k

theorem Diameter.unique {T : SimpleGraph V} {r m k : ℕ}
    (hm : Diameter T r m) (hk : Diameter T r k) : m = k :=
  Nat.le_antisymm (hm.2 k hk.1) (hk.2 m hm.1)

end Cereceda
