module
public import Arithmetic
public import Profiles

/-! # The two-colour leaf calculation of metric §5
Move the centre into the clique and let m be the number of leaves.
x and y count the leaves needing a change to get to label zero.
The four options enumerate the two monochromatic endpoints on each side. -/
@[expose] public section
namespace Cereceda

def leafCost (m t x y : ℕ) :=
  min (min (x+slot t m 0 0+y) (x+m+(m-y)))
      (min (m-x+m+y) (m-x+slot t m 1 1+(m-y)))

def leafBudget (m r d : ℕ) : Prop :=
  m ≤ d ∧ ∀ t x y, t ≤ 2 → x ≤ m → y ≤ m → C (r+1) t + leafCost m t x y ≤ d

theorem leaf_upper {m t x y r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r)
    (ht : t ≤ 2) (hx : x ≤ m) (hy : y ≤ m) :
    C (r+1) t + leafCost m t x y ≤ low (m+1) r := by
  have h : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases h with rfl|rfl|rfl <;> simp [C,leafCost,low,H,slot] <;> omega

theorem leaf_balanced (m : ℕ) : leafCost m 2 (m/2) (m/2) = 2*m := by
  simp [leafCost,slot]
  omega

theorem leaf_iff {m r d : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    leafBudget m r d ↔ low (m+1) r ≤ d := by
  constructor
  · intro h
    have h2 := h.2 2 (m/2) (m/2) le_rfl (by omega) (by omega)
    rw [leaf_balanced] at h2
    unfold low H
    unfold C at h2
    omega
  · intro h
    refine ⟨?_,fun t x y ht hx hy => (leaf_upper hm hr ht hx hy).trans h⟩
    unfold low at h
    omega

theorem star_value {n r : ℕ} {T : SimpleGraph (Fin n)} (hn : 3 ≤ n) (hr : 1 ≤ r)
    (exchange : ∀ m, Bounded T r m ↔ leafBudget (n-1) r m) : Diameter T r (low n r) := by
  have rule (m : ℕ) : Bounded T r m ↔ low n r ≤ m := by
    rw [exchange,leaf_iff (by omega) hr, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact ⟨(rule _).mpr le_rfl,fun m => (rule m).mp⟩

end Cereceda
