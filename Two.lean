module
public import Profiles

/-! # Two exchanged colours
The only unmarked label is 2. The doubled minimum is charged one
additional unit exactly when the two choices have unequal costs.
All averaging inequalities below are integral. -/
@[expose] public section
namespace Cereceda

def penalty (p q : ℕ) := 2*min p q + if p = q then 0 else 1

def potential (f : Vector6) :=
  penalty (f .d20) (f .d21) + penalty (f .d02) (f .d12)

theorem fixed_part {p q u v w L : ℕ} (h1 : L ≤ p+(w+1)+u) (h2 : L ≤ q+(w+1)+v)
    (h3 : L ≤ p+w+v) (h4 : L ≤ q+w+u) :
    2*L ≤ 2*w+penalty p q + penalty u v := by
  unfold penalty
  split_ifs <;> omega

theorem two_average (f g : Vector6) (a b : ℕ) :
    4*best a b 2 f g ≤ 2*(a+b)+potential f+potential g := by
  have ha : 2*best a b 2 f g ≤ 2*b + penalty (f .d20) (f .d21) + penalty (g .d20) (g .d21) := by
    apply fixed_part
    · simpa [K,slot,Door.left,Door.right] using best_le a b 2 f g .d20 .d20
    · simpa [K,slot,Door.left,Door.right] using best_le a b 2 f g .d21 .d21
    · simpa [K,slot,Door.left,Door.right] using best_le a b 2 f g .d20 .d21
    · simpa [K,slot,Door.left,Door.right] using best_le a b 2 f g .d21 .d20
  have hb : 2*best a b 2 f g ≤ 2*a + penalty (f .d02) (f .d12) + penalty (g .d02) (g .d12) := by
    apply fixed_part
    · exact best_le a b 2 f g .d02 .d02
    · exact best_le a b 2 f g .d12 .d12
    · exact best_le a b 2 f g .d02 .d12
    · exact best_le a b 2 f g .d12 .d02
  unfold potential
  omega

def TwoBound (a b m : ℕ) (f g : Vector6) : Prop :=
  2*(a+b)+potential f+potential g < 4*(m+1) ∨
  ∃ u v, f u+K a b 2 u v+g v ≤ m

theorem two_bound {f g : Vector6} {a b m : ℕ} (h : TwoBound a b m f g) :
    best a b 2 f g ≤ m := by
  rcases h with h|⟨u,v,h⟩
  · have := two_average f g a b
    omega
  exact (best_le a b 2 f g u v).trans h

theorem common_zero {f g : Vector6} {a b m : ℕ} {u v : Door}
    (h : f u+f v+g u+g v ≤ 2*m+1) : best a b 0 f g ≤ m := by
  have same (w : Door) : K a b 0 w w = 0 := by
    cases w <;> simp [K,slot,Door.left,Door.right]
  have p := best_le a b 0 f g u u
  have q := best_le a b 0 f g v v
  rw [same] at p q
  omega
end Cereceda
