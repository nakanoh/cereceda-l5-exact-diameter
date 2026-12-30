module
public import Profiles

/-! # The unmarked pair and the exceptional family from minsmall -/
@[expose] public section
namespace Cereceda

def oppositeSum (f : Vector6) := f .d12 + f .d21

theorem opposite {f g : Vector6} {m : ℕ} (h : oppositeSum f ≤ m)
    (k : oppositeSum g ≤ m) (a b : ℕ) :
    best a b 1 f g ≤ m ∧ (best a b 1 f g = m →
      oppositeSum f = m ∧ oppositeSum g = m ∧ f .d12 + g .d12 = m ∧ f .d21 + g .d21 = m) := by
  have p := best_le a b 1 f g .d12 .d12
  have q := best_le a b 1 f g .d21 .d21
  simp [K,Door.left,Door.right,slot] at p q
  unfold oppositeSum at *
  omega

def special (k s : ℕ) (swapped : Bool) :=
  let h10 := 3*k+4+2*s
  let h12 := 3*k+2+s
  let h02 := k+1+s
  let h01 := k+1
  let h21 := k+2
  let h20 := k+4+s
  if swapped then six h21 h20 h12 h10 h02 h01 else six h20 h21 h02 h01 h12 h10

set_option maxHeartbeats 2000000 in
theorem special_value {k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ 1) :
    best (2*k+1) (2+s) 1 (special k s false) (special k s true) + 1 = 2*(2*k+3+s) := by
  have lo : 2*(2*k+3+s)-1 ≤ best (2*k+1) (2+s) 1 (special k s false) (special k s true) := by
    rw [le_best]
    intro u v
    cases u <;> cases v <;> simp [K,slot,Door.left,Door.right,special,six] <;> omega
  have hi := best_le (2*k+1) (2+s) 1 (special k s false) (special k s true) .d12 .d12
  simp [K,slot,Door.left,Door.right,special,six] at hi lo ⊢
  omega

theorem special_sum {k i j e s : ℕ} (hs : s ≤ 1) (hi : i ≤ k)
    (hj : k < j → i = 0 ∧ e ≤ s) :
    let a := 2*k+1
    let b := 2+s
    2*a+b < 2*(a+b) ∧ a+2*i+2*b < 2*(a+b) ∧
    min (a+2*j+2*b) (2*a+2*i+b+2*e) < 2*(a+b) := by
  dsimp
  omega

theorem one_upper {n m : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool}
    (h : ∀ x : Proper3 T, oppositeSum (profile s x) ≤ m) : F T s 1 ≤ m :=
  F_le_iff.mpr (fun x y => (opposite (h x) (h y) _ _).1)

end Cereceda
