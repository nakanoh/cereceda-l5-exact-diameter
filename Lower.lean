module
public import Profiles

/-! # Lower witnesses
Symbolic six-gate inequalities, valid without any bound on the order.
The first pair swaps the names of the two unmarked colours. -/
@[expose] public section
namespace Cereceda

def centroid (a b i k : ℕ) (swapped : Bool) : Vector6 :=
  let x := (a+1)/2
  let y := (b+1)/2
  let s := x+y
  let d := 2*x-a
  let e := 2*y-b
  let h01 := s
  let h10 := a+b+s-max d e
  let h02 := s-e+2*i
  let h21 := s-d+2*k
  let h12 := s+a-e
  let h20 := s+b-d
  if swapped then six h21 h20 h12 h10 h02 h01
  else six h20 h21 h02 h01 h12 h10

def twinProfile (k b : ℕ) : Vector6 :=
  six (2*k+1) (2*k+b-1) (2*k+2*b) (2*k+b) (2*k+b+2) (2*k+2)

set_option maxHeartbeats 2000000 in
theorem centroid_lower {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (i k : ℕ) :
    2*(a+b) ≤ best a b 1 (centroid a b i k false) (centroid a b i k true) := by
  rw [le_best]
  intro u v
  cases u <;> cases v <;> simp [K, slot, Door.left, Door.right, centroid, six] <;> omega

set_option maxHeartbeats 2000000 in
theorem twin_lower_two {k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b) (hc : b ≤ 3) :
    2*(2*k+1+b) ≤ best (2*k+1) b 2 (twinProfile k b) (twinProfile k b) := by
  rw [le_best]
  intro u v
  cases u <;> cases v <;> simp [K, slot, Door.left, Door.right, twinProfile, six] <;> omega

set_option maxHeartbeats 2000000 in
theorem twin_lower_three {k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b) (hc : b ≤ 3) :
    2*(2*k+1+b) < best (2*k+1) b 3 (twinProfile k b) (twinProfile k b) := by
  rw [Nat.lt_iff_add_one_le,le_best]
  intro u v
  cases u <;> cases v <;> simp [K, slot, Door.left, Door.right, twinProfile, six] <;> omega

/-- A sharp estimate on the length of the initial group of branches. -/
theorem prefix_length {x t d L : ℕ} (ht : 2 ≤ t) (hx : t ≤ x)
    (hd : (t-1)*d ≤ x-1) (hL : L ≤ x-1+d+t) : L ≤ 2*x := by
  have bound : d+t ≤ x+1 := by
    by_contra! h
    have hh : x+2-t ≤ d := by omega
    have le := (Nat.mul_le_mul_left (t-1) hh).trans hd
    have eq : (t-1)*(x+2-t) = x + (t-2)*(x+1-t) := by
      have a : t-1 = (t-2)+1 := by omega
      have b : x+2-t = (x+1-t)+1 := by omega
      rw [a,b, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    omega
  omega

theorem residual_exception {a b x y L : ℕ}
    (_ha : 2 ≤ a) (hb : 2 ≤ b) (hx : x = (a+1)/2) (hy : y = (b+1)/2)
    (hl : L ≤ 2*x) (bad : a+b-1-L < y) :
    a%2 = 1 ∧ (b = 2 ∨ b = 3) ∧ L = 2*x ∧ a+b-1-L = b-2 := by omega
end Cereceda
