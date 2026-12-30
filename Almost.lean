module
public import SharpTwo
public import Witness
/-! # Near equality in the median distance bound
For odd order a loss of at most two changes at most two outer ranks.
At every fixed door the combined cost can then drop by at most one.
-/
@[expose] public section
namespace Cereceda.ExchangeTwo
open Finset Median Height
variable {n k : ℕ} {z : ℕ → ℤ} {r : ℤ}
variable {T : SimpleGraph (Fin n)} {s : Fin n → Bool} {h : Fin n → ℤ}

theorem peel (hn : 7 ≤ n) (f : ℕ → ℤ) (inside : ∀ i, 2 ≤ i → i ≤ n-3 → f i = 0) :
    ∑ i ∈ range n, f i = f 0+f 1+f (n-2)+f (n-1) := by
  have e : n = (2+(n-4))+1+1 := by omega
  conv => lhs; rw [e, sum_range_succ,sum_range_succ,sum_range_add]
  have zero : ∑ i ∈ range (n-4), f (2+i) = 0 :=
    sum_eq_zero (fun i hi => inside _ (by omega) (by have := mem_range.mp hi; omega))
  rw [zero, sum_range_succ,sum_range_succ,sum_range_zero,
    show 2+(n-4)+1=n-1 by omega, show 2+(n-4)=n-2 by omega]
  omega

theorem inner (hn : 7 ≤ n) (hk : n=2*k+1) (hz : Ordered n z) (hg : UnitGaps n z)
    (cap : M n ≤ gapSum n z + 2) :
    ∀ i, 2 ≤ i → i ≤ n-3 → z i = ramp k z i := by
  have eq := gap_loss hz hg
  have step (i : ℕ) (l : 2 ≤ i) (u : i+1 ≤ n-3) : z (i+1) = z i+1 := by
    have a := single_le_sum (s := range n) (f := loss n z) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (show i<n by omega))
    have := hz i (i+1) (by omega) (by omega)
    have := hg i (by omega)
    have ab : loss n z i ≤ 2 := by omega
    unfold loss weight at ab
    split at ab <;> omega
  have go (i j : ℕ) (l : 2 ≤ i) (u : j ≤ n-3) (le : i ≤ j) :
      z j - z i = (j:ℤ) - i := by
    induction j,le using Nat.le_induction with
    | base => omega
    | succ j le ih =>
      have := step j (by omega) u
      have := ih (by omega)
      omega
  intro i hl hu
  unfold ramp
  rcases le_total i k with h|h
  · have := go i k hl (by omega) h; omega
  · have := go k i (by omega) hu h; omega

theorem abs_shift (a b : ℤ) : |a| - |b| ≤ (a-b).natAbs := by
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
  omega

theorem outer (x y a b j : ℤ)
    (ex : 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧ y ≤ x)
    (ey : 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ a ≤ b)
    (small : x+y+a+b ≤ 2) (t : ℤ) (same : t%2=j%2) :
    ((j/2)-(j+x)/2).natAbs + (((j+1)/2)-(j+1+y)/2).natAbs +
    (((t-1)/2)-(t-1-a)/2).natAbs + ((t/2)-(t-b)/2).natAbs ≤ 1 := by
  omega

theorem spread_integer (hz : Ordered n z) (hk : n=2*k+1) :
    ∑ i ∈ range n, |z i-z k| = (gapSum n z:ℤ) := by
  rw [← gap_identity hz (show k<n by omega) (by omega) (by omega)]
  simp [spread]

theorem shifts (hn : 7 ≤ n) (hk : n=2*k+1) (hz : Ordered n z) (hg : UnitGaps n z)
    (cap : M n ≤ gapSum n z + 2) :
    let x := z 0-ramp k z 0
    let y := z 1-ramp k z 1
    let a := ramp k z (n-2)-z (n-2)
    let b := ramp k z (n-1)-z (n-1)
    (0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧ y ≤ x) ∧
    (0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ a ≤ b) ∧ x+y+a+b ≤ 2 := by
  have hi := inner hn hk hz hg cap
  have h := peel hn (fun i => |ramp k z i-z k|-|z i-z k|)
    (by intro i l u; rw [hi i l u,sub_self])
  have sorted : Ordered n (ramp k z) := by intro i j le _; unfold ramp; omega
  have full : gapSum n (ramp k z) = M n := by
    rw [gapSum,← weight_sum]
    apply sum_congr rfl
    intro i _
    rw [show (ramp k z (i+1)-ramp k z i).natAbs = 1 by unfold ramp; omega,mul_one]
  have q := spread_integer sorted hk
  rw [full,show ramp k z k=z k by unfold ramp; omega] at q
  rw [sum_sub_distrib,spread_integer hz hk,q] at h
  have t1 := hz 1 k (by omega) (by omega)
  have t0 := hz 0 1 (by omega) (by omega)
  have t2 := hz k (n-2) (by omega) (by omega)
  have t3 := hz (n-2) (n-1) (by omega) (by omega)
  have a1 := gap_length hg 1 k (by omega) (by omega)
  have a2 := gap_length hg k (n-2) (by omega) (by omega)
  have a0 := hg 0 (by omega)
  change z 1 ≤ z 0+1 at a0
  have a3 := hg (n-2) (by omega)
  rw [show n-2+1=n-1 by omega] at a3
  have before (i : ℕ) (a : i ≤ k) (b : z i ≤ z k) :
      |ramp k z i-z k|-|z i-z k| = z i-ramp k z i := by
    rw [abs_of_nonpos (show ramp k z i-z k ≤ 0 by unfold ramp; omega),abs_of_nonpos (by omega)]
    omega
  have after' (i : ℕ) (a : k ≤ i) (b : z k ≤ z i) :
      |ramp k z i-z k|-|z i-z k| = ramp k z i-z i := by
    rw [abs_of_nonneg (show 0 ≤ ramp k z i-z k by unfold ramp; omega),abs_of_nonneg (by omega)]
    omega
  rw [before 0 (by omega) (by omega),before 1 (by omega) t1,
      after' (n-2) (by omega) t2,after' (n-1) (by omega) (by omega)] at h
  simp only [ramp] at h ⊢
  omega

theorem decrease (hn : 7 ≤ n) (hk : n=2*k+1) (hz : Ordered n z) (hg : UnitGaps n z)
    (cap : M n ≤ gapSum n z + 2) (j : ℤ) :
    bill n (ramp k z) j ≤ bill n z j + 1 := by
  have hi := inner hn hk hz hg cap
  let w := ramp k z
  let f (i : ℕ) := |(w i-j)/2|-|(z i-j)/2|
  have e := peel hn f (by intro i l u; simp [f,w,hi i l u])
  obtain ⟨a,b,c⟩ := shifts hn hk hz hg cap
  have h := outer _ _ _ _ (w 0-j) a b c (w (n-1)-j) (by unfold w ramp; omega)
  have p (i : ℕ) : f i ≤ (((w i-j)/2)-((z i-j)/2)).natAbs := abs_shift _ _
  change (∑ i ∈ range n, |(w i-j)/2|) ≤ (∑ i ∈ range n, |(z i-j)/2|) + 1
  rw [← sub_le_iff_le_add',← sum_sub_distrib]
  change (∑ i ∈ range n, f i) ≤ 1
  rw [e]
  apply le_trans (add_le_add (add_le_add (add_le_add (p 0) (p 1)) (p (n-2))) (p (n-1)))
  simp only [w,ramp] at h ⊢
  omega

theorem near_bill (hn : 7 ≤ n) (hk : n=2*k+1) (hz : Ordered n z) (hg : UnitGaps n z)
    (cap : M n ≤ gapSum n z + 2) (j : ℤ) :
    (M n:ℤ) ≤ 2*bill n z j + 2 := by
  let m := j-z k+k
  let h (i : Fin n) : ℤ := i.val
  let t := Witness.clip n (m+1)
  have e := Witness.path_cost (h:=h) (Equiv.refl (Fin n)) (fun _ => rfl) m t rfl
  have a := Witness.path_square n t
  have b : 0 < (2*t-n)^2 := sq_pos_of_ne_zero (by omega)
  have o : U3 n = M n+1 := by unfold U3 eta; split <;> omega
  have eq : bill n (ramp k z) j = ↑(Q h m) := by
    rw [bill,← Fin.sum_univ_eq_sum_range,Witness.cast_Q]
    apply sum_congr rfl
    intro i _
    rw [show ramp k z i-j=h i-m by unfold ramp h m; omega]
  have := decrease hn hk hz hg cap j
  omega

end Cereceda.ExchangeTwo
