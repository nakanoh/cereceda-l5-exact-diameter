module
public import SharpTwo

/-! Odd orders with a marked median. Only one endpoint can move. -/
@[expose] public section
namespace Cereceda.ExchangeTwo
open Finset Median
variable {n k a o : ℕ} {z : ℕ → ℤ} {r : ℤ} {b : Bool} {f : Vector6}
variable {T : SimpleGraph (Fin n)} {h : Fin n → ℤ}

structure Dent (n k : ℕ) (z : ℕ → ℤ) (o : ℕ) : Prop where
  endpt : o = 0 ∨ o+1=n
  moved : z o = ramp k z o + (if o=0 then 1 else -1)
  fixed : ∀ i, i < n → i ≠ o → z i = ramp k z i

theorem dent_fork (hn : 7 ≤ n) (ht : T.IsTree) (hh : Height.Slope T h)
    (e : Equiv.Perm (Fin n)) (he : ∀ i : Fin n, z i = h (e i))
    (D : Dent n k z o) : Fork T := by
  apply fork_of_flat (by omega) ht hh e he (k := if o=0 then 0 else n-2) (by split <;> omega)
  intro i hi
  have x := D.endpt
  have y := D.moved
  have p := D.fixed i hi
  have q := D.fixed 0 (by omega)
  unfold ramp at *
  by_cases ez : o=0
  · subst o
    by_cases hi : i=0
    · subst i; simp
    specialize p hi
    split_ifs at * <;> omega
  specialize q (Ne.symm ez)
  by_cases h : i=o
  · subst i; split_ifs at * <;> omega
  split_ifs at * <;> omega

theorem marked_dent (hn : 7 ≤ n) (hr : n%2 = 1) (hk : k=(n-1)/2)
    (hz : Ordered n z) (hg : UnitGaps n z) (mid : z k = r+1 ∨ z k = r+2)
    (bad : ¬∀ i, i<n → z i = ramp k z i)
    (low : (M n:ℤ) ≤ bill n z r + bill n z (r+2)) :
    ∃ o, Dent n k z o ∧
      ((o=0 ∧ (ramp k z o-r)%2=0) ∨ (o+1=n ∧ (ramp k z o-r)%2=1)) := by
  have up := middle_estimate (z := z) (a := r) (by omega) hk (by omega)
  have sen := no_loss hz hg (by omega : k < n) (by omega : r ≤ z k)
    (by omega : z k ≤ r+3) (by omega)
  by_cases odd : (z k-r-k)%2=0
  · have i := sen 1 (by omega) (by unfold sensitive ramp; omega)
    have j := sen (n-1) (by omega) (by unfold sensitive ramp; omega)
    have zero : z 0 ≠ ramp k z 0 := fun e => bad (straight hg (by omega) e j)
    refine ⟨0,⟨Or.inl rfl,?_,fun x hx he => straight_inside hg (by omega) i j x (by omega)
      (by omega)⟩,Or.inl ⟨rfl,by unfold ramp; omega⟩⟩
    have m := hz 0 1 (by omega) (by omega)
    have l := hg 0 (by omega)
    norm_num [ramp] at l zero i ⊢
    omega
  have i := sen 0 (by omega) (by unfold sensitive ramp; omega)
  have j := sen (n-2) (by omega) (by unfold sensitive ramp; omega)
  have last : z (n-1) ≠ ramp k z (n-1) := fun e => bad (straight hg (by omega) i e)
  refine ⟨n-1,⟨Or.inr (by omega),?_,fun x hx he => straight_inside hg (by omega) i j x
    (by omega) (by omega)⟩,Or.inr ⟨by omega,by unfold ramp; omega⟩⟩
  have m := hz (n-2) (n-1) (by omega) (by omega)
  have l := hg (n-2) (by omega)
  rw [show n-2+1=n-1 by omega] at l
  unfold ramp at *
  split <;> omega

theorem dent_total (hn : 7 ≤ n) (d : Dent n k z o) (p : ℤ → ℤ) :
    ∑ i ∈ range n, p (z i) = (∑ i ∈ range n, p (ramp k z i)) +
      p (z o) - p (ramp k z o) := by
  have x := d.endpt
  have mem : o ∈ range n := mem_range.mpr (by omega)
  have eq : (∑ i ∈ (range n).erase o, p (z i)) =
      ∑ i ∈ (range n).erase o, p (ramp k z i) := by
    apply sum_congr rfl
    intro i hi
    rw [d.fixed i (mem_range.mp (mem_of_mem_erase hi)) (mem_erase.mp hi).1]
  rw [← add_sum_erase _ (fun i => p (z i)) mem,
    ← add_sum_erase _ (fun i => p (ramp k z i)) mem,eq]
  omega

theorem marked_price (hn : 7 ≤ n) (hr : n%2 = 1) (hk : k=(n-1)/2)
    (_mid : z k = r+1 ∨ z k = r+2) (D : Dent n k z o)
    (ep : (o=0 ∧ (ramp k z o-r)%2=0) ∨ (o+1=n ∧ (ramp k z o-r)%2=1))
    (j : ℤ) (_jl : r-1 ≤ j) (_ju : j ≤ r+3) (off : -3 ≤ 2*(k+1+j-z k)-n)
    (off' : 2*(k+1+j-z k)-n ≤ 3) :
    2*bill n z j ≤ (M n:ℤ)+2 - (if (j-r)%2 = 1 then 2 else 0) := by
  have move := D.moved
  have eq : bill n z j = bill n (ramp k z) j -
      (if (j-r)%2 = 1 then 1 else 0) := by
    unfold bill
    rw [dent_total hn D (fun t => |(t-j)/2|)]
    have : |(z o-j)/2| - |(ramp k z o-j)/2| = -(if (j-r)%2 = 1 then 1 else 0) := by
      rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
      unfold ramp at *
      split_ifs at * <;> omega
    omega
  have h := ramp_cost k n z j (by omega) (by omega)
  have sq : (2*(k+1+j-z k)-n)^2 ≤ (3:ℤ)^2 := sq_le_sq' off off'
  have p := (square_mod n).1
  norm_num at sq
  split_ifs at * <;> omega

theorem marked_bounds (hn : 7 ≤ n) (hr : n%2 = 1) (hk : k=(n-1)/2)
    (hz : Ordered n z) (hg : UnitGaps n z) (mid : z k = r+1 ∨ z k = r+2)
    (D : Display n a f z r b) (bad : ¬∀ i, i<n → z i = ramp k z i)
    (low : (M n:ℤ) ≤ bill n z r + bill n z (r+2)) : ∀ c, 2*d f c ≤ M n+2 := by
  obtain ⟨o,dent,ep⟩ := marked_dent hn hr hk hz hg mid bad low
  have p := marked_price hn hr hk mid dent ep r (by omega) (by omega) (by omega) (by omega)
  have q := marked_price hn hr hk mid dent ep (r+2) (by omega) (by omega) (by omega) (by omega)
  have := D.near0
  have := D.far1
  intro c
  rcases show c=b ∨ c=(!b) by cases c <;> cases b <;> decide with e|e <;>
    rw [e] <;> unfold d <;> split_ifs at * <;> omega

theorem dent_size (hn : 7 ≤ n) (hr : n%2 = 1) (hk : k=(n-1)/2)
    (D : Display n a f z r b) (dent : Dent n k z o) :
    toll n a b = if (z k-r)%2=0 then k+1-k%2 else k+k%2 := by
  let p (x : ℤ) : ℤ := if x%2 = r%2 then 0 else 1
  have t : (toll n a b : ℤ) = ∑ i ∈ range n, p (z i) := by
    rw [D.size,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    unfold p
    split <;> rfl
  have count : (∑ i ∈ range n, p (ramp k z i)) =
      if (z k-r)%2=0 then 2*(((k+1)/2:ℕ):ℤ) else (n:ℤ)-2*(((k+1)/2:ℕ):ℤ) := by
    let q (i : ℕ) : ℤ := if i%2 = k%2 then 0 else 1
    have total : (∑ i ∈ range n, q i) = 2*(((k+1)/2:ℕ):ℤ) := by
      rw [show n=2*k+1 by omega]
      have e := congrArg (Nat.cast (R := ℤ)) (parity_count k)
      simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero,
        Nat.cast_one,Nat.cast_ofNat,q] using e
    split
    · rw [← total]
      apply sum_congr rfl
      intro i _
      unfold p q ramp
      split_ifs <;> omega
    · rw [← total,show (n:ℤ) = ∑ _i ∈ range n,(1:ℤ) by simp, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      unfold p q ramp
      split_ifs <;> omega
  rw [dent_total hn dent p,count] at t
  have := dent.endpt
  have := dent.moved
  unfold p ramp at *
  split_ifs at * <;> omega

theorem dent_cost_eq (hn : 7 ≤ n) (dent : Dent n k z o) (j : ℤ) :
    bill n z j = bill n (ramp k z) j + |(z o-j)/2| - |(ramp k z o-j)/2| :=
  dent_total hn dent (fun t => |(t-j)/2|)

theorem ramp_tight (hr : n%2 = 1) (hk : k=(n-1)/2) (j : ℤ)
    (off : j=z k ∨ j=z k-1) :
    2*bill n (ramp k z) j ≤ (M n:ℤ) := by
  have e := ramp_cost k n z j (by omega) (by omega)
  have p := (square_mod n).1
  have ht : 2*(k+1+j-z k)-n = -1 ∨ 2*(k+1+j-z k)-n = 1 := by omega
  rcases ht with u|u <;> rw [u] at e <;> norm_num at e <;> rw [← Nat.cast_pow] at e <;> omega

theorem marked_both (hn : 7 ≤ n) (hr : n%2 = 1) (hk : k=(n-1)/2)
    (hz : Ordered n z) (hg : UnitGaps n z) (mid : z k = r+1 ∨ z k = r+2)
    (D : Display n a f z r b) (bad : ¬∀ i, i<n → z i = ramp k z i)
    (low : (M n:ℤ) ≤ bill n z r + bill n z (r+2)) :
    ∃ c, toll n a c = k+k%2 ∧ Both f c (M n) := by
  obtain ⟨o,dent,ep⟩ := marked_dent hn hr hk hz hg mid bad low
  have size := dent_size hn hr hk D dent
  have near (j : ℤ) (off : j=z k ∨ j=z k-1) : 2*bill n z j ≤ (M n:ℤ) := by
    have p := ramp_tight hr hk j off
    rw [dent_cost_eq hn dent]
    have := dent.moved
    clear * - hn hk hr off p this ep
    simp only [← Int.natCast_natAbs,ramp] at *
    split_ifs at * <;> omega
  have alt := marked_price hn hr hk mid dent ep
  rcases mid with m|m
  · have p := near r (by omega)
    have q := alt (r-1) (by omega) (by omega) (by omega) (by omega)
    have := D.near0
    have := D.near1
    refine ⟨b,by split at size <;> omega,fun j => ?_⟩
    cases j <;> split_ifs at * <;> omega
  · have p := near (r+2) (by omega)
    have q := alt (r+3) (by omega) (by omega) (by omega) (by omega)
    have := D.far1
    have := D.far0'
    refine ⟨!b,?_,fun j => ?_⟩
    · clear * - size m hk hr
      unfold toll at *
      cases b <;> simp only [Bool.not_true,Bool.not_false] at * <;> split_ifs at * <;> omega
    cases j <;> split_ifs at * <;> omega

theorem central_prices (hn : 7 ≤ n) (hr : n%2 = 1) (hk : k=(n-1)/2)
    (mid : z k = r) (D : Display n a f z r b) (dent : Dent n k z o) :
    2*d f b+2 ≤ M n ∧ 2*d f (!b) ≤ M n+4 := by
  have near := ramp_tight hr hk (z := z)
  have p := near r (by omega)
  have q := near (r-1) (by omega)
  have far (j : ℤ) (off : j=r+2 ∨ j=r-3) : 2*bill n (ramp k z) j ≤ (M n:ℤ)+6 := by
    have e := ramp_cost k n z j (by omega) (by omega)
    have t := (square_mod n).1
    have ht : 2*(k+1+j-z k)-n = -5 ∨ 2*(k+1+j-z k)-n = 5 := by omega
    rcases ht with u|u <;> rw [u] at e <;> norm_num at e <;> rw [← Nat.cast_pow] at e <;> omega
  have s := far (r+2) (by omega)
  have t := far (r-3) (by omega)
  have reduce (j i : ℤ) (off : (j=r ∧ i=r-1) ∨ (j=r+2 ∧ i=r-3)) :
      bill n z j + bill n z i + 1 = bill n (ramp k z) j + bill n (ramp k z) i := by
    rw [dent_cost_eq hn dent,dent_cost_eq hn dent]
    have move := dent.moved
    have endpt := dent.endpt
    clear * - hn hr hk mid move endpt off
    simp only [← Int.natCast_natAbs,ramp] at *
    split_ifs at * <;> omega
  have := reduce r (r-1) (by omega)
  have := reduce (r+2) (r-3) (by omega)
  have := D.near0
  have := D.near1
  have := D.far0
  have := D.far1
  unfold d
  omega

end Cereceda.ExchangeTwo
