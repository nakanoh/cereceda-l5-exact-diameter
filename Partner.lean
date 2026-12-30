module
public import Almost
public import MarkedTwo
/-! # The unique small-door partner is impossible at order three modulo four -/
@[expose] public section
namespace Cereceda.ExchangeTwo
open Finset Median Height
variable {n k a : ℕ} {z : ℕ → ℤ} {r : ℤ} {f : Vector6} {b : Bool}
variable {T : SimpleGraph (Fin n)} {s : Fin n → Bool} {h : Fin n → ℤ}

theorem parity_gap (hz : Ordered n z) (hk : n=2*k+1) (dt : Display n a f z r b)
    (mid : z k = r) : gapSum n z % 2 = toll n a b % 2 := by
  rw [← gap_identity hz (show k < n by omega) (by omega) (by omega),spread,dt.size,mid]
  have decomp : (∑ i ∈ range n, (z i-r).natAbs) =
      2*(∑ i ∈ range n, (z i-r).natAbs/2) +
        ∑ i ∈ range n, if z i%2 = r%2 then 0 else 1 := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> omega
  omega

theorem partner_gate (hn : 7 ≤ n) (hk : n=2*k+1) (ht : T.IsTree) (hs : SplitSide T s)
    (hh : Slope T h) (x : Proper3 T) (hx : tone h = x.val)
    (e : Equiv.Perm (Fin n)) (he : ∀ i : Fin n, z i = h (e i))
    (hz : Ordered n z) (cap : M n ≤ gapSum n z + 2) (u : Door) :
    M n ≤ 2*profile s x u + 2 := by
  have hx' : (⟨tone h,proper hh⟩ : Proper3 T) = x := Subtype.ext hx
  obtain ⟨j,_,a⟩ := Witness.lift_gate (by omega) ht hs hh u
  rw [hx'] at a
  have p := near_bill hn hk hz (connected_gaps ht.connected hh hz e he) cap j
  rw [bill_Q e he] at p
  omega
theorem partner_median (hr : n%4=3) (hk : n=2*k+1)
    (hz : Ordered n z) (hg : UnitGaps n z) (D : Display n a f z r b) (mid : z k = r)
    (c : Bool) (sz : toll n a c = n/2)
    (big : M n+4 ≤ 2*d f c) (small : M n ≤ 2*d f (!c) + 4)
    (unique : ∀ u, f (opt u false) ≠ f (opt u true)) :
    M n ≤ gapSum n z + 2 := by
  have sm : bill n z r + bill n z (r-1) = (gapSum n z:ℤ) := by
    rw [← spread_integer hz hk,mid,bill,bill,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [← Int.natCast_natAbs]
    omega
  have parity := parity_gap hz hk D mid
  have p := D.near0
  have q := D.near1
  have u := unique b
  have v : M n % 2 = 0 := by
    have eq : n^2 = 16*(n/4)^2+24*(n/4)+9 := by
      conv => lhs; rw [show n=4*(n/4)+3 by omega]
      ring
    unfold M
    omega
  by_cases eq : b=c
  · subst b
    have := gap_le hz hg
    unfold d at big
    omega
  · have bc : b=(!c) := by cases b <;> cases c <;> first | rfl | contradiction
    have ev : toll n a b %2 = 0 := by
      cases b <;> cases c <;> simp [toll] at sz eq ⊢ <;> omega
    rw [← bc] at small
    unfold d at small
    omega

theorem low_not_partner (hn : 7 ≤ n) (hr : n%4=3) (ht : T.IsTree) (hs : SplitSide T s)
    (hp : ¬Path T) (x : Proper3 T) (b : Bool) (sz : toll n (partSize s) b = n/2)
    (big : M n+4 ≤ 2*d (profile s x) b)
    (small : M n ≤ 2*d (profile s x) (!b) + 4)
    (high : 2*M n+2 ≤ potential (profile s x))
    (low : potential (profile s x) ≤ 2*M n+2)
    (unique : ∀ c, profile s x (opt c false) ≠ profile s x (opt c true)) : False := by
  obtain ⟨h,_,hh,_,_,hx,_⟩ := tree_lifts ht x.property x.property
  obtain ⟨e,z,hz,he⟩ := sorted_heights h
  let k := (n-1)/2
  obtain ⟨r,c,l,u,D⟩ := presentation ht hs hh x hx e he k
  have hg := connected_gaps ht.connected hh hz e he
  by_cases mid : z k = r
  · have hk : n=2*k+1 := by unfold k; omega
    have cap := partner_median hr hk hz hg D mid b sz big small unique
    obtain ⟨i,p⟩ := d_attained (profile s x) (!b)
    have gate := partner_gate hn hk ht hs hh x hx e he hz cap (opt (!b) i)
    have a := unique b
    have q := unique (!b)
    rw [total_charge _ b] at low
    unfold charge penalty at low
    unfold d at big p
    split_ifs at low <;> omega
  have bad : ¬∀ i, i<n → z i = ramp k z i :=
    fun a => hp (path_of_straight (by omega) ht.connected hh e he a)
  have cost : (M n:ℤ) ≤ bill n z r + bill n z (r+2) := by
    rw [total_charge _ c] at high
    have := charge_le (profile s x) c false
    have := charge_le (profile s x) (!c) true
    have := D.near0
    have := D.far1
    omega
  have := marked_bounds hn (by omega) (show k=(n-1)/2 from rfl) hz hg (by omega) D bad cost b
  omega

end Cereceda.ExchangeTwo
