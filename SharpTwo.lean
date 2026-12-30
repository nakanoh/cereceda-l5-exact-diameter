module
public import ExchangeTwo
public import Rigidity

/-!
# Rigidity with two exchanged colours

Every sorted lift is compared to the progression through its lower
median. Sensitive outer ranks also determine all intervening ranks.
-/
@[expose] public section
namespace Cereceda.ExchangeTwo
open Finset Median
variable {n k a : ℕ} {z : ℕ → ℤ} {r : ℤ} {b : Bool} {f : Vector6}
variable {T : SimpleGraph (Fin n)} {s : Fin n → Bool} {h : Fin n → ℤ}

theorem path_of_straight (hn : 2 ≤ n) (hc : T.Connected) (hh : Height.Slope T h)
    (e : Equiv.Perm (Fin n)) (he : ∀ i : Fin n, z i = h (e i))
    (full : ∀ i, i < n → z i = ramp k z i) : Path T := by
  apply parent_iso hc e (fun i => i-1) (parent_tree (by omega) _ (by intros; omega))
  intro i j adj
  have h' := hh adj
  rw [← he, ← he, full i i.isLt, full j j.isLt] at h'
  change (i.val < j.val ∧ j.val-1=i.val) ∨ (j.val < i.val ∧ i.val-1=j.val)
  unfold ramp at h'
  omega

theorem straight_inside (hg : UnitGaps n z) {l u : ℕ} (hu : u < n)
    (first : z l = ramp k z l) (last : z u = ramp k z u) :
    ∀ i, l ≤ i → i ≤ u → z i = ramp k z i := by
  intro i hi hj
  have a := gap_length hg l i hi (by omega)
  have c := gap_length hg i u hj hu
  unfold ramp at *
  omega

def charge (f : Vector6) (b : Bool) := penalty (f (opt b false)) (f (opt b true))

theorem total_charge (f : Vector6) (b : Bool) :
    potential f = charge f b + charge f (!b) := by
  cases b
  · exact add_comm _ _
  · rfl

theorem charge_le (f : Vector6) (b i : Bool) : charge f b ≤ 2*f (opt b i) + 1 := by
  unfold charge penalty
  cases i <;> split <;> omega

theorem charge_sum (f : Vector6) (b : Bool) :
    charge f b ≤ f (opt b false) + f (opt b true) := by
  unfold charge penalty
  split <;> omega

theorem narrow_pair (D : Display n a f z r b) (ph : 2*M n+4 ≤ potential f)
    (small : bill n z r + bill n z (r+2) ≤ (M n:ℤ)+1) :
    bill n z r < bill n z (r-1) ∧ bill n z (r+2) < bill n z (r+3) := by
  rw [total_charge f b] at ph
  have p := charge_le f b false
  have q := charge_le f (!b) true
  have u := charge_sum f b
  have v := charge_sum f (!b)
  have := D.near0
  have := D.near1
  have := D.far1
  have := D.far0'
  omega

theorem display_loss (D : Display n a f z r b) (ph : 2*M n+3 ≤ potential f) :
    (M n:ℤ)+1 ≤ bill n z r + bill n z (r+2) := by
  rw [total_charge f b] at ph
  have := charge_le f b false
  have := charge_le f (!b) true
  have := D.near0
  have := D.far1
  omega

private theorem strict_bill (w : ℕ → ℤ) (j : ℤ)
    (le : ∀ i, i < n → |(z i-j)/2| ≤ |(w i-j)/2|)
    (lt : ∃ i, i < n ∧ |(z i-j)/2| < |(w i-j)/2|) : bill n z j < bill n w j := by
  unfold bill
  apply sum_lt_sum
  · exact fun i hi => le i (mem_range.mp hi)
  · obtain ⟨i,hi,h⟩ := lt
    exact ⟨i,mem_range.mpr hi,h⟩

/-- Once both penultimate ranks are fixed, changing either endpoint
strictly reduces the cost to the alternate door. -/
private theorem strict_end (hn : 10 ≤ n) (hr : n%4 = 2) (hk : k = (n-1)/2)
    (hz : Ordered n z) (hg : UnitGaps n z) (mid : z k = r ∨ z k = r+2)
    (inner : ∀ i, 1 ≤ i → i ≤ n-2 → z i = ramp k z i)
    (bad : ¬∀ i, i < n → z i = ramp k z i) :
    let j := if z k = r then r-1 else r+3
    bill n z j < bill n (ramp k z) j ∧
      bill n z (2*r+2-z k) ≤ bill n (ramp k z) (2*r+2-z k) := by
  have ends (i : ℕ) (hi : i < n) :
      z i = ramp k z i ∨ (i=0 ∧ z i = ramp k z i + 1) ∨
        (i=n-1 ∧ z i = ramp k z i - 1) := by
    have := inner 1 (by omega) (by omega)
    have := inner (n-2) (by omega) le_rfl
    by_cases e : i = 0
    · have := hz i 1 (by omega) (by omega)
      have := hg i (by omega)
      subst i
      unfold ramp at *
      norm_num at *
      omega
    by_cases e' : i = n-1
    · have := hz (n-2) i (by omega) hi
      have := hg (n-2) (by omega)
      rw [show n-2+1=i by omega] at this
      unfold ramp at *
      omega
    exact Or.inl (inner i (by omega) (by omega))
  clear inner hz hg
  dsimp only
  constructor
  · apply strict_bill
    · intro i hi
      have := ends i hi
      simp only [← Int.natCast_natAbs,ramp] at this ⊢
      split <;> omega
    · push Not at bad
      obtain ⟨i,hi,h⟩ := bad
      refine ⟨i,hi,?_⟩
      have := ends i hi
      simp only [← Int.natCast_natAbs,ramp] at this h ⊢
      split <;> omega
  · apply sum_le_sum
    intro i hi
    have := ends i (mem_range.mp hi)
    simp only [← Int.natCast_natAbs,ramp] at this ⊢
    omega

private theorem forbid_inner (hn : 10 ≤ n) (hr : n%4 = 2) (hk : k = (n-1)/2)
    (hz : Ordered n z) (hg : UnitGaps n z) (mid : z k = r ∨ z k = r+2)
    (inner : ∀ i, 1 ≤ i → i ≤ n-2 → z i = ramp k z i)
    (bad : ¬∀ i, i < n → z i = ramp k z i)
    (low : (M n:ℤ)+1 ≤ bill n z r + bill n z (r+2))
    (lt : bill n z r < bill n z (r-1) ∧ bill n z (r+2) < bill n z (r+3)) : False := by
  let j := if z k = r then r-1 else r+3
  let t := 2*r+2-z k
  obtain ⟨hs,hw⟩ := strict_end hn hr hk hz hg mid inner bad
  have total : (M n:ℤ)+2 ≤ bill n z j + bill n z t := by
    unfold j t
    split
    · rw [show 2*r+2-z k = r+2 by omega]
      omega
    · rw [show 2*r+2-z k = r by omega]
      omega
  change bill n z j < bill n (ramp k z) j at hs
  change bill n z t ≤ bill n (ramp k z) t at hw
  have hj : (2*(k+1+j-z k)-n)^2 = 4 := by
    have : 2*(k+1+j-z k)-n = -2 ∨ 2*(k+1+j-z k)-n = 2 := by unfold j; split <;> omega
    rcases this with g|g <;> rw [g] <;> decide
  have ht : (2*(k+1+t-z k)-n)^2 = 16 := by
    have : 2*(k+1+t-z k)-n = -4 ∨ 2*(k+1+t-z k)-n = 4 := by unfold t; omega
    rcases this with g|g <;> rw [g] <;> decide
  have h1 := ramp_cost k n z j (by unfold j; split <;> omega) (by unfold j; split <;> omega)
  have h2 := ramp_cost k n z t (by unfold t; omega) (by unfold t; omega)
  rw [hj] at h1
  rw [ht] at h2
  have p := (square_mod n).1
  omega

private theorem six_end (hz : Ordered 6 z) (hg : UnitGaps 6 z) (mid : z 2 = r ∨ z 2 = r+2)
    (sen : ∀ i, i < 6 → sensitive (ramp 2 z i-r) → z i = ramp 2 z i)
    (bad : ¬∀ i, i < 6 → z i = ramp 2 z i)
    (lt : bill 6 z r < bill 6 z (r-1) ∧ bill 6 z (r+2) < bill 6 z (r+3)) :
    bill 6 z r ≤ 3 ∨ bill 6 z (r+2) ≤ 3 := by
  have edge : z 0 ≠ ramp 2 z 0 ∨ z 5 ≠ ramp 2 z 5 := by
    by_contra! no
    exact bad (straight hg (by decide) no.1 no.2)
  have step (i : ℕ) (hi : i+1 < 6) := And.intro (hz i (i+1) (by omega) hi) (hg i hi)
  have g0 := step 0 (by decide)
  have g1 := step 1 (by decide)
  have g2 := step 2 (by decide)
  have g3 := step 3 (by decide)
  have g4 := step 4 (by decide)
  norm_num [ramp] at edge g0 g1 g2 g3 g4
  rcases mid with m|m
  · left
    have a := sen 1 (by decide) (by unfold sensitive ramp; omega)
    have p := lt.1
    clear * - edge g0 g1 g2 g3 g4 m a p
    norm_num [ramp,bill,sum_range_succ] at a p ⊢
    simp only [← Int.natCast_natAbs] at p ⊢
    omega
  · right
    have a := sen 4 (by decide) (by unfold sensitive ramp; omega)
    have p := lt.2
    clear * - edge g0 g1 g2 g3 g4 m a p
    norm_num [ramp,bill,sum_range_succ] at a p ⊢
    simp only [← Int.natCast_natAbs] at p ⊢
    omega

theorem even_display (hn : 6 ≤ n) (hr : n%2 = 0) (hk : k = (n-1)/2)
    (hz : Ordered n z) (hg : UnitGaps n z) (lo : r ≤ z k) (hi : z k ≤ r+2)
    (D : Display n a f z r b) (bad : ¬∀ i, i < n → z i = ramp k z i)
    (ph : 2*M n+4 ≤ potential f) : n=6 ∧ ∃ c i, f (opt c i) ≤ 3 := by
  have low := display_loss D (by omega)
  have upper := compare_cost hz hg (by omega : k < n) lo (by omega : z k ≤ r+3)
  have near : bill n (ramp k z) r + bill n (ramp k z) (r+2) ≤ (M n:ℤ)+2 := by
    by_cases e : z k = r+1 ∨ n%4=2
    · have := middle_estimate (z := z) (a := r) (by omega) hk (by omega)
      omega
    have := end_estimate (z := z) (a := r) (by omega) hk (by omega)
    omega
  have sen := no_loss hz hg (by omega : k < n) lo (by omega : z k ≤ r+3) (by omega)
  have endpoint (sm : sensitive (ramp k z 0-r)) (lg : sensitive (ramp k z (n-1)-r)) : False :=
    bad (straight hg (by omega) (sen _ (by omega) sm) (sen _ (by omega) lg))
  by_cases h4 : n%4=0
  · by_cases hm : z k = r+1
    · obtain ⟨u,v⟩ := estimate (z := z) (a := r) (by omega) hk lo (by omega) (by omega)
      rw [show (2:ℤ)*(k+1+r-z k)-n = -2 by omega] at u v
      norm_num at u v
      rw [← Nat.cast_pow] at u v
      have p := (square_mod n).1
      have e : M n%2=0 := by
        have e : n^2 = 16*(n/4)^2 := by
          have l : n=4*(n/4) := by omega
          conv => lhs; rw [l]
          ring
        unfold M
        omega
      omega
    exact False.elim (endpoint (by unfold sensitive ramp; omega) (by unfold sensitive ramp; omega))
  by_cases hm : z k = r+1
  · exact False.elim (endpoint (by unfold sensitive ramp; omega) (by unfold sensitive ramp; omega))
  have small := middle_estimate (z := z) (a := r) (by omega) hk (by omega)
  have lt := narrow_pair D ph (by omega)
  by_cases h6 : n=6
  · subst n
    have : k=2 := by omega
    clear hk
    subst k
    refine ⟨rfl,?_⟩
    rcases six_end hz hg (r := r) (by omega) sen bad lt with x|x
    · exact ⟨b,false,by have := D.near0; omega⟩
    · exact ⟨!b,true,by have := D.far1; omega⟩
  have l := sen 1 (by omega) (by unfold sensitive ramp; omega)
  have g := sen (n-2) (by omega) (by unfold sensitive ramp; omega)
  exact False.elim (forbid_inner (by omega) (by omega) hk hz hg (by omega)
    (straight_inside hg (by omega) l g) bad low lt)

theorem potential_le (reg : Regular n f) : potential f ≤ 2*M n + 4 := by
  have p (b : Bool) : charge f b ≤ 2*d f b + 1 := by
    unfold charge d penalty
    split <;> omega
  have u := p true
  have v := p false
  unfold Regular at reg
  rw [total_charge f true,Bool.not_true]
  omega

theorem even_high (hn : 6 ≤ n) (hr : n%2=0) (ht : T.IsTree) (hs : SplitSide T s)
    (hp : ¬Path T) (x : Proper3 T) (high : 2*M n+4 ≤ potential (profile s x)) :
    n=6 ∧ ∃ c i, profile s x (opt c i) ≤ 3 := by
  obtain ⟨h,_,hh,_,_,hx,_⟩ := Height.tree_lifts ht x.property x.property
  obtain ⟨e,z,hz,he⟩ := sorted_heights h
  have hg := connected_gaps ht.connected hh hz e he
  obtain ⟨r,b,lo,hi,D⟩ := presentation ht hs hh x hx e he ((n-1)/2)
  exact even_display hn hr rfl hz hg lo hi D
    (fun full => hp (path_of_straight (by omega) ht.connected hh e he full)) high

theorem opt_cost_le (u v i j : Bool) (a b : ℕ) : K a b 2 (opt u i) (opt v j) ≤ a+b+1 := by
  cases u <;> cases v <;> cases i <;> cases j <;>
    simp [opt,K,Door.left,Door.right,slot] <;> omega

theorem even_two_lt (hn : 6 ≤ n) (hr : n%2=0) (ht : T.IsTree) (hs : SplitSide T s)
    (hp : ¬Path T) : F T s 2 < U2 n := by
  apply Nat.lt_of_le_pred (by unfold U2; omega)
  rw [Nat.pred_eq_sub_one]
  apply F_le_iff.mpr
  intro x y
  have p := potential_le (regular_nonpath hn ht hs x hp)
  have q := potential_le (regular_nonpath hn ht hs y hp)
  have v := two_average (profile s x) (profile s y) (partSize s) (n-partSize s)
  have w := part_le s
  unfold U2
  by_contra! bad
  obtain ⟨eq,u,i,hu⟩ := even_high hn hr ht hs hp x (by omega)
  obtain ⟨_,t,j,hv⟩ := even_high hn hr ht hs hp y (by omega)
  have := best_le (partSize s) (n-partSize s) 2 (profile s x) (profile s y) (opt u i) (opt t j)
  have := opt_cost_le u t i j (partSize s) (n-partSize s)
  have m : M n = 9 := by rw [eq]; rfl
  omega

end Cereceda.ExchangeTwo
