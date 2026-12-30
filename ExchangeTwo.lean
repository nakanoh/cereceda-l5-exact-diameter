module
public import Median

/-! # Upper costs of two exchanged colours
The unmarked colour has residue two.
The comparison sequence has unit gaps. -/

@[expose] public section
namespace Cereceda.ExchangeTwo
open Finset Median

def primitive (t : ℤ) := if t < 0 then -(t^2/4) else t^2/4

theorem primitive_step (t : ℤ) : |t / 2| = primitive t - primitive (t-1) := by
  have aux : ∃ k : ℤ, t = 2*k ∨ t = 2*k+1 := ⟨t/2,by omega⟩
  rw [← Int.natCast_natAbs]
  obtain ⟨k,h|h⟩ := aux
  · subst t
    by_cases ek : k = 0
    · subst k; rfl
    have a : (2*k)^2 = 4*k^2 := by ring
    have b : (2*k-1)^2 = 4*k^2 - 4*k + 1 := by ring
    unfold primitive
    rw [a,b]
    split_ifs <;> omega
  · subst t
    have a : (2*k+1)^2 = 4*k^2 + 4*k + 1 := by ring
    have b : (2*k+1-1)^2 = 4*k^2 := by ring
    unfold primitive
    rw [a,b]
    split_ifs <;> omega

/-- Consecutive heights, with the gate between ranks d and d+1. -/
theorem path_Q (n : ℕ) (d : ℤ) (hd : 0 ≤ d) (hu : d ≤ n) :
    (∑ i ∈ range n, |((i:ℤ)-d+1)/2|) = d^2/4 + ((n:ℤ)-d)^2/4 := by
  let f (i : ℕ) := primitive (i-d)
  have h (i : ℕ) : |((i:ℤ)-d+1)/2| = f (i+1) - f i := by
    rw [primitive_step]
    unfold f
    rw [show (i:ℤ)-d+1-1 = i-d by omega, show (i:ℤ)-d+1 = ↑(i+1 : ℕ)-d by omega]
  have lo : f 0 = -(d^2/4) := by
    unfold f primitive
    simp only [Nat.cast_zero,zero_sub,neg_sq]
    by_cases a : d = 0
    · subst d; rfl
    · rw [ite_eq_left (by omega)]
  have hi : f n = ((n:ℤ)-d)^2/4 := by
    unfold f primitive
    rw [ite_eq_right (by omega)]
  simp_rw [h]
  rw [sum_range_sub,hi,lo]
  omega

variable {n k : ℕ} {z : ℕ → ℤ} {a : ℤ}
variable {T : SimpleGraph (Fin n)} {s : Fin n → Bool} {h : Fin n → ℤ}

/-- The cost at a prescribed gate, evaluated on a sorted sequence. -/
def bill (n : ℕ) (z : ℕ → ℤ) (j : ℤ) : ℤ := ∑ i ∈ range n, |(z i-j)/2|

theorem bill_Q (e : Equiv.Perm (Fin n)) (he : ∀ i : Fin n, z i = h (e i)) (j : ℤ) :
    bill n z j = (Q h j : ℤ) := by
  rw [bill, ← Fin.sum_univ_eq_sum_range, Q, Nat.cast_sum]
  apply Fintype.sum_equiv e
  intro i
  rw [he, ← Int.natCast_natAbs]
  unfold level
  split <;> omega

def ramp (k : ℕ) (z : ℕ → ℤ) (i : ℕ) : ℤ := z k + i - k

theorem ramp_cost (k n : ℕ) (z : ℕ → ℤ) (j : ℤ)
    (hl : 0 ≤ k+1+j-z k) (hr : k+1+j-z k ≤ n) :
    8 * bill n (ramp k z) j ≤ ((n^2:ℕ):ℤ) + (2*(k+1+j-z k) - n)^2 := by
  let d : ℤ := k+1+j-z k
  have hb : bill n (ramp k z) j = d^2/4 + ((n:ℤ)-d)^2/4 := by
    rw [← path_Q n d hl hr]
    apply sum_congr rfl
    intro i _
    rw [show ramp k z i-j = (i:ℤ)-d+1 by unfold ramp d; omega]
  have id : ((n^2:ℕ):ℤ) + (2*d - n)^2 = 2*d^2 + 2*((n:ℤ)-d)^2 := by
    rw [Nat.cast_pow]
    ring
  change 8 * bill n (ramp k z) j ≤ ((n^2:ℕ):ℤ) + (2*d - n)^2
  rw [id,hb]
  omega

theorem gap_length (hg : UnitGaps n z) (i j : ℕ) (le : i ≤ j) (lt : j < n) :
    z j - z i ≤ (j:ℤ)-i := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; omega
  | succ j ih =>
    by_cases e : i = j+1
    · subst i; omega
    have prev := ih (by omega) (by omega)
    have next := hg j lt
    omega

def g (x : ℤ) := |x/2| + |(x-2)/2|
def sensitive (x : ℤ) := (x < 0 ∧ x%2 = 1) ∨ (4 ≤ x ∧ x%2 = 0)

private theorem contract {x y : ℤ}
    (h : (x ≤ y ∧ y ≤ 3) ∨ (0 ≤ y ∧ y ≤ x)) :
    g y ≤ g x ∧ (sensitive x → y ≠ x → g y + 2 ≤ g x) := by
  unfold g sensitive
  simp only [← Int.natCast_natAbs]
  omega

theorem compare_row (hz : Ordered n z) (hg : UnitGaps n z)
    (hk : k < n) (lo : a ≤ z k) (hi : z k ≤ a+3)
    (i : ℕ) (le : i < n) :
    g (z i-a) ≤ g (ramp k z i-a) ∧
    (sensitive (ramp k z i-a) → z i ≠ ramp k z i →
      g (z i-a)+2 ≤ g (ramp k z i-a)) := by
  have conn : (ramp k z i-a ≤ z i-a ∧ z i-a ≤ 3) ∨
      (0 ≤ z i-a ∧ z i-a ≤ ramp k z i-a) := by
    unfold ramp
    rcases le_total i k with h|h
    · have := gap_length hg i k h hk
      have := hz i k h hk
      omega
    · have := gap_length hg k i h le
      have := hz k i h le
      omega
  exact ⟨(contract conn).1,fun r s => (contract conn).2 r (by omega)⟩

private theorem cost_sum (n : ℕ) (z : ℕ → ℤ) (a : ℤ) :
    (∑ i ∈ range n, g (z i-a)) = bill n z a + bill n z (a+2) := by
  unfold bill
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold g
  rw [show z i-a-2 = z i-(a+2) by omega]

theorem compare_cost (hz : Ordered n z) (hg : UnitGaps n z)
    (hk : k < n) (lo : a ≤ z k) (hi : z k ≤ a+3) :
    bill n z a + bill n z (a+2) ≤ bill n (ramp k z) a + bill n (ramp k z) (a+2) := by
  rw [← cost_sum, ← cost_sum]
  exact sum_le_sum (fun i hi' => (compare_row hz hg hk lo hi i (mem_range.mp hi')).1)

theorem no_loss (hz : Ordered n z) (hg : UnitGaps n z)
    (hk : k < n) (lo : a ≤ z k) (hi : z k ≤ a+3)
    (close : bill n (ramp k z) a + bill n (ramp k z) (a+2) <
      bill n z a + bill n z (a+2) + 2)
    (i : ℕ) (le : i < n) (sen : sensitive (ramp k z i-a)) : z i = ramp k z i := by
  by_contra ne
  have p := (compare_row hz hg hk lo hi i le).2 sen ne
  rw [← cost_sum, ← cost_sum] at close
  have rest := sum_le_sum (s := (range n).erase i)
    (fun j hj => (compare_row hz hg hk lo hi j (mem_range.mp (mem_of_mem_erase hj))).1)
  rw [← add_sum_erase _ (fun j => g (z j-a)) (mem_range.mpr le),
      ← add_sum_erase _ (fun j => g (ramp k z j-a)) (mem_range.mpr le)] at close
  omega

theorem square_mod (n : ℕ) : n^2 = 4*M n + n%2 ∧
    (n%4=2 → M n%2=1) := by
  unfold M
  obtain ⟨k,e|e|e|e⟩ : ∃ k, n=4*k ∨ n=4*k+1 ∨ n=4*k+2 ∨ n=4*k+3 :=
    ⟨n/4,by omega⟩
  · have : n^2 = 16*k^2 := by rw [e]; ring
    omega
  · have : n^2 = 16*k^2+8*k+1 := by rw [e]; ring
    omega
  · have : n^2 = 16*k^2+16*k+4 := by rw [e]; ring
    omega
  · have : n^2 = 16*k^2+24*k+9 := by rw [e]; ring
    omega

theorem estimate (hn : 5 ≤ n) (hk : k = (n-1)/2)
    (lo : a ≤ z k) (hi : z k ≤ a+3) (hi' : z k ≤ a+2 ∨ n%2=1) :
    let t := 2*(k+1+a-z k) - n
    8 * bill n (ramp k z) a ≤ ((n^2:ℕ):ℤ) + t^2 ∧
    8 * bill n (ramp k z) (a+2) ≤ ((n^2:ℕ):ℤ) + (t+4)^2 := by
  refine ⟨ramp_cost k n z a (by omega) (by omega),?_⟩
  have r := ramp_cost k n z (a+2) (by omega) (by omega)
  rw [show (2:ℤ)*(k+1+(a+2)-z k)-n = 2*(k+1+a-z k)-n+4 by omega] at r
  exact r

theorem middle_estimate (hn : 5 ≤ n) (hk : k = (n-1)/2)
    (hmid : z k = a + 1 ∨ (n%2=1 ∧ z k = a+2) ∨ (n%4=2 ∧ (z k = a ∨ z k = a+2))) :
    bill n (ramp k z) a + bill n (ramp k z) (a+2) ≤ (M n : ℤ)+1 := by
  obtain ⟨u,v⟩ := estimate (z := z) (a := a) hn hk (by omega) (by omega) (by omega)
  obtain ⟨p,q⟩ := square_mod n
  let t : ℤ := 2*(k+1+a-z k)-n
  have ht : t= -1 ∨ t= -2 ∨ t= -3 ∨ (n%4=2 ∧ (t=0 ∨ t= -4)) := by unfold t; omega
  change 8 * bill n (ramp k z) a ≤ _ + t^2 at u
  change 8 * bill n (ramp k z) (a+2) ≤ _ + (t+4)^2 at v
  rcases ht with h|h|h|⟨l,h|h⟩ <;> rw [h] at u v <;> norm_num at u v <;> rw [← Nat.cast_pow] at u v <;> omega

theorem end_estimate (hn : 5 ≤ n) (hk : k = (n-1)/2)
    (hmid : (n%2=1 ∧ (z k = a ∨ z k = a+3)) ∨ (n%4=0 ∧ (z k = a ∨ z k = a+2))) :
    bill n (ramp k z) a + bill n (ramp k z) (a+2) ≤ (M n : ℤ)+2+(n%2:ℕ) := by
  obtain ⟨u,v⟩ := estimate (z := z) (a := a) hn hk (by omega) (by omega) (by omega)
  obtain ⟨p,q⟩ := square_mod n
  let t : ℤ := 2*(k+1+a-z k)-n
  have ht : (n%2=1 ∧ (t=1 ∨ t= -5)) ∨ t=0 ∨ t= -4 := by unfold t; omega
  change 8 * bill n (ramp k z) a ≤ _ + t^2 at u
  change 8 * bill n (ramp k z) (a+2) ≤ _ + (t+4)^2 at v
  rcases ht with ⟨l,h|h⟩|h|h <;> rw [h] at u v <;> norm_num at u v <;> rw [← Nat.cast_pow] at u v <;> omega

theorem straight (hg : UnitGaps n z) (hk : k < n)
    (first : z 0 = ramp k z 0) (last : z (n-1) = ramp k z (n-1)) :
    ∀ i, i < n → z i = ramp k z i := by
  intro i hi
  have l := gap_length hg 0 i (by omega) hi
  have r := gap_length hg i (n-1) (by omega) (Nat.sub_lt (Nat.zero_lt_of_lt hk) (by decide))
  unfold ramp at *
  omega

/-- The unmarked label is 2. The other bit chooses between 0 and 1. -/
def opt : Bool → Bool → Door
  | true,false => .d20
  | true,true => .d21
  | false,false => .d02
  | false,true => .d12

def d (f : Vector6) (b : Bool) := min (f (opt b false)) (f (opt b true))

def toll (n a : ℕ) (b : Bool) := if b then n-a else a

def Regular (n : ℕ) (f : Vector6) := d f true + d f false ≤ M n+1

def Both (f : Vector6) (b : Bool) (t : ℕ) := ∀ j, 2*f (opt b j) ≤ t

def Wide (n a : ℕ) (f : Vector6) :=
  ∃ b, toll n a b = 2*((n/2+1)/2) ∧ Both f b (M n) ∧ Both f (!b) (M n+6)

def Short (a : ℕ) (f : Vector6) :=
  ∃ b, d f b ≤ 2 ∧ (toll 5 a b ≤ 3 ∨ (toll 5 a b ≤ 4 ∧ Both f b 4))

def Alternate (n a : ℕ) (f : Vector6) := Regular n f ∨ Wide n a f ∨ (n=5 ∧ Short a f)

structure Display (n a : ℕ) (f : Vector6) (z : ℕ → ℤ) (r : ℤ) (b : Bool) : Prop where
  near0 : (f (opt b false) : ℤ) ≤ bill n z r
  near1 : (f (opt b true) : ℤ) ≤ bill n z (r-1)
  far1 : (f (opt (!b) true) : ℤ) ≤ bill n z (r+2)
  far0 : (f (opt (!b) false) : ℤ) ≤ bill n z (r-3)
  far0' : (f (opt (!b) false) : ℤ) ≤ bill n z (r+3)
  size : toll n a b = ∑ i ∈ range n, if z i % 2 = r % 2 then 0 else 1

theorem same_side (hc : T.Connected) (hs : SplitSide T s) (hh : Height.Slope T h)
    (a : ℤ) : ∃ b, ∀ v, s v = b ↔ h v % 2 = a % 2 := by
  obtain ⟨o⟩ := hc.nonempty
  let b := if h o % 2 = a % 2 then s o else !(s o)
  have walk {i j : Fin n} (p : T.Walk i j) :
      (s j = b ↔ h j % 2 = a % 2) → (s i = b ↔ h i % 2 = a % 2) := by
    induction p with
    | nil => exact id
    | @cons u v w e _ ih =>
      intro hw
      have ne := hs u v e
      have sl := hh e
      have eq : s u = b ↔ s v ≠ b := by
        generalize b = x
        cases hu : s u <;> cases hv : s v <;> cases x <;> simp_all
      rw [eq, ne_eq, ih hw]
      omega
  refine ⟨b,fun v => walk (hc v o).some ?_⟩
  unfold b
  split <;> simp_all

theorem make_display (ht : T.IsTree) (hs : SplitSide T s) (hh : Height.Slope T h)
    (x : Proper3 T) (hx : Height.tone h = x.val)
    (e : Equiv.Perm (Fin n)) (he : ∀ i : Fin n, z i = h (e i))
    (ha : a % 3 = 2) : ∃ b, Display n (partSize s) (profile s x) z a b := by
  obtain ⟨b,hb⟩ := same_side ht.connected hs hh a
  have price (j : ℤ) (u : Door)
      (eq : ∀ v, (u.paint (s v)).val = (level h j v % 3).toNat) :
      (profile s x u : ℤ) ≤ bill n z j := by
    rw [bill_Q e he]
    have same : u.paint ∘ s = Height.tone (level h j) :=
      funext fun v => Fin.ext (eq v)
    apply Int.ofNat_le.mpr
    unfold profile dist3
    rw [same,← hx]
    apply Nat.sInf_le
    exact Height.realize hh (level_slope hh j) (by intro i; unfold level; split <;> omega)
      (gate_cost h j).le
  have colors (v : Fin n) :
      ((opt b false).paint (s v)).val = (level h a v % 3).toNat ∧
      ((opt b true).paint (s v)).val = (level h (a-1) v % 3).toNat ∧
      ((opt (!b) true).paint (s v)).val = (level h (a+2) v % 3).toNat ∧
      ((opt (!b) false).paint (s v)).val = (level h (a-3) v % 3).toNat ∧
      ((opt (!b) false).paint (s v)).val = (level h (a+3) v % 3).toNat := by
    have h1 := hb v
    clear * - ha h1
    cases b <;> cases hv : s v <;> simp [hv,opt,Door.paint,Door.left,Door.right,level] at h1 ⊢ <;>
      split_ifs <;> omega
  refine ⟨b,price _ _ (fun v => (colors v).1),price _ _ (fun v => (colors v).2.1),
    price _ _ (fun v => (colors v).2.2.1),price _ _ (fun v => (colors v).2.2.2.1),
    price _ _ (fun v => (colors v).2.2.2.2),?_⟩
  have eq : (∑ i ∈ range n, if z i % 2 = a % 2 then 0 else 1 : ℕ) =
      ∑ v, if s v = b then 0 else 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv e
    intro i
    simp only [he,hb]
  rw [eq,sum_ite,sum_const_zero,zero_add,sum_const,smul_eq_mul,mul_one]
  unfold toll partSize
  cases b
  · simp
  · have hcount := card_filter_add_card_filter_not (s := univ) (fun i => s i = true)
    rw [card_univ,Fintype.card_fin] at hcount
    simp only [ite_true]
    omega


variable {w : ℕ} {f : Vector6} {b : Bool}

theorem pair_bounds (D : Display n w f z a b) (bad : ¬Regular n f) :
    (M n:ℤ)+1 < bill n z a + bill n z (a+2) ∧
    (M n:ℤ)+1 < bill n z (a-3) + bill n z (a-3+2) := by
  have high : M n+1 < d f b + d f (!b) := by
    unfold Regular at bad
    cases b <;> simp only [Bool.not_false,Bool.not_true] <;> omega
  have h0 := D.near0
  have h1 := D.near1
  have h2 := D.far1
  have h3 := D.far0
  rw [show a-3+2 = a-1 by omega]
  unfold d at high
  omega

def Exceptional (n k : ℕ) (z : ℕ → ℤ) (a : ℤ) :=
  (n%2=1 ∧ z k = a) ∨ (n%4=0 ∧ (z k = a ∨ z k = a+2))

theorem exceptional (hn : 5 ≤ n) (hk : k = (n-1)/2)
    (hz : Ordered n z) (hg : UnitGaps n z)
    (lo : a ≤ z k) (hi : z k ≤ a+2) (D : Display n w f z a b)
    (bad : ¬Regular n f) : Exceptional n k z a := by
  have ex := (pair_bounds D bad).1
  have lb := compare_cost hz hg (show k < n by omega) lo (show z k ≤ a+3 by omega)
  unfold Exceptional
  by_contra no
  have mid := middle_estimate (z := z) (a := a) hn hk (by omega)
  omega

theorem fixed_ranks (hn : 5 ≤ n) (hk : k = (n-1)/2)
    (hz : Ordered n z) (hg : UnitGaps n z)
    (ex : Exceptional n k z a) (D : Display n w f z a b) (bad : ¬Regular n f)
    (i : ℕ) (lt : i < n)
    (sen : sensitive (ramp k z i-a) ∨ (n%2=1 ∧ sensitive (ramp k z i-(a-3)))) :
    z i = ramp k z i := by
  obtain ⟨u,v⟩ := pair_bounds D bad
  unfold Exceptional at ex
  rcases sen with sa|⟨odd,sa⟩
  · have endpt := end_estimate (z := z) (a := a) hn hk (by omega)
    exact no_loss hz hg (by omega) (by omega) (by omega) (by omega) i lt sa
  · have endpt := end_estimate (z := z) (a := a-3) hn hk (by omega)
    exact no_loss hz hg (by omega) (by omega) (by omega) (by omega) i lt sa

theorem straight_bad (hn : 6 ≤ n) (hk : k = (n-1)/2)
    (hz : Ordered n z) (hg : UnitGaps n z)
    (ex : Exceptional n k z a) (D : Display n w f z a b) (bad : ¬Regular n f) :
    ∀ i, i < n → z i = ramp k z i := by
  have fixed := fixed_ranks (by omega) hk hz hg ex D bad
  unfold Exceptional at ex
  apply straight hg (by omega)
  · apply fixed 0 (by omega)
    unfold ramp sensitive
    omega
  · apply fixed (n-1) (by omega)
    unfold ramp sensitive
    omega

theorem presentation (ht : T.IsTree) (hs : SplitSide T s) (hh : Height.Slope T h)
    (x : Proper3 T) (hx : Height.tone h = x.val)
    (e : Equiv.Perm (Fin n)) (he : ∀ i : Fin n, z i = h (e i)) (k : ℕ) :
    ∃ (a : ℤ) (b : Bool), a ≤ z k ∧ z k ≤ a+2 ∧ Display n (partSize s) (profile s x) z a b := by
  let r := z k - ((z k - 2) % 3)
  obtain ⟨b,D⟩ := make_display ht hs hh x hx e he (a := r) (by unfold r; omega)
  exact ⟨r,b,by unfold r; omega,by unfold r; omega,D⟩

theorem regular_nonpath (hn : 6 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (x : Proper3 T) (hp : ¬Cereceda.Path T) : Regular n (profile s x) := by
  obtain ⟨h,_,hh,_,_,hx,_⟩ := Height.tree_lifts ht x.property x.property
  obtain ⟨e,z,hz,he⟩ := sorted_heights h
  have hg := connected_gaps ht.connected hh hz e he
  let k := (n-1)/2
  obtain ⟨r,b,lo,hi,D⟩ := presentation ht hs hh x hx e he k
  by_contra bad
  have ex := exceptional (show 5 ≤ n by omega) rfl hz hg lo hi D bad
  have line := straight_bad hn rfl hz hg ex D bad
  apply hp
  apply parent_iso ht.connected e (fun i => i-1) (parent_tree (by omega) _ (by intros; omega))
  intro i j adj
  have h' := hh adj
  rw [← he, ← he, line i i.isLt, line j j.isLt] at h'
  unfold ramp at h'
  change (i.val < j.val ∧ j.val-1=i.val) ∨ (j.val < i.val ∧ i.val-1=j.val)
  omega


variable {w : ℕ} {f : Vector6} {b : Bool}

theorem bill_le (hn : 5 ≤ n) (line : ∀ i, i < n → z i = ramp k z i)
    (j t : ℤ) (ht : t ≤ 5)
    (lo : -t ≤ 2*(k+1+j-z k)-n) (hi : 2*(k+1+j-z k)-n ≤ t) :
    8 * bill n z j ≤ 4*(M n:ℤ) + (n%2:ℕ) + t^2 := by
  have eq : bill n z j = bill n (ramp k z) j :=
    sum_congr rfl (fun i hi => by rw [line i (mem_range.mp hi)])
  rw [eq]
  have up := ramp_cost k n z j (by omega) (by omega)
  have sq : (2*(k+1+j-z k)-n)^2 ≤ t^2 := by
    exact sq_le_sq' lo hi
  have sm := (square_mod n).1
  omega

theorem parity_count (k : ℕ) :
    (∑ i ∈ range (2*k+1), if i%2 = k%2 then 0 else 1 : ℕ) = 2*((k+1)/2) := by
  have even (m : ℕ) : (∑ i ∈ range (2*m), if i%2 = k%2 then 0 else 1 : ℕ) = m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih]
      split_ifs <;> omega
  rw [sum_range_succ,even k]
  split <;> omega

theorem odd_wide (hn : 5 ≤ n) (hk : k = (n-1)/2) (odd : n%2=1) (mid : z k=a)
    (D : Display n w f z a b) (line : ∀ i, i < n → z i = ramp k z i) :
    Wide n w f := by
  have near0 := bill_le hn line a 1 (by decide) (by omega) (by omega)
  have near1 := bill_le hn line (a-1) 1 (by decide) (by omega) (by omega)
  have far1 := bill_le hn line (a+2) 5 (by decide) (by omega) (by omega)
  have far0 := bill_le hn line (a-3) 5 (by decide) (by omega) (by omega)
  norm_num only [sq,Int.reduceMul] at near0 near1 far1 far0
  refine ⟨b,?_,?_,?_⟩
  · rw [D.size]
    have e : (∑ i ∈ range n, if z i % 2 = a % 2 then 0 else 1 : ℕ) =
        ∑ i ∈ range (2*k+1), if i%2 = k%2 then 0 else 1 := by
      apply sum_congr (by rw [show n=2*k+1 by omega])
      intro i hi
      rw [line i (by have := mem_range.mp hi; omega)]
      unfold ramp
      split_ifs <;> omega
    rw [e,parity_count]
    omega
  · have := D.near0
    have := D.near1
    intro j
    cases j <;> omega
  · have := D.far0
    have := D.far1
    intro j
    cases j <;> omega

theorem even_potential (hn : 5 ≤ n) (hk : k = (n-1)/2) (div : n%4=0)
    (mid : z k=a ∨ z k=a+2)
    (D : Display n w f z a b) (line : ∀ i, i < n → z i = ramp k z i) :
    potential f ≤ 2*M n+5 := by
  have ev : M n % 2 = 0 := by
    have e : n^2=16*(n/4)^2 := by
      conv => lhs; rw [show n=4*(n/4) by omega]
      ring
    unfold M
    omega
  have e : ∃ c, Both f c (M n) ∧ 2*d f (!c) ≤ M n+4 := by
    rcases mid with hm|hm
    · have p := bill_le hn line a 2 (by decide) (by omega) (by omega)
      have q := bill_le hn line (a-1) 2 (by decide) (by omega) (by omega)
      have r := bill_le hn line (a+2) 4 (by decide) (by omega) (by omega)
      norm_num only [sq,Int.reduceMul] at p q r
      have := D.near0
      have := D.near1
      have := D.far1
      refine ⟨b,fun j => ?_,?_⟩
      · cases j <;> omega
      · unfold d
        omega
    · have p := bill_le hn line (a+2) 2 (by decide) (by omega) (by omega)
      have q := bill_le hn line (a+3) 2 (by decide) (by omega) (by omega)
      have r := bill_le hn line a 4 (by decide) (by omega) (by omega)
      norm_num only [sq,Int.reduceMul] at p q r
      have := D.far1
      have := D.far0'
      have := D.near0
      refine ⟨!b,fun j => ?_,?_⟩
      · cases j <;> omega
      · rw [Bool.not_not]
        unfold d
        omega
  obtain ⟨c,hc,hd⟩ := e
  have u := hc false
  have v := hc true
  have penalty_le (i j : ℕ) : penalty i j ≤ i+j ∧ penalty i j ≤ 2*min i j+1 := by
    unfold penalty
    split <;> omega
  clear * - hd u v penalty_le
  have h1 := penalty_le (f .d20) (f .d21)
  have h2 := penalty_le (f .d02) (f .d12)
  unfold potential
  cases c <;> simp only [Bool.not_true,Bool.not_false,d,opt] at hd u v <;> omega


theorem five_short (hz : Ordered 5 z) (hg : UnitGaps 5 z) (mid : z 2=a)
    (D : Display 5 w f z a b) (bad : ¬Regular 5 f)
    (nl : ¬∀ i, i < 5 → z i = ramp 2 z i) : Short w f := by
  have ex : Exceptional 5 2 z a := .inl ⟨by decide,mid⟩
  have fr := fixed_ranks (k := 2) (by decide) rfl hz hg ex D bad
  have one := fr 1 (by decide) (by unfold ramp sensitive; omega)
  have three := fr 3 (by decide) (by unfold ramp sensitive; omega)
  have off : z 0 ≠ ramp 2 z 0 ∨ z 4 ≠ ramp 2 z 4 := by
    by_contra! hx
    exact nl (straight hg (by decide) hx.1 hx.2)
  unfold ramp at one three off
  have e0 := hz 0 1 (by decide) (by decide)
  have e1 := hg 0 (by decide)
  have e2 := hz 3 4 (by decide) (by decide)
  have e3 := hg 3 (by decide)
  norm_num at e1 e3
  have u := D.near0
  have v := D.near1
  have c := D.size
  simp only [bill,sum_range_succ,sum_range_zero,zero_add,← Int.natCast_natAbs] at u v c
  have c' : toll 5 w b ≤ 4 ∧ (3 < toll 5 w b → z 0 = a-1 ∧ z 4 = a+1) := by
    clear * - c mid one three e0 e1 e2 e3
    split_ifs at c <;> omega
  refine ⟨b,?_,?_⟩
  · unfold d
    omega
  · by_cases low : toll 5 w b ≤ 3
    · exact .inl low
    have := c'.2 (by omega)
    refine .inr ⟨c'.1,fun j => ?_⟩
    cases j <;> omega


theorem regular_potential (reg : Regular n f) : potential f ≤ 2*M n+4 := by
  simp only [Regular,d,opt] at reg
  unfold potential penalty
  split_ifs <;> omega

theorem dichotomy (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (x : Proper3 T) :
    (n%2=0 → potential (profile s x) ≤ 2*M n+5) ∧
    (n%2=1 → Alternate n (partSize s) (profile s x)) := by
  by_cases bad : Regular n (profile s x)
  · have := regular_potential bad
    exact ⟨fun _ => by omega, fun _ => .inl bad⟩
  obtain ⟨h,_,hh,_,_,hx,_⟩ := Height.tree_lifts ht x.property x.property
  obtain ⟨e,z,hz,he⟩ := sorted_heights h
  have hg := connected_gaps ht.connected hh hz e he
  let k := (n-1)/2
  obtain ⟨r,b,lo,hi,D⟩ := presentation ht hs hh x hx e he k
  have ex := exceptional (k := k) hn rfl hz hg lo hi D bad
  have straight_if (hn' : 6 ≤ n) := straight_bad hn' rfl hz hg ex D bad
  unfold Exceptional at ex
  constructor
  · intro even
    exact even_potential (k := k) hn rfl (by omega) (by omega) D (straight_if (by omega))
  · intro odd
    have hm : z k = r := by omega
    right
    by_cases line : ∀ i, i < n → z i = ramp k z i
    · exact .inl (odd_wide hn rfl odd hm D line)
    have hn5 : n = 5 := by
      by_contra ne
      exact line (straight_if (by omega))
    subst n
    exact .inr ⟨rfl,five_short hz hg hm D bad line⟩


variable {w : ℕ} {f : Vector6} {b : Bool}

variable {v : Vector6} {c : Bool} {t : ℕ}

theorem d_attained (f : Vector6) (b : Bool) : ∃ j, d f b = f (opt b j) := by
  unfold d
  rcases le_total (f (opt b false)) (f (opt b true)) with p|p
  · exact ⟨false,min_eq_left p⟩
  · exact ⟨true,min_eq_right p⟩

def crossing (n w : ℕ) (b c : Bool) := if b=c then toll n w b else n

theorem step (hw : w ≤ n) (f v : Vector6) (b c i j : Bool) :
    best w (n-w) 2 f v ≤ f (opt b i) + (crossing n w b c + if i=j then 1 else 0) + v (opt c j) := by
  have eq : K w (n-w) 2 (opt b i) (opt c j) = crossing n w b c + if i=j then 1 else 0 := by
    cases b <;> cases c <;> cases i <;> cases j <;>
      simp [K,slot,Door.left,Door.right,opt,crossing,toll] <;> omega
  rw [← eq]
  exact best_le _ _ _ _ _ _ _

theorem via_min (hw : w ≤ n) (f v : Vector6) (b c : Bool) :
    best w (n-w) 2 f v ≤ d f b + d v c + crossing n w b c + 1 := by
  obtain ⟨i,hi⟩ := d_attained f b
  obtain ⟨j,hj⟩ := d_attained v c
  have h := step hw f v b c i j
  split at h <;> omega

theorem via_both (hw : w ≤ n) (v : Vector6) (c : Bool) (hf : Both f b t) :
    2*best w (n-w) 2 f v ≤ t + 2*d v c + 2*crossing n w b c := by
  obtain ⟨j,hj⟩ := d_attained v c
  have h := step hw f v b c (!j) j
  rw [ite_eq_right (by cases j <;> decide)] at h
  have := hf (!j)
  omega

theorem swap_le (n w : ℕ) (f v : Vector6) :
    best w (n-w) 2 f v ≤ best w (n-w) 2 v f := by
  apply le_best.mpr
  intro u p
  have e : K w (n-w) 2 u p = K w (n-w) 2 p u := by
    cases u <;> cases p <;> rfl
  have := best_le w (n-w) 2 f v p u
  omega


theorem crossing_self (n w : ℕ) (b : Bool) : crossing n w b b = toll n w b := by
  simp [crossing]

theorem crossing_le (hw : w ≤ n) (b c : Bool) : crossing n w b c ≤ n := by
  unfold crossing toll
  split_ifs <;> omega

theorem wide_reg (hw : w ≤ n) (wide : Wide n w f) (reg : Regular n v) :
    best w (n-w) 2 f v ≤ U2 n := by
  obtain ⟨b,_,h,k⟩ := wide
  have x := via_both hw v b h
  have y := via_both hw v (!b) k
  rw [crossing_self] at x y
  unfold Regular at reg
  unfold U2
  cases b <;> simp only [Bool.not_false,Bool.not_true,toll,ite_true,Bool.false_eq_true,ite_false] at x y <;> omega

theorem wide_wide (hw : w ≤ n) (odd : n%2=1) (hf : Wide n w f) (hv : Wide n w v) :
    best w (n-w) 2 f v ≤ U2 n := by
  obtain ⟨b,xb,h,_⟩ := hf
  obtain ⟨c,xc,p,_⟩ := hv
  have eq : b = c := by
    cases b <;> cases c <;> simp [toll] at xb xc ⊢ <;> omega
  subst c
  have x := via_both hw v b h
  rw [crossing_self] at x
  have y := p false
  unfold d at x
  unfold U2
  omega

theorem wide_short (hw : w ≤ 5) (hf : Wide 5 w f) (hv : Short w v) :
    best w (5-w) 2 f v ≤ U2 5 := by
  obtain ⟨b,_,h,_⟩ := hf
  obtain ⟨c,p,_⟩ := hv
  have x := via_both hw v c h
  have y := crossing_le hw b c
  rw [show M 5=6 by decide] at x
  change _ ≤ 10
  omega

theorem short_short (hw : w ≤ 5) (hf : Short w f) (hv : Short w v) :
    best w (5-w) 2 f v ≤ U2 5 := by
  obtain ⟨b,h,_⟩ := hf
  obtain ⟨c,p,_⟩ := hv
  have x := via_min hw f v b c
  have y := crossing_le hw b c
  change _ ≤ 10
  omega

theorem short_regular (hw : w ≤ 5) (hf : Short w f) (reg : Regular 5 v) :
    best w (5-w) 2 f v ≤ U2 5 := by
  obtain ⟨b,h,hb⟩ := hf
  have x := via_min hw f v b (!b)
  have y := crossing_le hw b (!b)
  have z := via_min hw f v b b
  rw [crossing_self] at z
  have s : d v b + d v (!b) ≤ 7 := by
    change d v true + d v false ≤ 7 at reg
    cases b <;> simp only [Bool.not_true,Bool.not_false] <;> omega
  change _ ≤ 10
  rcases hb with c|⟨c,p⟩
  · omega
  have u := via_both hw v b p
  rw [crossing_self] at u
  omega


theorem odd_bound (hw : w ≤ n) (odd : n%2=1) (hf : Alternate n w f) (hv : Alternate n w v) :
    best w (n-w) 2 f v ≤ U2 n := by
  rcases hf with reg|wide|⟨rfl,small⟩
  · rcases hv with reg'|wide'|⟨rfl,small'⟩
    · have := two_average f v w (n-w)
      have := regular_potential reg
      have := regular_potential reg'
      unfold U2
      omega
    · exact (swap_le _ _ _ _).trans (wide_reg hw wide' reg)
    · exact (swap_le _ _ _ _).trans (short_regular hw small' reg)
  · rcases hv with reg'|wide'|⟨rfl,small'⟩
    · exact wide_reg hw wide reg'
    · exact wide_wide hw odd wide wide'
    · exact wide_short hw wide small'
  · rcases hv with reg'|wide'|⟨_,small'⟩
    · exact short_regular hw small reg'
    · exact (swap_le _ _ _ _).trans (wide_short hw wide' small)
    · exact short_short hw small small'

/-- The two-marked-colour objective is at most floor(n²/4)+floor(n/2)+2. -/
theorem F_two_le (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s) :
    F T s 2 ≤ U2 n := by
  apply F_le_iff.mpr
  intro x y
  obtain ⟨xe,xo⟩ := dichotomy hn ht hs x
  obtain ⟨ye,yo⟩ := dichotomy hn ht hs y
  have hw := part_le s
  by_cases odd : n%2=1
  · exact odd_bound hw odd (xo odd) (yo odd)
  have := two_average (profile s x) (profile s y) (partSize s) (n-partSize s)
  specialize xe (by omega)
  specialize ye (by omega)
  unfold U2
  omega

end Cereceda.ExchangeTwo
