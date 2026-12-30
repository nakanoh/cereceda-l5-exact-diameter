module
public import Rigidity
public import ExchangeTwo

/-!
# Lower witnesses with three exchanged colours

The integer cut after d entries gives the exact single-gate cost
M d + M (n-d) on a path. On the fork the last entry is replaced by
an extra zero. Completing the square places all gates of low cost in
a central interval of length at most two.
-/
@[expose] public section
namespace Cereceda
namespace Witness
open Finset Height Median

variable {n : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool} {h : Fin n → ℤ}

theorem lift_gate (hn : 2 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (hh : Slope T h) (u : Door) :
    ∃ j : ℤ, tone (level h j) = u.paint ∘ s ∧
      Q h j ≤ profile s ⟨tone h, proper hh⟩ u := by
  obtain ⟨a,b,e,ha,hb⟩ := oriented_edge hs (has_edge hn ht)
  obtain ⟨k,hk,hp,hc,hd⟩ := lift_path hh (dist3_reach ht (proper hh) (door_proper hs u))
  have sl := hk e
  have eq (x y : Fin n) (hy : s x = s y) : k x % 3 = k y % 3 := by
    have htone : tone k x = tone k y := by rw [hc]; simp [hy]
    simp only [Fin.ext_iff, tone] at htone
    omega
  have walk {v w : Fin n} (p : T.Walk v w) (hw : w = a) :
      (s v = false ∧ k v = k a) ∨ (s v = true ∧ k v = k b) := by
    induction p with
    | nil => subst_vars; exact Or.inl ⟨ha,rfl⟩
    | @cons x y z g _ ih =>
      have ne := hs x y g
      have sl' := hk g
      rcases ih hw with ⟨hy,ky⟩|⟨hy,ky⟩
      · have hx : s x = true := by simpa [hy] using ne
        have := eq x b (hx.trans hb.symm)
        right
        exact ⟨hx,by omega⟩
      · have hx : s x = false := by simpa [hy] using ne
        have := eq x a (hx.trans ha.symm)
        left
        exact ⟨hx,by omega⟩
  have hl : level h (min (k a) (k b)) = k := by
    funext v
    have := hp v
    have := walk (ht.connected v a).some rfl
    unfold level
    split <;> omega
  refine ⟨_,by rw [hl,hc],?_⟩
  have eg := gate_cost h (min (k a) (k b))
  rw [hl] at eg
  change Q h (min _ _) ≤ dist3 T (tone h) (u.paint ∘ s)
  omega

private theorem equal_door (hn : 2 ≤ n) (ht : T.IsTree) (hh : Slope T h)
    {u v : Door} {j k : ℤ} (hu : tone (level h j) = u.paint ∘ s)
    (hv : tone (level h k) = v.paint ∘ s) (he : sign u = sign v)
    (h₁ : j ≤ k+1) (h₂ : k ≤ j+1) : u = v := by
  obtain ⟨a,b,e⟩ := has_edge hn ht
  have pick : ∃ x, level h j x = level h k x := by
    have := hh e
    by_cases ha : level h j a = level h k a
    · exact ⟨_,ha⟩
    refine ⟨b,?_⟩
    unfold level at ha ⊢
    split_ifs at * <;> omega
  obtain ⟨x,hx⟩ := pick
  have eq : (u.paint ∘ s) x = (v.paint ∘ s) x := by
    rw [← hu, ← hv, same_tone, hx]
  simp only [Function.comp_apply] at eq
  cases f : s x <;> rw [f] at eq <;> cases u <;> cases v <;> first | rfl | contradiction

private theorem same_door (hn : 2 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    {u v : Door} (eq : u.paint ∘ s = v.paint ∘ s) : u = v := by
  obtain ⟨a,b,_,ha,hb⟩ := oriented_edge hs (has_edge hn ht)
  have e := congrFun eq a
  have f := congrFun eq b
  simp only [Function.comp_apply,ha,hb] at e f
  cases u <;> cases v <;> first | rfl | contradiction

/-- Bounds and the width of the critical gate intervals. -/
def Narrow (m : ℕ) (h : Fin n → ℤ) (c : ℤ) : Prop :=
  ∀ j : ℤ, m ≤ 2*Q h j + 2 ∧
    (2*Q h j + 2 = m → 2*(j+1) = c) ∧
    (2*Q h j + 1 = m → c-1 ≤ 2*(j+1) ∧ 2*(j+1) ≤ c+1) ∧
    (2*Q h j ≤ m → c-2 ≤ 2*(j+1) ∧ 2*(j+1) ≤ c+2)

theorem rigid_of_narrow (hn : 2 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (hh : Slope T h) {m : ℕ} {c : ℤ} (hc : Narrow m h c) :
    Rigid m (profile s ⟨tone h, proper hh⟩) := by
  let f := profile s (⟨tone h, proper hh⟩ : Proper3 T)
  choose j eq lower using lift_gate hn ht hs hh
  change ∀ u, Q h (j u) ≤ f u at lower
  change Rigid m f
  have low (u : Door) : m ≤ 2*f u + 2 := by
    have := lower u
    have := (hc (j u)).1
    omega
  by_cases hi : ∀ u, m ≤ 2*f u
  · exact Or.inl hi
  push Not at hi
  obtain ⟨w,hw⟩ := hi
  have := low w
  rcases show m = 2*f w+1 ∨ m = 2*f w+2 by omega with h1|h2
  · refine Or.inr (Or.inl ⟨f w,h1,fun u => ?_,?_⟩)
    · have := low u
      omega
    intro u v hu hv he
    have near (x : Door) (hx : f x = f w) :
        c-1 ≤ 2*(j x+1) ∧ 2*(j x+1) ≤ c+1 := by
      have := lower x
      have := (hc (j x)).1
      exact (hc (j x)).2.2.1 (by omega)
    have := near u hu
    have := near v hv
    exact equal_door hn ht hh (eq u) (eq v) he (by omega) (by omega)
  have center (u : Door) (hu : f u ≤ f w) : 2*(j u+1) = c := by
    have := lower u
    have := (hc (j u)).1
    exact (hc (j u)).2.1 (by omega)
  have ew := center w le_rfl
  refine Or.inr (Or.inr ⟨f w,w,h2,rfl,?_,?_⟩)
  · intro u hu
    by_contra! bad
    have := center u (by omega)
    apply hu
    apply same_door hn ht hs
    rw [← eq, ← eq, show j u = j w by omega]
  · intro u hu he
    by_contra! bad
    have := lower u
    have := (hc (j u)).2.2.2 (by omega)
    exact hu (equal_door hn ht hh (eq u) (eq w) he (by omega) (by omega))

private theorem square (t : ℤ) : t^2 = 4*(t^2/4) + t%2 := by
  obtain ⟨k,h|h⟩ : ∃ k : ℤ, t = 2*k ∨ t = 2*k+1 := ⟨t/2,by omega⟩
  · subst t
    rw [show (2*k)^2 = 4*k^2 by ring]
    omega
  · subst t
    rw [show (2*k+1)^2 = 4*k^2 + 4*k + 1 by ring]
    omega

private theorem sq_M (n : ℕ) : (n:ℤ)^2 = 4*(M n:ℤ) + (n:ℤ)%2 := by
  have e := square n
  rw [← Nat.cast_pow] at e ⊢
  unfold M
  omega

private theorem even_U3 (h : n%2 = 0) : U3 n % 2 = 0 := by
  let k := n / 2
  have e : n = 2*k := by unfold k; omega
  have a : n^2 = 4*k^2 := by rw [e]; ring
  have b := square k
  rw [← Nat.cast_pow] at b
  unfold U3 eta M
  rw [a]
  split <;> omega

theorem path_square (n : ℕ) (d : ℤ) :
    4*(U3 n:ℤ) + (2*d-n)^2 ≤ 8*(d^2/4 + ((n:ℤ)-d)^2/4) + 8 := by
  have e := sq_M n
  have a := square d
  have b := square ((n:ℤ)-d)
  have f : (n:ℤ)^2 + (2*d-n)^2 = 2*d^2 + 2*((n:ℤ)-d)^2 := by ring
  have g : U3 n ≤ M n + 1 := by unfold U3 eta; split <;> omega
  omega

private theorem fork_square (h4 : n%4 = 0) (d : ℤ) :
    4*(U3 n:ℤ) + (2*d-(n-2:ℤ))^2 ≤
      8*(d^2/4 + ((n:ℤ)-1-d)^2/4 + d/2) + 8 := by
  have e := sq_M n
  have a := square d
  have b := square ((n:ℤ)-1-d)
  have f : (n:ℤ)^2 + (2*d-(n-2:ℤ))^2 =
      2*d^2 + 2*((n:ℤ)-1-d)^2 + 4*d + 2 := by ring
  have g : U3 n = M n := by simp [U3,eta,h4]
  omega

def clip (N : ℕ) (t : ℤ) := min (N:ℤ) (max 0 t)

private theorem radius {m N : ℕ} {c : ℤ} (hl : 3 ≤ c) (hu : c+3 ≤ 2*(N:ℤ))
    (ho : c%2 = 0 → m%2 = 0)
    (sq : ∀ j : ℤ, 4*(m:ℤ) + (2*clip N (j+1)-c)^2 ≤ 8*(Q h j:ℤ)+8) :
    Narrow m h c := by
  intro j
  have a := sq j
  let d := clip N (j+1)
  change 4*(m:ℤ) + (2*d-c)^2 ≤ 8*(Q h j:ℤ)+8 at a
  have b : 0 ≤ (2*d-c)^2 := sq_nonneg _
  by_cases low : 2*Q h j ≤ m
  · have upper : (2*d-c)^2 ≤ 8 := by omega
    have e : -2 ≤ 2*d-c ∧ 2*d-c ≤ 2 := by
      constructor
      · by_contra! bad
        have : 2*d-c ≤ -3 := by omega
        nlinarith
      · by_contra! bad
        have : 3 ≤ 2*d-c := by omega
        nlinarith
    have ed : d = j+1 := by unfold d clip at *; omega
    refine ⟨by omega,?_,?_,by omega⟩
    · intro hm
      have zero : (2*d-c)^2 = 0 := by omega
      have := sq_eq_zero_iff.mp zero
      omega
    · intro hm
      have hc : c%2 ≠ 0 := fun he => by have := ho he; omega
      omega
  · omega

private theorem clip_gate (N : ℕ) (j : ℤ) {i : ℤ} (hl : 0 ≤ i) (hu : i < N) :
    |(i - clip N (j+1) + 1)/2| ≤ |(i-j)/2| := by
  simp only [← Int.natCast_natAbs,clip]
  omega

theorem cast_Q (h : Fin n → ℤ) (j : ℤ) :
    (Q h j:ℤ) = ∑ v, |(h v-j)/2| := by
  rw [Q,Nat.cast_sum]
  apply sum_congr rfl
  intro v _
  unfold level
  rw [← Int.natCast_natAbs]
  split <;> omega

theorem path_cost (e : Equiv.Perm (Fin n)) (he : ∀ v, h v = (e v).val)
    (j : ℤ) (d : ℤ) (hd : d = clip n (j+1)) :
    d^2/4+((n:ℤ)-d)^2/4 ≤ (Q h j : ℤ) := by
  have dl : 0 ≤ d := by unfold clip at hd; omega
  have du : d ≤ n := by unfold clip at hd; omega
  rw [← ExchangeTwo.path_Q n d dl du, ← Fin.sum_univ_eq_sum_range,cast_Q]
  rw [← Equiv.sum_comp e (fun i : Fin n => |((i.val:ℤ)-d+1)/2|)]
  apply sum_le_sum
  intro i _
  rw [he,hd]
  exact clip_gate _ _ (by omega) (by omega)


theorem fork_cost {N : ℕ} {h : Fin (N+1) → ℤ} (e : Equiv.Perm (Fin (N+1)))
    (he : ∀ v, h v = if (e v).val = N then 0 else ↑(e v).val)
    (j : ℤ) (d : ℤ) (hd : d = clip N (j+1)) :
    d^2/4+((N:ℤ)-d)^2/4+d/2 ≤ (Q h j : ℤ) := by
  have dl : 0 ≤ d := by unfold clip at hd; omega
  have du : d ≤ N := by unfold clip at hd; omega
  let z (i : ℕ) : ℤ := if i = N then 0 else i
  let f (i : ℕ) := |(z i-j)/2|
  have total : (Q h j:ℤ) = (∑ i ∈ range N, f i) + f N := by
    rw [← sum_range_succ, ← Fin.sum_univ_eq_sum_range, cast_Q]
    exact Fintype.sum_equiv e _ _ (fun i => by unfold f z; rw [he])
  rw [← ExchangeTwo.path_Q N d dl du,total]
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    have lt := mem_range.mp hi
    unfold f z
    rw [ite_eq_right lt.ne,hd]
    exact clip_gate _ _ (by omega) (by omega)
  · by_cases h0 : 0 < N
    · have := clip_gate N j (i := 0) le_rfl (by omega)
      unfold f z
      rw [ite_eq_left rfl,hd]
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at this
      rw [← Int.natCast_natAbs]
      omega
    · have : 0 ≤ f N := abs_nonneg _
      omega

theorem path_narrow (hn : 5 ≤ n) (e : Equiv.Perm (Fin n)) (he : ∀ v, h v = (e v).val) :
    Narrow (U3 n) h n := by
  apply radius (N := n) (by omega) (by omega) (fun h => even_U3 (by omega))
  intro j
  have := path_cost e he j _ rfl
  have := path_square n (clip n (j+1))
  omega

theorem fork_narrow {N : ℕ} {h : Fin (N+1) → ℤ} (hn : 5 ≤ N+1) (h4 : (N+1)%4 = 0)
    (e : Equiv.Perm (Fin (N+1)))
    (he : ∀ v, h v = if (e v).val = N then 0 else ↑(e v).val) :
    Narrow (U3 (N+1)) h ((↑(N+1:ℕ):ℤ)-2) := by
  apply radius (N := N) (by omega) (by omega) (fun _ => even_U3 (by omega))
  intro j
  have := fork_cost e he j _ rfl
  have p := fork_square h4 (clip N (j+1))
  rw [show (↑(N+1:ℕ):ℤ)-1 = N by omega] at p
  omega

theorem path_labels (hp : Path T) : ∃ h : Fin n → ℤ, Slope T h ∧
    ∃ e : Equiv.Perm (Fin n), ∀ v, h v = (e v).val := by
  obtain ⟨e⟩ := hp
  refine ⟨fun v => ↑(e v).val,?_,e.toEquiv,fun _ => rfl⟩
  intro x y g
  rw [← e.map_adj_iff] at g
  change ((e x).val < (e y).val ∧ (e y).val-1 = (e x).val) ∨
    ((e y).val < (e x).val ∧ (e x).val-1 = (e y).val) at g
  dsimp only
  omega

theorem fork_labels {N : ℕ} {T : SimpleGraph (Fin (N+1))} (hn : 5 ≤ N+1)
    (hp : Fork T) : ∃ h : Fin (N+1) → ℤ, Slope T h ∧
      ∃ e : Equiv.Perm (Fin (N+1)), ∀ v,
        h v = if (e v).val = N then 0 else ↑(e v).val := by
  obtain ⟨e⟩ := hp
  refine ⟨fun v => if (e v).val = N then 0 else ↑(e v).val,?_,e.toEquiv,fun _ => rfl⟩
  intro x y g
  rw [← e.map_adj_iff] at g
  change ((e x).val < (e y).val ∧ forkParent (N+1) (e y).val = (e x).val) ∨
    ((e y).val < (e x).val ∧ forkParent (N+1) (e x).val = (e y).val) at g
  unfold forkParent at g
  dsimp only
  split_ifs at * <;> omega

end Witness
open Witness Height
variable {n : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool}

/-- Matching lower witnesses on every path and on forks of order divisible by four. -/
theorem median_witness (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s) (hp : MaxMany T) :
    ∃ x : Proper3 T, Rigid (U3 n) (profile s x) := by
  rcases hp with path|⟨h4,fork⟩
  · obtain ⟨h,hh,e,he⟩ := path_labels path
    exact ⟨⟨tone h,proper hh⟩,
      rigid_of_narrow (by omega) ht hs hh (path_narrow hn e he)⟩
  cases n with
  | zero => omega
  | succ N =>
    obtain ⟨h,hh,e,he⟩ := fork_labels hn fork
    exact ⟨⟨tone h,proper hh⟩,
      rigid_of_narrow (by omega) ht hs hh (fork_narrow hn h4 e he)⟩

/-- Exact extremal classification of the full palette exchange term. -/
theorem Median.F_three_exact (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s) :
    F T s 3 ≤ n+U3 n ∧ (F T s 3 = n+U3 n ↔ MaxMany T) := by
  have up := Median.F_three_le (by omega : 2 ≤ n) ht hs
  refine ⟨up, Median.F_three_necessary hn ht hs, fun hp => Nat.le_antisymm up ?_⟩
  obtain ⟨x,rig⟩ := median_witness hn ht hs hp
  have lo := (three_lower rig (partSize s) (n-partSize s)).trans (cost_le_F s 3 x x)
  rwa [Nat.add_sub_of_le (part_le s)] at lo

end Cereceda
