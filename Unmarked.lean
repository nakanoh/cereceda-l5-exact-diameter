module
public import Median

/-! # The opposite unmarked doors
The two rays from a median of the sorted heights have increments zero
or one. We compare the costs along each ray with its triangular sum.
-/
@[expose] public section
namespace Cereceda.Unmarked
open Finset Median
variable {n k q : ℕ} {u v : ℕ → ℤ}

def D (i : ℤ) : ℕ := if i = 0 then 2 else i.natAbs

theorem D_neg (i : ℤ) : D (-i) = D i := by simp [D]

def sideCost (k : ℕ) (u : ℕ → ℤ) (j : ℤ) :=
  ∑ i ∈ range k, D (u (i+1)+j)

def tri (k : ℕ) := ∑ i ∈ range k, (i+1)

theorem tri_succ (k : ℕ) : tri (k+1) = tri k + (k+1) := sum_range_succ _ _
theorem tri_eq (k : ℕ) : 2 * tri k = k*(k+1) := by
  induction k with
  | zero => simp [tri]
  | succ k ih => rw [tri_succ, mul_add, ih]; ring

structure Ray (k : ℕ) (u : ℕ → ℤ) : Prop where
  start : u 0 = 0
  step : ∀ i, i < k → u i ≤ u (i+1) ∧ u (i+1) ≤ u i + 1

theorem Ray.shorten (h : Ray (k+1) u) : Ray k u :=
  ⟨h.start,fun i hi ↦ h.step i (by omega)⟩

theorem Ray.bound (h : Ray k u) (i : ℕ) (hi : i ≤ k) : 0 ≤ u i ∧ u i ≤ i := by
  induction i with
  | zero => simp [h.start]
  | succ i ih =>
    have := ih (by omega)
    have := h.step i hi
    omega

theorem side_succ (k : ℕ) (u : ℕ → ℤ) (j : ℤ) :
    sideCost (k+1) u j = sideCost k u j + D (u (k+1) + j) := sum_range_succ _ _

theorem center_ray (h : Ray k u) (hk : 2 ≤ k) :
    sideCost k u 0 ≤ tri k + if k = 2 then 1 else 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have a := h.bound 1 (by decide)
    have b := h.bound 2 (by decide)
    have t : tri 2 = 3 := by decide
    rw [t]
    simp only [Nat.reduceAdd, ↓reduceIte, sideCost, sum_range_succ, sum_range_zero, zero_add, add_zero, D]
    split_ifs <;> omega
  | succ k hk ih =>
    by_cases he : k = 2
    · subst k
      have a := h.bound 1 (by decide)
      have b := h.bound 2 (by decide)
      have c := h.bound 3 (by decide)
      have d := h.step 1 (by decide)
      have e := h.step 2 (by decide)
      simp only [Nat.reduceAdd] at *
      have t : tri 3 = 6 := by decide
      rw [t]
      simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, sideCost, sum_range_succ, sum_range_zero, zero_add, add_zero, D]
      split_ifs <;> omega
    have ind := ih h.shorten
    rw [ite_eq_right he] at ind
    have := h.bound (k+1) le_rfl
    rw [side_succ,tri_succ,add_zero,D]
    split_ifs <;> omega

theorem right_ray (h : Ray q v) :
    sideCost q v 1 ≤ tri q + q ∧ (sideCost q v 1 = tri q + q → v q = q) := by
  induction q with
  | zero => simp [sideCost,tri,h.start]
  | succ q ih =>
    have := (ih h.shorten).1
    have := h.bound (q+1) le_rfl
    rw [side_succ,tri_succ,D]
    split <;> omega

theorem left_small (h : Ray k u) (hk : 2 ≤ k) (hk' : k ≤ 4) :
    sideCost k u (-1) + k ≤ tri k + (if k = 4 then 2 else 3) ∧
    (tri k + 3 ≤ sideCost k u (-1) + k → sideCost k u 2 ≤ 3*k) ∧
    (3 ≤ k → tri k + 2 ≤ sideCost k u (-1) + k →
      u k = k ∨ sideCost k u 2 ≤ 3*k+1) := by
  have a := h.bound 1 (by omega)
  have b := h.step 1 (by omega)
  simp only [Nat.reduceAdd] at *
  have c : D (u 1 + -1) ≤ 2 ∧ (D (u 1 + -1) = 2 → u 1 = 1) := by
    unfold D; split <;> omega
  have d : D (u 2 + -1) ≤ 2 ∧ (D (u 2 + -1) = 2 → u 2 = 1) := by
    unfold D; split <;> omega
  have e (i : ℕ) (hi : i ≤ k) : D (u i + 2) = (u i).toNat + 2 := by
    have := h.bound i hi
    unfold D; split <;> omega
  by_cases h2 : k = 2
  · subst k
    simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, sideCost,sum_range_succ,sum_range_zero, zero_add, e 1 (by decide), e 2 (by decide),
      show tri 2 = 3 by decide]
    omega
  have f := h.step 2 (by omega)
  simp only [Nat.reduceAdd] at *
  have g : D (u 3 + -1) ≤ 2 ∧ (D (u 3 + -1) = 2 → u 3 = 1 ∨ u 3 = 3) := by
    unfold D; split <;> omega
  by_cases h3 : k = 3
  · subst k
    simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, sideCost,sum_range_succ,sum_range_zero, zero_add, e 1 (by decide), e 2 (by decide),
      e 3 (by decide),show tri 3 = 6 by decide]
    omega
  have he : k = 4 := by omega
  subst k
  have i := h.step 3 (by omega)
  simp only [Nat.reduceAdd] at *
  have j : D (u 4 + -1) ≤ 3 ∧ (D (u 4 + -1) = 3 → u 4 = 4) ∧
      (D (u 4 + -1) = 2 → u 4 = 1 ∨ u 4 = 3) := by
    unfold D; split <;> omega
  simp only [Nat.reduceAdd, ↓reduceIte, sideCost,sum_range_succ,sum_range_zero,zero_add, e 1 (by decide), e 2 (by decide),
    e 3 (by decide),e 4 (by decide),show tri 4 = 10 by decide]
  omega

theorem left_large (h : Ray k u) (hk : 4 ≤ k) :
    sideCost k u (-1) + k ≤ tri k + 2 ∧
    (5 ≤ k → sideCost k u (-1) + k = tri k + 2 → u k = k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have := (left_small h (by decide) le_rfl).1
    simp only [↓reduceIte] at this
    omega
  | succ k hk ih =>
    have := (ih h.shorten).1
    have := h.bound (k+1) le_rfl
    rw [side_succ,tri_succ,D]
    split <;> omega

theorem right_full (h : Ray q v) (he : v q = q) :
    ∀ i, i ≤ q → v i = i := by
  induction q with
  | zero => intro i hi; simp [show i = 0 by omega,h.start]
  | succ q ih =>
    have := h.bound q (by omega)
    have := h.step q (by omega)
    intro i hi
    by_cases lt : i ≤ q
    · exact ih h.shorten (by omega) i lt
    rw [show i = q+1 by omega,he]

theorem right_few (h : Ray (q+1) v) (hq : 2 ≤ q) (hq' : q ≤ 4)
    (near : tri (q+1) + (q+1) ≤ sideCost (q+1) v 1 + 1) :
    sideCost (q+1) v (-2) ≤ (if q = 2 then 5 else if q = 3 then 6 else 9) ∧
    (q = 2 → sideCost (q+1) v 1 = tri (q+1) + (q+1) → sideCost (q+1) v (-2) ≤ 4) := by
  obtain ⟨a,b⟩ := right_ray h.shorten
  have t := h.bound (q+1) le_rfl
  have p := h.step q (by omega)
  have r := h.bound q (by omega)
  have d : D (v (q+1) + 1) = (v (q+1)).toNat + 1 := by unfold D; split <;> omega
  rw [tri_succ, side_succ, d] at near
  have lo : (q:ℤ) ≤ v (q+1) := by omega
  have e : v q = q := by
    by_cases j : sideCost q v 1 = tri q + q
    · exact b j
    omega
  have f : sideCost q v (-2) = sideCost q (fun i ↦ i) (-2) := by
    apply sum_congr rfl
    intro i hi
    rw [right_full h.shorten e (i+1) (mem_range.mp hi)]
  rw [side_succ, f,side_succ,d,tri_succ]
  have v2 : sideCost 2 (fun i ↦ i) (-2) = 3 := by decide
  have v3 : sideCost 3 (fun i ↦ i) (-2) = 4 := by decide
  have v4 : sideCost 4 (fun i ↦ i) (-2) = 6 := by decide
  rcases show q = 2 ∨ q = 3 ∨ q = 4 by omega with h2|h3|h4
  · subst q
    rw [v2,D]
    split_ifs <;> omega
  · subst q
    rw [v3,D]
    split_ifs <;> omega
  · subst q
    rw [v4,D]
    split_ifs <;> omega

theorem balance (hn : n = k+q+1) (bal : k ≤ q+1 ∧ q ≤ k+1) :
    M n = tri k + tri q := by
  have e : n^2 + (k-q)^2 + (q-k)^2 = 2*(k*(k+1) + q*(q+1))+1 := by
    rcases show k = q ∨ k = q+1 ∨ q = k+1 by omega with e|e|e
    · subst k; rw [hn, Nat.sub_self]; ring
    · subst k; rw [hn, Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le (by omega : q ≤ q+1)]
      ring
    · subst q; rw [hn, Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le (by omega : k ≤ k+1)]
      ring
  rw [← tri_eq,← tri_eq] at e
  have l : (k-q)^2 ≤ 1 := Nat.pow_le_pow_left (by omega : k-q ≤ 1) 2
  have r : (q-k)^2 ≤ 1 := Nat.pow_le_pow_left (by omega : q-k ≤ 1) 2
  unfold M
  rcases le_total k q with le|le
  · rw [Nat.sub_eq_zero_of_le le] at e; omega
  · rw [Nat.sub_eq_zero_of_le le] at e; omega

theorem right_near (h : Ray q v) (hq : 3 ≤ q) (hq' : q ≤ 5)
    (near : tri q + q ≤ sideCost q v 1 + 1) :
    sideCost q v (-2) ≤ (if q = 3 then 5 else if q = 4 then 6 else 9) ∧
    (q = 3 → sideCost q v 1 = tri q + q → sideCost q v (-2) ≤ 4) := by
  cases q with
  | zero => omega
  | succ q =>
    have h' := right_few h (by omega) (by omega) near
    split_ifs at * <;> omega

theorem shift_bound (hn : 5 ≤ n) (he : n = k+q+1) (bal : k ≤ q+1 ∧ q ≤ k+1)
    (hu : Ray k u) (hv : Ray q v) {w : ℕ}
    (first : w ≤ 1 + sideCost k u (-1) + sideCost q v 1)
    (alt : w ≤ 2 + sideCost k u 2 + sideCost q v (-2)) :
    w ≤ U1 n ∧ (8 ≤ n → w = U1 n → u k = k ∧ v q = q) := by
  have hm := balance he bal
  have hk : 2 ≤ k := by omega
  obtain ⟨rv,rf⟩ := right_ray hv
  have hb : q ≤ k + bonus n := by unfold bonus; split <;> omega
  unfold U1
  by_cases extra : tri k + 3 ≤ sideCost k u (-1) + k
  · have hk' : k ≤ 3 := by
      by_contra! no
      have := (left_large hu (by omega)).1
      omega
    obtain ⟨up,short,_⟩ := left_small hu hk (by omega)
    rw [ite_eq_right (by omega : k ≠ 4)] at up
    have few := short extra
    by_cases good : w < M n + 3 + bonus n
    · omega
    have hn' : n ≤ 8 := by omega
    have hb' : bonus n = if n = 7 then 0 else 1 := by unfold bonus; split_ifs <;> omega
    by_cases hq : q < 3
    · split at hb' <;> omega
    have near : tri q + q ≤ sideCost q v 1 + 1 := by omega
    obtain ⟨small,exact'⟩ := right_near hv (by omega) (by omega) near
    rcases show n = 6 ∨ n = 7 ∨ n = 8 by omega with e|e|e
    · subst e
      have := show M 6 = 9 by decide
      split_ifs at * <;> omega
    · subst e
      have := show M 7 = 12 by decide
      split_ifs at * <;> omega
    · subst e
      have := show M 8 = 16 by decide
      split_ifs at * <;> omega
  refine ⟨by omega,?_⟩
  intro big eq
  have heq : sideCost k u (-1) + k = tri k + 2 := by omega
  have rhs : sideCost q v 1 = tri q + q := by omega
  refine ⟨?_,rf rhs⟩
  by_cases large : 5 ≤ k
  · exact (left_large hu (by omega)).2 large heq
  obtain (yes|small) := (left_small hu hk (by omega)).2.2 (by omega) heq.ge
  · exact yes
  have hq : 4 ≤ q := by omega
  have h' := (right_near hv (by omega) (by omega) (by omega)).1
  rcases show n = 8 ∨ n = 9 ∨ n = 10 by omega with e|e|e
  · subst e
    have := show M 8 = 16 by decide
    split_ifs at h' <;> omega
  · subst e
    have := show M 9 = 20 by decide
    split_ifs at h' <;> omega
  · subst e
    have := show M 10 = 25 by decide
    split_ifs at h' <;> omega

theorem middle_bound (hn : 5 ≤ n) (he : n = k+q+1) (bal : k ≤ q+1 ∧ q ≤ k+1)
    (hu : Ray k u) (hv : Ray q v) {w : ℕ}
    (first : w ≤ 2 + sideCost k u 0 + sideCost q v 0) :
    w ≤ U1 n ∧ (8 ≤ n → w = U1 n → u k = k ∧ v q = q) := by
  have hm := balance he bal
  have l := center_ray hu (by omega)
  have r := center_ray hv (by omega)
  unfold U1 bonus
  split_ifs at * <;> omega

def lower (z : ℕ → ℤ) (k : ℕ) (i : ℕ) := z k - z (k-i)
def upper (z : ℕ → ℤ) (k : ℕ) (i : ℕ) := z (k+i) - z k

variable {z : ℕ → ℤ}

theorem left_ray (hz : Ordered n z) (hg : UnitGaps n z) (hk : k < n) :
    Ray k (lower z k) := by
  refine ⟨by simp [lower],?_⟩
  intro i hi
  have a := hz (k-(i+1)) (k-i) (by omega) (by omega)
  have b := hg (k-(i+1)) (by omega)
  rw [show k-(i+1)+1 = k-i by omega] at b
  unfold lower
  omega

theorem upper_ray (hz : Ordered n z) (hg : UnitGaps n z) (hk : k+q < n) :
    Ray q (upper z k) := by
  refine ⟨by simp [upper],?_⟩
  intro i hi
  have a := hz (k+i) (k+i+1) (by omega) (by omega)
  have b := hg (k+i) (by omega)
  unfold upper
  rw [← add_assoc]
  omega

def W (n : ℕ) (z : ℕ → ℤ) (c : ℤ) : ℕ := ∑ i ∈ range n, D (z i - c)

theorem W_rays (z : ℕ → ℤ) (he : n = k+q+1) (j : ℤ) :
    W n z (z k + j) = D j + sideCost k (lower z k) j + sideCost q (upper z k) (-j) := by
  unfold W
  have e : n = (k+1)+q := by omega
  rw [e, sum_range_add, sum_range_succ,add_comm _ (D _),show z k-(z k+j) = -j by omega,D_neg]
  refine congrArg₂ (· + ·) (congrArg (D j + ·) ?_) ?_
  · unfold sideCost
    refine sum_bij' (fun i _ ↦ k-1-i) (fun i _ ↦ k-1-i) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_range] at *; omega
    · intro i hi; rw [mem_range] at *; omega
    · intro i hi; rw [mem_range] at hi; omega
    · intro i hi; rw [mem_range] at hi; omega
    intro i hi
    rw [mem_range] at hi
    unfold lower
    rw [show k-(k-1-i+1) = i by omega,← D_neg (z i-(z k+j))]
    congr 1
    omega
  · apply sum_congr rfl
    intro i _
    unfold upper
    rw [show k+1+i = k+(i+1) by omega]
    congr 1
    omega

theorem sorted_bound (hn : 5 ≤ n) (hz : Ordered n z) (hg : UnitGaps n z)
    {w : ℕ} (h : ∀ c : ℤ, c % 3 = 0 → w ≤ W n z c) :
    w ≤ U1 n ∧ (8 ≤ n → w = U1 n → z (n-1) - z 0 = (n:ℤ)-1) := by
  let k := (n-1)/2
  let q := n-1-k
  have he : n = k+q+1 := by dsimp [q,k]; omega
  have bal : k ≤ q+1 ∧ q ≤ k+1 := by dsimp [q,k]; omega
  have hu := left_ray hz hg (k := k) (by omega)
  have hv := upper_ray hz hg (k := k) (q := q) (by omega)
  have rays (j : ℤ) (hj : (z k+j) % 3 = 0) :
      w ≤ D j + sideCost k (lower z k) j + sideCost q (upper z k) (-j) := by
    rw [← W_rays z he]
    exact h _ hj
  have aux : w ≤ U1 n ∧ (8 ≤ n → w = U1 n → lower z k k = k ∧ upper z k q = q) := by
    rcases show (z k + -1)%3 = 0 ∨ (z k + 0)%3 = 0 ∨ (z k + 1)%3 = 0 by omega with e|e|e
    · exact shift_bound hn he bal hu hv (rays (-1) e) (rays 2 (by omega))
    · exact middle_bound hn he bal hu hv (rays 0 e)
    · have a := rays 1 e
      have b := rays (-2) (by omega)
      rw [add_right_comm] at a b
      obtain ⟨le,eq⟩ := shift_bound hn (show n = q+k+1 by omega) bal.symm hv hu a b
      exact ⟨le,fun big t ↦ (eq big t).symm⟩
  refine ⟨aux.1,fun big eq ↦ ?_⟩
  obtain ⟨l,r⟩ := aux.2 big eq
  simp only [lower,upper,Nat.sub_self,show k+q = n-1 by omega] at l r
  omega

end Cereceda.Unmarked
