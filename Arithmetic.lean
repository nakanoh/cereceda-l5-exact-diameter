module
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Explicit formulas and envelope comparisons
The offset uses a single numerator to preserve the floor for r = 1,2.
No graph or profile assumption is needed for the identities here. -/
@[expose] public section
namespace Cereceda
def M (n : ℕ) := n^2/4
def H (r : ℕ) := (3*r-3)/2
def eta (n : ℕ) := if n%4 = 0 then 0 else 1
def bonus (n : ℕ) := if n%2 = 0 ∨ n = 5 then 1 else 0
def low (n r : ℕ) := H r + 2*n
def high (n r : ℕ) :=
  if r = 1 then M n + 4 + bonus n
  else if r = 2 then M n + n/2 + 4 else H r + n + M n + eta n

def C (r t : ℕ) := r + (r-t)/2

structure Data where
  d : ℕ
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ

def score (x : Data) (r : ℕ) :=
  if r = 1 then max x.d (1+x.f1)
  else if r = 2 then max (C r 0+x.f0) (max (C r 1+x.f1) (C r 2+x.f2))
  else max (max (C r 0+x.f0) (C r 1+x.f1)) (max (C r 2+x.f2) (C r 3+x.f3))

theorem offset {r : ℕ} (hr : 3 ≤ r) : H r = r+(r-3)/2 := by unfold H; omega

theorem coefficients {r : ℕ} (hr : 3 ≤ r) :
    C r 0 = H r+1+(if r%2=0 then 1 else 0) ∧ C r 1 = H r+1 ∧
    C r 2 = H r+(if r%2=0 then 1 else 0) ∧ C r 3 = H r := by
  unfold H C
  split <;> omega

theorem score_recurrence (x : Data) {r : ℕ} (hr : 3 ≤ r) :
    score x (r+2) = score x r+3 := by
  have shift (t : ℕ) (ht : t ≤ 3) : C (r+2) t = C r t+3 := by unfold C; omega
  simp only [score, ite_eq_right (show r+2 ≠ 1 by omega), ite_eq_right (show r+2 ≠ 2 by omega),
    ite_eq_right (show r ≠ 1 by omega), ite_eq_right (show r ≠ 2 by omega),
    shift 0 (by decide),shift 1 (by decide),shift 2 (by decide),shift 3 (by decide)]
  omega

theorem high_quadratic {n r : ℕ} (hn : 5 ≤ n) (hr : 1 ≤ r) : high n r ≤ (n+r)^2 := by
  have a : 5*n ≤ n^2 := by nlinarith
  have b : 5*r ≤ n*r := by nlinarith
  have c : (n+r)^2 = n^2+2*(n*r)+r^2 := by ring
  unfold high M H bonus eta
  split_ifs <;> omega

variable {n r : ℕ} {x : Data}

structure Upper (n : ℕ) (x : Data) : Prop where
  base_le : x.d ≤ x.f0
  zero : x.f0 ≤ M n+2
  one : x.f1 ≤ M n+3+bonus n
  two : x.f2 ≤ M n+n/2+2
  three : x.f3 ≤ n+M n+eta n

theorem Upper.first (h : Upper n x) :
    score x 1 ≤ high n 1 ∧ (score x 1 = high n 1 ↔ x.f1 = M n+3+bonus n) := by
  have := h.base_le
  have := h.zero
  have := h.one
  simp only [score,high,ite_true]
  omega

theorem Upper.second (hn : 5 ≤ n) (h : Upper n x)
    (tie : n = 5 → x.f1 = M n+3+bonus n → x.f2 = M n+n/2+2) :
    score x 2 ≤ high n 2 ∧ (score x 2 = high n 2 ↔ x.f2 = M n+n/2+2) := by
  have := h.zero
  have := h.one
  have := h.two
  have : bonus n ≤ 1 := by unfold bonus; split <;> omega
  simp only [score,high,ite_eq_right (show 2 ≠ (1:ℕ) by decide),ite_true,C]
  by_cases e : n = 5
  · have he := tie e
    omega
  omega

theorem Upper.many (hn : 5 ≤ n) (hr : 3 ≤ r) (h : Upper n x) :
    score x r ≤ high n r ∧ (score x r = high n r ↔ x.f3 = n+M n+eta n) := by
  have := h.zero
  have := h.one
  have := h.two
  have := h.three
  have : bonus n ≤ 1 := by unfold bonus; split <;> omega
  have : 5 < n+eta n ∧ n/2+3 < n+eta n := by unfold eta; split <;> omega
  obtain ⟨a,b,c,d⟩ := coefficients hr
  simp only [score,high,ite_eq_right (show r ≠ 1 by omega), ite_eq_right (show r ≠ 2 by omega),a,b,c,d]
  split <;> omega

theorem strict_ordinary (hr : 1 ≤ r) (h : 2*n ≤ x.f1) : low n r < score x r := by
  unfold low H score C
  split_ifs <;> omega

theorem strict_exception (hr : 2 ≤ r) (h : 2*n ≤ x.f2) (k : 2*n < x.f3) :
    low n r < score x r := by
  unfold low H score C
  split_ifs <;> omega

theorem exact_exception (h : x.d ≤ 2*n) (k : x.f1+1 = 2*n) :
    score x 1 = low n 1 := by
  simp only [score,low,H,ite_true]
  omega

end Cereceda
