module
public import Rows

/-! # Extension by four for paths and forks -/
@[expose] public section
namespace Cereceda.Rows
open Finset Height SixLevels
variable {n k t : ℕ} {T : SimpleGraph (Fin n)} {v : Vector6} {b : Bool} {f g : Label}
def line (k i : ℕ) : ℤ := i - 2*(k:ℤ)
def listH (b : Bool) (k i : ℕ) := line k (if b ∧ i=0 then 1 else i)
def loss (b : Bool) (d : Door) := if b ∧ rightH d < leftH d then 1 else 0
def goal (n t : ℕ) := if t=1 then U1 n else U2 n
def left (n : ℕ) (b : Bool) := n-n/2-b.toNat
def right (n : ℕ) (b : Bool) := n/2+b.toNat

theorem ev_iff (a : ℤ) : evenSide a = true ↔ a%2=0 := by simp [evenSide]
theorem no_fork : listH false k = line k := by funext i; simp [listH]

theorem size_line (k n : ℕ) : size n (line k) = n-n/2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold size at *
    rw [sum_range_succ,ih]
    simp only [ev_iff,line]
    split <;> omega

theorem change_first (n : ℕ) (a b : ℕ → ℕ) (p : ∀ i, i ≠ 0 → a i = b i) :
    (∑ i ∈ range (n+1), a i)+b 0 = (∑ i ∈ range (n+1), b i)+a 0 := by
  rw [sum_range_succ',sum_range_succ']
  simp_rw [fun i => p (i+1) (by omega)]
  omega

theorem size_list (hn : 1 ≤ n) : size n (listH b k) = left n b := by
  cases b
  · simpa [no_fork,left] using size_line k n
  cases n with
  | zero => omega
  | succ n =>
    have e := change_first n (fun i => if evenSide (listH true k i) then 1 else 0)
      (fun i => if evenSide (line k i) then 1 else 0) (by intro i hi; simp [listH,hi])
    change size (n+1) (listH true k) + _ = size (n+1) (line k) + _ at e
    rw [size_line] at e
    have u : evenSide (line k 0) = true := by simp [evenSide,line]
    have w : evenSide (listH true k 0) = false := by simp [evenSide,line,listH]
    rw [u,w] at e
    simp only [ite_true,Bool.false_eq_true,ite_false] at e
    simp only [left,Bool.toNat_true]
    omega

theorem adjust (hn : 1 ≤ n) (r : Row n (line k) v) :
    Row n (listH b k) (fun d => v d - loss b d) := by
  cases b
  · simpa [no_fork,loss] using r
  cases n with
  | zero => omega
  | succ n =>
    intro d z
    have e := change_first n (fun i => entry d z (listH true k i))
      (fun i => entry d z (line k i)) (by intro i hi; simp [listH,hi])
    change bill (n+1) (listH true k) d z + _ = bill (n+1) (line k) d z + _ at e
    have diff : entry d z (line k 0) ≤ entry d z (listH true k 0) + 2*loss true d := by
      have u : evenSide (line k 0) = true := by simp [evenSide,line]
      have w : evenSide (listH true k 0) = false := by simp [evenSide,line,listH]
      simp only [entry,u,w,loc,ite_true,Bool.false_eq_true,ite_false]
      cases d <;> simp [leftH,rightH,loss,line,listH] <;> omega
    have := r d z
    dsimp only
    omega

theorem grow_row (r : Row n (line k) v) :
    Row (n+4) (line (k+1)) (fun d => v d + n+2) := by
  intro d z
  let f (i : ℕ) := entry d z (line (k+1) i)
  have e : bill (n+4) (line (k+1)) d z =
      f 0+f 1 + bill n (line k) d z + f (n+2)+f (n+3) := by
    change (∑ i ∈ range (n+4), f i) = _
    rw [sum_range_succ,sum_range_succ,show n+2=2+n by omega,sum_range_add]
    have shift (i : ℕ) : f (2+i) = entry d z (line k i) := by
      dsimp [f]; rw [show line (k+1) (2+i) = line k i by unfold line; omega]
    rw [show 2+n=n+2 by omega]
    simp_rw [shift]
    rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
    unfold bill
    omega
  have low : 2*n+4 ≤ f 0+f 1 + f (n+2)+f (n+3) := by
    simp only [f,entry,loc,ev_iff,line]
    split_ifs <;> omega
  rw [e]
  have := r d z
  dsimp only
  omega

structure Certificate (n k t : ℕ) (b : Bool) (v : Vector6) (f g : Label) : Prop where
  row : Row n (line k) v
  pay : ∀ u q, goal n t + loss b (perm f u) + loss b (perm g q) ≤
    v (perm f u) + K (left n b) (right n b) t u q + v (perm g q)

theorem grow_K (n : ℕ) (hn : 1 ≤ n) (b : Bool) (u q : Door) (t : ℕ) (ht : t=1 ∨ t=2) :
    K (left n b) (right n b) t u q + (if t=1 then 0 else 2) ≤
    K (left (n+4) b) (right (n+4) b) t u q := by
  have l : left (n+4) b = left n b+2 := by cases b <;> simp [left] <;> omega
  have r : right (n+4) b = right n b+2 := by unfold right; omega
  rw [l,r]
  rcases ht with rfl|rfl <;> cases u <;> cases q <;>
    simp [K,slot,Door.left,Door.right] <;> omega

theorem Certificate.step (c : Certificate n k t b v f g) (ht : t=1 ∨ t=2)
    (hn : 6 ≤ n ∨ (5 ≤ n ∧ t=2)) :
    Certificate (n+4) (k+1) t b (fun d => v d+n+2) f g := by
  refine ⟨grow_row c.row,?_⟩
  intro u q
  have a := c.pay u q
  have j := grow_K n (by omega) b u q t ht
  have m : M (n+4) = M n+2*n+4 := by
    unfold M
    rw [show (n+4)^2 = n^2 + 8*n + 16 by ring]
    omega
  have l : goal (n+4) t = goal n t + 2*n+4 + (if t=1 then 0 else 2) := by
    unfold goal U1 U2 bonus
    rw [m]
    split_ifs <;> omega
  rw [l]
  omega

theorem Certificate.attain (c : Certificate n k t b v f g) (hn : 5 ≤ n) (ht : T.IsTree)
    (real : Realizes T (listH b k)) : ∃ s, SplitSide T s ∧ Attains T s t (goal n t) := by
  apply endpoints ht real (adjust (by omega) c.row) f g
  intro a b' ha hb u q
  rw [size_list (by omega)] at ha
  have rb : b' = right n b := by cases b <;> simp [left,right] at ha ⊢ <;> omega
  rw [rb,ha]
  have := c.pay u q
  omega

end Cereceda.Rows
