module
public import Opposite

/-! # Equality on the short rays
The only extra cases have at most three sorted heights on either
side of the median. The two tests come from the same door pair. -/
@[expose] public section
namespace Cereceda.Unmarked
open Finset Median Height
variable {n k q : ℕ} {u v : ℕ → ℤ}

inductive Row where
  | five | six | long | mixed | short

def Row.len : Row → ℕ
  | .five => 5
  | .six => 6
  | _ => 7

def Row.val (r : Row) (i : ℕ) : ℤ :=
  match r with
  | .five => max 0 (i-1:ℤ)
  | .six => min 3 (max 0 (i-1:ℤ))
  | .long => max 0 (i-2:ℤ)
  | .mixed => if i = 0 then -1 else max 0 (i-2:ℤ)
  | .short => min 3 (max 0 (i-2:ℤ))

def Candidate (n k q : ℕ) (u v : ℕ → ℤ) : Prop :=
  (6 ≤ n ∧ u k = k ∧ v q = q) ∨
    ∃ r : Row, n = r.len ∧ ∀ i : Fin n,
      (if i.val ≤ k then 1-u (k-i.val) else 1+v (i.val-k)) = r.val i

theorem small_left (h : Ray k u) (hk : 2 ≤ k) (hk' : k ≤ 3)
    (near : tri k + 2 ≤ sideCost k u (-1) + k) :
    (u k = k ∧ sideCost k u (-1) + k = tri k + 2) ∨
    (u 1 = 1 ∧ u 2 = 1 ∧ (k = 3 → u 3 = 1) ∧
      sideCost k u (-1) + k = tri k + 3 ∧ sideCost k u 2 = 3*k) ∨
    (k = 3 ∧ u 1 = 1 ∧ u 2 = 1 ∧ u 3 = 2 ∧ sideCost k u (-1) = 5) ∨
    (sideCost k u 2 + 1 ≤ 3*k ∧ sideCost k u (-1) + k = tri k + 2) := by
  have a := h.bound 1 (by omega)
  have b := h.step 1 (by omega)
  simp only [Nat.reduceAdd] at b
  have d (i : ℕ) (hi : i ≤ k) : D (u i + 2) = (u i).toNat + 2 := by
    have := h.bound i hi
    unfold D; split <;> omega
  have f (i : ℕ) (hi : i ≤ k) : D (u i + -1) =
      if u i = 1 then 2 else if u i = 3 then 2 else 1 := by
    have := h.bound i hi
    unfold D; split_ifs <;> omega
  by_cases h2 : k = 2
  · subst k
    simp only [sideCost,sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd,d 1 (by decide),
      d 2 (by decide),f 1 (by decide),f 2 (by decide),show tri 2 = 3 by decide] at near ⊢
    split_ifs at * <;> omega
  have h3 : k = 3 := by omega
  subst k
  have c := h.step 2 (by decide)
  simp only [Nat.reduceAdd] at c
  simp only [sideCost,sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd,d 1 (by decide),
    d 2 (by decide),d 3 (by decide),f 1 (by decide),f 2 (by decide),f 3 (by decide),
    show tri 3 = 6 by decide] at near ⊢
  split_ifs at * <;> first | omega | (right; right; left; exact ⟨trivial, by omega,by omega,by omega,by decide⟩)

theorem small_right (h : Ray q v) (hq : 2 ≤ q) (hq' : q ≤ 3)
    (near : tri q + q ≤ sideCost q v 1 + 1) :
    (v q = q ∧ sideCost q v 1 = tri q + q ∧ (q = 3 → sideCost q v (-2) = 4)) ∨
    (sideCost q v 1 + 1 = tri q + q ∧ (q = 3 → v 1 = 1 ∧ v 2 = 2 ∧ v 3 = 2)) := by
  have a := h.bound 1 (by omega)
  have b := h.step 1 (by omega)
  simp only [Nat.reduceAdd] at b
  have d (i : ℕ) (hi : i ≤ q) : D (v i + 1) = (v i).toNat + 1 := by
    have := h.bound i hi
    unfold D; split <;> omega
  by_cases h2 : q = 2
  · subst q
    simp only [sideCost,sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd,d 1 (by decide),
      d 2 (by decide),show tri 2 = 3 by decide] at near ⊢
    omega
  have h3 : q = 3 := by omega
  subst q
  have c := h.step 2 (by decide)
  simp only [Nat.reduceAdd] at c
  simp only [sideCost,sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd,d 1 (by decide),
    d 2 (by decide),d 3 (by decide),show tri 3 = 6 by decide] at near ⊢
  by_cases he : v 3 = 3
  · left
    have e1 : v 1 = 1 := by omega
    have e2 : v 2 = 2 := by omega
    rw [e1,e2,he]
    decide
  omega

theorem small_shift (hn : 5 ≤ n) (hn' : n ≤ 7) (he : n = k+q+1)
    (bal : k ≤ q+1 ∧ q ≤ k+1) (hu : Ray k u) (hv : Ray q v)
    (first : U1 n ≤ 1 + sideCost k u (-1) + sideCost q v 1)
    (alt : U1 n ≤ 2 + sideCost k u 2 + sideCost q v (-2)) : Candidate n k q u v := by
  have hm := balance he bal
  have hleft := (left_small hu (by omega) (by omega)).1
  rw [ite_eq_right (by omega : k ≠ 4)] at hleft
  have hright := (right_ray hv).1
  have lb : tri k + tri q + 3 + (q-k) + (if n = 5 then 1 else 0) ≤ U1 n := by
    unfold U1 bonus
    split_ifs <;> omega
  have rev : k ≤ q := by
    have := show k > q → U1 n = M n + 4 by unfold U1 bonus; split <;> omega
    omega
  have ls := small_left hu (by omega) (by omega) (by omega)
  have rs := small_right hv (by omega) (by omega) (by omega)
  have t2 : tri 2 = 3 := by decide
  have t3 : tri 3 = 6 := by decide
  have special : n = 5 → tri k+tri q+4 ≤ U1 n := by split at lb <;> omega
  have up : n = 6 → U1 n = 13 := by intro e; subst e; decide
  have mid : n = 7 → U1 n = 15 := by intro e; subst e; decide
  rcases ls with ⟨f,g⟩|⟨a,b,c,d,r⟩|⟨h3,a,b,c,d⟩|⟨a,b⟩
  · left
    refine ⟨by omega,f,?_⟩
    rcases rs with l|r
    · exact l.1
    omega
  · right
    rcases rs with ⟨e,p,t⟩|⟨p,t⟩
    · have w := right_full hv e
      have x1 := w 1 (by omega)
      have x2 := w 2 (by omega)
      have xn : n ≠ 6 := by omega
      by_cases eq : n = 5
      · have k2 : k = 2 := by omega
        subst eq
        subst k
        refine ⟨.five,rfl,?_⟩
        simp [Fin.forall_fin_succ, Row.val,hu.start,a,b,x1,x2]
      have n7 : n = 7 := by omega
      have k3 : k = 3 := by omega
      have x3 := w 3 (by omega)
      subst n7
      subst k
      refine ⟨.long,rfl,?_⟩
      simp [Fin.forall_fin_succ,Row.val,hu.start,a,b,c rfl,x1,x2,x3]
    · obtain ⟨x1,x2,x3⟩ := t (by omega)
      by_cases eq : n = 6
      · have k2 : k = 2 := by omega
        subst eq
        subst k
        refine ⟨.six,rfl,?_⟩
        simp [Fin.forall_fin_succ,Row.val,hu.start,a,b,x1,x2,x3]
      have n7 : n = 7 := by omega
      have k3 : k = 3 := by omega
      subst n7
      subst k
      refine ⟨.short,rfl,?_⟩
      simp [Fin.forall_fin_succ,Row.val,hu.start,a,b,c rfl,x1,x2,x3]
  · right
    have n7 : n = 7 := by omega
    have q3 : q = 3 := by omega
    subst h3
    subst q3
    subst n7
    have w := right_full hv (show v 3 = 3 by omega)
    refine ⟨.mixed,rfl,?_⟩
    simp [Fin.forall_fin_succ,Row.val,hu.start,a,b,c,w 1 (by decide),w 2 (by decide),w 3 (by decide)]
  · have q3 : q = 3 := by omega
    subst q3
    omega

end Cereceda.Unmarked
