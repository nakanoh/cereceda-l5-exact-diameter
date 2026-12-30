module
public import Median

/-!
# The two endpoint repetitions of a height sequence

Rotating the ascending order, or reversing and rotating the descending
order, puts the repeated height at the two endpoints of the fork.
Unit slopes imply edge containment. Tree maximality promotes it to equality.
-/

@[expose] public section
namespace Cereceda.Median
open Finset
variable {n : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool}
variable {h : Fin n → ℤ} {z : ℕ → ℤ}

def forkLabel (n i : ℕ) := if i+1 = n then 0 else i

theorem fork_of_rank (hn : 5 ≤ n) (ht : T.IsTree) (hh : Height.Slope T h)
    (e : Equiv.Perm (Fin n)) (a : ℤ)
    (he : ∀ i : Fin n, h (e i) = a + forkLabel n i) : Fork T := by
  have tr := parent_tree (n := n) (by omega) (forkParent n)
    (by intros; unfold forkParent; split <;> omega)
  apply parent_iso ht.connected e _ tr
  · intro i j b
    have eq := hh (show T.Adj (e i) (e j) from b)
    rw [he,he] at eq
    change (i.val < j.val ∧ forkParent n j.val = i.val) ∨
      (j.val < i.val ∧ forkParent n i.val = j.val)
    unfold forkParent
    unfold forkLabel at eq
    split_ifs at * <;> omega

theorem fork_of_flat (hn : 5 ≤ n) (ht : T.IsTree) (hh : Height.Slope T h)
    (e : Equiv.Perm (Fin n)) (he : ∀ i : Fin n, z i = h (e i)) {k : ℕ}
    (edge : k = 0 ∨ k+2 = n)
    (form : ∀ i, i < n → z i = z 0 + (i:ℤ) - if k < i then 1 else 0) : Fork T := by
  rcases edge with first|last
  · let f (i : Fin n) : Fin n := ⟨if i.val+1=n then 0 else i.val+1,by split <;> omega⟩
    have inj : Function.Injective f := by
      intro i j h
      have := congrArg Fin.val h
      simp only [f] at this
      split_ifs at this <;> omega
    let g := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
    apply fork_of_rank hn ht hh (g.trans e) (z 0)
    intro i
    change h (e (f i)) = _
    rw [← he,form _ (f i).isLt]
    simp only [f,forkLabel]
    split_ifs <;> omega
  · let f (i : Fin n) : Fin n := ⟨if i.val+1=n then n-1 else n-2-i.val,by split <;> omega⟩
    have inj : Function.Injective f := by
      intro i j h
      have := congrArg Fin.val h
      simp only [f] at this
      split_ifs at this <;> omega
    let g := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
    have neg : Height.Slope T (fun i ↦ -h i) := by
      intro u v b
      have := hh b
      dsimp only
      omega
    apply fork_of_rank hn ht neg (g.trans e) (-(z 0 + (n:ℤ)-2))
    intro i
    change -h (e (f i)) = _
    rw [← he,form _ (f i).isLt]
    simp only [f,forkLabel]
    split_ifs <;> omega

theorem strict_profile (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (x : Proper3 T) (a : ℕ) (ha : a ≤ 1) (bad : a = 1 → ¬MaxMany T) :
    Flexible (U3 n-a) (profile s x) :=
  profile_flexible_sharp hn ht hs (fun _ _ hh e he _ edge form ↦
    fork_of_flat hn ht hh e he edge form) x a ha bad

/-- On every other tree the full-exchange term stays strictly below its
global upper bound. -/
theorem F_three_lt (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (bad : ¬MaxMany T) : F T s 3 < n + U3 n := by
  have le : F T s 3 ≤ n + (U3 n-1) := by
    apply F_le_iff.mpr
    intro x y
    have bound := three_upper (strict_profile hn ht hs x 1 le_rfl (fun _ ↦ bad))
      (strict_profile hn ht hs y 1 le_rfl (fun _ ↦ bad)) (partSize s) (n-partSize s)
    rwa [Nat.add_sub_of_le (part_le s)] at bound
  have pos : 5 ≤ n^2 := hn.trans (Nat.le_self_pow (by decide) _)
  unfold U3 M at *
  omega

theorem F_three_necessary (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (e : F T s 3 = n + U3 n) : MaxMany T := by
  by_contra bad
  exact (F_three_lt hn ht hs bad).ne e

end Cereceda.Median
