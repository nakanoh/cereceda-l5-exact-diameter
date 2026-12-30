module
public import Results
public import Exceptions
public import ShortOne
public import Witness
public import Five
public import SharpTwo

/-! # Sharp bounds and equality cases for the actual diameter
The orientation used to exhibit a pair of extremal endpoints need not
agree with the orientation used for the upper bounds. Uniqueness of
diameter makes this choice immaterial. -/
@[expose] public section
namespace Cereceda
variable {n r m : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool}

theorem all_upper (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s) :
    Upper n (values T s) :=
  ⟨Height.base_le_zero ht hs,Spread.zero_upper (by omega) ht hs,
    Unmarked.F_one_le hn ht hs,ExchangeTwo.F_two_le hn ht hs,
    by simpa only [values,U3,Nat.add_assoc] using (Median.F_three_exact hn ht hs).1⟩

theorem high_bound (hn : 5 ≤ n) (ht : T.IsTree) (hr : 1 ≤ r) (hd : Diameter T r m) :
    m ≤ high n r := by
  obtain ⟨s,hs⟩ := tree_split ht
  rw [hd.unique (tree_score (by omega) ht hr hs)]
  have upper := all_upper hn ht hs
  by_cases a : r=1
  · subst r; exact upper.first.1
  by_cases b : r=2
  · subst r
    have := upper.zero
    have := upper.one
    have := upper.two
    have : bonus n ≤ 1 := by unfold bonus; split <;> omega
    simp only [score,high,ite_eq_right (show 2 ≠ (1:ℕ) by decide),ite_true,C]
    omega
  exact (upper.many hn (by omega)).1

theorem high_sufficient (hn : 5 ≤ n) (ht : T.IsTree) (hr : 1 ≤ r)
    (shape : MaximumShape T r) : Diameter T r (high n r) := by
  unfold MaximumShape at shape
  split at shape
  · subst r
    obtain ⟨s,hs,w⟩ := Rows.one_witness hn ht shape
    have up := (all_upper hn ht hs).first
    have eq := up.2.mpr (Nat.le_antisymm (Unmarked.F_one_le hn ht hs) w.bound)
    rw [←eq]
    exact tree_score (by omega) ht hr hs
  · split at shape
    · subst r
      obtain ⟨s,hs,w⟩ := Rows.two_witness hn ht shape
      have d := tree_score (by omega) ht hr hs
      have up := high_bound hn ht hr d
      have lo : high n 2 ≤ score (values T s) 2 := by
        have lb := w.bound
        simp only [score,high,ite_eq_right (show 2 ≠ (1:ℕ) by decide),ite_true,C,values]
        unfold U2 at lb
        omega
      rwa [Nat.le_antisymm up lo] at d
    · obtain ⟨s,hs⟩ := tree_split ht
      have up := (all_upper hn ht hs).many hn (show 3 ≤ r by omega)
      have eq := up.2.mpr (by
        simpa only [values,U3,Nat.add_assoc] using (Median.F_three_exact hn ht hs).2.mpr shape)
      rw [←eq]
      exact tree_score (by omega) ht hr hs

theorem high_attained (hn : 5 ≤ n) (hr : 1 ≤ r) :
    ∃ G : SimpleGraph (Fin n), G.IsTree ∧ Diameter G r (high n r) := by
  obtain ⟨G,hg,g⟩ := exists_max_shape hn r
  exact ⟨G,hg,high_sufficient hn hg hr g⟩

theorem high_necessary (hn : 5 ≤ n) (ht : T.IsTree) (hr : 1 ≤ r)
    (two : ∀ s, SplitSide T s → F T s 2 = U2 n → MaxTwo T)
    (hd : Diameter T r (high n r)) : MaximumShape T r := by
  obtain ⟨s,hs⟩ := tree_split ht
  have e := (tree_score (by omega) ht hr hs).unique hd
  have h := all_upper hn ht hs
  unfold MaximumShape
  split
  · subst r
    exact Unmarked.one_necessary hn ht hs (h.first.2.mp e)
  · split
    · subst r
      have ef : F T s 2 = U2 n ∨ n=5 ∧ F T s 1 = U1 n := by
        have l := h.zero
        have u := h.one
        have v := h.two
        simp only [values] at l u v
        simp only [score,high,ite_eq_right (show 2 ≠ (1:ℕ) by decide),ite_true,C,values] at e
        unfold U1 U2
        have : bonus n ≤ 1 := by unfold bonus; split <;> omega
        omega
      rcases ef with p|⟨a,q⟩
      · exact two s hs p
      have sh := Unmarked.one_necessary hn ht hs q
      unfold MaxOne DoubleSix Seven at sh
      right
      refine ⟨by omega,?_⟩
      rcases sh with w|w|w|w
      · exact w.2
      all_goals omega
    · apply (Median.F_three_exact hn ht hs).2.mp
      simpa only [values,U3,Nat.add_assoc] using (h.many hn (show 3 ≤ r by omega)).2.mp e

end Cereceda
