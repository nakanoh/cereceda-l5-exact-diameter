module
public import Sharp
public import SmallShapes

/-!
# Exact diameter for the path of order four

The opposite pair bound is obtained by rounding the lower median to
the nearest multiple of three. Two exchanges cost at most three
exchanges for every pair of doors. A single explicit linear lift and
its negation realize the required lower bound with one exchange.
-/
@[expose] public section
namespace Cereceda
namespace SmallPath
open Finset Height Unmarked Median
variable {T : SimpleGraph (Fin 4)} {s : Fin 4 → Bool}

private theorem four_cost {z : ℕ → ℤ} (hz : Ordered 4 z) (hg : UnitGaps 4 z)
    {c : ℤ} (lo : z 1-1 ≤ c) (hi : c ≤ z 1+1) : W 4 z c ≤ 8 := by
  have a := hz 0 1 (by decide) (by decide)
  have b := hz 1 2 (by decide) (by decide)
  have d := hz 2 3 (by decide) (by decide)
  have u := hg 0 (by decide)
  have v := hg 1 (by decide)
  have w := hg 2 (by decide)
  norm_num at u v w
  have small (x : ℤ) (h : c-2 ≤ x) (k : x ≤ c+2) : D (x-c) ≤ 2 := by
    unfold D
    split <;> omega
  have p := small (z 0) (by omega) (by omega)
  have q := small (z 1) (by omega) (by omega)
  have r := small (z 2) (by omega) (by omega)
  norm_num [W,sum_range_succ]
  by_cases h : z 3 ≤ c+2
  · have := small (z 3) (by omega) h
    omega
  have v1 : z 1-c=1 := by omega
  have v3 : z 3-c=3 := by omega
  rw [v1,v3,show D 1=1 by decide,show D 3=3 by decide]
  omega

theorem one_le (ht : T.IsTree) (hs : SplitSide T s) : F T s 1 ≤ 8 := by
  apply one_upper
  intro x
  obtain ⟨h,_,hh,_,_,hx,_⟩ := tree_lifts ht x.property x.property
  obtain ⟨e,z,hz,he⟩ := sorted_heights h
  let c := z 1+1-(z 1+1)%3
  have upper := four_cost (c := c) hz (connected_gaps ht.connected hh hz e he)
    (by unfold c; omega) (by unfold c; omega)
  exact (opposite_le (by decide) ht hs hh x hx e he c (by unfold c; omega)).trans upper

open Rows SixLevels

theorem row : Row 4 (line 0) (six 2 2 4 2 6 4) := by
  intro d z
  unfold bill
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  cases d <;> norm_num [entry,evenSide,loc,leftH,rightH,six,line] <;> omega

theorem achieve (ht : T.IsTree) (hp : Path T) :
    ∃ s, SplitSide T s ∧ Attains T s 1 8 := by
  have h := on_path hp 0
  rw [no_fork] at h
  refine endpoints ht h row .add2 .sub1 ?_
  intro a b ha hb u q
  rw [size_line] at ha
  rw [show a=2 by omega,show b=2 by omega]
  cases u <;> cases q <;> decide

/-- The two exchanged labels include at least one label of every
two-cycle, so the swap surcharge is the same in both columns. -/
theorem two_le_three {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → Bool) :
    F G d 2 ≤ F G d 3 := by
  have doors (a b : ℕ) (u v : Door) : K a b 2 u v ≤ K a b 3 u v := by
    cases u <;> cases v <;> simp [K,slot,Door.left,Door.right]
  apply F_le_iff.mpr
  intro x y
  apply le_trans _ (cost_le_F d 3 x y)
  apply le_best.mpr
  intro u v
  exact (best_le _ _ 2 _ _ u v).trans (Nat.add_le_add_right
    (Nat.add_le_add_left (doors _ _ _ _) _) _)

theorem diameter (ht : T.IsTree) (hp : Path T) {r : ℕ} (hr : 1 ≤ r) :
    Diameter T r (if r=1 then 9 else if r=2 then 10 else H r + 9) := by
  obtain ⟨s,hs,lower⟩ := achieve ht hp
  have one := Nat.le_antisymm (one_le ht hs) lower.bound
  have zero : F T s 0 ≤ 6 := Spread.zero_upper (by decide) ht hs
  have three : F T s 3 ≤ 8 := Median.F_three_le (by decide) ht hs
  have two := (two_le_three T s).trans three
  have base := Height.base_le_zero ht hs
  have d := tree_score (by decide) ht hr hs
  suffices e : score (values T s) r = (if r=1 then 9 else if r=2 then 10 else H r+9) by
    rwa [← e]
  simp only [score,values,one]
  split
  · omega
  split
  · subst r
    norm_num [C]
    omega
  obtain ⟨a,b,c,e⟩ := coefficients (by omega : 3 ≤ r)
  rw [a,b,c,e]
  split <;> omega


theorem three {G : SimpleGraph (Fin 3)} (ht : G.IsTree) {r : ℕ} (hr : 1 ≤ r) :
    Star G ∧ Diameter G r (H r + 6) :=
  ⟨three_star ht,StarProof.exact_value (by decide) ht (three_star ht) hr⟩

theorem four (ht : T.IsTree) {r : ℕ} (hr : 1 ≤ r) :
    ∃ d, Diameter T r d ∧ (d = H r + 8 ↔ Star T) ∧ (d = H r + 9 ↔ Path T) := by
  have st (h : Star T) : Diameter T r (H r+8) :=
    StarProof.exact_value (by decide) ht h hr
  have pt (h : Path T) : Diameter T r (H r+9) := by
    have d := diameter ht h hr
    suffices e : (if r=1 then 9 else if r=2 then 10 else H r+9) = H r+9 by rwa [e] at d
    split_ifs <;> unfold H <;> omega
  by_cases star : Star T
  · exact ⟨_,st star,iff_of_true rfl star,
      ⟨fun e => False.elim (by omega),fun path => (st star).unique (pt path)⟩⟩
  have path := four_path_of_not_star ht star
  exact ⟨_,pt path,⟨fun e => False.elim (by omega),fun h => (pt path).unique (st h)⟩,
    iff_of_true rfl path⟩

end SmallPath
end Cereceda
