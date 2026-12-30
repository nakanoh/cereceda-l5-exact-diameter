module
public import Ends
/-! # Explicit witnesses for the four small exceptional isomorphism classes -/
@[expose] public section
namespace Cereceda.Rows
open Finset SixLevels
variable {n : ℕ} {T : SimpleGraph (Fin n)}

theorem from_parent {p : ℕ → ℕ} {w : ℕ → ℤ}
    (h : Nonempty (T ≃g parentGraph n p))
    (sl : ∀ i j : Fin n, i.val < j.val → p j.val = i.val →
      w i = w j + 1 ∨ w j = w i + 1) : Realizes T w := by
  obtain ⟨e⟩ := h
  refine ⟨e.toEquiv,?_⟩
  intro i j a
  rcases e.map_rel_iff.mpr a with ⟨l,p⟩|⟨l,p⟩
  · exact sl _ _ l p
  · exact (sl _ _ l p).symm

def five : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | _ => 0

set_option maxHeartbeats 3000000 in
theorem five_costs : Row 5 (five) (six 3 3 4 2 7 6) := by
  intro d z
  unfold bill
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  cases d <;> norm_num [entry,evenSide,loc,leftH,rightH,six,five] <;> omega

theorem five_attain {G : SimpleGraph (Fin 5)} (ht : G.IsTree)
    (hp : Nonempty (G ≃g parentGraph 5 (forkParent 5))) :
    ∃ s, SplitSide G s ∧ Attains G s 1 (U1 5) := by
  have r : Realizes G five := from_parent hp (by decide)
  apply endpoints ht r five_costs .add2 .sub1
  intro a b ha hb u q
  have l : a = 3 := ha.trans (by decide)
  have j : b = 2 := by omega
  rw [l,j]
  cases u <;> cases q <;> decide

def doubleSix : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | 3 => 0
  | 4 => 3
  | _ => 3

set_option maxHeartbeats 3000000 in
theorem doubleSix_costs : Row 6 (doubleSix) (six 3 4 6 3 9 6) := by
  intro d z
  unfold bill
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  cases d <;> norm_num [entry,evenSide,loc,leftH,rightH,six,doubleSix] <;> omega

theorem doubleSix_attain {G : SimpleGraph (Fin 6)} (ht : G.IsTree)
    (hp : Nonempty (G ≃g parentGraph 6 (fun i => if i ≤ 3 then 0 else 1))) :
    ∃ s, SplitSide G s ∧ Attains G s 1 (U1 6) := by
  have r : Realizes G doubleSix := from_parent hp (by decide)
  apply endpoints ht r doubleSix_costs .add2 .sub1
  intro a b ha hb u q
  have l : a = 3 := ha.trans (by decide)
  have j : b = 3 := by omega
  rw [l,j]
  cases u <;> cases q <;> decide

def sevenA : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 2
  | 5 => 3
  | _ => 4

set_option maxHeartbeats 3000000 in
theorem sevenA_costs : Row 7 (sevenA) (six 5 5 6 4 10 8) := by
  intro d z
  unfold bill
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  cases d <;> norm_num [entry,evenSide,loc,leftH,rightH,six,sevenA] <;> omega

theorem sevenA_attain {G : SimpleGraph (Fin 7)} (ht : G.IsTree)
    (hp : Nonempty (G ≃g parentGraph 7 (fun i => if i ≤ 4 then 0 else i-1))) :
    ∃ s, SplitSide G s ∧ Attains G s 1 (U1 7) := by
  have r : Realizes G sevenA := from_parent hp (by decide)
  apply endpoints ht r sevenA_costs .add2 .sub1
  intro a b ha hb u q
  have l : a = 5 := ha.trans (by decide)
  have j : b = 2 := by omega
  rw [l,j]
  cases u <;> cases q <;> decide

def sevenB : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 3
  | 5 => 4
  | _ => 5

set_option maxHeartbeats 3000000 in
theorem sevenB_costs : Row 7 (sevenB) (six 5 5 10 6 8 6) := by
  intro d z
  unfold bill
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  cases d <;> norm_num [entry,evenSide,loc,leftH,rightH,six,sevenB] <;> omega

theorem sevenB_attain {G : SimpleGraph (Fin 7)} (ht : G.IsTree)
    (hp : Nonempty (G ≃g parentGraph 7 (fun i => if i ≤ 2 ∨ i = 4 then 0 else i-1))) :
    ∃ s, SplitSide G s ∧ Attains G s 1 (U1 7) := by
  have r : Realizes G sevenB := from_parent hp (by decide)
  apply endpoints ht r sevenB_costs .add1 .sub2
  intro a b ha hb u q
  have l : a = 3 := ha.trans (by decide)
  have j : b = 4 := by omega
  rw [l,j]
  cases u <;> cases q <;> decide

theorem one_witness (hn : 5 ≤ n) (ht : T.IsTree) (hm : MaxOne T) :
    ∃ s, SplitSide T s ∧ Attains T s 1 (U1 n) := by
  rcases hm with ⟨rfl,h⟩|⟨h,p⟩|⟨rfl,h⟩|⟨rfl,h|h⟩
  · exact five_attain ht h
  · obtain ⟨k,v,f,g,c⟩ := path1 h
    exact c.attain hn ht (on_path p k)
  · exact doubleSix_attain ht h
  · exact sevenA_attain ht h
  · exact sevenB_attain ht h

end Cereceda.Rows
