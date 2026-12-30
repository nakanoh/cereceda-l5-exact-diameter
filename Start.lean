module
public import Grow

/-! # Initial rows for the four residue classes
The inequalities in z apply to every lift of a door. The six entries
are the distances used in the endpoint construction. -/
@[expose] public section
namespace Cereceda.Rows
open Finset SixLevels

def Ready (n t : ℕ) (b : Bool) :=
  ∃ k v f g, Certificate n k t b v f g

set_option maxHeartbeats 3000000 in
theorem line5 : Row 5 (line 0) (six 3 3 6 4 6 4) := by
  intro d z
  unfold bill
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  cases d <;> norm_num [entry,evenSide,loc,leftH,rightH,six,line] <;> omega

theorem ready5_2_0 : Ready 5 2 false := by
  refine ⟨0,(six 3 3 6 4 6 4),.add0,.add0,line5,?_⟩
  intro u q
  cases u <;> cases q <;> decide

theorem ready5_2_1 : Ready 5 2 true := by
  refine ⟨0,(six 3 3 6 4 6 4),.add1,.sub2,line5,?_⟩
  intro u q
  cases u <;> cases q <;> decide

set_option maxHeartbeats 3000000 in
theorem line6 : Row 6 (line 0) (six 4 5 9 6 6 5) := by
  intro d z
  unfold bill
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  cases d <;> norm_num [entry,evenSide,loc,leftH,rightH,six,line] <;> omega

theorem ready6_1_0 : Ready 6 1 false := by
  refine ⟨0,(six 4 5 9 6 6 5),.add1,.sub2,line6,?_⟩
  intro u q
  cases u <;> cases q <;> decide

theorem ready6_2_0 : Ready 6 2 false := by
  refine ⟨0,(six 4 5 9 6 6 5),.add0,.add0,line6,?_⟩
  intro u q
  cases u <;> cases q <;> decide

set_option maxHeartbeats 3000000 in
theorem line7 : Row 7 (line 0) (six 6 7 9 9 7 6) := by
  intro d z
  unfold bill
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  cases d <;> norm_num [entry,evenSide,loc,leftH,rightH,six,line] <;> omega

theorem ready7_1_0 : Ready 7 1 false := by
  refine ⟨0,(six 6 7 9 9 7 6),.add0,.add1,line7,?_⟩
  intro u q
  cases u <;> cases q <;> decide

theorem ready7_2_0 : Ready 7 2 false := by
  refine ⟨0,(six 6 7 9 9 7 6),.add0,.add1,line7,?_⟩
  intro u q
  cases u <;> cases q <;> decide

set_option maxHeartbeats 3000000 in
theorem line8 : Row 8 (line 0) (six 8 10 10 12 8 8) := by
  intro d z
  unfold bill
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  cases d <;> norm_num [entry,evenSide,loc,leftH,rightH,six,line] <;> omega

theorem ready8_1_0 : Ready 8 1 false := by
  refine ⟨0,(six 8 10 10 12 8 8),.add0,.sub0,line8,?_⟩
  intro u q
  cases u <;> cases q <;> decide

theorem ready8_2_0 : Ready 8 2 false := by
  refine ⟨0,(six 8 10 10 12 8 8),.add0,.add1,line8,?_⟩
  intro u q
  cases u <;> cases q <;> decide

set_option maxHeartbeats 3000000 in
theorem line9 : Row 9 (line 0) (six 11 13 11 13 10 10) := by
  intro d z
  unfold bill
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  cases d <;> norm_num [entry,evenSide,loc,leftH,rightH,six,line] <;> omega

theorem ready9_1_0 : Ready 9 1 false := by
  refine ⟨0,(six 11 13 11 13 10 10),.add0,.add2,line9,?_⟩
  intro u q
  cases u <;> cases q <;> decide

theorem ready9_2_1 : Ready 9 2 true := by
  refine ⟨0,(six 11 13 11 13 10 10),.add0,.sub2,line9,?_⟩
  intro u q
  cases u <;> cases q <;> decide

end Cereceda.Rows
