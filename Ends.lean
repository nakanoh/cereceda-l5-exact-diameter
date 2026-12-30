module
public import Start
/-! # Realizing rows on paths and forks -/
@[expose] public section
namespace Cereceda.Rows
open Finset Height
variable {n k t : ℕ} {T : SimpleGraph (Fin n)} {b : Bool}

theorem Ready.step (c : Ready n t b) (ht : t=1 ∨ t=2)
    (hn : 6 ≤ n ∨ (5 ≤ n ∧ t=2)) : Ready (n+4) t b := by
  obtain ⟨k,v,f,g,p⟩ := c
  exact ⟨_,_,_,_,p.step ht hn⟩

theorem path1 (hn : 6 ≤ n) : Ready n 1 false := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases a : 10 ≤ n
    · have p := (ih (n-4) (by omega) (by omega)).step (by omega) (by omega)
      rwa [Nat.sub_add_cancel (show 4 ≤ n by omega)] at p
    have e : n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
    rcases e with rfl|rfl|rfl|rfl
    · exact ready6_1_0
    · exact ready7_1_0
    · exact ready8_1_0
    · exact ready9_1_0

theorem path2 (hn : 5 ≤ n) : Ready n 2 false := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases a : 9 ≤ n
    · have p := (ih (n-4) (by omega) (by omega)).step (by omega) (by omega)
      rwa [Nat.sub_add_cancel (show 4 ≤ n by omega)] at p
    have e : n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
    rcases e with rfl|rfl|rfl|rfl
    · exact ready5_2_0
    · exact ready6_2_0
    · exact ready7_2_0
    · exact ready8_2_0

theorem fork2 (hn : 5 ≤ n) (hm : n%4 = 1) : Ready n 2 true := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases a : 13 ≤ n
    · have p := (ih (n-4) (by omega) (by omega) (by omega)).step (by omega) (by omega)
      rwa [Nat.sub_add_cancel (show 4 ≤ n by omega)] at p
    have e : n=5 ∨ n=9 := by omega
    rcases e with rfl|rfl
    · exact ready5_2_1
    · exact ready9_2_1

theorem on_path (hp : Path T) (k : ℕ) : Realizes T (listH false k) := by
  obtain ⟨e⟩ := hp
  refine ⟨e.toEquiv,?_⟩
  intro i j a
  have t := e.map_rel_iff.mpr a
  change ((e i).val < (e j).val ∧ (e j).val-1=(e i).val) ∨
    ((e j).val < (e i).val ∧ (e i).val-1=(e j).val) at t
  change listH false k (e i) = listH false k (e j) + 1 ∨
    listH false k (e j) = listH false k (e i) + 1
  rw [no_fork]
  unfold line
  omega

theorem on_fork (hn : 5 ≤ n) (hp : Fork T) (k : ℕ) : Realizes T (listH true k) := by
  obtain ⟨e⟩ := hp
  let a (i : Fin n) : Fin n := ⟨if i.val+1=n then 0 else i.val+1, by split <;> omega⟩
  have inj : Function.Injective a := by
    intro i j h
    have t := congrArg Fin.val h
    simp only [a] at t
    apply Fin.ext
    split_ifs at t <;> omega
  let g := Equiv.ofBijective a (Finite.injective_iff_bijective.mp inj)
  refine ⟨e.toEquiv.trans g,?_⟩
  intro i j p
  have t := e.map_rel_iff.mpr p
  change ((e i).val < (e j).val ∧ forkParent n (e j).val=(e i).val) ∨
    ((e j).val < (e i).val ∧ forkParent n (e i).val=(e j).val) at t
  change listH true k (a (e i)) = listH true k (a (e j)) + 1 ∨
    listH true k (a (e j)) = listH true k (a (e i)) + 1
  unfold forkParent at t
  simp only [a,listH,line,true_and]
  split_ifs at * <;> omega

theorem two_witness (hn : 5 ≤ n) (ht : T.IsTree) (hm : MaxTwo T) :
    ∃ s, SplitSide T s ∧ Attains T s 2 (U2 n) := by
  rcases hm with p|⟨h,p⟩
  · obtain ⟨k,v,f,g,c⟩ := path2 hn
    exact c.attain hn ht (on_path p k)
  obtain ⟨k,v,f,g,c⟩ := fork2 hn h
  exact c.attain hn ht (on_fork hn p k)

end Cereceda.Rows
