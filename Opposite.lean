module
public import Unmarked

/-! # Sharp upper bound when exactly one colour is marked
The two doors avoiding the marked colour are compared using opposite
pairs of levels with the same residue modulo three. -/
@[expose] public section
namespace Cereceda.Unmarked
open Finset Median Height
variable {n : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool}
    {h : Fin n → ℤ} {z : ℕ → ℤ}

theorem opposite_levels (h : Fin n → ℤ) (c : ℤ) :
    Q h (c-2) + Q h (c+1) = ∑ v, D (h v - c) := by
  rw [Q,Q,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  unfold level D
  split_ifs <;> omega

theorem side_iff (hc : T.Connected) (hs : SplitSide T s) (hh : Slope T h)
    (a b : Fin n) : s a = s b ↔ h a % 2 = h b % 2 := by
  have walk {i j : Fin n} (p : T.Walk i j) : s i = s j ↔ h i % 2 = h j % 2 := by
    induction p with
    | nil => simp
    | @cons i j k e _ ih =>
      have ne := hs i j e
      have := hh e
      have eq : s i = s k ↔ s j ≠ s k := by
        cases hi : s i <;> cases hj : s j <;> cases hk : s k <;> simp_all
      rw [eq, ne_eq, ih]
      omega
  exact walk (hc a b).some

theorem marked_pair (hn : 2 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (hh : Slope T h) {c : ℤ} (hc : c % 3 = 0) :
    ((Door.d12.paint ∘ s = tone (level h (c-2))) ∧ (Door.d21.paint ∘ s = tone (level h (c+1)))) ∨
    ((Door.d21.paint ∘ s = tone (level h (c-2))) ∧ (Door.d12.paint ∘ s = tone (level h (c+1)))) := by
  obtain ⟨_,b,_,_,hb⟩ := oriented_edge hs (has_edge hn ht)
  have p (i : Fin n) : s i = true ↔ h i % 2 = h b % 2 := by
    rw [← hb, side_iff ht.connected hs hh]
  have r : (c-2)%3 = 1 ∧ (c-2+1)%3 = 2 ∧ (c+1)%3 = 1 ∧ (c+1+1)%3 = 2 := by omega
  by_cases he : h b % 2 = c % 2
  · left
    constructor <;> funext i <;> apply Fin.ext <;>
      have hi := p i <;> cases e : s i <;>
      simp only [Function.comp_apply,e,Door.paint,Door.left,Door.right,tone,level,
        Bool.false_eq_true, false_iff, true_iff] at hi ⊢ <;> split <;>
      simp only [r.1,r.2.1,r.2.2.1,r.2.2.2] <;> clear hc r <;> omega
  · right
    constructor <;> funext i <;> apply Fin.ext <;>
      have hi := p i <;> cases e : s i <;>
      simp only [Function.comp_apply,e,Door.paint,Door.left,Door.right,tone,level,
        Bool.false_eq_true, false_iff, true_iff] at hi ⊢ <;> split <;>
      simp only [r.1,r.2.1,r.2.2.1,r.2.2.2] <;> clear hc r <;> omega

theorem profile_le_level (hh : Slope T h) (x : Proper3 T) (hx : tone h = x.val)
    (j : ℤ) {u : Door} (hu : u.paint ∘ s = tone (level h j)) :
    profile s x u ≤ Q h j := by
  unfold profile dist3
  rw [hu, ← hx]
  apply Nat.sInf_le
  exact realize hh (level_slope hh j) (by intro i; unfold level; split <;> omega)
    (gate_cost h j).le

theorem opposite_le (hn : 2 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (hh : Slope T h) (x : Proper3 T) (hx : tone h = x.val)
    (e : Equiv.Perm (Fin n)) (he : ∀ i : Fin n, z i = h (e i))
    (c : ℤ) (hc : c % 3 = 0) : oppositeSum (profile s x) ≤ W n z c := by
  have eq : Q h (c-2) + Q h (c+1) = W n z c := by
    rw [opposite_levels,W,← Fin.sum_univ_eq_sum_range]
    symm
    exact Fintype.sum_equiv e _ _ (fun i ↦ by rw [he])
  rw [← eq]
  unfold oppositeSum
  rcases marked_pair hn ht hs hh hc with ⟨a,b⟩|⟨a,b⟩
  · exact Nat.add_le_add (profile_le_level hh x hx _ a) (profile_le_level hh x hx _ b)
  · rw [add_comm (profile _ _ _) _]
    exact Nat.add_le_add (profile_le_level hh x hx _ a) (profile_le_level hh x hx _ b)

theorem path_of_span (hn : 2 ≤ n) (hc : T.Connected) (hh : Slope T h)
    (hz : Ordered n z) (e : Equiv.Perm (Fin n)) (he : ∀ i : Fin n, z i = h (e i))
    (full : z (n-1) - z 0 = (n:ℤ)-1) : Path T := by
  have ray := upper_ray hz (connected_gaps hc hh hz e he) (k := 0) (q := n-1) (by omega)
  have eq : upper z 0 (n-1) = ((n-1:ℕ):ℤ) := by
    simp only [upper,zero_add]
    omega
  have form (i : Fin n) : z i - z 0 = i := by
    simpa only [upper,zero_add] using right_full ray eq i (by omega)
  apply parent_iso hc e (fun i ↦ i-1) (parent_tree (by omega) _ (by intros; omega))
  intro i j adj
  have h' := hh adj
  rw [← he, ← he] at h'
  have := form i
  have := form j
  change (i.val < j.val ∧ j.val-1=i.val) ∨ (j.val < i.val ∧ i.val-1=j.val)
  omega

theorem sharp (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s) (x : Proper3 T) :
    oppositeSum (profile s x) ≤ U1 n ∧
      (8 ≤ n → oppositeSum (profile s x) = U1 n → Path T) := by
  obtain ⟨h,_,hh,_,_,hx,_⟩ := tree_lifts ht x.property x.property
  obtain ⟨e,z,hz,he⟩ := sorted_heights h
  obtain ⟨le,rig⟩ := sorted_bound hn hz (connected_gaps ht.connected hh hz e he)
    (opposite_le (by omega) ht hs hh x hx e he)
  exact ⟨le,fun large t ↦ path_of_span (by omega) ht.connected hh hz e he (rig large t)⟩

theorem unmarked (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s) (x : Proper3 T) :
    oppositeSum (profile s x) ≤ U1 n := (sharp hn ht hs x).1

theorem F_one_le (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s) :
    F T s 1 ≤ U1 n := one_upper (unmarked hn ht hs)

theorem F_one_necessary (hn : 8 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (eq : F T s 1 = U1 n) : Path T := by
  by_contra no
  have up : F T s 1 ≤ U1 n - 1 := by
    apply one_upper
    intro x
    obtain ⟨le,rig⟩ := sharp (by omega) ht hs x
    have ne : oppositeSum (profile s x) ≠ U1 n := fun t ↦ no (rig hn t)
    omega
  unfold U1 at *
  omega

end Cereceda.Unmarked
