module
public import ShortRays

/-! # Classifying the short equality rows -/
@[expose] public section
namespace Cereceda.Unmarked
open Finset Median Height
variable {n k q : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool}
  {h : Fin n → ℤ} {z : ℕ → ℤ}

def HasRow (x : Proper3 T) (r : Row) := n = r.len ∧
  ∃ (e : Equiv.Perm (Fin n)) (h : Fin n → ℤ), Slope T h ∧
    (tone h = x.val ∨ tone (fun i ↦ -h i) = x.val) ∧ ∀ i, h (e i) = r.val i

theorem case_shift (_hn : 5 ≤ n) (ht : T.IsTree) (hh : Slope T h) (x : Proper3 T)
    (hx : tone h = x.val ∨ tone (fun i ↦ -h i) = x.val)
    (e : Equiv.Perm (Fin n)) (he : ∀ i : Fin n, z i = h (e i))
    (hz : Ordered n z) (hk : n = k+q+1) (hc : (z k-1)%3=0)
    (cand : Candidate n k q (lower z k) (upper z k)) :
    MaxOne T ∨ ∃ r, HasRow x r := by
  rcases cand with ⟨h6,l,r⟩|⟨t,nt,pattern⟩
  · left
    refine .inr (.inl ⟨h6, path_of_span (by omega) ht.connected hh hz e he ?_⟩)
    simp only [lower,upper,Nat.sub_self,show k+q = n-1 by omega] at l r
    omega
  right
  let H (i : Fin n) := h i - (z k-1)
  refine ⟨t,nt,e,H,?_,?_,?_⟩
  · intro a b hab
    have := hh hab
    unfold H
    omega
  · rcases hx with p|p
    · left
      rw [←p]
      funext i
      rw [same_tone]
      unfold H
      omega
    · right
      rw [←p]
      funext i
      rw [same_tone]
      unfold H
      omega
  intro i
  unfold H
  rw [← he,← pattern]
  unfold lower upper
  split
  · rw [show k-(k-i.val) = i.val by omega]; omega
  rw [show k+(i.val-k) = i.val by omega]; omega

theorem center_two {u : ℕ → ℤ} (hu : Ray 2 u) (he : 4 ≤ sideCost 2 u 0) :
    u 1 = 0 ∧ u 2 = 0 := by
  have a := hu.bound 1 (by decide)
  have b := hu.step 1 (by decide)
  simp only [sideCost,sum_range_succ,sum_range_zero,zero_add,add_zero,D,Nat.reduceAdd] at he b
  split_ifs at he <;> omega

theorem case_middle (hn : 5 ≤ n) (ht : T.IsTree) (hh : Slope T h)
    (e : Equiv.Perm (Fin n)) (he : ∀ i : Fin n, z i = h (e i))
    (hk : n = k+q+1) (bal : k ≤ q+1 ∧ q ≤ k+1)
    (hu : Ray k (lower z k)) (hv : Ray q (upper z k))
    (le : U1 n ≤ 2 + sideCost k (lower z k) 0 + sideCost q (upper z k) 0) : False := by
  have hm := balance hk bal
  have a := center_ray hu (by omega)
  have b := center_ray hv (by omega)
  have n5 : n = 5 := by unfold U1 bonus at le; split_ifs at * <;> omega
  have k2 : k = 2 := by omega
  have q2 : q = 2 := by omega
  subst n5
  subst k2
  subst q2
  have := show U1 5 = 10 by decide
  have := show tri 2 = 3 by decide
  rw [ite_eq_left rfl] at a b
  obtain ⟨l1,l2⟩ := center_two hu (by omega)
  obtain ⟨r1,r2⟩ := center_two hv (by omega)
  simp only [lower,upper,Nat.reduceSub,Nat.reduceAdd] at l1 l2 r1 r2
  have eq (i : Fin 5) : h i = z 2 := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [← he]
    rcases show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 by omega with
      t|t|t|t|t <;> rw [t] <;> omega
  obtain ⟨i,j,adj⟩ := has_edge (by decide) ht
  have := hh adj
  have := eq i
  have := eq j
  omega

theorem classify (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (x : Proper3 T) (eq : oppositeSum (profile s x) = U1 n) :
    MaxOne T ∨ ∃ r, HasRow x r := by
  by_cases big : 8 ≤ n
  · exact Or.inl (.inr (.inl ⟨by omega,(sharp hn ht hs x).2 big eq⟩))
  obtain ⟨h,_,hh,_,_,hx,_⟩ := tree_lifts ht x.property x.property
  obtain ⟨e,z,hz,he⟩ := sorted_heights h
  let k := (n-1)/2
  let q := n-1-k
  have hk : n = k+q+1 := by dsimp [q,k]; omega
  have bal : k ≤ q+1 ∧ q ≤ k+1 := by dsimp [q,k]; omega
  have g := connected_gaps ht.connected hh hz e he
  have hu := left_ray hz g (k := k) (by omega)
  have hv := upper_ray hz g (k := k) (q := q) (by omega)
  have rays (j : ℤ) (hj : (z k+j) % 3 = 0) :
      U1 n ≤ D j + sideCost k (lower z k) j + sideCost q (upper z k) (-j) := by
    rw [← W_rays z hk,←eq]
    exact opposite_le (by omega) ht hs hh x hx e he _ hj
  rcases show (z k + -1)%3 = 0 ∨ (z k + 0)%3 = 0 ∨ (z k + 1)%3 = 0 by omega with t|t|t
  · exact case_shift hn ht hh x (.inl hx) e he hz hk (by omega)
      (small_shift hn (by omega) hk bal hu hv (rays (-1) t) (rays 2 (by omega)))
  · exact (case_middle hn ht hh e he hk bal hu hv (rays 0 t)).elim
  have a := rays 1 t
  have b := rays (-2) (by omega)
  rw [add_right_comm] at a b
  have cand := small_shift hn (by omega) (show n=q+k+1 by omega) bal.symm hv hu a b
  let Z (i : ℕ) := -z (n-1-i)
  let H (i : Fin n) := -h i
  have hp : Slope T H := by intro i j ij; have := hh ij; unfold H; omega
  have hz' : Ordered n Z := by
    intro i j ij jn
    exact neg_le_neg (hz (n-1-j) (n-1-i) (by omega) (by omega))
  have he' (i : Fin n) : Z i = H ((Fin.revPerm.trans e) i) := by
    change -z (n-1-i.val) = -h (e i.rev)
    rw [← he]
    rw [show i.rev.val = n-1-i.val by simp only [Fin.rev];omega]
  have hx' : tone (fun i ↦ -H i) = x.val := by simpa [H] using hx
  apply case_shift hn ht hp x (.inr hx') _ he' hz' (show n = q+k+1 by omega)
    (by unfold Z; rw [show n-1-q = k by omega]; omega)
  have lf (i : ℕ) (hi : i ≤ q) : lower Z q i = upper z k i := by
    unfold lower upper Z
    rw [show n-1-(q-i) = k+i by omega, show n-1-q = k by omega]
    omega
  have rt (i : ℕ) (hi : i ≤ k) : upper Z q i = lower z k i := by
    unfold lower upper Z
    rw [show n-1-(q+i) = k-i by omega,show n-1-q = k by omega]
    omega
  rcases cand with ⟨n6,l,r⟩ | ⟨row,nr,p⟩
  · exact .inl ⟨n6,(lf _ le_rfl).trans l,(rt _ le_rfl).trans r⟩
  right
  refine ⟨row,nr,fun i ↦ ?_⟩
  rw [lf _ (by omega),rt _ (by omega)]
  exact p i

end Cereceda.Unmarked
