module
public import Final

/-! # Median gate costs
The sorted heights are indexed from zero. A cut after the first i entries
has weight min(i,n-i), and the terminal cut has weight zero. -/
@[expose] public section
namespace Cereceda
open Finset

namespace Median
variable {n : ℕ} {z : ℕ → ℤ}

def weight (n i : ℕ) := min i (n-i)
def Ordered (n : ℕ) (z : ℕ → ℤ) := ∀ i j, i ≤ j → j < n → z i ≤ z j
def UnitGaps (n : ℕ) (z : ℕ → ℤ) := ∀ i, i+1 < n → z (i+1) ≤ z i + 1

def spread (n : ℕ) (z : ℕ → ℤ) (k : ℕ) : ℕ :=
  ∑ i ∈ range n, (z i - z k).natAbs

def gapSum (n : ℕ) (z : ℕ → ℤ) : ℕ :=
  ∑ i ∈ range n, weight n (i+1) * (z (i+1) - z i).natAbs

theorem weight_sum (n : ℕ) : (∑ i ∈ range n, weight n (i+1)) = M n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [M]
  | one => simp [weight,M]
  | more n ih _ =>
    rw [sum_range_succ, sum_range_succ']
    have e : (∑ i ∈ range n, weight (n+2) (i+1+1)) =
        ∑ i ∈ range n, (weight n (i+1) + 1) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      unfold weight
      omega
    rw [e, sum_add_distrib, ih, sum_const, card_range, smul_eq_mul, mul_one]
    have he : (n+2)^2 = n^2 + 4*n + 4 := by ring
    unfold M weight
    omega

private theorem local_identity (h : Ordered n z) {k : ℕ} (hk : k < n)
    (hlo : 2*k ≤ n) (hhi : n ≤ 2*k + 2) {i : ℕ} (hi : i < n) :
    (weight n (i+1) : ℤ) * (z (i+1) - z i) =
      ((z i - z k).natAbs : ℤ) +
      ((weight n (i+1) : ℤ) * (z (i+1) - z k) -
        (weight n i : ℤ) * (z i - z k)) := by
  rcases lt_trichotomy i k with l|e|g
  · have hw : (weight n (i+1) : ℤ) = weight n i + (1:ℤ) := by unfold weight; omega
    have hz := h i k (by omega) hk
    have ha : ((z i - z k).natAbs : ℤ) = z k - z i := by omega
    rw [hw,ha]
    ring
  · rw [e]
    simp
  · have hw : (weight n (i+1) : ℤ) = weight n i - (1:ℤ) := by unfold weight; omega
    have hz := h k i (by omega) hi
    have ha : ((z i - z k).natAbs : ℤ) = z i - z k := by omega
    rw [hw,ha]
    ring

/-- Discrete summation by parts gives the exact median absolute deviation. -/
theorem gap_identity (h : Ordered n z) {k : ℕ} (hk : k < n)
    (hlo : 2*k ≤ n) (hhi : n ≤ 2*k+2) : spread n z k = gapSum n z := by
  let f := fun i => (weight n i : ℤ) * (z i - z k)
  have hh : ∀ i ∈ range n,
      ((weight n (i+1) * (z (i+1) - z i).natAbs : ℕ) : ℤ) =
      ((z i - z k).natAbs : ℤ) + (f (i+1) - f i) := by
    intro i hi
    have lt := mem_range.mp hi
    rw [Nat.cast_mul]
    change _ = ((z i - z k).natAbs : ℤ) + _
    refine Eq.trans ?_ (local_identity h hk hlo hhi lt)
    by_cases e : i+1 < n
    · rw [Int.natAbs_of_nonneg (sub_nonneg.mpr (h _ _ (by omega) e))]
    · have : weight n (i+1) = 0 := by unfold weight; omega
      simp [this]
  have hf : (∑ i ∈ range n, (f (i+1) - f i)) = 0 := by
    rw [sum_range_sub]
    simp [f,weight]
  apply Int.ofNat_inj.mp
  unfold spread gapSum
  rw [Nat.cast_sum, Nat.cast_sum, sum_congr rfl hh, sum_add_distrib, hf, add_zero]

theorem gap_le (h : Ordered n z) (g : UnitGaps n z) : gapSum n z ≤ M n := by
  rw [← weight_sum]
  apply sum_le_sum
  intro i hi
  by_cases e : i+1 < n
  · have := h i (i+1) (by omega) e
    have := g i e
    exact (Nat.mul_le_mul_left _ (show (z (i+1) - z i).natAbs ≤ 1 by omega)).trans (by simp)
  · have : weight n (i+1) = 0 := by unfold weight; omega
    simp [this]

theorem sorted_heights (h : Fin n → ℤ) :
    ∃ (e : Equiv.Perm (Fin n)) (z : ℕ → ℤ), Ordered n z ∧ ∀ i : Fin n, z i = h (e i) := by
  let cmp := fun i j => decide (h i ≤ h j)
  let l := (univ : Finset (Fin n)).toList.mergeSort cmp
  have hl : l.length = n := by simp [l]
  have nd : l.Nodup := List.nodup_mergeSort.mpr (nodup_toList _)
  have pw : l.Pairwise (fun i j => cmp i j = true) := by
    apply List.pairwise_mergeSort
    · simp only [cmp,decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    · simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
      exact fun a b => le_total _ _
  let f (i : Fin n) := l.get (Fin.cast hl.symm i)
  have hf : Function.Injective f := by
    intro a b eq
    have := List.nodup_iff_injective_get.mp nd eq
    exact Fin.ext (congrArg (fun i : Fin l.length => i.val) this)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩)
  let v (i : ℕ) := if hi : i < n then h (e ⟨i,hi⟩) else (0:ℤ)
  refine ⟨e,v,?_,fun i => by simp [v]⟩
  intro i j hij hj
  rcases hij.eq_or_lt with eq|lt
  · simp [eq]
  have hi : i < n := by omega
  have a := List.pairwise_iff_get.mp pw (Fin.cast hl.symm ⟨i,hi⟩)
    (Fin.cast hl.symm ⟨j,hj⟩) (show i < j from lt)
  simp only [v,dite_eq_left hi,dite_eq_left hj]
  exact of_decide_eq_true a

variable {T : SimpleGraph (Fin n)} {s : Fin n → Bool} {h : Fin n → ℤ}

theorem connected_gaps (hc : T.Connected) (hh : Height.Slope T h)
    (hz : Ordered n z) (e : Equiv.Perm (Fin n)) (he : ∀ i : Fin n, z i = h (e i)) :
    UnitGaps n z := by
  intro i hi
  by_contra! big
  have cut (v : Fin n) : h v ≤ z i ∨ z (i+1) ≤ h v := by
    obtain ⟨j,rfl⟩ := e.surjective v
    rw [← he]
    by_cases le : j.val ≤ i
    · exact .inl (hz _ _ le (by omega))
    · exact .inr (hz _ _ (by omega) j.isLt)
  have walk {u v : Fin n} (p : T.Walk u v) : h v ≤ z i → h u ≤ z i := by
    induction p with
    | nil => exact id
    | @cons a b c d _ ih =>
      intro hv
      have := ih hv
      have := hh d
      rcases cut a with le|ge
      · exact le
      · omega
  let a : Fin n := ⟨i,by omega⟩
  let b : Fin n := ⟨i+1,hi⟩
  have g := walk (hc (e b) (e a)).some (he a).ge
  exact big.not_ge ((he b).le.trans (g.trans (by omega)))

theorem height_identity (hz : Ordered n z) (e : Equiv.Perm (Fin n))
    (he : ∀ i : Fin n, z i = h (e i)) {k : ℕ} (hk : k < n)
    (hlo : 2*k ≤ n) (hhi : n ≤ 2*k+2) :
    (∑ v, (h v - z k).natAbs) = gapSum n z := by
  rw [← gap_identity hz hk hlo hhi, spread, ← Fin.sum_univ_eq_sum_range]
  symm
  exact Fintype.sum_equiv e _ _ (fun i => by rw [he])

def level (h : Fin n → ℤ) (j : ℤ) (v : Fin n) : ℤ :=
  if h v % 2 = j % 2 then j else j+1

def Q (h : Fin n → ℤ) (j : ℤ) : ℕ :=
  ∑ v, (h v - level h j v).natAbs / 2

theorem gate_cost (h : Fin n → ℤ) (j : ℤ) :
    Height.cost h (level h j) = 2 * Q h j := by
  rw [Height.cost, Q, mul_sum]
  apply sum_congr rfl
  intro v _
  unfold level
  split <;> omega

theorem adjacent_costs (h : Fin n → ℤ) (m : ℤ) :
    Q h (m-1) + Q h m = ∑ v, (h v - m).natAbs := by
  rw [Q,Q,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  unfold level
  split_ifs <;> omega

/-- Equation (6) for either median, including real vertex labels and both gate costs. -/
theorem equation_six (hc : T.Connected) (hh : Height.Slope T h)
    (hz : Ordered n z) (e : Equiv.Perm (Fin n))
    (he : ∀ i : Fin n, z i = h (e i)) {k : ℕ} (hk : k < n)
    (hlo : 2*k ≤ n) (hhi : n ≤ 2*k+2) :
    Q h (z k-1) + Q h (z k) = (∑ v, (h v - z k).natAbs) ∧
    (∑ v, (h v - z k).natAbs) = gapSum n z ∧ gapSum n z ≤ M n :=
  ⟨adjacent_costs _ _, height_identity hz e he hk hlo hhi,
    gap_le hz (connected_gaps hc hh hz e he)⟩

theorem level_slope (hh : Height.Slope T h) (j : ℤ) : Height.Slope T (level h j) := by
  intro a b hab
  have := hh hab
  unfold level
  split_ifs <;> omega

private theorem parity_side (hc : T.Connected) (hs : SplitSide T s)
    (hh : Height.Slope T h) (a b : Fin n) (he : s a = s b) : h a % 2 = h b % 2 := by
  have walk {i j : Fin n} (p : T.Walk i j) : s i = s j ↔ h i % 2 = h j % 2 := by
    induction p with
    | nil => simp
    | @cons u v w e _ ih =>
      have ne := hs u v e
      have sl := hh e
      have eq : s u = s w ↔ s v ≠ s w := by
        cases hu : s u <;> cases hv : s v <;> cases hw : s w <;> simp_all
      rw [eq, ne_eq, ih]
      omega
  exact (walk (hc a b).some).mp he

private theorem door_of_level (hn : 2 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (hh : Height.Slope T h) (j : ℤ) : ∃ u : Door, u.paint ∘ s = Height.tone (level h j) := by
  obtain ⟨a,b,e,ha,hb⟩ := oriented_edge hs (has_edge hn ht)
  let c := Height.tone (level h j)
  obtain ⟨u,hu,hv⟩ := represent_door (c b) (c a) (Height.proper (level_slope hh j) b a e.symm)
  have same (i k : Fin n) (p : s i = s k) : c i = c k := by
    have t := parity_side ht.connected hs hh i k p
    simp [c,Height.tone,level,t]
  refine ⟨u,?_⟩
  funext v
  change u.paint (s v) = c v
  cases hv' : s v
  · exact hv.trans (same a v (ha.trans hv'.symm))
  · exact hu.trans (same b v (hb.trans hv'.symm))

private theorem sign_change {u v : Door} (he : ∃ b, u.paint b = v.paint b)
    (hne : u ≠ v) : sign u ≠ sign v := by
  obtain ⟨b,hb⟩ := he
  cases b <;> cases u <;> cases v <;> first | contradiction | decide

theorem profile_gates (hn : 2 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (hh : Height.Slope T h) (x : Proper3 T) (hx : Height.tone h = x.val) :
    ∃ d : ℤ → Door, ∀ j : ℤ, profile s x (d j) ≤ Q h j ∧
      sign (d (j-1)) ≠ sign (d j) ∧ d (j-2) ≠ d j := by
  choose d hd using door_of_level hn ht hs hh
  obtain ⟨a,b,e,_,_⟩ := oriented_edge hs (has_edge hn ht)
  have pick (k : ℤ) : ∃ i, h i % 2 = k % 2 := by
    have := hh e
    by_cases ha : h a % 2 = k % 2
    · exact ⟨a,ha⟩
    exact ⟨b,by omega⟩
  have eq (i : Fin n) (j k : ℤ) : (d j).paint (s i) = (d k).paint (s i) ↔
      level h j i % 3 = level h k i % 3 := by
    change ((d j).paint ∘ s) i = ((d k).paint ∘ s) i ↔ _
    rw [hd,hd,Height.same_tone]
  refine ⟨d,fun j => ⟨?_,?_,?_⟩⟩
  · unfold profile dist3
    rw [hd,← hx]
    apply Nat.sInf_le
    exact Height.realize hh (level_slope hh j) (by intro i; unfold level; split <;> omega)
      (gate_cost h j).le
  · apply sign_change
    · obtain ⟨i,hi⟩ := pick j
      exact ⟨s i,(eq i _ _).mpr (by unfold level; split_ifs <;> omega)⟩
    · obtain ⟨i,hi⟩ := pick (j-1)
      intro e'
      have r := (eq i (j-1) j).mp (by rw [e'])
      unfold level at r
      split_ifs at r <;> omega
  · intro e'
    have r := (eq a (j-2) j).mp (by rw [e'])
    unfold level at r
    split_ifs at r <;> omega

def loss (n : ℕ) (z : ℕ → ℤ) (i : ℕ) :=
  if z (i+1) = z i then weight n (i+1) else 0

theorem gap_loss (hz : Ordered n z) (hg : UnitGaps n z) :
    gapSum n z + ∑ i ∈ range n, loss n z i = M n := by
  rw [gapSum, ← sum_add_distrib, ← weight_sum]
  apply sum_congr rfl
  intro i hi
  by_cases e : i+1 < n
  · have a := hz i (i+1) (by omega) e
    have b := hg i e
    by_cases he : z (i+1) = z i
    · simp [loss,he]
    · have h' : (z (i+1)-z i).natAbs = 1 := by omega
      simp [loss,he,h']
  · have : weight n (i+1) = 0 := by unfold weight; omega
    simp [loss,this]

theorem all_steps (hz : Ordered n z) (hg : UnitGaps n z) (he : gapSum n z = M n) :
    ∀ i, i+1 < n → z (i+1) = z i + 1 := by
  have hsum := gap_loss hz hg
  have l : ∑ i ∈ range n, loss n z i = 0 := by omega
  intro i hi
  have h := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp l i (mem_range.mpr (by omega))
  have a := hz i (i+1) (by omega) hi
  have b := hg i hi
  unfold loss weight at h
  split at h <;> omega

variable {f : Vector6} {u v w : Door} {m : ℕ}

private theorem both_signs (hne : sign u ≠ sign v) (h : 2*f u ≤ m) (k : 2*f v ≤ m) :
    Across m f := by
  intro b
  by_cases hb : sign u = b
  · exact ⟨u,hb,h⟩
  exact ⟨v,by cases he : sign u <;> cases hg : sign v <;> cases b <;> simp_all,k⟩

theorem flexible_pair (hne : sign u ≠ sign v) (h : f u + f v + 1 ≤ m) :
    Flexible m f := by
  by_cases c : 2*f u+2 ≤ m
  · exact .inl ⟨u,c⟩
  by_cases d : 2*f v+2 ≤ m
  · exact .inl ⟨v,d⟩
  right
  left
  intro b
  obtain ⟨i,hi,hb⟩ := both_signs (f := f) (m := m-1) hne (by omega) (by omega) b
  exact ⟨i,hi,by omega⟩

theorem flexible_triple (he : m % 2 = 0) (ne : u ≠ w) (p : sign u ≠ sign v)
    (q : sign v ≠ sign w) (a : f u + f v ≤ m) (b : f v + f w ≤ m) : Flexible m f := by
  by_cases c : 2*f u+2 ≤ m
  · exact .inl ⟨u,c⟩
  by_cases d : 2*f v+2 ≤ m
  · exact .inl ⟨v,d⟩
  by_cases e : 2*f w+2 ≤ m
  · exact .inl ⟨w,e⟩
  right
  right
  have eq : sign u = sign w := by
    cases hu : sign u <;> cases hv : sign v <;> cases hw : sign w <;> simp_all
  exact ⟨both_signs p (by omega) (by omega),u,w,ne,eq,by omega,by omega⟩

private theorem even_M (hn : n%4 = 0) : M n % 2 = 0 := by
  let l := n/4
  have hn' : n = 4*l := by unfold l; omega
  have he : n^2 = 16*l^2 := by rw [hn']; ring
  unfold M
  omega

/-- A full spread at a multiple of four gives two adjacent median ranks.
The two pairs of doors overlap at the central door. -/
theorem full_flexible (hn : 2 ≤ n) (hn4 : n%4 = 0)
    (ht : T.IsTree) (hs : SplitSide T s) (hh : Height.Slope T h)
    (x : Proper3 T) (hx : Height.tone h = x.val) (hz : Ordered n z)
    (e : Equiv.Perm (Fin n)) (he : ∀ i : Fin n, z i = h (e i))
    (full : gapSum n z = M n) : Flexible (M n) (profile s x) := by
  obtain ⟨d,hd⟩ := profile_gates hn ht hs hh x hx
  have hg := connected_gaps ht.connected hh hz e he
  have j := all_steps hz hg full (n/2-1) (by omega)
  rw [show n/2-1+1 = n/2 by omega] at j
  let k := z (n/2)
  have ub (i : ℕ) (hi : i < n) (lo : 2*i ≤ n) (up : n ≤ 2*i+2) :
      profile s x (d (z i-1)) + profile s x (d (z i)) ≤ M n := by
    obtain ⟨a,b,c⟩ := equation_six ht.connected hh hz e he hi lo up
    exact (Nat.add_le_add (hd _).1 (hd _).1).trans (a.le.trans (b.le.trans c))
  have first := ub (n/2-1) (by omega) (by omega) (by omega)
  rw [show z (n/2-1) = k-1 by unfold k; omega] at first
  have prev := (hd (k-1)).2.1
  rw [show k-1-1 = k-2 by omega] at prev first
  exact flexible_triple (even_M hn4) (hd k).2.2 prev (hd k).2.1 first
    (ub (n/2) (by omega) (by omega) (by omega))

theorem profile_flexible (hn : 2 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (x : Proper3 T) : Flexible (U3 n) (profile s x) := by
  obtain ⟨h,_,hh,_,_,hx,_⟩ := Height.tree_lifts ht x.property x.property
  obtain ⟨e,z,hz,he⟩ := sorted_heights h
  obtain ⟨d,hd⟩ := profile_gates hn ht hs hh x hx
  obtain ⟨a,b,c⟩ := equation_six ht.connected hh hz e he (k := n/2)
    (by omega) (by omega) (by omega)
  by_cases small : gapSum n z + 1 ≤ U3 n
  · apply flexible_pair (hd (z (n/2))).2.1
    have := (hd (z (n/2)-1)).1
    have := (hd (z (n/2))).1
    omega
  have hn4 : n%4 = 0 := by unfold U3 eta at small; split at small <;> omega
  have sub : U3 n = M n := by simp [U3,eta,hn4]
  rw [sub]
  exact full_flexible hn hn4 ht hs hh x hx hz e he (by omega)

theorem F_three_le (hn : 2 ≤ n) (ht : T.IsTree) (hs : SplitSide T s) :
    F T s 3 ≤ n + (M n + eta n) := by
  apply F_le_iff.mpr
  intro x y
  have h := three_upper (profile_flexible hn ht hs x) (profile_flexible hn ht hs y)
    (partSize s) (n-partSize s)
  rwa [Nat.add_sub_of_le (part_le s)] at h


open SimpleGraph

theorem parent_iso (hc : T.Connected) (e : Equiv.Perm (Fin n))
    (p : ℕ → ℕ) (ht : (parentGraph n p).IsTree)
    (sub : ∀ i j : Fin n, T.Adj (e i) (e j) → (parentGraph n p).Adj i j) :
    Nonempty (T ≃g parentGraph n p) := by
  have le : T.comap e ≤ parentGraph n p := fun i j => sub i j
  have conn := (Iso.comap e T).connected_iff.mpr hc
  have eq := le_antisymm le ((isTree_iff_minimal_connected.mp ht).2 conn le)
  rw [← eq]
  exact ⟨(Iso.comap e T).symm⟩

theorem path_of_full (hn : 2 ≤ n) (hc : T.Connected) (hh : Height.Slope T h)
    (hz : Ordered n z) (e : Equiv.Perm (Fin n)) (he : ∀ i : Fin n, z i = h (e i))
    (full : gapSum n z = M n) : Cereceda.Path T := by
  have step := all_steps hz (connected_gaps hc hh hz e he) full
  have form (i : ℕ) (hi : i < n) : z i = z 0 + i := by
    induction i with
    | zero => simp
    | succ i ih => rw [step i hi, ih (by omega)]; omega
  apply parent_iso hc e (fun i => i-1) (parent_tree (by omega) _ (by intros; omega))
  intro i j adj
  have h' := hh adj
  rw [← he, ← he, form i i.isLt, form j j.isLt] at h'
  change (i.val < j.val ∧ j.val-1=i.val) ∨ (j.val < i.val ∧ i.val-1=j.val)
  omega

theorem flat_form (hz : Ordered n z) (hg : UnitGaps n z)
    (near : M n ≤ gapSum n z + 1) (not_full : gapSum n z ≠ M n) :
    ∃ k, (k = 0 ∨ k+2 = n) ∧ ∀ i, i < n →
      z i = z 0 + (i:ℤ) - if k < i then 1 else 0 := by
  have eq := gap_loss hz hg
  have one : ∑ i ∈ range n, loss n z i = 1 := by omega
  have pos : ∃ i ∈ range n, loss n z i ≠ 0 := by
    by_contra! neg
    have a := sum_eq_zero neg
    omega
  obtain ⟨k,hk,hpos⟩ := pos
  have le := single_le_sum (f := loss n z) (fun _ _ => Nat.zero_le _) hk
  have lk : loss n z k = 1 := by omega
  have pair : z (k+1) = z k ∧ (k = 0 ∨ k+2=n) := by
    unfold loss weight at lk
    split at lk <;> omega
  refine ⟨k,pair.2,?_⟩
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have prev := ih (by omega)
    by_cases ik : i = k
    · subst i
      split_ifs at prev ⊢ <;> omega
    have sub : ({i,k} : Finset ℕ) ⊆ range n := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact mem_range.mpr (by omega)
      · exact hk
    have low := sum_le_sum_of_subset (f := loss n z) sub
    rw [sum_pair ik, lk, one] at low
    have st : z (i+1) = z i + 1 := by
      have lb := hz i (i+1) (by omega) hi
      have ub := hg i hi
      unfold loss weight at low
      split at low <;> omega
    split_ifs at prev ⊢ <;> omega

/-- The remaining graph-theoretic input is identification of a tree with
exactly one repeated height, at an end of the sorted sequence. -/
theorem profile_flexible_sharp (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (fork : ∀ (h : Fin n → ℤ) (z : ℕ → ℤ), Height.Slope T h →
      ∀ e : Equiv.Perm (Fin n), (∀ i : Fin n, z i = h (e i)) →
      ∀ k, (k = 0 ∨ k+2=n) →
        (∀ i, i < n → z i = z 0 + (i:ℤ) - if k < i then 1 else 0) → Fork T)
    (x : Proper3 T) (a : ℕ) (ha : a ≤ 1) (bad : a = 1 → ¬MaxMany T) :
    Flexible (U3 n-a) (profile s x) := by
  have hn' : 2 ≤ n := by omega
  by_cases ha' : a = 0
  · subst a
    exact profile_flexible hn' ht hs x
  have no := bad (by omega)
  obtain ⟨h,_,hh,_,_,hx,_⟩ := Height.tree_lifts ht x.property x.property
  obtain ⟨e,z,hz,he⟩ := sorted_heights h
  obtain ⟨d,hd⟩ := profile_gates hn' ht hs hh x hx
  obtain ⟨p,q,r⟩ := equation_six ht.connected hh hz e he (k := n/2)
    (by omega) (by omega) (by omega)
  have ne : gapSum n z ≠ M n := fun eq =>
    no (.inl (path_of_full hn' ht.connected hh hz e he eq))
  have sm : gapSum n z + 1 ≤ U3 n-a := by
    unfold U3 eta
    split
    · rename_i hn4
      by_contra! large
      obtain ⟨k,hk,form⟩ := flat_form hz (connected_gaps ht.connected hh hz e he)
        (by omega) ne
      exact no (.inr ⟨hn4,fork h z hh e he k hk form⟩)
    · omega
  apply flexible_pair (hd (z (n/2))).2.1
  have := (hd (z (n/2)-1)).1
  have := (hd (z (n/2))).1
  omega

end Median
end Cereceda
