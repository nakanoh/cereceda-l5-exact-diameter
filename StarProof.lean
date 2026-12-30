module
public import Pairing

/-! # Evaluating the six-door score for stars
Orient each door by listing the central colour first. The two leaf counts in
a three-colouring determine all six costs by the integer-height theorem.
For the upper bound we use just the two doors keeping the centre fixed.
The lower bound uses two balanced leaf splits with different centres. -/

@[expose] public section
namespace Cereceda.StarProof
open Finset Height
variable {n r m : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool} {o : Fin n}

def Hub (T : SimpleGraph (Fin n)) (o : Fin n) :=
  ∀ i j, T.Adj i j ↔ (i = o ∧ j ≠ o) ∨ (i ≠ o ∧ j = o)

theorem has_hub (hn : 1 ≤ n) (h : Star T) : ∃ o, Hub T o := by
  obtain ⟨f⟩ := h
  let z : Fin n := ⟨0,hn⟩
  refine ⟨f.symm z,?_⟩
  intro i j
  rw [← f.map_adj_iff]
  have hi : i = f.symm z ↔ f i = z := by rw [← f.injective.eq_iff, RelIso.apply_symm_apply]
  have hj : j = f.symm z ↔ f j = z := by rw [← f.injective.eq_iff, RelIso.apply_symm_apply]
  have zero : z.val = 0 := rfl
  simp only [ne_eq,parentGraph,Fin.ext_iff] at hi hj ⊢
  omega

lemma Hub.other (h : Hub T o) (hs : SplitSide T s) (i : Fin n) (hi : i ≠ o) :
    s i = !(s o) := by
  have he := hs i o ((h i o).mpr (.inr ⟨hi,rfl⟩))
  cases a : s i <;> cases b : s o <;> simp_all

def flip : Door → Door
  | .d01 => .d10 | .d10 => .d01 | .d02 => .d20
  | .d20 => .d02 | .d12 => .d21 | .d21 => .d12

def orient (b : Bool) (u : Door) := if b then u else flip u

lemma double (b : Bool) (u : Door) : orient b (orient b u) = u := by
  cases b <;> cases u <;> rfl

lemma reverse_K (a b t : ℕ) (u v : Door) : K b a t (flip u) (flip v) = K a b t u v := by
  have hl (w : Door) : (flip w).left = w.right := by cases w <;> rfl
  have hr (w : Door) : (flip w).right = w.left := by cases w <;> rfl
  simp only [K,hl,hr,Nat.add_comm (slot t b _ _),and_comm,or_comm,min_comm]

lemma parts (h : Hub T o) (hs : SplitSide T s) :
    (s o = true ∧ partSize s = 1 ∧ n-partSize s = n-1) ∨
    (s o = false ∧ partSize s = n-1 ∧ n-partSize s = 1) := by
  have hn := o.isLt
  cases he : s o with
  | true =>
    have heq : (univ.filter (fun i ↦ s i = true)) = {o} := by
      ext i
      by_cases hi : i = o
      · simp [hi,he]
      · simp [h.other hs i hi,he,hi]
    exact .inl ⟨rfl,by simp [partSize,heq],by simp [partSize,heq]⟩
  | false =>
    have heq : (univ.filter (fun i ↦ s i = true)) = univ.erase o := by
      ext i
      by_cases hi : i = o
      · simp [hi,he]
      · simp [h.other hs i hi,he,hi]
    have hs' : partSize s = n-1 := by simp [partSize,heq]
    exact .inr ⟨rfl,hs',by omega⟩

lemma orient_K (h : Hub T o) (hs : SplitSide T s) (t : ℕ) (u v : Door) :
    K (partSize s) (n-partSize s) t (orient (s o) u) (orient (s o) v) =
    K 1 (n-1) t u v := by
  rcases parts h hs with ⟨e,ha,hb⟩|⟨e,ha,hb⟩
  · rw [e,hb,ha]; rfl
  · rw [e,hb,ha]; exact reverse_K _ _ _ _ _

inductive Centre where
  | zero | one | two

def level : Centre → ℤ
  | .zero => 0 | .one => -2 | .two => 2

def near : Centre → ℤ
  | .zero => 1 | .one => -3 | .two => 3

def far : Centre → ℤ
  | .zero => -1 | .one => -1 | .two => 1

def first : Centre → Door
  | .zero => .d01 | .one => .d10 | .two => .d20

def second : Centre → Door
  | .zero => .d02 | .one => .d12 | .two => .d21

def origin : Door → Centre
  | .d01 | .d02 => .zero
  | .d10 | .d12 => .one
  | .d20 | .d21 => .two

def tip : Door → ℤ
  | .d01 | .d21 => 1 | .d02 | .d12 => -1 | .d10 => -3 | .d20 => 3

def pos (o : Fin n) (c : Centre) (A : Finset (Fin n)) (i : Fin n) :=
  if i = o then level c else if i ∈ A then far c else near c

def ref (o : Fin n) (u : Door) (i : Fin n) := if i = o then level (origin u) else tip u

lemma pos_slope (h : Hub T o) (c : Centre) (A : Finset (Fin n)) : Slope T (pos o c A) := by
  intro i j e
  rcases (h i j).mp e with ⟨rfl,hj⟩|⟨hi,rfl⟩
  · simp only [pos,ite_true,ite_eq_right hj]
    split <;> cases c <;> decide
  · simp only [pos,ite_true,ite_eq_right hi]
    split <;> cases c <;> decide

lemma ref_slope (h : Hub T o) (u : Door) : Slope T (ref o u) := by
  intro i j e
  rcases (h i j).mp e with ⟨rfl,hj⟩|⟨hi,rfl⟩
  · simp only [ref,ite_true,ite_eq_right hj]
    cases u <;> decide
  · simp only [ref,ite_true,ite_eq_right hi]
    cases u <;> decide

lemma ref_tone (h : Hub T o) (hs : SplitSide T s) (u : Door) :
    tone (ref o u) = (orient (s o) u).paint ∘ s := by
  funext i
  by_cases hi : i=o
  · subst i
    simp only [tone,ref,ite_true,Function.comp_apply]
    cases s o <;> cases u <;> rfl
  simp only [tone,ref,ite_eq_right hi,Function.comp_apply,h.other hs i hi]
  cases s o <;> cases u <;> rfl

lemma par (c : Centre) (A : Finset (Fin n)) (u : Door) :
    Parity (pos o c A) (ref o u) := by
  intro i
  unfold pos ref
  split_ifs <;> cases c <;> cases u <;> rfl

def leaves (o : Fin n) := univ.erase o
lemma leaves_card (o : Fin n) : (leaves o).card = n-1 := by simp [leaves]

def travel (m x : ℕ) (c : Centre) (u : Door) (z : ℤ) :=
  (level c - (level (origin u) + 6*z)).natAbs +
  (x * (far c - (tip u + 6*z)).natAbs + (m-x) * (near c - (tip u + 6*z)).natAbs)

lemma cost_eq {A : Finset (Fin n)} (ha : A ⊆ leaves o) (c : Centre) (u : Door) (z : ℤ) :
    cost (pos o c A) (fun i ↦ ref o u i + 6*z) = travel (n-1) A.card c u z := by
  unfold cost travel
  rw [← Finset.add_sum_erase _ _ (mem_univ o)]
  simp only [pos,ref,ite_true]
  congr 1
  let p := fun i ↦ i ∈ A
  have h₁ : (leaves o).filter p = A := by
    ext i
    exact mem_filter.trans ⟨fun h ↦ h.2,fun h ↦ ⟨ha h,h⟩⟩
  have h₂ : ((leaves o).filter (fun i ↦ ¬p i)).card = n-1-A.card := by
    have h := card_filter_add_card_filter_not (s := leaves o) p
    rw [h₁,leaves_card] at h
    omega
  calc
    _ = ∑ i ∈ leaves o, if p i then (far c - (tip u + 6*z)).natAbs
        else (near c - (tip u + 6*z)).natAbs := by
      refine sum_congr rfl ?_
      intro i hi
      have ne := (mem_erase.mp hi).1
      simp only [ite_eq_right ne,p]
      split <;> rfl
    _ = _ := by rw [sum_ite,sum_const,sum_const,h₁,h₂,smul_eq_mul,smul_eq_mul]

def coloring (h : Hub T o) (c : Centre) (A : Finset (Fin n)) : Proper3 T :=
  ⟨tone (pos o c A),proper (pos_slope h c A)⟩

noncomputable def vec (s : Fin n → Bool) (o : Fin n) (x : Proper3 T) : Vector6 :=
  fun u ↦ profile s x (orient (s o) u)

lemma vec_iff (ht : T.IsTree) (h : Hub T o) (hs : SplitSide T s) (c : Centre)
    {A : Finset (Fin n)} (ha : A ⊆ leaves o) (u : Door) (L : ℕ) :
    vec s o (coloring h c A) u ≤ L ↔ ∃ z : ℤ, travel (n-1) A.card c u z ≤ 2*L := by
  have he := dist3_iff (m := L) ht (coloring h c A)
    ⟨_,door_proper hs (orient (s o) u)⟩
  unfold vec profile
  rw [he]
  change ReachableIn T (tone (pos o c A)) ((orient (s o) u).paint ∘ s) L ↔ _
  rw [← ref_tone h hs u,distance_iff ht.connected (pos_slope h c A) (ref_slope h u) (par c A u)]
  simp_rw [cost_eq ha]

lemma nearest (ht : T.IsTree) (h : Hub T o) (hs : SplitSide T s) (c : Centre)
    {A : Finset (Fin n)} (ha : A ⊆ leaves o) :
    vec s o (coloring h c A) (first c) ≤ A.card ∧
    vec s o (coloring h c A) (second c) ≤ n-1-A.card := by
  rw [vec_iff ht h hs c ha,vec_iff ht h hs c ha]
  refine ⟨⟨0,?_⟩,⟨0,?_⟩⟩
  · cases c <;> change 0 + (A.card * 2 + (n-1-A.card) * 0) ≤ 2*A.card <;> omega
  · cases c <;> change 0 + (A.card * 0 + (n-1-A.card) * 2) ≤ 2*(n-1-A.card) <;> omega

def tint (x : ℤ) : Fin 3 := ⟨(x%3).toNat,by omega⟩

lemma complete (h : Hub T o) (x : Proper3 T) :
    ∃ c A, A ⊆ leaves o ∧ x = coloring h c A := by
  have all (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  obtain ⟨c,hc⟩ : ∃ c, x.val o = tint (level c) := by
    rcases all (x.val o) with e|e|e
    · exact ⟨.zero,e⟩
    · exact ⟨.one,e⟩
    · exact ⟨.two,e⟩
  let A := (leaves o).filter fun i ↦ x.val i = tint (far c)
  refine ⟨c,A,filter_subset _ _,Subtype.ext ?_⟩
  funext i
  change x.val i = tint (pos o c A i)
  by_cases e : i = o
  · simpa [e,pos] using hc
  have ne : x.val i ≠ tint (level c) := by
    rw [← hc]
    exact x.property i o ((h i o).mpr (.inr ⟨e,rfl⟩))
  unfold pos
  rw [ite_eq_right e]
  split
  · next hi => exact (mem_filter.mp hi).2
  · next hi =>
      have neq : x.val i ≠ tint (far c) :=
        fun he ↦ hi (mem_filter.mpr ⟨mem_erase.mpr ⟨e,mem_univ _⟩,he⟩)
      have aux (z : Centre) (a : Fin 3) :
          a ≠ tint (level z) → a ≠ tint (far z) → a = tint (near z) := by
        cases z <;> rcases all a with rfl|rfl|rfl <;> decide
      exact aux c _ ne neq

/-- Uniform upper bounds for all four terms of the score. -/
def cap (m t : ℕ) := 2*m + (if t = 0 then 0 else if t = 3 then 2 else 1)

set_option maxHeartbeats 4000000 in
private lemma four_pairs {x y w t : ℕ} (hm : 2 ≤ m) (ct : t ≤ 3) (c d : Centre)
    (hx : x ≤ m) (hy : y ≤ m)
    (p : w ≤ x + K 1 m t (first c) (first d) + y)
    (q : w ≤ x + K 1 m t (first c) (second d) + (m-y))
    (r : w ≤ m-x + K 1 m t (second c) (first d) + y)
    (s : w ≤ m-x + K 1 m t (second c) (second d) + (m-y)) : w ≤ cap m t := by
  have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  have min' : min 1 m = 1 := min_eq_left (by omega)
  rcases cases with rfl|rfl|rfl|rfl <;> cases c <;> cases d <;>
    simp [first,second,K,slot,Door.left,Door.right,cap,min'] at p q r s ⊢ <;> omega

theorem F_bound (ht : T.IsTree) (h : Hub T o) (hs : SplitSide T s) (hn : 3 ≤ n)
    (t : ℕ) (ct : t ≤ 3) : F T s t ≤ cap (n-1) t := by
  apply F_le_iff.mpr
  intro X Y
  obtain ⟨c,A,hA,rfl⟩ := complete h X
  obtain ⟨d,B,hB,rfl⟩ := complete h Y
  obtain ⟨ha,hb⟩ := nearest ht h hs c hA
  obtain ⟨hc,hd⟩ := nearest ht h hs d hB
  have mx := card_le_card hA
  have my := card_le_card hB
  rw [leaves_card] at mx my
  have via (u v : Door) (i j : ℕ)
      (l : vec s o (coloring h c A) u ≤ i) (r : vec s o (coloring h d B) v ≤ j) :
      best (partSize s) (n-partSize s) t
      (profile s (coloring h c A)) (profile s (coloring h d B)) ≤ i + K 1 (n-1) t u v + j := by
    apply le_trans (best_le _ _ _ _ _ (orient (s o) u) (orient (s o) v))
    rw [orient_K h hs]
    exact Nat.add_le_add (Nat.add_le_add l le_rfl) r
  exact four_pairs (by omega) ct c d mx my (via _ _ _ _ ha hc) (via _ _ _ _ ha hd)
    (via _ _ _ _ hb hc) (via _ _ _ _ hb hd)

def balancedA (m : ℕ) : Vector6 :=
  let x := m/2
  six (m+x+1) (m-x+1) x (m-x) (x+1) (m+x+1)

def balancedB (m : ℕ) : Vector6 :=
  let x := m/2
  six (m-x+1) (m+x+1) (x+1) (m+x+1) x (m-x)

private lemma restrict_shifts (c : Centre) (u : Door) (m x : ℕ) (z : ℤ) :
    ∃ w, (w = -1 ∨ w = 0 ∨ w = 1) ∧ travel m x c u w ≤ travel m x c u z := by
  let w := max (-1 : ℤ) (min 1 z)
  have clip (a b : ℤ) (ha : -3 ≤ a ∧ a ≤ 3) (hb : -3 ≤ b ∧ b ≤ 3) :
      (a - (b + 6*w)).natAbs ≤ (a - (b + 6*z)).natAbs := by
    unfold w
    omega
  have hl (c : Centre) : -3 ≤ level c ∧ level c ≤ 3 := by cases c <;> decide
  have hf (c : Centre) : -3 ≤ far c ∧ far c ≤ 3 := by cases c <;> decide
  have hn (c : Centre) : -3 ≤ near c ∧ near c ≤ 3 := by cases c <;> decide
  have ht (u : Door) : -3 ≤ tip u ∧ tip u ≤ 3 := by cases u <;> decide
  refine ⟨w, by unfold w; omega, ?_⟩
  exact Nat.add_le_add (clip _ _ (hl _) (hl _)) (Nat.add_le_add
    (Nat.mul_le_mul_left _ (clip _ _ (hf _) (ht _))) (Nat.mul_le_mul_left _ (clip _ _ (hn _) (ht _))))

set_option maxHeartbeats 2000000 in
private lemma balanced_rows (m : ℕ) (u : Door) (z : ℤ) :
    2 * balancedA m u ≤ travel m (m/2) .one u z ∧
    2 * balancedB m u ≤ travel m (m/2) .two u z := by
  constructor
  · obtain ⟨w,hw,le⟩ := restrict_shifts .one u m (m/2) z
    apply le_trans _ le
    rcases hw with rfl|rfl|rfl <;> cases u <;>
      simp [travel,level,origin,near,far,tip,balancedA,six] <;> omega
  · obtain ⟨w,hw,le⟩ := restrict_shifts .two u m (m/2) z
    apply le_trans _ le
    rcases hw with rfl|rfl|rfl <;> cases u <;>
      simp [travel,level,origin,near,far,tip,balancedB,six] <;> omega

set_option maxHeartbeats 2000000 in
private lemma balanced_cost (hm : 2 ≤ m) (u v : Door) :
    2*m+1 ≤ balancedA m u + K 1 m 1 u v + balancedB m v := by
  have h : min 1 m = 1 := min_eq_left (by omega)
  cases u <;> cases v <;> simp [balancedA,balancedB,six,K,slot,Door.left,Door.right,h] <;> omega

theorem F_lower (ht : T.IsTree) (h : Hub T o) (hs : SplitSide T s) (hn : 3 ≤ n) :
    2*(n-1)+1 ≤ F T s 1 := by
  obtain ⟨A,ha,hcard⟩ := Finset.exists_subset_card_eq (s := leaves o)
    (show (n-1)/2 ≤ (leaves o).card by rw [leaves_card]; omega)
  have left (u : Door) : balancedA (n-1) u ≤ vec s o (coloring h .one A) u := by
    obtain ⟨z,hz⟩ := (vec_iff ht h hs .one ha u _).mp (le_refl _)
    rw [hcard] at hz
    have := (balanced_rows (n-1) u z).1
    omega
  have right (u : Door) : balancedB (n-1) u ≤ vec s o (coloring h .two A) u := by
    obtain ⟨z,hz⟩ := (vec_iff ht h hs .two ha u _).mp (le_refl _)
    rw [hcard] at hz
    have := (balanced_rows (n-1) u z).2
    omega
  apply le_trans _ (cost_le_F s 1 (coloring h .one A) (coloring h .two A))
  rw [le_best]
  intro i j
  have lo := balanced_cost (show 2 ≤ n-1 by omega) (orient (s o) i) (orient (s o) j)
  have le := lo.trans (Nat.add_le_add (Nat.add_le_add (left _) le_rfl) (right _))
  rw [← orient_K h hs] at le
  simp only [vec,double] at le
  exact le

/-- Evaluating the score needs no hypotheses on the contraction or the
profile estimates for general trees. -/
theorem star_score (hn : 3 ≤ n) (ht : T.IsTree) (hs : SplitSide T s) (st : Star T)
    (hr : 1 ≤ r) : score (values T s) r = low n r := by
  obtain ⟨o,h⟩ := has_hub (by omega) st
  have q₀ := Height.base_le_zero ht hs
  have h₀ := F_bound ht h hs hn 0 (by decide)
  have h₁ := F_bound ht h hs hn 1 (by decide)
  have h₂ := F_bound ht h hs hn 2 (by decide)
  have h₃ := F_bound ht h hs hn 3 le_rfl
  have lo := F_lower ht h hs hn
  simp [cap] at h₀ h₁ h₂ h₃
  simp only [score,values,C,low,H]
  split_ifs <;> omega

theorem star_diameter (hn : 3 ≤ n) (ht : T.IsTree) (hs : SplitSide T s) (st : Star T)
    (hr : 1 ≤ r) (norm : Normalization T s r) : Diameter T r (low n r) := by
  rw [← star_score hn ht hs st hr]
  exact score_exact (by omega) ht hr hs norm

theorem star_budget (hn : 3 ≤ n) (ht : T.IsTree) (hs : SplitSide T s) (st : Star T)
    (hr : 1 ≤ r) (norm : Normalization T s r) (m : ℕ) :
    Bounded T r m ↔ leafBudget (n-1) r m := by
  have fixed : NoShortcut T r := fun _ _ eq _ ↦
    (Height.fixed_isometric ht.connected (has_edge (by omega) ht) eq).mp
  rw [metric_iff hr ht (has_edge (by omega) ht) hs (Height.base_le_zero ht hs) fixed norm,
    star_score hn ht hs st hr,leaf_iff (by omega) hr,Nat.sub_add_cancel (by omega : 1 ≤ n)]

/-- The normalization for a star uses the proved contraction for positive
side sizes. The resulting diameter has no profile or exchange premises. -/
theorem exact_value (hn : 3 ≤ n) (ht : T.IsTree) (st : Star T)
    (hr : 1 ≤ r) : Diameter T r (low n r) := by
  obtain ⟨o,h⟩ := has_hub (by omega) st
  let d := fun i ↦ decide (i = o)
  have hd : SplitSide T d := by
    intro i j e
    rcases (h i j).mp e with ⟨rfl,hj⟩|⟨hi,rfl⟩
    · simp [d,hj]
    · simp [d,hi]
  have hp : 1 ≤ partSize d ∧ 1 ≤ n-partSize d := by
    rcases parts h hd with ⟨_,a,b⟩|⟨_,a,b⟩ <;> omega
  exact star_diameter hn ht hd st hr
    (normalization ht hd (has_edge (by omega) ht) hr (Pairing.contraction r hp.1 hp.2))

end Cereceda.StarProof
