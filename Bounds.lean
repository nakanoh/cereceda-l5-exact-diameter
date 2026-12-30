module
public import Lower
public import One
public import Two
public import Three
public import Shapes
public import Reduction
public import Star
public import HeightExtra

/-! # Explicit remaining profile hypotheses
These are inputs to the conditional classification. In particular the numerical
door inequalities alone cannot supply the required colourings of a given tree.
-/
@[expose] public section
namespace Cereceda
variable {n : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool}

def U1 (n : ℕ) := M n+3+bonus n
def U2 (n : ℕ) := M n+n/2+2
def U3 (n : ℕ) := M n+eta n

def Attains (T : SimpleGraph (Fin n)) (s : Fin n → Bool) (t m : ℕ) :=
  ∃ x y : Proper3 T, ∀ u v, m ≤ profile s x u +
    K (partSize s) (n-partSize s) t u v + profile s y v

theorem Attains.bound {t m : ℕ} (h : Attains T s t m) : m ≤ F T s t := by
  obtain ⟨x,y,p⟩ := h
  exact (le_best.mpr p).trans (cost_le_F s t x y)

structure UpperProfiles (T : SimpleGraph (Fin n)) (s : Fin n → Bool) : Prop where
  shared : ∀ x y : Proper3 T, ∃ u v, profile s x u+profile s x v+
    profile s y u+profile s y v ≤ 2*(M n+2)+1
  unmarked : ∀ x : Proper3 T, oppositeSum (profile s x) ≤ U1 n
  one_rigidity : ∀ x y : Proper3 T, oppositeSum (profile s x) = U1 n →
    oppositeSum (profile s y) = U1 n →
    profile s x .d12 + profile s y .d12 = U1 n →
    profile s x .d21 + profile s y .d21 = U1 n →
    MaxOne T ∨ ∃ u v, profile s x u + K (partSize s) (n-partSize s) 1 u v +
      profile s y v < U1 n
  one_witness : MaxOne T → Attains T s 1 (U1 n)
  two_options : ∀ x y : Proper3 T, ∀ e : ℕ, e ≤ 1 → (e = 1 → ¬MaxTwo T) →
    TwoBound (partSize s) (n-partSize s) (U2 n-e) (profile s x) (profile s y)
  two_witness : MaxTwo T → Attains T s 2 (U2 n)
  median : ∀ x : Proper3 T, ∀ e : ℕ, e ≤ 1 → (e = 1 → ¬MaxMany T) →
    Flexible (U3 n-e) (profile s x)
  median_witness : MaxMany T → ∃ x : Proper3 T, Rigid (U3 n) (profile s x)

theorem part_le (s : Fin n → Bool) : partSize s ≤ n := by
  unfold partSize
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem UpperProfiles.one (h : UpperProfiles T s) :
    F T s 1 ≤ U1 n ∧ (F T s 1 = U1 n ↔ MaxOne T) := by
  have up := one_upper h.unmarked
  refine ⟨up,?_, fun hx => Nat.le_antisymm up (h.one_witness hx).bound⟩
  intro eq
  by_contra bad
  have pos : 0 < U1 n := by unfold U1; omega
  suffices F T s 1 ≤ U1 n-1 by omega
  apply F_le_iff.mpr
  intro x y
  let a := partSize s
  let b := n-partSize s
  obtain ⟨le,he⟩ := opposite (h.unmarked x) (h.unmarked y) a b
  by_cases hi : best a b 1 (profile s x) (profile s y) = U1 n
  · obtain ⟨i,j,k,l⟩ := he hi
    obtain ⟨u,v,hv⟩ := (h.one_rigidity x y i j k l).resolve_left bad
    have k' := (best_le a b 1 (profile s x) (profile s y) u v).trans_lt hv
    exact Nat.le_sub_one_of_lt k'
  exact Nat.le_sub_one_of_lt (lt_of_le_of_ne le hi)

theorem UpperProfiles.two (h : UpperProfiles T s) :
    F T s 2 ≤ U2 n ∧ (F T s 2 = U2 n ↔ MaxTwo T) := by
  have aux (e : ℕ) (le : e ≤ 1) (p : e = 1 → ¬MaxTwo T) : F T s 2 ≤ U2 n-e :=
    F_le_iff.mpr fun x y => two_bound (h.two_options x y e le p)
  have up := aux 0 (by decide) (by intro e; contradiction)
  refine ⟨up,?_, fun hx => Nat.le_antisymm up (h.two_witness hx).bound⟩
  intro he
  by_contra bad
  have := aux 1 le_rfl (fun _ => bad)
  unfold U2 at *
  omega

theorem UpperProfiles.three (hn : 5 ≤ n) (h : UpperProfiles T s) :
    F T s 3 ≤ n+U3 n ∧ (F T s 3 = n+U3 n ↔ MaxMany T) := by
  have parts : partSize s + (n-partSize s) = n := by have := part_le s; omega
  have aux (e : ℕ) (le : e ≤ 1) (p : e = 1 → ¬MaxMany T) : F T s 3 ≤ n+(U3 n-e) := by
    apply F_le_iff.mpr
    intro x y
    have h' := three_upper (h.median x e le p) (h.median y e le p) (partSize s) (n-partSize s)
    rwa [parts] at h'
  have up := aux 0 (by decide) (by intro e; contradiction)
  refine ⟨up,?_,?_⟩
  · intro he
    by_contra bad
    have := aux 1 le_rfl (fun _ => bad)
    have pos : 0 < n^2 := Nat.pow_pos (by omega)
    have : 5 ≤ n^2 := (show 5 ≤ n from hn).trans (Nat.le_self_pow (by decide) n)
    unfold U3 M at *
    omega
  · intro hx
    obtain ⟨x,rig⟩ := h.median_witness hx
    have lo := (three_lower rig (partSize s) (n-partSize s)).trans (cost_le_F s 3 x x)
    rw [parts] at lo
    exact Nat.le_antisymm up lo

theorem UpperProfiles.upper (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (h : UpperProfiles T s) : Upper n (values T s) := by
  refine ⟨Height.base_le_zero ht hs, F_le_iff.mpr ?_, h.one.1,h.two.1,?_⟩
  · intro x y
    obtain ⟨u,v,k⟩ := h.shared x y
    exact common_zero k
  · simpa only [values, U3, Nat.add_assoc] using (h.three hn).1

/-- Non-star inputs on the lower side, with the bipartition oriented as
in the centroid argument. The same orientation is used for both endpoints. -/
structure LowerProfiles (T : SimpleGraph (Fin n)) (s : Fin n → Bool) : Prop where
  ordinary : ¬Star T → ¬Twin T →
    2 ≤ partSize s ∧ 2 ≤ n-partSize s ∧ ∃ (i k : ℕ) (x y : Proper3 T),
      profile s x = centroid (partSize s) (n-partSize s) i k false ∧
      profile s y = centroid (partSize s) (n-partSize s) i k true
  twin : ¬Star T → Twin T → ∃ k b : ℕ, 1 ≤ k ∧ 2 ≤ b ∧ b ≤ 3 ∧
    partSize s = 2*k+1 ∧ n = 2*k+1+b ∧
    (∃ x : Proper3 T, profile s x = twinProfile k b) ∧
    (∃ x y : Proper3 T, profile s x = special k (b-2) false ∧
      profile s y = special k (b-2) true) ∧
    (∀ x : Proper3 T, oppositeSum (profile s x) ≤ 2*n-1) ∧ base T ≤ 2*n

theorem LowerProfiles.nonstar {r : ℕ} (hn : 5 ≤ n) (hr : 1 ≤ r)
    (h : LowerProfiles T s) (ns : ¬Star T) :
    low n r ≤ score (values T s) r ∧
      (score (values T s) r = low n r ↔ MinimumShape T r) := by
  by_cases tw : Twin T
  · obtain ⟨k,b,hk,hb,hc,ha,hn',⟨x,hx⟩,⟨y,z,hy,hz⟩,cap,base'⟩ := h.twin ns tw
    have he : n-partSize s = b := by omega
    by_cases r1 : r = 1
    · subst r
      have h1 := cost_le_F s 1 y z
      rw [hy,hz,he,ha] at h1
      have l := special_value hk (by omega : b-2 ≤ 1)
      rw [show 2+(b-2)=b by omega] at l
      have hi := one_upper cap
      have eq : F T s 1 + 1 = 2*n := by omega
      have good := exact_exception (x := values T s) base' eq
      exact ⟨good.ge,fun _ => Or.inr ⟨rfl,tw⟩,fun _ => good⟩
    · have p := cost_le_F s 2 x x
      have q := cost_le_F s 3 x x
      rw [hx,ha,show n-(2*k+1)=b by omega] at p q
      have lo := (twin_lower_two hk hb hc).trans p
      have hi := (twin_lower_three hk hb hc).trans_le q
      rw [← hn'] at lo hi
      have ne := strict_exception (x := values T s) (by omega : 2 ≤ r) lo hi
      exact ⟨ne.le, by simp [MinimumShape,ns,r1,ne.ne']⟩
  · obtain ⟨ha,hb,i,k,x,y,hx,hy⟩ := h.ordinary ns tw
    have p := cost_le_F s 1 x y
    rw [hx,hy] at p
    have lo := (centroid_lower ha hb i k).trans p
    rw [show partSize s + (n-partSize s) = n by omega] at lo
    have ne := strict_ordinary (x := values T s) hr lo
    exact ⟨ne.le, by simp [MinimumShape,ns,tw,ne.ne']⟩
end Cereceda
