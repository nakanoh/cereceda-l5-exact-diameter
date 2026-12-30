module
public import Arithmetic
public import Profiles
public import Gates
public import Height

/-! # Passing from individual palette changes to the diameter
The explicit normalization hypotheses concern paths for specified endpoints.
They do not postulate any of the extrema or the recurrence. -/
@[expose] public section
namespace Cereceda
open Gates
variable {n r m : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool}

noncomputable def values (T : SimpleGraph (Fin n)) (s : Fin n → Bool) : Data :=
  ⟨base T, F T s 0, F T s 1, F T s 2, F T s 3⟩

def possible (r t : ℕ) : Prop := t ≤ 3 ∧ t ≤ r ∧ (r = 1 → t = 1)

noncomputable def pair (s : Fin n → Bool) (t : ℕ) (x y : Proper3 T) :=
  best (partSize s) (n-partSize s) t (profile s x) (profile s y)

/-- The two directions still needed for the chain contraction in metric §4. -/
structure Normalization (T : SimpleGraph (Fin n)) (s : Fin n → Bool) (r : ℕ) : Prop where
  project : ∀ x y : State r (Fin n), IsProper (join r T) x → IsProper (join r T) y →
    clique x ≠ clique y → ∃ (t : ℕ) (u v : Proper3 T), possible r t ∧
      ∀ m, C r t + pair s t u v ≤ m → Via T x y m
  realize : ∀ t, possible r t → ∀ u v : Proper3 T, ∃ x y : State r (Fin n),
    IsProper (join r T) x ∧ IsProper (join r T) y ∧ clique x ≠ clique y ∧
      ∀ m, Via T x y m → C r t + pair s t u v ≤ m

theorem dist3_iff (ht : T.IsTree) (a b : Proper3 T) :
    dist3 T a.val b.val ≤ m ↔ ReachableIn T a.val b.val m := by
  have existsPath : {j : ℕ | ReachableIn T a.val b.val j}.Nonempty :=
    Height.connected_three ht a.property b.property
  constructor
  · intro le
    have path : ReachableIn T a.val b.val (dist3 T a.val b.val) := Nat.sInf_mem existsPath
    obtain ⟨_,_,_,_,_,_,_,rule⟩ := Height.tree_distance ht a.property b.property
    obtain ⟨z,hz⟩ := (rule _).mp path
    exact (rule _).mpr ⟨z,by omega⟩
  · exact fun p => Nat.sInf_le p

theorem base_iff (ht : T.IsTree) :
    base T ≤ m ↔ ∀ x y : Proper3 T, ReachableIn T x.val y.val m := by
  classical
  simp [base, Finset.sup_le_iff, ← dist3_iff ht]

theorem common_upper (ht : T.IsTree) (h : base T ≤ m)
    {x y : State r (Fin n)} (hx : IsProper (join r T) x) (hy : IsProper (join r T) y)
    (eq : clique x = clique y) : ReachableIn (join r T) x y m := by
  let f := names hx
  exact ((frozen_iff f hx hy eq).mpr
    ((base_iff ht).mp h ⟨_, proper_read f hx rfl⟩ ⟨_, proper_read f hy eq⟩)).reachable

theorem shift_sup {k t : ℕ} (hs : SplitSide T s) :
    k + F T s t ≤ m ↔ ∀ u v : Proper3 T, k + pair s t u v ≤ m := by
  constructor
  · intro h u v
    exact (Nat.add_le_add_left (cost_le_F s t u v) k).trans h
  · intro h
    let a : Proper3 T := ⟨_,door_proper hs .d01⟩
    have kbound := h a a
    have le : F T s t ≤ m-k := by
      apply F_le_iff.mpr
      intro u v
      have := h u v
      unfold pair at this
      omega
    omega

theorem score_le_iff (hr : 1 ≤ r) (h0 : base T ≤ F T s 0) :
    score (values T s) r ≤ m ↔ base T ≤ m ∧ ∀ t, possible r t → C r t + F T s t ≤ m := by
  simp only [score, values]
  constructor
  · intro h
    refine ⟨by split_ifs at h <;> omega, ?_⟩
    intro t ht
    unfold possible at ht
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> split_ifs at h <;> unfold C at * <;> omega
  · rintro ⟨b,h⟩
    have h1 := h 1 (by unfold possible; omega)
    split
    · subst r
      unfold C at h1
      omega
    · have h0' := h 0 (by unfold possible; omega)
      have h2 := h 2 (by unfold possible; omega)
      split
      · omega
      · have h3 := h 3 (by unfold possible; omega)
        omega

/-- No shortcut at equal clique colours. -/
def NoShortcut (T : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∀ x y : State r (Fin n), clique x = clique y → ∀ m,
    ReachableIn (join r T) x y m → Trace T True x y m

theorem base_lower (ht : T.IsTree) (fixed : NoShortcut T r) (h : Bounded T r m) :
    base T ≤ m := by
  apply (base_iff ht).mpr
  intro a b
  let x : State r (Fin n) := Sum.elim (Fin.castAdd 3) (Fin.natAdd r ∘ a.val)
  have hx : IsProper (join r T) x := by
    intro i j e eq
    cases i <;> cases j
    · have hEq := congrArg Fin.val eq
      exact e (Fin.ext hEq)
    · have := congrArg Fin.val eq
      simp [x] at this
      omega
    · have := congrArg Fin.val eq
      simp [x] at this
      omega
    · apply a.property _ _ e
      have := congrArg Fin.val eq
      simp [x] at this
      exact Fin.ext this
  let f := names hx
  have get (c : Fin n → Fin 3) : read f (paint f c) = c := by
    funext i
    have mem : side (paint f c) i ∈ palette x := (f.symm (c i)).property
    unfold Gates.read
    rw [dite_eq_left mem]
    exact f.apply_symm_apply (c i)
  have p := h _ _ (proper_paint f hx a.property) (proper_paint f hx b.property)
  have q : ReachableIn T (Gates.read f (paint f a.val)) (Gates.read f (paint f b.val)) m := read_trace (x := paint f a.val) (y := paint f b.val) f (fixed (paint f a.val) (paint f b.val) rfl m p)
  rwa [get,get] at q

theorem metric_iff (hr : 1 ≤ r) (ht : T.IsTree) (he : ∃ x y, T.Adj x y)
    (hs : SplitSide T s) (h0 : base T ≤ F T s 0)
    (fixed : NoShortcut T r) (norm : Normalization T s r) :
    Bounded T r m ↔ score (values T s) r ≤ m := by
  rw [score_le_iff hr h0]
  constructor
  · intro h
    refine ⟨base_lower ht fixed h, fun t ht' => (shift_sup hs).mpr ?_⟩
    intro u v
    obtain ⟨x,y,hx,hy,ne,lb⟩ := norm.realize _ ht' u v
    exact lb m ((reachable_iff_via he ne).mp (h x y hx hy))
  · rintro ⟨b,all⟩ x y hx hy
    by_cases e : clique x = clique y
    · exact common_upper ht b hx hy e
    obtain ⟨t,u,v,ht',up⟩ := norm.project _ _ hx hy e
    exact (up m ((shift_sup hs).mp (all t ht') u v)).reachable

end Cereceda
