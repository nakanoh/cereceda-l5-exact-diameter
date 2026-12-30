module
public import Bounds
public import Connected

/-! # Conditional extrema for actual recolouring graphs
The premises are listed separately to distinguish the chain-contraction step,
the leaf reduction, and the profile estimates. No assumption is used for
the quadratic bound or the existence of the diameter. -/
@[expose] public section
namespace Cereceda

variable {n r : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool}

theorem has_edge (hn : 2 ≤ n) (ht : T.IsTree) : ∃ u v, T.Adj u v := by
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  have : Nontrivial (Fin n) := ⟨u,v,by simp [u,v]⟩
  exact ⟨u, ht.connected.preconnected.exists_adj_of_nontrivial u⟩

theorem finite_diameter (hn : 2 ≤ n) (ht : T.IsTree) (hr : 1 ≤ r) :
    ∃ D ≤ (n+r)^2, Diameter T r D := by
  simpa using Height.diameter_exists ht (has_edge hn ht) hr

theorem score_exact (hn : 2 ≤ n) (ht : T.IsTree) (hr : 1 ≤ r) (hs : SplitSide T s)
    (norm : Normalization T s r) : Diameter T r (score (values T s) r) := by
  have e := has_edge hn ht
  have fixed : NoShortcut T r :=
    fun _ _ eq _ => (Height.fixed_isometric ht.connected e eq).mp
  have rule (m : ℕ) := metric_iff (m := m) hr ht e hs (Height.base_le_zero ht hs) fixed norm
  exact ⟨(rule _).mpr le_rfl, fun m => (rule m).mp⟩

theorem recurrence (hn : 2 ≤ n) (ht : T.IsTree) (hr : 3 ≤ r) (hs : SplitSide T s)
    (a : Normalization T s r) (b : Normalization T s (r+2)) :
    ∀ d, Diameter T r d ↔ Diameter T (r+2) (d+3) := by
  have l := score_exact hn ht (by omega : 1 ≤ r) hs a
  have h := score_exact hn ht (by omega : 1 ≤ r+2) hs b
  rw [score_recurrence _ hr] at h
  intro d
  constructor
  · intro hd
    rwa [hd.unique l]
  · intro hd
    rwa [Nat.add_right_cancel (hd.unique h)]

theorem largest (hn : 5 ≤ n) (ht : T.IsTree) (hr : 1 ≤ r) (hs : SplitSide T s)
    (up : UpperProfiles T s) :
    score (values T s) r ≤ high n r ∧
    (score (values T s) r = high n r ↔ MaximumShape T r) := by
  have h := up.upper hn ht hs
  by_cases a : r = 1
  · subst r
    rw [MaximumShape,ite_eq_left (rfl : (1:ℕ) = 1),← up.one.2]
    exact h.first
  by_cases b : r = 2
  · subst r
    rw [MaximumShape,ite_eq_right a,ite_eq_left (rfl : (2:ℕ) = 2),← up.two.2]
    apply h.second hn
    intro nn tie
    apply up.two.2.mpr
    have e := up.one.2.mp tie
    unfold MaxOne DoubleSix Seven at e
    right
    refine ⟨by omega,?_⟩
    rcases e with h|h|h|h
    · exact h.2
    all_goals omega
  rw [MaximumShape,ite_eq_right a,ite_eq_right b,← (up.three hn).2]
  simpa only [values,U3,Nat.add_assoc] using h.many hn (show 3 ≤ r by omega)

/-- One consistent orientation of the bipartition for all the profile estimates. -/
def TreeInputs (T : SimpleGraph (Fin n)) : Prop :=
  ∃ s : Fin n → Bool, SplitSide T s ∧
    (∀ r, 1 ≤ r → Normalization T s r) ∧
    (Star T → ∀ r, 1 ≤ r → ∀ m, Bounded T r m ↔ leafBudget (n-1) r m) ∧
    LowerProfiles T s ∧ UpperProfiles T s

def Classified (T : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∃ d, Diameter T r d ∧ low n r ≤ d ∧ d ≤ high n r ∧
    (d = low n r ↔ MinimumShape T r) ∧ (d = high n r ↔ MaximumShape T r)

theorem classify (hn : 5 ≤ n) (ht : T.IsTree) (hr : 1 ≤ r)
    (inputs : TreeInputs T) : Classified T r := by
  obtain ⟨s,hs,norm,leaf,lo,up⟩ := inputs
  have diam := score_exact (by omega) ht hr hs (norm r hr)
  have hi := largest hn ht hr hs up
  have bottom : low n r ≤ score (values T s) r ∧
      (score (values T s) r = low n r ↔ MinimumShape T r) := by
    by_cases star : Star T
    · have e := diam.unique (star_value (by omega) hr (leaf star r hr))
      exact ⟨e.ge,fun _ => Or.inl star,fun _ => e⟩
    exact lo.nonstar hn hr star
  exact ⟨_,diam,bottom.1,hi.1,bottom.2,hi.2⟩

def ExactExtrema (n r : ℕ) : Prop :=
  (∀ T : SimpleGraph (Fin n), T.IsTree → Classified T r) ∧
  (∃ T : SimpleGraph (Fin n), T.IsTree ∧ Diameter T r (low n r)) ∧
  (∃ T : SimpleGraph (Fin n), T.IsTree ∧ Diameter T r (high n r))

theorem extrema (hn : 5 ≤ n) (hr : 1 ≤ r)
    (inputs : ∀ T : SimpleGraph (Fin n), T.IsTree → TreeInputs T) : ExactExtrema n r := by
  have h (T : SimpleGraph (Fin n)) (ht : T.IsTree) := classify hn ht hr (inputs T ht)
  refine ⟨h,?_,?_⟩
  · obtain ⟨G,hg,g⟩ := exists_min_shape hn r
    obtain ⟨d,hd,_,_,eq,_⟩ := h G hg
    exact ⟨G,hg,(eq.mpr g) ▸ hd⟩
  · obtain ⟨G,hg,g⟩ := exists_max_shape hn r
    obtain ⟨d,hd,_,_,_,eq⟩ := h G hg
    exact ⟨G,hg,(eq.mpr g) ▸ hd⟩
end Cereceda
