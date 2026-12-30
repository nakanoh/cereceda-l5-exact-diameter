module
public import Sharp
public import OddTwo

/-! # The diameter extrema for all trees of order at least five -/
@[expose] public section
namespace Cereceda
variable {n r : ℕ} {T : SimpleGraph (Fin n)}

theorem two_necessary (hn : 5 ≤ n) (ht : T.IsTree) (s : Fin n → Bool)
    (hs : SplitSide T s) (e : F T s 2 = U2 n) : MaxTwo T := by
  by_cases five : n=5
  · subst n
    exact five_two_necessary ht hs e
  by_contra bad
  exact (ExchangeTwo.sharp_two_lt (by omega) ht hs bad).ne e

theorem high_iff (hn : 5 ≤ n) (ht : T.IsTree) (hr : 1 ≤ r) :
    Diameter T r (high n r) ↔ MaximumShape T r :=
  ⟨high_necessary hn ht hr (two_necessary hn ht),high_sufficient hn ht hr⟩

theorem sharp_tree (hn : 5 ≤ n) (ht : T.IsTree) (hr : 1 ≤ r) : Classified T r := by
  obtain ⟨d,hd,lo,li⟩ := minimum_classification hn ht hr
  exact ⟨d,hd,lo,high_bound hn ht hr hd,li,
    fun e => (high_iff hn ht hr).mp (e ▸ hd),
    fun h => hd.unique ((high_iff hn ht hr).mpr h)⟩

/-- Both sharp bounds, both equivalences up to isomorphism, and attainment.
Only the order and the size of the clique are constrained. -/
theorem exact_extrema (hn : 5 ≤ n) (hr : 1 ≤ r) : ExactExtrema n r :=
  ⟨fun _ ht => sharp_tree hn ht hr,minimum_attained hn hr,high_attained hn hr⟩

end Cereceda
