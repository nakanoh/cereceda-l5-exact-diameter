module
public import Selection
public import StarProof
public import TwinProof

/-! # The minimum and all minimizing trees, independent of the upper estimates -/
@[expose] public section
namespace Cereceda
variable {n r : ℕ} {T : SimpleGraph (Fin n)}

theorem minimum_classification (hn : 5 ≤ n) (ht : T.IsTree) (hr : 1 ≤ r) :
    ∃ d, Diameter T r d ∧ low n r ≤ d ∧ (d = low n r ↔ MinimumShape T r) := by
  by_cases st : Star T
  · exact ⟨_,StarProof.exact_value (by omega) ht st hr,le_rfl,fun _ => Or.inl st,fun _ => rfl⟩
  have profiles : ∃ s, SplitSide T s ∧ LowerProfiles T s := by
    by_cases tw : Twin T
    · exact TwinProof.lower_profiles ht tw
    exact Selection.witness hn ht st tw
  obtain ⟨s,hs,lo⟩ := profiles
  exact ⟨_,tree_score (by omega) ht hr hs,lo.nonstar hn hr st⟩

theorem minimum_attained (hn : 5 ≤ n) (hr : 1 ≤ r) :
    ∃ G : SimpleGraph (Fin n), G.IsTree ∧ Diameter G r (low n r) := by
  obtain ⟨G,hg,g⟩ := exists_min_shape hn r
  obtain ⟨d,hd,_,eq⟩ := minimum_classification hn hg hr
  exact ⟨G,hg,(eq.mpr g) ▸ hd⟩

theorem from_upper (hn : 5 ≤ n) (hr : 1 ≤ r)
    (up : ∀ G : SimpleGraph (Fin n), G.IsTree → ∃ s, SplitSide G s ∧ UpperProfiles G s) :
    ExactExtrema n r := by
  have classify' (G : SimpleGraph (Fin n)) (ht : G.IsTree) : Classified G r := by
    obtain ⟨s,hs,hp⟩ := up G ht
    obtain ⟨d,hd,lo,eq⟩ := minimum_classification hn ht hr
    have hi := largest hn ht hr hs hp
    rw [← hd.unique (tree_score (by omega) ht hr hs)] at hi
    exact ⟨d,hd,lo,hi.1,eq,hi.2⟩
  refine ⟨classify',minimum_attained hn hr,?_⟩
  obtain ⟨G,hg,g⟩ := exists_max_shape hn r
  obtain ⟨d,hd,_,_,_,eq⟩ := classify' G hg
  exact ⟨G,hg,(eq.mpr g) ▸ hd⟩
end Cereceda
