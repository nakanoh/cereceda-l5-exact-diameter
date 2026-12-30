module
public import Bipartite
public import SmallPath
public import SmallComplete
public import Rigidity
public import Final

/-! Challenge statements. See the README for assumptions and proof coverage. -/
@[expose] public section
namespace Cereceda.Verified
open SimpleGraph Gates Exchange Height
variable {n r m : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool}

theorem height_distance (ht : T.IsTree) {α β : Fin n → Fin 3}
    (ha : IsProper T α) (hb : IsProper T β) :
    ∃ h k : Fin n → ℤ, Slope T h ∧ Slope T k ∧ Parity h k ∧ tone h = α ∧ tone k = β ∧
      ∀ j, ReachableIn T α β j ↔ ∃ z : ℤ, Height.cost h (fun v => k v + 6*z) ≤ 2*j := by
  exact Height.tree_distance ht ha hb

theorem spare_colour {I D : Type} [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D]
    {x y : I → D} (w : I → ℕ) (more : Fintype.card I < Fintype.card D)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    Play w x y m ↔ toll w x y ≤ m := by
  exact Exchange.exact_toll more hx hy

theorem exact_distance {V : Type} [Fintype V] {G : SimpleGraph V}
    {x y : State r V} {u v : V} {d : V → Bool}
    (ht : G.IsTree) (hx : IsProper (join r G) x)
    (hy : IsProper (join r G) y) (e : G.Adj u v)
    (hd : ∀ i j, G.Adj i j → d i ≠ d j) (hu : d u = false) :
    ReachableIn (join r G) x y m ↔
      FrozenBound G x y m ∨
      (clique x ≠ clique y ∧ ∃ a b i k, Gate G a ∧ Gate G b ∧
        FrozenBound G x a i ∧ FrozenBound G b y k ∧
        i + toll (weights d r) (place a u v) (place b u v) + k ≤ m) := by
  exact Height.join_toll ht hx hy e hd hu

theorem finite_join (hn : 2 ≤ n) (ht : T.IsTree) (hr : 1 ≤ r) :
    ∃ D ≤ (n+r)^2, Diameter T r D := by
  exact finite_diameter hn ht hr

theorem labelled {N : ℕ} {J : SimpleGraph (Fin N)}
    (ht : T.IsTree) (hn : 2 ≤ n) (hr : 1 ≤ r) (f : J ≃g join r T) :
    (∀ d, J.IsDegenerate d ↔ r+1 ≤ d) ∧
    (∀ α β : Fin N → Fin ((r+1)+2), IsProper J α → IsProper J β →
      ReachableIn J α β (1 * N^2)) := by
  exact Height.labelled_join ht hn hr f

theorem mixing {V : Type} [Fintype V] {G : SimpleGraph V}
    {u v : V} {d : V → Bool} (hc : G.Connected) (e : G.Adj u v)
    (hd : ∀ i j, G.Adj i j → d i ≠ d j) (hu : d u = false) (j : ℕ) :
    Mixing G 3 ↔ Mixing (join j G) (j+3) := by
  exact Height.mixing_iff hc e hd hu j

theorem clique_upper {x y : Clique.Row r} (hx : Function.Injective x) (hy : Function.Injective y) :
    Clique.cost x y ≤ C r (Clique.diff x y) := by
  exact Clique.cost_le hx hy

theorem clique_witness {t : ℕ} (hr : 1 ≤ r) (ht : t ≤ 3) (hb : t ≤ r) (hs : r = 1 → t = 1) :
    ∃ x y : Clique.Row r, Function.Injective x ∧ Function.Injective y ∧ x ≠ y ∧
      Clique.diff x y = t ∧ Clique.cost x y = C r t := by
  exact Clique.attain hr ht hb hs

theorem gate_zero (ht : T.IsTree) (hs : SplitSide T s) : base T ≤ F T s 0 := by
  exact Height.base_le_zero ht hs

theorem leaf_minimax (hm : 2 ≤ m) (hr : 1 ≤ r) (d : ℕ) :
    leafBudget m r d ↔ low (m+1) r ≤ d := by
  exact leaf_iff hm hr

theorem centroid_bound {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (i k : ℕ) :
    2*(a+b) ≤ best a b 1 (centroid a b i k false) (centroid a b i k true) := by
  exact centroid_lower ha hb i k

theorem twin_one {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ 1) :
    best (2*k+1) (2+j) 1 (special k j false) (special k j true) + 1 = 2*(2*k+3+j) := by
  exact special_value hk hj

theorem twin_two_three {k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b) (hc : b ≤ 3) :
    2*(2*k+1+b) ≤ best (2*k+1) b 2 (twinProfile k b) (twinProfile k b) ∧
    2*(2*k+1+b) < best (2*k+1) b 3 (twinProfile k b) (twinProfile k b) := by
  exact ⟨twin_lower_two hk hb hc,twin_lower_three hk hb hc⟩

theorem exchange_two (f g : Vector6) (a b : ℕ) :
    4*best a b 2 f g ≤ 2*(a+b)+potential f+potential g := by
  exact two_average f g a b

theorem exchange_three {f g : Vector6} (hf : Flexible m f) (hg : Flexible m g) (a b : ℕ) :
    best a b 3 f g ≤ a+b+m := by
  exact three_upper hf hg a b

theorem algebraic_recurrence (x : Data) (hr : 3 ≤ r) : score x (r+2) = score x r+3 := by
  exact score_recurrence x hr

theorem slot_contraction (j : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Contraction j a b := by
  exact Pairing.contraction j ha hb

theorem exact_diameter (hn : 2 ≤ n) (ht : T.IsTree) (hr : 1 ≤ r) (hs : SplitSide T s) :
    Diameter T r (score (values T s) r) := by
  exact tree_score hn ht hr hs

theorem recurrence_exact (hn : 2 ≤ n) (ht : T.IsTree) (hr : 3 ≤ r) :
    ∀ d, Diameter T r d ↔ Diameter T (r+2) (d+3) := by
  exact tree_recurrence hn ht hr

theorem bipartite_distance {V : Type} [Fintype V] {G : SimpleGraph V}
    {x y : State r V} {u v : V} {d : V → Bool}
    (hc : G.Connected) (hm : Mixing G 3)
    (hx : IsProper (join r G) x) (hy : IsProper (join r G) y) (e : G.Adj u v)
    (hd : ∀ i j, G.Adj i j → d i ≠ d j) (hu : d u = false) :
    ReachableIn (join r G) x y m ↔
      FrozenBound G x y m ∨
      (clique x ≠ clique y ∧ ∃ a b i k, Gate G a ∧ Gate G b ∧
        FrozenBound G x a i ∧ FrozenBound G b y k ∧
        i + toll (weights d r) (place a u v) (place b u v) + k ≤ m) := by
  exact Height.bipartite_toll hc hm hx hy e hd hu

theorem all_minimizers (hn : 5 ≤ n) (ht : T.IsTree) (hr : 1 ≤ r) :
    ∃ d, Diameter T r d ∧ low n r ≤ d ∧ (d = low n r ↔ MinimumShape T r) := by
  exact minimum_classification hn ht hr

theorem minimum_exists (hn : 5 ≤ n) (hr : 1 ≤ r) :
    ∃ G : SimpleGraph (Fin n), G.IsTree ∧ Diameter G r (low n r) := by
  exact minimum_attained hn hr

theorem star_value_exact (hn : 3 ≤ n) (ht : T.IsTree) (st : Star T) (hr : 1 ≤ r) :
    Diameter T r (low n r) := by
  exact StarProof.exact_value hn ht st hr

theorem equal_branches (ht : T.IsTree) (tw : Twin T) : Diameter T 1 (2*n) := by
  exact TwinProof.one_exact ht tw

theorem full_exchange_upper (hn : 2 ≤ n) (ht : T.IsTree) (hs : SplitSide T s) :
    F T s 3 ≤ n + U3 n := by
  exact Median.F_three_le hn ht hs

theorem full_exchange_necessary (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (e : F T s 3 = n + U3 n) : MaxMany T := by
  exact Median.F_three_necessary hn ht hs e

theorem common_upper_bound (hn : 2 ≤ n) (ht : T.IsTree) (hs : SplitSide T s) :
    F T s 0 ≤ M n + 2 := by
  exact Spread.zero_upper hn ht hs

theorem full_exchange_exact (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s) :
    F T s 3 ≤ n+U3 n ∧ (F T s 3 = n+U3 n ↔ MaxMany T) := by
  exact Median.F_three_exact hn ht hs

theorem all_maximizers (hn : 5 ≤ n) (ht : T.IsTree) (hr : 1 ≤ r) :
    Diameter T r (high n r) ↔ MaximumShape T r := by
  exact high_iff hn ht hr

theorem maximum_exists (hn : 5 ≤ n) (hr : 1 ≤ r) :
    ∃ G : SimpleGraph (Fin n), G.IsTree ∧ Diameter G r (high n r) := by
  exact high_attained hn hr

theorem one_classification (hn : 5 ≤ n) (ht : T.IsTree) :
    ∃ d, Diameter T 1 d ∧ 2*n ≤ d ∧ d ≤ M n+4+bonus n ∧
      (d = 2*n ↔ Star T ∨ Twin T) ∧ (d = M n+4+bonus n ↔ MaxOne T) := by
  simpa [Classified,low,high,H,MinimumShape,MaximumShape] using sharp_tree hn ht (le_refl 1)

theorem two_classification (hn : 5 ≤ n) (ht : T.IsTree) :
    ∃ d, Diameter T 2 d ∧ 2*n+1 ≤ d ∧ d ≤ M n+n/2+4 ∧
      (d = 2*n+1 ↔ Star T) ∧ (d = M n+n/2+4 ↔ MaxTwo T) := by
  simpa [Classified,low,high,H,MinimumShape,MaximumShape,add_comm 1] using
    sharp_tree hn ht (by decide : 1 ≤ 2)

theorem many_classification (hn : 5 ≤ n) (ht : T.IsTree) (hr : 3 ≤ r) :
    ∃ d, Diameter T r d ∧ H r+2*n ≤ d ∧ d ≤ H r+n+M n+eta n ∧
      (d = H r+2*n ↔ Star T) ∧ (d = H r+n+M n+eta n ↔ MaxMany T) := by
  simpa [Classified,low,high,MinimumShape,MaximumShape,show r ≠ 1 by omega,
    show r ≠ 2 by omega] using sharp_tree hn ht (show 1 ≤ r by omega)

theorem exact_extrema (hn : 5 ≤ n) (hr : 1 ≤ r) : ExactExtrema n r := by
  exact Cereceda.exact_extrema hn hr

theorem small_complete_join (hn : 1 ≤ n) (hu : n ≤ 2) (ht : T.IsTree) (hr : 1 ≤ r) :
    Diameter T r (3*(r+n)/2) := by
  exact Cereceda.small_complete ht hn hu hr

theorem order_three {G : SimpleGraph (Fin 3)} (ht : G.IsTree) (hr : 1 ≤ r) :
    Star G ∧ Diameter G r (H r + 6) := by
  exact SmallPath.three ht hr

theorem order_four {G : SimpleGraph (Fin 4)} (ht : G.IsTree) (hr : 1 ≤ r) :
    (Star G ∨ Path G) ∧ ∃ d, Diameter G r d ∧ (d = H r + 8 ↔ Star G) ∧
      (d = H r + 9 ↔ Path G) := by
  exact ⟨four_star_or_path ht, SmallPath.four ht hr⟩

theorem lift_criterion (hc : T.Connected) (hs : SplitSide T s) :
    Lifts T ↔ Mixing T 3 := by
  exact lifts_iff hc hs

theorem spanning_tree_distance {G : SimpleGraph (Fin n)} {x y : State r (Fin n)}
    (hn : 2 ≤ n) (hc : G.Connected) (hs : SplitSide G s)
    (hm : Mixing G 3) (ht : T.IsTree) (le : T ≤ G)
    (hx : IsProper (join r G) x) (hy : IsProper (join r G) y) :
    ReachableIn (join r G) x y m ↔ ReachableIn (join r T) x y m := by
  exact Bipartite.via_tree hn hc hs hm ht le hx hy

theorem bipartite_upper {G : SimpleGraph (Fin n)} (hn : 5 ≤ n) (hr : 1 ≤ r)
    (hc : G.Connected) (hs : SplitSide G s) (hm : Mixing G 3) :
    ∃ d ≤ high n r, Diameter G r d := by
  exact Bipartite.upper hn hr hc hs hm

theorem bipartite_attainment (hn : 5 ≤ n) (hr : 1 ≤ r) :
    ∃ (G : SimpleGraph (Fin n)) (s : Fin n → Bool),
      G.Connected ∧ SplitSide G s ∧ Mixing G 3 ∧ Diameter G r (high n r) := by
  exact Bipartite.attained hn hr

theorem spanning_tree_necessary {G : SimpleGraph (Fin n)} (hn : 5 ≤ n) (hr : 1 ≤ r)
    (hc : G.Connected) (hs : SplitSide G s) (hm : Mixing G 3)
    (hd : Diameter G r (high n r)) (ht : T.IsTree) (le : T ≤ G) :
    MaximumShape T r := by
  exact Bipartite.necessary hn hr hc hs hm hd ht le

end Cereceda.Verified
