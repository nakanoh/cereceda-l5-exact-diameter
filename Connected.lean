module
public import HeightExtra
@[expose] public section
namespace Cereceda.Height
open SimpleGraph Finset Gates Exchange

variable {V : Type} {G : SimpleGraph V} {u v : V} {h k : V → ℤ}
variable {r n : ℕ} {x y : State r V} {d : V → Bool}

private theorem walk_diff (hh : Slope G h) (p : G.Walk u v) :
    (h v - h u).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | cons e p ih =>
    have := hh e
    rw [Walk.length_cons]
    omega

/-- Collapse heights to two consecutive levels at a chosen root. -/
def collapse (h : V → ℤ) (u w : V) := h u + (h w - h u) % 2

lemma collapse_slope (hh : Slope G h) (u : V) : Slope G (collapse h u) := by
  intro a b e
  have := hh e
  unfold collapse
  omega

lemma collapse_parity (h : V → ℤ) (u : V) : Parity h (collapse h u) := by
  intro w
  unfold collapse
  omega

lemma collapse_two (hh : Slope G h) (e : G.Adj u v) (w : V) :
    collapse h u w = collapse h u u ∨ collapse h u w = collapse h u v := by
  have := hh e
  unfold collapse
  omega

variable [Fintype V]

theorem collapse_cost (ht : G.IsTree) (hh : Slope G h) (u : V) :
    cost h (collapse h u) ≤ (Fintype.card V - 1) * Fintype.card V := by
  classical
  unfold cost
  rw [← add_sum_erase _ _ (mem_univ u)]
  have hz : (h u - collapse h u u).natAbs = 0 := by simp [collapse]
  rw [hz, zero_add]
  have he : (Fintype.card V - 1) * Fintype.card V =
      (univ.erase u).card • Fintype.card V := by
    rw [card_erase_of_mem (mem_univ u), card_univ, smul_eq_mul]
  rw [he]
  apply sum_le_card_nsmul
  intro w _
  obtain ⟨p,hp,_⟩ := ht.existsUnique_path u w
  have lh := hp.length_lt_natCard
  rw [Nat.card_eq_fintype_card] at lh
  have := walk_diff hh p
  unfold collapse
  omega

theorem cost_symm (h k : V → ℤ) : cost h k = cost k h := by
  apply Finset.sum_congr rfl
  intro w _
  omega

def approach (n : ℕ) := ((n-1)*n+1)/2

/-- Both directions of an approach use at most the same fixed budget. -/
theorem reach_gate (ht : G.IsTree) (e : G.Adj u v) (hx : IsProper (join r G) x) :
    ∃ a, Gate G a ∧ Trace G True x a (approach (Fintype.card V)) ∧
      Trace G True a x (approach (Fintype.card V)) := by
  let f := names hx
  have hp := proper_read f hx rfl
  obtain ⟨h,_,hh,_,_,hc,_⟩ := tree_lifts ht hp hp
  let k := collapse h u
  have hk : Slope G k := collapse_slope hh u
  have hpar : Parity h k := collapse_parity h u
  have hd : cost h k ≤ 2 * approach (Fintype.card V) := by
    have := collapse_cost ht hh u
    unfold approach k
    omega
  have hrev : cost k h ≤ 2 * approach (Fintype.card V) := by rwa [cost_symm]
  have hf := paint_trace f hx (Height.realize hh hk hpar hd)
  have hb := paint_trace f hx (Height.realize hk hh (fun w ↦ (hpar w).symm) hrev)
  rw [hc, paint_read f hx rfl] at hf hb
  refine ⟨paint f (tone k),⟨proper_paint f hx (proper hk),u,v,e,?_⟩,hf,hb⟩
  intro w
  have htone : tone k w = tone k u ∨ tone k w = tone k v := by
    rcases collapse_two hh e w with h₁|h₁
    · exact Or.inl (Fin.ext (by simp only [tone,k,h₁]))
    · exact Or.inr (Fin.ext (by simp only [tone,k,h₁]))
  simp only [side,paint,Sum.elim_inr]
  rcases htone with he|he <;> simp [he]

theorem gate_toll (hc : G.Connected) (gx : Gate G x) (gy : Gate G y) (e : G.Adj u v)
    (hd : ∀ i j, G.Adj i j → d i ≠ d j) (hu : d u = false) :
    ReachableIn (join r G) x y n ↔ toll (weights d r) (place x u v) (place y u v) ≤ n :=
  (gate_fits hc gx gy e hd hu).trans (fits_iff (place_inj gx e) (place_inj gy e))

theorem weight_sum (d : V → Bool) (r : ℕ) :
    (∑ i, weights d r i) = r + Fintype.card V := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  have h : (univ.filter (fun w ↦ ¬d w = true)) = (univ.filter (fun w ↦ d w = false)) := by
    refine filter_congr ?_
    intro w _
    cases d w <;> simp
  have e := card_filter_add_card_filter_not (s := univ) (fun w ↦ d w = true)
  rw [h, card_univ] at e
  simp [weights,e]

theorem gate_upper (ht : G.IsTree) (gx : Gate G x) (gy : Gate G y) (e : G.Adj u v)
    (hm : 2*(r+Fintype.card V) ≤ n) : ReachableIn (join r G) x y n := by
  let d := fun w ↦ decide (G.dist u w % 2 = 1)
  have hd : ∀ i j, G.Adj i j → d i ≠ d j := by
    intro i j hij
    have := ht.dist_eq_dist_add_one_of_adj u hij
    simp only [d,ne_eq, decide_eq_decide]
    omega
  have hu : d u = false := by simp [d]
  apply (gate_fits ht.connected gx gy e hd hu).mpr
  refine ⟨univ, ?_, ?_⟩
  · intro S h
    obtain ⟨i,hi⟩ := h.1
    exact ⟨i,hi,mem_univ _⟩
  · have h := sum_le_sum_of_subset (f := weights d r)
      (subset_univ (moved (place x u v) (place y u v)))
    rw [weight_sum] at h ⊢
    omega

private lemma quadratic_arithmetic (r n : ℕ) (hr : 1 ≤ r) (hn : 2 ≤ n) :
    2 * approach n + 2 * (r+n) ≤ (n+r)^2 := by
  have p : (n-1)*n + n = n*n := by
    rw [← Nat.succ_mul, (show (n-1).succ = n by omega)]
  have h₁ : n ≤ n*r := by simpa using Nat.mul_le_mul_left n hr
  have h₂ : n ≤ r*n := by simpa using Nat.mul_le_mul_right n hr
  have h₃ : 2*r ≤ r*r + 1 := by
    by_cases h : r = 1
    · subst r; decide
    have := Nat.mul_le_mul_right r (show 2 ≤ r by omega)
    omega
  unfold approach
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]
  omega

/-- An unconditional Cereceda bound with constant 1 on the whole join
family with at least one edge in the tree. -/
theorem quadratic (ht : G.IsTree) (edge : ∃ u v, G.Adj u v) (hr : 1 ≤ r) :
    Bounded G r ((Fintype.card V + r)^2) := by
  intro a b ha hb
  obtain ⟨u,v,e⟩ := edge
  have hn : 2 ≤ Fintype.card V := by
    let : Nontrivial V := ⟨u,v,e.ne⟩
    exact Fintype.one_lt_card
  have h := quadratic_arithmetic r (Fintype.card V) hr hn
  obtain ⟨x,gx,l,_⟩ := reach_gate ht e ha
  obtain ⟨y,gy,_,p⟩ := reach_gate ht e hb
  let m := (Fintype.card V + r)^2 - 2 * approach (Fintype.card V)
  have hmid : 2 * (r + Fintype.card V) ≤ m := by unfold m; omega
  have hm := trace_of_reachable (gate_upper ht gx gy e hmid)
  have eq : approach (Fintype.card V) + m + approach (Fintype.card V) =
      (Fintype.card V + r)^2 := by unfold m; omega
  rw [← eq]
  exact ((l.forget.append hm).append p.forget).reachable

theorem diameter_exists (ht : G.IsTree) (edge : ∃ u v, G.Adj u v) (hr : 1 ≤ r) :
    ∃ D ≤ (Fintype.card V + r)^2, Diameter G r D := by
  classical
  have b := quadratic ht edge hr
  have h : ∃ m, Bounded G r m := ⟨_,b⟩
  exact ⟨Nat.find h,Nat.find_min' h b,Nat.find_spec h,fun _ hm ↦ Nat.find_min' h hm⟩


theorem automatic_edge (ht : G.IsTree) (hn : 2 ≤ Fintype.card V) : ∃ u v, G.Adj u v := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨u,v,huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := ht.connected u v
  cases p with
  | nil => exact (huv rfl).elim
  | cons e _ => exact ⟨_,_,e⟩

end Cereceda.Height

/-!
The next two definitions follow FormalConjecturesForMathlib/Combinatorics/
SimpleGraph/Degeneracy.lean at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
Copyright 2026 The Formal Conjectures Authors, Apache-2.0.
-/

namespace SimpleGraph

open scoped Classical in
noncomputable def neighborsWithin {V : Type*} (H : SimpleGraph V) (s : Finset V) (v : V) :
    Finset V := s.filter (H.Adj v)

def IsDegenerate {V : Type*} (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, (neighborsWithin H s v).card ≤ r

end SimpleGraph

namespace Cereceda.Height
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} {r : ℕ}

private def block (V : Type) (r : ℕ) : Finset (Fin r ⊕ V) :=
  univ.map ⟨Sum.inl,fun _ _ he ↦ Sum.inl.inj he⟩

private lemma block_card : (block V r).card = r := by simp [block]

private lemma block_mem (i : Fin r) : (Sum.inl i : Fin r ⊕ V) ∈ block V r :=
  mem_map.mpr ⟨i,mem_univ _,rfl⟩

private lemma block_out (i : V) : (Sum.inr i : Fin r ⊕ V) ∉ block V r := by
  intro h
  obtain ⟨j,_,hj⟩ := mem_map.mp h
  cases hj

theorem degeneracy_lower {u v : V} (e : G.Adj u v) {m : ℕ}
    (h : (join r G).IsDegenerate m) : r+1 ≤ m := by
  classical
  let s : Finset (Fin r ⊕ V) := insert (.inr u) (insert (.inr v) (block V r))
  have hs : s.card = r+2 := by
    unfold s
    rw [card_insert_of_notMem (by simp [e.ne,block_out]), card_insert_of_notMem (block_out v),
      block_card]
  have hc (i j : Fin r ⊕ V) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) : (join r G).Adj i j := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact fun he ↦ hne (congrArg Sum.inl he)
      | inr _ => trivial
    | inr i =>
      cases j with
      | inl _ => trivial
      | inr j =>
        simp [s,block_out] at hi hj hne
        change G.Adj i j
        rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | contradiction | exact e | exact e.symm
  obtain ⟨i,hi,hd⟩ := h s ⟨.inr u, by simp [s]⟩
  have hsub : s.erase i ⊆ neighborsWithin (join r G) s i := by
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    exact mem_filter.mpr ⟨hj', hc i j hi hj' hne.symm⟩
  have hle := le_trans (card_le_card hsub) hd
  rw [card_erase_of_mem hi,hs] at hle
  omega


/-- A vertex farthest from a fixed root in the chosen set can have at most
one neighbour of the tree in the set, namely its predecessor. -/
private theorem sparse_vertex (ht : G.IsTree) (s : Finset V) (hs : s.Nonempty) :
    ∃ i ∈ s, ∃ w, ∀ j ∈ s, G.Adj i j → j = w := by
  obtain ⟨o⟩ := ht.connected.nonempty
  choose p hp using fun i ↦ (ht.existsUnique_path o i).exists
  obtain ⟨i,hi,hm⟩ := exists_max_image s (fun j ↦ (p j).length) hs
  refine ⟨i,hi,(p i).penultimate,?_⟩
  intro j hj hij
  apply ht.isAcyclic.eq_penultimate_of_adj_end (hp i) hij
  by_contra h
  have he := (ht.existsUnique_path o j).unique (hp j) ((hp i).concat h hij)
  have le : (p j).length ≤ (p i).length := hm j hj
  rw [he,Walk.length_concat] at le
  omega

variable [Fintype V]

theorem degeneracy_upper (ht : G.IsTree) (r : ℕ) : (join r G).IsDegenerate (r+1) := by
  classical
  intro s hs
  let t := univ.filter fun i ↦ (Sum.inr i : Fin r ⊕ V) ∈ s
  have him (i : V) : i ∈ t ↔ (Sum.inr i : Fin r ⊕ V) ∈ s := by simp [t]
  by_cases h : t.Nonempty
  · obtain ⟨i,hi,w,hw⟩ := sparse_vertex ht t h
    refine ⟨.inr i,(him i).mp hi,?_⟩
    have hsub : neighborsWithin (join r G) s (.inr i) ⊆ insert (.inr w) (block V r) := by
      rintro (j|j) hj
      · exact mem_insert_of_mem (block_mem j)
      obtain ⟨hj',he⟩ := mem_filter.mp hj
      exact mem_insert.mpr (.inl (congrArg Sum.inr (hw j ((him j).mpr hj') he)))
    have le := card_le_card hsub
    rwa [card_insert_of_notMem (block_out w),block_card] at le
  · obtain ⟨i,hi⟩ := hs
    refine ⟨i,hi,?_⟩
    have hsub : neighborsWithin (join r G) s i ⊆ block V r := by
      rintro (j|j) hj
      · exact block_mem j
      exact (h ⟨j,(him j).mpr (mem_filter.mp hj).1⟩).elim
    have le := card_le_card hsub
    rw [block_card] at le
    exact Nat.le.step le

theorem degeneracy_iff (ht : G.IsTree) (edge : ∃ u v, G.Adj u v) {m : ℕ} :
    (join r G).IsDegenerate m ↔ r+1 ≤ m := by
  obtain ⟨u,v,e⟩ := edge
  refine ⟨degeneracy_lower e, ?_⟩
  intro h s hs
  obtain ⟨i,hi,le⟩ := degeneracy_upper ht r s hs
  exact ⟨i,hi,le.trans h⟩

end Cereceda.Height

namespace Cereceda.Height
open SimpleGraph Finset Gates Exchange

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {n r N : ℕ}

private lemma transport_degeneracy (f : G ≃g H) {m : ℕ} (h : H.IsDegenerate m) :
    G.IsDegenerate m := by
  classical
  let i : V ↪ W := ⟨f,f.injective⟩
  intro s hs
  obtain ⟨y,hy,hle⟩ := h (s.map i) hs.map
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  refine ⟨x,hx,?_⟩
  have sub : (G.neighborsWithin s x).map i ⊆ H.neighborsWithin (s.map i) (i x) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
    obtain ⟨hv',e⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_map.mpr ⟨_,hv',rfl⟩,f.map_adj_iff.mpr e⟩
  have le := (card_le_card sub).trans hle
  rwa [card_map] at le

/-- Transport to the labelled vertex set used in the upstream conjecture.
The degree parameter is minimal. The number of colours is that parameter
plus two, and the quadratic constant is one. -/
theorem labelled_join {T : SimpleGraph (Fin n)} {J : SimpleGraph (Fin N)}
    (ht : T.IsTree) (hn : 2 ≤ n) (hr : 1 ≤ r) (f : J ≃g join r T) :
    (∀ m, J.IsDegenerate m ↔ r+1 ≤ m) ∧
    (∀ α β : Fin N → Fin ((r+1)+2), IsProper J α → IsProper J β →
      ReachableIn J α β (1 * N^2)) := by
  have edge := automatic_edge ht (by simpa using hn)
  refine ⟨fun m ↦ ⟨fun h ↦ (degeneracy_iff ht edge).mp (transport_degeneracy f.symm h),
    fun h ↦ transport_degeneracy f ((degeneracy_iff ht edge).mpr h)⟩,?_⟩
  intro α β hα hβ
  have hc : Fintype.card (Fin n) + r = N := by
    have he := Fintype.card_congr f.toEquiv
    simp only [Fintype.card_sum,Fintype.card_fin] at he ⊢
    omega
  have h := quadratic ht edge hr
  rw [hc] at h
  have lab (γ : Fin N → Fin ((r+1)+2)) (hg : IsProper J γ) :
      IsProper (join r T) (γ ∘ f.symm) := fun _ _ e ↦ hg _ _ (f.symm.map_adj_iff.mpr e)
  obtain ⟨g,h₀,h₁,hp,hs⟩ := h _ _ (lab α hα) (lab β hβ)
  rw [one_mul]
  refine ⟨fun i ↦ g i ∘ f,?_,?_,?_,?_⟩
  · funext v
    simp [h₀]
  · funext v
    simp [h₁]
  · exact fun i _ _ e ↦ hp i _ _ (f.map_adj_iff.mpr e)
  · exact fun i _ _ a b ↦ f.injective (hs i _ _ a b)

end Cereceda.Height

namespace Cereceda.Height
open SimpleGraph Finset Gates Exchange

variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {r n : ℕ} {x y : State r V} {u v : V} {d : V → Bool}

/-- Exact distance between any two proper join colourings. For different
cliques, the cost of the middle part is the sum of the displaced weights
plus the sum of the minimum weights on closed nontrivial cycles. -/
theorem join_toll (ht : G.IsTree) (hx : IsProper (join r G) x)
    (hy : IsProper (join r G) y) (e : G.Adj u v)
    (hd : ∀ i j, G.Adj i j → d i ≠ d j) (hu : d u = false) :
    ReachableIn (join r G) x y n ↔
      FrozenBound G x y n ∨
      (clique x ≠ clique y ∧ ∃ a b i k, Gate G a ∧ Gate G b ∧
        FrozenBound G x a i ∧ FrozenBound G b y k ∧
        i + toll (weights d r) (place a u v) (place b u v) + k ≤ n) := by
  rw [join_distance ht hx hy e hd hu]
  apply or_congr_right
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,b,i,j,k,ga,gb,fa,w,fb,rfl⟩
    have le := (fits_iff (place_inj ga e) (place_inj gb e)).mp w
    exact ⟨a,b,i,k,ga,gb,fa,fb,by omega⟩
  · rintro ⟨a,b,i,k,ga,gb,fa,fb,hn⟩
    exact ⟨a,b,i,n-i-k,k,ga,gb,fa,
      (fits_iff (place_inj ga e) (place_inj gb e)).mpr (by omega),fb,by omega⟩

end Cereceda.Height

namespace Cereceda.Height
open SimpleGraph Finset Gates Exchange

variable {V : Type} {G : SimpleGraph V} {r : ℕ} {u v : V} {d : V → Bool}

def Mixing (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∀ α β : V → Fin q, IsProper G α → IsProper G β → ∃ m, ReachableIn G α β m

def Lifts (G : SimpleGraph V) : Prop :=
  ∀ α : V → Fin 3, IsProper G α → ∃ h, Slope G h ∧ tone h = α

private def bipHeight (d : V → Bool) : V → ℤ := fun w ↦ if d w then 1 else 0

private lemma bip_slope (hd : ∀ i j, G.Adj i j → d i ≠ d j) : Slope G (bipHeight d) := by
  intro i j e
  have := hd i j e
  unfold bipHeight
  cases hi : d i <;> cases hj : d j <;> simp [hi,hj] at this ⊢

private lemma painted (e : G.Adj u v) (hd : ∀ i j, G.Adj i j → d i ≠ d j)
    {x : State r V} (hx : IsProper (join r G) x) (f : Names x) :
    Gate G (paint f (tone (bipHeight d))) := by
  refine ⟨proper_paint f hx (proper (bip_slope hd)),u,v,e,?_⟩
  intro w
  have h := hd u v e
  cases hu : d u <;> cases hv : d v <;> cases hw : d w <;>
    simp [side,paint,tone,bipHeight,hu,hv,hw] at h ⊢

private lemma same_clique (r : ℕ) (α : V → Fin 3) (ha : IsProper G α) :
    ∃ x : State r V, IsProper (join r G) x := by
  let x : State r V := Sum.elim (Fin.castAdd 3) (Fin.natAdd r ∘ α)
  refine ⟨x,?_⟩
  rintro (i|i) (j|j) h he
  · have hval := congrArg Fin.val he
    exact (show i ≠ j from h) (Fin.ext hval)
  · have := congrArg Fin.val he
    simp [x] at this
    omega
  · have := congrArg Fin.val he
    simp [x] at this
    omega
  · apply ha i j h
    have := congrArg Fin.val he
    simp [x] at this
    exact Fin.ext this

private lemma read_paint {x : State r V} (f : Names x) (α : V → Fin 3) :
    Gates.read f (paint f α) = α := by
  funext w
  have h : side (paint f α) w ∈ palette x := (f.symm (α w)).property
  unfold Gates.read
  rw [dite_eq_left h]
  exact f.apply_symm_apply (α w)

variable [Fintype V]

/-- Connectivity equivalence from extension §1 for every connected bipartite
graph with an edge. There is no restriction on the number of clique vertices. -/
theorem mixing_iff (hc : G.Connected) (e : G.Adj u v)
    (hd : ∀ i j, G.Adj i j → d i ≠ d j) (hu : d u = false) (r : ℕ) :
    Mixing G 3 ↔ Mixing (join r G) (r+3) := by
  let c := tone (bipHeight d)
  have hc' : IsProper G c := proper (bip_slope hd)
  constructor
  · intro h x y hx hy
    let f := names hx
    let g := names hy
    have ga := painted e hd hx f
    have gb := painted e hd hy g
    obtain ⟨i,l⟩ := h _ _ (proper_read f hx rfl) hc'
    obtain ⟨k,q⟩ := h _ _ hc' (proper_read g hy rfl)
    have l' := paint_trace f hx l
    have q' := paint_trace g hy q
    rw [paint_read f hx rfl] at l'
    rw [paint_read g hy rfl] at q'
    have p := (gate_toll hc ga gb e hd hu).mpr le_rfl
    exact ⟨_,((l'.forget.append (trace_of_reachable p)).append q'.forget).reachable⟩
  · intro h α β ha hb
    obtain ⟨x,hx⟩ := same_clique r c hc'
    let f := names hx
    have hx' := proper_paint f hx ha
    have hy' := proper_paint f hx hb
    obtain ⟨m,p⟩ := h _ _ hx' hy'
    have t := (fixed_isometric hc ⟨u,v,e⟩ (x := paint f α) (y := paint f β) rfl).mp p
    have path := read_trace (x := paint f α) (show Names (paint f α) from f) t
    change ReachableIn G (Gates.read f (paint f α)) (Gates.read f (paint f β)) m at path
    rw [read_paint,read_paint] at path
    exact ⟨m,path⟩

end Cereceda.Height

namespace Cereceda.Height
open SimpleGraph Finset Gates Exchange

variable {V : Type} {G : SimpleGraph V} {r : ℕ} {u v : V} {d : V → Bool}

private lemma transport_parity {h k : V → ℤ} (hh : Slope G h) (hk : Slope G k)
    (p : G.Walk u v) (hu : h u % 2 = k u % 2) : h v % 2 = k v % 2 := by
  induction p with
  | nil => exact hu
  | cons e p ih =>
    have := hh e
    have := hk e
    apply ih
    omega

lemma joint_lifts (hc : G.Connected) (hl : Lifts G) {α β : V → Fin 3}
    (ha : IsProper G α) (hb : IsProper G β) :
    ∃ h k, Slope G h ∧ Slope G k ∧ Parity h k ∧ tone h = α ∧ tone k = β := by
  obtain ⟨h,hh,rfl⟩ := hl α ha
  obtain ⟨k,hk,rfl⟩ := hl β hb
  obtain ⟨o⟩ := hc.nonempty
  let l := fun i ↦ k i + 3 * (h o - k o)
  have hs : Slope G l := by
    intro a b e
    have := hk e
    unfold l
    omega
  refine ⟨h,l,hh,hs,?_,rfl,?_⟩
  · intro v
    exact transport_parity hh hs (hc o v).some (by unfold l; omega)
  · funext v
    rw [same_tone]
    unfold l
    omega

variable [Fintype V]

/-- The lift condition uses unit increments along every edge. -/
theorem lifts_iff (hc : G.Connected) (hd : ∀ i j, G.Adj i j → d i ≠ d j) :
    Lifts G ↔ Mixing G 3 := by
  constructor
  · intro hl α β ha hb
    obtain ⟨h,k,hh,hk,hp,rfl,rfl⟩ := joint_lifts hc hl ha hb
    exact ⟨cost h k,Height.realize hh hk hp (by omega)⟩
  · intro hm α ha
    obtain ⟨m,p⟩ := hm _ α (proper (bip_slope hd)) ha
    obtain ⟨h,hh,_,hc',_⟩ := lift_path (bip_slope hd) p
    exact ⟨h,hh,hc'⟩

variable {x y : State r V} {n : ℕ}

private theorem frozen_extended (hc : G.Connected) (hl : Lifts G)
    (hx : IsProper (join r G) x) (hy : IsProper (join r G) y) :
    Trace G True x y n ↔ FrozenBound G x y n := by
  constructor
  · intro p
    let f := names hx
    obtain ⟨h,k,hh,hk,hp,ha,hb⟩ := joint_lifts hc hl (proper_read f hx rfl)
      (proper_read f hy p.same)
    have q := read_trace f p
    rw [←ha,←hb] at q
    obtain ⟨z,hz⟩ := (distance_iff hc hh hk hp n).mp q
    exact ⟨p.same,f,h,k,z,hh,hk,hp,ha,hb,hz⟩
  · rintro ⟨eq,f,h,k,z,hh,hk,hp,ha,hb,hz⟩
    rw [frozen_iff f hx hy eq, ← ha, ← hb, distance_iff hc hh hk hp]
    exact ⟨z,hz⟩

/-- Exact distance formula for connected bipartite graphs whose
three-colouring graph is connected. -/
theorem bipartite_toll (hc : G.Connected) (hm : Mixing G 3)
    (hx : IsProper (join r G) x) (hy : IsProper (join r G) y) (e : G.Adj u v)
    (hd : ∀ i j, G.Adj i j → d i ≠ d j) (hu : d u = false) :
    ReachableIn (join r G) x y n ↔
      FrozenBound G x y n ∨
      (clique x ≠ clique y ∧ ∃ a b i k, Gate G a ∧ Gate G b ∧
        FrozenBound G x a i ∧ FrozenBound G b y k ∧
        i + toll (weights d r) (place a u v) (place b u v) + k ≤ n) := by
  have edge : ∃ a b, G.Adj a b := ⟨u,v,e⟩
  have hl := (lifts_iff hc hd).mpr hm
  constructor
  · intro p
    by_cases h : clique x = clique y
    · exact .inl ((frozen_extended hc hl hx hy).mp ((fixed_isometric hc edge h).mp p))
    obtain ⟨a,b,i,j,k,ga,gb,l,t,q,rfl⟩ := (reachable_iff_via edge h).mp p
    have hle := (gate_toll hc ga gb e hd hu).mp t.reachable
    exact .inr ⟨h,a,b,i,k,ga,gb,(frozen_extended hc hl hx ga.1).mp l,
      (frozen_extended hc hl gb.1 hy).mp q,by omega⟩
  · rintro (p | ⟨_,a,b,i,k,ga,gb,l,q,h⟩)
    · exact ((frozen_extended hc hl hx hy).mpr p).reachable
    exact Via.reachable ⟨a,b,i,n-i-k,k,ga,gb,(frozen_extended hc hl hx ga.1).mpr l,
      trace_of_reachable ((gate_toll hc ga gb e hd hu).mpr (by omega)),
      (frozen_extended hc hl gb.1 hy).mpr q,by omega⟩

end Cereceda.Height
