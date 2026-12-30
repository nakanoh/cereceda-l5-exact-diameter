module
public import Model

/-!
# Gates for the join

A gate is a proper colouring that uses precisely two colours on the graph
opposite the clique. We keep the middle segment in the actual recolouring
graph. No assertion about its weighted permutation cost is built into the
definition. The argument works whenever the graph contains an edge.
-/

@[expose] public section
namespace Cereceda.Gates

open Finset
variable {V : Type} {r : ℕ} {T : SimpleGraph V}

abbrev State (r : ℕ) (V : Type) := (Fin r ⊕ V) → Fin (r + 3)

def clique (x : State r V) (i : Fin r) := x (.inl i)
def side (x : State r V) (v : V) := x (.inr v)

/-- The two colours are both present, witnessed by an edge. -/
def Gate (T : SimpleGraph V) (x : State r V) : Prop :=
  IsProper (join r T) x ∧ ∃ u v, T.Adj u v ∧
    ∀ w, side x w = side x u ∨ side x w = side x v

def Step (x y : State r V) : Prop :=
  ∀ u v, x u ≠ y u → x v ≠ y v → u = v

variable {x y z : State r V} {m n : ℕ}

theorem Step.side_eq (s : Step x y) (h : clique x ≠ clique y) :
    side x = side y := by
  funext v
  by_contra hv
  apply h
  funext i
  by_contra hi
  cases s (.inl i) (.inr v) hi hv

theorem inj_clique (hx : IsProper (join r T) x) :
    Function.Injective (clique x) := by
  intro i j hij
  by_contra h
  exact hx (.inl i) (.inl j) h hij

def palette (x : State r V) := univ \ univ.image (clique x)

theorem card_palette (hx : IsProper (join r T) x) :
    (palette x).card = 3 := by
  rw [palette, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ (inj_clique hx)]
  simp

theorem side_mem (hx : IsProper (join r T) x) (v : V) :
    side x v ∈ palette x := by
  refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
  rintro h
  obtain ⟨i, _, hi⟩ := mem_image.mp h
  exact hx (.inl i) (.inr v) trivial hi

/-- A clique move consumes a colour initially absent on both sides. -/
theorem spare (hy : IsProper (join r T) y)
    (s : Step x y) (h : clique x ≠ clique y) :
    ∃ a ∈ palette x, ∀ w, a ≠ side x w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine ⟨clique y i, mem_sdiff.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · intro hmem
    obtain ⟨j, _, hj⟩ := mem_image.mp hmem
    by_cases eq : i = j
    · subst j
      exact hi hj
    have hj' : clique x j ≠ clique y j := fun e ↦
      eq (inj_clique hy (hj.symm.trans e))
    exact eq (Sum.inl.inj (s (.inl i) (.inl j) hi hj'))
  · intro w
    rw [s.side_eq h]
    exact hy (.inl i) (.inr w) trivial

/-- Every actual clique change has a gate on each side, with the same tree colours. -/
theorem gates_of_change (he : ∃ a b, T.Adj a b)
    (hx : IsProper (join r T) x) (hy : IsProper (join r T) y)
    (s : Step x y) (h : clique x ≠ clique y) :
    Gate T x ∧ Gate T y ∧ side x = side y := by
  obtain ⟨u, v, huv⟩ := he
  have huv' : side x u ≠ side x v := hx (.inr u) (.inr v) huv
  obtain ⟨a, ha, hspare⟩ := spare hy s h
  have all : ∀ w, side x w = side x u ∨ side x w = side x v := by
    intro w
    by_cases hu : side x w = side x u
    · exact Or.inl hu
    right
    by_contra hv
    have sub : ({a, side x w, side x u, side x v} : Finset _) ⊆ palette x :=
      insert_subset_iff.mpr ⟨ha, insert_subset_iff.mpr ⟨side_mem hx w,
        insert_subset_iff.mpr ⟨side_mem hx u, singleton_subset_iff.mpr (side_mem hx v)⟩⟩⟩
    have le := card_le_card sub
    rw [card_palette hx, card_insert_of_notMem (by simp [hspare]),
      card_insert_of_notMem (by simp [hu, hv]), card_insert_of_notMem (by simp [huv']),
      card_singleton] at le
    omega
  refine ⟨⟨hx, u, v, huv, all⟩, ⟨hy, u, v, huv, ?_⟩, s.side_eq h⟩
  rw [← s.side_eq h]
  exact all

/-- An explicit sequence of proper states with the same padding convention as
the upstream predicate. Setting `fixed` to True forbids all clique changes. -/
inductive Trace (T : SimpleGraph V) (fixed : Prop) (x : State r V) :
    State r V → ℕ → Prop where
  | nil (h : IsProper (join r T) x) : Trace T fixed x x 0
  | snoc {y z : State r V} {n : ℕ} (t : Trace T fixed x y n) (s : Step y z)
      (hz : IsProper (join r T) z) (f : fixed → clique y = clique z) :
      Trace T fixed x z (n + 1)

variable {P : Prop}

theorem Trace.endProper (t : Trace T P x y n) : IsProper (join r T) y := by
  cases t with
  | nil h => exact h
  | snoc _ _ h _ => exact h

theorem Trace.same (t : Trace T True x y n) : clique x = clique y := by
  induction t with
  | nil => rfl
  | snoc _ _ _ f ih => exact ih.trans (f trivial)

theorem Trace.forget (t : Trace T P x y n) : Trace T False x y n := by
  induction t with
  | nil h => exact .nil h
  | snoc _ s h _ ih => exact ih.snoc s h False.elim

theorem Trace.append (t : Trace T P x y m) (u : Trace T P y z n) :
    Trace T P x z (m+n) := by
  induction u with
  | nil => exact t
  | snoc _ s h f ih => exact ih.snoc s h f

theorem Trace.reachable (t : Trace T P x y n) :
    ReachableIn (join r T) x y n := by
  induction t with
  | nil hx => exact ⟨fun _ ↦ x, rfl, rfl, fun _ ↦ hx, fun i ↦ i.elim0⟩
  | @snoc y z n _ s hz _ ih =>
    obtain ⟨f, h0, hn, hf, hs⟩ := ih
    let g : Fin (n+2) → State r V := Fin.snoc (α := fun _ ↦ State r V) f z
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · simpa only [g, Fin.snoc_apply_zero] using h0
    · exact Fin.snoc_last _ _
    · intro i
      cases i using Fin.lastCases with
      | last => simpa only [g, Fin.snoc_last] using hz
      | cast j => simpa only [g, Fin.snoc_castSucc] using hf j
    · intro i
      cases i using Fin.lastCases with
      | last => simpa only [g, Fin.snoc_castSucc, hn, Fin.succ_last, Fin.snoc_last, Step] using s
      | cast j => simpa only [g, Fin.succ_castSucc, Fin.snoc_castSucc] using hs j

theorem trace_of_reachable (h : ReachableIn (join r T) x y n) : Trace T False x y n := by
  induction n generalizing x y with
  | zero =>
    obtain ⟨f, rfl, rfl, hf, _⟩ := h
    exact .nil (hf 0)
  | succ n ih =>
    obtain ⟨f, rfl, rfl, hf, hs⟩ := h
    have pre : ReachableIn (join r T) (f 0) (f (Fin.last n).castSucc) n :=
      ⟨fun i ↦ f i.castSucc, rfl, rfl, fun i ↦ hf _, fun i ↦ hs i.castSucc⟩
    exact (ih pre).snoc (hs (Fin.last n)) (hf _) False.elim

/-- The cost is the sum of the lengths of a frozen prefix, an unrestricted
middle trace between gates, and a frozen suffix. -/
def Via (T : SimpleGraph V) (x y : State r V) (n : ℕ) : Prop :=
  ∃ u v i j k, Gate T u ∧ Gate T v ∧ Trace T True x u i ∧
    Trace T False u v j ∧ Trace T True v y k ∧ i+j+k = n

theorem Via.reachable (h : Via T x y n) : ReachableIn (join r T) x y n := by
  obtain ⟨u, v, i, j, k, _, _, l, a, b, rfl⟩ := h
  exact ((l.forget.append a).append b.forget).reachable

theorem split (he : ∃ a b, T.Adj a b) (t : Trace T False x y n) :
    Trace T True x y n ∨ Via T x y n := by
  induction t with
  | nil hx => exact Or.inl (.nil hx)
  | @snoc y z n t s hz _ ih =>
    by_cases eq : clique y = clique z
    · rcases ih with l | ⟨u, v, i, j, k, hu, hv, l, a, b, rfl⟩
      · exact Or.inl (l.snoc s hz (fun _ ↦ eq))
      · exact Or.inr ⟨u, v, i, j, k+1, hu, hv, l, a, b.snoc s hz (fun _ ↦ eq), rfl⟩
    right
    obtain ⟨hy, gz, _⟩ := gates_of_change he t.endProper hz s eq
    rcases ih with l | ⟨u, v, i, j, k, hu, hv, l, a, b, hlen⟩
    · exact ⟨y, z, n, 1, 0, hy, gz, l, (Trace.nil t.endProper).snoc s hz False.elim, .nil hz, rfl⟩
    · exact ⟨u, z, i, j+k+1, 0, hu, gz, l, (a.append b.forget).snoc s hz False.elim,
        .nil hz, by omega⟩

/-- Two-sided gate reduction at every budget, with no connectivity assumption. -/
theorem reachable_iff_via (he : ∃ a b, T.Adj a b) (h : clique x ≠ clique y) :
    ReachableIn (join r T) x y n ↔ Via T x y n := by
  constructor
  · intro path
    exact (split he (trace_of_reachable path)).resolve_left (fun t ↦ h t.same)
  · exact Via.reachable

/-- A budget is attained and no shorter budget is possible. This avoids a
default numerical value for disconnected endpoints. -/
def Optimal (p : ℕ → Prop) (k : ℕ) := p k ∧ ∀ j, p j → k ≤ j

/-- The distance is the minimum, over gate pairs, of the sum of three
distances. A minimizing pair and minimizing lengths always exist whenever
the whole distance is attained. -/
theorem optimal_iff (he : ∃ a b, T.Adj a b) (h : clique x ≠ clique y) :
    Optimal (ReachableIn (join r T) x y) n ↔
      (∃ u v i j k, Gate T u ∧ Gate T v ∧ Optimal (Trace T True x u) i ∧
        Optimal (Trace T False u v) j ∧ Optimal (Trace T True v y) k ∧ i+j+k = n) ∧
      (∀ l, Via T x y l → n ≤ l) := by
  constructor
  · rintro ⟨path, lb⟩
    have bound : ∀ l, Via T x y l → n ≤ l := fun l v ↦ lb l v.reachable
    refine ⟨?_, bound⟩
    obtain ⟨u, v, i, j, k, hu, hv, l, a, b, len⟩ := (reachable_iff_via he h).mp path
    refine ⟨u, v, i, j, k, hu, hv, ⟨l, ?_⟩, ⟨a, ?_⟩, ⟨b, ?_⟩, len⟩
    · intro i' l'
      have := bound _ ⟨u, v, i', j, k, hu, hv, l', a, b, rfl⟩
      omega
    · intro j' a'
      have := bound _ ⟨u, v, i, j', k, hu, hv, l, a', b, rfl⟩
      omega
    · intro k' b'
      have := bound _ ⟨u, v, i, j, k', hu, hv, l, a, b', rfl⟩
      omega
  · rintro ⟨⟨u, v, i, j, k, hu, hv, l, a, b, len⟩, lb⟩
    exact ⟨Via.reachable ⟨u, v, i, j, k, hu, hv, l.1, a.1, b.1, len⟩,
      fun l path ↦ lb l ((reachable_iff_via he h).mp path)⟩

/-- A chain need only store gate states. Horizontal transitions keep the
clique fixed, vertical transitions change a clique coordinate at unit cost. -/
inductive Chain (T : SimpleGraph V) (x : State r V) : State r V → ℕ → Prop where
  | nil (gx : Gate T x) : Chain T x x 0
  | horizontal {y z : State r V} {i j : ℕ}
      (t : Chain T x y i) (p : Trace T True y z j) (gz : Gate T z) :
      Chain T x z (i+j)
  | vertical {y z : State r V} {i : ℕ}
      (t : Chain T x y i) (s : Step y z) (hc : clique y ≠ clique z) (gz : Gate T z) :
      Chain T x z (i+1)

theorem Chain.trace (h : Chain T x y n) : Trace T False x y n := by
  induction h with
  | nil gx => exact .nil gx.1
  | horizontal _ p _ ih => exact ih.append p.forget
  | vertical _ s _ g ih => exact ih.snoc s g.1 False.elim

theorem Trace.toChain (gx : Gate T x) (t : Trace T False x y n) :
    ∃ z i j, Chain T x z i ∧ Trace T True z y j ∧ i+j = n := by
  induction t with
  | nil h => exact ⟨_, 0, 0, .nil gx, .nil h, rfl⟩
  | @snoc y z n t s hz _ ih =>
    obtain ⟨u, i, j, c, p, len⟩ := ih
    by_cases eq : clique y = clique z
    · exact ⟨_, i, j+1, c, p.snoc s hz (fun _ ↦ eq), by omega⟩
    obtain ⟨a, b, hab, _⟩ := gx.2
    obtain ⟨gy, gz, _⟩ := gates_of_change ⟨a, b, hab⟩ t.endProper hz s eq
    exact ⟨_, i+j+1, 0, (c.horizontal p gy).vertical s eq gz, .nil hz, by omega⟩

/-- The unrestricted middle segment is computed exactly in the gate chain. -/
theorem chain_iff (gx : Gate T x) (gy : Gate T y) :
    Chain T x y n ↔ ReachableIn (join r T) x y n := by
  constructor
  · exact fun c ↦ c.trace.reachable
  · intro p
    obtain ⟨u, i, j, c, q, rfl⟩ := (trace_of_reachable p).toChain gx
    exact c.horizontal q gy

/-- The residual palette has three named colours. Its names are arbitrary. -/
abbrev Names (x : State r V) := ↥(palette x) ≃ Fin 3

noncomputable def names (hx : IsProper (join r T) x) : Names x :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_palette hx])

/-- The default value is unreachable on proper states with the prescribed clique. -/
def read (e : Names x) (y : State r V) (v : V) : Fin 3 :=
  if h : side y v ∈ palette x then e ⟨side y v, h⟩ else 0

def paint (e : Names x) (c : V → Fin 3) : State r V :=
  Sum.elim (clique x) (fun w ↦ (e.symm (c w)).val)

theorem paint_read (e : Names x) (hy : IsProper (join r T) y) (eq : clique x = clique y) :
    paint e (read e y) = y := by
  funext v
  cases v with
  | inl i => exact congrFun eq i
  | inr w =>
    have mem : side y w ∈ palette x := by
      rw [palette, eq]
      exact side_mem hy w
    change (e.symm (read e y w)).val = side y w
    rw [read, dite_eq_left mem, e.symm_apply_apply]

theorem proper_read (e : Names x) (hy : IsProper (join r T) y) (eq : clique x = clique y) :
    IsProper T (read e y) := by
  intro u v huv h
  have hp := hy (.inr u) (.inr v) huv
  rw [← paint_read e hy eq] at hp
  exact hp (congrArg (fun a ↦ (e.symm a).val) h)

theorem proper_paint (e : Names x) (hx : IsProper (join r T) x) {c : V → Fin 3}
    (hc : IsProper T c) : IsProper (join r T) (paint e c) := by
  have disjoint (i : Fin r) (v : V) : clique x i ≠ (e.symm (c v)).val := by
    intro h
    exact (mem_sdiff.mp (e.symm (c v)).property).2 (mem_image.mpr ⟨i, mem_univ _, h⟩)
  intro u v huv
  cases u with
  | inl i =>
    cases v with
    | inl j => exact hx (.inl i) (.inl j) huv
    | inr w => exact disjoint i w
  | inr w =>
    cases v with
    | inl i => exact (disjoint i w).symm
    | inr w' => exact fun h ↦ hc w w' huv (e.symm.injective (Subtype.ext h))

theorem Step.read (e : Names x) (s : Step y z) :
    ∀ u v, Gates.read e y u ≠ Gates.read e z u → Gates.read e y v ≠ Gates.read e z v → u = v := by
  have change (u : V) (h : Gates.read e y u ≠ Gates.read e z u) : side y u ≠ side z u := by
    intro eq
    apply h
    unfold Gates.read
    rw [eq]
  intro u v hu hv
  exact Sum.inr.inj (s (.inr u) (.inr v) (change u hu) (change v hv))

theorem step_paint (e : Names x) {a b : V → Fin 3}
    (s : ∀ u v, a u ≠ b u → a v ≠ b v → u = v) : Step (paint e a) (paint e b) := by
  intro u v hu hv
  cases u with
  | inl i => exact (hu rfl).elim
  | inr u =>
    cases v with
    | inl i => exact (hv rfl).elim
    | inr v =>
      exact congrArg Sum.inr (s u v (fun h ↦ hu (congrArg (fun t ↦ (e.symm t).val) h))
        (fun h ↦ hv (congrArg (fun t ↦ (e.symm t).val) h)))

theorem read_trace (e : Names x) (t : Trace T True x y n) :
    ReachableIn T (read e x) (read e y) n := by
  induction t with
  | nil hx => exact ⟨fun _ ↦ read e x, rfl, rfl, fun _ ↦ proper_read e hx rfl, fun i ↦ i.elim0⟩
  | @snoc y z n t s hz f ih =>
    have hp := proper_read e hz (t.same.trans (f trivial))
    obtain ⟨a, h0, hn, ha, hs⟩ := ih
    let g : Fin (n+2) → V → Fin 3 := Fin.snoc (α := fun _ ↦ V → Fin 3) a (read e z)
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · simpa only [g, Fin.snoc_apply_zero] using h0
    · exact Fin.snoc_last _ _
    · intro i
      cases i using Fin.lastCases with
      | last => simpa only [g, Fin.snoc_last] using hp
      | cast j => simpa only [g, Fin.snoc_castSucc] using ha j
    · intro i
      cases i using Fin.lastCases with
      | last =>
        simpa only [g, Fin.snoc_castSucc, hn, Fin.succ_last, Fin.snoc_last] using s.read e
      | cast j => simpa only [g, Fin.succ_castSucc, Fin.snoc_castSucc] using hs j

theorem paint_trace (e : Names x) (hx : IsProper (join r T) x) {a b : V → Fin 3}
    (h : ReachableIn T a b n) : Trace T True (paint e a) (paint e b) n := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨f, rfl, rfl, hf, _⟩ := h
    exact .nil (proper_paint e hx (hf 0))
  | succ n ih =>
    obtain ⟨f, rfl, rfl, hf, hs⟩ := h
    have pre : ReachableIn T (f 0) (f (Fin.last n).castSucc) n :=
      ⟨fun i ↦ f i.castSucc, rfl, rfl, fun i ↦ hf _, fun i ↦ hs i.castSucc⟩
    exact (ih pre).snoc (step_paint e (hs (Fin.last n))) (proper_paint e hx (hf _)) (fun _ ↦ rfl)

/-- A segment with a fixed clique is exactly an ordinary three-colour segment,
for any bijective naming of the residual colours. -/
theorem frozen_iff (e : Names x) (hx : IsProper (join r T) x) (hy : IsProper (join r T) y)
    (eq : clique x = clique y) :
    Trace T True x y n ↔ ReachableIn T (read e x) (read e y) n := by
  refine ⟨read_trace e, fun t ↦ ?_⟩
  have p := paint_trace e hx t
  rwa [paint_read e hx rfl, paint_read e hy eq] at p

def gateCost [Fintype V] (x y : State r V) (u v : V) : ℕ :=
  let a := (univ.filter fun w ↦ side x w = side x u).card
  let b := (univ.filter fun w ↦ ¬ side x w = side x u).card
  (if side x u = side y u then 0 else a) + (if side x v = side y v then 0 else b) +
    (if side x u = side y v ∧ side x v = side y u then min a b else 0)

/-- A chain with numerical weights at fixed clique and cost one per clique move.
A transition can spend extra budget by waiting. -/
inductive Weighted (T : SimpleGraph V) (w : State r V → State r V → ℕ)
    (x : State r V) : State r V → ℕ → Prop where
  | nil (gx : Gate T x) : Weighted T w x x 0
  | horizontal {y z : State r V} {i j : ℕ}
      (t : Weighted T w x y i) (eq : clique y = clique z) (cost : w y z ≤ j)
      (gz : Gate T z) : Weighted T w x z (i+j)
  | vertical {y z : State r V} {i : ℕ}
      (t : Weighted T w x y i) (s : Step y z) (hc : clique y ≠ clique z) (gz : Gate T z) :
      Weighted T w x z (i+1)

theorem Chain.gate (h : Chain T x y n) : Gate T y := by
  cases h with
  | nil g | horizontal _ _ g | vertical _ _ _ g => exact g

theorem weighted_iff (w : State r V → State r V → ℕ)
    (cost : ∀ {u v : State r V} {k}, Gate T u → Gate T v → clique u = clique v →
      (Trace T True u v k ↔ w u v ≤ k)) (gx : Gate T x) (gy : Gate T y) :
    Weighted T w x y n ↔ ReachableIn (join r T) x y n := by
  rw [← chain_iff gx gy]
  clear gx gy
  constructor
  · intro p
    induction p with
    | nil g => exact .nil g
    | horizontal _ eq c g ih => exact ih.horizontal ((cost ih.gate g eq).mpr c) g
    | vertical _ s h g ih => exact ih.vertical s h g
  · intro p
    induction p with
    | nil g => exact .nil g
    | horizontal t q g ih => exact ih.horizontal q.same ((cost t.gate g q.same).mp q) g
    | vertical _ s h g ih => exact ih.vertical s h g

end Cereceda.Gates
