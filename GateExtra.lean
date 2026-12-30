module
public import Gates

/-!
# Weighted exchanges with a spare colour

Omit the empty position from the position set. A move at a position replaces
its colour by a colour absent from all occupied positions. The cost of the
move is the weight of the position. For an injection, a nonempty closed
subset of the displaced positions is a union of nontrivial permutation cycles.
Thus choosing a set hitting every such subset is a formulation of choosing
at least one surcharge position in each cycle, without numbering the cycles.

The proof uses a descending measure on the number of displaced positions
plus the number of remaining surcharges. No enumeration is involved.
-/

@[expose] public section
namespace Cereceda.Exchange

open Finset Function
variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C]
variable {x y z : I → C} {i : I} {c : C} {w : I → ℕ} {A S : Finset I} {n : ℕ}

def moved (x y : I → C) := univ.filter fun i ↦ x i ≠ y i

omit [DecidableEq I] in
@[simp] theorem mem_moved : i ∈ moved x y ↔ x i ≠ y i := by simp [moved]

def Closed (x y : I → C) (S : Finset I) : Prop :=
  S.Nonempty ∧ S ⊆ moved x y ∧ S.image x = S.image y

def Hits (x y : I → C) (A : Finset I) : Prop :=
  ∀ S, Closed x y S → ∃ i ∈ S, i ∈ A

def Fits (w : I → ℕ) (x y : I → C) (n : ℕ) : Prop :=
  ∃ A, Hits x y A ∧ (∑ i ∈ moved x y, w i) + (∑ i ∈ A, w i) ≤ n

/-- A move chooses an absent colour. The slack at the terminal state allows
a description by upper bounds, even if there is a position of weight zero. -/
inductive Play (w : I → ℕ) : (I → C) → (I → C) → ℕ → Prop where
  | stop (x : I → C) (n : ℕ) : Play w x x n
  | move {x y : I → C} {i : I} {c : C} {n : ℕ}
      (free : ∀ j, x j ≠ c) (p : Play w (update x i c) y n) :
      Play w x y (w i+n)

omit [DecidableEq I] in
theorem Closed.transfer (h : Closed x y S) (eq : ∀ j ∈ S, z j = x j) :
    Closed z y S := by
  refine ⟨h.1, ?_, (image_congr eq).trans h.2.2⟩
  intro j hj
  rw [mem_moved, eq j hj]
  exact mem_moved.mp (h.2.1 hj)

omit [DecidableEq I] in
theorem Closed.next (h : Closed x y S) (hi : i ∈ S) : ∃ j ∈ S, x j = y i := by
  have : y i ∈ S.image y := mem_image_of_mem y hi
  rw [← h.2.2] at this
  exact mem_image.mp this

omit [DecidableEq I] in
theorem Closed.prev (h : Closed x y S) (hi : i ∈ S) : ∃ j ∈ S, y j = x i := by
  have : x i ∈ S.image x := mem_image_of_mem x hi
  rw [h.2.2] at this
  exact mem_image.mp this

theorem not_moved_update (x y : I → C) (i : I) :
    moved (update x i (y i)) y = (moved x y).erase i := by
  ext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

theorem still_moved (h : c ≠ y i) : moved x y ⊆ moved (update x i c) y := by
  intro j hj
  by_cases eq : j = i
  · subst j
    simpa using h
  · simpa [eq] using hj

theorem Play.fits (p : Play w x y n) : Fits w x y n := by
  induction p with
  | stop x n =>
    refine ⟨∅, ?_, by simp [moved]⟩
    rintro S ⟨⟨j, hj⟩, sub, _⟩
    exact (mem_moved.mp (sub hj) rfl).elim
  | @move x y i c n free _ ih =>
    obtain ⟨A, hits, cost⟩ := ih
    have keep (S : Finset I) (hS : Closed x y S) (hne : i ∉ S) :
        ∃ j ∈ S, j ∈ A := by
      apply hits
      exact hS.transfer fun j hj ↦ update_of_ne (fun e : j = i ↦ hne (e ▸ hj)) _ _
    by_cases ht : c = y i
    · subst c
      refine ⟨A, ?_, ?_⟩
      · intro S hS
        apply keep S hS
        intro hi
        obtain ⟨j, _, hj⟩ := hS.next hi
        exact free j hj
      · rw [not_moved_update] at cost
        have he := add_sum_erase (moved x y) w (mem_moved.mpr (free i))
        omega
    · refine ⟨insert i A, ?_, ?_⟩
      · intro S hS
        by_cases hi : i ∈ S
        · exact ⟨i, hi, mem_insert_self _ _⟩
        obtain ⟨j, hj, hj'⟩ := keep S hS hi
        exact ⟨j, hj, mem_insert_of_mem hj'⟩
      · have le := sum_le_sum_of_subset (f := w) (still_moved (x := x) ht)
        by_cases hi : i ∈ A
        · rw [insert_eq_of_mem hi]
          omega
        · rw [sum_insert hi]
          omega

omit [DecidableEq I] in
theorem closed_of_occupied (hx : Injective x) (hy : Injective y) (hne : x ≠ y)
    (occupied : ∀ i, ∃ j, x j = y i) : Closed x y (moved x y) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  refine ⟨⟨k, mem_moved.mpr hk⟩, Subset.rfl, ?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj⟩ := occupied i
    refine mem_image.mpr ⟨j, mem_moved.mpr ?_, hj⟩
    intro hfix
    have := hy (hfix.symm.trans hj)
    subst j
    exact mem_moved.mp hi hj
  · rw [card_image_of_injective _ hx, card_image_of_injective _ hy]

omit [Fintype I] [DecidableEq C] in
theorem update_inj (hx : Injective x) (free : ∀ j, x j ≠ c) :
    Injective (update x i c) := by
  intro a b hab
  by_cases ha : a = i
  · subst a
    by_contra hb
    rw [update_self, update_of_ne (Ne.symm hb)] at hab
    exact free b hab.symm
  by_cases hb : b = i
  · subst b
    rw [update_self, update_of_ne ha] at hab
    exact (free a hab).elim
  rw [update_of_ne ha, update_of_ne hb] at hab
  exact hx hab

theorem shrink (hi : i ∈ moved x y) : moved (update x i c) y ⊆ moved x y := by
  intro j hj
  by_cases eq : j = i
  · exact eq.symm ▸ hi
  simpa [eq] using hj

theorem Hits.fix (h : Hits x y A) (i : I) : Hits (update x i (y i)) y A := by
  intro S hS
  have hne : i ∉ S := by
    intro hi
    exact mem_moved.mp (hS.2.1 hi) (update_self ..)
  apply h
  exact hS.transfer fun j hj ↦ (update_of_ne (fun e : j = i ↦ hne (e ▸ hj)) _ _).symm

theorem Hits.breakCycle (h : Hits x y A) (free : ∀ j, y j ≠ c) (i : I) :
    Hits (update x i c) y (A.erase i) := by
  intro S hS
  have hne : i ∉ S := by
    intro hi
    obtain ⟨j, _, hj⟩ := hS.prev hi
    exact free j (hj.trans (update_self ..))
  obtain ⟨k, hk, hk'⟩ := h S (hS.transfer fun j hj ↦
    (update_of_ne (fun e : j = i ↦ hne (e ▸ hj)) _ _).symm)
  exact ⟨k, hk, mem_erase.mpr ⟨fun e ↦ hne (e ▸ hk), hk'⟩⟩

variable [Fintype C]

omit [DecidableEq I] in
theorem exists_free (more : Fintype.card I < Fintype.card C) (x : I → C) :
    ∃ c, ∀ j, x j ≠ c := by
  have h : (univ.image x).card < (univ : Finset C).card :=
    lt_of_le_of_lt card_image_le (by simpa using more)
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨c, fun j hj ↦ hc (mem_image.mpr ⟨j, mem_univ _, hj⟩)⟩

theorem construct {x y : I → C} {w : I → ℕ} {A : Finset I} {n : ℕ}
    (more : Fintype.card I < Fintype.card C) (hx : Injective x)
    (hy : Injective y) (hits : Hits x y A)
    (bound : (∑ i ∈ moved x y, w i) + (∑ i ∈ A, w i) ≤ n) :
    Play w x y n := by
  by_cases same : x = y
  · subst x
    exact .stop _ _
  by_cases full : ∀ i, ∃ j, x j = y i
  · obtain ⟨i, hi, paid⟩ := hits _ (closed_of_occupied hx hy same full)
    obtain ⟨c, free⟩ := exists_free more x
    have free' (j : I) : y j ≠ c := by
      obtain ⟨k, hk⟩ := full j
      exact hk ▸ free k
    have sub := shrink (c := c) hi
    have cost := sum_le_sum_of_subset (f := w) sub
    have hsum := add_sum_erase A w paid
    have enough : w i ≤ n := by omega
    have next := construct (w := w) (n := n-w i) more (update_inj hx free)
      hy (hits.breakCycle free' i) (by omega)
    exact Nat.add_sub_of_le enough ▸ Play.move free next
  · obtain ⟨i, hi⟩ := not_forall.mp full
    have free (j : I) : x j ≠ y i := fun h ↦ hi ⟨j, h⟩
    have mem := mem_moved.mpr (free i)
    have hsum := add_sum_erase (moved x y) w mem
    have enough : w i ≤ n := by omega
    have next := construct (w := w) (n := n-w i) more (update_inj hx free)
      hy (hits.fix i) (by rw [not_moved_update]; omega)
    exact Nat.add_sub_of_le enough ▸ Play.move free next
termination_by (moved x y).card + A.card
decreasing_by
  · have := card_le_card sub
    have := card_pos.mpr (show A.Nonempty from ⟨i, paid⟩)
    rw [card_erase_of_mem paid]
    omega
  · have := card_pos.mpr (show (moved x y).Nonempty from ⟨i, mem⟩)
    rw [not_moved_update, card_erase_of_mem mem]
    omega

/-- Exact budget for arbitrary finite injections, including several spare colours. -/
theorem play_iff (more : Fintype.card I < Fintype.card C) (hx : Injective x)
    (hy : Injective y) : Play w x y n ↔ Fits w x y n := by
  refine ⟨Play.fits, ?_⟩
  rintro ⟨A, hits, cost⟩
  exact construct more hx hy hits cost

end Cereceda.Exchange

namespace Cereceda.Exchange
open Finset Function

variable {I C : Type} [DecidableEq I] {x y z : I → C} {w : I → ℕ} {m n : ℕ}

theorem Play.weaken (p : Play w x y m) (k : ℕ) : Play w x y (m+k) := by
  induction p with
  | stop => exact .stop _ _
  | move free _ ih => rw [Nat.add_assoc]; exact .move free ih

theorem Play.append (p : Play w x y m) (q : Play w y z n) : Play w x z (m+n) := by
  induction p with
  | stop x m => rw [Nat.add_comm]; exact q.weaken m
  | move free _ ih => rw [Nat.add_assoc]; exact .move free (ih q)

theorem one_slot (hy : Injective y) {i : I} (ne : x i ≠ y i)
    (eq : ∀ j, j ≠ i → x j = y j) : Play w x y (w i) := by
  have h : update x i (y i) = y := by
    funext j
    by_cases e : j = i
    · subst j; simp
    rw [update_of_ne e]
    exact eq j e
  have free (j : I) : x j ≠ y i := by
    by_cases e : j = i
    · subst j; exact ne
    rw [eq j e]
    exact hy.ne e
  have := Play.move (w := w) (i := i) free (show Play w (update x i (y i)) y 0 from
    by rw [h]; exact .stop _ 0)
  exact this

variable [Fintype I] [Fintype C] [DecidableEq C]

theorem two_slots (more : Fintype.card I < Fintype.card C) (hx : Injective x) (hy : Injective y)
    {a b : I} (ne : a ≠ b) (eq : ∀ j, j ≠ a → j ≠ b → x j = y j)
    (cost : (if x a = y a then 0 else w a) + (if x b = y b then 0 else w b) +
      (if x a = y b ∧ x b = y a then min (w a) (w b) else 0) ≤ n) : Play w x y n := by
  apply (play_iff more hx hy).mpr
  have pair {j : I} (hj : j ∈ moved x y) : j = a ∨ j = b := by
    by_cases ha : j = a
    · exact .inl ha
    right
    by_contra hb
    exact mem_moved.mp hj (eq j ha hb)
  have base : (∑ i ∈ moved x y, w i) =
      (if x a = y a then 0 else w a) + (if x b = y b then 0 else w b) := by
    have e : moved x y = ({a,b} : Finset I).filter (fun i ↦ x i ≠ y i) := by
      ext j
      simp only [mem_filter, mem_insert, mem_singleton]
      exact ⟨fun h ↦ ⟨pair h, mem_moved.mp h⟩, fun h ↦ mem_moved.mpr h.2⟩
    rw [e, sum_filter, sum_pair ne]
    simp
  have trap (S : Finset I) (h : Closed x y S) :
      a ∈ S ∧ b ∈ S ∧ x a = y b ∧ x b = y a := by
    have other (j : I) (hj : j ∈ S) : ∃ k ∈ S, k ≠ j ∧ x k = y j := by
      obtain ⟨k, hk, hk'⟩ := h.next hj
      exact ⟨k, hk, fun e ↦ mem_moved.mp (h.2.1 hj) (e ▸ hk'), hk'⟩
    have ha : a ∈ S := by
      obtain ⟨j, hj⟩ := h.1
      rcases pair (h.2.1 hj) with rfl | rfl
      · exact hj
      obtain ⟨k, hk, hne, _⟩ := other _ hj
      exact (Or.resolve_right (pair (h.2.1 hk)) hne) ▸ hk
    obtain ⟨j, hj, hja, hj'⟩ := other _ ha
    have ej := (pair (h.2.1 hj)).resolve_left hja
    subst j
    obtain ⟨k, hk, hkb, hk'⟩ := other _ hj
    have ek := (pair (h.2.1 hk)).resolve_right hkb
    subst k
    exact ⟨ha, hj, hk', hj'⟩
  rw [← base] at cost
  split at cost
  · by_cases hw : w a ≤ w b
    · refine ⟨{a}, fun S h ↦ ⟨a, (trap S h).1, mem_singleton_self _⟩, ?_⟩
      simpa [min_eq_left hw] using cost
    · refine ⟨{b}, fun S h ↦ ⟨b, (trap S h).2.1, mem_singleton_self _⟩, ?_⟩
      simpa [min_eq_right (le_of_not_ge hw)] using cost
  · next h =>
      exact ⟨∅, fun S hS ↦ (h (trap S hS).2.2).elim, by simpa using cost⟩

end Cereceda.Exchange

namespace Cereceda.Gates
open Finset Function
variable {V : Type} {r : ℕ} {T : SimpleGraph V} {x y : State r V} {d : V → Bool}
variable {u v : V}

abbrev Slots (r : ℕ) := (Fin r ⊕ Bool) → Fin (r+3)

def place (x : State r V) (u v : V) : Slots r :=
  Sum.elim (clique x) (fun b ↦ side x (if b then v else u))

def weights [Fintype V] (d : V → Bool) (r : ℕ) : (Fin r ⊕ Bool) → ℕ :=
  Sum.elim (fun _ ↦ 1) (fun b ↦ (univ.filter fun w ↦ d w = b).card)

def Match (d : V → Bool) (u v : V) (x : State r V) :=
  ∀ w, side x w = side x (if d w then v else u)

theorem place_inj (gx : Gate T x) (e : T.Adj u v) : Injective (place x u v) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (inj_clique gx.1 h)
  · exact (gx.1 (.inl a) (.inr (if b then v else u)) trivial h).elim
  · exact (gx.1 (.inr (if a then v else u)) (.inl b) trivial h).elim
  · cases a <;> cases b
    · rfl
    · exact (gx.1 (.inr u) (.inr v) e h).elim
    · exact (gx.1 (.inr v) (.inr u) e.symm h).elim
    · rfl

theorem aligned (hc : T.Connected) (gx : Gate T x) (e : T.Adj u v)
    (hd : ∀ a b, T.Adj a b → d a ≠ d b) (hu : d u = false) : Match d u v x := by
  have huv : side x u ≠ side x v := gx.1 (.inr u) (.inr v) e
  have cover (w : V) : side x w = side x u ∨ side x w = side x v := by
    obtain ⟨a, b, _, all⟩ := gx.2
    grind
  have aux {i j : V} (p : T.Walk i j) :
      side x j = side x (if d j then v else u) → side x i = side x (if d i then v else u) := by
    induction p with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro h
      have h₁ := ih h
      have h₂ := hd a b hab
      have h₃ : side x a ≠ side x b := gx.1 (.inr a) (.inr b) hab
      have := cover a
      cases ha : d a <;> cases hb : d b <;> simp [ha, hb] at h₁ h₂ ⊢ <;> grind
  intro w
  obtain ⟨p⟩ := hc.preconnected w u
  exact aux p (by simp [hu])

def realize (d : V → Bool) (p : Slots r) : State r V :=
  Sum.elim (fun i ↦ p (.inl i)) (fun w ↦ p (.inr (d w)))

theorem realize_place (h : Match d u v x) : realize d (place x u v) = x := by
  funext i
  cases i with
  | inl i => rfl
  | inr w => exact (h w).symm

theorem realize_gate {p : Slots r} (hp : Injective p) (e : T.Adj u v)
    (hd : ∀ a b, T.Adj a b → d a ≠ d b) (hu : d u = false) (hv : d v = true) :
    Gate T (realize d p) := by
  constructor
  · rintro (a|a) (b|b) h
    · exact hp.ne (show Sum.inl a ≠ Sum.inl b from fun eq ↦ (show a ≠ b from h) (Sum.inl.inj eq))
    · exact hp.ne (show Sum.inl a ≠ Sum.inr (d b) from by simp)
    · exact hp.ne (show Sum.inr (d a) ≠ Sum.inl b from by simp)
    · exact hp.ne (show Sum.inr (d a) ≠ Sum.inr (d b) from fun eq ↦ hd a b h (Sum.inr.inj eq))
  · refine ⟨u,v,e,fun w ↦ ?_⟩
    simp only [side, realize, Sum.elim_inr, hu, hv]
    cases d w <;> simp

variable [Fintype V]

theorem gateCost_eq (h : Match d u v x) (hne : side x u ≠ side x v) :
    gateCost x y u v =
    (if side x u = side y u then 0 else weights d r (.inr false)) +
    (if side x v = side y v then 0 else weights d r (.inr true)) +
    (if side x u = side y v ∧ side x v = side y u then
      min (weights d r (.inr false)) (weights d r (.inr true)) else 0) := by
  have h₁ : (univ.filter fun w ↦ side x w = side x u) =
      (univ.filter fun w ↦ d w = false) := by
    apply filter_congr
    intro w _
    rw [h w]
    cases d w <;> simp [hne.symm]
  have h₂ : (univ.filter fun w ↦ ¬side x w = side x u) =
      (univ.filter fun w ↦ d w = true) := by
    apply filter_congr
    intro w _
    rw [h w]
    cases d w <;> simp [hne.symm]
  simp [gateCost, weights, h₁,h₂]

omit [Fintype V] in
theorem Weighted.append {m n : ℕ} {w : State r V → State r V → ℕ} {z : State r V}
    (a : Weighted T w x y m) (b : Weighted T w y z n) : Weighted T w x z (m+n) := by
  induction b with
  | nil => exact a
  | horizontal _ eq c g ih => rw [← Nat.add_assoc]; exact ih.horizontal eq c g
  | vertical _ s h g ih => exact ih.vertical s h g

omit [Fintype V] in
theorem realize_match (hu : d u = false) (hv : d v = true) (p : Slots r) :
    Match d u v (realize d p) := by
  intro w
  simp only [side, realize, Sum.elim_inr]
  cases d w <;> simp [hu,hv]

omit [Fintype V] in
theorem realize_step (p : Slots r) (i : Fin r) (c : Fin (r+3)) :
    Step (realize d p) (realize d (update p (.inl i) c)) := by
  have one (w : Fin r ⊕ V) (h : realize d p w ≠ realize d (update p (.inl i) c) w) :
      w = .inl i := by
    cases w with
    | inl j =>
      by_cases hji : j = i
      · exact congrArg Sum.inl hji
      simp [realize,hji] at h
    | inr w => simp [realize] at h
  exact fun a b ha hb ↦ (one a ha).trans (one b hb).symm

theorem play_realize {p q : Slots r} {n : ℕ} (e : T.Adj u v)
    (hd : ∀ a b, T.Adj a b → d a ≠ d b) (hu : d u = false) (hv : d v = true)
    (game : Exchange.Play (weights d r) p q n) (hp : Injective p) :
    Weighted T (fun a b ↦ gateCost a b u v) (realize d p) (realize d q) n := by
  induction game with
  | stop p n =>
    have g := realize_gate hp e hd hu hv
    have h : side (realize d p) u ≠ side (realize d p) v := g.1 (.inr u) (.inr v) e
    have base : Weighted T (fun a b ↦ gateCost a b u v) (realize d p) (realize d p) 0 :=
      .nil g
    have cost : gateCost (realize d p) (realize d p) u v ≤ n := by simp [gateCost, h]
    simpa only [zero_add] using base.horizontal rfl cost g
  | @move p q i c n free _ ih =>
    have g := realize_gate hp e hd hu hv
    have h : side (realize d p) u ≠ side (realize d p) v := g.1 (.inr u) (.inr v) e
    have hn : p (.inr false) ≠ p (.inr true) := hp.ne (by simp)
    have gp := realize_gate (Exchange.update_inj (i := i) hp free) e hd hu hv
    have base : Weighted T (fun a b ↦ gateCost a b u v) (realize d p) (realize d p) 0 :=
      .nil g
    refine Weighted.append ?_ (ih (Exchange.update_inj hp free))
    cases i with
    | inl i =>
      refine base.vertical (realize_step p i c) ?_ gp
      intro eq
      have eq' : p (.inl i) = update p (.inl i) c (.inl i) := congrFun eq i
      exact free _ (eq'.trans (update_self ..))
    | inr i =>
      have fix : clique (realize d p) = clique (realize d (update p (.inr i) c)) := by
        funext j
        simp [clique, realize]
      have cost : gateCost (realize d p) (realize d (update p (.inr i) c)) u v ≤
          weights d r (.inr i) := by
        rw [gateCost_eq (realize_match hu hv p) h]
        cases i <;> simp [side, realize, hu, hv, hn, hn.symm, free]
      simpa only [zero_add] using base.horizontal fix cost gp

theorem play_weighted {n : ℕ} (hc : T.Connected) (gx : Gate T x) (gy : Gate T y)
    (e : T.Adj u v) (hd : ∀ a b, T.Adj a b → d a ≠ d b) (hu : d u = false)
    (p : Exchange.Play (weights d r) (place x u v) (place y u v) n) :
    Weighted T (fun a b ↦ gateCost a b u v) x y n := by
  have hv : d v = true := by
    have h := hd u v e
    cases he : d v <;> simp [hu,he] at h ⊢
  have h := play_realize e hd hu hv p (place_inj gx e)
  rwa [realize_place (aligned hc gx e hd hu), realize_place (aligned hc gy e hd hu)] at h

end Cereceda.Gates

namespace Cereceda.Exchange
open Finset Function
variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C]
variable {x y : I → C} {w : I → ℕ} {S R : Finset I} {n : ℕ}

/-- Minimal nonempty invariant sets of displaced positions. A cycle
containing a spare colour cannot occur here, since spares are not slots. -/
noncomputable def cycles (x y : I → C) : Finset (Finset I) := by
  classical
  exact univ.filter fun S ↦ Closed x y S ∧ ∀ R, R ⊆ S → Closed x y R → R = S

theorem mem_cycles : S ∈ cycles x y ↔
    Closed x y S ∧ ∀ R, R ⊆ S → Closed x y R → R = S := by
  classical
  simp only [cycles, mem_filter, mem_univ, true_and]

theorem Closed.contains_cycle (h : Closed x y S) : ∃ R ∈ cycles x y, R ⊆ S := by
  classical
  let c := univ.filter fun R ↦ R ⊆ S ∧ Closed x y R
  have hc : S ∈ c := mem_filter.mpr ⟨mem_univ _, Subset.rfl, h⟩
  obtain ⟨R, hr, hmin⟩ := exists_min_image c card ⟨S, hc⟩
  obtain ⟨hs, ht⟩ := (mem_filter.mp hr).2
  refine ⟨R, mem_cycles.mpr ⟨ht, ?_⟩, hs⟩
  intro Q hq hQ
  exact eq_of_subset_of_card_le hq
    (hmin Q (mem_filter.mpr ⟨mem_univ _, hq.trans hs, hQ⟩))

theorem cycle_unique (hx : Injective x) (hy : Injective y)
    (hs : S ∈ cycles x y) (hr : R ∈ cycles x y) {i : I} (hi : i ∈ S) (hj : i ∈ R) :
    S = R := by
  obtain ⟨es, ms⟩ := mem_cycles.mp hs
  obtain ⟨er, mr⟩ := mem_cycles.mp hr
  have ec : Closed x y (S ∩ R) := by
    refine ⟨⟨i, mem_inter.mpr ⟨hi,hj⟩⟩, (inter_subset_left).trans es.2.1, ?_⟩
    rw [image_inter _ _ hx, image_inter _ _ hy, es.2.2, er.2.2]
  exact (ms _ inter_subset_left ec).symm.trans (mr _ inter_subset_right ec)

noncomputable def cheapest (w : I → ℕ) (s : ↥(cycles x y)) :=
  (s.val.image w).min' ((mem_cycles.mp s.property).1.1.image w)

/-- The sum of weights of the displaced positions, plus the minimum
weight on each nontrivial cycle not containing a spare. -/
noncomputable def toll (w : I → ℕ) (x y : I → C) :=
  (∑ i ∈ moved x y, w i) + ∑ s ∈ (cycles x y).attach, cheapest w s

theorem distinct_reps (hx : Injective x) (hy : Injective y)
    (f : ↥(cycles x y) → I) (hf : ∀ s, f s ∈ s.val) : Injective f := by
  intro a b e
  exact Subtype.ext (cycle_unique hx hy a.property b.property (hf a) (e.symm ▸ hf b))

theorem fits_iff (hx : Injective x) (hy : Injective y) :
    Fits w x y n ↔ toll w x y ≤ n := by
  classical
  unfold toll
  constructor
  · rintro ⟨A, hits, cost⟩
    choose f hf ha using fun s : ↥(cycles x y) ↦ hits s.val (mem_cycles.mp s.property).1
    have sub : (cycles x y).attach.image f ⊆ A := image_subset_iff.mpr fun s _ ↦ ha s
    apply le_trans _ cost
    apply Nat.add_le_add_left
    apply le_trans _ (sum_le_sum_of_subset (f := w) sub)
    rw [sum_image (distinct_reps hx hy f hf).injOn]
    exact sum_le_sum fun s _ ↦ min'_le _ _ (mem_image_of_mem w (hf s))
  · intro cost
    have get (s : ↥(cycles x y)) : ∃ i ∈ s.val, w i = cheapest w s :=
      mem_image.mp (min'_mem _ _)
    choose f hf hw using get
    refine ⟨(cycles x y).attach.image f, ?_, ?_⟩
    · intro S hS
      obtain ⟨R, hr, hs⟩ := hS.contains_cycle
      let s : ↥(cycles x y) := ⟨R,hr⟩
      exact ⟨f s, hs (hf s), mem_image_of_mem f (mem_attach _ s)⟩
    · rw [sum_image (distinct_reps hx hy f hf).injOn]
      simpa only [hw] using cost

theorem exact_toll [Fintype C] (more : Fintype.card I < Fintype.card C)
    (hx : Injective x) (hy : Injective y) :
    Play w x y n ↔ toll w x y ≤ n :=
  (play_iff more hx hy).trans (fits_iff hx hy)

end Cereceda.Exchange
