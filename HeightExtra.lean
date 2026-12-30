module
public import Height
public import Gates
public import GateExtra
public import Profiles
@[expose] public section
namespace Cereceda.Height
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} {r : ℕ}
variable [Fintype V]

open Gates
variable {x y : State r V} {m n : ℕ}

/-- Exact cost of a segment with fixed clique. -/
theorem frozen_distance (ht : G.IsTree) (e : Names x)
    (hx : IsProper (join r G) x) (hy : IsProper (join r G) y) (eq : clique x = clique y) :
    ∃ h k : V → ℤ, Slope G h ∧ Slope G k ∧ Parity h k ∧
      tone h = read e x ∧ tone k = read e y ∧
      ∀ m, Trace G True x y m ↔ ∃ z : ℤ, cost h (fun v ↦ k v + 6*z) ≤ 2*m := by
  obtain ⟨h,k,hh,hk,hp,ha,hb,hd⟩ := tree_distance ht (proper_read e hx rfl)
    (proper_read e hy eq)
  exact ⟨h,k,hh,hk,hp,ha,hb,fun m ↦ (frozen_iff e hx hy eq).trans (hd m)⟩

private def two {A : Type} (P : V → Prop) [DecidablePred P] (a b : A) : V → A :=
  fun w ↦ if P w then a else b

private def weight (a b : ℕ) (i j : ℤ) : ℕ := a * i.natAbs + b * j.natAbs

private lemma weight_le {a b l r : ℕ} {i j : ℤ}
    (h : l ≤ i.natAbs) (k : r ≤ j.natAbs) : a*l + b*r ≤ weight a b i j :=
  Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ k)

/-- The six endpoint pairs after normalizing the initial pair to 01.
Each row quantifies over all integer translations. -/
private lemma six_rows (a b m : ℕ) :
    ((∃ z : ℤ, weight a b (0 - (0 + 6*z)) (1 - (1 + 6*z)) ≤ 2*m) ↔ 0 ≤ m) ∧
    ((∃ z : ℤ, weight a b (0 - (0 + 6*z)) (1 - (-1 + 6*z)) ≤ 2*m) ↔ b ≤ m) ∧
    ((∃ z : ℤ, weight a b (0 - (2 + 6*z)) (1 - (1 + 6*z)) ≤ 2*m) ↔ a ≤ m) ∧
    ((∃ z : ℤ, weight a b (0 - (2 + 6*z)) (1 - (3 + 6*z)) ≤ 2*m) ↔ a+b ≤ m) ∧
    ((∃ z : ℤ, weight a b (0 - (-2 + 6*z)) (1 - (-1 + 6*z)) ≤ 2*m) ↔ a+b ≤ m) ∧
    ((∃ z : ℤ, weight a b (0 - (-2 + 6*z)) (1 - (-3 + 6*z)) ≤ 2*m) ↔ a+b+min a b ≤ m) := by
  refine ⟨⟨fun _ ↦ Nat.zero_le _, fun _ ↦ ⟨0, by simp [weight]⟩⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz⟩
    have := le_trans (weight_le (l:=0) (r:=2) (Nat.zero_le _) (by omega)) hz
    omega
  · intro h
    exact ⟨0, by change a*0 + b*2 ≤ 2*m; omega⟩
  · rintro ⟨z, hz⟩
    have := le_trans (weight_le (l:=2) (r:=0) (by omega) (Nat.zero_le _)) hz
    omega
  · intro h
    exact ⟨0, by change a*2 + b*0 ≤ 2*m; omega⟩
  · rintro ⟨z, hz⟩
    have := le_trans (weight_le (l:=2) (r:=2) (by omega) (by omega)) hz
    omega
  · intro h
    exact ⟨0, by change a*2 + b*2 ≤ 2*m; omega⟩
  · rintro ⟨z, hz⟩
    have := le_trans (weight_le (l:=2) (r:=2) (by omega) (by omega)) hz
    omega
  · intro h
    exact ⟨0, by change a*2 + b*2 ≤ 2*m; omega⟩
  · rintro ⟨z, hz⟩
    by_cases h : z ≤ 0
    · have := le_trans (weight_le (l:=2) (r:=4) (by omega) (by omega)) hz
      omega
    · have := le_trans (weight_le (l:=4) (r:=2) (by omega) (by omega)) hz
      omega
  · intro h
    by_cases h' : a ≤ b
    · exact ⟨1, by change a*4 + b*2 ≤ 2*m; omega⟩
    · exact ⟨0, by change a*2 + b*4 ≤ 2*m; omega⟩

variable {P : V → Prop} [DecidablePred P]

omit [Fintype V] in
private lemma two_slope (hp : ∀ u v, G.Adj u v → (P u ↔ ¬P v)) {i j : ℤ}
    (h : i = j+1 ∨ j = i+1) : Slope G (two P i j) := by
  intro u v huv
  unfold two
  have h' := hp u v huv
  split <;> split <;> tauto

private lemma two_cost (i j z : ℤ) :
    cost (two P (0 : ℤ) 1) (fun v ↦ two P i j v + 6*z) =
    weight (univ.filter P).card (univ.filter (fun v ↦ ¬P v)).card (0 - (i + 6*z)) (1 - (j + 6*z)) := by
  unfold cost weight
  have h (v : V) :
      (two P (0 : ℤ) 1 v - (two P i j v + 6*z)).natAbs =
      if P v then (0 - (i+6*z)).natAbs else (1-(j+6*z)).natAbs := by
    unfold two
    split <;> rfl
  simp_rw [h]
  rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]

private lemma two_iff (hc : G.Connected) (hp : ∀ u v, G.Adj u v → (P u ↔ ¬P v))
    (m : ℕ) (i j : ℤ) (hi : i % 2 = 0) (hj : j % 2 = 1) (hd : i = j+1 ∨ j = i+1)
    (a b : Fin 3) (ha : i % 3 = a.val) (hb : j % 3 = b.val) :
    ReachableIn G (two P 0 1) (two P a b) m ↔
    ∃ z : ℤ, weight (univ.filter P).card (univ.filter (fun v ↦ ¬P v)).card
      (0 - (i + 6*z)) (1 - (j + 6*z)) ≤ 2*m := by
  have hs := two_slope hp (show (0 : ℤ) = 1+1 ∨ 1 = 0+1 by decide)
  have hq : Parity (two P (0 : ℤ) 1) (two P i j) := by
    intro v
    unfold two
    split <;> omega
  have h₁ : tone (two P (0 : ℤ) 1) = two P 0 1 := by
    funext v
    unfold tone two
    split <;> rfl
  have h₂ : tone (two P i j) = two P a b := by
    funext v
    unfold tone two
    split <;> apply Fin.ext <;> dsimp only <;> omega
  have ht := distance_iff hc hs (two_slope hp hd) hq m
  simp_rw [h₁, h₂, two_cost] at ht
  exact ht

private lemma normalized (hc : G.Connected) (hp : ∀ u v, G.Adj u v → (P u ↔ ¬P v))
    {c d : Fin 3} (hcd : c ≠ d) (m : ℕ) :
    ReachableIn G (two P 0 1) (two P c d) m ↔
    let a := (univ.filter P).card
    let b := (univ.filter (fun v ↦ ¬P v)).card
    (if 0 = c then 0 else a) + (if 1 = d then 0 else b) +
      (if 0 = d ∧ 1 = c then min a b else 0) ≤ m := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := six_rows (univ.filter P).card
    (univ.filter (fun v ↦ ¬P v)).card m
  have cases : c = 0 ∧ d = 1 ∨ c = 0 ∧ d = 2 ∨ c = 2 ∧ d = 1 ∨
      c = 2 ∧ d = 0 ∨ c = 1 ∧ d = 2 ∨ c = 1 ∧ d = 0 := by clear * - hcd; omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa using (two_iff hc hp m 0 1 rfl rfl (by decide) 0 1 rfl rfl).trans h₁
  · simpa using (two_iff hc hp m 0 (-1) rfl rfl (by decide) 0 2 rfl rfl).trans h₂
  · simpa using (two_iff hc hp m 2 1 rfl rfl (by decide) 2 1 rfl rfl).trans h₃
  · simpa using (two_iff hc hp m 2 3 rfl rfl (by decide) 2 0 rfl rfl).trans h₄
  · simpa using (two_iff hc hp m (-2) (-1) rfl rfl (by decide) 1 2 rfl rfl).trans h₅
  · simpa using (two_iff hc hp m (-2) (-3) rfl rfl (by decide) 1 0 rfl rfl).trans h₆

section
omit [Fintype V]
variable {u v : V}

private lemma cover (gx : Gate G x) (e : G.Adj u v) (w : V) :
    side x w = side x u ∨ side x w = side x v := by
  have hne : side x u ≠ side x v := gx.1 (.inr u) (.inr v) e
  obtain ⟨a,b,_,h⟩ := gx.2
  rcases h u with h₁|h₁ <;> rcases h v with h₂|h₂ <;> rcases h w with h₃|h₃ <;> grind

private lemma part (gx : Gate G x) (e : G.Adj u v) (i j : V) (hij : G.Adj i j) :
    side x i = side x u ↔ ¬side x j = side x u := by
  have hne : side x i ≠ side x j := gx.1 (.inr i) (.inr j) hij
  have hi := cover gx e i
  have hj := cover gx e j
  grind

private lemma aligned (gx : Gate G x) (gy : Gate G y) (e : G.Adj u v)
    {i j : V} (p : G.Walk i j) :
    (side x j = side x u ↔ side y j = side y u) →
    (side x i = side x u ↔ side y i = side y u) := by
  induction p with
  | nil => exact id
  | cons d _ ih =>
    intro h
    rw [part gx e _ _ d, part gy e _ _ d, ih h]

private lemma normalize (gx : Gate G x) (e : G.Adj u v) :
    ∃ f : Names x, read f x u = 0 ∧ read f x v = 1 := by
  let g := names gx.1
  let a := read g x u
  let b := read g x v
  let s := Equiv.swap a 0
  have hne : a ≠ b := proper_read g gx.1 rfl u v e
  have hs : s a = 0 := Equiv.swap_apply_left _ _
  have hn : 0 ≠ s b := by rw [← hs]; exact fun he ↦ hne (s.injective he)
  let t := Equiv.swap (s b) 1
  let f := (g.trans s).trans t
  have he (w : V) : read f x w = t (s (read g x w)) := by
    unfold Gates.read
    rw [dite_eq_left (side_mem gx.1 w), dite_eq_left (side_mem gx.1 w)]
    rfl
  refine ⟨f, ?_, ?_⟩
  · rw [he]
    change t (s a) = 0
    rw [hs]
    exact Equiv.swap_apply_of_ne_of_ne hn (by decide)
  · rw [he]
    exact Equiv.swap_apply_left (s b) 1

private lemma read_eq (f : Names x) (gx : Gate G x) (gy : Gate G y)
    (eq : clique x = clique y) (i j : V) :
    side x i = side y j ↔ read f x i = read f y j := by
  have hmem : side y j ∈ palette x := by
    rw [palette, eq]
    exact side_mem gy.1 j
  unfold Gates.read
  rw [dite_eq_left (side_mem gx.1 i), dite_eq_left hmem, f.apply_eq_iff_eq]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
end

/-- The fixed-clique distance between gates is the total size of changed parts,
plus one extra pass over the smaller part exactly when the two colours swap. -/
theorem gate_distance (hc : G.Connected) (gx : Gate G x) (gy : Gate G y)
    (eq : clique x = clique y) {u v : V} (e : G.Adj u v) :
    Trace G True x y n ↔ gateCost x y u v ≤ n := by
  obtain ⟨f, h₀, h₁⟩ := normalize gx e
  let P := fun w ↦ side x w = side x u
  have hx : read f x = two P 0 1 := by
    funext w
    unfold two
    split
    · rename_i h
      exact ((read_eq f gx gx rfl w u).mp h).trans h₀
    · rename_i h
      exact ((read_eq f gx gx rfl w v).mp ((cover gx e w).resolve_left h)).trans h₁
  have hy : read f y = two P (read f y u) (read f y v) := by
    funext w
    have ha := aligned gx gy e (hc w u).some (by simp)
    unfold two
    split
    · rename_i h
      have hs := ha.mp h
      unfold Gates.read
      rw [hs]
    · rename_i h
      have hs := (cover gy e w).resolve_left (mt ha.mpr h)
      unfold Gates.read
      rw [hs]
  have hne := proper_read f gy.1 eq u v e
  have hs : ∀ i j, G.Adj i j → (P i ↔ ¬P j) := part gx e
  rw [frozen_iff f gx.1 gy.1 eq, hx, hy, normalized hc hs hne]
  simp only [gateCost, read_eq f gx gy eq, h₀, h₁, P]

/-- An exact weighted description of unrestricted gate-to-gate reachability.
Horizontal moves use only part sizes and colour equalities. -/
theorem chain_distance (hc : G.Connected) (gx : Gate G x) (gy : Gate G y)
    {u v : V} (e : G.Adj u v) :
    Weighted G (fun a b ↦ gateCost a b u v) x y n ↔ ReachableIn (join r G) x y n :=
  weighted_iff _ (fun g h eq ↦ gate_distance hc g h eq e) gx gy

section
omit [Fintype V]
variable {α β γ : V → Fin 3}

private lemma cat (l : ReachableIn G α β m) (p : ReachableIn G β γ n) :
    ReachableIn G α γ (m+n) := by
  induction m generalizing α with
  | zero =>
    have eq : α = β := by obtain ⟨f,h,g,_⟩ := l; exact h.symm.trans g
    rwa [Nat.zero_add, eq]
  | succ m ih =>
    obtain ⟨a,hm,_,hr⟩ := uncons l
    have ha : IsProper G α := by obtain ⟨f,rfl,_,h,_⟩ := l; exact h 0
    rw [Nat.succ_add]
    exact cons ha hm (ih hr)

private lemma rev (l : ReachableIn G α β m) : ReachableIn G β α m := by
  induction m generalizing α with
  | zero =>
    obtain ⟨f,rfl,rfl,h,_⟩ := l
    exact ⟨fun _ ↦ f 0,rfl,rfl,fun _ ↦ h 0,fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨a,hm,hb,hr⟩ := uncons l
    have ha : IsProper G α := by obtain ⟨f,rfl,_,h,_⟩ := l; exact h 0
    have hs : Move a α := fun i j e f ↦ hm i j e.symm f.symm
    exact cat (ih hr) (cons hb hs (m := 0) ⟨fun _ ↦ α,rfl,rfl,fun _ ↦ ha,fun i ↦ i.elim0⟩)

private lemma recolor (f : Equiv.Perm (Fin 3)) (p : ReachableIn G α β n) :
    ReachableIn G (f ∘ α) (f ∘ β) n := by
  obtain ⟨g,rfl,rfl,h,k⟩ := p
  exact ⟨fun i ↦ f ∘ g i,rfl,rfl,
    fun i u v e a ↦ h i u v e (f.injective a),
    fun i u v a b ↦ k i u v (fun t ↦ a (congrArg f t)) (fun t ↦ b (congrArg f t))⟩

private lemma choose_perm (a b : Fin 3) (hne : a ≠ b) :
    ∃ f : Equiv.Perm (Fin 3), f a = 0 ∧ f b = 1 := by
  let s := Equiv.swap a 0
  have hs : s a = 0 := Equiv.swap_apply_left _ _
  have hn : 0 ≠ s b := by rw [← hs]; exact fun he ↦ hne (s.injective he)
  refine ⟨s.trans (Equiv.swap (s b) 1), ?_, Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply, hs]
  exact Equiv.swap_apply_of_ne_of_ne hn (by decide)

end

section
variable {T : SimpleGraph (Fin n)} {s : Fin n → Bool}
private lemma shifted (s : Fin n → Bool) (f : Equiv.Perm (Fin 3)) (u : Door) :
    f ∘ (u.paint ∘ s) = two (fun i ↦ s i = true) (f (u.paint true)) (f (u.paint false)) := by
  funext i
  simp only [Function.comp_apply, two]
  by_cases h : s i = true
  · simp [h]
  · simp [Bool.eq_false_iff.mpr h]

theorem door_reach (ht : T.IsTree) (hs : SplitSide T s) (u v : Door) :
    ReachableIn T (u.paint ∘ s) (v.paint ∘ s) (K (partSize s) (n - partSize s) 0 u v) := by
  obtain ⟨f,ha,hb⟩ := choose_perm (u.paint true) (u.paint false)
    (u.paint_inj.ne (by decide))
  have hne : f (v.paint true) ≠ f (v.paint false) :=
    f.injective.ne (v.paint_inj.ne (by decide))
  have hp : ∀ i j, T.Adj i j → (s i = true ↔ ¬(s j = true)) := by
    intro i j e
    have := hs i j e
    cases h : s i <;> cases k : s j <;> simp_all
  have he : (univ.filter (fun i ↦ ¬s i = true)).card = n - partSize s := by
    have hx := card_filter_add_card_filter_not (s := univ) (fun i ↦ s i = true)
    rw [card_univ,Fintype.card_fin] at hx
    unfold partSize
    omega
  suffices h : ReachableIn T (f ∘ (u.paint ∘ s)) (f ∘ (v.paint ∘ s))
      (K (partSize s) (n - partSize s) 0 u v) by
    simpa [Function.comp_def] using recolor f.symm h
  rw [shifted, shifted, ha, hb, normalized ht.connected hp hne]
  simp only [he, ← ha, ← hb, f.apply_eq_iff_eq, Door.paint, Fin.ext_iff,
    K,slot, Nat.not_lt_zero, ite_false, or_self, partSize]
  exact le_rfl

theorem dist3_reach (ht : T.IsTree) {a b : Fin n → Fin 3}
    (ha : IsProper T a) (hb : IsProper T b) : ReachableIn T a b (dist3 T a b) :=
  Nat.sInf_mem (show {m | ReachableIn T a b m}.Nonempty from connected_three ht ha hb)

theorem base_le_zero (ht : T.IsTree) (hs : SplitSide T s) : base T ≤ F T s 0 := by
  classical
  unfold base
  apply Finset.sup_le
  rintro ⟨x,y⟩ _
  apply le_trans _ (cost_le_F s 0 x y)
  rw [le_best]
  intro u v
  have h := cat (cat (dist3_reach ht x.property (door_proper hs u)) (door_reach ht hs u v))
    (rev (dist3_reach ht y.property (door_proper hs v)))
  exact Nat.sInf_le (s := {m | ReachableIn T x.val y.val m}) h
end

open Exchange
variable {d : V → Bool} {u v : V}

private lemma more_colors (r : ℕ) : Fintype.card (Fin r ⊕ Bool) < Fintype.card (Fin (r+3)) := by
  simp

lemma weighted_play (hc : G.Connected) (e : G.Adj u v)
    (hd : ∀ i j, G.Adj i j → d i ≠ d j) (hu : d u = false)
    (p : Weighted G (fun a b ↦ gateCost a b u v) x y n) :
    Play (weights d r) (place x u v) (place y u v) n := by
  suffices h : Gate G y ∧ Play (weights d r) (place x u v) (place y u v) n from h.2
  induction p with
  | nil g => exact ⟨g,.stop _ _⟩
  | @horizontal a b i j _ eq h g ih =>
    have ha := Gates.aligned hc ih.1 e hd hu
    have ne : side a u ≠ side a v := ih.1.1 (.inr u) (.inr v) e
    rw [gateCost_eq ha ne] at h
    refine ⟨g, ih.2.append (two_slots (more_colors r) (place_inj ih.1 e) (place_inj g e)
      (a := .inr false) (b := .inr true) (by simp) ?_ h)⟩
    rintro (i|t) hf ht
    · exact congrFun eq i
    · cases t <;> contradiction
  | @vertical a b i _ s h g ih =>
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    have ht : Play (weights d r) (place a u v) (place b u v) (weights d r (.inl j)) := by
      apply one_slot (place_inj g e) (i := .inl j) hj
      rintro (k|k) ne
      · by_contra he
        exact ne (congrArg Sum.inl (Sum.inl.inj (s (.inl k) (.inl j) he hj)))
      · exact congrFun (s.side_eq h) _
    exact ⟨g, ih.2.append ht⟩

private lemma lower_pair {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C]
    {f g : I → C} {w : I → ℕ} {a b : I} (hne : a ≠ b) (hd : f a ≠ f b)
    (hh : Fits w f g n) :
    (if f a = g a then 0 else w a) + (if f b = g b then 0 else w b) +
      (if f a = g b ∧ f b = g a then min (w a) (w b) else 0) ≤ n := by
  obtain ⟨A,hA,hb⟩ := hh
  apply le_trans _ hb
  apply Nat.add_le_add
  · have sub : ({a,b} : Finset I).filter (fun i ↦ f i ≠ g i) ⊆ moved f g :=
      fun _ h ↦ mem_moved.mpr (mem_filter.mp h).2
    have h := sum_le_sum_of_subset (f := w) sub
    rw [sum_filter, sum_pair hne] at h
    simpa using h
  · split
    · next h =>
      obtain ⟨ha,hb⟩ := h
      have closed : Closed f g {a,b} := by
        refine ⟨⟨a,by simp⟩, ?_, ?_⟩
        · intro i hi
          apply mem_moved.mpr
          simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl|rfl <;> grind
        · rw [image_insert, image_singleton, image_insert, image_singleton, ha, hb, pair_comm]
      obtain ⟨i,hi,hi'⟩ := hA _ closed
      have le := single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) hi'
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl|rfl <;> omega
    · exact Nat.zero_le _

theorem projected_lower (hc : G.Connected) (gx : Gate G x) (gy : Gate G y)
    (e : G.Adj u v) (p : ReachableIn (join r G) x y n) : gateCost x y u v ≤ n := by
  let d := fun w ↦ if side x w = side x u then false else true
  have hd : ∀ i j, G.Adj i j → d i ≠ d j := by
    intro i j hij
    have h := part gx e i j hij
    unfold d
    split_ifs <;> grind
  have hu : d u = false := by simp [d]
  have w := weighted_play hc e hd hu ((chain_distance hc gx gy e).mpr p)
  have ne : side x u ≠ side x v := gx.1 (.inr u) (.inr v) e
  rw [gateCost_eq (Gates.aligned hc gx e hd hu) ne]
  exact lower_pair (a := .inr false) (b := .inr true) (by simp) ne w.fits

/-- Even arbitrary clique excursions cannot improve on freezing when the
endpoint cliques agree. This covers endpoints outside the two-colour gates. -/
theorem fixed_isometric (hc : G.Connected) (edge : ∃ u v, G.Adj u v)
    (eq : clique x = clique y) : ReachableIn (join r G) x y n ↔ Trace G True x y n := by
  refine ⟨?_, Trace.reachable⟩
  intro hr
  rcases Gates.split edge (trace_of_reachable hr) with t|⟨i,j,a,b,c,gi,gj,l,p,q,rfl⟩
  · exact t
  obtain ⟨u,v,e⟩ := edge
  have eq' := (l.same.symm.trans eq).trans q.same.symm
  have hpaid := projected_lower hc gi gj e p.reachable
  have t := (gate_distance hc gi gj eq' e).mpr hpaid
  exact (l.append t).append q

/-- The displaced positions and a surcharge for hitting every nontrivial
closed set suffice, and are necessary, for the actual gate distance. -/
theorem gate_fits (hc : G.Connected) (gx : Gate G x) (gy : Gate G y) (e : G.Adj u v)
    (hd : ∀ i j, G.Adj i j → d i ≠ d j) (hu : d u = false) :
    ReachableIn (join r G) x y n ↔ Fits (weights d r) (place x u v) (place y u v) n := by
  rw [← chain_distance hc gx gy e, ← play_iff (more_colors r) (place_inj gx e) (place_inj gy e)]
  exact ⟨weighted_play hc e hd hu, play_weighted hc gx gy e hd hu⟩

/-- A fixed-clique budget expressed entirely by colours and integer lifts. -/
def FrozenBound (G : SimpleGraph V) (x y : State r V) (m : ℕ) : Prop :=
  clique x = clique y ∧ ∃ (f : Names x) (h k : V → ℤ) (z : ℤ),
    Slope G h ∧ Slope G k ∧ Parity h k ∧ tone h = read f x ∧ tone k = read f y ∧
    cost h (fun v ↦ k v + 6*z) ≤ 2*m

theorem frozen_bound (ht : G.IsTree) (hx : IsProper (join r G) x)
    (hy : IsProper (join r G) y) : Trace G True x y n ↔ FrozenBound G x y n := by
  constructor
  · intro p
    obtain ⟨h,k,hh,hk,hp,ha,hb,t⟩ := frozen_distance ht (names hx) hx hy p.same
    obtain ⟨z,hz⟩ := (t n).mp p
    exact ⟨p.same,names hx,h,k,z,hh,hk,hp,ha,hb,hz⟩
  · rintro ⟨eq,f,h,k,z,hh,hk,hp,ha,hb,hz⟩
    rw [frozen_iff f hx hy eq, ← ha, ← hb, distance_iff ht.connected hh hk hp]
    exact ⟨z,hz⟩

/-- Formula (3), with a bound instead of a numerical minimum. For unequal
cliques the three terms are the two approach costs and the weighted exchange
cost. The right side has no paths in a recolouring graph. -/
theorem join_distance (ht : G.IsTree) (hx : IsProper (join r G) x)
    (hy : IsProper (join r G) y) (e : G.Adj u v)
    (hd : ∀ i j, G.Adj i j → d i ≠ d j) (hu : d u = false) :
    ReachableIn (join r G) x y n ↔
      FrozenBound G x y n ∨
      (clique x ≠ clique y ∧ ∃ a b i j k, Gate G a ∧ Gate G b ∧
        FrozenBound G x a i ∧ Fits (weights d r) (place a u v) (place b u v) j ∧
        FrozenBound G b y k ∧ i+j+k=n) := by
  have edge : ∃ a b, G.Adj a b := ⟨u,v,e⟩
  constructor
  · intro p
    by_cases h : clique x = clique y
    · exact .inl ((frozen_bound ht hx hy).mp ((fixed_isometric ht.connected edge h).mp p))
    obtain ⟨a,b,i,j,k,ga,gb,l,t,q,rfl⟩ := (reachable_iff_via edge h).mp p
    exact .inr ⟨h,a,b,i,j,k,ga,gb,(frozen_bound ht hx ga.1).mp l,
      (gate_fits ht.connected ga gb e hd hu).mp t.reachable,(frozen_bound ht gb.1 hy).mp q,rfl⟩
  · rintro (p | ⟨_,a,b,i,j,k,ga,gb,l,t,q,rfl⟩)
    · exact ((frozen_bound ht hx hy).mpr p).reachable
    exact Via.reachable ⟨a,b,i,j,k,ga,gb,(frozen_bound ht hx ga.1).mpr l,
      trace_of_reachable ((gate_fits ht.connected ga gb e hd hu).mpr t),
      (frozen_bound ht gb.1 hy).mpr q,rfl⟩

end Cereceda.Height
