module
public import Clique

/-! # Joins with the trees of orders one and two
The join is complete. The swap bound is independent of the number of
spare colours. To reuse the sharp clique calculation, extend the palette
to three spares, preserving every closed subset of displaced positions.
-/
@[expose] public section
namespace Cereceda.SmallComplete
open Finset Function Exchange Gates
variable {m q r n d : ℕ}

theorem extend_toll {x y : Fin m → Fin q} {f : Fin q → Fin (m+3)} (hf : Injective f)
    (d : ℕ) :
    toll (fun _ ↦ 1) x y ≤ d ↔ Clique.cost (f ∘ x) (f ∘ y) ≤ d := by
  have ident : moved (f ∘ x) (f ∘ y) = moved x y := by
    ext i
    simp only [mem_moved,comp_apply,ne_eq,hf.eq_iff]
  have closed (S : Finset (Fin m)) : Closed (f ∘ x) (f ∘ y) S ↔ Closed x y S := by
    rw [Closed,Closed,ident,← image_image,← image_image,(image_injective hf).eq_iff]
  have cyc : cycles (f ∘ x) (f ∘ y) = cycles x y := by
    ext S
    simp only [mem_cycles,closed]
  have unit {k : ℕ} (a b : Fin m → Fin k) :
      toll (fun _ ↦ 1) a b = (moved a b).card + (cycles a b).card := by
    have one (s : ↥(cycles a b)) : cheapest (fun _ ↦ 1) s = 1 := by
      obtain ⟨i,_,hi⟩ := mem_image.mp
        (show cheapest (fun _ ↦ 1) s ∈ s.val.image (fun _ ↦ 1) from min'_mem _ _)
      exact hi.symm
    simp [toll, one]
  rw [Clique.unit_cost,unit,cyc,ident]

theorem all_plays (hm : 2 ≤ m) (lo : m < q) (hi : q ≤ m+3) :
    (∀ x y : Fin m → Fin q, Injective x → Injective y → Play (fun _ ↦ 1) x y d) ↔
      3*m/2 ≤ d := by
  have more : Fintype.card (Fin m) < Fintype.card (Fin q) := by simpa
  let f := Fin.castLE hi
  have hf : Injective f := Fin.castLE_injective hi
  constructor
  · intro all
    let x (i : Fin m) : Fin q := ⟨i.val,by omega⟩
    have small (i : Fin m) : Clique.target m 0 i.val < q := by
      have := Clique.target_new (Nat.zero_le m) i.isLt
      omega
    let y (i : Fin m) : Fin q := ⟨Clique.target m 0 i.val,small i⟩
    have hx : Injective x := fun _ _ e ↦ Fin.ext (congrArg (@Fin.val q) e)
    have hy : Injective y := fun i j e ↦
      Fin.ext (Clique.target_inj (Nat.zero_le m) i.isLt j.isLt (congrArg Fin.val e))
    have toll' := (extend_toll hf d).mp ((exact_toll more hx hy).mp (all x y hx hy))
    let h0 : 0 ≤ 3 := by decide
    change Clique.cost (Clique.start m) (Clique.finish m h0) ≤ d at toll'
    have special : m = 1 → 0 = 1 := by omega
    rw [Clique.unit_cost,Clique.full_moved h0 (Nat.zero_le m) special,card_univ,
      Fintype.card_fin] at toll'
    have := Clique.many_cycles h0 (Nat.zero_le m) special
    omega
  intro bound x y hx hy
  rw [exact_toll more hx hy,extend_toll hf]
  apply (Clique.cost_le (hf.comp hx) (hf.comp hy)).trans
  unfold C
  omega

variable {T : SimpleGraph (Fin n)} {x y : State r (Fin n)}

theorem proper (ht : T.IsTree) (hn : n ≤ 2) :
    IsProper (join r T) x ↔ Injective x := by
  constructor
  · intro h i j eq
    by_contra ne
    apply h i j _ eq
    cases i <;> cases j
    · exact fun e ↦ ne (congrArg Sum.inl e)
    · trivial
    · trivial
    rename_i i j
    have ij : i ≠ j := fun e ↦ ne (congrArg Sum.inr e)
    have : Nontrivial (Fin n) := ⟨i,j,ij⟩
    obtain ⟨u,a⟩ := ht.connected.preconnected.exists_adj_of_nontrivial i
    have := a.ne
    have e : u = j := by omega
    exact e ▸ a
  exact fun inj _ _ a ↦ inj.ne a.ne

theorem play_of_trace (ht : T.IsTree) (hn : n ≤ 2) (e : Fin m ≃ (Fin r ⊕ Fin n))
    (t : Trace T False x y d) :
    Play (fun _ ↦ 1) (x ∘ e) (y ∘ e) d := by
  induction t with
  | nil => exact .stop _ _
  | @snoc y z _ _ step hz _ ih =>
    apply ih.append
    by_cases eq : y ∘ e = z ∘ e
    · rw [eq]; exact .stop _ _
    obtain ⟨i,hi⟩ := Function.ne_iff.mp eq
    refine one_slot (((proper ht hn).mp hz).comp e.injective) hi ?_
    intro j ne
    by_contra bad
    exact ne (e.injective (step _ _ bad hi))

theorem trace_of_play (ht : T.IsTree) (hn : n ≤ 2) (e : Fin m ≃ (Fin r ⊕ Fin n))
    {a b : Fin m → Fin (r+3)} (p : Play (fun _ ↦ 1) a b d) (ha : Injective a) :
    Trace T False (a ∘ e.symm) (b ∘ e.symm) d := by
  induction p with
  | stop a d =>
    have h := (proper (r:=r) ht hn).mpr (ha.comp e.symm.injective)
    induction d with
    | zero => exact .nil h
    | succ d ih => exact ih.snoc (fun _ _ h ↦ (h rfl).elim) h False.elim
  | @move a b i c d free _ ih =>
    have hu := Exchange.update_inj (i := i) ha free
    have hi := (proper (r:=r) ht hn).mpr (ha.comp e.symm.injective)
    have hj := (proper (r:=r) ht hn).mpr (hu.comp e.symm.injective)
    have step : Step (a ∘ e.symm) (update a i c ∘ e.symm) := by
      have pos (j : Fin r ⊕ Fin n) (ne : a (e.symm j) ≠ update a i c (e.symm j)) :
          e.symm j = i := by
        by_contra bad
        exact ne (update_of_ne bad _ _).symm
      exact fun j k hj hk ↦ e.symm.injective ((pos j hj).trans (pos k hk).symm)
    exact ((Trace.nil hi).snoc step hj False.elim).append (ih hu)

theorem bounded_iff (ht : T.IsTree) (hn : n ≤ 2) (hm : 2 ≤ r+n) :
    Bounded T r d ↔ 3*(r+n)/2 ≤ d := by
  let e : Fin (r+n) ≃ (Fin r ⊕ Fin n) := (Fintype.equivFinOfCardEq (by simp)).symm
  rw [← all_plays (q:=r+3) hm (by omega) (by omega)]
  constructor
  · intro all a b ha hb
    have x := (proper (r:=r) ht hn).mpr (ha.comp e.symm.injective)
    have y := (proper (r:=r) ht hn).mpr (hb.comp e.symm.injective)
    have p := play_of_trace ht hn e (trace_of_reachable (all _ _ x y))
    simpa [Function.comp_assoc] using p
  intro all x y hx hy
  have a := ((proper ht hn).mp hx).comp e.injective
  have b := ((proper ht hn).mp hy).comp e.injective
  have t := (trace_of_play ht hn e (all _ _ a b) a).reachable
  simpa [Function.comp_assoc] using t

end Cereceda.SmallComplete

namespace Cereceda
variable {n r : ℕ} {T : SimpleGraph (Fin n)}

/-- The first two rows of the small-order table. The complete graph has
two spare colours at order one and one spare colour at order two. -/
theorem small_complete (ht : T.IsTree) (hn : 1 ≤ n) (hu : n ≤ 2) (hr : 1 ≤ r) :
    Diameter T r (3*(r+n)/2) := by
  have eq := fun d ↦ SmallComplete.bounded_iff (d:=d) ht hu (by omega : 2 ≤ r+n)
  exact ⟨(eq _).mpr le_rfl,fun k ↦ (eq k).mp⟩

end Cereceda
