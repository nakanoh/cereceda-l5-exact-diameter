module
public import ShortRows

/-! # Trees supporting a short equality row
Only consecutive levels can be adjacent. In the mixed row acyclicity
removes one of the four central edges. -/
@[expose] public section
namespace Cereceda.Unmarked
open Median Height
variable {n : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool}
  {h : Fin n → ℤ} {x : Proper3 T}

def label (a b c d e f g : Fin n) (i : Fin n) : Fin n :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => g

theorem reorder (ht : T.IsTree) (hh : Slope T h) (e : Equiv.Perm (Fin n))
    (r : Row) (he : ∀ i, h (e i) = r.val i)
    (p : ℕ → ℕ) (hn : 0 < n) (hp : ∀ i, 0 < i → i < n → p i < i)
    (f : Fin n → Fin n) (inj : ∀ i j, f i = f j → i = j)
    (a b : Fin n) (no : ¬T.Adj (e a) (e b))
    (adj : ∀ i j, (r.val (f i) = r.val (f j) + 1 ∨ r.val (f j) = r.val (f i) + 1) →
      ¬(f i = a ∧ f j = b) → ¬(f i = b ∧ f j = a) →
      (i.val < j.val ∧ p j = i.val) ∨ (j.val < i.val ∧ p i = j.val)) :
    Nonempty (T ≃g parentGraph n p) := by
  have hi : Function.Injective f := fun i j ↦ inj i j
  let g := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hi)
  apply parent_iso ht.connected (g.trans e) p (parent_tree hn p hp)
  intro i j t
  change T.Adj (e (f i)) (e (f j)) at t
  have := hh t
  rw [he,he] at this
  refine adj i j this ?_ ?_
  · rintro ⟨l,r⟩
    rw [l,r] at t
    exact no t
  rintro ⟨l,r⟩
  rw [l,r] at t
  exact no t.symm

theorem square_free {G : SimpleGraph (Fin 7)} (ht : G.IsTree) (e : Equiv.Perm (Fin 7)) :
    ¬G.Adj (e 0) (e 1) ∨ ¬G.Adj (e 0) (e 2) ∨ ¬G.Adj (e 1) (e 3) ∨ ¬G.Adj (e 2) (e 3) := by
  by_contra! all
  obtain ⟨a,b,c,d⟩ := all
  have one : (SimpleGraph.Walk.cons a (.cons c .nil)).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff]
  have two : (SimpleGraph.Walk.cons b (.cons d .nil)).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff]
  have eq := (SimpleGraph.Walk.cons.inj ((ht.existsUnique_path _ _).unique one two)).1
  exact (by decide : (1:Fin 7) ≠ 2) (e.injective eq)

set_option maxRecDepth 4000 in
theorem short_shape (ht : T.IsTree) {r : Row} (row : HasRow x r) :
    MaxOne T ∨ HasRow x .short := by
  obtain ⟨hn,e,h,hh,hx,he⟩ := row
  cases r with
  | short => exact .inr ⟨hn,e,h,hh,hx,he⟩
  | five =>
    change n = 5 at hn
    subst n
    refine .inl (.inl ⟨rfl,?_⟩)
    exact reorder ht hh e .five he (forkParent 5) (by decide)
      (by intros; unfold forkParent; split <;> omega) (label 0 2 3 4 1 0 0) (by decide)
      0 0 (by simp) (by decide)
  | six =>
    change n = 6 at hn
    subst n
    refine .inl (.inr (.inr (.inl ⟨rfl,?_⟩)))
    exact reorder ht hh e .six he (fun i ↦ if i ≤ 3 then 0 else 1) (by decide)
      (by intros; split <;> omega) (label 2 3 0 1 4 5 0) (by decide)
      0 0 (by simp) (by decide)
  | long =>
    change n = 7 at hn
    subst n
    refine .inl (.inr (.inr (.inr ⟨rfl,.inl ?_⟩)))
    exact reorder ht hh e .long he (fun i ↦ if i ≤ 4 then 0 else i-1) (by decide)
      (by intros; split <;> omega) (label 3 0 1 2 4 5 6) (by decide)
      0 0 (by simp) (by decide)
  | mixed =>
    change n = 7 at hn
    subst n
    rcases square_free ht e with a|a|a|a
    · refine .inl (.inr (.inr (.inr ⟨rfl,.inr ?_⟩)))
      exact reorder ht hh e .mixed he (fun i ↦ if i ≤ 2 ∨ i = 4 then 0 else i-1) (by decide)
        (by intros; split <;> omega) (label 3 1 2 0 4 5 6) (by decide)
        0 1 a (by decide)
    · refine .inl (.inr (.inr (.inr ⟨rfl,.inr ?_⟩)))
      exact reorder ht hh e .mixed he (fun i ↦ if i ≤ 2 ∨ i = 4 then 0 else i-1) (by decide)
        (by intros; split <;> omega) (label 3 2 1 0 4 5 6) (by decide)
        0 2 a (by decide)
    · refine .inl (.inr (.inl ⟨by decide,?_⟩))
      exact reorder ht hh e .mixed he (fun i ↦ i-1) (by decide)
        (by intros; omega) (label 1 0 2 3 4 5 6) (by decide)
        1 3 a (by decide)
    · refine .inl (.inr (.inl ⟨by decide,?_⟩))
      exact reorder ht hh e .mixed he (fun i ↦ i-1) (by decide)
        (by intros; omega) (label 2 0 1 3 4 5 6) (by decide)
        2 3 a (by decide)

end Cereceda.Unmarked
