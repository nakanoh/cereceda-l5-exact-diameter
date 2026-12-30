module
public import Model

/-! # Six two-colour states and the max-min objective
The palette is labelled 0,1,2. For t exchanged colours the marked ones are
the initial t labels. Distances to the six states use actual three-colour
paths in the input graph. -/
@[expose] public section
namespace Cereceda

inductive Door where
  | d01 | d02 | d10 | d12 | d20 | d21
  deriving DecidableEq

namespace Door
def left : Door → ℕ
  | d01 | d02 => 0
  | d10 | d12 => 1
  | d20 | d21 => 2
def right : Door → ℕ
  | d10 | d20 => 0
  | d01 | d21 => 1
  | d02 | d12 => 2

def all : Finset Door := {d01,d02,d10,d12,d20,d21}

instance : Fintype Door := ⟨all, by intro u; cases u <;> decide⟩
instance : Nonempty Door := ⟨d01⟩

def paint (u : Door) : Bool → Fin 3
  | true => ⟨u.left, by cases u <;> decide⟩
  | false => ⟨u.right, by cases u <;> decide⟩

theorem paint_inj (u : Door) : Function.Injective u.paint := by
  intro x y h
  cases x <;> cases y <;> cases u <;> first | rfl | contradiction
end Door

def slot (t w x y : ℕ) : ℕ :=
  if x = y then if x < t then w+1 else 0 else w

def K (a b t : ℕ) (u v : Door) : ℕ :=
  slot t a u.left v.left + slot t b u.right v.right +
  if u.left = v.right ∧ u.right = v.left then
    if u.left < t ∨ u.right < t then 1 else min a b
  else 0

abbrev Vector6 := Door → ℕ

def six (a b c d e f : ℕ) : Vector6
  | .d01 => a | .d02 => b | .d10 => c | .d12 => d | .d20 => e | .d21 => f

def price (a b t : ℕ) (f g : Vector6) (p : Door × Door) :=
  f p.1 + K a b t p.1 p.2 + g p.2

def best (a b t : ℕ) (f g : Vector6) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (price a b t f g)

theorem le_best {a b t m : ℕ} {f g : Vector6} :
    m ≤ best a b t f g ↔ ∀ u v, m ≤ f u + K a b t u v + g v := by
  simp [best, Finset.le_inf'_iff, price]

theorem best_le (a b t : ℕ) (f g : Vector6) (u v : Door) :
    best a b t f g ≤ f u + K a b t u v + g v :=
  (le_best.mp le_rfl) u v

variable {n : ℕ} {T : SimpleGraph (Fin n)}

def SplitSide (T : SimpleGraph (Fin n)) (s : Fin n → Bool) : Prop :=
  ∀ x y, T.Adj x y → s x ≠ s y

def partSize (s : Fin n → Bool) := (Finset.univ.filter fun i => s i = true).card

abbrev Proper3 (T : SimpleGraph (Fin n)) := {c : Fin n → Fin 3 // IsProper T c}

noncomputable def dist3 (T : SimpleGraph (Fin n)) (x y : Fin n → Fin 3) : ℕ :=
  sInf {m : ℕ | ReachableIn T x y m}

noncomputable def profile (s : Fin n → Bool) (x : Proper3 T) : Vector6 :=
  fun u => dist3 T x.val (u.paint ∘ s)

noncomputable def F (T : SimpleGraph (Fin n)) (s : Fin n → Bool) (t : ℕ) : ℕ := by
  classical
  exact Finset.univ.sup fun p : Proper3 T × Proper3 T =>
    best (partSize s) (n - partSize s) t (profile s p.1) (profile s p.2)

noncomputable def base (T : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact Finset.univ.sup fun p : Proper3 T × Proper3 T => dist3 T p.1.val p.2.val

theorem F_le_iff {s : Fin n → Bool} {t m : ℕ} :
    F T s t ≤ m ↔ ∀ x y : Proper3 T,
      best (partSize s) (n - partSize s) t (profile s x) (profile s y) ≤ m := by
  classical
  simp [F, Finset.sup_le_iff]

theorem cost_le_F (s : Fin n → Bool) (t : ℕ) (x y : Proper3 T) :
    best (partSize s) (n - partSize s) t (profile s x) (profile s y) ≤ F T s t :=
  (F_le_iff.mp le_rfl) x y

theorem door_proper {s : Fin n → Bool} (hs : SplitSide T s) (u : Door) :
    IsProper T (u.paint ∘ s) :=
  fun x y e h => hs x y e (u.paint_inj h)

end Cereceda
