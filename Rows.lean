module
public import SixTables
public import Central

/-! # Explicit endpoints for the upper equality cases
A row describes a height multiset. Its six entries are lower bounds on
the distances to the labelled doors, uniform over every integer shift.
Adding two heights at each end preserves the bounds by the triangle
inequality, without searching for minimizing shifts. -/
@[expose] public section
namespace Cereceda.Rows
open Finset Height SixLevels
variable {n : ℕ} {T : SimpleGraph (Fin n)}

def evenSide (a : ℤ) : Bool := decide (a%2=0)
def entry (d : Door) (z a : ℤ) := (a - (loc d (evenSide a) + 6*z)).natAbs
def bill (n : ℕ) (w : ℕ → ℤ) (d : Door) (z : ℤ) := ∑ i ∈ range n, entry d z (w i)
def size (n : ℕ) (w : ℕ → ℤ) := ∑ i ∈ range n, if evenSide (w i) then 1 else 0
def Row (n : ℕ) (w : ℕ → ℤ) (v : Vector6) :=
  ∀ d z, 2*v d ≤ bill n w d z

inductive Label where
 | add0 | add1 | add2 | sub0 | sub1 | sub2

def relabel (f : Label) (t : ℤ) := let a := t-2; match f with
  | .add0 => a | .add1 => 1+a | .add2 => 2+a
  | .sub0 => -a | .sub1 => 1-a | .sub2 => 2-a

def perm (f : Label) : Door → Door :=
  match f with
  | .add0 => fun
    | .d01 => .d01
    | .d02 => .d02
    | .d10 => .d10
    | .d12 => .d12
    | .d20 => .d20
    | .d21 => .d21
  | .add1 => fun
    | .d01 => .d20
    | .d02 => .d21
    | .d10 => .d02
    | .d12 => .d01
    | .d20 => .d12
    | .d21 => .d10
  | .add2 => fun
    | .d01 => .d12
    | .d02 => .d10
    | .d10 => .d21
    | .d12 => .d20
    | .d20 => .d01
    | .d21 => .d02
  | .sub0 => fun
    | .d01 => .d02
    | .d02 => .d01
    | .d10 => .d20
    | .d12 => .d21
    | .d20 => .d10
    | .d21 => .d12
  | .sub1 => fun
    | .d01 => .d10
    | .d02 => .d12
    | .d10 => .d01
    | .d12 => .d02
    | .d20 => .d21
    | .d21 => .d20
  | .sub2 => fun
    | .d01 => .d21
    | .d02 => .d20
    | .d10 => .d12
    | .d12 => .d10
    | .d20 => .d02
    | .d21 => .d01

theorem relabel_slope {h : Fin n → ℤ} (hh : Slope T h) (f : Label) :
    Slope T (relabel f ∘ h) := by
  intro i j e
  have a := hh e
  cases f <;> simp only [Function.comp_apply,relabel] <;> omega

def Realizes (T : SimpleGraph (Fin n)) (w : ℕ → ℤ) :=
  ∃ e : Equiv.Perm (Fin n), Slope T (fun i => w (e i))

theorem cheaper {h : Fin n → ℤ} (ht : T.IsTree) (hh : Slope T h)
    {w : ℕ → ℤ} {v : Vector6} (e : Equiv.Perm (Fin n))
    (he : ∀ i, h i = w (e i)) (hv : Row n w v) (f : Label)
    (hs : SplitSide T (evenSide ∘ h)) :
    ∃ x : Proper3 T, ∀ u, v (perm f u) ≤ profile (evenSide ∘ h) x u := by
  let s := evenSide ∘ h
  let x : Proper3 T := ⟨_,proper (relabel_slope hh f)⟩
  refine ⟨x,?_⟩
  intro u
  let d := perm f u
  let g := relabel f ∘ (loc d ∘ s)
  have hg := relabel_slope (gate_height hs d) f
  have col : tone g = u.paint ∘ s := by
    funext i
    apply Fin.ext
    simp only [tone,g,d,Function.comp_apply]
    cases f <;> cases u <;> cases s i <;> rfl
  have par : Parity (relabel f ∘ h) g := by
    intro i
    have p : h i%2 = loc d (s i)%2 := by
      simp only [s,Function.comp_apply,loc,evenSide,decide_eq_true_eq]
      cases d <;> simp only [leftH,rightH] <;> split <;> omega
    change relabel f (h i) %2 = relabel f (loc d (s i)) %2
    cases f <;> simp only [relabel] <;> omega
  have reach : ReachableIn T (tone (relabel f ∘ h)) (tone g) (profile s x u) := by
    rw [col]
    exact (dist3_iff ht x ⟨_,door_proper hs u⟩).mp le_rfl
  obtain ⟨z,hz⟩ := (distance_iff ht.connected (relabel_slope hh f) hg par _).mp reach
  let z' := match f with
    | .add0 | .add1 | .add2 => z
    | _ => -z
  have eq : cost (relabel f ∘ h) (fun i => g i + 6*z) = bill n w d z' := by
    unfold cost bill
    rw [← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv e
    intro i
    rw [← he]
    change (relabel f (h i) - (relabel f (loc d (s i)) + 6*z)).natAbs =
      (h i - (loc d (s i) + 6*z')).natAbs
    unfold z'
    cases f <;> simp only [relabel] <;> omega
  rw [eq] at hz
  exact Nat.le_of_mul_le_mul_left ((hv d z').trans hz) (by decide : 0 < 2)

theorem endpoints (ht : T.IsTree) {w : ℕ → ℤ} {v : Vector6} (r : Realizes T w)
    (hv : Row n w v) (f g : Label) {t m : ℕ}
    (bound : ∀ a b, a = size n w → a+b=n → ∀ u q,
      m ≤ v (perm f u) + K a b t u q + v (perm g q)) :
    ∃ s, SplitSide T s ∧ Attains T s t m := by
  obtain ⟨e,hh⟩ := r
  let h (i : Fin n) := w (e i)
  let s := evenSide ∘ h
  have hs : SplitSide T s := by
    intro i j a eq
    have aux (l r : ℤ) (ha : l=r+1 ∨ r=l+1) : evenSide l ≠ evenSide r := by
      simp only [evenSide,ne_eq,decide_eq_decide]
      omega
    exact aux _ _ (hh a) eq
  have sz : partSize s = size n w := by
    unfold size
    rw [← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp e]
    simp [partSize,s,h]
  obtain ⟨x,hx⟩ := cheaper ht hh e (fun _ => rfl) hv f hs
  obtain ⟨y,hy⟩ := cheaper ht hh e (fun _ => rfl) hv g hs
  exact ⟨s,hs,x,y,fun u q => (bound _ _ sz (Nat.add_sub_of_le (part_le s)) u q).trans
    (Nat.add_le_add (Nat.add_le_add_right (hx u) _) (hy q))⟩

end Cereceda.Rows
