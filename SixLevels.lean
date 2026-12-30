module
public import Final

/-! # Exact profiles on six consecutive height levels
Rotate the labels so that height 2 carries the marked colour 0. Reflection
exchanges the unmarked colours. All translations outside the central three
are dominated coordinate by coordinate. -/
@[expose] public section
namespace Cereceda.SixLevels
open Height Finset
variable {n : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool} {h : Fin n → ℤ}

def FitsSide (s : Fin n → Bool) (h : Fin n → ℤ) : Prop :=
  ∀ v, -2 ≤ h v ∧ h v ≤ 3 ∧ (s v = true ↔ h v % 2 = 0)

def Census (h : Fin n → ℤ) (i e a b j k : ℕ) : Prop :=
  ∀ f : ℤ → ℕ, ∑ w, f (h w) =
    i*f (-2)+e*f (-1)+a*f 0+b*f 1+j*f 2+k*f 3

def countAt (h : Fin n → ℤ) (t : ℤ) := (univ.filter fun w => h w = t).card

theorem census (hh : FitsSide s h) : Census h (countAt h (-2)) (countAt h (-1))
    (countAt h 0) (countAt h 1) (countAt h 2) (countAt h 3) := by
  intro f
  let g (t : ℤ) (w : Fin n) := if h w = t then f t else 0
  have ind (t : ℤ) : ∑ w, g t w = countAt h t*f t := by
    simp [g,← sum_filter,countAt]
  have split : (fun w => f (h w)) = fun w => g (-2) w + g (-1) w + g 0 w +
      g 1 w + g 2 w + g 3 w := by
    funext w
    have := hh w
    have : h w = -2 ∨ h w = -1 ∨ h w = 0 ∨ h w = 1 ∨ h w = 2 ∨ h w = 3 := by omega
    rcases this with t|t|t|t|t|t <;> simp [g,t]
  rw [split]
  simp only [sum_add_distrib,ind]

def leftH : Door → ℤ
  | .d01 | .d02 => 2
  | .d10 | .d12 => 0
  | .d20 | .d21 => -2
def rightH : Door → ℤ
  | .d01 => 3 | .d02 | .d12 => 1
  | .d10 | .d20 => -1 | .d21 => -3

def rename (b : Bool) (t : ℤ) := if b then 2-t else t-2

def swap (b : Bool) (u : Door) : Door := if b then match u with
  | .d01 => .d02 | .d02 => .d01 | .d10 => .d20 | .d12 => .d21
  | .d20 => .d10 | .d21 => .d12
  else u

def loc (u : Door) (c : Bool) := if c then leftH u else rightH u

def part (u : Door) (z t : ℤ) := (t - ((if t % 2 = 0 then leftH u else rightH u)+6*z)).natAbs

def total (i e a b j k : ℕ) (u : Door) (z : ℤ) :=
  i*part u z (-2)+e*part u z (-1)+a*part u z 0+b*part u z 1+j*part u z 2+k*part u z 3

def least (i e a b j k : ℕ) (u : Door) :=
  min (total i e a b j k u (-1)) (min (total i e a b j k u 0) (total i e a b j k u 1))

theorem least_le (i e a b j k : ℕ) (u : Door) (z : ℤ) :
    least i e a b j k u ≤ total i e a b j k u z := by
  let y : ℤ := if z ≤ -1 then -1 else if z = 0 then 0 else 1
  have mono (t : ℤ) (l : -2 ≤ t) (r : t ≤ 3) : part u y t ≤ part u z t := by
    have pl : -3 ≤ (if t%2=0 then leftH u else rightH u) ∧
        (if t%2=0 then leftH u else rightH u) ≤ 3 := by
      cases u <;> split <;> decide
    unfold part
    unfold y
    split <;> split <;> omega
  apply le_trans (b := total i e a b j k u y)
  · unfold least y
    split_ifs <;> omega
  unfold total
  repeat' first | apply Nat.add_le_add | apply Nat.mul_le_mul_left | exact mono _ (by decide) (by decide)

theorem rename_slope (b : Bool) (hh : Slope T h) : Slope T (rename b ∘ h) := by
  intro i j e
  have := hh e
  simp only [Function.comp_apply,rename]
  split <;> omega

def endpoint3 (hh : Slope T h) (b : Bool) : Proper3 T :=
  ⟨_, proper (rename_slope b hh)⟩

theorem gate_height (hs : SplitSide T s) (u : Door) :
    Slope T (loc u ∘ s) := by
  intro i j e
  have ne := hs i j e
  simp only [Function.comp_apply]
  cases hi : s i <;> cases hj : s j <;> cases u <;> first | decide | exact (ne (hi.trans hj.symm)).elim

variable {i e a b j k : ℕ}

theorem profile_iff (ht : T.IsTree) (hs : SplitSide T s) (hh : Slope T h) (par : FitsSide s h)
    (hc : Census h i e a b j k) (v : Bool) (u : Door) (m : ℕ) :
    profile s (endpoint3 hh v) u ≤ m ↔ least i e a b j k (swap v u) ≤ 2*m := by
  let d := swap v u
  let p := rename v ∘ h
  let q := rename v ∘ (loc d ∘ s)
  have htone : tone q = u.paint ∘ s := by
    funext w
    apply Fin.ext
    simp only [q,d,tone,Function.comp_apply]
    cases v <;> cases u <;> cases s w <;> rfl
  have pp : Parity p q := by
    intro w
    have parw := (par w).2.2
    simp only [p,q,rename,loc,Function.comp_apply]
    cases c : s w <;> simp [c] at parw <;> cases d <;> simp [leftH,rightH] <;> split_ifs <;> omega
  have cost_eq (z : ℤ) :
      cost p (fun w => q w + 6*z) = total i e a b j k d (if v then -z else z) := by
    rw [← show ∑ w, part d (if v then -z else z) (h w) =
      total i e a b j k d (if v then -z else z) from hc _]
    apply sum_congr rfl
    intro w _
    simp only [p,q,rename,loc,Function.comp_apply,part,(par w).2.2]
    cases v <;> simp <;> omega
  unfold profile
  rw [dist3_iff ht (endpoint3 hh v) ⟨_,door_proper hs u⟩]
  change ReachableIn T (tone p) (u.paint ∘ s) m ↔ _
  rw [← htone,distance_iff ht.connected (rename_slope v hh) (rename_slope v (gate_height hs d)) pp]
  constructor
  · rintro ⟨z,hz⟩
    exact (least_le i e a b j k d _).trans ((cost_eq z).symm.le.trans hz)
  intro l
  obtain ⟨z,hz⟩ : ∃ z, total i e a b j k d z ≤ 2*m := by
    simp only [least,min_le_iff] at l
    rcases l with l|l|l
    · exact ⟨-1,l⟩
    · exact ⟨0,l⟩
    · exact ⟨1,l⟩
  refine ⟨if v then -z else z,?_⟩
  rw [cost_eq]
  cases v <;> simpa using hz

end Cereceda.SixLevels
