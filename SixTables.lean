module
public import SixLevels
@[expose] public section
namespace Cereceda.SixLevels
open Height
variable {n : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool} {h : Fin n → ℤ}
variable {i e a b j k : ℕ}

theorem exact_table (ht : T.IsTree) (hs : SplitSide T s) (hh : Slope T h) (par : FitsSide s h)
    (hc : Census h i e a b j k) (v : Bool) (f : Vector6)
    (eq : ∀ u, least i e a b j k (swap v u) = 2*f u) :
    profile s (endpoint3 hh v) = f := by
  funext u
  have he (m : ℕ) := profile_iff ht hs hh par hc v u m
  have hi := (he (f u)).mpr (eq u).le
  have lo := (he _).mp le_rfl
  rw [eq] at lo
  omega

theorem price01 : least i e a b j k .d01 =
    min (i*2+e*2+a*4+b*4+j*6+k*6) (min (i*4+e*4+a*2+b*2+j*0+k*0) (i*10+e*10+a*8+b*8+j*6+k*6)) := rfl
theorem price02 : least i e a b j k .d02 =
    min (i*2+e*4+a*4+b*6+j*6+k*8) (min (i*4+e*2+a*2+b*0+j*0+k*2) (i*10+e*8+a*8+b*6+j*6+k*4)) := rfl
theorem price10 : least i e a b j k .d10 =
    min (i*4+e*6+a*6+b*8+j*8+k*10) (min (i*2+e*0+a*0+b*2+j*2+k*4) (i*8+e*6+a*6+b*4+j*4+k*2)) := rfl
theorem price12 : least i e a b j k .d12 =
    min (i*4+e*4+a*6+b*6+j*8+k*8) (min (i*2+e*2+a*0+b*0+j*2+k*2) (i*8+e*8+a*6+b*6+j*4+k*4)) := rfl
theorem price20 : least i e a b j k .d20 =
    min (i*6+e*6+a*8+b*8+j*10+k*10) (min (i*0+e*0+a*2+b*2+j*4+k*4) (i*6+e*6+a*4+b*4+j*2+k*2)) := rfl
theorem price21 : least i e a b j k .d21 =
    min (i*6+e*8+a*8+b*10+j*10+k*12) (min (i*0+e*2+a*2+b*4+j*4+k*6) (i*6+e*4+a*4+b*2+j*2+k*0)) := rfl

set_option maxHeartbeats 3000000 in
theorem special_vec (ht : T.IsTree) (hs : SplitSide T s) (hh : Slope T h) (par : FitsSide s h)
    {p b : ℕ} (hp : 1 ≤ p) (hb : b ≤ 1) (hc : Census h 0 1 (p+1) (1+b) p 0) :
    ∃ x y : Proper3 T, profile s x = special p b false ∧ profile s y = special p b true := by
  refine ⟨_,_,exact_table ht hs hh par hc false _ ?_,exact_table ht hs hh par hc true _ ?_⟩
  all_goals
    intro u
    cases u <;> simp [special,six,swap,price01,price02,price10,price12,price20,price21] <;> omega

def rot : Equiv.Perm (Fin 3) where
  toFun x := x + 2
  invFun x := x + 1
  left_inv := by decide
  right_inv := by decide

def turn : Door → Door
  | .d01 => .d12 | .d02 => .d10 | .d10 => .d21 | .d12 => .d20
  | .d20 => .d01 | .d21 => .d02

theorem permute (x : Proper3 T) (s : Fin n → Bool) :
    ∃ y : Proper3 T, ∀ u, profile s y u = profile s x (turn u) := by
  let y : Proper3 T := ⟨rot ∘ x.val,fun i j e hh => x.property i j e (rot.injective hh)⟩
  have lift {a b : Fin n → Fin 3} {m : ℕ} (f : Equiv.Perm (Fin 3))
      (p : ReachableIn T a b m) : ReachableIn T (f ∘ a) (f ∘ b) m := by
    obtain ⟨g,rfl,rfl,h,k⟩ := p
    exact ⟨fun i => f ∘ g i,rfl,rfl,fun i a b e t => h i a b e (f.injective t),
      fun i a b w z => k i a b (fun t => w (congrArg f t)) (fun t => z (congrArg f t))⟩
  refine ⟨y,?_⟩
  intro u
  have hw : rot ∘ ((turn u).paint ∘ s) = u.paint ∘ s := by
    funext i
    simp only [Function.comp_apply]
    cases u <;> cases s i <;> rfl
  unfold profile dist3
  rw [← hw]
  congr 1
  ext m
  change ReachableIn T (rot ∘ x.val) (rot ∘ ((turn u).paint ∘ s)) m ↔
    ReachableIn T x.val ((turn u).paint ∘ s) m
  refine ⟨fun t => ?_, lift rot⟩
  simpa [Function.comp_def] using lift rot.symm t

theorem twin_vec (ht : T.IsTree) (hs : SplitSide T s) (hh : Slope T h) (par : FitsSide s h)
    {p b : ℕ} (hp : 1 ≤ p) (hb : b ≤ 1) (hc : Census h p 1 1 (1+b) p 0) :
    ∃ x : Proper3 T, profile s x = twinProfile p (2+b) := by
  obtain ⟨x,hx⟩ := permute (endpoint3 hh false) s
  refine ⟨x,?_⟩
  funext u
  rw [hx]
  have eq : least p 1 1 (1+b) p 0 (swap false (turn u)) = 2*twinProfile p (2+b) u := by
    cases u <;> simp [turn,swap,twinProfile,six,price01,price02,price10,price12,price20,price21] <;> omega
  have he (m : ℕ) := profile_iff ht hs hh par hc false (turn u) m
  have hi := (he _).mpr eq.le
  have lo := (he _).mp le_rfl
  rw [eq] at lo
  omega

set_option maxHeartbeats 3000000 in
theorem centroid_vec (ht : T.IsTree) (hs : SplitSide T s) (hh : Slope T h) (par : FitsSide s h)
    (hc : Census h i e a b j k) {A B : ℕ} (ha : 2 ≤ A) (hb : 2 ≤ B)
    (pa : i+a+j = A) (pb : e+b+k = B) (x : j+k = (A+1)/2) (y : i+e = (B+1)/2) :
    ∃ u v : Proper3 T, profile s u = centroid A B i k false ∧
      profile s v = centroid A B i k true := by
  refine ⟨_,_,exact_table ht hs hh par hc false _ ?_,exact_table ht hs hh par hc true _ ?_⟩
  all_goals
    intro u
    cases u <;> simp [centroid,six,swap,price01,price02,price10,price12,price20,price21] <;> omega

end Cereceda.SixLevels
