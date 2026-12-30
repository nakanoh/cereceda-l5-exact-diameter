module
public import ShortShapes

/-! # Ruling out the short seven-vertex row
For heights 0001233 the two opposite unmarked costs are 10 and 5.
To match them in reverse order requires the reverse palette, for which
a common marked door instead gives a total of at most 14. -/
@[expose] public section
namespace Cereceda.Unmarked
open Finset Median Height
variable {n : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool}
  {x : Proper3 T}

def shortHeight (b : Bool) (i : ℕ) : ℤ :=
  if b then - Row.short.val i else Row.short.val i

def shortSide (a : Bool) (i : ℕ) : Bool :=
  if Row.short.val i % 2 = 0 then a else !a

def shortDoor (a b : Bool) (u : Door) : Door :=
  let v := if b then match u with
    | .d01 => Door.d02 | .d02 => .d01 | .d10 => .d20 | .d12 => .d21
    | .d20 => .d10 | .d21 => .d12
    else u
  if a then v else match v with
    | .d01 => .d10 | .d02 => .d20 | .d10 => .d01 | .d12 => .d21
    | .d20 => .d02 | .d21 => .d12

def shortIndex (b : Bool) (j : ℤ) : ℤ := if b then -j-1 else j
def shortQ (b : Bool) (j : ℤ) : ℕ :=
  ∑ i ∈ range 7, (shortHeight b i -
    (if shortHeight b i % 2 = shortIndex b j % 2 then shortIndex b j else shortIndex b j+1)).natAbs/2

def LocalTest (u : Door) (j : ℤ) (m : ℕ) :=
  (∀ a b : Bool, ∀ i : Fin 7, (shortDoor a b u).paint (shortSide a i) =
    tone (level (fun p : Fin 7 ↦ shortHeight b p) (shortIndex b j)) i) ∧
  ∀ b : Bool, shortQ b j = m

theorem checks : LocalTest .d12 (-2) 10 ∧ LocalTest .d21 1 5 ∧
    LocalTest .d02 (-1) 6 ∧ LocalTest .d01 0 3 := by
  unfold LocalTest
  decide

def Caps (s : Fin n → Bool) (f : Vector6) :=
  ∃ a b, partSize s = (if a then 4 else 3) ∧
    f (shortDoor a b .d12) ≤ 10 ∧ f (shortDoor a b .d21) ≤ 5 ∧
    f (shortDoor a b .d02) ≤ 6 ∧ f (shortDoor a b .d01) ≤ 3

theorem caps (ht : T.IsTree) (hs : SplitSide T s) (row : HasRow x .short) :
    Caps s (profile s x) := by
  obtain ⟨hn,e,h,hh,hx,he⟩ := row
  change n = 7 at hn
  subst n
  let a := s (e 0)
  have sides (i : Fin 7) : s (e i) = shortSide a i := by
    have r := side_iff ht.connected hs hh (e i) (e 0)
    rw [he,he,show Row.short.val ((0:Fin 7).val) = 0 by decide] at r
    change s (e i) = a ↔ _ at r
    unfold shortSide
    rw [Int.zero_emod] at r
    split
    · exact r.mpr (by assumption)
    · have ne := mt r.mp (by assumption)
      cases hi : s (e i) <;> cases ha : a <;> simp_all
  have card : partSize s = if a then 4 else 3 := by
    have z : (∑ i : Fin 7, if s i = true then 1 else 0 : ℕ) = partSize s := by
      rw [sum_boole]; rfl
    rw [← z]
    have t : (∑ i : Fin 7, if shortSide a i = true then 1 else 0 : ℕ) =
        (∑ i : Fin 7, if s i = true then 1 else 0 : ℕ) :=
      Fintype.sum_equiv e _ _ (fun i ↦ by rw [sides])
    rw [← t, Fin.sum_univ_eq_sum_range (fun i ↦ if shortSide a i = true then 1 else 0)]
    cases a <;> decide
  obtain ⟨b,H,slope,toneEq,lab⟩ : ∃ (b : Bool) (H : Fin 7 → ℤ),
      Slope T H ∧ tone H = x.val ∧ ∀ i : Fin 7, H (e i) = shortHeight b i := by
    rcases hx with p|p
    · exact ⟨false,h,hh,p,he⟩
    refine ⟨true,fun i ↦ -h i,?_,p,fun i ↦ congrArg Neg.neg (he i)⟩
    intro i j t
    have := hh t
    dsimp
    omega
  have test {u j m} (ok : LocalTest u j m) : profile s x (shortDoor a b u) ≤ m := by
    have col : (shortDoor a b u).paint ∘ s = tone (level H (shortIndex b j)) := by
      funext v
      obtain ⟨i,rfl⟩ := e.surjective v
      simp only [Function.comp_apply,sides,tone,level,lab]
      exact ok.1 a b i
    refine (profile_le_level slope x toneEq _ col).trans ?_
    rw [← ok.2 b,shortQ,← Fin.sum_univ_eq_sum_range]
    exact (Fintype.sum_equiv e _ _ (fun i ↦ by simp only [level,lab])).ge
  exact ⟨a,b,card,test checks.1,test checks.2.1,test checks.2.2.1,test checks.2.2.2⟩

theorem capped_pair {f g : Vector6} (hn : n = 7) (hf : Caps s f) (hg : Caps s g)
    (h12 : f .d12 + g .d12 = U1 n) (h21 : f .d21 + g .d21 = U1 n) :
    ∃ u v, f u + K (partSize s) (n-partSize s) 1 u v + g v < U1 n := by
  subst n
  rw [show U1 7 = 15 by decide] at h12 h21 ⊢
  obtain ⟨a,b,ca,X⟩ := hf
  obtain ⟨d,c,cd,Y⟩ := hg
  have ad : a = d := by
    cases a <;> cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at ca cd <;> first | rfl | omega
  subst d
  cases a
  · refine ⟨.d20,.d20,?_⟩
    change partSize s = 3 at ca
    rw [ca,show K 3 (7-3) 1 .d20 .d20 = 5 by decide]
    cases b <;> cases c <;> simp [shortDoor] at X Y <;> omega
  · refine ⟨.d02,.d02,?_⟩
    change partSize s = 4 at ca
    rw [ca,show K 4 (7-4) 1 .d02 .d02 = 5 by decide]
    cases b <;> cases c <;> simp [shortDoor] at X Y <;> omega

theorem one_rigidity (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (x y : Proper3 T) (ex : oppositeSum (profile s x) = U1 n)
    (ey : oppositeSum (profile s y) = U1 n)
    (p : profile s x .d12 + profile s y .d12 = U1 n)
    (q : profile s x .d21 + profile s y .d21 = U1 n) :
    MaxOne T ∨ ∃ u v, profile s x u + K (partSize s) (n-partSize s) 1 u v +
      profile s y v < U1 n := by
  by_cases good : MaxOne T
  · exact .inl good
  have bad (z : Proper3 T) (e : oppositeSum (profile s z) = U1 n) : HasRow z .short := by
    obtain ⟨_,row⟩ := (classify hn ht hs z e).resolve_left good
    exact (short_shape ht row).resolve_left good
  have short := bad x ex
  exact .inr (capped_pair short.1 (caps ht hs short) (caps ht hs (bad y ey)) p q)

theorem one_necessary (hn : 5 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (eq : F T s 1 = U1 n) : MaxOne T := by
  by_contra bad
  have pos : 0 < U1 n := by unfold U1; omega
  suffices F T s 1 ≤ U1 n-1 by omega
  apply F_le_iff.mpr
  intro x y
  let a := partSize s
  let b := n-partSize s
  obtain ⟨le,he⟩ := opposite (unmarked hn ht hs x) (unmarked hn ht hs y) a b
  by_cases hi : best a b 1 (profile s x) (profile s y) = U1 n
  · obtain ⟨i,j,k,l⟩ := he hi
    obtain ⟨u,v,hv⟩ := (one_rigidity hn ht hs x y i j k l).resolve_left bad
    exact Nat.le_sub_one_of_lt ((best_le a b 1 (profile s x) (profile s y) u v).trans_lt hv)
  exact Nat.le_sub_one_of_lt (lt_of_le_of_ne le hi)

end Cereceda.Unmarked
