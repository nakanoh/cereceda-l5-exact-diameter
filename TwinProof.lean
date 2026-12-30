module
public import SixTables
@[expose] public section
namespace Cereceda.TwinProof
open Height SimpleGraph Finset
variable {n k b : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool}

abbrev Cell (k b : ℕ) := Unit ⊕ Unit ⊕ Unit ⊕ Fin k ⊕ Fin k ⊕ Fin b

def rows {A : Type} (z a c : A) (l r : Fin k → A) (d : Fin b → A) : Cell k b → A :=
  Sum.elim (fun _ ↦ z) (Sum.elim (fun _ ↦ a) (Sum.elim (fun _ ↦ c)
    (Sum.elim l (Sum.elim r d))))

def idx : Cell k b → ℕ :=
  rows 0 1 2 (fun i ↦ i.val+3) (fun i ↦ k+3+i.val) (fun i ↦ 2*k+3+i.val)

def part : Cell k b → Bool :=
  rows true false false (fun _ ↦ true) (fun _ ↦ true) (fun _ ↦ false)

abbrev root : Cell k b := .inl ()
abbrev left : Cell k b := .inr (.inl ())
abbrev right : Cell k b := .inr (.inr (.inl ()))
abbrev L (i : Fin k) : Cell k b := .inr (.inr (.inr (.inl i)))
abbrev R (i : Fin k) : Cell k b := .inr (.inr (.inr (.inr (.inl i))))
abbrev E (i : Fin b) : Cell k b := .inr (.inr (.inr (.inr (.inr i))))

lemma index_lt (hn : n = 2*k+3+b) (i : Cell k b) : idx i < n := by
  rcases i with _|_|_|i|i|i <;> simp [idx,rows] <;> omega

lemma injective_idx (k b : ℕ) : Function.Injective (idx (k := k) (b := b)) := by
  rintro (_|_|_|i|i|i) (_|_|_|j|j|j) h <;> simp [idx,rows] at h ⊢ <;> omega

def num (hn : n = 2*k+3+b) (i : Cell k b) : Fin n := ⟨idx i,index_lt hn i⟩

noncomputable def index (hn : n = 2*k+3+b) : Cell k b ≃ Fin n :=
  Equiv.ofBijective (num hn) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ e ↦ injective_idx k b (congrArg Fin.val e),by simp [Cell];omega⟩)

structure Frame (T : SimpleGraph (Fin n)) (k b : ℕ) where
  p : Cell k b ≃ Fin n
  adj : ∀ i j, T.Adj (p i) (p j) ↔
    (idx i < idx j ∧ twinParent k (idx j) = idx i) ∨
    (idx j < idx i ∧ twinParent k (idx i) = idx j)

noncomputable def frame (hn : n = 2*k+3+b) (f : T ≃g parentGraph n (twinParent k)) :
    Frame T k b where
  p := (index hn).trans f.symm.toEquiv
  adj := by
    intro i j
    change T.Adj (f.symm (index hn i)) (f.symm (index hn j)) ↔ _
    rw [f.symm.map_adj_iff]
    rfl

variable (F : Frame T k b)
def side (F : Frame T k b) (i : Fin n) : Bool := part (F.p.symm i)

@[simp] lemma side_p (i : Cell k b) : side F (F.p i) = part i := by simp [side]

lemma sum_cells (g : Fin n → ℕ) :
    (∑ i, g i) = g (F.p root) + (g (F.p left) + (g (F.p right) +
      ((∑ i : Fin k, g (F.p (L i))) + ((∑ i : Fin k, g (F.p (R i))) +
      (∑ i : Fin b, g (F.p (E i))))))) := by
  rw [← Equiv.sum_comp F.p g]
  simp only [Cell,Fintype.sum_sum_type,Fintype.sum_unique]

lemma part_size : partSize (side F) = 2*k+1 := by
  unfold partSize
  have h := sum_boole (R := ℕ) (fun i ↦ side F i = true) univ
  simp only [Nat.cast_id] at h
  rw [← h,sum_cells F]
  simp [root,left,right,L,R,E,part,rows]
  omega

def par : Cell k b → Cell k b :=
  rows root root root (fun _ ↦ left) (fun _ ↦ right) (fun _ ↦ root)

lemma par_num (i : Cell k b) : idx (par i) = twinParent k (idx i) := by
  rcases i with _|_|_|i|i|i <;> simp only [idx,par,rows,left,right,root,Sum.elim_inl,Sum.elim_inr,twinParent] <;> grind

lemma edge (i : Cell k b) (hi : i ≠ root) : T.Adj (F.p (par i)) (F.p i) := by
  apply (F.adj _ _).mpr
  refine .inl ⟨?_,(par_num _).symm⟩
  rcases i with _|_|_|i|i|i <;> simp [idx,par,rows,left,right,root] at hi ⊢; omega

lemma of_edge (P : Fin n → Fin n → Prop) (sym : ∀ i j, P i j → P j i)
    (h : ∀ i, i ≠ root → P (F.p (par i)) (F.p i)) : ∀ i j, T.Adj i j → P i j := by
  have localH {i j : Cell k b} (hij : idx i < idx j ∧ twinParent k (idx j) = idx i) :
      P (F.p i) (F.p j) := by
    have eq : par j = i := injective_idx k b ((par_num j).trans hij.2)
    have ne : j ≠ root := by
      intro he
      rw [he] at hij
      exact Nat.not_lt_zero _ hij.1
    rw [← eq]
    exact h j ne
  intro i j e
  obtain ⟨i,rfl⟩ := F.p.surjective i
  obtain ⟨j,rfl⟩ := F.p.surjective j
  rcases (F.adj i j).mp e with a|a
  · exact localH a
  · exact sym _ _ (localH a)

lemma split_side : SplitSide T (side F) := by
  apply of_edge F (fun i j ↦ side F i ≠ side F j) (fun _ _ ↦ Ne.symm)
  intro i hi
  rw [side_p,side_p]
  rcases i with _|_|_|i|i|i <;> simp [part,par,rows,left,right,root] at hi ⊢

lemma basic_edges :
    T.Adj (F.p root) (F.p left) ∧ T.Adj (F.p root) (F.p right) ∧
    (∀ i : Fin k, T.Adj (F.p left) (F.p (L i))) ∧
    (∀ i : Fin k, T.Adj (F.p right) (F.p (R i))) ∧
    (∀ i : Fin b, T.Adj (F.p root) (F.p (E i))) :=
  ⟨edge F left (by simp [left,root]),edge F right (by simp [right,root]),
    fun i ↦ edge F (L i) (by simp [L,root]),fun i ↦ edge F (R i) (by simp [R,root]),
    fun i ↦ edge F (E i) (by simp [E,root])⟩

def gate (F : Frame T k b) (a c : ℤ) (i : Fin n) : ℤ :=
  if side F i then a else c

lemma gate_slope {a c : ℤ} (h : a = c+1 ∨ c = a+1) : Slope T (gate F a c) := by
  intro i j e
  have hne := split_side F i j e
  unfold gate
  cases hi : side F i <;> cases hj : side F j <;> simp [hi,hj] at hne ⊢ <;> omega

lemma aligned {h : Fin n → ℤ} (hh : Slope T h) (a c : ℤ)
    (ha : (a - h (F.p root)) % 2 = 0) (hc : (c - h (F.p root)) % 2 = 1) :
    Parity h (gate F a c) := by
  obtain ⟨h1,h2,l,r,d⟩ := basic_edges F
  have := hh h1
  have := hh h2
  intro i
  obtain ⟨i,rfl⟩ := F.p.surjective i
  unfold gate
  rw [side_p]
  rcases i with _|_|_|i|i|i
  · change h (F.p root) % 2 = a % 2; omega
  · change h (F.p left) % 2 = c % 2; omega
  · change h (F.p right) % 2 = c % 2; omega
  · change h (F.p (L i)) % 2 = a % 2; have := hh (l i); omega
  · change h (F.p (R i)) % 2 = a % 2; have := hh (r i); omega
  · change h (F.p (E i)) % 2 = c % 2; have := hh (d i); omega

def tax (a b x : ℤ) := (x-a).natAbs + (x-b).natAbs

private lemma estimate (h : Fin n → ℤ) (a c x y : ℤ) (p q t : ℕ)
    (main : tax a x (h (F.p root)) + (tax c y (h (F.p left)) + tax c y (h (F.p right))) +
      (k*p + (k*q + b*t)) ≤ 4*n-2)
    (l : ∀ i, tax a x (h (F.p (L i))) ≤ p)
    (r : ∀ i, tax a x (h (F.p (R i))) ≤ q)
    (d : ∀ i, tax c y (h (F.p (E i))) ≤ t) :
    cost h (gate F a c) + cost h (gate F x y) ≤ 4*n-2 := by
  have ub {z : ℕ} (f : Fin z → ℕ) (w : ℕ) (h : ∀ i, f i ≤ w) : (∑ i, f i) ≤ z*w := by
    simpa using sum_le_card_nsmul univ f w (fun i _ ↦ h i)
  have hl := ub _ _ l
  have hr := ub _ _ r
  have he := ub _ _ d
  unfold cost
  rw [← sum_add_distrib,sum_cells F]
  simp only [gate,side_p,part,root,left,right,L,R,E,rows,Sum.elim_inl,Sum.elim_inr,
    ite_true,Bool.false_eq_true,ite_false]
  simp only [tax,root,left,right,L,R,E] at hl hr he main
  omega

private lemma one_dist {h : Fin n → ℤ} (hh : Slope T h) (a c : ℤ) (u : Door)
    (ha : (a - h (F.p root)) % 2 = 0) (hc : (c - h (F.p root)) % 2 = 1)
    (hd : a=c+1 ∨ c=a+1) (ia : a%3=u.left) (ic : c%3=u.right) :
    2 * profile (side F) (T := T) ⟨tone h,proper hh⟩ u ≤ cost h (gate F a c) := by
  have eq : tone (gate F a c) = u.paint ∘ side F := by
    funext i
    apply Fin.ext
    simp only [Function.comp_apply,gate,tone]
    cases side F i <;> simp [Door.paint,ia,ic]
  have hp := aligned F hh a c ha hc
  have even : cost h (gate F a c) % 2 = 0 := by
    unfold cost
    generalize (univ : Finset (Fin n)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi]
      have := hp i
      omega
  have hreach := Height.realize (m := cost h (gate F a c) / 2)
    hh (gate_slope F hd) hp (by omega)
  rw [eq] at hreach
  have hn := Nat.sInf_le (s := {m | ReachableIn T (tone h) (u.paint ∘ side F) m}) hreach
  unfold profile dist3
  exact (Nat.mul_le_mul_left 2 hn).trans (by omega)

private lemma combine {h : Fin n → ℤ} (hh : Slope T h) (a c x y : ℤ)
    (ha : (a-h (F.p root))%2 = 0) (hc : (c-h (F.p root))%2 = 1)
    (hx : (x-h (F.p root))%2 = 0) (hy : (y-h (F.p root))%2 = 1)
    (hd : a=c+1 ∨ c=a+1) (he : x=y+1 ∨ y=x+1)
    (ia : a%3=1) (ic : c%3=2) (ix : x%3=2) (iy : y%3=1)
    (ub : cost h (gate F a c) + cost h (gate F x y) ≤ 4*n-2) :
    oppositeSum (profile (side F) (T := T) ⟨tone h,proper hh⟩) ≤ 2*n-1 := by
  have := one_dist F hh a c .d12 ha hc hd ia ic
  have := one_dist F hh x y .d21 hx hy he ix iy
  unfold oppositeSum
  omega

set_option maxHeartbeats 4000000 in
theorem sum_cap (ht : T.IsTree) (hb : b ≤ 1) (hn : n = 2*k+3+b) (X : Proper3 T) :
    oppositeSum (profile (side F) X) ≤ 2*n-1 := by
  obtain ⟨h,_,hh,_,_,hc,_⟩ := tree_lifts ht X.property X.property
  have he : X = ⟨tone h,proper hh⟩ := Subtype.ext hc.symm
  rw [he]
  obtain ⟨h1,h2,l,r,d⟩ := basic_edges F
  let z := h (F.p root)
  have vl : h (F.p left) = z+1 ∨ h (F.p left) = z-1 := by have := hh h1; unfold z; omega
  have vr : h (F.p right) = z+1 ∨ h (F.p right) = z-1 := by have := hh h2; unfold z; omega
  have h₀ : h (F.p root) = z := rfl
  have hz : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases hz with hz|hz|hz
  · refine combine F hh (z-2) (z-1) (z+2) (z+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    refine estimate F h (z-2) (z-1) (z+2) (z+1) 4 4 2 ?_ ?_ ?_ ?_
    · unfold tax; omega
    · intro i; have := hh (l i); unfold tax; omega
    · intro i; have := hh (r i); unfold tax; omega
    · intro i; have := hh (d i); unfold tax; omega
  · rcases vl with vl|vl <;> rcases vr with vr|vr
    · refine combine F hh z (z+1) (z+4) (z+3) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
      refine estimate F h z (z+1) (z+4) (z+3) 4 4 6 ?_ ?_ ?_ ?_
      · unfold tax; omega
      · intro i; have := hh (l i); unfold tax; omega
      · intro i; have := hh (r i); unfold tax; omega
      · intro i; have := hh (d i); unfold tax; omega
    · refine combine F hh z (z+1) (z-2) (z-3) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
      refine estimate F h z (z+1) (z-2) (z-3) 6 2 4 ?_ ?_ ?_ ?_
      · unfold tax; omega
      · intro i; have := hh (l i); unfold tax; omega
      · intro i; have := hh (r i); unfold tax; omega
      · intro i; have := hh (d i); unfold tax; omega
    · refine combine F hh z (z+1) (z-2) (z-3) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
      refine estimate F h z (z+1) (z-2) (z-3) 2 6 4 ?_ ?_ ?_ ?_
      · unfold tax; omega
      · intro i; have := hh (l i); unfold tax; omega
      · intro i; have := hh (r i); unfold tax; omega
      · intro i; have := hh (d i); unfold tax; omega
    · refine combine F hh z (z+1) (z-2) (z-3) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
      refine estimate F h z (z+1) (z-2) (z-3) 2 2 4 ?_ ?_ ?_ ?_
      · unfold tax; omega
      · intro i; have := hh (l i); unfold tax; omega
      · intro i; have := hh (r i); unfold tax; omega
      · intro i; have := hh (d i); unfold tax; omega
  · rcases vl with vl|vl <;> rcases vr with vr|vr
    · refine combine F hh (z+2) (z+3) z (z-1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
      refine estimate F h (z+2) (z+3) z (z-1) 2 2 4 ?_ ?_ ?_ ?_
      · unfold tax; omega
      · intro i; have := hh (l i); unfold tax; omega
      · intro i; have := hh (r i); unfold tax; omega
      · intro i; have := hh (d i); unfold tax; omega
    · refine combine F hh (z+2) (z+3) z (z-1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
      refine estimate F h (z+2) (z+3) z (z-1) 2 6 4 ?_ ?_ ?_ ?_
      · unfold tax; omega
      · intro i; have := hh (l i); unfold tax; omega
      · intro i; have := hh (r i); unfold tax; omega
      · intro i; have := hh (d i); unfold tax; omega
    · refine combine F hh (z+2) (z+3) z (z-1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
      refine estimate F h (z+2) (z+3) z (z-1) 6 2 4 ?_ ?_ ?_ ?_
      · unfold tax; omega
      · intro i; have := hh (l i); unfold tax; omega
      · intro i; have := hh (r i); unfold tax; omega
      · intro i; have := hh (d i); unfold tax; omega
    · refine combine F hh (z-4) (z-3) z (z-1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
      refine estimate F h (z-4) (z-3) z (z-1) 4 4 6 ?_ ?_ ?_ ?_
      · unfold tax; omega
      · intro i; have := hh (l i); unfold tax; omega
      · intro i; have := hh (r i); unfold tax; omega
      · intro i; have := hh (d i); unfold tax; omega

def pattern (F : Frame T k b) (x : ℤ) (i : Fin n) :=
  rows 0 (-1) 1 (fun _ ↦ x) (fun _ ↦ 2) (fun _ ↦ 1) (F.p.symm i)

lemma pattern_slope (x : ℤ) (hx : x = -2 ∨ x = 0) : Slope T (pattern F x) := by
  apply of_edge F (fun i j ↦ pattern F x i = pattern F x j + 1 ∨ pattern F x j = pattern F x i + 1)
    (fun _ _ h ↦ h.symm)
  intro i hi
  simp only [pattern,Equiv.symm_apply_apply]
  rcases i with _|_|_|i|i|i <;>
    simp [rows,par,root,left,right] at hi ⊢; omega

lemma pattern_side (x : ℤ) (hx : x = -2 ∨ x = 0) : SixLevels.FitsSide (side F) (pattern F x) := by
  intro i
  obtain ⟨i,rfl⟩ := F.p.surjective i
  simp only [pattern,Equiv.symm_apply_apply,side_p]
  rcases i with _|_|_|i|i|i <;> simp [part,rows]; omega

lemma twin_census : SixLevels.Census (pattern F (-2)) k 1 1 (1+b) k 0 := by
  intro f
  rw [sum_cells F]
  simp [pattern,rows,root,left,right,L,R,E,add_mul]
  omega

lemma special_census : SixLevels.Census (pattern F 0) 0 1 (k+1) (1+b) k 0 := by
  intro f
  rw [sum_cells F]
  simp [pattern,rows,root,left,right,L,R,E,add_mul]
  omega

include F in
lemma base_cap (ht : T.IsTree) (hb : b ≤ 1) (hn : n = 2*k+3+b) : base T ≤ 2*n := by
  apply (Height.base_le_zero ht (split_side F)).trans
  apply F_le_iff.mpr
  intro x y
  have ax := sum_cap F ht hb hn x
  have ay := sum_cap F ht hb hn y
  let a := partSize (side F)
  have lo := best_le a (n-a) 0 (profile (side F) x) (profile (side F) y) .d12 .d12
  have hi := best_le a (n-a) 0 (profile (side F) x) (profile (side F) y) .d21 .d21
  simp [K,slot,Door.left,Door.right] at lo hi
  unfold oppositeSum at ax ay
  change best a (n-a) 0 _ _ ≤ 2*n
  omega

theorem profiles (ht : T.IsTree) (hk : 1 ≤ k) (hb : b ≤ 1) (hn : n = 2*k+3+b)
    (tw : Twin T) : LowerProfiles T (side F) := by
  refine ⟨fun _ no ↦ (no tw).elim, ?_⟩
  intro _ _
  refine ⟨k,2+b,hk,by omega,by omega,part_size F,by omega,?_,?_,sum_cap F ht hb hn,
    base_cap F ht hb hn⟩
  · exact SixLevels.twin_vec ht (split_side F) (pattern_slope F (-2) (.inl rfl))
      (pattern_side F (-2) (.inl rfl)) hk hb (twin_census F)
  · rw [show 2+b-2=b by omega]
    exact SixLevels.special_vec ht (split_side F) (pattern_slope F 0 (.inr rfl))
      (pattern_side F 0 (.inr rfl)) hk hb (special_census F)

theorem lower_profiles (ht : T.IsTree) (tw : Twin T) :
    ∃ s, SplitSide T s ∧ LowerProfiles T s := by
  obtain ⟨k,b,hk,hb,hn,⟨f⟩⟩ := tw
  let J := frame hn f
  exact ⟨_,split_side J,profiles J ht hk hb hn ⟨k,b,hk,hb,hn,⟨f⟩⟩⟩

theorem one_exact (ht : T.IsTree) (tw : Twin T) : Diameter T 1 (2*n) := by
  obtain ⟨k,b,hk,hb,hn,⟨f⟩⟩ := tw
  let J := frame hn f
  let t := side J
  have hs : SplitSide T t := split_side J
  have diam := tree_score (by omega) ht (le_refl 1) hs
  have a := base_cap J ht hb hn
  have cap : Cereceda.F T t 1 ≤ 2*n-1 := one_upper (sum_cap J ht hb hn)
  obtain ⟨x,y,hx,hy⟩ := SixLevels.special_vec ht hs (pattern_slope J 0 (.inr rfl))
      (pattern_side J 0 (.inr rfl)) hk hb (special_census J)
  have lower := cost_le_F t 1 x y
  have sz : partSize t = 2*k+1 := part_size J
  rw [hx,hy,sz,show n-(2*k+1)=2+b by omega] at lower
  have exactVal := special_value hk hb
  have ge : Cereceda.F T t 1 + 1 = 2*n := by omega
  have he := exact_exception (x := values T t) a ge
  rw [he] at diam
  simpa [low,H] using diam

end Cereceda.TwinProof
