module
public import MarkedTwo
public import SevenTwo
public import Partner

/-!
# Four simultaneous door costs for an unmarked median

Summing both pairs of competitor costs gives twice the sum of
|x| + [|x| ≤ 1]. At most one rank can lose two units.
Only rank distance two from the median can shorten for free.
-/
@[expose] public section
namespace Cereceda.ExchangeTwo
open Finset Median
variable {n k a o : ℕ} {z : ℕ → ℤ} {r : ℤ} {b : Bool} {f : Vector6}
variable {T : SimpleGraph (Fin n)} {h : Fin n → ℤ} {s : Fin n → Bool}

private def quad (t : ℤ) := |t/2| + |(t+1)/2| + |(t-2)/2| + |(t+3)/2|

private theorem quad_sum (n : ℕ) (z : ℕ → ℤ) (r : ℤ) :
    ∑ i ∈ range n, quad (z i-r) =
      bill n z r + bill n z (r-1) + bill n z (r+2) + bill n z (r-3) := by
  unfold quad bill
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
  simp only [sub_sub_eq_add_sub,sub_add_eq_sub_sub]
  simp_rw [show ∀ t : ℤ, t + 1 - r = t-r+1 by intros; omega,
    show ∀ t : ℤ, t + 3 - r = t-r+3 by intros; omega]

private theorem quad_bound (hn : 7 ≤ n) (hr : n%2 = 1) (hk : k=(n-1)/2)
    (mid : z k=r) (D : Display n a f z r b) (high : 2*M n+3 ≤ potential f) :
    ∑ i ∈ range n, quad (ramp k z i-r) ≤ (∑ i ∈ range n, quad (z i-r))+3 := by
  rw [quad_sum,quad_sum]
  have p := end_estimate (z := z) (a := r) (by omega) hk (by omega)
  have q := end_estimate (z := z) (a := r-3) (by omega) hk (by omega)
  rw [show r-3+2=r-1 by omega] at q
  rw [total_charge f b] at high
  have := charge_sum f b
  have := charge_sum f (!b)
  have := D.near0
  have := D.near1
  have := D.far0
  have := D.far1
  omega

private theorem quad_point {i : ℕ} (hz : Ordered n z) (hg : UnitGaps n z)
    (hk : k < n) (mid : z k = r) (hi : i < n) :
    quad (z i-r) ≤ quad (ramp k z i-r) ∧
    (quad (ramp k z i-r) ≤ quad (z i-r)+1 →
      z i = ramp k z i ∨ (i+2=k ∧ z i=r-1) ∨ (i=k+2 ∧ z i=r+1)) := by
  have bound : (ramp k z i ≤ z i ∧ z i ≤ r) ∨ (r ≤ z i ∧ z i ≤ ramp k z i) := by
    rcases le_total i k with e|e
    · have := hz i k e hk
      have := gap_length hg i k e hk
      unfold ramp
      omega
    · have := hz k i e hi
      have := gap_length hg k i e hi
      unfold ramp
      omega
  have form (x : ℤ) : quad x = 2*|x|+(if -1 ≤ x ∧ x ≤ 1 then 2 else 0) := by
    unfold quad
    simp only [← Int.natCast_natAbs]
    split <;> omega
  rw [form,form]
  simp only [← Int.natCast_natAbs,ramp] at bound ⊢
  split_ifs <;> omega

private theorem fixed_after (hn : 7 ≤ n) (hr : n%2 = 1) (hk : k=(n-1)/2)
    (hz : Ordered n z) (hg : UnitGaps n z)
    (mid : z k=r) (D : Display n a f z r b) (high : 2*M n+3 ≤ potential f)
    (ep : o=0 ∨ o+1=n) (bad : z o ≠ ramp k z o)
    (i : ℕ) (hi : i < n) (ne : i ≠ o) :
    z i = ramp k z i ∨ (i+2=k ∧ z i=r-1) ∨ (i=k+2 ∧ z i=r+1) := by
  have ho : o < n := by omega
  have p := quad_point hz hg (by omega : k < n) mid ho
  have q := quad_point hz hg (by omega : k < n) mid hi
  have deficit : quad (z o-r)+2 ≤ quad (ramp k z o-r) := by
    by_contra! no
    have := p.2 (by omega)
    omega
  have total := quad_bound hn hr hk mid D high
  have rest := sum_le_sum (s := ((range n).erase o).erase i)
    (fun j hj => (quad_point hz hg (by omega : k < n) mid
      (mem_range.mp (mem_of_mem_erase (mem_of_mem_erase hj)))).1)
  have om := mem_range.mpr ho
  have im := mem_erase.mpr ⟨ne,mem_range.mpr hi⟩
  rw [← add_sum_erase _ (fun j => quad (ramp k z j-r)) om,
    ← add_sum_erase _ (fun j => quad (z j-r)) om,
    ← add_sum_erase _ (fun j => quad (ramp k z j-r)) im,
    ← add_sum_erase _ (fun j => quad (z j-r)) im] at total
  exact q.2 (by omega)

private theorem no_triple (D : Display 7 a f z r b) (high : 2*M 7+3 ≤ potential f)
    (mid : z 3=r) (seq :
    (z 0=r-1 ∧ z 1=r-1 ∧ z 2=r-1 ∧ z 4=r+1 ∧ z 5=r+2 ∧ z 6=r+3) ∨
    (z 0=r-3 ∧ z 1=r-2 ∧ z 2=r-1 ∧ z 4=r+1 ∧ z 5=r+1 ∧ z 6=r+1)) : False := by
  rw [total_charge f b,show M 7=12 by rfl] at high
  rcases seq with ⟨u,v,w,x,y,t⟩|⟨u,v,w,x,y,t⟩
  · have h1 := D.near1
    have h2 := D.far1
    have := charge_le f b true
    have := charge_le f (!b) true
    norm_num [bill,sum_range_succ,u,v,w,x,y,t,mid] at h1 h2
    simp only [← Int.natCast_natAbs] at h1 h2
    omega
  · have h1 := D.near0
    have h2 := D.far0
    have := charge_le f b false
    have := charge_le f (!b) false
    norm_num [bill,sum_range_succ,u,v,w,x,y,t,mid] at h1 h2
    omega

private theorem seven_case {T : SimpleGraph (Fin 7)} {h : Fin 7 → ℤ}
    (hh : Height.Slope T h) (e : Equiv.Perm (Fin 7)) (he : ∀ i : Fin 7, z i = h (e i))
    (hz : Ordered 7 z) (hg : UnitGaps 7 z)
    (mid : z 3=r) (D : Display 7 a f z r b) (high : 2*M 7+3 ≤ potential f)
    (ep : o=0 ∨ o+1=7) (bad : z o ≠ ramp 3 z o)
    (exc : ¬(z 1 = ramp 3 z 1 ∧ z 5 = ramp 3 z 5)) :
    ¬Fork T ∧ toll 7 a b = 4 ∧ Both f b 10 ∧ d f (!b) ≤ 8 := by
  have fixed := fixed_after (by decide : 7 ≤ 7) (by decide) (by decide : 3=(7-1)/2)
    hz hg mid D high ep bad
  have j := fixed 1 (by decide) (by omega)
  have k := fixed 2 (by decide) (by omega)
  have l := fixed 4 (by decide) (by omega)
  have m := fixed 5 (by decide) (by omega)
  have p := hz 0 1 (by decide) (by decide)
  have q := hz 5 6 (by decide) (by decide)
  have v := hg 0 (by decide)
  have w := hg 5 (by decide)
  have s := no_triple D high mid
  have seq : (z 0=r-3 ∧ z 1=r-2 ∧ z 2=r-1 ∧ z 4=r+1 ∧ z 5=r+1 ∧ z 6=r+2) ∨
      (z 0=r-2 ∧ z 1=r-1 ∧ z 2=r-1 ∧ z 4=r+1 ∧ z 5=r+2 ∧ z 6=r+3) := by
    clear * - s ep j k l m p q v w fixed exc mid
    rcases show o = 0 ∨ o = 6 by omega with eq|eq
    · subst o
      have x := fixed 6 (by decide) (by decide)
      norm_num [ramp] at j k l m v w x exc
      by_cases eq : z 0=r-1
      · exact False.elim (s (Or.inl (by omega)))
      right
      omega
    · subst o
      have x := fixed 0 (by decide) (by decide)
      norm_num [ramp] at j k l m v w x exc
      by_cases eq : z 6=r+1
      · exact False.elim (s (Or.inr (by omega)))
      left
      omega
  obtain ⟨nf,sz,u⟩ := two_seven hh e he D mid seq
  refine ⟨nf,sz,u,?_⟩
  unfold d
  rcases seq with ⟨u,v,w,x,y,t⟩|⟨u,v,w,x,y,t⟩
  · have p := D.far0
    norm_num [bill,sum_range_succ,u,v,w,x,y,t,mid] at p
    omega
  · have p := D.far1
    norm_num [bill,sum_range_succ,u,v,w,x,y,t,mid] at p
    simp only [← Int.natCast_natAbs] at p
    omega

private theorem cap {L R : ℕ} (u : Both f b L) (v : 2*d f (!b) ≤ R) :
    potential f ≤ L+R+1 := by
  rw [total_charge f b]
  have := charge_sum f b
  have := u true
  have := u false
  have p := charge_le f (!b) false
  have q := charge_le f (!b) true
  unfold d at v
  omega

def CommonSide (n a : ℕ) (f : Vector6) :=
  ∃ c, toll n a c = n/2+(n/2)%2 ∧ Both f c (M n)

def SpecialSide (n a : ℕ) (f : Vector6) :=
  ∃ c, toll n a c = n/2 ∧ 2*d f c+2 ≤ M n ∧ 2*d f (!c) ≤ M n+4

def Cases (T : SimpleGraph (Fin n)) (a : ℕ) (f : Vector6) :=
  (CommonSide n a f ∧ potential f ≤ 2*M n+3 ∧ (Fork T → ∀ c, 2*d f c ≤ M n+2)) ∨
  (n%4=3 ∧ Fork T ∧ SpecialSide n a f)

private theorem dent_of_inner (hn : 7 ≤ n) (hr : n%2 = 1) (hk : k=(n-1)/2)
    (hz : Ordered n z) (hg : UnitGaps n z)
    (mid : z k=r) (D : Display n a f z r b) (high : 2*M n+3 ≤ potential f)
    (ep : o=0 ∨ o+1=n) (bad : z o ≠ ramp k z o)
    (inner : z 1 = ramp k z 1 ∧ z (n-2) = ramp k z (n-2)) : Dent n k z o := by
  refine ⟨ep,?_,?_⟩
  · have h0 := hz 0 1 (by omega) (by omega)
    have h1 := hz (n-2) (n-1) (by omega) (by omega)
    have v := hg 0 (by omega)
    have w := hg (n-2) (by omega)
    rw [show n-2+1=n-1 by omega] at w
    norm_num at v
    clear * - hn ep inner h0 h1 v w bad
    unfold ramp at *
    rcases show o=0 ∨ o=n-1 by omega with eq|eq <;> subst o <;> split <;> omega
  intro i hi ne
  rcases fixed_after hn hr hk hz hg mid D high ep bad i hi ne with h|h|h
  · exact h
  all_goals exact straight_inside hg (by omega) inner.1 inner.2 i (by omega) (by omega)

private theorem central_cases (hn : 7 ≤ n) (hr : n%2 = 1) (hk : k=(n-1)/2)
    (ht : T.IsTree) (hh : Height.Slope T h)
    (e : Equiv.Perm (Fin n)) (he : ∀ i : Fin n, z i = h (e i))
    (hz : Ordered n z) (hg : UnitGaps n z)
    (mid : z k=r) (D : Display n a f z r b) (high : 2*M n+3 ≤ potential f)
    (bad : ¬∀ i, i<n → z i = ramp k z i) (other : ¬MaxTwo T) : Cases T a f := by
  obtain ⟨o,ep,dist⟩ : ∃ i, (i=0 ∨ i+1=n) ∧ z i ≠ ramp k z i := by
    by_cases h0 : z 0 = ramp k z 0
    · exact ⟨n-1,Or.inr (by omega),fun e => bad (straight hg (by omega) h0 e)⟩
    exact ⟨0,Or.inl rfl,h0⟩
  by_cases inner : z 1 = ramp k z 1 ∧ z (n-2) = ramp k z (n-2)
  · have dent := dent_of_inner hn hr hk hz hg mid D high ep dist inner
    have fork := dent_fork hn ht hh e he dent
    have h4 : n%4=3 := by
      have hnot : n%4 ≠ 1 := fun h => other (Or.inr ⟨h,fork⟩)
      omega
    have size := dent_size hn hr hk D dent
    exact Or.inr ⟨h4,fork,b,by split at size <;> omega,
      central_prices hn hr hk mid D dent⟩
  have n7 : n=7 := by
    have left := fixed_after hn hr hk hz hg mid D high ep dist 1 (by omega) (by omega)
    have right := fixed_after hn hr hk hz hg mid D high ep dist (n-2) (by omega) (by omega)
    omega
  subst n
  have e3 : k=3 := by omega
  clear hk
  subst k
  obtain ⟨nf,sz,u,v⟩ := seven_case hh e he hz hg mid D high ep dist inner
  have pc := cap (R := 16) u (by omega)
  refine Or.inl ⟨⟨b,sz,fun j => ?_⟩,pc,fun h => False.elim (nf h)⟩
  have := u j
  rw [show M 7=12 by rfl]
  omega

theorem high_cases (hn : 7 ≤ n) (hr : n%2=1) (ht : T.IsTree) (hs : SplitSide T s)
    (bad : ¬MaxTwo T) (x : Proper3 T) (ph : 2*M n+3 ≤ potential (profile s x)) :
    Cases T (partSize s) (profile s x) := by
  obtain ⟨h,_,hh,_,_,hx,_⟩ := Height.tree_lifts ht x.property x.property
  obtain ⟨e,z,hz,he⟩ := sorted_heights h
  have hg := connected_gaps ht.connected hh hz e he
  let k := (n-1)/2
  obtain ⟨r,b,lo,hi,D⟩ := presentation ht hs hh x hx e he k
  have not_full : ¬∀ i, i<n → z i = ramp k z i :=
    fun full => bad (Or.inl (path_of_straight (by omega) ht.connected hh e he full))
  by_cases mid : z k = r
  · exact central_cases hn hr rfl ht hh e he hz hg mid D ph not_full bad
  have m : z k = r+1 ∨ z k = r+2 := by omega
  have low := (le_add_of_nonneg_right (by decide : (0:ℤ) ≤ 1)).trans (display_loss D ph)
  obtain ⟨c,sz,p⟩ := marked_both hn hr rfl hz hg m D not_full low
  have lim := marked_bounds hn hr rfl hz hg m D not_full low
  have pc := cap p (lim (!c))
  exact Or.inl ⟨⟨c,by omega,p⟩,by omega, fun _ => lim⟩


theorem partner_extract {n a : ℕ} {f g : Vector6} {b : Bool}
    (hr : n%4=3) (ha : a ≤ n) (hb : toll n a b = n/2) (lo : 2*d f b+2 ≤ M n)
    (up : 2*d f (!b) ≤ M n+4) (hi : U2 n ≤ best a (n-a) 2 f g) :
    M n+4 ≤ 2*d g b ∧ M n ≤ 2*d g (!b)+4 ∧
    (potential g ≤ 2*M n+2 → ∀ c, g (opt c false) ≠ g (opt c true)) := by
  have hb' : toll n a (!b) = n/2+1 := by
    cases b <;> simp [toll] at hb ⊢ <;> omega
  have l := via_min ha f g b b
  have r := via_min ha f g (!b) (!b)
  rw [crossing_self,hb] at l
  rw [crossing_self,hb'] at r
  unfold U2 at hi
  refine ⟨by omega,by omega,?_⟩
  intro low
  have bound (c : Bool) (eq : g (opt c false) = g (opt c true)) :
      2*best a (n-a) 2 f g ≤ 2*d g c + 2*d f c + 2*toll n a c := by
    have both : Both g c (2*d g c) := by
      intro i
      cases i <;> simp [d,eq]
    have p := via_both ha f c both
    rw [crossing_self] at p
    have := swap_le n a f g
    omega
  have key (c : Bool) : charge g c =
      2*d g c + if g (opt c false) = g (opt c true) then 0 else 1 := rfl
  rw [total_charge g b,key,key] at low
  intro c eq
  have p := bound b
  have q := bound (!b)
  have either : c=b ∨ c=(!b) := by cases b <;> cases c <;> decide
  rcases either with rfl|rfl <;> split_ifs at low <;> omega

theorem both_lt {n a : ℕ} {f g : Vector6} {b : Bool} (_hr : n%2=1)
    (ha : a ≤ n) (hb : toll n a b ≤ n/2+1)
    (hf : Both f b (M n)) (hg : Both g b (M n)) : best a (n-a) 2 f g < U2 n := by
  have v := via_both ha g b hf
  rw [crossing_self] at v
  have w := hg false
  unfold d at v
  unfold U2
  omega

private theorem toll_inj (hr : n%2=1) (ha : a ≤ n) {b c : Bool}
    (eq : toll n a b = toll n a c) : b=c := by
  cases b <;> cases c <;> simp [toll] at eq ⊢ <;> omega

private theorem special_impossible (hn : 7 ≤ n) (hr : n%4=3)
    (ht : T.IsTree) (hs : SplitSide T s) (other : ¬MaxTwo T) (fk : Fork T)
    (x y : Proper3 T) (sx : SpecialSide n (partSize s) (profile s x))
    (t : 2*M n+2 ≤ potential (profile s y))
    (hi : U2 n ≤ best (partSize s) (n-partSize s) 2 (profile s x) (profile s y)) : False := by
  obtain ⟨b,sz,lo,up⟩ := sx
  obtain ⟨big,small,unique⟩ := partner_extract hr (part_le s) sz lo up hi
  by_cases low : potential (profile s y) ≤ 2*M n+2
  · exact low_not_partner hn hr ht hs (fun e => other (Or.inl e)) y b sz big small
      t low (unique low)
  rcases high_cases hn (by omega) ht hs other y (by omega) with ⟨_,_,p⟩|⟨_,_,c,sz',lo',_⟩
  · have := p fk b
    omega
  have e := toll_inj (by omega : n%2=1) (part_le s) (sz.trans sz'.symm)
  subst c
  omega

theorem odd_two_lt (hn : 7 ≤ n) (hr : n%2=1) (ht : T.IsTree) (hs : SplitSide T s)
    (other : ¬MaxTwo T) : F T s 2 < U2 n := by
  apply Nat.lt_of_le_pred (by unfold U2; omega)
  rw [Nat.pred_eq_sub_one]
  apply F_le_iff.mpr
  intro x y
  have np : ¬Path T := fun e => other (Or.inl e)
  have px := potential_le (regular_nonpath (by omega) ht hs x np)
  have py := potential_le (regular_nonpath (by omega) ht hs y np)
  by_contra! bad
  have hi : U2 n ≤ best (partSize s) (n-partSize s) 2 (profile s x) (profile s y) := by omega
  have rev := hi.trans (swap_le _ _ _ _)
  have ha := part_le s
  have ps : 4*M n+6 ≤ potential (profile s x) + potential (profile s y) := by
    have := two_average (profile s x) (profile s y) (partSize s) (n-partSize s)
    unfold U2 at hi
    omega
  have special (u v : Proper3 T) (area : 2*M n+2 ≤ potential (profile s v))
      (best' : U2 n ≤ best (partSize s) (n-partSize s) 2 (profile s u) (profile s v))
      (p : 2*M n+3 ≤ potential (profile s u)) :
      CommonSide n (partSize s) (profile s u) ∧ potential (profile s u) ≤ 2*M n+3 := by
    rcases high_cases hn hr ht hs other u p with ⟨c,y,_⟩|⟨h4,fk,sp⟩
    · exact ⟨c,y⟩
    exact False.elim (special_impossible hn h4 ht hs other fk u v sp area best')
  have left := special x y (by omega) hi
  have right := special y x (by omega) rev
  have low : 2*M n+3 ≤ potential (profile s x) := by
    by_contra! no
    have := (right (by omega)).2
    omega
  obtain ⟨⟨b,sz,hb⟩,cx⟩ := left low
  obtain ⟨⟨c,sz',hc⟩,_⟩ := right (by omega)
  have eq := toll_inj hr ha (sz.trans sz'.symm)
  subst c
  exact (both_lt (b := b) hr ha (by omega) hb hc).not_ge hi

/-- Equality with the two-colour upper envelope forces a path, or a fork
whose order is congruent to one modulo four. -/
theorem sharp_two_lt (hn : 6 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (bad : ¬MaxTwo T) : F T s 2 < U2 n := by
  by_cases hr : n%2=0
  · exact even_two_lt hn hr ht hs (fun h => bad (Or.inl h))
  exact odd_two_lt (by omega) (by omega) ht hs bad

end Cereceda.ExchangeTwo
