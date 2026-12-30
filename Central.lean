module
public import Spread

/-! # Common gates for arbitrary endpoints
Translate one lift by a multiple of six, then round the midpoint of the
two means to the nearest integer. Both roundings are Euclidean divisions. -/
@[expose] public section
namespace Cereceda.Spread
open Finset Height Median
variable {n : ℕ} {T : SimpleGraph (Fin n)} {h k : Fin n → ℤ} {s : Fin n → Bool}

theorem nearest (a b : ℤ) (p : 0 < b) :
    ∃ q : ℤ, -b ≤ a-2*b*q ∧ a-2*b*q ≤ b := by
  refine ⟨(a+b)/(2*b),?_⟩
  have eq := Int.emod_add_mul_ediv (a+b) (2*b)
  have neg := Int.emod_nonneg (a+b) (show 2*b ≠ 0 by omega)
  have sm := Int.emod_lt_of_pos (a+b) (show 0 < 2*b by omega)
  omega

theorem round (a b N : ℤ) (p : 0 < N) :
    ∃ q m : ℤ, (a-N*m)^2+(b+N*(6*q)-N*m)^2 ≤ 5*N^2 := by
  obtain ⟨q,l,u⟩ := nearest (a-b) (3*N) (by omega)
  obtain ⟨m,l',u'⟩ := nearest (a+b+N*(6*q)) N p
  refine ⟨q,m,?_⟩
  linarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l),
    mul_nonneg (sub_nonneg.mpr u') (sub_nonneg.mpr l')]

theorem average (hn : 2 ≤ n) (hc : T.Connected) (hh : Slope T h) (hk : Slope T k)
    {m : ℤ} (bd : ((∑ v, h v)-n*m)^2+((∑ v, k v)-n*m)^2 ≤ 5*(n:ℤ)^2) :
    dev h m + dev k m ≤ 2*(M n+2)+1 := by
  have p : 0 < (n:ℤ)^2 := sq_pos_of_pos (by omega)
  have l : 2*(dev h m:ℤ) + 2*dev k m ≤ (n:ℤ)^2+10 := by
    apply le_of_mul_le_mul_left _ p
    linarith only [square_dev hc hh m,square_dev hc hk m,bd]
  have q : n^2 % 4 ≤ 1 := by
    have a : n^2%4 = (n%4)^2%4 := Nat.pow_mod _ _ _
    have u : n%4 < 4 := by omega
    rw [a]
    have t : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
    rcases t with t|t|t|t <;> rw [t] <;> decide
  have e : (n:ℤ)^2 = ↑(n^2) := by push_cast; rfl
  rw [e] at l
  unfold M
  omega

theorem gates (hn : 2 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (x y : Proper3 T) (hh : Slope T h) (hk : Slope T k) (hp : Parity h k)
    (hx : tone h = x.val) (hy : tone k = y.val) (m : ℤ) :
    ∃ u, profile s x u ≤ Q h m ∧ profile s y u ≤ Q k m := by
  obtain ⟨u,hu⟩ := door_of_level hn ht hs hh m
  have he : level h m = level k m := by funext i; simp only [level,hp i]
  refine ⟨u,?_,?_⟩
  · unfold profile dist3
    rw [hu,←hx]
    exact Nat.sInf_le (realize hh (level_slope hh m)
      (by intro i; unfold level; split <;> omega) (gate_cost h m).le)
  · unfold profile dist3
    rw [hu,he,←hy]
    exact Nat.sInf_le (realize hk (level_slope hk m)
      (by intro i; unfold level; split <;> omega) (gate_cost k m).le)

theorem shared (hn : 2 ≤ n) (ht : T.IsTree) (hs : SplitSide T s)
    (x y : Proper3 T) : ∃ u v, profile s x u+profile s x v+
    profile s y u+profile s y v ≤ 2*(M n+2)+1 := by
  obtain ⟨h,k,hh,hk,hp,hx,hy⟩ := tree_lifts ht x.property y.property
  obtain ⟨q,m,b⟩ := round (∑ v, h v) (∑ v, k v) n (by omega)
  let l (v : Fin n) := k v + 6*q
  have hl : Slope T l := by intro i j e; have := hk e; unfold l; omega
  have par : Parity h l := by intro v; have := hp v; unfold l; omega
  have he : tone l = y.val := by
    rw [←hy]
    funext v
    apply (same_tone v).mpr
    unfold l
    omega
  have sm : (∑ v, l v) = (∑ v, k v)+n*(6*q) := by simp [l,sum_add_distrib]
  rw [←sm] at b
  have bound := average hn ht.connected hh hl b
  obtain ⟨u,a,c⟩ := gates hn ht hs x y hh hl par hx he (m-1)
  obtain ⟨v,d,e⟩ := gates hn ht hs x y hh hl par hx he m
  refine ⟨u,v,?_⟩
  unfold dev at bound
  rw [← adjacent_costs,← adjacent_costs] at bound
  omega

theorem zero_upper (hn : 2 ≤ n) (ht : T.IsTree) (hs : SplitSide T s) :
    F T s 0 ≤ M n + 2 := by
  apply F_le_iff.mpr
  intro x y
  obtain ⟨u,v,h⟩ := shared hn ht hs x y
  exact common_zero h

end Cereceda.Spread
