module
public import ExchangeTwo

/-! # The exceptional seven-term lift

On a seven-vertex fork a height range of five forces the entire long arm,
and the last leaf is one unit above or below the hub. The height sum
then excludes the repeated level in this row. -/

@[expose] public section
namespace Cereceda.ExchangeTwo
open Finset

private theorem all_seven : (univ : Finset (Fin 7)) = {0,1,2,3,4,5,6} := by decide

private theorem sum_impossible (x : Fin 7 → ℤ)
    (link : ∀ i j : Fin 7, (parentGraph 7 (forkParent 7)).Adj i j →
      x i = x j + 1 ∨ x j = x i + 1)
    (minim : ∃ i, x i = -3) (maxim : ∃ i, x i = 2)
    (total : ∑ i, x i = -2) : False := by
  have a := link 0 1 (.inl ⟨by decide,rfl⟩)
  have b := link 1 2 (.inl ⟨by decide,rfl⟩)
  have c := link 2 3 (.inl ⟨by decide,rfl⟩)
  have d := link 3 4 (.inl ⟨by decide,rfl⟩)
  have e := link 4 5 (.inl ⟨by decide,rfl⟩)
  have f := link 1 6 (.inl ⟨by decide,rfl⟩)
  have spread (u : ℤ) (h : ∃ i, x i = u) : x 0 = u ∨ x 1 = u ∨ x 2 = u ∨
      x 3 = u ∨ x 4 = u ∨ x 5 = u ∨ x 6 = u := by
    obtain ⟨i,hi⟩ := h
    have mem := mem_univ i
    rw [all_seven] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with h|h|h|h|h|h|h <;> rw [h] at hi <;> simp [hi]
  have mi := spread _ minim
  have ma := spread _ maxim
  simp [all_seven] at total
  omega

theorem exceptional_seven {T : SimpleGraph (Fin 7)} {h : Fin 7 → ℤ} {z : ℕ → ℤ}
    (hh : Height.Slope T h) (e : Equiv.Perm (Fin 7)) (he : ∀ i : Fin 7, z i = h (e i))
    (seq : z 0=z 3-3 ∧ z 1=z 3-2 ∧ z 2=z 3-1 ∧ z 4=z 3+1 ∧ z 5=z 3+1 ∧ z 6=z 3+2) :
    ¬Fork T := by
  rintro ⟨p⟩
  let x (i : Fin 7) := h (p.symm i) - z 3
  have eq (i : Fin 7) : x (p (e i)) = z i - z 3 := by
    simp only [x,RelIso.symm_apply_apply,he]
  obtain ⟨a,b,c,d,t,f⟩ := seq
  apply sum_impossible x
  · intro i j adj
    have sl := hh (p.symm.map_rel_iff.mpr adj)
    unfold x
    omega
  · exact ⟨p (e 0),by rw [eq]; change z 0 - z 3 = -3; omega⟩
  · exact ⟨p (e 6),by rw [eq]; change z 6 - z 3 = 2; omega⟩
  · have rel : ∑ i : Fin 7, (z i-z 3) = ∑ i, x i :=
      Fintype.sum_equiv (e.trans p.toEquiv) _ _ (fun i => (eq i).symm)
    rw [← rel]
    simp [all_seven]
    omega

theorem two_seven {T : SimpleGraph (Fin 7)} {h : Fin 7 → ℤ} {z : ℕ → ℤ}
    {a : ℕ} {r : ℤ} {b : Bool} {f : Vector6}
    (hh : Height.Slope T h) (e : Equiv.Perm (Fin 7)) (he : ∀ i : Fin 7, z i = h (e i))
    (D : Display 7 a f z r b) (mid : z 3 = r)
    (seq : (z 0=r-3 ∧ z 1=r-2 ∧ z 2=r-1 ∧ z 4=r+1 ∧ z 5=r+1 ∧ z 6=r+2) ∨
      (z 0=r-2 ∧ z 1=r-1 ∧ z 2=r-1 ∧ z 4=r+1 ∧ z 5=r+2 ∧ z 6=r+3)) :
    ¬Fork T ∧ toll 7 a b = 4 ∧ Both f b 10 := by
  constructor
  · rcases seq with left|right
    · exact exceptional_seven hh e he (by omega)
    let Z (i : ℕ) := -z (6-i)
    let H (v : Fin 7) := -h v
    have hh' : Height.Slope T H := by
      intro u v adj
      have := hh adj
      unfold H
      omega
    have he' (i : Fin 7) : Z i = H ((Fin.revPerm.trans e) i) := by
      unfold H Z
      change -z (6-i.val) = -h (e i.rev)
      rw [← he,show i.rev.val = 6-i.val by simp only [Fin.rev]; omega]
    apply exceptional_seven hh' _ he'
    norm_num [Z]
    omega
  have s := D.size
  simp only [sum_range_succ,sum_range_zero,zero_add] at s
  constructor
  · clear * - seq mid s
    rcases seq with l|r
    · rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega),
        ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_left (by omega)] at s
      exact s
    · rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
        ite_eq_right (by omega)] at s
      exact s
  · intro i
    clear * - seq mid D
    have ev (t : ℤ) (off : t = 0 ∨ t = -1) : bill 7 z (r+t) = 5 := by
      simp only [bill,sum_range_succ,sum_range_zero,zero_add]
      rcases seq with ⟨x,y,w,m,n,k⟩|⟨x,y,w,m,n,k⟩ <;>
        simp only [x,y,w,mid,m,n,k,sub_eq_add_neg,neg_add_rev] <;>
        rcases off with h|h <;> subst t <;>
        norm_num [add_assoc,add_comm,add_left_comm]
    have h1 := D.near0
    have h2 := D.near1
    have e0 := ev 0 (.inl rfl)
    rw [add_zero] at e0
    have e1 := ev (-1) (.inr rfl)
    rw [← sub_eq_add_neg] at e1
    cases i <;> omega
end Cereceda.ExchangeTwo
