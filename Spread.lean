module
public import Median

/-! # Discrete deviation from a prescribed centre
The rank inequality avoids integration. The first t ranks have minimum
sum among all t distinct ranks. Subtracting the rank from a sorted height
gives a decreasing function because all gaps have size at most one. -/
@[expose] public section
namespace Cereceda.Spread
open Finset Height Median
variable {n : ℕ} {T : SimpleGraph (Fin n)} {h : Fin n → ℤ}

theorem ranks (S : Finset ℕ) :
    (S.card:ℤ)*(S.card-1:ℤ) ≤ 2*∑ i ∈ S, (i:ℤ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · let i := S.max' ne
      have mem : i ∈ S := max'_mem S ne
      have bound : S.card ≤ i+1 := by
        rw [← card_range (i+1)]
        exact card_le_card (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hj)))
      have step := ih (S.erase i) (erase_ssubset mem)
      rw [← add_sum_erase _ _ mem,card_erase_add_one mem |>.symm]
      have b : ((S.erase i).card:ℤ) ≤ i := by have := card_erase_add_one mem; omega
      push_cast
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp ne]

theorem initial (f : Fin n → ℤ) (B : Finset (Fin n))
    (h : ∀ i ∈ B, ∀ j ∈ Bᶜ, f j ≤ f i) :
    (B.card:ℤ)*(∑ i, f i) ≤ n * ∑ i ∈ B, f i := by
  have e : (B.card:ℤ) + (Bᶜ.card:ℤ) = n := by
    have e := card_add_card_compl B
    rw [Fintype.card_fin] at e
    omega
  have a := sum_le_sum (s := B) (f := fun _ => ∑ j ∈ Bᶜ, f j)
    (g := fun i => ∑ _j ∈ Bᶜ, f i)
    (fun i hi => sum_le_sum (h i hi))
  simp only [sum_const,nsmul_eq_mul,← mul_sum] at a
  rw [← sum_add_sum_compl B,← e]
  linarith

theorem indices (m : ℕ) : 2 * ∑ i ∈ range m, (i:ℤ) = m*((m:ℤ)-1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ]; push_cast; linarith

theorem rank_bound (hc : T.Connected) (hh : Slope T h) (B : Finset (Fin n))
    (sep : ∀ i ∈ B, ∀ j ∈ Bᶜ, h i < h j) :
    2*(B.card:ℤ)*(∑ i, h i) ≤
      2*n*(∑ i ∈ B, h i) + n*B.card*(n-(B.card:ℤ)) := by
  obtain ⟨e,z,hz,he⟩ := sorted_heights h
  have gaps := connected_gaps hc hh hz e he
  let r (i : Fin n) := (e.symm i).val
  have hval (i : Fin n) : z (r i) = h i := (he (e.symm i)).trans (by simp)
  have mono (i j : ℕ) (le : i ≤ j) (b : j < n) : z j - j ≤ z i - i := by
    induction j,le using Nat.le_induction with
    | base => exact le_rfl
    | succ j le ih => have := gaps j b; have := ih (by omega); omega
  have init := initial (fun i => h i-r i) B (by
    intro i hi j hj
    have lt : r i ≤ r j := by
      by_contra! hlt
      have a := hz _ _ hlt.le (e.symm i).isLt
      rw [hval,hval] at a
      exact (sep i hi j hj).not_ge a
    simpa only [hval] using mono _ _ lt (e.symm j).isLt)
  have inj : Function.Injective r := fun _ _ eq => e.symm.injective (Fin.ext eq)
  have sm := ranks (B.image r)
  rw [card_image_of_injective _ inj,sum_image inj.injOn] at sm
  have tot : 2 * (∑ i, (r i:ℤ)) = n*((n:ℤ)-1) := by
    have a : (∑ i, (r i:ℤ)) = ∑ i ∈ range n, (i:ℤ) :=
      (e.symm.sum_comp (fun i : Fin n => (i.val:ℤ))).trans
        (Fin.sum_univ_eq_sum_range (fun i => (i:ℤ)) n)
    rw [a]
    exact indices n
  simp only [sum_sub_distrib] at init
  linarith only [init, mul_le_mul_of_nonneg_left sm (Int.natCast_nonneg n),
    congrArg (fun a : ℤ => (B.card:ℤ)*a) tot]

def dev (h : Fin n → ℤ) (m : ℤ) := ∑ v, (h v-m).natAbs

theorem square_dev (hc : T.Connected) (hh : Slope T h) (m : ℤ) :
    4*(n:ℤ)^2*dev h m ≤ (n:ℤ)^4 + 4*((∑ v, h v) - n*m)^2 := by
  let f (i : Fin n) := h i - m
  let B := univ.filter fun i => f i ≤ 0
  have inc : Slope T f := by intro i j a; dsimp [f]; have := hh a; omega
  have sep : ∀ i ∈ B, ∀ j ∈ Bᶜ, f i < f j := by
    intro i hi j hj
    simp [B] at hi hj
    omega
  have key := rank_bound hc inc B sep
  have identity : (dev h m:ℤ) = (∑ i, f i) - 2*(∑ i ∈ B, f i) := by
    unfold dev
    rw [Nat.cast_sum, ← sum_add_sum_compl B, ← sum_add_sum_compl B f]
    have neg : (∑ i ∈ B, ((h i - m).natAbs:ℤ)) = -(∑ i ∈ B, f i) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      have := (mem_filter.mp hi).2
      unfold f at *
      omega
    have pos : (∑ i ∈ Bᶜ, ((h i - m).natAbs:ℤ)) = ∑ i ∈ Bᶜ, f i := by
      apply sum_congr rfl
      intro i hi
      simp [B,f] at hi
      unfold f
      omega
    rw [neg,pos]
    ring
  have eq : (∑ i, f i) = (∑ v, h v) - n*m := by simp [f,sum_sub_distrib]
  rw [identity,← eq]
  linarith only [mul_le_mul_of_nonneg_left key (Int.natCast_nonneg n),
    sq_nonneg ((n:ℤ)*(n-2*(B.card:ℤ))-2*(∑ i, f i))]

end Cereceda.Spread
