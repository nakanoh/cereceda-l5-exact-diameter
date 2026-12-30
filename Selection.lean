module
public import Centroid
public import SixTables

/-! # Turning a branch partition into a feasible six-level colouring -/
@[expose] public section
namespace Cereceda.Selection
open Finset Height Centroid SixLevels
variable {n : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool}
variable {S P Q : Finset (Fin n)} {c : Fin n}

theorem priority (R : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p]
    {x : ℕ} (hx : x ≤ R.card) :
    ∃ P ⊆ R, P.card = x ∧ ∀ i ∈ P, ¬p i → ∀ j ∈ R, p j → j ∈ P := by
  let A := R.filter p
  by_cases le : x ≤ A.card
  · obtain ⟨P,hP,eq⟩ := exists_subset_card_eq le
    exact ⟨P,Subset.trans hP (filter_subset _ _),eq,
      fun i hi bad => (bad (mem_filter.mp (hP hi)).2).elim⟩
  have h : x-A.card ≤ (R \ A).card := by
    rw [card_sdiff_of_subset (show A ⊆ R from filter_subset _ _)]
    omega
  obtain ⟨B,hB,eq⟩ := exists_subset_card_eq h
  have dis : Disjoint B A := disjoint_left.mpr fun _ hb ha => (mem_sdiff.mp (hB hb)).2 ha
  refine ⟨B ∪ A,union_subset (Subset.trans hB sdiff_subset) (filter_subset _ _),
    by rw [card_union_of_disjoint dis]; omega,?_⟩
  exact fun _ _ _ _ hj hp => mem_union.mpr (.inr (mem_filter.mpr ⟨hj,hp⟩))

def layout (s : Fin n → Bool) (P Q : Finset (Fin n)) (w : Fin n) : ℤ :=
  if w ∈ P then if s w then 2 else 3
  else if w ∈ Q then if s w then -2 else -1
  else if s w then 0 else 1

theorem parity (s : Fin n → Bool) (P Q : Finset (Fin n)) :
    FitsSide s (layout s P Q) := by
  intro w
  unfold layout
  cases s w <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> split <;> first | decide | split <;> decide

theorem good_layout (hs : SplitSide T s) (dis : Disjoint P Q)
    (p : ∀ i j, T.Adj i j → i ∈ P → s i = false → j ∈ P)
    (q : ∀ i j, T.Adj i j → i ∈ Q → s i = true → j ∈ Q)
    (cross : ∀ i j, T.Adj i j → i ∈ P → j ∉ Q) : Slope T (layout s P Q) := by
  intro i j e
  have ne := hs i j e
  have pi := p i j e
  have pj := p j i e.symm
  have qi := q i j e
  have qj := q j i e.symm
  have ci := cross i j e
  have cj := cross j i e.symm
  have di : i ∈ P → i ∉ Q := fun h => disjoint_left.mp dis h
  have dj : j ∈ P → j ∉ Q := fun h => disjoint_left.mp dis h
  unfold layout
  grind

theorem select (ht : T.IsTree) (hs : SplitSide T s) (hc : s c = true)
    (hS : Choice ht c ((partSize s+1)/2) S)
    (hrest : (n-partSize s+1)/2 ≤ (rest ht c S).card) :
    ∃ P Q, P.card = (partSize s+1)/2 ∧ Q.card = (n-partSize s+1)/2 ∧
      Disjoint P Q ∧ Slope T (layout s P Q) := by
  let R := group ht c S \ S
  have enough : (partSize s+1)/2 ≤ R.card := by
    have sub : S ⊆ group ht c S := fun i hi =>
      (member_hub ht hS.sub (mem_hubs.mp (hS.sub hi))).mpr hi
    rw [show R = group ht c S \ S from rfl,card_sdiff_of_subset sub,count_group ht hS.sub]
    have := hS.enough
    omega
  obtain ⟨P,pP,cardP,top⟩ := priority R (fun i => s i = true) enough
  obtain ⟨Q,pQ,cardQ,bot⟩ := priority (rest ht c S) (fun i => s i = false) hrest
  have memP {i} (hi : i ∈ P) := (mem_sdiff.mp (pP hi)).1
  have memQ {i} (hi : i ∈ Q) := (mem_sdiff.mp (pQ hi)).2
  have dis : Disjoint P Q := disjoint_left.mpr fun _ hp hq => memQ hq (memP hp)
  have np {i} (hi : i ∈ P) : i ≠ c :=
    (mem_erase.mp (group_subset ht hS.sub (memP hi))).1
  have nq {i} (hi : i ∈ Q) : i ≠ c := (mem_erase.mp (mem_sdiff.mp (pQ hi)).1).1
  refine ⟨P,Q,cardP,cardQ,dis,good_layout hs dis ?_ ?_ ?_⟩
  · intro i j e hp hi
    have hj : s j = true := by have := hs _ _ e; cases h : s j <;> grind
    have ne : j ≠ c := by
      rintro rfl
      exact (mem_sdiff.mp (pP hp)).2 ((member_hub ht hS.sub e.symm).mp (memP hp))
    apply top i hp (by simp [hi]) j _ hj
    refine mem_sdiff.mpr ⟨groups_closed ht hS.sub e (np hp) ne (memP hp),?_⟩
    intro jS
    exact (mem_filter.mp (hubs_B hs hc (hS.sub jS))).2 hj
  · intro i j e hq hi
    have hj : s j = false := by have := hs _ _ e; cases h : s j <;> grind
    have ne : j ≠ c := by grind
    apply bot i hq (by simp [hi]) j _ hj
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,
      fun h => memQ hq (groups_closed ht hS.sub e.symm ne (nq hq) h)⟩
  · exact fun _ _ e hp hq => memQ hq (groups_closed ht hS.sub e (np hp) (nq hq) (memP hp))

theorem sums {i e a b j k : ℕ} (dis : Disjoint P Q)
    (cen : Census (layout s P Q) i e a b j k) :
    i+a+j = partSize s ∧ e+b+k = n-partSize s ∧ j+k = P.card ∧ i+e = Q.card := by
  have tot := cen (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul,card_fin] at tot
  have A := cen (fun t => if t%2=0 then 1 else 0)
  have eq : (∑ w, if layout s P Q w%2 = 0 then 1 else 0 : ℕ) = partSize s := by
    simp_rw [fun w => ((parity s P Q) w).2.2.symm]
    simp [partSize]
  rw [eq] at A
  norm_num at A
  have X := cen (fun t => if 2 ≤ t then 1 else 0)
  have eP : (∑ w, if 2 ≤ layout s P Q w then 1 else 0 : ℕ) = P.card := by
    have aux (w : Fin n) : 2 ≤ layout s P Q w ↔ w ∈ P := by
      unfold layout
      split_ifs <;> grind
    simp_rw [aux]
    simp
  rw [eP] at X
  norm_num at X
  have Y := cen (fun t => if t < 0 then 1 else 0)
  have eQ : (∑ w, if layout s P Q w < 0 then 1 else 0 : ℕ) = Q.card := by
    have aux (w : Fin n) : layout s P Q w < 0 ↔ w ∈ Q := by
      have notboth : w ∈ P → w ∉ Q := fun hp => disjoint_left.mp dis hp
      unfold layout
      split_ifs <;> grind
    simp_rw [aux]
    simp
  rw [eQ] at Y
  norm_num at Y
  omega

theorem witness (hn : 5 ≤ n) (ht : T.IsTree) (ns : ¬Star T) (nt : ¬Twin T) :
    ∃ s, SplitSide T s ∧ LowerProfiles T s := by
  obtain ⟨s,c,S,hs,hc,ha,hb,hS,hr⟩ := ordinary hn ht ns nt
  obtain ⟨P,Q,hp,hq,d,h⟩ := select ht hs hc hS hr
  have par := parity s P Q
  have ct := census par
  obtain ⟨a,b,x,y⟩ := sums d ct
  exact ⟨s,hs,fun _ _ => ⟨ha,hb,_,_,centroid_vec ht hs h par ct ha hb a b
    (x.trans hp) (y.trans hq)⟩,fun _ tw => (nt tw).elim⟩
end Cereceda.Selection
