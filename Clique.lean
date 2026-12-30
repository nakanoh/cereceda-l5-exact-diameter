module
public import Arithmetic
public import GateExtra

/-!
# Sharp clique contribution

The two injections are the initial and final ordered clique colours.
Their one-sided set difference counts the chains. We use unit weights
on the clique and omit the other slots. Thus only internal nontrivial
cycles contribute to the surcharge in this file.
-/

@[expose] public section
namespace Cereceda.Clique

open Finset Function Exchange

abbrev Row (r : ℕ) := Fin r → Fin (r+3)

variable {r t : ℕ} {x y : Row r}

def diff (x y : Row r) := ((univ.image y) \ univ.image x).card

noncomputable def cost (x y : Row r) := toll (fun _ ↦ 1) x y

theorem unit_cost (x y : Row r) : cost x y = (moved x y).card + (cycles x y).card := by
  have one (s : ↥(cycles x y)) : cheapest (fun _ ↦ 1) s = 1 := by
    obtain ⟨i,_,hi⟩ := mem_image.mp
      (show cheapest (fun _ ↦ 1) s ∈ s.val.image (fun _ ↦ 1) from min'_mem _ _)
    exact hi.symm
  simp [cost, toll, one]

theorem diff_bounds (hx : Injective x) (hy : Injective y) :
    diff x y ≤ 3 ∧ diff x y ≤ r := by
  have sub : univ.image y \ univ.image x ⊆ univ \ univ.image x :=
    fun i hi ↦ mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩
  have h := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hx,
    card_univ, card_univ, Fintype.card_fin, Fintype.card_fin] at h
  have k := card_le_card (sdiff_subset (s := univ.image y) (t := univ.image x))
  rw [card_image_of_injective _ hy, card_univ, Fintype.card_fin] at k
  unfold diff
  omega

theorem diff_one (hx : Injective x) (hy : Injective y) (ne : x ≠ y) (hr : r = 1) :
    diff x y = 1 := by
  subst r
  have ub := (diff_bounds hx hy).2
  have h : x 0 ≠ y 0 := by
    intro e
    exact ne (by funext i; rw [Subsingleton.elim i 0]; exact e)
  have hp : 0 < diff x y := by
    refine card_pos.mpr ⟨y 0, mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩⟩
    intro hi
    obtain ⟨i, _, hi⟩ := mem_image.mp hi
    rw [Subsingleton.elim i 0] at hi
    exact h hi
  omega

theorem packed (hx : Injective x) (hy : Injective y) :
    (cycles x y).card * 2 + diff x y ≤ r := by
  have disj : (↑(cycles x y) : Set (Finset (Fin r))).PairwiseDisjoint id := by
    intro S hS R hR ne
    exact disjoint_left.mpr fun _ hi hj ↦ ne (cycle_unique hx hy hS hR hi hj)
  have two {S : Finset (Fin r)} (hs : S ∈ cycles x y) : 2 ≤ S.card := by
    have h := (mem_cycles.mp hs).1
    obtain ⟨i, hi⟩ := h.1
    obtain ⟨j, hj, eq⟩ := h.next hi
    exact one_lt_card.mpr ⟨i, hi, j, hj, fun e ↦ mem_moved.mp (h.2.1 hi) (e.symm ▸ eq)⟩
  let B := (cycles x y).biUnion id
  have lb : (cycles x y).card*2 ≤ B.card := by
    rw [show B = _ from rfl, card_biUnion disj, ← sum_const_nat (f := fun _ ↦ 2)
      (s := cycles x y) (m := 2) (fun _ _ ↦ rfl)]
    exact sum_le_sum fun _ hs ↦ two hs
  have sub : B.image y ⊆ (univ.image y ∩ univ.image x) := by
    apply image_subset_iff.mpr
    intro i hi
    obtain ⟨S, hs, hi⟩ := mem_biUnion.mp hi
    obtain ⟨j,_,e⟩ := (mem_cycles.mp hs).1.next hi
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _), mem_image.mpr ⟨j,mem_univ _,e⟩⟩
  have ub := card_le_card sub
  rw [card_image_of_injective _ hy] at ub
  have sz := card_inter_add_card_sdiff (univ.image y) (univ.image x)
  rw [card_image_of_injective _ hy, card_univ, Fintype.card_fin] at sz
  unfold diff
  omega

/-- Every pair of clique rows obeys the sharp coefficient bound. -/
theorem cost_le (hx : Injective x) (hy : Injective y) : cost x y ≤ C r (diff x y) := by
  have h := packed hx hy
  have sz := card_le_univ (moved x y)
  rw [Fintype.card_fin] at sz
  rw [unit_cost, C]
  omega

/-- For t>0 the unused odd slot is placed on the first open chain. For t=0
and r odd it extends the first transposition to a three-cycle. -/
def target (r t i : ℕ) :=
  let p := (r-t)/2
  if r-t ≤ i then i+t
  else if 2*p ≤ i then (if t=0 then 0 else r-1)
  else if i%2=0 then i+1
  else if t=0 ∧ r%2=1 ∧ i=1 then 2*p else i-1

theorem target_lt (ht : t ≤ 3) {i : ℕ} (hi : i < r) :
    target r t i < r+3 := by
  unfold target
  dsimp only
  split_ifs <;> omega

theorem target_new (ht : t ≤ r) {i : ℕ} (hi : i < r) :
    r ≤ target r t i ↔ r-t ≤ i := by
  unfold target
  dsimp only
  split_ifs <;> omega

theorem target_ne (hs : r = 1 → t = 1) (ht : t ≤ r) {i : ℕ} (hi : i < r) :
    i ≠ target r t i := by
  unfold target
  dsimp only
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
theorem target_inj (ht : t ≤ r) {i j : ℕ} (hi : i < r) (hj : j < r)
    (h : target r t i = target r t j) : i = j := by
  unfold target at h
  dsimp only at h
  split_ifs at h <;> omega

def start (r : ℕ) : Row r := fun i ↦ ⟨i.val, by omega⟩
def finish (r : ℕ) (ht : t ≤ 3) : Row r := fun i ↦ ⟨target r t i.val, target_lt ht i.isLt⟩

theorem start_inj (r : ℕ) : Injective (start r) := by
  intro i j h
  exact Fin.ext (congrArg (@Fin.val (r+3)) h)

theorem finish_inj (ht : t ≤ 3) (hb : t ≤ r) : Injective (finish r ht) := by
  intro i j h
  exact Fin.ext (target_inj hb i.isLt j.isLt (congrArg Fin.val h))

theorem full_moved (ht : t ≤ 3) (hb : t ≤ r) (hs : r = 1 → t = 1) :
    moved (start r) (finish r ht) = univ := by
  ext i
  simp only [mem_moved, mem_univ, iff_true]
  exact fun h ↦ target_ne hs hb i.isLt (congrArg Fin.val h)

theorem diff_eq (ht : t ≤ 3) (hb : t ≤ r) : diff (start r) (finish r ht) = t := by
  have init (c : Fin (r+3)) : c ∈ univ.image (start r) ↔ c.val < r := by
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact i.isLt
    · intro h
      exact mem_image.mpr ⟨⟨c.val,h⟩,mem_univ _,rfl⟩
  let f (j : Fin t) : Fin r := ⟨r-t+j.val,by omega⟩
  have inj : Injective f := by
    intro i j h
    apply Fin.ext
    have h' := congrArg Fin.val h
    simp [f] at h'
    exact h'
  have eq : (univ.image (finish r ht) \ univ.image (start r)) = univ.image (finish r ht ∘ f) := by
    ext c
    constructor
    · intro h
      obtain ⟨hfin,hinit⟩ := mem_sdiff.mp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp hfin
      have hi : r-t ≤ i.val := (target_new hb i.isLt).mp (le_of_not_gt (mt (init (finish r ht i)).mpr hinit))
      let j : Fin t := ⟨i.val-(r-t),by omega⟩
      have hj : f j = i := by apply Fin.ext; simp only [f,j]; omega
      exact mem_image.mpr ⟨j,mem_univ _,by rw [comp_apply,hj]⟩
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      refine mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
      rw [init]
      exact not_lt.mpr ((target_new hb (f j).isLt).mpr (by simp [f]))
  rw [diff,eq,card_image_of_injective _ ((finish_inj ht hb).comp inj), card_univ,Fintype.card_fin]

def member (r t j i : ℕ) : Prop :=
  (i < 2*((r-t)/2) ∧ i/2 = j) ∨ (t = 0 ∧ r%2 = 1 ∧ i = 2*(r/2) ∧ j = 0)

theorem target_block {j i : ℕ} (h : member r t j i) :
    target r t i < r ∧ member r t j (target r t i) := by
  unfold member at *
  unfold target
  dsimp only
  split_ifs <;> omega

noncomputable def block (r t j : ℕ) : Finset (Fin r) := by
  classical
  exact univ.filter fun i ↦ member r t j i.val

theorem mem_block {j : ℕ} {i : Fin r} : i ∈ block r t j ↔ member r t j i.val := by
  classical
  simp only [block,mem_filter,mem_univ,true_and]

theorem block_closed (ht : t ≤ 3) (hb : t ≤ r) (hs : r = 1 → t = 1)
    (j : Fin ((r-t)/2)) : Exchange.Closed (start r) (finish r ht) (block r t j.val) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨⟨2*j.val,by omega⟩, mem_block.mpr (.inl ⟨by simp only; omega,by simp⟩)⟩
  · rw [full_moved ht hb hs]; exact subset_univ _
  · symm
    apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      intro i hi
      obtain ⟨hlt,hm⟩ := target_block (mem_block.mp hi)
      exact mem_image.mpr ⟨⟨target r t i.val,hlt⟩,mem_block.mpr hm,rfl⟩
    · rw [card_image_of_injective _ (start_inj _), card_image_of_injective _ (finish_inj ht hb)]

theorem many_cycles (ht : t ≤ 3) (hb : t ≤ r) (hs : r = 1 → t = 1) :
    (r-t)/2 ≤ (cycles (start r) (finish r ht)).card := by
  choose f hf hs' using fun j ↦ (block_closed ht hb hs j).contains_cycle
  let g (j : Fin ((r-t)/2)) : ↥(cycles (start r) (finish r ht)) := ⟨f j,hf j⟩
  have inj : Injective g := by
    intro i j h
    have eq : f i = f j := congrArg Subtype.val h
    obtain ⟨k,hk⟩ := (mem_cycles.mp (hf i)).1.1
    have ha := mem_block.mp (hs' i hk)
    have hb' := mem_block.mp (hs' j (eq ▸ hk))
    apply Fin.ext
    unfold member at ha hb'
    omega
  have h := Fintype.card_le_of_injective g inj
  rwa [Fintype.card_fin, Fintype.card_coe] at h

/-- Sharpness at every feasible exchange count. -/
theorem attain (hr : 1 ≤ r) (ht : t ≤ 3) (hb : t ≤ r) (hs : r = 1 → t = 1) :
    ∃ x y : Row r, Injective x ∧ Injective y ∧ x ≠ y ∧ diff x y = t ∧ cost x y = C r t := by
  have ub := cost_le (start_inj r) (finish_inj ht hb)
  rw [diff_eq ht hb] at ub
  refine ⟨_,_,start_inj r,finish_inj ht hb,?_,diff_eq ht hb,Nat.le_antisymm ub ?_⟩
  · intro e
    let i : Fin r := ⟨0, by omega⟩
    exact target_ne hs hb i.isLt (congrArg Fin.val (congrFun e i))
  · rw [unit_cost,full_moved ht hb hs,card_univ,Fintype.card_fin,C]
    exact Nat.add_le_add_left (many_cycles ht hb hs) _

end Cereceda.Clique
