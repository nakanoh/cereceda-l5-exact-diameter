module
public import Extrema

/-!
# A centroid and its two branch groups

The incident branches are defined on the original tree by its unique paths.
We select a smallest-cardinality family with enough non-root vertices.
This avoids the need to choose an ordering among equally large branches.
-/

@[expose] public section
namespace Cereceda.Centroid
open SimpleGraph Finset

variable {n : ℕ} {T : SimpleGraph (Fin n)} {c j k u v : Fin n}

noncomputable def path (ht : T.IsTree) (u v : Fin n) :=
  (ht.existsUnique_path u v).exists.choose

theorem simple (ht : T.IsTree) (u v : Fin n) : (path ht u v).IsPath :=
  (ht.existsUnique_path u v).exists.choose_spec

noncomputable def branch (ht : T.IsTree) (c j : Fin n) :=
  univ.filter fun w ↦ j ∈ (path ht c w).support

theorem mem_branch {ht : T.IsTree} : u ∈ branch ht c j ↔ j ∈ (path ht c u).support := by
  simp [branch]

theorem root_mem (ht : T.IsTree) (c j : Fin n) : j ∈ branch ht c j :=
  mem_branch.mpr (path ht c j).end_mem_support

theorem missing (ht : T.IsTree) (e : T.Adj c j) : c ∉ branch ht c j := by
  have eq : path ht c c = .nil := (ht.existsUnique_path c c).unique (simple ht c c) .nil
  simp [mem_branch,eq,e.ne.symm]

theorem unique {ht : T.IsTree} (e : T.Adj c j) (f : T.Adj c k)
    (h : u ∈ branch ht c j) (g : u ∈ branch ht c k) : j = k :=
  (ht.isAcyclic.eq_snd_of_adj_start (simple ht c u) e (mem_branch.mp h)).trans
    (ht.isAcyclic.eq_snd_of_adj_start (simple ht c u) f (mem_branch.mp g)).symm

theorem cover (ht : T.IsTree) (h : u ≠ c) : ∃ j, T.Adj c j ∧ u ∈ branch ht c j :=
  ⟨(path ht c u).snd,Walk.adj_snd (Walk.not_nil_of_ne h.symm),
    mem_branch.mpr ((path ht c u).getVert_mem_support 1)⟩

theorem reverse_mem {ht : T.IsTree} :
    u ∈ branch ht c j ↔ j ∈ (path ht u c).support := by
  have eq := (ht.existsUnique_path c u).unique (simple ht c u) (simple ht u c).reverse
  rw [mem_branch,eq,Walk.support_reverse,List.mem_reverse]

theorem opposite {ht : T.IsTree} (e : T.Adj c j) :
    u ∈ branch ht c j ↔ u ∉ branch ht j c := by
  rw [reverse_mem,reverse_mem]
  exact ⟨ht.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
      (simple ht u c) (simple ht u j) e,
    ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
      (simple ht u c) (simple ht u j) e⟩

/-- Neighbours off the centre lie in the same branch. -/
theorem same {ht : T.IsTree} (e : T.Adj c j) (h : T.Adj u v)
    (hu : u ≠ c) (hv : v ≠ c) : u ∈ branch ht c j ↔ v ∈ branch ht c j := by
  have aux {a b : Fin n} (ha : a ≠ c) (ab : T.Adj a b) (mem : a ∈ (path ht c b).support) :
      a ∈ branch ht c j ↔ b ∈ branch ht c j := by
    have forward {l : Fin n} (hl : a ∈ branch ht c l) : b ∈ branch ht c l := by
      rw [mem_branch,ht.isAcyclic.path_concat (simple ht c a) (simple ht c b) ab mem]
      exact Walk.support_subset_support_concat _ _ (mem_branch.mp hl)
    refine ⟨forward,fun hb ↦ ?_⟩
    obtain ⟨l,edge,p⟩ := cover ht ha
    rwa [unique e edge hb (forward p)]
  by_cases mem : u ∈ (path ht c v).support
  · exact aux hu h mem
  · exact (aux hv h.symm (ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
      (simple ht c u) (simple ht c v) h mem)).symm

def Balanced (ht : T.IsTree) (c : Fin n) := ∀ j, T.Adj c j → 2 * (branch ht c j).card ≤ n

/-- A smallest branch that contains a strict majority cannot be followed
by any other majority branch. -/
theorem exists_balanced (ht : T.IsTree) : ∃ c, Balanced ht c := by
  classical
  by_contra no
  have big (c : Fin n) : ∃ j, T.Adj c j ∧ n < 2 * (branch ht c j).card := by
    by_contra! neg
    exact no ⟨c,neg⟩
  obtain ⟨c⟩ := ht.connected.nonempty
  obtain ⟨j,hj,hm⟩ := big c
  let bad := univ.filter fun p : Fin n × Fin n ↦
    T.Adj p.1 p.2 ∧ n < 2*(branch ht p.1 p.2).card
  have init : (c,j) ∈ bad := mem_filter.mpr ⟨mem_univ _,hj,hm⟩
  obtain ⟨⟨a,b⟩,hab,minimal⟩ := exists_min_image bad
    (fun p ↦ (branch ht p.1 p.2).card) ⟨_,init⟩
  obtain ⟨e,h⟩ := (mem_filter.mp hab).2
  obtain ⟨d,f,g⟩ := big b
  change T.Adj a b at e
  change n < 2*(branch ht a b).card at h
  have ne : d ≠ a := by
    rintro rfl
    have eq : branch ht b d = (branch ht d b)ᶜ := by ext i; rw [opposite e.symm,mem_compl]
    have size := card_add_card_compl (branch ht d b)
    rw [← eq,Fintype.card_fin] at size
    omega
  have sub : branch ht b d ⊆ (branch ht a b).erase b := by
    intro i hi
    refine mem_erase.mpr ⟨fun eq ↦ missing ht f (eq ▸ hi), (opposite e).mpr ?_⟩
    exact fun hi' ↦ ne (unique f e.symm hi hi')
  have le := card_le_card sub
  rw [card_erase_of_mem (root_mem ht a b)] at le
  have rev : (branch ht a b).card ≤ (branch ht b d).card :=
    minimal (b,d) (mem_filter.mpr ⟨mem_univ _,f,g⟩)
  omega

variable {ht : T.IsTree} {s : Fin n → Bool} {S R : Finset (Fin n)}

noncomputable def hubs (T : SimpleGraph (Fin n)) (c : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun j ↦ T.Adj c j

@[simp] theorem mem_hubs : j ∈ hubs T c ↔ T.Adj c j := by classical simp [hubs]

noncomputable def group (ht : T.IsTree) (c : Fin n) (S : Finset (Fin n)) :=
  S.biUnion (branch ht c)

noncomputable def capacity (ht : T.IsTree) (c j : Fin n) := (branch ht c j).card-1

theorem sum_group (ht : T.IsTree) (hs : S ⊆ hubs T c) :
    (group ht c S).card = ∑ j ∈ S, (branch ht c j).card := by
  apply card_biUnion
  intro i hi j hj ne
  exact disjoint_left.mpr fun _ a b ↦ ne (unique (mem_hubs.mp (hs hi)) (mem_hubs.mp (hs hj)) a b)

theorem count_group (ht : T.IsTree) (hs : S ⊆ hubs T c) :
    (group ht c S).card = (∑ j ∈ S, capacity ht c j) + S.card := by
  rw [sum_group ht hs]
  have eq (j : Fin n) : (branch ht c j).card = capacity ht c j + 1 := by
    have := card_pos.mpr (show (branch ht c j).Nonempty from ⟨j,root_mem ht c j⟩)
    unfold capacity
    omega
  simp_rw [eq]
  rw [sum_add_distrib]
  simp

theorem all_group (ht : T.IsTree) (c : Fin n) : group ht c (hubs T c) = univ.erase c := by
  ext i
  rw [group,mem_biUnion,mem_erase]
  constructor
  · rintro ⟨j,hj,h⟩
    exact ⟨fun e ↦ missing ht (mem_hubs.mp hj) (e ▸ h),mem_univ _⟩
  · rintro ⟨ne,_⟩
    obtain ⟨j,hj,h⟩ := cover ht ne
    exact ⟨j,mem_hubs.mpr hj,h⟩

theorem group_subset (ht : T.IsTree) (hs : S ⊆ hubs T c) :
    group ht c S ⊆ univ.erase c := by
  rw [← all_group ht c]
  intro i hi
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨j, hs hj,h⟩

theorem groups_closed (ht : T.IsTree) (hs : S ⊆ hubs T c) (e : T.Adj u v)
    (hu : u ≠ c) (hv : v ≠ c) (h : u ∈ group ht c S) : v ∈ group ht c S := by
  obtain ⟨j,hj,g⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨j,hj,(same (mem_hubs.mp (hs hj)) e hu hv).mp g⟩

theorem member_hub (ht : T.IsTree) (hs : S ⊆ hubs T c) (e : T.Adj c u) :
    u ∈ group ht c S ↔ u ∈ S := by
  constructor
  · intro h
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
    exact unique (mem_hubs.mp (hs hj)) e h (root_mem ht c u) ▸ hj
  · exact fun h ↦ mem_biUnion.mpr ⟨u,h,root_mem ht c u⟩

def sideB (s : Fin n → Bool) := univ.filter (fun i ↦ s i ≠ true)

theorem side_count (s : Fin n → Bool) : partSize s + (sideB s).card = n := by
  simpa only [partSize,sideB,ne_eq,card_fin] using
    (card_filter_add_card_filter_not (s := univ) (fun i ↦ s i = true))

theorem hubs_B (hs : SplitSide T s) (hc : s c = true) : hubs T c ⊆ sideB s := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,fun h ↦ hs _ _ (mem_hubs.mp hi) (hc.trans h.symm)⟩

/-- A minimum-cardinality feasible subfamily is sufficient for the size
estimate, even without a lexicographic tie breaker. -/
structure Choice (ht : T.IsTree) (c : Fin n) (x : ℕ) (S : Finset (Fin n)) : Prop where
  sub : S ⊆ hubs T c
  enough : x ≤ ∑ j ∈ S, capacity ht c j
  tight : ∀ j ∈ S, (∑ i ∈ S.erase j, capacity ht c i) < x

theorem choose (ht : T.IsTree) (hs : SplitSide T s) (hc : s c = true)
    (ha : 2 ≤ partSize s) :
    ∃ S, Choice ht c ((partSize s + 1)/2) S := by
  let x := (partSize s+1)/2
  let pool := (hubs T c).powerset.filter (fun S ↦ x ≤ ∑ j ∈ S, capacity ht c j)
  have h : hubs T c ∈ pool := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,?_⟩
    have e := count_group ht (show hubs T c ⊆ hubs T c from Subset.rfl)
    rw [all_group,card_erase_of_mem (mem_univ _),card_fin] at e
    have a := card_le_card (hubs_B hs hc)
    have := side_count s
    dsimp [x]; omega
  obtain ⟨S,hS,least⟩ := exists_min_image pool card ⟨_,h⟩
  have sub := mem_powerset.mp (mem_filter.mp hS).1
  refine ⟨S,sub,(mem_filter.mp hS).2,?_⟩
  intro j hj
  by_contra! neg
  have le := least (S.erase j) (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),neg⟩)
  rw [card_erase_of_mem hj] at le
  have := card_pos.mpr (show S.Nonempty from ⟨j,hj⟩)
  omega

variable {x : ℕ}

theorem Choice.nonempty (p : Choice ht c x S) (hx : 1 ≤ x) : S.Nonempty := by
  by_contra! h
  have h₁ := p.enough
  simp [h] at h₁
  omega

theorem Choice.small (p : Choice ht c x S) (bound : Balanced ht c) (hx : 1 ≤ x) :
    (S.card = 1 ∧ 2*(group ht c S).card ≤ n) ∨
    (2 ≤ S.card ∧ (group ht c S).card ≤ 2*x) := by
  obtain ⟨j,hj,hmin⟩ := exists_min_image S (capacity ht c) (p.nonempty hx)
  by_cases one : S.card = 1
  · obtain ⟨k,hk⟩ := card_eq_one.mp one
    have e := bound j (mem_hubs.mp (p.sub hj))
    have eq := mem_singleton.mp (hk ▸ hj : j ∈ ({k} : Finset _))
    subst k
    exact .inl ⟨one,by simpa [group,hk] using e⟩
  have ht' : 2 ≤ S.card := by have := card_pos.mpr (p.nonempty hx); omega
  have del := p.tight j hj
  have eq := add_sum_erase S (capacity ht c) hj
  have hd : (S.card-1)*capacity ht c j ≤ x-1 := by
    have le : (∑ _ ∈ S.erase j, capacity ht c j) ≤ ∑ i ∈ S.erase j, capacity ht c i :=
      sum_le_sum fun i hi ↦ hmin i (mem_erase.mp hi).2
    rw [sum_const_nat (fun _ _ ↦ rfl),card_erase_of_mem hj] at le
    omega
  have pos : 1 ≤ capacity ht c j := by have := p.enough; omega
  have lt := Nat.mul_le_mul_left (S.card-1) pos
  have len := count_group ht p.sub
  exact .inr ⟨ht',prefix_length ht' (by omega) hd (by omega)⟩

private theorem list_block (c : Fin n) (L : Finset (Fin n)) :
    ∃ f : ℕ → Fin n, (∀ i, i < L.card → f i ∈ L) ∧
      ∀ z ∈ L, ∃ i, i < L.card ∧ f i = z := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe L)
  let f (i : ℕ) := if h : i < L.card then (e.symm ⟨i,h⟩).val else c
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    dsimp only [f]
    rw [dite_eq_left hi]
    exact Subtype.property _
  · intro z hz
    refine ⟨(e ⟨z,hz⟩).val,(e ⟨z,hz⟩).isLt,?_⟩
    dsimp only [f]
    rw [dite_eq_left (Fin.isLt _),Fin.eta,e.symm_apply_apply]

private theorem iso_of_edges {A B : SimpleGraph (Fin n)} (ha : A.IsTree) (hb : B.IsTree)
    (f : Fin n → Fin n) (hf : Function.Surjective f) (edges : ∀ i j, A.Adj i j → B.Adj (f i) (f j)) :
    Nonempty (B ≃g A) := by
  let e := Equiv.ofBijective f ((Finite.surjective_iff_bijective).mp hf)
  have le : A ≤ B.comap e := fun i j h ↦ edges i j h
  have tr : (B.comap e).IsTree := (Iso.comap e B).isTree_iff.mpr hb
  have eq := le_antisymm le ((isTree_iff_minimal_connected.mp tr).2 ha.connected le)
  rw [eq]
  exact ⟨(Iso.comap e B).symm⟩

/-- A centre, its two hubs, equal nonempty leaf groups and at most one
extra central leaf give the specified graph up to isomorphism. -/
theorem twin_of_blocks (ht : T.IsTree) (e : T.Adj c j) (f : T.Adj c k)
    (L R W : Finset (Fin n))
    (hp : 1 ≤ L.card) (hR : R.card = L.card) (hW : W.card ≤ 1)
    (hn : n = 2*L.card+3+W.card)
    (a : ∀ v ∈ L, T.Adj j v) (b : ∀ v ∈ R, T.Adj k v) (d : ∀ v ∈ W, T.Adj c v)
    (all : ∀ v, v = c ∨ v = j ∨ v = k ∨ v ∈ L ∨ v ∈ R ∨ v ∈ W) : Twin T := by
  obtain ⟨l,hl,sl⟩ := list_block c L
  obtain ⟨r,hr,sr⟩ := list_block c R
  obtain ⟨w,hw,sw⟩ := list_block c W
  let z (i : ℕ) : Fin n :=
    if i = 0 then c else if i = 1 then j else if i = 2 then k
    else if i ≤ L.card+2 then l (i-3)
    else if i ≤ 2*L.card+2 then r (i-(L.card+3))
    else w (i-(2*L.card+3))
  have left (i : ℕ) (hi : i < L.card) : z (i+3) = l i := by
    simp [z,show i+3 ≤ L.card+2 by omega]
  have right (i : ℕ) (hi : i < R.card) : z (i+(L.card+3)) = r i := by
    simp [z,show i+(L.card+3) ≠ 1 by omega,show i+(L.card+3) ≠ 2 by omega,show ¬ i+(L.card+3) ≤ L.card+2 by omega,
      show i+(L.card+3) ≤ 2*L.card+2 by omega]
  have central (i : ℕ) (hi : i < W.card) : z (i+(2*L.card+3)) = w i := by
    simp [z,show i+(2*L.card+3) ≠ 1 by omega,show i+(2*L.card+3) ≠ 2 by omega,show ¬ i+(2*L.card+3) ≤ L.card+2 by omega,
      show ¬ i+(2*L.card+3) ≤ 2*L.card+2 by omega]
  have sur : Function.Surjective (fun i : Fin n ↦ z i.val) := by
    intro v
    rcases all v with h|h|h|h|h|h
    · exact ⟨⟨0,by omega⟩,h.symm⟩
    · exact ⟨⟨1,by omega⟩,h.symm⟩
    · exact ⟨⟨2,by omega⟩,h.symm⟩
    · obtain ⟨i,hi,e⟩ := sl v h
      exact ⟨⟨i+3,by omega⟩,(left i hi).trans e⟩
    · obtain ⟨i,hi,e⟩ := sr v h
      exact ⟨⟨i+(L.card+3),by omega⟩,(right i hi).trans e⟩
    · obtain ⟨i,hi,e⟩ := sw v h
      exact ⟨⟨i+(2*L.card+3),by omega⟩,(central i hi).trans e⟩
  have edge (i : ℕ) (hi : 0 < i) (hn' : i < n) :
      T.Adj (z (twinParent L.card i)) (z i) := by
    by_cases h : i ≤ 2
    · have hi' : i = 1 ∨ i = 2 := by omega
      rcases hi' with rfl|rfl
      · exact e
      · exact f
    by_cases h₁ : i ≤ L.card+2
    · rw [twinParent,ite_eq_right h,ite_eq_left h₁]
      have eq : z i = l (i-3) := by simpa [Nat.sub_add_cancel (by omega : 3 ≤ i)] using
        (left (i-3) (by omega))
      rw [eq]
      exact a _ (hl _ (by omega))
    by_cases h₂ : i ≤ 2*L.card+2
    · rw [twinParent,ite_eq_right h,ite_eq_right h₁,ite_eq_left h₂]
      have eq : z i = r (i-(L.card+3)) := by
        simpa [Nat.sub_add_cancel (by omega : L.card+3 ≤ i)] using (right (i-(L.card+3)) (by omega))
      rw [eq]
      exact b _ (hr _ (by omega))
    rw [twinParent,ite_eq_right h,ite_eq_right h₁,ite_eq_right h₂]
    have eq : z i = w (i-(2*L.card+3)) := by
      simpa [Nat.sub_add_cancel (by omega : 2*L.card+3 ≤ i)] using (central (i-(2*L.card+3)) (by omega))
    rw [eq]
    exact d _ (hw _ (by omega))
  refine ⟨L.card,W.card,hp,hW,hn,iso_of_edges (parent_tree (by omega) (twinParent L.card) ?_)
    ht _ sur ?_⟩
  · intro i hi _
    unfold twinParent
    split_ifs <;> omega
  · intro u v huv
    rcases huv with ⟨h,g⟩ | ⟨h,g⟩
    · rw [← g]; exact edge _ (by omega) v.isLt
    · rw [← g]; exact (edge _ (by omega) u.isLt).symm

noncomputable def rest (ht : T.IsTree) (c : Fin n) (S : Finset (Fin n)) :=
  univ.erase c \ group ht c S

theorem rest_count (ht : T.IsTree) (hs : S ⊆ hubs T c) :
    (rest ht c S).card = n-1-(group ht c S).card := by
  rw [rest,card_sdiff_of_subset (group_subset ht hs),card_erase_of_mem (mem_univ _),card_fin]

theorem rest_hubs (ht : T.IsTree) (hs : S ⊆ hubs T c) :
    hubs T c \ S ⊆ rest ht c S := by
  intro v hv
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
  have e := mem_hubs.mp hv
  exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨e.ne.symm,mem_univ _⟩,mt (member_hub ht hs e).mp hn⟩

theorem leaf_adj (hs : SplitSide T s) (eq : hubs T c = sideB s)
    (e : T.Adj c j) (h : u ∈ (branch ht c j).erase j) : T.Adj j u := by
  obtain ⟨hne,hb⟩ := mem_erase.mp h
  have ne : u ≠ c := fun h ↦ missing ht e (h ▸ hb)
  have nc : ¬T.Adj c u := fun hu ↦ hne (unique hu e (root_mem ht c u) hb)
  have hu : s u = true := by
    by_contra no
    exact nc (mem_hubs.mp (eq.symm ▸ (mem_filter.mpr ⟨mem_univ _,no⟩ : u ∈ sideB s)))
  have : Nontrivial (Fin n) := ⟨c,j,e.ne⟩
  obtain ⟨w,hw⟩ := ht.connected.preconnected.exists_adj_of_nontrivial u
  have hw' : T.Adj c w := by
    rw [← mem_hubs,eq]
    exact mem_filter.mpr ⟨mem_univ _, fun h ↦ hs _ _ hw (hu.trans h.symm)⟩
  have inB := (same e hw ne hw'.ne.symm).mp hb
  have we := unique e hw' inB (root_mem ht c w)
  exact we.symm ▸ hw.symm

theorem rest_nonempty (ht : T.IsTree) (hs : S ⊆ hubs T c) (hp : 0 < (rest ht c S).card) :
    S.card < (hubs T c).card := by
  obtain ⟨v,hv⟩ := card_pos.mp hp
  obtain ⟨hv,ng⟩ := mem_sdiff.mp hv
  obtain ⟨l,e,h⟩ := cover ht (mem_erase.mp hv).1
  apply card_lt_card
  exact ⟨hs, fun rev ↦ ng (mem_biUnion.mpr ⟨l,rev (mem_hubs.mpr e),h⟩)⟩

theorem exceptional (hs : SplitSide T s) (hc : s c = true) (ha : 2 ≤ partSize s)
    (hb : 2 ≤ (sideB s).card) (bound : Balanced ht c)
    (p : Choice ht c ((partSize s+1)/2) S)
    (bad : (rest ht c S).card < ((sideB s).card+1)/2) : Twin T := by
  have size := side_count s
  have restsz := rest_count ht p.sub
  have many : 2 ≤ S.card ∧ (group ht c S).card ≤ 2*((partSize s+1)/2) :=
    (p.small bound (by omega)).resolve_left (by omega)
  obtain ⟨odd,hb',full,res⟩ := residual_exception ha hb rfl rfl many.2 (by omega)
  have hubsz := card_le_card (hubs_B hs hc)
  have subsetSize := card_le_card p.sub
  have hc' : S.card = 2 ∧ (hubs T c).card = (sideB s).card := by
    rcases hb' with h|h
    · omega
    · have := rest_nonempty ht p.sub (by omega)
      omega
  have eq := eq_of_subset_of_card_le (hubs_B hs hc) hc'.2.ge
  have re : hubs T c \ S = rest ht c S := by
    apply eq_of_subset_of_card_le (rest_hubs ht p.sub)
    rw [card_sdiff_of_subset p.sub]
    omega
  have all : ∀ w ∈ rest ht c S, T.Adj c w := by
    rw [← re]
    exact fun _ h ↦ mem_hubs.mp (mem_sdiff.mp h).1
  obtain ⟨j,k,ne,ej⟩ := card_eq_two.mp hc'.1
  have hj : j ∈ S := by rw [ej]; simp
  have hk : k ∈ S := by rw [ej]; simp
  have e := mem_hubs.mp (p.sub hj)
  have f := mem_hubs.mp (p.sub hk)
  have d1 := p.tight j hj
  have d2 := p.tight k hk
  have sum := count_group ht p.sub
  rw [ej,sum_pair ne,← ej] at sum
  rw [ej,show ({j,k} : Finset _).erase j = {k} by
    ext z; simp only [mem_erase,mem_insert,mem_singleton]; grind,sum_singleton] at d1
  rw [ej,show ({j,k} : Finset _).erase k = {j} by
    ext z; simp only [mem_erase,mem_insert,mem_singleton]; grind,sum_singleton] at d2
  have pairSize : ({j,k} : Finset _).card = 2 := ej ▸ hc'.1
  let L := (branch ht c j).erase j
  let R := (branch ht c k).erase k
  have lsz : L.card = capacity ht c j := card_erase_of_mem (root_mem ht c j)
  have rsz : R.card = capacity ht c k := card_erase_of_mem (root_mem ht c k)
  refine twin_of_blocks ht e f L R (rest ht c S) (by omega) (by omega) (by omega)
    (by omega) (fun _ h ↦ leaf_adj hs eq e h) (fun _ h ↦ leaf_adj hs eq f h) all ?_
  intro v
  by_cases vc : v = c
  · exact .inl vc
  by_cases vj : v = j
  · exact .inr (.inl vj)
  by_cases vk : v = k
  · exact .inr (.inr (.inl vk))
  right; right; right
  by_cases g : v ∈ group ht c S
  · obtain ⟨i,hi,h⟩ := mem_biUnion.mp g
    rw [ej,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact .inl (mem_erase.mpr ⟨vj,h⟩)
    · exact .inr (.inl (mem_erase.mpr ⟨vk,h⟩))
  · exact .inr (.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨vc,mem_univ _⟩,g⟩))

/-- A vertex belonging to every edge is the centre of a star. -/
theorem star_of_singleton (ht : T.IsTree) (c : Fin n)
    (h : ∀ i j, T.Adj i j → i = c ∨ j = c) : Star T := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le c.val) c.isLt
  let z : Fin n := ⟨0,by omega⟩
  let e := Equiv.swap c z
  have rule (v : Fin n) (hv : v ≠ c) : T.Adj c v := by
    have : Nontrivial (Fin n) := ⟨v,c,hv⟩
    obtain ⟨w,hw⟩ := ht.connected.preconnected.exists_adj_of_nontrivial v
    have ew := (h v w hw).resolve_left hv
    exact ew ▸ hw.symm
  have dz (i : Fin n) (a : i.val = 0) : e i = c := by
    have eq : i = z := Fin.ext a
    subst i; exact Equiv.swap_apply_right _ _
  have dn (i : Fin n) (a : 0 < i.val) : e i ≠ c := by
    intro eq
    have same := e.injective (eq.trans (dz z rfl).symm)
    exact (Nat.ne_of_gt a) (congrArg Fin.val same)
  apply iso_of_edges (parent_tree (by omega) (fun _ ↦ 0) (by intros; omega)) ht e e.surjective
  intro u v hu
  rcases hu with ⟨lt,eq⟩ | ⟨lt,eq⟩
  · rw [dz u eq.symm]; exact rule _ (dn v (by omega))
  · rw [dz v eq.symm]; exact (rule _ (dn u (by omega))).symm

theorem parts_two (hn : 2 ≤ n) (ht : T.IsTree) (ns : ¬Star T) (hs : SplitSide T s) :
    2 ≤ partSize s ∧ 2 ≤ (sideB s).card := by
  obtain ⟨u,v,e⟩ := has_edge hn ht
  have hv := hs u v e
  have both (b : Bool) : ∃ i, s i = b := by
    by_cases hb : s u = b
    · exact ⟨u,hb⟩
    exact ⟨v, by cases j : s u <;> cases k : s v <;> cases b <;> grind⟩
  have two (b : Bool) : ∃ i j, s i = b ∧ s j = b ∧ i ≠ j := by
    obtain ⟨i,h⟩ := both b
    by_contra! no
    apply ns
    refine star_of_singleton ht i ?_
    intro p q a
    have he := hs p q a
    have or : s p = b ∨ s q = b := by
      cases b <;> cases hp : s p <;> cases hq : s q <;> grind
    exact or.imp (fun hp ↦ no p i hp h) (fun hq ↦ no q i hq h)
  obtain ⟨i,j,hi,hj,ne⟩ := two true
  obtain ⟨k,l,hk,hl,ne'⟩ := two false
  unfold partSize sideB
  exact ⟨one_lt_card.mpr ⟨i,by simp [hi],j,by simp [hj],ne⟩,
    one_lt_card.mpr ⟨k,by simp [hk],l,by simp [hl],ne'⟩⟩

theorem ordinary (hn : 5 ≤ n) (ht : T.IsTree) (ns : ¬Star T) (nt : ¬Twin T) :
    ∃ (s : Fin n → Bool) (c : Fin n) (S : Finset (Fin n)),
      SplitSide T s ∧ s c = true ∧ 2 ≤ partSize s ∧ 2 ≤ n-partSize s ∧
      Choice ht c ((partSize s+1)/2) S ∧ (n-partSize s+1)/2 ≤ (rest ht c S).card := by
  obtain ⟨c,bal⟩ := exists_balanced ht
  obtain ⟨f⟩ := ht.colorable_two
  let s (v : Fin n) := decide (f v = f c)
  have hc : s c = true := by simp [s]
  have hs : SplitSide T s := by
    intro i j hij
    have ne := f.valid hij
    unfold s
    by_cases hi : f i = f c <;> by_cases hj : f j = f c <;> first | omega | simp [hi,hj]
  obtain ⟨ha,hb⟩ := parts_two (by omega) ht ns hs
  have size := side_count s
  obtain ⟨S,p⟩ := choose ht hs hc ha
  refine ⟨s,c,S,hs,hc,ha,by omega,p,?_⟩
  by_contra! bad
  exact nt (exceptional hs hc ha hb bal p (by omega))

end Cereceda.Centroid
