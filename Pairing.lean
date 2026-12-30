module
public import Contraction

/-!
# Chain contraction and residual colours

Two colours belong to the same component if every predicate invariant
under the specified slot changes has the same value on them. The resulting
pairing does not require choices of orientations or a traversal order.
-/

@[expose] public section
namespace Cereceda.Pairing
open Finset Function Exchange

variable {I D : Type} [DecidableEq I] [DecidableEq D] {x y : I → D} {S R : Finset I}
  {a b c : D} {i : I}

def Link (x y : I → D) (S : Finset I) (a b : D) :=
  ∀ P : D → Prop, (∀ i ∈ S, P (x i) ↔ P (y i)) → (P a ↔ P b)

omit [DecidableEq I] [DecidableEq D] in
theorem Link.refl (a : D) : Link x y S a a := fun _ _ ↦ Iff.rfl

omit [DecidableEq I] [DecidableEq D] in
theorem Link.symm (h : Link x y S a b) : Link x y S b a :=
  fun P hp ↦ (h P hp).symm

omit [DecidableEq I] [DecidableEq D] in
theorem Link.trans (h : Link x y S a b) (k : Link x y S b c) : Link x y S a c :=
  fun P hp ↦ (h P hp).trans (k P hp)

omit [DecidableEq I] [DecidableEq D] in
theorem Link.flip (h : Link x y S a b) : Link y x S a b :=
  fun P hp ↦ h P fun i hi ↦ (hp i hi).symm

omit [DecidableEq I] [DecidableEq D] in
theorem Link.step (hi : i ∈ S) : Link x y S (x i) (y i) :=
  fun _ hp ↦ hp i hi

omit [DecidableEq I] [DecidableEq D] in
theorem Link.inv (a : D) (i : I) (hi : i ∈ S) :
    Link x y S a (x i) ↔ Link x y S a (y i) :=
  ⟨fun h ↦ h.trans (.step hi),fun h ↦ h.trans (Link.step hi).symm⟩

inductive Flow (x y : I → D) (S : Finset I) (a : D) : D → Prop where
  | start : Flow x y S a a
  | extend {j : I} (hj : j ∈ S) (h : Flow x y S a (y j)) : Flow x y S a (x j)

omit [DecidableEq I] in
theorem Link.unique (h : Link x y S a b) (hx : Injective x)
    (ha : a ∉ S.image x) (hb : b ∉ S.image x) : a = b := by
  have inv (i : I) (hi : i ∈ S) : Flow x y S a (x i) ↔ Flow x y S a (y i) := by
    refine ⟨?_,.extend hi⟩
    intro f
    generalize eq : x i = u at f
    cases f with
    | start => exact (ha (mem_image.mpr ⟨i,hi,eq⟩)).elim
    | @extend j hj h' => exact hx eq ▸ h'
  have f := (h _ inv).mp .start
  cases f with
  | start => rfl
  | extend hj _ => exact (hb (mem_image_of_mem x hj)).elim

variable [Fintype D]

omit [DecidableEq I] in
theorem partner (hx : Injective x) (hy : Injective y) (ha : a ∉ S.image x) :
    ∃ b, b ∉ S.image y ∧ Link x y S a b := by
  classical
  let K := univ.filter (Link x y S a)
  have card : (K ∩ S.image x).card = (K ∩ S.image y).card := by
    have f : S.filter (fun i ↦ Link x y S a (x i)) = S.filter (fun i ↦ Link x y S a (y i)) :=
      filter_congr (Link.inv a)
    have inter (z : I → D) : K ∩ S.image z = (S.image z).filter (Link x y S a) := by
      ext i
      simp only [K,mem_inter,mem_filter,mem_univ,true_and,and_comm]
    rw [inter x, inter y, filter_image, filter_image, card_image_of_injective _ hx,
      card_image_of_injective _ hy, f]
  have hp : 0 < (K \ S.image x).card :=
    card_pos.mpr ⟨a, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,.refl _⟩,ha⟩⟩
  have hq : 0 < (K \ S.image y).card := by
    have := card_inter_add_card_sdiff K (S.image x)
    have := card_inter_add_card_sdiff K (S.image y)
    omega
  obtain ⟨b,hb⟩ := card_pos.mp hq
  obtain ⟨hu,hb⟩ := mem_sdiff.mp hb
  exact ⟨b,hb,(mem_filter.mp hu).2⟩

def avail (x : I → D) (S : Finset I) := univ \ S.image x

omit [DecidableEq I] in
@[simp] theorem mem_avail : a ∈ avail x S ↔ a ∉ S.image x := by simp [avail]

omit [DecidableEq I] in
theorem pairing (S : Finset I) (hx : Injective x) (hy : Injective y) :
    ∃ e : ↥(avail x S) ≃ ↥(avail y S),
      (∀ a, Link x y S a.val (e a).val) ∧
      (∀ a, (e a).val ≠ a.val ↔ a.val ∈ S.image y) := by
  choose f fresh linked using fun a : ↥(avail x S) ↦ partner hx hy (mem_avail.mp a.property)
  let g (a : ↥(avail x S)) : ↥(avail y S) := ⟨f a,mem_avail.mpr (fresh a)⟩
  have inj : Injective g := by
    intro a b e
    have he : f a = f b := congrArg Subtype.val e
    have h := linked a
    rw [he] at h
    exact Subtype.ext ((h.trans (linked b).symm).unique hx
      (mem_avail.mp a.property) (mem_avail.mp b.property))
  have bij : Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨inj,?_⟩
    rw [Fintype.card_coe (avail x S), Fintype.card_coe (avail y S), avail, avail,
      card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
      card_image_of_injective _ hx,card_image_of_injective _ hy]
  refine ⟨Equiv.ofBijective g bij,linked,fun a ↦ ?_⟩
  change f a ≠ a.val ↔ a.val ∈ S.image y
  constructor
  · intro ne
    by_contra hn
    exact ne ((linked a).flip.symm.unique hy (fresh a) hn)
  · intro ha e
    exact fresh a (e.symm ▸ ha)

omit [DecidableEq D] [Fintype D] in
theorem add_link : Link x y (insert i S) a b ↔
    Link x y S a b ∨
      (Link x y S a (x i) ∧ Link x y S b (y i)) ∨
      (Link x y S a (y i) ∧ Link x y S b (x i)) := by
  constructor
  · intro h
    by_cases hb : Link x y S a b
    · exact .inl hb
    right
    have side {c d : D} (hc : Link x y (insert i S) c d)
        (hne : ¬ Link x y S c d) :
        Link x y S c (x i) ∨ Link x y S c (y i) := by
      by_contra hn
      have inv : ∀ j ∈ insert i S, Link x y S c (x j) ↔ Link x y S c (y j) := by
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact ⟨fun l ↦ (hn (.inl l)).elim, fun l ↦ (hn (.inr l)).elim⟩
        · exact Link.inv c j hj
      exact hne ((hc _ inv).mp (.refl c))
    rcases side h hb with hx | hy <;> rcases side h.symm (fun l ↦ hb l.symm) with hx' | hy'
    · exact (hb (hx.trans hx'.symm)).elim
    · exact .inl ⟨hx,hy'⟩
    · exact .inr ⟨hy,hx'⟩
    · exact (hb (hy.trans hy'.symm)).elim
  · intro h P hp
    have inv : ∀ j ∈ S, P (x j) ↔ P (y j) := fun j hj ↦ hp j (mem_insert_of_mem hj)
    have one := hp i (mem_insert_self _ _)
    rcases h with h | ⟨h,k⟩ | ⟨h,k⟩
    · exact h P inv
    · exact (h P inv).trans (one.trans (k P inv).symm)
    · exact (h P inv).trans (one.symm.trans (k P inv).symm)

omit [DecidableEq I] [Fintype D] in
theorem in_image (A : Finset I) (hx : Injective x) : x i ∈ A.image x ↔ i ∈ A := by
  refine ⟨fun h ↦ ?_, mem_image_of_mem x⟩
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  exact hx e ▸ hj

variable [Fintype I]

omit [DecidableEq I] [Fintype D] in
theorem Closed.inv (hx : Injective x) (hy : Injective y) (hR : Exchange.Closed x y R)
    (l : Link x y S (x i) (x j)) (hi : i ∈ R) : j ∈ R := by
  have inv (k : I) (_ : k ∈ S) : x k ∈ R.image x ↔ y k ∈ R.image x := by
    conv_rhs => rw [hR.2.2]
    simp only [in_image _ hx,in_image _ hy]
  have m := (l _ inv).mp (mem_image_of_mem x hi)
  exact (in_image _ hx).mp m

omit [Fintype D] in
theorem cycle_extra (hx : Injective x) (hy : Injective y) (fresh : i ∉ S) :
    (∃ R ∈ cycles x y, i ∈ R ∧ R ⊆ insert i S) ↔
      x i ≠ y i ∧ Link x y S (x i) (y i) := by
  constructor
  · rintro ⟨R,hR,hi,sub⟩
    have cl := (mem_cycles.mp hR).1
    refine ⟨mem_moved.mp (cl.2.1 hi), ?_⟩
    intro P hp
    classical
    have h : (R.filter fun j ↦ P (x j)).card = (R.filter fun j ↦ P (y j)).card := by
      have e := congrArg (filter P) cl.2.2
      rw [filter_image,filter_image] at e
      have := congrArg card e
      rwa [card_image_of_injective _ hx,card_image_of_injective _ hy] at this
    have rest : (R.erase i).filter (fun j ↦ P (x j)) = (R.erase i).filter (fun j ↦ P (y j)) := by
      apply filter_congr
      intro j hj
      obtain ⟨ne,hr⟩ := mem_erase.mp hj
      exact hp j ((mem_insert.mp (sub hr)).resolve_left ne)
    rw [← insert_erase hi,filter_insert,filter_insert,rest] at h
    split_ifs at h <;> simp_all only [card_insert_of_notMem (show i ∉
      (R.erase i).filter (fun j ↦ P (y j)) from by simp),iff_true,
      Nat.add_one_ne_self]; omega
  · rintro ⟨ne,l⟩
    classical
    let U := (insert i S).filter (fun j ↦ Link x y S (x i) (x j))
    have hU : Exchange.Closed x y U := by
      have hi : i ∈ U := mem_filter.mpr ⟨mem_insert_self _ _,.refl _⟩
      refine ⟨⟨i,hi⟩,?_,?_⟩
      · intro j hj
        apply mem_moved.mpr
        intro fixed
        have inv (k : I) (_ : k ∈ S) : x k = x j ↔ y k = x j := by
          conv_rhs => rw [fixed]
          exact hx.eq_iff.trans hy.eq_iff.symm
        have eq := hx (((mem_filter.mp hj).2 (fun c ↦ c = x j) inv).mpr rfl)
        exact ne (eq.symm ▸ fixed)
      · apply eq_of_subset_of_card_le
        · apply image_subset_iff.mpr
          intro j hj
          have lj := (mem_filter.mp hj).2
          by_cases present : x j ∈ S.image y
          · obtain ⟨k,hk,eq⟩ := mem_image.mp present
            have lk := (Link.inv (x:=x) (y:=y) (x i) k hk).mpr (by rwa [eq])
            exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_insert_of_mem hk,lk⟩,eq⟩
          · have empty : y i ∉ S.image y := by rwa [in_image _ hy]
            exact mem_image.mpr ⟨i,hi,(l.symm.trans lj).flip.unique hy empty present⟩
        · rw [card_image_of_injective _ hx,card_image_of_injective _ hy]
    obtain ⟨R,hr,hs⟩ := hU.contains_cycle
    have cl := (mem_cycles.mp hr).1
    obtain ⟨j,hj⟩ := cl.1
    exact ⟨R,hr,Closed.inv hx hy cl (mem_filter.mp (hs hj)).2.symm hj,
      fun _ h ↦ (mem_filter.mp (hs h)).1⟩

noncomputable def subtotal (w : I → ℕ) (x y : I → D) (S : Finset I) :=
  (∑ i ∈ S, if x i = y i then 0 else w i) +
    ∑ z ∈ (cycles x y).attach, if z.val ⊆ S then cheapest w z else 0

variable {w : I → ℕ} {q : ℕ}

omit [Fintype D] in
theorem subtotal_univ : subtotal w x y univ = toll w x y := by
  simp [subtotal,toll,moved,sum_filter]

open scoped Classical in
omit [Fintype D] in
theorem increment (hx : Injective x) (hy : Injective y) (hi : i ∉ S)
    (price : ∀ z : ↥(cycles x y), i ∈ z.val → z.val ⊆ insert i S → cheapest w z = q) :
    subtotal w x y (insert i S) = subtotal w x y S + (if x i = y i then 0 else w i) +
      (if x i ≠ y i ∧ Link x y S (x i) (y i) then q else 0) := by
  let d (z : ↥(cycles x y)) := if i ∈ z.val ∧ z.val ⊆ insert i S then cheapest w z else 0
  have pair (z : ↥(cycles x y)) :
      (if z.val ⊆ insert i S then cheapest w z else 0) =
      (if z.val ⊆ S then cheapest w z else 0) + d z := by
    unfold d
    by_cases h : z.val ⊆ insert i S
    · by_cases h' : i ∈ z.val
      · have hs : ¬ z.val ⊆ S := fun sub ↦ hi (sub h')
        simp [h,h',hs]
      · have hs : z.val ⊆ S := by
          intro j hj
          exact (mem_insert.mp (h hj)).resolve_left (fun e ↦ h' (e ▸ hj))
        simp [h,h',hs]
    · have hs : ¬ z.val ⊆ S := fun sub ↦ h (sub.trans (subset_insert _ _))
      simp [h,hs]
  have charge : (∑ z ∈ (cycles x y).attach, d z) =
      if x i ≠ y i ∧ Link x y S (x i) (y i) then q else 0 := by
    split
    · next yes =>
      obtain ⟨Z,hZ,mem,sub⟩ := (cycle_extra hx hy hi).mpr yes
      let z : ↥(cycles x y) := ⟨Z,hZ⟩
      rw [sum_eq_single_of_mem z (mem_attach _ z)]
      · exact (ite_eq_left (show i ∈ z.val ∧ z.val ⊆ insert i S from ⟨mem,sub⟩)).trans (price z mem sub)
      · intro t _ ne
        have hn : i ∉ t.val := fun h ↦ ne (Subtype.ext (cycle_unique hx hy t.property hZ h mem))
        simp [d,hn]
    · next no =>
      apply sum_eq_zero
      intro z _
      exact ite_eq_right (fun h ↦ no ((cycle_extra hx hy hi).mp ⟨z.val,z.property,h⟩))
  unfold subtotal
  simp_rw [pair]
  rw [sum_insert hi,sum_add_distrib,charge]
  omega

omit [Fintype D] in
theorem unit_min (pos : ∀ j, 1 ≤ w j) (z : ↥(cycles x y))
    (hj : i ∈ z.val) (hw : w i = 1) : cheapest w z = 1 := by
  unfold cheapest
  apply le_antisymm
  · exact min'_le _ _ (hw ▸ mem_image_of_mem w hj)
  · refine le_min' _ _ _ ?_
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact pos j

omit [Fintype D] in
theorem first_price (pos : ∀ j, 1 ≤ w j) (fees : ∀ j ∈ S, w j = 1)
    (z : ↥(cycles x y)) (hi : i ∈ z.val) (hs : z.val ⊆ insert i S) :
    cheapest w z = 1 := by
  have h := (mem_cycles.mp z.property).1
  obtain ⟨j,hj,eq⟩ := h.next hi
  have ne : j ≠ i := fun e ↦ mem_moved.mp (h.2.1 hi) (e ▸ eq)
  exact unit_min pos z hj (fees j ((mem_insert.mp (hs hj)).resolve_left ne))

omit [Fintype D] in
theorem second_price {j : I} (hx : Injective x) (_hne : i ≠ j) (pos : ∀ k, 1 ≤ w k)
    (fees : ∀ k ∈ S, w k = 1)
    (z : ↥(cycles x y)) (hj : j ∈ z.val) (hs : z.val ⊆ insert j (insert i S)) :
    cheapest w z = if x i = y j ∧ x j = y i then min (w i) (w j) else 1 := by
  have h := (mem_cycles.mp z.property).1
  obtain ⟨k,hk,eq⟩ := h.next hj
  have kne : k ≠ j := fun e ↦ mem_moved.mp (h.2.1 hj) (e ▸ eq)
  split
  · next swap =>
    have ki : k = i := hx (eq.trans swap.1.symm)
    subst k
    have pair : Exchange.Closed x y {i,j} := by
      refine ⟨⟨j,by simp⟩,(show ({i,j} : Finset I) ⊆ z.val from insert_subset_iff.mpr ⟨hk,singleton_subset_iff.mpr hj⟩).trans h.2.1,?_⟩
      simp only [image_insert,image_singleton,swap.1,swap.2]
      ext k; simp [or_comm]
    have hz := (mem_cycles.mp z.property).2 _ (insert_subset_iff.mpr ⟨hk,singleton_subset_iff.mpr hj⟩) pair
    unfold cheapest
    generalize_proofs hproof
    revert hproof
    rw [← hz,image_insert,image_singleton]
    exact fun _ ↦ min'_pair _ _
  · next no =>
    rcases mem_insert.mp ((mem_insert.mp (hs hk)).resolve_left kne) with rfl | mem
    · obtain ⟨l,hl,e⟩ := h.prev hj
      have lne : l ≠ j := fun he ↦ mem_moved.mp (h.2.1 hj) (he ▸ e.symm)
      have lnk : l ≠ k := fun he ↦ no ⟨eq,he ▸ e.symm⟩
      exact unit_min pos z hl (fees l ((mem_insert.mp
        ((mem_insert.mp (hs hl)).resolve_left lne)).resolve_left lnk))
    · exact unit_min pos z hk (fees k mem)

section Restriction
variable {J : Type} [Fintype J] [DecidableEq J] {e : J → I}

omit [Fintype D] [DecidableEq J] in
theorem closed_map (_he : Injective e) {Z : Finset J} :
    Exchange.Closed x y (Z.image e) ↔ Exchange.Closed (x ∘ e) (y ∘ e) Z := by
  have sub : Z.image e ⊆ moved x y ↔ Z ⊆ moved (x ∘ e) (y ∘ e) := by
    rw [image_subset_iff]
    simp only [Finset.subset_iff,mem_moved,comp_apply]
  simp only [Exchange.Closed,image_image,image_nonempty,sub]

omit [Fintype D] in
theorem cycles_map (he : Injective e) {Z : Finset J} :
    Z.image e ∈ cycles x y ↔ Z ∈ cycles (x ∘ e) (y ∘ e) := by
  rw [mem_cycles,mem_cycles,closed_map he]
  constructor
  · rintro ⟨cl,m⟩
    refine ⟨cl,fun R hr hR ↦ (image_inj he).mp ?_⟩
    exact m _ ((image_subset_image_iff he).mpr hr) ((closed_map he).mpr hR)
  · rintro ⟨cl,m⟩
    refine ⟨cl,?_⟩
    intro R hr hR
    obtain ⟨T,ht,rfl⟩ := subset_image_iff.mp hr
    rw [m T ht ((closed_map he).mp hR)]

omit [Fintype D] in
theorem subtotal_image (he : Injective e) :
    subtotal w x y (univ.image e) = toll (w ∘ e) (x ∘ e) (y ∘ e) := by
  unfold subtotal
  rw [sum_image he.injOn,← subtotal_univ]
  unfold subtotal
  simp only [comp_apply,subset_univ,ite_true]
  congr 1
  rw [← sum_filter]
  symm
  let g (z : ↥(cycles (x ∘ e) (y ∘ e))) : ↥(cycles x y) :=
    ⟨z.val.image e, (cycles_map he).mpr z.property⟩
  apply sum_bij (fun z _ ↦ g z)
  · intro z _
    exact mem_filter.mpr ⟨mem_attach _ _, (image_subset_image_iff he).mpr (subset_univ _)⟩
  · intro z _ z' _ h
    exact Subtype.ext ((image_inj he).mp (congrArg Subtype.val h))
  · intro z hz
    obtain ⟨R,_,eq⟩ := subset_image_iff.mp (mem_filter.mp hz).2
    have hr := (cycles_map (x:=x) (y:=y) he).mp (eq.symm ▸ z.property)
    exact ⟨⟨R,hr⟩, mem_attach _ _,Subtype.ext eq⟩
  · intro z _
    unfold cheapest
    apply le_antisymm
    · refine le_min' _ _ _ ?_
      intro a ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      obtain ⟨k,hk,rfl⟩ := mem_image.mp (show j ∈ z.val.image e from hj)
      exact min'_le _ _ (mem_image_of_mem _ hk)
    · refine le_min' _ _ _ ?_
      intro a ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      exact min'_le _ _ (mem_image_of_mem w (show e j ∈ (g z).val from mem_image_of_mem e hj))

end Restriction

section Labels

theorem prescribed {A B : Type} [Fintype A] [Fintype B] (P : A → Prop) (Q : B → Prop)
    [DecidablePred P] [DecidablePred Q] (size : Fintype.card A = Fintype.card B)
    (count : Fintype.card {a // P a} = Fintype.card {b // Q b}) :
    ∃ f : A ≃ B, ∀ a, Q (f a) ↔ P a := by
  let yes := Fintype.equivOfCardEq count
  let no : {a // ¬P a} ≃ {b // ¬Q b} := Fintype.equivOfCardEq
    (by rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,size,count])
  let f := (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr yes no).trans (Equiv.sumCompl Q))
  refine ⟨f,fun a ↦ ?_⟩
  by_cases ha : P a
  · rw [iff_true_intro ha]
    simp only [f,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos ha]
    exact iff_true_intro (yes ⟨a,ha⟩).property
  · rw [iff_false_intro ha]
    simp only [f,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg ha]
    exact iff_false_intro (no ⟨a,ha⟩).property

variable {r t : ℕ} {p q : Clique.Row r}

theorem count_three (ht : t ≤ 3) :
    Fintype.card {a : Fin 3 // a.val < t} = t := by
  rw [Fintype.card_subtype]
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> decide

theorem marked_count (p q : Clique.Row r) :
    Fintype.card {a : ↥(pool p) // a.val ∈ univ.image q} = Clique.diff p q := by
  rw [Fintype.card_subtype,Clique.diff]
  apply card_bij (fun a _ ↦ a.val)
  · intro a ha
    exact mem_sdiff.mpr ⟨(mem_filter.mp ha).2,(mem_sdiff.mp a.property).2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro c hc
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hc
    exact ⟨⟨c,mem_sdiff.mpr ⟨mem_univ _,h₂⟩⟩,mem_filter.mpr ⟨mem_univ _,h₁⟩,rfl⟩

def Matched (p q : Clique.Row r) (f : Labels p) (g : Labels q) :=
  ∀ i j : Fin 3,
    (Link p q univ (f.symm i).val (g.symm j).val ↔ i = j) ∧
    ((f.symm i).val = (g.symm j).val ↔ i = j ∧ ¬ i.val < Clique.diff p q)

/-- The first t names are exactly the changed palette positions. All other
names identify literal colours shared by the two residual palettes. -/
theorem matched_labels (hp : Injective p) (hq : Injective q) :
    ∃ f : Labels p, ∃ g : Labels q, Matched p q f g := by
  obtain ⟨e,links,moves⟩ := pairing univ hp hq
  have size : Fintype.card ↥(pool p) = Fintype.card (Fin 3) := by
    rw [Fintype.card_coe (pool p),pool,card_sdiff_of_subset (subset_univ _),
      card_image_of_injective _ hp,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨f,hf⟩ := prescribed (fun a : ↥(pool p) ↦ a.val ∈ univ.image q)
    (fun b : Fin 3 ↦ b.val < Clique.diff p q) size
    ((marked_count p q).trans (count_three (Clique.diff_bounds hp hq).1).symm)
  let g : Labels q := e.symm.trans f
  refine ⟨f,g,fun i j ↦ ?_⟩
  have spec : Link p q univ (f.symm j).val (g.symm j).val := links (f.symm j)
  have link_iff : Link p q univ (f.symm i).val (g.symm j).val ↔ i = j := by
    constructor
    · intro l
      exact f.symm.injective (Subtype.ext ((l.trans spec.symm).unique hp
        (mem_sdiff.mp (f.symm i).property).2 (mem_sdiff.mp (f.symm j).property).2))
    · rintro rfl; exact spec
  refine ⟨link_iff, ?_⟩
  have moved : (g.symm i).val ≠ (f.symm i).val ↔ i.val < Clique.diff p q := by
    have h := hf (f.symm i)
    rw [f.apply_symm_apply] at h
    exact (moves (f.symm i)).trans h.symm
  constructor
  · intro eq
    have hij := link_iff.mp (by rw [eq]; exact .refl _)
    subst j
    exact ⟨rfl, fun lt ↦ moved.mpr lt eq.symm⟩
  · rintro ⟨rfl,h⟩
    exact (not_ne_iff.mp (mt moved.mp h)).symm

open Gates
variable {a b : ℕ} {f : Labels p} {g : Labels q}

def core (r : ℕ) : Finset (Fin r ⊕ Bool) := univ.image Sum.inl

theorem core_mem (i : Fin r) : Sum.inl i ∈ core r := mem_image_of_mem _ (mem_univ _)

@[simp] theorem not_core (r : ℕ) (v : Bool) : Sum.inr v ∉ core r := by
  simp [core]

theorem core_all (r : ℕ) :
    (univ : Finset (Fin r ⊕ Bool)) = insert (.inr false) (insert (.inr true) (core r)) := by
  ext z
  rcases z with i | b
  · simp [core_mem]
  · cases b <;> simp

theorem full_inj (hp : Injective p) (f : Labels p) (u : Door) :
    Injective (fullRow f u) := by
  have disjoint (i : Fin r) (b : Bool) : p i ≠ (f.symm (u.paint b)).val := by
    intro h
    exact (mem_sdiff.mp (f.symm (u.paint b)).property).2 (mem_image.mpr ⟨i,mem_univ _,h⟩)
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (hp h)
  · exact (disjoint i j h).elim
  · exact (disjoint j i h.symm).elim
  · exact congrArg Sum.inr (u.paint_inj (f.symm.injective (Subtype.ext h)))

theorem core_toll {u v : Door} :
    subtotal (fees r a b) (fullRow f u) (fullRow g v) (core r) = Clique.cost p q :=
  subtotal_image (w := fees r a b) (x := fullRow f u) (y := fullRow g v)
    (show Injective (Sum.inl : Fin r → Fin r ⊕ Bool) from fun _ _ h ↦ Sum.inl.inj h)

theorem core_link {u v : Door} {i j : Fin (r+3)} :
    Link (fullRow f u) (fullRow g v) (core r) i j ↔ Link p q univ i j := by
  constructor
  · intro l P h
    apply l P
    intro k hk
    obtain ⟨w,_,rfl⟩ := mem_image.mp hk
    exact h w (mem_univ w)
  · intro l P h
    exact l P fun k _ ↦ h _ (core_mem k)

theorem pos_fees (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin r ⊕ Bool) : 1 ≤ fees r a b i := by
  rcases i with i|i
  · exact le_rfl
  cases i
  · exact hb
  · exact ha

theorem core_fee (i : Fin r ⊕ Bool) (hi : i ∈ core r) : fees r a b i = 1 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  rfl

theorem linked_after (hp : Injective p) (h : Matched p q f g) (u v : Door) :
    Link (fullRow f u) (fullRow g v) (insert (.inr true) (core r))
      (fullRow f u (.inr false)) (fullRow g v (.inr false)) ↔
    u.right = v.right ∨ (u.left = v.right ∧ u.right = v.left) := by
  rw [add_link,core_link,core_link,core_link,core_link,core_link]
  have diff : ¬Link p q univ (fullRow f u (.inr false)) (fullRow f u (.inr true)) := by
    intro rel
    have eq := rel.unique hp (mem_sdiff.mp (f.symm (u.paint false)).property).2
      (mem_sdiff.mp (f.symm (u.paint true)).property).2
    exact Bool.false_ne_true (u.paint_inj (f.symm.injective (Subtype.ext eq)))
  have one : Link p q univ (fullRow f u (.inr false)) (fullRow g v (.inr false)) ↔
      u.right = v.right := (h (u.paint false) (v.paint false)).1.trans Fin.ext_iff
  have two : Link p q univ (fullRow f u (.inr false)) (fullRow g v (.inr true)) ↔
      u.right = v.left := (h (u.paint false) (v.paint true)).1.trans Fin.ext_iff
  have three : Link p q univ (fullRow g v (.inr false)) (fullRow f u (.inr true)) ↔
      u.left = v.right :=
    (show Link p q univ (fullRow g v (.inr false)) (fullRow f u (.inr true)) ↔
        Link p q univ (fullRow f u (.inr true)) (fullRow g v (.inr false)) from
      ⟨Link.symm,Link.symm⟩).trans ((h (u.paint true) (v.paint false)).1.trans Fin.ext_iff)
  simp only [diff,false_and,false_or,one,two,three,and_comm]

theorem single_fee (t a i j : ℕ) :
    (if i=j ∧ ¬i<t then 0 else a) + (if ¬(i=j ∧ ¬i<t) ∧ i=j then 1 else 0) =
      slot t a i j := by
  unfold slot
  split_ifs <;> omega

theorem second_fee {i j k l : ℕ} (h : i ≠ j) (t a b : ℕ) :
    (if j=l ∧ ¬j<t then 0 else b) +
    (if ¬(j=l ∧ ¬j<t) ∧ (j=l ∨ (i=l ∧ j=k)) then
      (if (i=l ∧ ¬i<t) ∧ (j=k ∧ ¬j<t) then min a b else 1) else 0) =
    slot t b j l +
    if i=l ∧ j=k then (if i<t ∨ j<t then 1 else min a b) else 0 := by
  by_cases swap : i=l ∧ j=k
  · obtain ⟨rfl,rfl⟩ := swap
    by_cases hi : i < t <;> by_cases hj : j < t <;> simp [slot,h.symm,hi,hj]
  · have no : ¬ ((i=l ∧ ¬i<t) ∧ (j=k ∧ ¬j<t)) := fun hp ↦ swap ⟨hp.1.1,hp.2.1⟩
    simp only [swap,no,or_false,ite_false,add_zero]
    exact single_fee t b j l

open scoped Classical in
theorem first_increment (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : Injective p) (hq : Injective q)
    (h : Matched p q f g) (u v : Door) :
    subtotal (fees r a b) (fullRow f u) (fullRow g v) (insert (.inr true) (core r)) =
    Clique.cost p q + slot (Clique.diff p q) a u.left v.left := by
  have h₁ : fullRow f u (.inr true) = fullRow g v (.inr true) ↔
      u.left = v.left ∧ ¬u.left < Clique.diff p q :=
    (h (u.paint true) (v.paint true)).2.trans (and_congr_left' Fin.ext_iff)
  have h₂ : Link (fullRow f u) (fullRow g v) (core r)
      (fullRow f u (.inr true)) (fullRow g v (.inr true)) ↔ u.left = v.left :=
    core_link.trans ((h (u.paint true) (v.paint true)).1.trans Fin.ext_iff)
  have price := first_price (i := (Sum.inr true : Fin r ⊕ Bool))
    (x := fullRow f u) (y := fullRow g v) (pos_fees ha hb) core_fee
  rw [increment (full_inj hp f u) (full_inj hq g v) (not_core r true) price,
    core_toll, Nat.add_assoc]
  simp only [ne_eq,h₁,h₂,fees,Sum.elim_inr,ite_true]
  exact congrArg _ (single_fee _ _ _ _)

open scoped Classical in
theorem toll_formula (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : Injective p) (hq : Injective q)
    (h : Matched p q f g) (u v : Door) :
    toll (fees r a b) (fullRow f u) (fullRow g v) =
      Clique.cost p q + K a b (Clique.diff p q) u v := by
  have h₁ : fullRow f u (.inr false) = fullRow g v (.inr false) ↔
      u.right = v.right ∧ ¬u.right < Clique.diff p q :=
    (h (u.paint false) (v.paint false)).2.trans (and_congr_left' Fin.ext_iff)
  have h₂ : fullRow f u (.inr true) = fullRow g v (.inr false) ↔
      u.left = v.right ∧ ¬u.left < Clique.diff p q :=
    (h (u.paint true) (v.paint false)).2.trans (and_congr_left' Fin.ext_iff)
  have h₃ : fullRow f u (.inr false) = fullRow g v (.inr true) ↔
      u.right = v.left ∧ ¬u.right < Clique.diff p q :=
    (h (u.paint false) (v.paint true)).2.trans (and_congr_left' Fin.ext_iff)
  have price := second_price (i := (Sum.inr true : Fin r ⊕ Bool)) (j := .inr false)
    (y := fullRow g v) (full_inj hp f u) (by simp) (pos_fees ha hb) core_fee
  have fresh : (Sum.inr false : Fin r ⊕ Bool) ∉ insert (.inr true) (core r) := by simp
  have neq : u.left ≠ u.right := by cases u <;> decide
  rw [← subtotal_univ, core_all, increment (full_inj hp f u) (full_inj hq g v) fresh price,
    first_increment ha hb hp hq h, Nat.add_assoc]
  simp only [ne_eq,h₁,h₂,h₃,linked_after hp h u v,fees,Sum.elim_inr,ite_true,
    Bool.false_eq_true,ite_false]
  rw [second_fee neq,K]
  omega

/-- All 36 pairs for one fixed choice of names and any positive side weights. -/
theorem contraction (r : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : Contraction r a b := by
  intro p q hp hq _
  obtain ⟨f,g,h⟩ := matched_labels hp hq
  exact ⟨f,g,toll_formula ha hb hp hq h⟩

end Labels
end Cereceda.Pairing
