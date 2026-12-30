module
public import Model

/-! Integer lifts of proper three-colourings and their exact distance. -/

@[expose] public section
namespace Cereceda.Height
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {h k : V → ℤ}

def Slope (G : SimpleGraph V) (h : V → ℤ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → h u = h v + 1 ∨ h v = h u + 1

def tone (h : V → ℤ) (v : V) : Fin 3 := ⟨(h v % 3).toNat, by omega⟩

def Parity (h k : V → ℤ) : Prop := ∀ v, h v % 2 = k v % 2

def cost [Fintype V] (h k : V → ℤ) := ∑ v, (h v - k v).natAbs

theorem same_tone (x : V) : tone h x = tone k x ↔ h x % 3 = k x % 3 := by
  simp only [Fin.ext_iff, tone]
  omega

private def dy (x y : Fin 3) : ℤ := if ((x.val : ℤ) + 1) % 3 = y.val then 1 else -1

private def integral (c : V → Fin 3) {x y : V} : G.Walk x y → ℤ
  | .nil => 0
  | @Walk.cons _ _ u v _ _ q => dy (c u) (c v) + integral c q

private lemma integral_concat (c : V → Fin 3) {x y z : V} (p : G.Walk x y) (e : G.Adj y z) :
    integral c (p.concat e) = integral c p + dy (c y) (c z) := by
  induction p with
  | nil => simp [Walk.concat_nil, integral]
  | cons d q ih =>
    rw [Walk.concat_cons, integral, ih e, integral, add_assoc]

theorem proper (hh : Slope G h) : IsProper G (tone h) := by
  intro u v uv
  have := hh uv
  intro heq
  have he := congrArg Fin.val heq
  simp only [tone] at he
  omega

private lemma integral_color {c : V → Fin 3} (hc : IsProper G c)
    {x y : V} (p : G.Walk x y) :
    ((c x).val + integral c p : ℤ) % 3 = (c y).val := by
  induction p with
  | nil => simp only [integral]; omega
  | @cons u v w e p ih =>
    rw [integral]
    have ne := hc u v e
    have hd : ((c u).val + dy (c u) (c v) : ℤ) % 3 = (c v).val := by
      unfold dy
      split <;> omega
    omega

private lemma integral_parity {c d : V → Fin 3} {x y : V} (p : G.Walk x y) :
    integral c p % 2 = integral d p % 2 := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rw [integral, integral]
    unfold dy
    split <;> split <;> omega

private lemma integral_slope (ht : G.IsTree) (c : V → Fin 3)
    {o : V} {p : ∀ y : V, G.Walk o y} (hp : ∀ y, (p y).IsPath) (z : ℤ) :
    Slope G (fun y ↦ z + integral c (p y)) := by
  intro u v huv
  dsimp only
  by_cases hv : v ∈ (p u).support
  · rw [ht.isAcyclic.path_concat (hp v) (hp u) huv.symm hv, integral_concat]
    unfold dy
    split <;> omega
  · have hu := ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
      (hp v) (hp u) huv.symm hv
    rw [ht.isAcyclic.path_concat (hp u) (hp v) huv hu, integral_concat]
    unfold dy
    split <;> omega

/-- The unique path from the root integrates the edge increments. Normalizing each
root height to be even ensures a common parity at every vertex. -/
theorem tree_lifts (ht : G.IsTree) {α β : V → Fin 3}
    (ha : IsProper G α) (hb : IsProper G β) :
    ∃ h k : V → ℤ, Slope G h ∧ Slope G k ∧ Parity h k ∧ tone h = α ∧ tone k = β := by
  obtain ⟨o⟩ := ht.connected.nonempty
  choose p hp using fun v => (ht.existsUnique_path o v).exists
  let f (c : V → Fin 3) (v : V) : ℤ := -2 * (c o).val + integral c (p v)
  have hd (c : V → Fin 3) (hc : IsProper G c) : tone (f c) = c := by
    funext v
    apply Fin.ext
    have hr := integral_color hc (p v)
    simp only [tone, f]
    omega
  refine ⟨f α, f β, integral_slope ht α hp _, integral_slope ht β hp _, ?_, hd α ha, hd β hb⟩
  intro v
  have hr := integral_parity (c := α) (d := β) (p v)
  unfold f
  omega

private lemma difference_constant (hh : Slope G h) (hk : Slope G k)
    (hc : tone h = tone k) {x y : V} (p : G.Walk x y) : h x - k x = h y - k y := by
  induction p with
  | nil => rfl
  | @cons u v w e p ih =>
    have hu := (same_tone u).mp (congrFun hc u)
    have hv := (same_tone v).mp (congrFun hc v)
    have := hh e
    have := hk e
    omega

theorem uniqueness (hg : G.Connected) (hh : Slope G h) (hk : Slope G k)
    (hp : Parity h k) (hc : tone h = tone k) : ∃ z : ℤ, h = fun v ↦ k v + 6*z := by
  obtain ⟨o⟩ := hg.nonempty
  refine ⟨(h o - k o) / 6, ?_⟩
  funext v
  have hdiff := difference_constant hh hk hc (hg o v).some
  have := hp o
  have := (same_tone o).mp (congrFun hc o)
  omega

def Move (a b : V → Fin 3) : Prop :=
  ∀ u v, a u ≠ b u → a v ≠ b v → u = v

lemma cons {a b c : V → Fin 3} {m : ℕ}
    (ha : IsProper G a) (hm : Move a b) (hr : ReachableIn G b c m) :
    ReachableIn G a c (m+1) := by
  obtain ⟨f, hf, he, hp, hn⟩ := hr
  refine ⟨Fin.cases a f, rfl, ?_, ?_, ?_⟩
  · exact he
  · intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ j => exact hp j
  · intro i
    cases i using Fin.cases with
    | zero =>
      subst b
      exact hm
    | succ j =>
      exact hn j

lemma uncons {a c : V → Fin 3} {m : ℕ} (hr : ReachableIn G a c (m+1)) :
    ∃ b : V → Fin 3, Move a b ∧ IsProper G b ∧ ReachableIn G b c m := by
  obtain ⟨f, rfl, he, hp, hn⟩ := hr
  refine ⟨f (Fin.succ (0 : Fin (m+1))), hn 0, hp _, fun i ↦ f i.succ, rfl, ?_,
    fun i ↦ hp i.succ, ?_⟩
  · exact he
  · intro i
    exact hn i.succ

variable [Fintype V]

private lemma cost_shift {l : V → ℤ} {x : V} (he : ∀ v, v ≠ x → h v = l v) (k : V → ℤ) :
    cost h k + (l x - k x).natAbs = cost l k + (h x - k x).natAbs := by
  classical
  unfold cost
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase _ (fun v ↦ (l v - k v).natAbs) (Finset.mem_univ x)]
  have hs : (∑ v ∈ Finset.univ.erase x, (h v - k v).natAbs) =
      ∑ v ∈ Finset.univ.erase x, (l v - k v).natAbs := by
    refine Finset.sum_congr rfl ?_
    intro v hv
    rw [he v (Finset.mem_erase.mp hv).1]
  rw [hs]
  omega

omit [Fintype V] in
private lemma local_move {x : V} {l : V → ℤ} (hh : Slope G h)
    (he : ∀ v, v ≠ x → h v = l v) (hlocal : ∀ v, G.Adj x v → l x = h v + 1 ∨ h v = l x + 1) :
    Slope G l := by
  intro u v e
  by_cases hu : u = x
  · subst u
    rw [← he v e.ne.symm]
    exact hlocal v e
  by_cases hv : v = x
  · subst v
    rw [← he u hu]
    exact (hlocal u e.symm).symm
  rw [← he u hu, ← he v hv]
  exact hh e

omit [Fintype V] in
private lemma select_update {a : ℤ} {b : Fin 3} (hne : a % 3 ≠ b.val) :
    ∃ z : ℤ, (z = a + 2 ∨ z = a - 2) ∧ z % 3 = b.val := by
  by_cases hp : (a + 2) % 3 = b.val
  · exact ⟨_, .inl rfl, hp⟩
  exact ⟨_, .inr rfl, by omega⟩

/-- Every valid one-vertex step lifts, even when the graph has isolated vertices. -/
lemma lift_move {b : V → Fin 3} (hh : Slope G h) (hm : Move (tone h) b) (hb : IsProper G b) :
    ∃ l : V → ℤ, Slope G l ∧ Parity h l ∧ tone l = b ∧ ∀ k, cost h k ≤ cost l k + 2 := by
  classical
  by_cases eq : tone h = b
  · exact ⟨h, hh, fun _ ↦ rfl, eq, fun _ ↦ Nat.le_add_right _ _⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.mp eq
  have hchange : h x % 3 ≠ (b x).val := by
    intro he
    apply hx
    apply Fin.ext
    simp only [tone]
    omega
  obtain ⟨z, hz, hmod⟩ := select_update hchange
  let l := Function.update h x z
  have hxz : l x = z := Function.update_self x z h
  have hl : ∀ v, v ≠ x → h v = l v := fun v hv ↦ (Function.update_of_ne hv z h).symm
  have hc : tone l = b := by
    funext v
    by_cases hv : v = x
    · subst v
      apply Fin.ext
      simp only [tone, hxz]
      omega
    rw [← show tone h v = b v from by_contra fun hne ↦ hv (hm v x hne hx), same_tone, ← hl v hv]
  refine ⟨l, local_move hh hl ?_, ?_, hc, ?_⟩
  · intro v hv
    have hd := hh hv
    have hvn := hb x v hv
    rw [← hc] at hvn
    have hne : (l x % 3).toNat ≠ (l v % 3).toNat :=
      fun he ↦ hvn (Fin.ext he)
    rw [← hl v hv.ne.symm] at hne
    omega
  · intro v
    by_cases hv : v = x
    · subst v
      omega
    rw [hl v hv]
  · intro k
    have ht := cost_shift hl k
    omega

/-- The endpoint of a path of length at most m has a lift with L1 cost at most 2m. -/
theorem lift_path {b : V → Fin 3} {m : ℕ} (hh : Slope G h)
    (hr : ReachableIn G (tone h) b m) :
    ∃ k : V → ℤ, Slope G k ∧ Parity h k ∧ tone k = b ∧ cost h k ≤ 2*m := by
  induction m generalizing h with
  | zero =>
    obtain ⟨f, hf, he, _⟩ := hr
    exact ⟨h, hh, fun _ ↦ rfl, hf.symm.trans he, by simp [cost]⟩
  | succ m ih =>
    obtain ⟨a, hm, ha, hrest⟩ := uncons hr
    obtain ⟨l, hl, hp, rfl, hcost⟩ := lift_move hh hm ha
    obtain ⟨k, hk, hq, hc, hd⟩ := ih hl hrest
    exact ⟨k, hk, fun v ↦ (hp v).trans (hq v), hc, by have := hcost k; omega⟩

private theorem extremal_vertex (hh : Slope G h) (hk : Slope G k) (hne : h ≠ k) :
    ∃ x : V, (h x < k x ∧ ∀ y, G.Adj x y → h y = h x + 1) ∨
      (k x < h x ∧ ∀ y, G.Adj x y → h x = h y + 1) := by
  classical
  by_cases u : ∃ x, h x < k x
  · obtain ⟨x, hx⟩ := u
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun i ↦ h i < k i) h ⟨x, by simp [hx]⟩
    have hlt := (Finset.mem_filter.mp hv).2
    refine ⟨v, .inl ⟨hlt, ?_⟩⟩
    intro y vy
    have := hh vy
    have := hk vy
    by_contra e
    have hle := hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    omega
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    have hgt : k x < h x := by have : ¬h x < k x := fun he ↦ u ⟨_, he⟩; omega
    obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun i ↦ k i < h i) h ⟨x, by simp [hgt]⟩
    have hlt := (Finset.mem_filter.mp hv).2
    refine ⟨v, .inr ⟨hlt, ?_⟩⟩
    intro y vy
    have := hh vy
    have := hk vy
    by_contra e
    have hle := hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    omega

private theorem greedy (hh : Slope G h) (hk : Slope G k) (hp : Parity h k) (hne : h ≠ k) :
    ∃ l, Slope G l ∧ Parity l k ∧ Move (tone h) (tone l) ∧ cost h k = cost l k + 2 := by
  classical
  obtain ⟨x, hx⟩ := extremal_vertex hh hk hne
  let z := if h x < k x then h x + 2 else h x - 2
  let l := Function.update h x z
  have hxz : l x = z := Function.update_self x z h
  have hl : ∀ v, v ≠ x → h v = l v := fun v hv ↦ (Function.update_of_ne hv z h).symm
  have hpx := hp x
  refine ⟨l, local_move hh hl ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hxz]
    unfold z
    rcases hx with ⟨a,b⟩ | ⟨a,b⟩
    · rw [ite_eq_left a, b y hy]
      omega
    · rw [ite_eq_right (not_lt.mpr a.le)]
      have := b y hy
      omega
  · intro v
    by_cases hv : v = x
    · subst v
      rw [hxz]
      unfold z
      split <;> omega
    rw [← hl v hv, hp v]
  · have hm (v) (hv : tone h v ≠ tone l v) : v = x := by
      by_contra he
      exact hv ((same_tone _).mpr (by rw [hl v he]))
    exact fun u v hu hv ↦ (hm u hu).trans (hm v hv).symm
  · have hd := cost_shift hl k
    rw [hxz] at hd
    unfold z at hd
    rcases hx with ⟨a,_⟩ | ⟨a,_⟩ <;> split at hd <;> omega

/-- Move a lowest deficient vertex up or a highest excess vertex down. -/
theorem realize {m : ℕ} (hh : Slope G h) (hk : Slope G k) (hp : Parity h k)
    (hc : cost h k ≤ 2*m) : ReachableIn G (tone h) (tone k) m := by
  induction m generalizing h with
  | zero =>
    have heq : h = k := by
      funext v
      have hsum : cost h k = 0 := by omega
      unfold cost at hsum
      have hd := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hsum v
        (Finset.mem_univ v)
      omega
    subst k
    exact ⟨fun _ ↦ tone h, rfl, rfl, fun _ ↦ proper hh, fun i ↦ i.elim0⟩
  | succ m ih =>
    by_cases heq : h = k
    · subst k
      exact ⟨fun _ ↦ tone h, rfl, rfl, fun _ ↦ proper hh, fun _ _ _ e ↦ (e rfl).elim⟩
    obtain ⟨l, hl, hq, hm, hd⟩ := greedy hh hk hp heq
    exact cons (proper hh) hm (ih hl hq (by omega))

/-- The exact height formula for connected graphs with parity-compatible lifts.
The factor 2 avoids any rounding convention. -/
theorem distance_iff (hg : G.Connected) (hh : Slope G h) (hk : Slope G k) (hp : Parity h k)
    (m : ℕ) : ReachableIn G (tone h) (tone k) m ↔
      ∃ z : ℤ, cost h (fun v ↦ k v + 6*z) ≤ 2*m := by
  constructor
  · intro hr
    obtain ⟨l, hl, hq, he, hd⟩ := lift_path hh hr
    obtain ⟨z, rfl⟩ := uniqueness hg hl hk (fun v ↦ (hq v).symm.trans (hp v)) he
    exact ⟨z, hd⟩
  · rintro ⟨z, hz⟩
    let l := fun v ↦ k v + 6*z
    have hl : Slope G l := by
      intro u v e
      have := hk e
      unfold l
      omega
    have hq : Parity h l := by
      intro v
      have := hp v
      unfold l
      omega
    have he : tone l = tone k := by
      funext v
      rw [same_tone]
      unfold l
      omega
    rw [← he]
    exact realize hh hl hq hz

/-- Every pair of proper tree three-colourings has such a pair of lifts, and
the same two lifts work simultaneously for every candidate distance. -/
theorem tree_distance (ht : G.IsTree) {α β : V → Fin 3} (ha : IsProper G α)
    (hb : IsProper G β) : ∃ h k : V → ℤ,
      Slope G h ∧ Slope G k ∧ Parity h k ∧ tone h = α ∧ tone k = β ∧
      ∀ m, ReachableIn G α β m ↔ ∃ z : ℤ, cost h (fun v ↦ k v + 6*z) ≤ 2*m := by
  obtain ⟨h, k, hh, hk, hp, rfl, rfl⟩ := tree_lifts ht ha hb
  exact ⟨h, k, hh, hk, hp, rfl, rfl, distance_iff ht.connected hh hk hp⟩

theorem connected_three (ht : G.IsTree) {α β : V → Fin 3} (ha : IsProper G α)
    (hb : IsProper G β) : ∃ m, ReachableIn G α β m := by
  obtain ⟨h, k, hh, hk, hp, rfl, rfl⟩ := tree_lifts ht ha hb
  exact ⟨cost h k, realize hh hk hp (by omega)⟩

end Cereceda.Height
