module
public import Extrema
public import Clique
public import Mathlib.Tactic.FinCases

/-! # From a three-label contraction of the slot toll to the full diameter
The hypothesis in this file involves only two injections and two extra
weighted slots. There are no recolouring paths in that hypothesis. -/
@[expose] public section
namespace Cereceda
open Gates
variable {n r m : ℕ} {T : SimpleGraph (Fin n)} {s : Fin n → Bool}
variable {x y z : State r (Fin n)}

theorem reverse_fixed (h : Trace T True x y m) : Trace T True y x m := by
  induction h with
  | nil a => exact .nil a
  | snoc p a hy e ih =>
    have q := (Trace.nil (fixed := True) hy).snoc
      (show Step _ _ from fun i j h k => a i j h.symm k.symm) p.endProper (fun _ => (e trivial).symm)
    simpa only [Nat.add_comm 1] using q.append ih

theorem represent_door (a b : Fin 3) (ne : a ≠ b) :
    ∃ d : Door, d.paint true = a ∧ d.paint false = b := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

theorem read_back (f : Names x) (c : Fin n → Fin 3) :
    Gates.read f (paint f c) = c := by
  funext i
  have mem : side (paint f c) i ∈ palette x := (f.symm (c i)).property
  unfold Gates.read
  rw [dite_eq_left mem]
  exact f.apply_symm_apply (c i)

def gateAt (s : Fin n → Bool) (f : Names x) (u : Door) := paint f (u.paint ∘ s)

theorem oriented_edge (hs : SplitSide T s) (e : ∃ i j, T.Adj i j) :
    ∃ i j, T.Adj i j ∧ s i = false ∧ s j = true := by
  obtain ⟨i,j,h⟩ := e
  have ne := hs i j h
  cases a : s i <;> cases b : s j
  · exact (ne (a.trans b.symm)).elim
  · exact ⟨i,j,h,a,b⟩
  · exact ⟨j,i,h.symm,b,a⟩
  · exact (ne (a.trans b.symm)).elim

theorem gateAt_gate (hs : SplitSide T s) (e : ∃ i j, T.Adj i j)
    (hx : IsProper (join r T) x) (f : Names x) (u : Door) :
    Gate T (gateAt s f u) := by
  obtain ⟨i,j,h,hi,hj⟩ := oriented_edge hs e
  refine ⟨proper_paint f hx (door_proper hs u),i,j,h,?_⟩
  intro w
  cases a : s w <;> simp [side,gateAt,paint,hi,hj,a]

theorem gateAt_surj (ht : T.IsTree) (hs : SplitSide T s) (e : ∃ i j, T.Adj i j)
    (f : Names x) (gy : Gate T y) (eq : clique x = clique y) : ∃ u, gateAt s f u = y := by
  obtain ⟨i,j,h,hi,hj⟩ := oriented_edge hs e
  have rep := Gates.aligned ht.connected gy h hs hi
  let c := Gates.read f y
  obtain ⟨u,hu,hv⟩ := represent_door (c j) (c i) (proper_read f gy.1 eq j i h.symm)
  have ce : u.paint ∘ s = c := by
    funext w
    have l := rep w
    have hl : c w = c (if s w then j else i) := by
      simp only [c, Gates.read, l]
    rw [hl]
    cases hw : s w <;> simp [hw,hu,hv]
  exact ⟨u,by rw [gateAt,ce]; exact paint_read f gy.1 eq⟩

def Rule (T : SimpleGraph (Fin n)) (s : Fin n → Bool) (f : Names x) (g : Names y) : Prop :=
  ∀ u v m, ReachableIn (join r T) (gateAt s f u) (gateAt s g v) m ↔
    Clique.cost (clique x) (clique y) +
      K (partSize s) (n-partSize s) (Clique.diff (clique x) (clique y)) u v ≤ m

def color (hx : IsProper (join r T) x) (f : Names x) : Proper3 T :=
  ⟨Gates.read f x,proper_read f hx rfl⟩

theorem endpoint (ht : T.IsTree) (hs : SplitSide T s) (e : ∃ i j, T.Adj i j)
    (hx : IsProper (join r T) x) (f : Names x) (u : Door) :
    Trace T True x (gateAt s f u) m ↔ profile s (color hx f) u ≤ m := by
  rw [frozen_iff f hx (gateAt_gate hs e hx f u).1 rfl,gateAt,read_back]
  exact (dist3_iff ht (color hx f) ⟨_,door_proper hs u⟩).symm

abbrev pool (x : Clique.Row r) := Finset.univ \ Finset.univ.image x
abbrev Labels (x : Clique.Row r) := ↥(pool x) ≃ Fin 3

def fullRow {p : Clique.Row r} (f : Labels p) (u : Door) : Slots r :=
  Sum.elim p (fun b => (f.symm (u.paint b)).val)

def fees (r a b : ℕ) : Fin r ⊕ Bool → ℕ := Sum.elim (fun _ => 1) (fun z => if z then a else b)

/-- Only a finite-injection statement. Each side has two weighted slots and
one absent colour. The names must work for all 36 door pairs. -/
def Contraction (r a b : ℕ) : Prop :=
  ∀ p q : Clique.Row r, Function.Injective p → Function.Injective q → p ≠ q →
    ∃ (f : Labels p) (g : Labels q), ∀ u v : Door,
      Exchange.toll (fees r a b) (fullRow f u) (fullRow g v) =
        Clique.cost p q + K a b (Clique.diff p q) u v

theorem rule_of_contract (ht : T.IsTree) (hs : SplitSide T s) (e : ∃ i j, T.Adj i j)
    (contract : Contraction r (partSize s) (n-partSize s))
    (hx : IsProper (join r T) x) (hy : IsProper (join r T) y) (ne : clique x ≠ clique y) :
    ∃ (f : Names x) (g : Names y), Rule T s f g := by
  obtain ⟨f,g,hfg⟩ := contract _ _ (inj_clique hx) (inj_clique hy) ne
  refine ⟨f,g,?_⟩
  intro u v m
  obtain ⟨i,j,h,hi,hj⟩ := oriented_edge hs e
  have hw : weights s r = fees r (partSize s) (n-partSize s) := by
    funext z
    rcases z with z|z
    · rfl
    cases z
    · have h₁ := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun w => s w = true)
      have h₂ : (Finset.univ.filter fun w => ¬s w = true) =
          (Finset.univ.filter fun w => s w = false) := by
        apply Finset.filter_congr
        intro w _
        cases s w <;> simp
      rw [h₂,Finset.card_univ,Fintype.card_fin] at h₁
      simp only [weights,fees, Sum.elim_inr, Bool.false_eq_true, ite_false, partSize]
      omega
    · rfl
  have place_eq {z : State r (Fin n)} (t : Names z) (w : Door) :
      place (gateAt s t w) i j = fullRow (p := clique z) t w := by
    funext a
    rcases a with a|a
    · rfl
    cases a <;> simp [place,gateAt,paint,side,hi,hj,fullRow] <;> rfl
  erw [Height.gate_toll ht.connected (gateAt_gate hs e hx f u) (gateAt_gate hs e hy g v)
    h hs hi,hw,place_eq,place_eq,hfg]

theorem via_rule (ht : T.IsTree) (hs : SplitSide T s) (e : ∃ i j, T.Adj i j)
    (hx : IsProper (join r T) x) (hy : IsProper (join r T) y)
    {f : Names x} {g : Names y} (rule : Rule T s f g) :
    Via T x y m ↔ Clique.cost (clique x) (clique y) +
      pair s (Clique.diff (clique x) (clique y)) (color hx f) (color hy g) ≤ m := by
  let t := Clique.diff (clique x) (clique y)
  let c := Clique.cost (clique x) (clique y)
  let a := partSize s
  let b := n-partSize s
  let h := profile s (color hx f)
  let k := profile s (color hy g)
  change Via T x y m ↔ c + best a b t h k ≤ m
  constructor
  · rintro ⟨p,q,i,j,l,gp,gq,P,Q,R,rfl⟩
    obtain ⟨u,rfl⟩ := gateAt_surj ht hs e f gp P.same
    obtain ⟨v,rfl⟩ := gateAt_surj ht hs e g gq R.same.symm
    have hi : h u ≤ i := (endpoint ht hs e hx f u).mp P
    have hl : k v ≤ l := (endpoint ht hs e hy g v).mp (reverse_fixed R)
    have hj : c+K a b t u v ≤ j := (rule u v j).mp Q.reachable
    have := best_le a b t h k u v
    omega
  · intro le
    obtain ⟨⟨u,v⟩,_,eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (price a b t h k)
    change best a b t h k = h u + K a b t u v + k v at eq
    let j := m-h u-k v
    have mid : c+K a b t u v ≤ j := by unfold j; omega
    exact ⟨_,_,h u,j,k v,gateAt_gate hs e hx f u,gateAt_gate hs e hy g v,
      (endpoint ht hs e hx f u).mpr le_rfl, trace_of_reachable ((rule u v j).mpr mid),
      reverse_fixed ((endpoint ht hs e hy g v).mpr le_rfl), by unfold j; omega⟩

open Finset in
theorem extend_row (p : Clique.Row r) (hp : Function.Injective p) (c : Proper3 T) :
    ∃ x : State r (Fin n), IsProper (join r T) x ∧ clique x = p := by
  have card : Fintype.card ↥(pool p) = 3 := by
    rw [Fintype.card_coe,pool, card_sdiff_of_subset (subset_univ _),
      card_image_of_injective _ hp,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  let f := Fintype.equivFinOfCardEq card
  let x : State r (Fin n) := Sum.elim p (fun w => (f.symm (c.val w)).val)
  have ne (i : Fin r) (v : Fin n) : p i ≠ (f.symm (c.val v)).val :=
    fun h => (mem_sdiff.mp (f.symm (c.val v)).property).2 (mem_image.mpr ⟨i,mem_univ _,h⟩)
  refine ⟨x,?_,rfl⟩
  intro i j h k
  rcases i with i|i <;> rcases j with j|j
  · exact h (hp k)
  · exact ne i j k
  · exact ne j i k.symm
  · exact c.property i j h (f.symm.injective (Subtype.ext k))

theorem normalization (ht : T.IsTree) (hs : SplitSide T s) (e : ∃ i j, T.Adj i j)
    (hr : 1 ≤ r) (contract : Contraction r (partSize s) (n-partSize s)) :
    Normalization T s r := by
  constructor
  · intro x y hx hy ne
    obtain ⟨f,g,rule⟩ := rule_of_contract ht hs e contract hx hy ne
    obtain ⟨ha,hb⟩ := Clique.diff_bounds (inj_clique hx) (inj_clique hy)
    refine ⟨_,color hx f,color hy g,
      ⟨ha,hb,Clique.diff_one (inj_clique hx) (inj_clique hy) ne⟩,?_⟩
    intro m h
    exact (via_rule ht hs e hx hy rule).mpr
      ((Nat.add_le_add_right (Clique.cost_le (inj_clique hx) (inj_clique hy)) _).trans h)
  · intro t h u v
    obtain ⟨p,q,hp,hq,ne,hd,hc⟩ := Clique.attain hr h.1 h.2.1 h.2.2
    obtain ⟨x,hx,rfl⟩ := extend_row p hp u
    obtain ⟨y,hy,rfl⟩ := extend_row q hq v
    obtain ⟨f,g,rule⟩ := rule_of_contract ht hs e contract hx hy ne
    have a := proper_paint f hx u.property
    have b := proper_paint g hy v.property
    let f' : Names (paint f u.val) := f
    let g' : Names (paint g v.val) := g
    have ca : color a f' = u := Subtype.ext (read_back f u.val)
    have cb : color b g' = v := Subtype.ext (read_back g v.val)
    refine ⟨_,_,a,b,ne,?_⟩
    intro m z
    have le := (via_rule ht hs e a b (f := f') (g := g') rule).mp z
    change Clique.cost (clique x) (clique y) +
      pair s (Clique.diff (clique x) (clique y)) (color a f') (color b g') ≤ m at le
    rwa [ca,cb,hd,hc] at le

theorem contraction_recurrence (hn : 2 ≤ n) (ht : T.IsTree) (hr : 3 ≤ r)
    (hs : SplitSide T s) (c : Contraction r (partSize s) (n-partSize s))
    (d : Contraction (r+2) (partSize s) (n-partSize s)) :
    ∀ k, Diameter T r k ↔ Diameter T (r+2) (k+3) :=
  recurrence hn ht hr hs (normalization ht hs (has_edge hn ht) (by omega) c)
    (normalization ht hs (has_edge hn ht) (by omega) d)

end Cereceda
