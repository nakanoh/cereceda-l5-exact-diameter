module
public import Profiles

/-! # Three exchanged colours
The parity of a door means the parity of its permutation of the palette.
A minimum at one door, two adjacent doors or three consecutive doors
gives progressively more freedom in avoiding a surcharge. -/
@[expose] public section
namespace Cereceda

def sign : Door → Bool
  | .d01 | .d12 | .d20 => true
  | .d02 | .d10 | .d21 => false

def extra (u v : Door) := if u = v then 2 else if sign u = sign v then 0 else 1

theorem three_price (a b : ℕ) (u v : Door) : K a b 3 u v = a + b + extra u v := by
  cases u <;> cases v <;> simp [K,slot,Door.left,Door.right,extra,sign] <;> omega

theorem extra_symm (u v : Door) : extra u v = extra v u := by
  unfold extra
  simp only [eq_comm (a := u) (b := v), eq_comm (a := sign u) (b := sign v)]

theorem extra_le (u v : Door) : extra u v ≤ 2 := by unfold extra; split_ifs <;> decide

def Across (m : ℕ) (f : Vector6) : Prop :=
  ∀ b : Bool, ∃ u, sign u = b ∧ 2*f u ≤ m

def Triple (m : ℕ) (f : Vector6) : Prop :=
  Across m f ∧ ∃ u v, u ≠ v ∧ sign u = sign v ∧ 2*f u ≤ m ∧ 2*f v ≤ m

def Flexible (m : ℕ) (f : Vector6) : Prop :=
  (∃ u, 2*f u+2 ≤ m) ∨ (∀ b : Bool, ∃ u, sign u = b ∧ 2*f u+1 ≤ m) ∨ Triple m f

def Cheap (m : ℕ) (f g : Vector6) : Prop := ∃ u v, f u + g v + extra u v ≤ m

variable {f g : Vector6} {m : ℕ}

theorem Cheap.symm (h : Cheap m f g) : Cheap m g f := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨v,u,by rw [extra_symm]; omega⟩

theorem across_cheap (hf : Triple m f) (hg : Across m g) : Cheap m f g := by
  obtain ⟨_,u,v,hne,eq,hu,hv⟩ := hf
  obtain ⟨z,hz,h⟩ := hg (sign u)
  by_cases he : u = z
  · subst z
    exact ⟨v,u,by simp only [extra, ite_eq_right (Ne.symm hne), ite_eq_left eq.symm]; omega⟩
  exact ⟨u,z,by simp only [extra, ite_eq_right he, ite_eq_left hz.symm]; omega⟩

theorem flexible_one (hf : ∃ u, 2*f u+2 ≤ m) (hg : Flexible m g) : Cheap m f g := by
  obtain ⟨u,hu⟩ := hf
  rcases hg with ⟨v,hv⟩|h|h
  · exact ⟨u,v,by have := extra_le u v; omega⟩
  · obtain ⟨v,hv,h⟩ := h (!(sign u))
    have ne : u ≠ v := by rintro rfl; cases h : sign u <;> simp [h] at hv
    exact ⟨u,v,by simp only [extra,ite_eq_right ne]; split <;> omega⟩
  · obtain ⟨v,hv,h⟩ := h.1 (!(sign u))
    have ne : u ≠ v := by rintro rfl; cases h : sign u <;> simp [h] at hv
    exact ⟨u,v,by simp only [extra,ite_eq_right ne]; split <;> omega⟩

theorem flexible_cheap (hf : Flexible m f) (hg : Flexible m g) : Cheap m f g := by
  rcases hf with h|h|h
  · exact flexible_one h hg
  · rcases hg with j|j|j
    · exact (flexible_one j (.inr (.inl h))).symm
    · obtain ⟨u,hu,cu⟩ := h true
      obtain ⟨v,hv,cv⟩ := j false
      have ne : u ≠ v := by rintro rfl; simp [hu] at hv
      exact ⟨u,v,by simp [extra,ne,hu,hv]; omega⟩
    · apply Cheap.symm
      apply across_cheap j
      intro b
      obtain ⟨u,hu,cu⟩ := h b
      exact ⟨u,hu,by omega⟩
  · rcases hg with j|j|j
    · exact (flexible_one j (.inr (.inr h))).symm
    · apply across_cheap h
      intro b
      obtain ⟨u,hu,cu⟩ := j b
      exact ⟨u,hu,by omega⟩
    · exact across_cheap h j.1

/-- Conditions for the three lower witnesses, in order: no surcharge
needed, two adjacent nearest doors, one isolated nearest door. -/
def Rigid (m : ℕ) (f : Vector6) : Prop :=
  (∀ u, m ≤ 2*f u) ∨
  (∃ d, m = 2*d+1 ∧ (∀ u, d ≤ f u) ∧
    ∀ u v, f u = d → f v = d → sign u = sign v → u = v) ∨
  (∃ d w, m = 2*d+2 ∧ f w = d ∧ (∀ u, u ≠ w → d+1 ≤ f u) ∧
    ∀ u, u ≠ w → sign u = sign w → d+2 ≤ f u)

theorem rigid_lower (h : Rigid m f) (u v : Door) : m ≤ f u + f v + extra u v := by
  rcases h with h | ⟨d,e,h,j⟩ | ⟨d,w,e,hw,h,j⟩
  · have := h u
    have := h v
    omega
  · have := h u
    have := h v
    unfold extra
    split_ifs with h1 h2
    · omega
    · by_contra! bad
      exact h1 (j _ _ (by omega) (by omega) h2)
    · omega
  · by_cases hu : u = w
    · subst u
      by_cases hv : v = w
      · subst v; simp [extra]; omega
      have := h v hv
      simp only [extra, ite_eq_right (Ne.symm hv)]
      split
      · rename_i he
        have := j v hv he.symm
        omega
      omega
    by_cases hv : v = w
    · subst v
      have := h u hu
      simp only [extra, ite_eq_right hu]
      split
      · rename_i he
        have := j u hu he
        omega
      omega
    have := h u hu
    have := h v hv
    omega

theorem three_upper (hf : Flexible m f) (hg : Flexible m g) (a b : ℕ) :
    best a b 3 f g ≤ a+b+m := by
  obtain ⟨u,v,h⟩ := flexible_cheap hf hg
  have k := best_le a b 3 f g u v
  rw [three_price] at k
  omega

theorem three_lower (h : Rigid m f) (a b : ℕ) : a+b+m ≤ best a b 3 f f := by
  rw [le_best]
  intro u v
  have := rigid_lower h u v
  rw [three_price]
  omega
end Cereceda
