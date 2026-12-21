import SelbergPositive
import SelbergUnconditional

/-! # Coefficientwise rigidity on the positive integers

Transport all four conditions and the stabilizers. The extended theorem
holds whether or not the identically zero series is included.
-/

noncomputable section
namespace SelbergRigidity.Positive

variable {A : Set Coeff} {B : Set Seq}

def action (f : ℂ →+* ℂ) (u : Seq) : Seq := fun n => f (u n)

theorem restrict_act (f : ℂ →+* ℂ) (a : Coeff) :
    restrict (act f a) = action f (restrict a) := rfl

theorem act_extend (f : ℂ →+* ℂ) (c : ℂ) (u : Seq) :
    act f (extend c u) = extend (f c) (action f u) := by
  funext n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [act]
  · simp [act, extend, hn, action]

def Keeps (f : ℂ →+* ℂ) (B : Set Seq) : Prop := ∀ u ∈ B, action f u ∈ B

def CommonHalfPlane (f : ℂ →+* ℂ) (B : Set Seq) : Prop :=
  ∃ x : ℝ, ∀ u ∈ B, ∀ s : ℂ, x < s.re → Summable (fun n => ‖term (action f u) s n‖)

def TestHalfPlane (f : ℂ →+* ℂ) : Prop :=
  ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (p : ℕ) (x : ℝ),
    χ.IsPrimitive ∧ χ ≠ 1 ∧ p.Prime ∧ IsUnit (p : ZMod q) ∧
    ∀ (t : ℝ) (s : ℂ), x < s.re →
      Summable (fun n => ‖term (action f (restrict (shift χ t))) s n‖)

theorem keeps_iff (h : ∀ a, a ∈ A ↔ restrict a ∈ B) (f : ℂ →+* ℂ) :
    Keeps f B ↔ Preserves f A := by
  constructor
  · exact fun H a ha => (h _).mpr (H _ ((h _).mp ha))
  · intro H u hu
    have hu' := (h _).mp (H (extend 0 u) ((h _).mpr (by simpa using hu)))
    rwa [restrict_act, restrict_extend] at hu'

theorem common_iff (h : ∀ a, a ∈ A ↔ restrict a ∈ B) (f : ℂ →+* ℂ) :
    CommonHalfPlane f B ↔ UniformHalfPlane f A := by
  constructor
  · rintro ⟨x,H⟩
    exact ⟨x, fun a ha s hs => (absConv_iff _ _).mp (H _ ((h _).mp ha) s hs)⟩
  · rintro ⟨x,H⟩
    refine ⟨x, fun u hu s hs => ?_⟩
    have hx := (absConv_iff _ _).mpr (H (extend 0 u) ((h _).mpr (by simpa using hu)) s hs)
    rwa [restrict_act, restrict_extend] at hx

theorem test_iff (f : ℂ →+* ℂ) : TestHalfPlane f ↔ ShiftHalfPlane f := by
  unfold TestHalfPlane ShiftHalfPlane
  simp only [← restrict_act, absConv_iff]

theorem keeps_sharpAll_iff (f : ℂ →+* ℂ) : Keeps f SharpAll ↔ Keeps f Sharp := by
  have hz : action f 0 = 0 := by funext n; simp [action]
  constructor
  · intro h u hu
    refine ⟨fun he => hu.1 ?_, h u hu.2⟩
    exact funext fun n => f.injective (congrFun (he.trans hz.symm) n)
  · intro h u hu
    by_cases he : u = 0
    · rw [he,hz]
      exact zero_mem_sharpAll
    · exact (h u ⟨he,hu⟩).2

theorem common_sharpAll_iff (f : ℂ →+* ℂ) :
    CommonHalfPlane f SharpAll ↔ CommonHalfPlane f Sharp := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x, fun u hu => h u hu.2⟩
  · rintro ⟨x,h⟩
    refine ⟨x, fun u hu s hs => ?_⟩
    by_cases he : u = 0
    · simp [he, action, term, summable_zero]
    · exact h u ⟨he,hu⟩ s hs

theorem selberg_four (f : ℂ →+* ℂ) :
    (Standard f ↔ Keeps f S) ∧
    (Keeps f S ↔ CommonHalfPlane f S) ∧
    (CommonHalfPlane f S ↔ TestHalfPlane f) := by
  rw [keeps_iff mem_selberg_iff, common_iff mem_selberg_iff, test_iff]
  exact selberg_four_conditions f

theorem extended_four (f : ℂ →+* ℂ) :
    (Standard f ↔ Keeps f Sharp) ∧
    (Keeps f Sharp ↔ CommonHalfPlane f Sharp) ∧
    (CommonHalfPlane f Sharp ↔ TestHalfPlane f) := by
  rw [keeps_iff mem_extended_iff, common_iff mem_extended_iff, test_iff]
  exact extendedSelberg_four_conditions f

theorem extended_all_four (f : ℂ →+* ℂ) :
    (Standard f ↔ Keeps f SharpAll) ∧
    (Keeps f SharpAll ↔ CommonHalfPlane f SharpAll) ∧
    (CommonHalfPlane f SharpAll ↔ TestHalfPlane f) := by
  rw [keeps_sharpAll_iff, common_sharpAll_iff]
  exact extended_four f

theorem stabilizer_of_keeps (f : ℂ →+* ℂ) (h : Standard f ↔ Keeps f B) :
    action f '' B = B ↔ Standard f := by
  constructor
  · intro e
    exact h.mpr (fun u hu => e ▸ (show action f u ∈ action f '' B from ⟨u,hu,rfl⟩))
  · intro hs
    have hi : Function.Involutive (action f) := by
      rcases hs with rfl | rfl
      · exact fun _ => rfl
      · intro u; funext n; simp [action]
    have hk := h.mp hs
    exact Set.Subset.antisymm (Set.image_subset_iff.mpr hk) (fun u hu => ⟨_,hk u hu,hi u⟩)

theorem selberg_stabilizer (σ : ℂ ≃+* ℂ) :
    action σ.toRingHom '' S = S ↔ Standard σ.toRingHom :=
  stabilizer_of_keeps _ (selberg_four _).1

theorem extended_stabilizer (σ : ℂ ≃+* ℂ) :
    action σ.toRingHom '' Sharp = Sharp ↔ Standard σ.toRingHom :=
  stabilizer_of_keeps _ (extended_four _).1

theorem extended_all_stabilizer (σ : ℂ ≃+* ℂ) :
    action σ.toRingHom '' SharpAll = SharpAll ↔ Standard σ.toRingHom :=
  stabilizer_of_keeps _ (extended_all_four _).1

end SelbergRigidity.Positive
