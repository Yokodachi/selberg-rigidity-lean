import DirichletShiftFamily
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! # Analytic facts about the concrete Dirichlet shifts

These are actual mathlib L-functions, not analytic properties postulated in a
replacement interface. Finite-order growth is not asserted in this file.
-/
noncomputable section
open ComplexConjugate
namespace SelbergRigidity

/-- The phase in `shift` agrees with the usual complex power at positive n. -/
theorem shift_eq_mul_cpow {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {n : ℕ} (hn : n ≠ 0) :
    shift χ t n = χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  rw [shift, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
  congr 2
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
  push_cast
  ring

theorem shift_term {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (shift χ t) s n =
      LSeries.term (fun n => χ (n : ZMod q)) (s + (t : ℂ) * Complex.I) n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      shift_eq_mul_cpow χ t hn, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
    rw [show -(t : ℂ) * Complex.I = -((t : ℂ) * Complex.I) by ring, Complex.cpow_neg]
    ring

theorem LSeries_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) :
    LSeries (shift χ t) s =
      LSeries (fun n => χ (n : ZMod q)) (s + (t : ℂ) * Complex.I) := by
  unfold LSeries
  congr 1
  funext n
  exact shift_term χ t s n

def shiftedLFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) : ℂ :=
  χ.LFunction (s + (t : ℂ) * Complex.I)

theorem shiftedLFunction_eq_LSeries {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    shiftedLFunction χ t s = LSeries (shift χ t) s := by
  rw [shiftedLFunction, LSeries_shift]
  exact χ.LFunction_eq_LSeries (by simpa using hs)

theorem shiftedLFunction_entire {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (t : ℝ) :
    Differentiable ℂ (shiftedLFunction χ t) :=
  (DirichletCharacter.differentiable_LFunction hne).comp
    (differentiable_id.add_const _)

/-- Ramanujan's coefficient bound, with the explicit constant 1. -/
theorem shift_ramanujan {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : n ≠ 0) :
    ‖shift χ t n‖ ≤ (n : ℝ) ^ ε := by
  have hb : ‖shift χ t n‖ ≤ 1 := by
    simpa only [shift, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] using χ.norm_le_one n
  exact hb.trans (Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hε)

@[simp] theorem shift_one {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    shift χ t 1 = 1 := by simp [shift]

/-- The Euler product, with the shifted local parameter explicitly displayed. -/
theorem shiftedLFunction_eulerProduct {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - shift χ t p * (p : ℂ) ^ (-s))⁻¹)
      (shiftedLFunction χ t s) := by
  rw [shiftedLFunction, χ.LFunction_eq_LSeries (by simpa using hs)]
  convert χ.LSeries_eulerProduct_hasProd (s := s + (t : ℂ) * Complex.I) (by simpa using hs) using 1
  funext p
  rw [shift_eq_mul_cpow χ t p.property.ne_zero, mul_assoc,
    ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr p.property.ne_zero)]
  congr 3
  ring

def shiftedCompletedLFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) : ℂ :=
  χ.completedLFunction (s + (t : ℂ) * Complex.I)

theorem shiftedCompletedLFunction_entire {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (t : ℝ) :
    Differentiable ℂ (shiftedCompletedLFunction χ t) :=
  (DirichletCharacter.differentiable_completedLFunction hne).comp
    (differentiable_id.add_const _)

/-- Functional equation in mathlib's normalization (the conductor factor is
outside its completed L-function). The opposite shift on the dual is essential. -/
theorem shiftedCompletedLFunction_one_sub {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (t : ℝ) (s : ℂ) :
    shiftedCompletedLFunction χ t (1 - s) =
      (q : ℂ) ^ (s - (t : ℂ) * Complex.I - 1 / 2) * χ.rootNumber *
        shiftedCompletedLFunction χ⁻¹ (-t) s := by
  simpa only [shiftedCompletedLFunction, Complex.ofReal_neg, neg_mul,
    sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_left_comm, add_comm] using
    hprim.completedLFunction_one_sub (s - (t : ℂ) * Complex.I)

/-- Relation with the archimedean gamma factor, also at its exceptional points. -/
theorem shiftedLFunction_eq_completed_div_gammaFactor {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (t : ℝ) (s : ℂ) :
    shiftedLFunction χ t s = shiftedCompletedLFunction χ t s /
      χ.gammaFactor (s + (t : ℂ) * Complex.I) := by
  apply χ.LFunction_eq_completed_div_gammaFactor
  exact Or.inr (fun hq => hne (DirichletCharacter.level_one' χ hq))

end SelbergRigidity
