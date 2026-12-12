import SelbergClass

/-! # Elementary bounds for Gamma in the reflection argument

The constants are deliberately coarse. A quadratic upper bound for the
logarithm suffices for the finite-order axiom. No asymptotic formula is needed.
-/
noncomputable section
namespace SelbergRigidity.GammaBounds
open Set MeasureTheory

theorem norm_gamma_le {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae ?_))
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]

theorem gamma_compact_bound :
    ∃ M : ℝ, ∀ x ∈ Icc (1/4 : ℝ) 2, Real.Gamma x ≤ M := by
  have hc : ContinuousOn Real.Gamma (Icc (1/4 : ℝ) 2) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply DifferentiableAt.continuousAt (𝕜 := ℝ)
    apply Real.differentiableAt_Gamma
    intro n
    linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hc
  exact ⟨M, fun x hx => hM (mem_image_of_mem _ hx)⟩

private theorem real_gamma_step {A R : ℝ}
    (hA : ∀ x ∈ Icc (1/4 : ℝ) 2, Real.Gamma x ≤ A) (hr : 1 ≤ R)
    (n : ℕ) {x : ℝ} (hx : 1/4 ≤ x) (hR : x ≤ R) (hn : x ≤ n + 2) :
    Real.Gamma x ≤ Real.exp (A + x * R) := by
  have base {y : ℝ} (hy : 1/4 ≤ y) (hy' : y ≤ 2) :
      Real.Gamma y ≤ Real.exp (A + y * R) := by
    apply (hA y ⟨hy, hy'⟩).trans
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith
  induction n generalizing x with
  | zero => exact base hx (by simpa using hn)
  | succ n ih =>
    by_cases h : x ≤ 2
    · exact base hx h
    · push_cast at hn
      have hi := ih (x := x-1) (by linarith) (by linarith) (by linarith)
      have he : x - 1 ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
      calc
        Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
          simpa using Real.Gamma_add_one (s := x - 1) (by linarith)
        _ ≤ Real.exp R * Real.exp (A + (x-1)*R) :=
          mul_le_mul he hi (Real.Gamma_pos_of_pos (by linarith)).le (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem gamma_bound {A R : ℝ} (ha : 1 ≤ A)
    (hA : ∀ x ∈ Icc (1/4 : ℝ) 2, Real.Gamma x ≤ A) (hr : 1 ≤ R)
    {z : ℂ} (hz : 1/4 ≤ z.re) (hn : ‖z‖ ≤ R) :
    ‖Complex.Gamma z‖ ≤ Real.exp (2 * (A * R^2)) := by
  have hx := (Complex.re_le_norm z).trans hn
  have hs := real_gamma_step hA hr ⌈R⌉₊ hz hx (by linarith [Nat.le_ceil R])
  refine (norm_gamma_le (by linarith : 0 < z.re)).trans (hs.trans (Real.exp_le_exp.mpr ?_))
  have hr2 : 1 ≤ R^2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hr2 (by linarith : 0 ≤ A)
  have h2 := mul_le_mul_of_nonneg_right ha (sq_nonneg R)
  nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ R)]

theorem norm_sin (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  have h1 := Complex.norm_exp_le_exp_norm (-z * Complex.I)
  have h2 := Complex.norm_exp_le_exp_norm (z * Complex.I)
  rw [norm_mul, norm_neg, Complex.norm_I, mul_one] at h1
  rw [norm_mul, Complex.norm_I, mul_one] at h2
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  linarith [norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))]

/-- At a pole the reciprocal is zero. Elsewhere reflection can be used
provided the reflected point lies in the right half-plane. -/
theorem inverse_reflect {z : ℂ} (hz : 0 < (1-z).re) :
    ‖(Complex.Gamma z)⁻¹‖ ≤ ‖Complex.Gamma (1-z)‖ * Real.exp (Real.pi * ‖z‖) := by
  by_cases h : Complex.Gamma z = 0
  · rw [h, inv_zero, norm_zero]
    positivity
  have h' := Complex.Gamma_ne_zero_of_re_pos hz
  have hsin : Complex.sin (Real.pi * z) ≠ 0 := by
    intro he
    have hr := Complex.Gamma_mul_Gamma_one_sub z
    rw [he, div_zero] at hr
    exact mul_ne_zero h h' hr
  have he : (Complex.Gamma z)⁻¹ =
      Complex.Gamma (1-z) * Complex.sin (Real.pi * z) / (Real.pi : ℂ) := by
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    apply mul_left_cancel₀ h
    rw [mul_inv_cancel₀ h, ← mul_div_assoc, ← mul_assoc, Complex.Gamma_mul_Gamma_one_sub,
      div_mul_cancel₀ _ hsin, div_self hπ]
  have hs := norm_sin (Real.pi * z)
  rw [norm_mul, Complex.norm_of_nonneg Real.pi_pos.le] at hs
  rw [he, norm_div, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le]
  exact (div_le_self (by positivity) (by linarith [Real.two_le_pi])).trans
    (mul_le_mul_of_nonneg_left hs (norm_nonneg _))

end SelbergRigidity.GammaBounds
