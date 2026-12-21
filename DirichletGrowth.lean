import DirichletRight
import SelbergGammaBounds

/-! # Finite order of the nonprincipal level-three Dirichlet L-function

Take R = 1 + ‖s‖. On the right use cancellation in blocks of length three.
On the left use the reciprocal equation, dividing only at a regular point
on the right. Every bound is uniform up to the line Re s = 1/2.
-/
noncomputable section
namespace SelbergRigidity
namespace LevelThree
open ComplexConjugate DirichletFE GammaBounds Set

private abbrev D := gammaData testCharacter testCharacter_primitive testCharacter_nonprincipal 0
private abbrev a := Real.log (scale 3)

private theorem inverse_eq (s : ℂ) :
    D.inverseFactor s = Complex.exp (-(a : ℂ) * s) * (Complex.Gamma ((s+1)/2))⁻¹ := by
  simpa only [testCharacter_parity, Complex.ofReal_zero, Complex.ofReal_one, zero_mul,
    add_zero] using inverseFactor_exp testCharacter testCharacter_primitive
      testCharacter_nonprincipal 0 s

private theorem factor_eq (s : ℂ) :
    D.factor s = Complex.exp ((a : ℂ) * s) * Complex.Gamma ((s+1)/2) := by
  have he := inverse_eq s
  rw [D.inverseFactor_eq, neg_mul, Complex.exp_neg, ← mul_inv] at he
  exact inv_injective he

private theorem reflection (s : ℂ) (hs : s.re ≤ 1/2) :
    ‖testCharacter.LFunction s‖ = ‖testCharacter.LFunction (1 - conj s)‖ *
      ‖D.inverseFactor s‖ * ‖D.factor (1 - conj s)‖ := by
  have hr : D.factor (1 - conj s) ≠ 0 := by
    rw [factor_eq]
    apply mul_ne_zero (Complex.exp_ne_zero _)
    apply Complex.Gamma_ne_zero_of_re_pos
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  have he := congrArg norm (reciprocal_fe testCharacter testCharacter_primitive
    testCharacter_nonprincipal 0 s)
  change ‖shiftedLFunction testCharacter 0 s * conj (D.inverseFactor (1 - conj s))‖ =
    ‖D.omega * conj (shiftedLFunction testCharacter 0 (1 - conj s)) * D.inverseFactor s‖ at he
  simp only [norm_mul, Complex.norm_conj, D.omega_norm, one_mul, shiftedLFunction,
    Complex.ofReal_zero, zero_mul, add_zero] at he
  rw [D.inverseFactor_eq (1 - conj s), norm_inv, ← div_eq_mul_inv] at he
  exact (div_eq_iff (norm_ne_zero_iff.mpr hr)).mp he

private theorem arg_bound {s : ℂ} {R : ℝ} (hr : 1 ≤ R) (hs : ‖s‖ ≤ R) :
    ‖(s+1)/2‖ ≤ R := by
  rw [norm_div, Complex.norm_two]
  have h := norm_add_le s 1
  rw [norm_one] at h
  linarith

private theorem linear_bound {A R : ℝ} (ha : 1 ≤ A) (hr : 1 ≤ R)
    (hw : (∑' n, weight n) ≤ A) {s : ℂ} (hs : 1/2 ≤ s.re) (hn : ‖s‖ ≤ R) :
    ‖testCharacter.LFunction s‖ ≤ Real.exp (A * R^2) := by
  refine (right_bound hs).trans ?_
  have h := mul_le_mul_of_nonneg_left hw (norm_nonneg s)
  have hR : ‖s‖ ≤ R^2 := by nlinarith
  apply le_trans _ (Real.add_one_le_exp _)
  nlinarith [mul_le_mul_of_nonneg_right hR (by linarith : 0 ≤ A)]

private theorem exp_bound {A R : ℝ} (hr : 1 ≤ R) (ha : |a| ≤ A)
    {s : ℂ} (hs : ‖s‖ ≤ R) :
    ‖Complex.exp ((a : ℂ) * s)‖ ≤ Real.exp (A * R^2) := by
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul ha (by nlinarith) (norm_nonneg _) ((abs_nonneg _).trans ha)

private theorem left_bound {A R : ℝ} (ha : 1 ≤ A) (hr : 1 ≤ R)
    (hM : ∀ x ∈ Icc (1/4 : ℝ) 2, Real.Gamma x ≤ A)
    (hw : (∑' n, weight n) ≤ A) (hπ : Real.pi ≤ A) (ha' : |a| ≤ A)
    (s : ℂ) (hs : s.re ≤ 1/2) (hn : ‖s‖ ≤ R) (hr' : 1 + ‖s‖ ≤ R) :
    ‖testCharacter.LFunction s‖ ≤ Real.exp (8 * (A * R^2)) := by
  let w := 1 - conj s
  let z := (s + 1) / 2
  have hwr : 1/2 ≤ w.re := by
    simp only [w, Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  have hwn : ‖w‖ ≤ R := by
    exact (norm_sub_le (1 : ℂ) (conj s)).trans (by rw [norm_one, Complex.norm_conj]; exact hr')
  have hz : ‖z‖ ≤ R := arg_bound hr hn
  have hzn : ‖1-z‖ ≤ R := by
    rw [show 1-z = (-s+1)/2 by unfold z; ring]
    exact arg_bound hr (by simpa using hn)
  have hzr : 1/4 ≤ (1-z).re := by
    simp only [z, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.add_re]
    linarith
  have hL := linear_bound ha hr hw hwr hwn
  have hg := gamma_bound ha hM hr (z := (w+1)/2) (by
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
    linarith) (arg_bound hr hwn)
  have hgi := gamma_bound ha hM hr hzr hzn
  let B := A * R^2
  have hD : ‖D.factor w‖ ≤ Real.exp B * Real.exp (2*B) := by
    rw [factor_eq, norm_mul]
    exact mul_le_mul (exp_bound hr ha' hwn) hg (norm_nonneg _) (Real.exp_pos _).le
  have hinv : ‖(Complex.Gamma z)⁻¹‖ ≤ Real.exp (2*B) * Real.exp B := by
    refine (inverse_reflect (by linarith : 0 < (1-z).re)).trans ?_
    exact mul_le_mul hgi (Real.exp_le_exp.mpr
      (mul_le_mul hπ (by nlinarith : ‖z‖ ≤ R^2) (norm_nonneg _) (by linarith)))
      (Real.exp_pos _).le (Real.exp_pos _).le
  have hi : ‖D.inverseFactor s‖ ≤ Real.exp B * (Real.exp (2*B) * Real.exp B) := by
    rw [inverse_eq, norm_mul, neg_mul, ← mul_neg]
    exact mul_le_mul (exp_bound hr ha' (by simpa using hn : ‖-s‖ ≤ R)) hinv
      (norm_nonneg _) (Real.exp_pos _).le
  rw [reflection s hs]
  refine (mul_le_mul (mul_le_mul hL hi (norm_nonneg _) (Real.exp_pos _).le) hD
    (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  simp only [← Real.exp_add, B]
  congr 1
  ring

theorem global_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, ‖testCharacter.LFunction s‖ ≤ Real.exp (C * (1 + ‖s‖)^2) := by
  obtain ⟨M,hM⟩ := gamma_compact_bound
  let A := 1 + |M| + |∑' n, weight n| + Real.pi + |a|
  have hM' := le_abs_self M
  have hw' := le_abs_self (∑' n, weight n)
  have h₁ := abs_nonneg M
  have h₂ := abs_nonneg (∑' n, weight n)
  have h₃ := abs_nonneg a
  have h₄ := Real.pi_pos
  have ha : 1 ≤ A := by unfold A; linarith
  have hw : (∑' n, weight n) ≤ A := by unfold A; linarith
  refine ⟨8*A, by linarith, fun s => ?_⟩
  have hn := norm_nonneg s
  rw [mul_assoc]
  rcases le_total (1/2) s.re with hs | hs
  · refine (linear_bound ha (R := 1+‖s‖) (by linarith) hw hs (by linarith)).trans ?_
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (by linarith : 0 ≤ A) (sq_nonneg (1+‖s‖))]
  · exact left_bound ha (by linarith) (fun x hx => (hM x hx).trans (by unfold A; linarith))
      hw (by unfold A; linarith) (by unfold A; linarith) s hs (by linarith) le_rfl

end LevelThree

theorem testCharacter_finiteOrder : FiniteOrder testCharacter.LFunction := by
  obtain ⟨C,hC,h⟩ := LevelThree.global_bound
  exact ⟨C, 2, hC, h⟩

end SelbergRigidity
