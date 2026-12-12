import SelbergClass
import Mathlib.NumberTheory.MulChar.Lemmas

/-! # The Selberg functional equation for a primitive nonprincipal Dirichlet shift

The normalization uses the original `SelbergGammaData` and
`SelbergFunctionalEquation` from `SelbergClass`.
-/
noncomputable section
open ComplexConjugate
open scoped Topology
namespace SelbergRigidity
namespace DirichletFE

variable {q : ℕ} [NeZero q]

open scoped Classical in
/-- Archimedean parity, as a real number (zero or one). -/
def parity (χ : DirichletCharacter ℂ q) : ℝ := if χ.Even then 0 else 1

omit [NeZero q] in
private theorem parity_nonneg (χ : DirichletCharacter ℂ q) : 0 ≤ parity χ := by
  classical
  unfold parity
  split <;> norm_num

omit [NeZero q] in
private theorem parity_inv (χ : DirichletCharacter ℂ q) : parity χ⁻¹ = parity χ := by
  classical
  have hc : conj (χ (-1)) = χ⁻¹ (-1) := MulChar.star_apply' χ _
  have he : χ⁻¹.Even ↔ χ.Even := by
    change χ⁻¹ (-1) = 1 ↔ χ (-1) = 1
    rw [← hc]
    constructor
    · intro h
      simpa using congrArg conj h
    · intro h
      simp [h]
  simp [parity, he]

/-- Selberg scale of the rank-one gamma factor. -/
def scale (q : ℕ) : ℝ := Real.sqrt ((q : ℝ) / Real.pi)

theorem scale_pos (q : ℕ) [NeZero q] : 0 < scale q := by
  exact Real.sqrt_pos.2 (div_pos (Nat.cast_pos.mpr (NeZero.pos q)) Real.pi_pos)

private theorem log_scale (q : ℕ) [NeZero q] :
    Real.log (scale q) = (Real.log q - Real.log Real.pi) / 2 := by
  rw [scale, Real.log_sqrt (by positivity), Real.log_div (Nat.cast_ne_zero.mpr (NeZero.ne q)) Real.pi_ne_zero]

private theorem positive_cpow (x : ℝ) (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp ((Real.log x : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le]

omit [NeZero q] in
private theorem gammaFactor_exp (χ : DirichletCharacter ℂ q) (w : ℂ) :
    χ.gammaFactor w =
      Complex.exp ((Real.log Real.pi : ℂ) * (-(w + (parity χ : ℂ)) / 2)) *
        Complex.Gamma ((w + (parity χ : ℂ)) / 2) := by
  classical
  rcases χ.even_or_odd with h | h
  · simp [h.gammaFactor_def, Complex.Gammaℝ_def, parity, h,
      positive_cpow _ Real.pi_pos]
  · simp [h.gammaFactor_def, Complex.Gammaℝ_def, parity, h.not_even,
      positive_cpow _ Real.pi_pos]

omit [NeZero q] in
private theorem gammaFactor_conj (χ : DirichletCharacter ℂ q) (w : ℂ) :
    conj (χ.gammaFactor (conj w)) = χ⁻¹.gammaFactor w := by
  simp [gammaFactor_exp, parity_inv, ← Complex.exp_conj, ← Complex.Gamma_conj, map_ofNat]

omit [NeZero q] in
private theorem gammaFactor_regular (χ : DirichletCharacter ℂ q) {w : ℂ}
    (hw : 1 < w.re) : χ.gammaFactor w ≠ 0 := by
  rw [gammaFactor_exp]
  apply mul_ne_zero (Complex.exp_ne_zero _)
  apply Complex.Gamma_ne_zero_of_re_pos
  rw [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re]
  linarith [parity_nonneg χ]

private theorem L_eq_div (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (w : ℂ) :
    χ.LFunction w = χ.completedLFunction w / χ.gammaFactor w :=
  χ.LFunction_eq_completed_div_gammaFactor w (.inr (fun h => hn (DirichletCharacter.level_one' χ h)))

omit [NeZero q] in
private theorem conjugate_series (χ : DirichletCharacter ℂ q) (z : ℂ) :
    LSeries (fun n : ℕ => χ⁻¹ (n : ZMod q)) z =
      conj (LSeries (fun n : ℕ => χ (n : ZMod q)) (conj z)) := by
  rw [← LSeries_conjugate]
  congr 1
  funext n
  exact (MulChar.star_apply' χ _).symm

/-- Duality on the whole plane, including exceptional gamma arguments. -/
theorem completed_inv (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (w : ℂ) :
    χ⁻¹.completedLFunction w = conj (χ.completedLFunction (conj w)) := by
  have hi : χ⁻¹ ≠ 1 := by simpa using hn
  have ha := DirichletCharacter.differentiable_completedLFunction hi
  have hb := reflect_differentiable (DirichletCharacter.differentiable_completedLFunction hn)
  have he : χ⁻¹.completedLFunction =ᶠ[nhds (2 : ℂ)] reflect χ.completedLFunction := by
    have hu : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
    filter_upwards [hu] with z hz
    change 1 < z.re at hz
    have hc : 1 < (conj z).re := by simpa using hz
    have hl : χ⁻¹.LFunction z = conj (χ.LFunction (conj z)) := by
      rw [χ⁻¹.LFunction_eq_LSeries hz, χ.LFunction_eq_LSeries hc, conjugate_series]
    rw [L_eq_div _ hi, L_eq_div _ hn, map_div₀, gammaFactor_conj] at hl
    exact (div_left_inj' (gammaFactor_regular _ hz)).mp hl
  exact congrFun ((Complex.analyticOnNhd_univ_iff_differentiable.mpr ha).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hb) he) w

/-- The dual L-function has the opposite vertical shift. The formula includes
the trivial zeros, since the quotient identity holds at gamma poles. -/
theorem shifted_dual (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (t : ℝ) (s : ℂ) :
    shiftedLFunction χ⁻¹ (-t) s = conj (shiftedLFunction χ t (conj s)) := by
  have hi : χ⁻¹ ≠ 1 := by simpa using hn
  have h (w : ℂ) : χ⁻¹.LFunction w = conj (χ.LFunction (conj w)) := by
    rw [L_eq_div _ hi, completed_inv _ hn, L_eq_div _ hn, map_div₀, gammaFactor_conj]
  unfold shiftedLFunction
  rw [h]
  simp [map_add, map_mul, Complex.conj_I]

/-- Conductor-normalized completion of an L-function. -/
def completed (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  Complex.exp ((Real.log q : ℂ) * z / 2) * χ.completedLFunction z

/-- The factor q^(s/2) absorbs the conductor power in mathlib's equation. -/
theorem completed_fe (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hn : χ ≠ 1) (z : ℂ) :
    completed χ z = χ.rootNumber * conj (completed χ (1 - conj z)) := by
  have he := hp.completedLFunction_one_sub (1 - z)
  rw [sub_sub_cancel, completed_inv _ hn] at he
  have hq : (q : ℂ) ^ (1 - z - 1 / 2) =
      Complex.exp ((Real.log q : ℂ) * (1 - z - 1 / 2)) := by
    simpa using positive_cpow (q : ℝ) (Nat.cast_pos.mpr (NeZero.pos q)) (1 - z - 1 / 2)
  rw [hq] at he
  simp only [completed, map_mul, ← Complex.exp_conj, map_div₀, map_sub, map_one,
    Complex.conj_conj, Complex.conj_ofReal, map_ofNat, he]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]
  ring_nf

private theorem completed_two_ne_zero (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) :
    completed χ 2 ≠ 0 := by
  apply mul_ne_zero (Complex.exp_ne_zero _)
  intro h
  have hz : 1 < (2 : ℂ).re := by norm_num
  have hL := χ.LSeries_ne_zero_of_one_lt_re hz
  rw [← χ.LFunction_eq_LSeries hz, L_eq_div _ hn, h, zero_div] at hL
  exact hL rfl

/-- Applying the involution twice gives |ε|² = 1 at a nonzero value. -/
theorem rootNumber_norm (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hn : χ ≠ 1) :
    ‖χ.rootNumber‖ = 1 := by
  have h := congrArg norm (completed_fe χ hp hn 2)
  have h' := congrArg norm (completed_fe χ hp hn (1 - conj 2))
  simp only [norm_mul, Complex.norm_conj, map_sub, map_one, Complex.conj_conj,
    sub_sub_cancel] at h h'
  rw [h', ← mul_assoc] at h
  have hu : ‖χ.rootNumber‖ * ‖χ.rootNumber‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr (completed_two_ne_zero χ hn))
    rw [one_mul]
    exact h.symm
  nlinarith [norm_nonneg χ.rootNumber]

/-- The factor left by translating Q^s while keeping the Selberg base Q fixed. -/
def omega (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  χ.rootNumber * (scale q : ℂ) ^ (-2 * (t : ℂ) * Complex.I)

private theorem omega_exp (χ : DirichletCharacter ℂ q) (t : ℝ) :
    omega χ t = χ.rootNumber *
      Complex.exp ((Real.log (scale q) : ℂ) * (-2 * (t : ℂ) * Complex.I)) := by
  rw [omega, positive_cpow _ (scale_pos q)]

theorem omega_norm (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hn : χ ≠ 1) (t : ℝ) :
    ‖omega χ t‖ = 1 := by
  rw [omega_exp, norm_mul, rootNumber_norm χ hp hn, one_mul]
  convert Complex.norm_exp_ofReal_mul_I (Real.log (scale q) * (-2 * t)) using 2
  push_cast
  ring

/-- Rank one, λ = 1/2, μ = (a+it)/2, and Q = √(q/π). -/
def gammaData (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hn : χ ≠ 1)
    (t : ℝ) : SelbergGammaData where
  rank := 1
  Q := scale q
  Q_pos := scale_pos q
  lam := fun _ => 1 / 2
  lam_pos := fun _ => by norm_num
  mu := fun _ => ((parity χ : ℂ) + (t : ℂ) * Complex.I) / 2
  mu_re := fun _ => by
    simpa [Complex.div_ofNat_re] using
      (div_nonneg (parity_nonneg χ) (by norm_num : (0 : ℝ) ≤ 2))
  omega := omega χ t
  omega_norm := omega_norm χ hp hn t

theorem inverseFactor_exp (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (hn : χ ≠ 1) (t : ℝ) (s : ℂ) :
    (gammaData χ hp hn t).inverseFactor s =
      Complex.exp (-(Real.log (scale q) : ℂ) * s) *
      (Complex.Gamma ((s + (t : ℂ) * Complex.I + (parity χ : ℂ)) / 2))⁻¹ := by
  simp only [SelbergGammaData.inverseFactor, gammaData, Fin.prod_univ_one, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  congr 3
  ring

/-- Analytic continuation of the shifted Selberg completion. -/
def shiftedCompletion (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((Real.log Real.pi : ℂ) * (parity χ : ℂ) / 2 -
    (Real.log (scale q) : ℂ) * ((t : ℂ) * Complex.I)) *
      completed χ (s + (t : ℂ) * Complex.I)

theorem shiftedCompletion_entire (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (t : ℝ) :
    Differentiable ℂ (shiftedCompletion χ t) := by
  unfold shiftedCompletion completed
  apply Differentiable.const_mul
  apply Differentiable.mul
  · fun_prop
  · exact (DirichletCharacter.differentiable_completedLFunction hn).comp
      (differentiable_id.add_const _)

/-- Regularization as a product by 1/Γ, valid even when 1/Γ is zero. -/
theorem shifted_eq_completed_mul_inverseFactor (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hn : χ ≠ 1) (t : ℝ) (s : ℂ) :
    shiftedLFunction χ t s = shiftedCompletion χ t s * (gammaData χ hp hn t).inverseFactor s := by
  rw [shiftedLFunction, L_eq_div _ hn, gammaFactor_exp, shiftedCompletion, completed,
    inverseFactor_exp, div_eq_mul_inv, mul_inv_rev, ← Complex.exp_neg]
  let w := s + (t : ℂ) * Complex.I
  let a : ℂ := parity χ
  let P : ℂ := Real.log Real.pi
  let N : ℂ := Real.log q
  let R : ℂ := Real.log (scale q)
  have hR : R = (N - P) / 2 := by simp [R, N, P, log_scale]
  change χ.completedLFunction w *
      ((Complex.Gamma ((w + a) / 2))⁻¹ * Complex.exp (-(P * (-(w + a) / 2)))) =
    (Complex.exp (P * a / 2 - R * ((t : ℂ) * Complex.I)) *
      (Complex.exp (N * w / 2) * χ.completedLFunction w)) *
      (Complex.exp (-R * s) * (Complex.Gamma ((w + a) / 2))⁻¹)
  have hE : Complex.exp (-(P * (-(w + a) / 2))) =
      Complex.exp (P * a / 2 - R * ((t : ℂ) * Complex.I)) * Complex.exp (N * w / 2) *
        Complex.exp (-R * s) := by
    rw [← Complex.exp_add, ← Complex.exp_add, hR]
    congr 1
    dsimp [w]
    ring
  rw [hE]
  ring

theorem shiftedCompletion_fe (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hn : χ ≠ 1)
    (t : ℝ) (s : ℂ) :
    shiftedCompletion χ t s = omega χ t * conj (shiftedCompletion χ t (1 - conj s)) := by
  rw [shiftedCompletion, completed_fe χ hp hn, omega_exp, shiftedCompletion]
  simp only [map_mul, ← Complex.exp_conj, map_sub, map_div₀, map_ofNat, Complex.conj_ofReal,
    map_add, Complex.conj_I]
  have hw : 1 - (conj s + (t : ℂ) * -Complex.I) = 1 - conj s + (t : ℂ) * Complex.I := by ring
  rw [hw]
  have hE : Complex.exp ((Real.log Real.pi : ℂ) * (parity χ : ℂ) / 2 -
      (Real.log (scale q) : ℂ) * ((t : ℂ) * Complex.I)) =
      Complex.exp ((Real.log (scale q) : ℂ) * (-2 * (t : ℂ) * Complex.I)) *
      Complex.exp ((Real.log Real.pi : ℂ) * (parity χ : ℂ) / 2 -
        (Real.log (scale q) : ℂ) * ((t : ℂ) * -Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hE]
  ring

/-- At every left gamma pole the reciprocal factor and the shifted L-function both vanish. -/
theorem at_gamma_pole (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hn : χ ≠ 1)
    (t : ℝ) (s : ℂ) (n : ℕ) (hs : (s + (t : ℂ) * Complex.I + (parity χ : ℂ)) / 2 = -(n : ℂ)) :
    (gammaData χ hp hn t).inverseFactor s = 0 ∧ shiftedLFunction χ t s = 0 := by
  have h : (gammaData χ hp hn t).inverseFactor s = 0 := by
    rw [inverseFactor_exp, hs, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero]
  exact ⟨h, by rw [shifted_eq_completed_mul_inverseFactor χ hp hn, h, mul_zero]⟩

/-- Reciprocal Selberg equation on the entire plane, even at s = 0 and s = 1.
No cancellation of either reciprocal factor is used. -/
theorem reciprocal_fe (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hn : χ ≠ 1)
    (t : ℝ) (s : ℂ) :
    shiftedLFunction χ t s * conj ((gammaData χ hp hn t).inverseFactor (1 - conj s)) =
      (gammaData χ hp hn t).omega * conj (shiftedLFunction χ t (1 - conj s)) *
        (gammaData χ hp hn t).inverseFactor s := by
  rw [shifted_eq_completed_mul_inverseFactor χ hp hn, shifted_eq_completed_mul_inverseFactor χ hp hn,
    shiftedCompletion_fe χ hp hn t s, map_mul]
  change omega χ t * _ * _ * _ = omega χ t * _ * _
  ring

/-- The ordinary product equation wherever both gamma factors are regular. -/
theorem regular_fe (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hn : χ ≠ 1)
    (t : ℝ) (s : ℂ) (hs : (gammaData χ hp hn t).factor s ≠ 0)
    (hr : (gammaData χ hp hn t).factor (1 - conj s) ≠ 0) :
    (gammaData χ hp hn t).factor s * shiftedLFunction χ t s =
      omega χ t * conj ((gammaData χ hp hn t).factor (1 - conj s) *
        shiftedLFunction χ t (1 - conj s)) :=
  ((gammaData χ hp hn t).functionalEquation_iff (shiftedLFunction χ t) s hs hr).mp
    (reciprocal_fe χ hp hn t s)

theorem functionalEquation (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hn : χ ≠ 1)
    (t : ℝ) : SelbergFunctionalEquation (shiftedLFunction χ t) :=
  ⟨gammaData χ hp hn t, fun s _ _ => reciprocal_fe χ hp hn t s⟩

end DirichletFE

/-- The nonprincipal character of level three is odd since its units are ±1. -/
theorem testCharacter_odd : testCharacter.Odd := by
  apply testCharacter.even_or_odd.resolve_left
  intro he
  apply testCharacter_nonprincipal
  apply MulChar.ext
  intro u
  rw [MulChar.one_apply_coe]
  have hu : ∀ v : (ZMod 3)ˣ, (v : ZMod 3) = 1 ∨ (v : ZMod 3) = -1 := by decide
  rcases hu u with h | h
  · rw [h, map_one]
  · rw [h]
    exact he

theorem testCharacter_parity : DirichletFE.parity testCharacter = 1 := by
  simp [DirichletFE.parity, testCharacter_odd.not_even]

/-- The analytic premise formerly called hfe, for the exact witness of the PR. -/
theorem testCharacter_functionalEquation (t : ℝ) :
    SelbergFunctionalEquation (shiftedLFunction testCharacter t) :=
  DirichletFE.functionalEquation testCharacter testCharacter_primitive testCharacter_nonprincipal t

/-- Intermediate classical implication after functional-equation normalization. -/
theorem selberg_four_conditions_of_growth_euler
    (hgrowth : FiniteOrder testCharacter.LFunction)
    (heuler : ∀ t : ℝ, SelbergEulerProduct (shift testCharacter t) (shiftedLFunction testCharacter t))
    (f : ℂ →+* ℂ) :
    (Standard f ↔ Preserves f SelbergClass) ∧
    (Preserves f SelbergClass ↔ UniformHalfPlane f SelbergClass) ∧
    (UniformHalfPlane f SelbergClass ↔ ShiftHalfPlane f) :=
  selberg_four_conditions_of_dirichlet hgrowth testCharacter_functionalEquation heuler f

/-- Intermediate extended implication after functional-equation normalization. -/
theorem extendedSelberg_four_conditions_of_growth
    (hgrowth : FiniteOrder testCharacter.LFunction) (f : ℂ →+* ℂ) :
    (Standard f ↔ Preserves f ExtendedSelbergClass) ∧
    (Preserves f ExtendedSelbergClass ↔ UniformHalfPlane f ExtendedSelbergClass) ∧
    (UniformHalfPlane f ExtendedSelbergClass ↔ ShiftHalfPlane f) :=
  extendedSelberg_four_conditions_of_dirichlet hgrowth testCharacter_functionalEquation f

end SelbergRigidity
