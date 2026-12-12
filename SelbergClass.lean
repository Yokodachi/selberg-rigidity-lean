import DirichletShiftAnalysis

/-! # Explicit Selberg axioms and the bridge to coefficient rigidity

The definitions below retain finite-order growth and the logarithmic Euler
product. They must not be confused with the much weaker `ShiftFamily` interface.
The functional equation is written after multiplying by reciprocal gamma
factors, away from 0 and 1 (the only allowed poles of the two L-functions).
This avoids treating mathlib's junk values of Gamma at its poles as residues.
-/
noncomputable section
open ComplexConjugate
namespace SelbergRigidity

def reflect (F : ℂ → ℂ) (s : ℂ) : ℂ := conj (F (conj s))

@[simp] theorem reflect_reflect (F : ℂ → ℂ) : reflect (reflect F) = F := by
  ext s
  simp [reflect]

theorem reflect_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (reflect F) := by
  intro z
  apply HasDerivAt.differentiableAt (f' := conj (deriv F (conj z)))
  rw [hasDerivAt_iff_tendsto]
  have h := (hasDerivAt_iff_tendsto.mp (hF (conj z)).hasDerivAt).comp
    Complex.continuous_conj.continuousAt.tendsto
  convert h using 1
  ext w
  simp only [Function.comp_apply, reflect, smul_eq_mul]
  have hn : ‖conj w - conj z‖ = ‖w - z‖ := by rw [← map_sub, Complex.norm_conj]
  rw [hn]
  congr 1
  simpa only [map_sub, map_mul, Complex.conj_conj] using
    Complex.norm_conj (F (conj w) - F (conj z) - (conj w - conj z) * deriv F (conj z))

/-- A global bound equivalent to finite order for an entire function.
The natural exponent may exceed its actual order. -/
def FiniteOrder (G : ℂ → ℂ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ z : ℂ, ‖G z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ d)

theorem FiniteOrder.reflect {G : ℂ → ℂ} (h : FiniteOrder G) : FiniteOrder (reflect G) := by
  obtain ⟨C, d, hC, h⟩ := h
  exact ⟨C, d, hC, fun z => by simpa [SelbergRigidity.reflect] using h (conj z)⟩

theorem FiniteOrder.translate {G : ℂ → ℂ} (h : FiniteOrder G) (c : ℂ) :
    FiniteOrder (fun z => G (z + c)) := by
  obtain ⟨C, d, hC, h⟩ := h
  refine ⟨C * (1 + ‖c‖) ^ d, d, by positivity, fun z => (h (z + c)).trans ?_⟩
  apply Real.exp_le_exp.mpr
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by positivity)
  have hnorm := norm_add_le z c
  nlinarith [norm_nonneg z, norm_nonneg c, mul_nonneg (norm_nonneg z) (norm_nonneg c)]

theorem term_conjugate (a : Coeff) (s : ℂ) (n : ℕ) :
    LSeries.term (act (starRingEnd ℂ) a) s n = conj (LSeries.term a (conj s) n) := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀]
    congr 1
    simpa using Complex.conj_cpow (n : ℂ) s (by
      rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
      exact Real.pi_ne_zero.symm)

theorem LSeries_conjugate (a : Coeff) (s : ℂ) :
    LSeries (act (starRingEnd ℂ) a) s = conj (LSeries a (conj s)) := by
  simp only [LSeries, term_conjugate, Complex.conj_tsum]

theorem LSeriesSummable_conjugate_iff (a : Coeff) (s : ℂ) :
    LSeriesSummable (act (starRingEnd ℂ) a) s ↔ LSeriesSummable a (conj s) := by
  change Summable (fun n => LSeries.term (act (starRingEnd ℂ) a) s n) ↔ _
  simp only [term_conjugate, Complex.summable_conj, LSeriesSummable]

structure SelbergGammaData where
  rank : ℕ
  Q : ℝ
  Q_pos : 0 < Q
  lam : Fin rank → ℝ
  lam_pos : ∀ j, 0 < lam j
  mu : Fin rank → ℂ
  mu_re : ∀ j, 0 ≤ (mu j).re
  omega : ℂ
  omega_norm : ‖omega‖ = 1

def SelbergGammaData.inverseFactor (D : SelbergGammaData) (s : ℂ) : ℂ :=
  Complex.exp (-((Real.log D.Q : ℝ) : ℂ) * s) *
    ∏ j, (Complex.Gamma ((D.lam j : ℂ) * s + D.mu j))⁻¹

def SelbergGammaData.factor (D : SelbergGammaData) (s : ℂ) : ℂ :=
  Complex.exp (((Real.log D.Q : ℝ) : ℂ) * s) *
    ∏ j, Complex.Gamma ((D.lam j : ℂ) * s + D.mu j)

theorem SelbergGammaData.inverseFactor_eq (D : SelbergGammaData) (s : ℂ) :
    D.inverseFactor s = (D.factor s)⁻¹ := by
  simp [SelbergGammaData.inverseFactor, SelbergGammaData.factor, neg_mul,
    Complex.exp_neg, Finset.prod_inv_distrib, mul_comm]

/-- At regular gamma points our reciprocal equation is exactly the usual
completed functional equation; no assumptions at Gamma's poles are smuggled in. -/
theorem SelbergGammaData.functionalEquation_iff (D : SelbergGammaData) (F : ℂ → ℂ)
    (s : ℂ) (hs : D.factor s ≠ 0) (hr : D.factor (1 - conj s) ≠ 0) :
    (F s * conj (D.inverseFactor (1 - conj s)) =
        D.omega * conj (F (1 - conj s)) * D.inverseFactor s) ↔
      (D.factor s * F s = D.omega * conj (D.factor (1 - conj s) * F (1 - conj s))) := by
  have hr' : conj (D.factor (1 - conj s)) ≠ 0 := by simpa using hr
  simp only [SelbergGammaData.inverseFactor_eq, map_inv₀, map_mul]
  field_simp
  constructor <;> intro h <;> linear_combination h

def SelbergGammaData.conjugate (D : SelbergGammaData) : SelbergGammaData where
  rank := D.rank
  Q := D.Q
  Q_pos := D.Q_pos
  lam := D.lam
  lam_pos := D.lam_pos
  mu := fun j => conj (D.mu j)
  mu_re := D.mu_re
  omega := conj D.omega
  omega_norm := by simpa using D.omega_norm

theorem SelbergGammaData.inverseFactor_conjugate (D : SelbergGammaData) (s : ℂ) :
    D.conjugate.inverseFactor s = conj (D.inverseFactor (conj s)) := by
  simp [SelbergGammaData.inverseFactor, SelbergGammaData.conjugate,
    map_prod, ← Complex.exp_conj, ← Complex.Gamma_conj]

def SelbergFunctionalEquation (F : ℂ → ℂ) : Prop :=
  ∃ D : SelbergGammaData, ∀ s : ℂ, s ≠ 0 → s ≠ 1 →
    F s * conj (D.inverseFactor (1 - conj s)) =
      D.omega * conj (F (1 - conj s)) * D.inverseFactor s

theorem SelbergFunctionalEquation.reflect {F : ℂ → ℂ}
    (h : SelbergFunctionalEquation F) : SelbergFunctionalEquation (reflect F) := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D.conjugate, fun s hs₀ hs₁ => ?_⟩
  have hs₁' : conj s ≠ 1 := fun he => hs₁ (by simpa using congrArg conj he)
  have h := congrArg conj (hD (conj s) (by simpa using hs₀) hs₁')
  simpa only [SelbergRigidity.reflect, SelbergGammaData.inverseFactor_conjugate,
    map_mul, map_sub, map_one, Complex.conj_conj] using h

/-- The first three Selberg axioms, including the nonzero condition. The
regularized entire function is recorded separately to avoid imposing a value at a pole. -/
structure SelbergCore (a : Coeff) (F : ℂ → ℂ) : Prop where
  nonzero : ∃ n : ℕ, n ≠ 0 ∧ a n ≠ 0
  converges : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s
  agrees : ∀ s : ℂ, 1 < s.re → F s = LSeries a s
  continuation : ∃ (m : ℕ) (G : ℂ → ℂ), Differentiable ℂ G ∧ FiniteOrder G ∧
    ∀ s : ℂ, s ≠ 1 → G s = (s - 1) ^ m * F s
  functionalEquation : SelbergFunctionalEquation F

def RamanujanBound (a : Coeff) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖a n‖ ≤ C * (n : ℝ) ^ ε

/-- The logarithmic Euler product: `b` is supported at positive prime powers.
Using `exp` specifies an analytic logarithm without choosing the principal branch. -/
def SelbergEulerProduct (a : Coeff) (F : ℂ → ℂ) : Prop :=
  a 1 = 1 ∧ ∃ (b : Coeff) (θ C : ℝ), θ < 1 / 2 ∧
    (∀ n : ℕ, n ≠ 0 → b n ≠ 0 → ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p ^ k) ∧
    (∀ n : ℕ, n ≠ 0 → ‖b n‖ ≤ C * (n : ℝ) ^ θ) ∧
    ∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ F s = Complex.exp (LSeries b s)

def ExtendedSelbergClass : Set Coeff := {a | ∃ F : ℂ → ℂ, SelbergCore a F}

def SelbergClass : Set Coeff :=
  {a | ∃ F : ℂ → ℂ, SelbergCore a F ∧ RamanujanBound a ∧ SelbergEulerProduct a F}

theorem selberg_subset_extended : SelbergClass ⊆ ExtendedSelbergClass := by
  rintro a ⟨F, hF, _, _⟩
  exact ⟨F, hF⟩

theorem SelbergCore.conjugate {a : Coeff} {F : ℂ → ℂ} (h : SelbergCore a F) :
    SelbergCore (act (starRingEnd ℂ) a) (reflect F) where
  nonzero := by
    obtain ⟨n, hn, ha⟩ := h.nonzero
    exact ⟨n, hn, by simpa [act] using ha⟩
  converges := fun s hs => (LSeriesSummable_conjugate_iff a s).mpr (h.converges _ (by simpa using hs))
  agrees := fun s hs => by rw [LSeries_conjugate]; exact congrArg conj (h.agrees _ (by simpa using hs))
  continuation := by
    obtain ⟨m, G, hG, ho, he⟩ := h.continuation
    refine ⟨m, reflect G, reflect_differentiable hG, ho.reflect, fun s hs => ?_⟩
    have hs' : conj s ≠ 1 := fun he => hs (by simpa using congrArg conj he)
    simpa [reflect] using congrArg conj (he (conj s) hs')
  functionalEquation := h.functionalEquation.reflect

theorem RamanujanBound.conjugate {a : Coeff} (h : RamanujanBound a) :
    RamanujanBound (act (starRingEnd ℂ) a) := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  exact ⟨C, fun n hn => by simpa [act] using hC n hn⟩

theorem SelbergEulerProduct.conjugate {a : Coeff} {F : ℂ → ℂ}
    (h : SelbergEulerProduct a F) : SelbergEulerProduct (act (starRingEnd ℂ) a) (reflect F) := by
  obtain ⟨ha, b, θ, C, hθ, hsupp, hbound, heq⟩ := h
  refine ⟨by simp [act, ha], act (starRingEnd ℂ) b, θ, C, hθ, ?_, ?_, ?_⟩
  · intro n hn hb
    exact hsupp n hn (by simpa [act] using hb)
  · intro n hn
    simpa [act] using hbound n hn
  · intro s hs
    obtain ⟨hb, he⟩ := heq (conj s) (by simpa using hs)
    refine ⟨(LSeriesSummable_conjugate_iff b s).mpr hb, ?_⟩
    simpa [reflect, LSeries_conjugate, ← Complex.exp_conj] using congrArg conj he

theorem extendedSelberg_conjugate :
    ∀ a ∈ ExtendedSelbergClass, act (starRingEnd ℂ) a ∈ ExtendedSelbergClass := by
  rintro a ⟨F, hF⟩
  exact ⟨reflect F, hF.conjugate⟩

theorem selberg_conjugate : ∀ a ∈ SelbergClass, act (starRingEnd ℂ) a ∈ SelbergClass := by
  rintro a ⟨F, hF, hr, he⟩
  exact ⟨reflect F, hF.conjugate, hr.conjugate, he.conjugate⟩

/-- The only remaining input for the classical application is membership of
the specific Dirichlet test shifts in the explicit five-axiom class above. -/
def selbergShiftFamily
    (ht : ∀ t : ℝ, shift testCharacter t ∈ SelbergClass) : ShiftFamily SelbergClass :=
  shiftFamily_of_testCharacter selberg_conjugate
    (fun _ ha => ha.choose_spec.1.converges) ht

def extendedSelbergShiftFamily
    (ht : ∀ t : ℝ, shift testCharacter t ∈ ExtendedSelbergClass) : ShiftFamily ExtendedSelbergClass :=
  shiftFamily_of_testCharacter extendedSelberg_conjugate
    (fun _ ha => ha.choose_spec.converges) ht

theorem selberg_stabilizer
    (ht : ∀ t : ℝ, shift testCharacter t ∈ SelbergClass) (σ : ℂ ≃+* ℂ) :
    act σ.toRingHom '' SelbergClass = SelbergClass ↔ Standard σ.toRingHom :=
  stabilizer (selbergShiftFamily ht) σ

/-- The native analytic results discharge nonvanishing of the coefficient
sequence, convergence, agreement, entireness, and Ramanujan. These three inputs
are the remaining obligations, stated for actual functions rather than a class. -/
theorem dirichlet_shift_mem_selberg_of {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (t : ℝ)
    (hgrowth : FiniteOrder χ.LFunction)
    (hfe : SelbergFunctionalEquation (shiftedLFunction χ t))
    (heuler : SelbergEulerProduct (shift χ t) (shiftedLFunction χ t)) :
    shift χ t ∈ SelbergClass := by
  refine ⟨shiftedLFunction χ t, ?_, ?_, heuler⟩
  · refine ⟨⟨1, one_ne_zero, by simp⟩, fun _ hs => shift_converges χ t hs,
      fun _ hs => shiftedLFunction_eq_LSeries χ t hs, ?_, hfe⟩
    exact ⟨0, shiftedLFunction χ t, shiftedLFunction_entire χ hne t,
      hgrowth.translate _, fun s _ => by simp⟩
  · intro ε hε
    exact ⟨1, fun n hn => by simpa using shift_ramanujan χ t hε.le hn⟩

theorem dirichlet_shift_mem_extended_of {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (t : ℝ)
    (hgrowth : FiniteOrder χ.LFunction)
    (hfe : SelbergFunctionalEquation (shiftedLFunction χ t)) :
    shift χ t ∈ ExtendedSelbergClass := by
  refine ⟨shiftedLFunction χ t, ⟨1, one_ne_zero, by simp⟩,
    fun _ hs => shift_converges χ t hs,
    fun _ hs => shiftedLFunction_eq_LSeries χ t hs, ?_, hfe⟩
  exact ⟨0, shiftedLFunction χ t, shiftedLFunction_entire χ hne t,
    hgrowth.translate _, fun s _ => by simp⟩

/-- A precise conditional application to the classical Selberg class. No
assumed `ShiftFamily` occurs in the type; the residual analytic statements do. -/
theorem selberg_four_conditions_of_dirichlet
    (hgrowth : FiniteOrder testCharacter.LFunction)
    (hfe : ∀ t : ℝ, SelbergFunctionalEquation (shiftedLFunction testCharacter t))
    (heuler : ∀ t : ℝ, SelbergEulerProduct (shift testCharacter t) (shiftedLFunction testCharacter t))
    (f : ℂ →+* ℂ) :
    (Standard f ↔ Preserves f SelbergClass) ∧
    (Preserves f SelbergClass ↔ UniformHalfPlane f SelbergClass) ∧
    (UniformHalfPlane f SelbergClass ↔ ShiftHalfPlane f) :=
  four_conditions (selbergShiftFamily (fun t => dirichlet_shift_mem_selberg_of
    testCharacter testCharacter_nonprincipal t hgrowth (hfe t) (heuler t))) f

theorem extendedSelberg_four_conditions_of_dirichlet
    (hgrowth : FiniteOrder testCharacter.LFunction)
    (hfe : ∀ t : ℝ, SelbergFunctionalEquation (shiftedLFunction testCharacter t))
    (f : ℂ →+* ℂ) :
    (Standard f ↔ Preserves f ExtendedSelbergClass) ∧
    (Preserves f ExtendedSelbergClass ↔ UniformHalfPlane f ExtendedSelbergClass) ∧
    (UniformHalfPlane f ExtendedSelbergClass ↔ ShiftHalfPlane f) :=
  four_conditions (extendedSelbergShiftFamily (fun t => dirichlet_shift_mem_extended_of
    testCharacter testCharacter_nonprincipal t hgrowth (hfe t))) f

end SelbergRigidity
