import SelbergClass
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Injectivity

/-! # The Euler axiom on a right half-plane

Suppose L(a) = exp L(b) on a sufficiently far right half-plane, L(a)
converges absolutely on Re(s)>1 and b satisfies the prime-power support
and exponent conditions. We derive a(1)=1 and b(p)=a(p), then prove
absolute convergence and the exponential identity throughout Re(s)>1.
-/

noncomputable section
open ComplexConjugate Filter Topology
namespace SelbergRigidity.Positive

def Supported (b : Coeff) : Prop :=
  ∀ n : ℕ, n ≠ 0 → b n ≠ 0 → ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p ^ k

theorem Supported.at_one {b : Coeff} (h : Supported b) : b 1 = 0 := by
  by_contra hb
  obtain ⟨p, k, hp, hk, he⟩ := h 1 one_ne_zero hb
  exact (Nat.one_lt_pow hk.ne' hp.one_lt).ne he

def ConvergesRight (a : Coeff) (T : ℝ) : Prop :=
  ∀ s : ℂ, T < s.re → LSeriesSummable a s

theorem lt_re {a : Coeff} {T : ℝ} (h : ConvergesRight a T) {s : ℂ} (hs : T < s.re) :
    LSeries.abscissaOfAbsConv a < s.re :=
  (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (x := T) (fun y hy => h y hy)).trans_lt (EReal.coe_lt_coe_iff.mpr hs)

theorem finite_abscissa {a : Coeff} {T : ℝ} (h : ConvergesRight a T) :
    LSeries.abscissaOfAbsConv a < ⊤ :=
  (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (x := T) (fun y hy => h y hy)).trans_lt (EReal.coe_lt_top _)

theorem analytic_right {a : Coeff} {T : ℝ} (h : ConvergesRight a T) :
    AnalyticOnNhd ℂ (LSeries a) {s : ℂ | T < s.re} :=
  (LSeries_analyticOnNhd a).mono fun _ hs => lt_re h hs

/-- This assumption does not prescribe a(1), or absolute convergence of the
logarithmic series on the whole half-plane Re(s) > 1. -/
structure RightIdentity (a b : Coeff) (T : ℝ) : Prop where
  convA : ConvergesRight a T
  convB : ConvergesRight b T
  eq : ∀ s : ℂ, T < s.re → LSeries a s = Complex.exp (LSeries b s)

theorem RightIdentity.normalization {a b : Coeff} {T : ℝ}
    (h : RightIdentity a b T) (hb : Supported b) : a 1 = 1 := by
  have ha := LSeries.tendsto_atTop (finite_abscissa h.convA)
  have he := Complex.continuous_exp.continuousAt.tendsto.comp
    (LSeries.tendsto_atTop (finite_abscissa h.convB))
  have heq : (fun x : ℝ => LSeries a x) =ᶠ[atTop]
      (fun x : ℝ => Complex.exp (LSeries b x)) := by
    filter_upwards [eventually_gt_atTop T] with x hx
    exact h.eq x hx
  simpa [hb.at_one] using tendsto_nhds_unique (ha.congr' heq) he

/-- Differentiate F = exp B on the common half-plane. Uniqueness of
Dirichlet coefficients gives (log n) a(n) = (a ∗ (log · b))(n). -/
theorem RightIdentity.log_coeff {a b : Coeff} {T : ℝ} (h : RightIdentity a b T)
    {n : ℕ} (hn : n ≠ 0) :
    LSeries.logMul a n = LSeries.convolution a (LSeries.logMul b) n := by
  have h₁ : ConvergesRight (LSeries.logMul a) T :=
    fun _ hs => LSeriesSummable_logMul_of_lt_re (lt_re h.convA hs)
  have h₂ : ConvergesRight (LSeries.logMul b) T :=
    fun _ hs => LSeriesSummable_logMul_of_lt_re (lt_re h.convB hs)
  have h₃ : ConvergesRight (LSeries.convolution a (LSeries.logMul b)) T :=
    fun s hs => (h.convA s hs).convolution (h₂ s hs)
  refine LSeries.eq_of_LSeries_eventually_eq (finite_abscissa h₁) (finite_abscissa h₃) ?_ hn
  filter_upwards [eventually_gt_atTop T] with x hx
  have he : LSeries a =ᶠ[𝓝 (x : ℂ)] (fun z => Complex.exp (LSeries b z)) := by
    have ho : IsOpen {z : ℂ | T < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show (x : ℂ) ∈ _ from hx)] with z hz
    exact h.eq z hz
  have hd := (LSeries_hasDerivAt (lt_re h.convA (s := (x : ℂ)) hx)).unique
    ((LSeries_hasDerivAt (lt_re h.convB (s := (x : ℂ)) hx)).cexp.congr_of_eventuallyEq he)
  rw [← h.eq _ hx, mul_neg, neg_inj] at hd
  exact hd.trans (LSeries_convolution' (h.convA _ hx) (h₂ _ hx)).symm

theorem RightIdentity.prime_coeff {a b : Coeff} {T : ℝ} (h : RightIdentity a b T)
    (hb : Supported b) {p : ℕ} (hp : p.Prime) : b p = a p := by
  have hh := h.log_coeff hp.ne_zero
  have hc : LSeries.convolution a (LSeries.logMul b) p = LSeries.logMul b p := by
    rw [LSeries.convolution_def]
    dsimp only
    rw [Finset.sum_eq_single (1,p)]
    · simp [h.normalization hb]
    · rintro ⟨i,j⟩ hij hne
      have hm : i * j = p := (Nat.mem_divisorsAntidiagonal.mp hij).1
      rcases (Nat.dvd_prime hp).mp (show j ∣ p from ⟨i, hm.symm.trans (mul_comm _ _)⟩) with hj | hj
      · simp [hj, LSeries.logMul]
      · subst j
        have hi : i = 1 := mul_right_cancel₀ hp.ne_zero (hm.trans (one_mul p).symm)
        exact (hne (by simp [hi])).elim
    · exact fun hn => (hn (Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul p, hp.ne_zero⟩)).elim
  have hl : Complex.log (p : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  exact mul_left_cancel₀ hl (hc.symm.trans hh.symm)


private def highPower (i : Nat.Primes × ℕ) : ℕ := i.1.val ^ (i.2 + 2)

private theorem highPower_injective : Function.Injective highPower := by
  rintro ⟨p,m⟩ ⟨q,n⟩ h
  obtain ⟨hp, hm⟩ := p.property.pow_inj q.property (m := m+1) (n := n+1) h
  exact Prod.ext (Subtype.ext hp) (Nat.succ.inj hm)

/-- At p^(k+2), use C p^(-2δ) (2^(-δ))^k, with δ = Re(s) - θ > 1/2.
This bound is summable in both variables. -/
private theorem highPower_summable {b : Coeff} {θ C : ℝ} (hθ : θ < 1 / 2)
    (hb : ∀ n : ℕ, n ≠ 0 → ‖b n‖ ≤ C * (n : ℝ) ^ θ)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (LSeries.term b s ∘ highPower) := by
  let δ := s.re - θ
  have hd' : 0 < δ := by dsimp [δ]; linarith
  have hC : 0 ≤ C := (norm_nonneg (b 1)).trans (by simpa using hb 1 one_ne_zero)
  have hp : Summable (fun p : Nat.Primes => 1 / (p.val : ℝ) ^ (2 * δ)) :=
    (Real.summable_one_div_nat_rpow.mpr (show 1 < 2 * δ by dsimp [δ]; linarith)).comp_injective
      (show Function.Injective (fun p : Nat.Primes => p.val) from Subtype.val_injective)
  have hk : Summable (fun k : ℕ => (1 / (2 : ℝ) ^ δ) ^ k) :=
    summable_geometric_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).mpr (Real.one_lt_rpow (by norm_num) hd'))
  have hpk := (hp.mul_of_nonneg hk (fun p => by simp only [Pi.zero_apply]; positivity)
    (fun k => by simp only [Pi.zero_apply]; positivity)).mul_left C
  refine Summable.of_norm_bounded _ hpk ?_
  rintro ⟨p,k⟩
  let n := p.val ^ (k+2)
  have hn : n ≠ 0 := pow_ne_zero _ p.property.ne_zero
  have hpp : 2 ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
  have hpp' : 0 < (p.val : ℝ) := by linarith
  change ‖LSeries.term b s n‖ ≤ C * (1 / (p.val : ℝ) ^ (2 * δ) * (1 / (2 : ℝ) ^ δ) ^ k)
  rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  calc
    _ ≤ C * (n : ℝ) ^ θ / (n : ℝ) ^ s.re :=
      div_le_div_of_nonneg_right (hb n hn) (by positivity)
    _ = C * (1 / (n : ℝ) ^ δ) := by
      rw [mul_div_assoc, ← Real.rpow_sub (by positivity : 0 < (n : ℝ)),
        show θ - s.re = -δ by dsimp [δ]; ring, Real.rpow_neg (by positivity), one_div]
    _ = C * (1 / (p.val : ℝ) ^ (2 * δ) * (1 / (p.val : ℝ) ^ δ) ^ k) := by
      dsimp [n]
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul hpp'.le, Nat.cast_add, Nat.cast_ofNat,
        add_mul, Real.rpow_add hpp', mul_comm (k : ℝ), Real.rpow_mul_natCast hpp'.le]
      simp only [one_div, mul_inv, inv_pow, mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity)
        (one_div_le_one_div_of_le (by positivity)
          (Real.rpow_le_rpow (by norm_num) hpp hd'.le)) k

theorem log_converges {a b : Coeff} (ha : ConvergesRight a 1) (hsupp : Supported b)
    (hprime : ∀ p : ℕ, p.Prime → b p = a p)
    {θ C : ℝ} (hθ : θ < 1 / 2)
    (hb : ∀ n : ℕ, n ≠ 0 → ‖b n‖ ≤ C * (n : ℝ) ^ θ) : ConvergesRight b 1 := by
  intro s hs
  let P := {n : ℕ | n.Prime}
  have hp : Summable (P.indicator (LSeries.term b s)) := by
    refine ((ha s hs).indicator P).congr ?_
    intro n
    by_cases hn : n.Prime
    · simp [P, hn, LSeries.term_of_ne_zero hn.ne_zero, hprime n hn]
    · simp [P, hn]
  have hq : Summable (Pᶜ.indicator (LSeries.term b s)) := by
    apply (highPower_injective.summable_iff ?_).mp
    · exact (highPower_summable hθ hb hs).indicator (highPower ⁻¹' Pᶜ)
    intro n hn
    by_cases h : n.Prime
    · simp [P, h]
    by_cases h₀ : n = 0
    · simp [h₀]
    have hz : b n = 0 := by
      by_contra he
      obtain ⟨p, k, hpr, hk, rfl⟩ := hsupp n h₀ he
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero => exact h (by simpa using hpr)
        | succ k => exact hn ⟨(⟨p,hpr⟩,k),rfl⟩
    simp [P, h, h₀, hz]
  refine (hp.add hq).congr fun n => ?_
  by_cases hn : n ∈ P <;> simp [hn]

theorem extend_right_identity {a b : Coeff} {T : ℝ} (h : RightIdentity a b T)
    (ha : ConvergesRight a 1) (hb : ConvergesRight b 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries a s = Complex.exp (LSeries b s) := by
  let x := max 1 T + 1
  have h₁ : 1 < x := by dsimp [x]; linarith [le_max_left (1 : ℝ) T]
  have hT : T < x := by dsimp [x]; linarith [le_max_right (1 : ℝ) T]
  have hc : Convex ℝ {z : ℂ | 1 < z.re} := convex_halfSpace_gt Complex.reCLM.isLinear _
  have he : LSeries a =ᶠ[𝓝 (x : ℂ)] (fun z => Complex.exp (LSeries b z)) := by
    have ho : IsOpen {z : ℂ | T < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show (x : ℂ) ∈ _ from hT)] with z hz
    exact h.eq z hz
  exact (analytic_right ha).eqOn_of_preconnected_of_eventuallyEq (analytic_right hb).cexp
    hc.isPreconnected (show (x : ℂ) ∈ _ from h₁) he hs

end SelbergRigidity.Positive
