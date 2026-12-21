import SelbergClass
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # The logarithmic Euler axiom for shifted Dirichlet series

Extend the Taylor coefficients by zero along the injection (p,k) ↦ p^(k+1).
Bounded coefficients give absolute convergence before regrouping the series.
-/
noncomputable section
namespace SelbergRigidity
namespace DirichletEuler

def index (i : Nat.Primes × ℕ) : ℕ := i.1.val ^ (i.2 + 1)

theorem index_injective : Function.Injective index := by
  rintro ⟨p,m⟩ ⟨q,n⟩ h
  obtain ⟨hp, hm⟩ := p.property.pow_inj q.property (m := m) (n := n) h
  exact Prod.ext (Subtype.ext hp) hm

variable {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)

def coeff : Coeff := Function.extend index
  (fun i => (shift χ t i.1.val) ^ (i.2 + 1) / ((i.2 + 1 : ℕ) : ℂ)) (fun _ => 0)

theorem coeff_index (p : Nat.Primes) (k : ℕ) :
    coeff χ t (index (p,k)) = (shift χ t p.val) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) :=
  index_injective.extend_apply _ _ _

theorem coeff_zero {n : ℕ} (hn : n ∉ Set.range index) : coeff χ t n = 0 :=
  Function.extend_apply' _ _ _ hn

theorem coeff_bound (n : ℕ) : ‖coeff χ t n‖ ≤ 1 := by
  by_cases hn : n ∈ Set.range index
  · obtain ⟨⟨p,k⟩, rfl⟩ := hn
    rw [coeff_index, norm_div, norm_pow, Complex.norm_natCast]
    have h : ‖shift χ t p.val‖ ≤ 1 := by
      simpa using shift_ramanujan χ t (le_refl (0 : ℝ)) p.property.ne_zero
    rw [div_le_one (by positivity)]
    exact (pow_le_one₀ (norm_nonneg _) h).trans (by simp)
  · simp [coeff_zero χ t hn]

private theorem cpow_of_pow (p k : ℕ) (s : ℂ) :
    ((p ^ k : ℕ) : ℂ) ^ s = ((p : ℂ) ^ s) ^ k := by
  simpa only [Real.rpow_natCast_mul, Real.rpow_natCast, Complex.ofReal_natCast,
    Complex.ofReal_pow, Nat.cast_pow, Complex.cpow_nat_mul] using
    (Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg p) (k : ℝ) s).symm

theorem term_index (p : Nat.Primes) (k : ℕ) (s : ℂ) :
    LSeries.term (coeff χ t) s (index (p,k)) =
      (shift χ t p.val * (p.val : ℂ) ^ (-s)) ^ (k+1) / ((k+1 : ℕ) : ℂ) := by
  have hn : index (p,k) ≠ 0 := pow_ne_zero _ p.property.ne_zero
  rw [LSeries.term_of_ne_zero hn, coeff_index, index]
  dsimp only
  rw [cpow_of_pow, mul_pow, Complex.cpow_neg, inv_pow, div_eq_mul_inv, div_eq_mul_inv,
    div_eq_mul_inv]
  ring

theorem log_series {s : ℂ} (hs : 1 < s.re) :
    LSeries (coeff χ t) s =
    ∑' p : Nat.Primes, -Complex.log (1 - shift χ t p.val * (p.val : ℂ) ^ (-s)) := by
  have hsum : Summable (LSeries.term (coeff χ t) s) :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => coeff_bound χ t n) hs
  have hsupport : Function.support (LSeries.term (coeff χ t) s) ⊆ Set.range index := by
    intro n hn
    by_contra he
    apply hn
    by_cases hz : n = 0
    · simp [hz]
    · rw [LSeries.term_of_ne_zero hz, coeff_zero χ t he, zero_div]
  unfold LSeries
  rw [← index_injective.tsum_eq hsupport]
  refine (hsum.comp_injective index_injective).tsum_prod.trans ?_
  apply tsum_congr
  intro p
  have hz : ‖shift χ t p.val * (p.val : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    have h : ‖shift χ t p.val‖ ≤ 1 := by
      simpa using shift_ramanujan χ t (le_refl (0 : ℝ)) p.property.ne_zero
    exact (mul_le_mul h (Complex.norm_prime_cpow_le_one_half p hs)
      (norm_nonneg _) zero_le_one).trans_lt (by norm_num)
  have he := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hz)
  simp only [Finset.sum_range_one, Nat.cast_zero, div_zero, sub_zero] at he
  simp only [Function.comp_apply, term_index]
  exact he.tsum_eq

end DirichletEuler
open DirichletEuler

theorem dirichlet_shift_euler {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    SelbergEulerProduct (shift χ t) (shiftedLFunction χ t) := by
  refine ⟨shift_one χ t, coeff χ t, 0, 1, by norm_num, ?_, ?_, ?_⟩
  · intro n _ hn
    obtain ⟨⟨p,k⟩,rfl⟩ := show n ∈ Set.range index from
      by_contra fun h => hn (coeff_zero χ t h)
    exact ⟨p.val, k+1, p.property, by omega, rfl⟩
  · intro n _
    simpa using coeff_bound χ t n
  · intro s hs
    refine ⟨LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => coeff_bound χ t n) hs, ?_⟩
    have hu : 1 < (s + (t : ℂ) * Complex.I).re := by simpa using hs
    rw [log_series χ t hs, shiftedLFunction, χ.LFunction_eq_LSeries hu,
      ← χ.LSeries_eulerProduct_exp_log hu]
    congr 1
    apply tsum_congr
    intro p
    rw [shift_eq_mul_cpow χ t p.property.ne_zero, mul_assoc,
      ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr p.property.ne_zero)]
    rw [show -(t : ℂ) * Complex.I + -s = -(s + (t : ℂ) * Complex.I) by ring]

end SelbergRigidity
