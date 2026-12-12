import DirichletSelbergFE
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Cancellation in the level-three Dirichlet series

Pair the two nonzero residue classes before continuing the sum to Re s > 1/4.
All regrouping of the original series takes place in Re s > 1.
-/
noncomputable section
namespace SelbergRigidity.LevelThree
open Set Filter
open scoped Topology

def weight (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(5/4) : ℝ)

theorem weight_summable : Summable weight := by
  have h := (Real.summable_nat_rpow.mpr (show (-(5/4) : ℝ) < -1 by norm_num))
  simpa only [weight, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

def pair (n : ℕ) (s : ℂ) : ℂ :=
  ((1 + 3 * n : ℕ) : ℂ) ^ (-s) - ((2 + 3 * n : ℕ) : ℂ) ^ (-s)

private theorem pair_bound_aux {s : ℂ} (hs : 1/4 < s.re) {x y : ℝ}
    (hx : 1 ≤ x) (hxy : y = x+1) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-(5/4) : ℝ) := by
  have hn : -s ≠ 0 := neg_ne_zero.mpr (by intro h; rw [h, Complex.zero_re] at hs; linarith)
  have hd : ∀ u ∈ Icc x y, HasDerivWithinAt (fun v : ℝ => (v : ℂ) ^ (-s))
      (-s * (u : ℂ) ^ (-s-1)) (Icc x y) u := by
    intro u hu
    exact (hasDerivAt_ofReal_cpow_const (by linarith [hu.1] : u ≠ 0) hn).hasDerivWithinAt
  have hb : ∀ u ∈ Ico x y, ‖-s * (u : ℂ) ^ (-s-1)‖ ≤ ‖s‖ * x ^ (-(5/4) : ℝ) := by
    intro u hu
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1] : 0 < u),
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < x) hu.1 (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun u => -s * (u : ℂ) ^ (-s-1)) hd hb y (right_mem_Icc.mpr (by linarith))
  rw [norm_sub_rev, show y - x = 1 by linarith, mul_one] at h
  exact h

theorem pair_bound (n : ℕ) {s : ℂ} (hs : 1/4 < s.re) :
    ‖pair n s‖ ≤ ‖s‖ * weight n := by
  have h := pair_bound_aux hs (x := ((1 + 3 * n : ℕ) : ℝ)) (y := ((2 + 3 * n : ℕ) : ℝ))
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) (by push_cast; ring)
  rw [Complex.ofReal_natCast, Complex.ofReal_natCast] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by positivity : 0 < (n : ℝ)+1) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
    (by norm_num)) (norm_nonneg s))

theorem pair_diff (n : ℕ) : Differentiable ℂ (pair n) := by
  intro s
  exact ((differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).sub
    ((differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by omega))))

def series (s : ℂ) : ℂ := ∑' n : ℕ, pair n s

theorem series_diff : DifferentiableOn ℂ series {s | 1/4 < s.re} := by
  intro z hz
  let U := {s : ℂ | 1/4 < s.re} ∩ {s | ‖s‖ < ‖z‖+1}
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hu : z ∈ U := ⟨hz, by simp⟩
  have h : DifferentiableOn ℂ series U :=
    Complex.differentiableOn_tsum_of_summable_norm (F := pair)
      (weight_summable.mul_left (‖z‖+1)) (fun n => (pair_diff n).differentiableOn) ho
      (fun n s hs => (pair_bound n hs.1).trans (mul_le_mul_of_nonneg_right
        (le_of_lt hs.2) (by unfold weight; positivity)))
  exact (h.differentiableAt (ho.mem_nhds hu)).differentiableWithinAt

theorem series_eq_right {s : ℂ} (hs : 1 < s.re) : testCharacter.LFunction s = series s := by
  let f := LSeries.term (fun n : ℕ => testCharacter (n : ZMod 3)) s
  have hf : Summable f := testCharacter.LSeriesSummable_of_one_lt_re hs
  have h1 : Summable (fun m : ℕ => f (1+3*m)) := hf.comp_injective (i := fun m => 1+3*m)
    (by intro a b h; dsimp at h; omega)
  have h2 : Summable (fun m : ℕ => f (2+3*m)) := hf.comp_injective (i := fun m => 2+3*m)
    (by intro a b h; dsimp at h; omega)
  have h0 (m : ℕ) : f (0+3*m) = 0 := by
    unfold f
    rw [LSeries.term_of_ne_zero' (show s ≠ 0 by intro h; rw [h, Complex.zero_re] at hs; linarith)]
    simp [testCharacter.map_zero, show (3 : ZMod 3) = 0 by decide]
  have hpair (m : ℕ) : f (1+3*m) + f (2+3*m) = pair m s := by
    unfold f pair
    rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero (by omega)]
    have hχ : testCharacter (-1) = -1 := testCharacter_odd
    have e1 : ((1+3*m : ℕ) : ZMod 3) = 1 := by push_cast; simp [show (3 : ZMod 3) = 0 by decide]
    have e2 : ((2+3*m : ℕ) : ZMod 3) = -1 := by
      push_cast
      rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero]
      decide
    rw [e1, e2, map_one, hχ, Complex.cpow_neg, Complex.cpow_neg]
    ring
  rw [testCharacter.LFunction_eq_LSeries hs, LSeries, Nat.sumByResidueClasses hf 3]
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  change (∑' m, f (0+3*m)) + ((∑' m, f (1+3*m)) + ∑' m, f (2+3*m)) = _
  simp only [h0, tsum_zero, ← h1.tsum_add h2, hpair, series]
  rw [zero_add]

theorem series_eq {s : ℂ} (hs : 1/4 < s.re) : testCharacter.LFunction s = series s := by
  have ho : IsOpen {z : ℂ | 1/4 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ {z : ℂ | 1/4 < z.re} := convex_halfSpace_gt Complex.reCLM.isLinear _
  have he : testCharacter.LFunction =ᶠ[𝓝 (2 : ℂ)] series := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    exact series_eq_right hz
  exact ((DirichletCharacter.differentiable_LFunction testCharacter_nonprincipal).differentiableOn.analyticOnNhd
    ho).eqOn_of_preconnected_of_eventuallyEq (series_diff.analyticOnNhd ho)
      hc.isPreconnected (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1/4 < z.re}) he hs

theorem right_bound {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖testCharacter.LFunction s‖ ≤ ‖s‖ * ∑' n : ℕ, weight n := by
  have ha : 1/4 < s.re := by linarith
  rw [series_eq ha, series, ← tsum_mul_left]
  have hw := weight_summable.mul_left ‖s‖
  have hp : Summable (fun n => pair n s) := .of_norm_bounded _ hw (fun n => pair_bound n ha)
  exact (norm_tsum_le_tsum_norm hp.norm).trans (hp.norm.tsum_le_tsum (fun n => pair_bound n ha) hw)

end SelbergRigidity.LevelThree
