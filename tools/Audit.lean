import SelbergUnconditional
import Lean.Util.CollectAxioms

/-! # Regression checks for theorem statements and transitive axiom dependencies

The examples use the original predicates and spell out the two standard maps.
Adding an analytic premise to any of the target theorems breaks this file.
-/
open SelbergRigidity

example : FiniteOrder testCharacter.LFunction := testCharacter_finiteOrder
example : ∀ t : ℝ, SelbergFunctionalEquation (shiftedLFunction testCharacter t) :=
  testCharacter_functionalEquation
example : ∀ t : ℝ, SelbergEulerProduct (shift testCharacter t) (shiftedLFunction testCharacter t) :=
  testCharacter_eulerProduct

example (f : ℂ →+* ℂ) :
    ((f = RingHom.id ℂ ∨ f = starRingEnd ℂ) ↔ Preserves f SelbergClass) ∧
    (Preserves f SelbergClass ↔ UniformHalfPlane f SelbergClass) ∧
    (UniformHalfPlane f SelbergClass ↔ ShiftHalfPlane f) :=
  selberg_four_conditions f
example (f : ℂ →+* ℂ) :
    ((f = RingHom.id ℂ ∨ f = starRingEnd ℂ) ↔ Preserves f ExtendedSelbergClass) ∧
    (Preserves f ExtendedSelbergClass ↔ UniformHalfPlane f ExtendedSelbergClass) ∧
    (UniformHalfPlane f ExtendedSelbergClass ↔ ShiftHalfPlane f) :=
  extendedSelberg_four_conditions f

example (σ : ℂ ≃+* ℂ) : act σ.toRingHom '' SelbergClass = SelbergClass ↔
    σ.toRingHom = RingHom.id ℂ ∨ σ.toRingHom = starRingEnd ℂ :=
  selberg_stabilizer_unconditional σ
example (σ : ℂ ≃+* ℂ) : act σ.toRingHom '' ExtendedSelbergClass = ExtendedSelbergClass ↔
    σ.toRingHom = RingHom.id ℂ ∨ σ.toRingHom = starRingEnd ℂ :=
  extendedSelberg_stabilizer σ

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let decls : Array Name := #[
    ``SelbergRigidity.rigidity_of_unit_circle,
    ``SelbergRigidity.rigidity_of_bounded_circle,
    ``SelbergRigidity.geometric_of_abs,
    ``SelbergRigidity.rigidity_of_shifts,
    ``SelbergRigidity.standard_preserves,
    ``SelbergRigidity.preserves_uniform,
    ``SelbergRigidity.uniform_shift,
    ``SelbergRigidity.shift_standard,
    ``SelbergRigidity.four_conditions,
    ``SelbergRigidity.stabilizer,
    ``SelbergRigidity.conductor_comp,
    ``SelbergRigidity.primitive_comp,
    ``SelbergRigidity.rootSign_cases,
    ``SelbergRigidity.rootSign_mul,
    ``SelbergRigidity.odd_normalization,
    ``SelbergRigidity.even_normalization,
    ``SelbergRigidity.shift_converges,
    ``SelbergRigidity.act_convolution,
    ``SelbergRigidity.preserves_character_products,
    ``SelbergRigidity.rigidity_of_maps_into,
    ``SelbergRigidity.satake_tensor,
    ``SelbergRigidity.fixed_character_test,
    ``SelbergRigidity.agrees_on_character_products,
    ``SelbergRigidity.countable_character_type,
    ``SelbergRigidity.uncountable_patterns,
    ``SelbergRigidity.uncountably_many_noncharacter_patterns,
    ``SelbergRigidity.primitive_character_with_value,
    ``SelbergRigidity.realizes_root,
    ``SelbergRigidity.character_products_iff_roots,
    ``SelbergRigidity.small_witness,
    ``SelbergRigidity.small_witness_minimal,
    ``SelbergRigidity.standard_iff_shift_halfPlane,
    ``SelbergRigidity.act_conjugate_twice,
    ``SelbergRigidity.conjugate_shift,
    ``SelbergRigidity.minimalShifts,
    ``SelbergRigidity.shift_mem_minimalShifts,
    ``SelbergRigidity.minimalShifts_conjugate,
    ``SelbergRigidity.minimalShifts_least,
    ``SelbergRigidity.minimalShifts_converges,
    ``SelbergRigidity.minimalShifts_family,
    ``SelbergRigidity.testCharacter_exists,
    ``SelbergRigidity.testCharacter,
    ``SelbergRigidity.testCharacter_primitive,
    ``SelbergRigidity.testCharacter_nonprincipal,
    ``SelbergRigidity.dirichletShiftFamily,
    ``SelbergRigidity.dirichlet_four_conditions,
    ``SelbergRigidity.dirichlet_stabilizer,
    ``SelbergRigidity.shiftFamily_of_testCharacter,
    ``SelbergRigidity.shift_eq_mul_cpow,
    ``SelbergRigidity.shift_term,
    ``SelbergRigidity.LSeries_shift,
    ``SelbergRigidity.shiftedLFunction,
    ``SelbergRigidity.shiftedLFunction_eq_LSeries,
    ``SelbergRigidity.shiftedLFunction_entire,
    ``SelbergRigidity.shift_ramanujan,
    ``SelbergRigidity.shift_one,
    ``SelbergRigidity.shiftedLFunction_eulerProduct,
    ``SelbergRigidity.shiftedCompletedLFunction,
    ``SelbergRigidity.shiftedCompletedLFunction_entire,
    ``SelbergRigidity.shiftedCompletedLFunction_one_sub,
    ``SelbergRigidity.shiftedLFunction_eq_completed_div_gammaFactor,
    ``SelbergRigidity.reflect,
    ``SelbergRigidity.reflect_reflect,
    ``SelbergRigidity.reflect_differentiable,
    ``SelbergRigidity.FiniteOrder,
    ``SelbergRigidity.FiniteOrder.reflect,
    ``SelbergRigidity.FiniteOrder.translate,
    ``SelbergRigidity.term_conjugate,
    ``SelbergRigidity.LSeries_conjugate,
    ``SelbergRigidity.LSeriesSummable_conjugate_iff,
    ``SelbergRigidity.SelbergGammaData.inverseFactor,
    ``SelbergRigidity.SelbergGammaData.factor,
    ``SelbergRigidity.SelbergGammaData.inverseFactor_eq,
    ``SelbergRigidity.SelbergGammaData.functionalEquation_iff,
    ``SelbergRigidity.SelbergGammaData.conjugate,
    ``SelbergRigidity.SelbergGammaData.inverseFactor_conjugate,
    ``SelbergRigidity.SelbergFunctionalEquation,
    ``SelbergRigidity.SelbergFunctionalEquation.reflect,
    ``SelbergRigidity.RamanujanBound,
    ``SelbergRigidity.SelbergEulerProduct,
    ``SelbergRigidity.ExtendedSelbergClass,
    ``SelbergRigidity.SelbergClass,
    ``SelbergRigidity.selberg_subset_extended,
    ``SelbergRigidity.SelbergCore.conjugate,
    ``SelbergRigidity.RamanujanBound.conjugate,
    ``SelbergRigidity.SelbergEulerProduct.conjugate,
    ``SelbergRigidity.extendedSelberg_conjugate,
    ``SelbergRigidity.selberg_conjugate,
    ``SelbergRigidity.selbergShiftFamily,
    ``SelbergRigidity.extendedSelbergShiftFamily,
    ``SelbergRigidity.selberg_stabilizer,
    ``SelbergRigidity.dirichlet_shift_mem_selberg_of,
    ``SelbergRigidity.dirichlet_shift_mem_extended_of,
    ``SelbergRigidity.selberg_four_conditions_of_dirichlet,
    ``SelbergRigidity.extendedSelberg_four_conditions_of_dirichlet,
    ``SelbergRigidity.DirichletFE.parity,
    ``SelbergRigidity.DirichletFE.scale,
    ``SelbergRigidity.DirichletFE.scale_pos,
    ``SelbergRigidity.DirichletFE.completed_inv,
    ``SelbergRigidity.DirichletFE.shifted_dual,
    ``SelbergRigidity.DirichletFE.completed,
    ``SelbergRigidity.DirichletFE.completed_fe,
    ``SelbergRigidity.DirichletFE.rootNumber_norm,
    ``SelbergRigidity.DirichletFE.omega,
    ``SelbergRigidity.DirichletFE.omega_norm,
    ``SelbergRigidity.DirichletFE.gammaData,
    ``SelbergRigidity.DirichletFE.inverseFactor_exp,
    ``SelbergRigidity.DirichletFE.shiftedCompletion,
    ``SelbergRigidity.DirichletFE.shiftedCompletion_entire,
    ``SelbergRigidity.DirichletFE.shifted_eq_completed_mul_inverseFactor,
    ``SelbergRigidity.DirichletFE.shiftedCompletion_fe,
    ``SelbergRigidity.DirichletFE.at_gamma_pole,
    ``SelbergRigidity.DirichletFE.reciprocal_fe,
    ``SelbergRigidity.DirichletFE.regular_fe,
    ``SelbergRigidity.DirichletFE.functionalEquation,
    ``SelbergRigidity.testCharacter_odd,
    ``SelbergRigidity.testCharacter_parity,
    ``SelbergRigidity.testCharacter_functionalEquation,
    ``SelbergRigidity.selberg_four_conditions_of_growth_euler,
    ``SelbergRigidity.extendedSelberg_four_conditions_of_growth,
    ``SelbergRigidity.DirichletEuler.index,
    ``SelbergRigidity.DirichletEuler.index_injective,
    ``SelbergRigidity.DirichletEuler.coeff,
    ``SelbergRigidity.DirichletEuler.coeff_index,
    ``SelbergRigidity.DirichletEuler.coeff_zero,
    ``SelbergRigidity.DirichletEuler.coeff_bound,
    ``SelbergRigidity.DirichletEuler.term_index,
    ``SelbergRigidity.DirichletEuler.log_series,
    ``SelbergRigidity.dirichlet_shift_euler,
    ``SelbergRigidity.LevelThree.weight,
    ``SelbergRigidity.LevelThree.weight_summable,
    ``SelbergRigidity.LevelThree.pair,
    ``SelbergRigidity.LevelThree.pair_bound,
    ``SelbergRigidity.LevelThree.pair_diff,
    ``SelbergRigidity.LevelThree.series,
    ``SelbergRigidity.LevelThree.series_diff,
    ``SelbergRigidity.LevelThree.series_eq_right,
    ``SelbergRigidity.LevelThree.series_eq,
    ``SelbergRigidity.LevelThree.right_bound,
    ``SelbergRigidity.GammaBounds.norm_gamma_le,
    ``SelbergRigidity.GammaBounds.gamma_compact_bound,
    ``SelbergRigidity.GammaBounds.gamma_bound,
    ``SelbergRigidity.GammaBounds.norm_sin,
    ``SelbergRigidity.GammaBounds.inverse_reflect,
    ``SelbergRigidity.LevelThree.global_bound,
    ``SelbergRigidity.testCharacter_finiteOrder,
    ``SelbergRigidity.testCharacter_eulerProduct,
    ``SelbergRigidity.testCharacter_mem_selberg,
    ``SelbergRigidity.testCharacter_mem_extended,
    ``SelbergRigidity.classicalFamily,
    ``SelbergRigidity.extendedFamily,
    ``SelbergRigidity.selberg_four_conditions,
    ``SelbergRigidity.extendedSelberg_four_conditions,
    ``SelbergRigidity.selberg_stabilizer_unconditional,
    ``SelbergRigidity.extendedSelberg_stabilizer]
  -- Visit shared dependencies only once, using the traversal behind #print axioms.
  let env ← getEnv
  for decl in decls do
    unless (env.checked.get.find? decl).isSome do
      throwError "Declaration missing from the checked environment: {decl}"
  let (_, state) := ((decls.forM CollectAxioms.collect).run env).run {}
  let extra := state.axioms.filter fun ax => !allowed.contains ax
  unless extra.isEmpty do
    throwError "Unexpected axioms: {extra}"
  logInfo m!"Checked {decls.size} declarations. Axioms: {state.axioms}"

#print axioms SelbergRigidity.selberg_four_conditions
#print axioms SelbergRigidity.extendedSelberg_four_conditions
#print axioms SelbergRigidity.selberg_stabilizer_unconditional
#print axioms SelbergRigidity.extendedSelberg_stabilizer
