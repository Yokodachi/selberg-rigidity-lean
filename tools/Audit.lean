import SelbergPositiveRigidity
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

-- These checks use the positive-index definitions and never assume a(0) = 0.
section PositiveTests
open SelbergRigidity.Positive

example (a : Coeff) (c : ℂ) :
    (Function.update a 0 c ∈ SelbergClass ↔ a ∈ SelbergClass) ∧
    (Function.update a 0 c ∈ ExtendedSelbergClass ↔ a ∈ ExtendedSelbergClass) :=
  update_zero a c

example (a : Coeff) : a ∈ SelbergClass ↔ (fun n : ℕ+ => a n.val) ∈ S :=
  mem_selberg_iff a

example (a : Coeff) : a ∈ ExtendedSelbergClass ↔ (fun n : ℕ+ => a n.val) ∈ Sharp :=
  mem_extended_iff a

example (a : Coeff) : (fun n : ℕ+ => a n.val) ∈ SharpAll ↔
    a ∈ ExtendedSelbergClass ∨ ∀ n : ℕ, n ≠ 0 → a n = 0 :=
  mem_sharpAll_iff a

example : Quotient (samePositive SelbergClass) ≃ S := selbergQuotient
example : Quotient (samePositive ExtendedSelbergClass) ≃ Sharp := extendedQuotient

example : {a : Coeff // a ∈ SelbergClass ∧ a 0 = 0} ≃ S :=
  normalizedEquiv mem_selberg_iff

example : {a : Coeff // a ∈ ExtendedSelbergClass ∧ a 0 = 0} ≃ Sharp :=
  normalizedEquiv mem_extended_iff

example (a : Coeff) (s z : ℂ) :
    HasSum (fun n : ℕ+ => a n.val / (n.val : ℂ) ^ s) z ↔ LSeriesHasSum a s z :=
  hasSum_iff a s z

example (F : ℂ → ℂ) (h : Continuation F) :
    Completed F ↔ SelbergFunctionalEquation F := completed_iff h

example (a : Coeff) (F : ℂ → ℂ) (h : Represents (fun n : ℕ+ => a n.val) F) :
    SelbergEulerProduct a F ↔ Euler F := euler_iff h

example : constantSeq 2 ∈ Sharp ∧ constantSeq 2 ∉ S := two_separates

example (f : ℂ →+* ℂ) :
    ((f = RingHom.id ℂ ∨ f = starRingEnd ℂ) ↔ Keeps f S) ∧
    (Keeps f S ↔ CommonHalfPlane f S) ∧ (CommonHalfPlane f S ↔ TestHalfPlane f) :=
  selberg_four f

example (f : ℂ →+* ℂ) :
    ((f = RingHom.id ℂ ∨ f = starRingEnd ℂ) ↔ Keeps f Sharp) ∧
    (Keeps f Sharp ↔ CommonHalfPlane f Sharp) ∧ (CommonHalfPlane f Sharp ↔ TestHalfPlane f) :=
  extended_four f

example (f : ℂ →+* ℂ) :
    ((f = RingHom.id ℂ ∨ f = starRingEnd ℂ) ↔ Keeps f SharpAll) ∧
    (Keeps f SharpAll ↔ CommonHalfPlane f SharpAll) ∧
    (CommonHalfPlane f SharpAll ↔ TestHalfPlane f) :=
  extended_all_four f

example (σ : ℂ ≃+* ℂ) : action σ.toRingHom '' S = S ↔
    σ.toRingHom = RingHom.id ℂ ∨ σ.toRingHom = starRingEnd ℂ :=
  Positive.selberg_stabilizer σ

example (σ : ℂ ≃+* ℂ) : action σ.toRingHom '' Sharp = Sharp ↔
    σ.toRingHom = RingHom.id ℂ ∨ σ.toRingHom = starRingEnd ℂ :=
  Positive.extended_stabilizer σ

example (σ : ℂ ≃+* ℂ) : action σ.toRingHom '' SharpAll = SharpAll ↔
    σ.toRingHom = RingHom.id ℂ ∨ σ.toRingHom = starRingEnd ℂ :=
  Positive.extended_all_stabilizer σ

end PositiveTests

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
    ``SelbergRigidity.extendedSelberg_stabilizer,
    ``SelbergRigidity.Positive.Supported,
    ``SelbergRigidity.Positive.Supported.at_one,
    ``SelbergRigidity.Positive.ConvergesRight,
    ``SelbergRigidity.Positive.lt_re,
    ``SelbergRigidity.Positive.finite_abscissa,
    ``SelbergRigidity.Positive.analytic_right,
    ``SelbergRigidity.Positive.RightIdentity,
    ``SelbergRigidity.Positive.RightIdentity.normalization,
    ``SelbergRigidity.Positive.RightIdentity.log_coeff,
    ``SelbergRigidity.Positive.RightIdentity.prime_coeff,
    ``SelbergRigidity.Positive.log_converges,
    ``SelbergRigidity.Positive.extend_right_identity,
    ``SelbergRigidity.Positive.Seq,
    ``SelbergRigidity.Positive.restrict,
    ``SelbergRigidity.Positive.extend,
    ``SelbergRigidity.Positive.extend_zero,
    ``SelbergRigidity.Positive.restrict_extend,
    ``SelbergRigidity.Positive.restrict_eq_iff,
    ``SelbergRigidity.Positive.extend_restrict,
    ``SelbergRigidity.Positive.term,
    ``SelbergRigidity.Positive.hasSum_iff,
    ``SelbergRigidity.Positive.absConv_iff,
    ``SelbergRigidity.Positive.series_eq,
    ``SelbergRigidity.Positive.Continuation,
    ``SelbergRigidity.Positive.Completed,
    ``SelbergRigidity.Positive.factor_ne_zero,
    ``SelbergRigidity.Positive.inverseFactor_entire,
    ``SelbergRigidity.Positive.completed_iff,
    ``SelbergRigidity.Positive.Represents,
    ``SelbergRigidity.Positive.Core,
    ``SelbergRigidity.Positive.Ramanujan,
    ``SelbergRigidity.Positive.Euler,
    ``SelbergRigidity.Positive.S,
    ``SelbergRigidity.Positive.SharpAll,
    ``SelbergRigidity.Positive.Sharp,
    ``SelbergRigidity.Positive.represents_iff,
    ``SelbergRigidity.Positive.nonzero_iff,
    ``SelbergRigidity.Positive.core_iff,
    ``SelbergRigidity.Positive.ramanujan_iff,
    ``SelbergRigidity.Positive.euler_iff,
    ``SelbergRigidity.Positive.mem_selberg_iff,
    ``SelbergRigidity.Positive.mem_extended_iff,
    ``SelbergRigidity.Positive.selberg_congr,
    ``SelbergRigidity.Positive.extended_congr,
    ``SelbergRigidity.Positive.update_zero,
    ``SelbergRigidity.Positive.samePositive,
    ``SelbergRigidity.Positive.quotientEquiv,
    ``SelbergRigidity.Positive.selbergQuotient,
    ``SelbergRigidity.Positive.extendedQuotient,
    ``SelbergRigidity.Positive.splitEquiv,
    ``SelbergRigidity.Positive.selbergSplit,
    ``SelbergRigidity.Positive.extendedSplit,
    ``SelbergRigidity.Positive.normalizedEquiv,
    ``SelbergRigidity.Positive.represents_injective,
    ``SelbergRigidity.Positive.constantSeq,
    ``SelbergRigidity.Positive.trivialData,
    ``SelbergRigidity.Positive.constant_core,
    ``SelbergRigidity.Positive.zero_mem_sharpAll,
    ``SelbergRigidity.Positive.sharpAll_eq,
    ``SelbergRigidity.Positive.mem_sharpAll_iff,
    ``SelbergRigidity.Positive.two_separates,
    ``SelbergRigidity.Positive.strict_inclusion,
    ``SelbergRigidity.Positive.action,
    ``SelbergRigidity.Positive.restrict_act,
    ``SelbergRigidity.Positive.act_extend,
    ``SelbergRigidity.Positive.Keeps,
    ``SelbergRigidity.Positive.CommonHalfPlane,
    ``SelbergRigidity.Positive.TestHalfPlane,
    ``SelbergRigidity.Positive.keeps_iff,
    ``SelbergRigidity.Positive.common_iff,
    ``SelbergRigidity.Positive.test_iff,
    ``SelbergRigidity.Positive.keeps_sharpAll_iff,
    ``SelbergRigidity.Positive.common_sharpAll_iff,
    ``SelbergRigidity.Positive.selberg_four,
    ``SelbergRigidity.Positive.extended_four,
    ``SelbergRigidity.Positive.extended_all_four,
    ``SelbergRigidity.Positive.stabilizer_of_keeps,
    ``SelbergRigidity.Positive.selberg_stabilizer,
    ``SelbergRigidity.Positive.extended_stabilizer,
    ``SelbergRigidity.Positive.extended_all_stabilizer]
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

#print axioms SelbergRigidity.Positive.mem_selberg_iff
#print axioms SelbergRigidity.Positive.mem_extended_iff
#print axioms SelbergRigidity.Positive.selbergQuotient
#print axioms SelbergRigidity.Positive.extendedQuotient
#print axioms SelbergRigidity.Positive.extended_all_four
#print axioms SelbergRigidity.Positive.selberg_stabilizer
#print axioms SelbergRigidity.Positive.extended_all_stabilizer
