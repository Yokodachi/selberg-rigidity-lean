import DirichletGrowth
import DirichletSelbergEuler

/-! # Unconditional coefficientwise rigidity

The statements in this file refer to the unchanged definitions in SelbergClass.
The only parameter of each rigidity theorem is the endomorphism or automorphism.
-/

noncomputable section
namespace SelbergRigidity

theorem testCharacter_eulerProduct (t : ℝ) :
    SelbergEulerProduct (shift testCharacter t) (shiftedLFunction testCharacter t) :=
  dirichlet_shift_euler testCharacter t

/-- All vertical shifts of the single test character belong to the classical class. -/
theorem testCharacter_mem_selberg (t : ℝ) : shift testCharacter t ∈ SelbergClass :=
  dirichlet_shift_mem_selberg_of testCharacter testCharacter_nonprincipal t
    testCharacter_finiteOrder (testCharacter_functionalEquation t) (testCharacter_eulerProduct t)

theorem testCharacter_mem_extended (t : ℝ) : shift testCharacter t ∈ ExtendedSelbergClass :=
  selberg_subset_extended (testCharacter_mem_selberg t)

def classicalFamily : ShiftFamily SelbergClass :=
  selbergShiftFamily testCharacter_mem_selberg

def extendedFamily : ShiftFamily ExtendedSelbergClass :=
  extendedSelbergShiftFamily testCharacter_mem_extended

/-- The four equivalent conditions for the classical Selberg class. -/
theorem selberg_four_conditions (f : ℂ →+* ℂ) :
    (Standard f ↔ Preserves f SelbergClass) ∧
    (Preserves f SelbergClass ↔ UniformHalfPlane f SelbergClass) ∧
    (UniformHalfPlane f SelbergClass ↔ ShiftHalfPlane f) :=
  selberg_four_conditions_of_dirichlet testCharacter_finiteOrder
    testCharacter_functionalEquation testCharacter_eulerProduct f

/-- The corresponding proof for the extended class does not use the Euler axiom. -/
theorem extendedSelberg_four_conditions (f : ℂ →+* ℂ) :
    (Standard f ↔ Preserves f ExtendedSelbergClass) ∧
    (Preserves f ExtendedSelbergClass ↔ UniformHalfPlane f ExtendedSelbergClass) ∧
    (UniformHalfPlane f ExtendedSelbergClass ↔ ShiftHalfPlane f) :=
  extendedSelberg_four_conditions_of_dirichlet testCharacter_finiteOrder
    testCharacter_functionalEquation f

/-- The two stabilizer statements with no membership premise. -/
theorem selberg_stabilizer_unconditional (σ : ℂ ≃+* ℂ) :
    act σ.toRingHom '' SelbergClass = SelbergClass ↔ Standard σ.toRingHom :=
  stabilizer classicalFamily σ

theorem extendedSelberg_stabilizer (σ : ℂ ≃+* ℂ) :
    act σ.toRingHom '' ExtendedSelbergClass = ExtendedSelbergClass ↔ Standard σ.toRingHom :=
  stabilizer extendedFamily σ

end SelbergRigidity
