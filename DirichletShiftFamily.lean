import SelbergRigidity

/-! # A concrete, minimal family of shifted Dirichlet coefficients

The family is the conjugation closure of the vertical shifts of one character.
It is minimal by inclusion, not a purported definition of the Selberg class.
-/
noncomputable section
open ComplexConjugate
namespace SelbergRigidity

@[simp] theorem act_conjugate_twice (a : Coeff) :
    act (starRingEnd ℂ) (act (starRingEnd ℂ) a) = a := by
  ext n
  simp [act]

theorem conjugate_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    act (starRingEnd ℂ) (shift χ t) = shift (χ.ringHomComp (starRingEnd ℂ)) (-t) := by
  ext n
  simp only [act, shift, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, MulChar.ringHomComp_apply]
  congr 2
  push_cast
  ring

def minimalShifts {q : ℕ} (χ : DirichletCharacter ℂ q) : Set Coeff :=
  {a | ∃ t : ℝ, a = shift χ t ∨ a = act (starRingEnd ℂ) (shift χ t)}

theorem shift_mem_minimalShifts {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    shift χ t ∈ minimalShifts χ := ⟨t, Or.inl rfl⟩

theorem minimalShifts_conjugate {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ∀ a ∈ minimalShifts χ, act (starRingEnd ℂ) a ∈ minimalShifts χ := by
  rintro a ⟨t, rfl | rfl⟩
  · exact ⟨t, Or.inr rfl⟩
  · exact ⟨t, Or.inl (act_conjugate_twice _)⟩

theorem minimalShifts_least {q : ℕ} (χ : DirichletCharacter ℂ q) {S : Set Coeff}
    (hc : ∀ a ∈ S, act (starRingEnd ℂ) a ∈ S)
    (ht : ∀ t : ℝ, shift χ t ∈ S) : minimalShifts χ ⊆ S := by
  rintro a ⟨t, rfl | rfl⟩
  · exact ht t
  · exact hc _ (ht t)

theorem minimalShifts_converges {q : ℕ} (χ : DirichletCharacter ℂ q)
    {a : Coeff} (ha : a ∈ minimalShifts χ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable a s := by
  rcases ha with ⟨t, rfl | rfl⟩
  · exact shift_converges χ t hs
  · rw [conjugate_shift]
    exact shift_converges _ _ hs

def minimalShifts_family {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hne : χ ≠ 1) {p : ℕ} (hp : p.Prime)
    (hu : IsUnit (p : ZMod q)) : ShiftFamily (minimalShifts χ) where
  conjugate := minimalShifts_conjugate χ
  converges := fun _ ha _ hs => minimalShifts_converges χ ha hs
  witness := ⟨q, inferInstance, χ, p, hprim, hne, hp, hu, shift_mem_minimalShifts χ⟩

/-- A primitive nonprincipal character of the fixed modulus 3 exists. -/
theorem testCharacter_exists : ∃ χ : DirichletCharacter ℂ 3, χ.IsPrimitive ∧ χ ≠ 1 := by
  obtain ⟨χ, hp, hn, _⟩ := primitive_character_with_value (z := (-1 : ℂ))
    (by norm_num) (k := 2) (by decide) (by norm_num) small_witness.1 small_witness.2.1
  exact ⟨χ, hp, hn⟩

def testCharacter : DirichletCharacter ℂ 3 := Classical.choose testCharacter_exists

theorem testCharacter_primitive : testCharacter.IsPrimitive :=
  (Classical.choose_spec testCharacter_exists).1

theorem testCharacter_nonprincipal : testCharacter ≠ 1 :=
  (Classical.choose_spec testCharacter_exists).2

/-- A fully instantiated `ShiftFamily`, with no unproved analytic input. -/
def dirichletShiftFamily : ShiftFamily (minimalShifts testCharacter) :=
  minimalShifts_family testCharacter testCharacter_primitive testCharacter_nonprincipal
    (p := 2) (by decide) ((ZMod.isUnit_iff_coprime 2 3).mpr (by decide))

theorem dirichlet_four_conditions (f : ℂ →+* ℂ) :
    (Standard f ↔ Preserves f (minimalShifts testCharacter)) ∧
    (Preserves f (minimalShifts testCharacter) ↔ UniformHalfPlane f (minimalShifts testCharacter)) ∧
    (UniformHalfPlane f (minimalShifts testCharacter) ↔ ShiftHalfPlane f) :=
  four_conditions dirichletShiftFamily f

theorem dirichlet_stabilizer (σ : ℂ ≃+* ℂ) :
    act σ.toRingHom '' minimalShifts testCharacter = minimalShifts testCharacter ↔
      Standard σ.toRingHom := stabilizer dirichletShiftFamily σ

/-- Transfer to a larger class requires only its own conjugation/convergence
and inclusion of this explicit test family; no closure under all shifts is required. -/
def shiftFamily_of_testCharacter {S : Set Coeff}
    (hc : ∀ a ∈ S, act (starRingEnd ℂ) a ∈ S)
    (ha : ∀ a ∈ S, ∀ s : ℂ, 1 < s.re → LSeriesSummable a s)
    (ht : ∀ t : ℝ, shift testCharacter t ∈ S) : ShiftFamily S where
  conjugate := hc
  converges := ha
  witness := ⟨3, inferInstance, testCharacter, 2, testCharacter_primitive,
    testCharacter_nonprincipal, by decide,
    (ZMod.isUnit_iff_coprime 2 3).mpr (by decide), ht⟩

end SelbergRigidity
