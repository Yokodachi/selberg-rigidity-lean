import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Data.Real.CompleteField

/-! # Rigidity from vertical shifts
Companion to S. Julien (3 December 2026), with results from Sections 2–6.
No continuity hypothesis is imposed on the automorphism. -/
noncomputable section
open ComplexConjugate
namespace SelbergRigidity

abbrev Standard (f : ℂ →+* ℂ) := f = RingHom.id ℂ ∨ f = starRingEnd ℂ

private theorem eq_norm_add_sub_I {w : ℂ} (h : ‖w + Complex.I‖ = ‖w - Complex.I‖) :
    w.im = 0 := by
  have hn := congrArg (fun r : ℝ => r ^ 2) h
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im] at hn
  nlinarith

/-- Lemma 3.2. The quotient (x+i)/(x-i) detects whether the image of a real
number is equidistant from i and -i. This avoids assuming continuity of f. -/
theorem rigidity_of_unit_circle (f : ℂ →+* ℂ)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ = 1) : Standard f := by
  have hI : f Complex.I = Complex.I ∨ f Complex.I = -Complex.I :=
    eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [← map_pow, Complex.I_sq, map_neg, map_one])
  have him (x : ℝ) : (f (x : ℂ)).im = 0 := by
    have hn : (x : ℂ) - Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
    have hc : ‖(x : ℂ) + Complex.I‖ = ‖(x : ℂ) - Complex.I‖ := by
      have he : conj ((x : ℂ) + Complex.I) = (x : ℂ) - Complex.I := by simp [sub_eq_add_neg]
      rw [← he, Complex.norm_conj]
    have h := hu (((x : ℂ) + Complex.I) / ((x : ℂ) - Complex.I))
      (by rw [norm_div, hc, div_self (norm_ne_zero_iff.mpr hn)])
    rw [map_div₀, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr
      (fun he => hn (f.injective (he.trans (map_zero f).symm)))), map_add, map_sub] at h
    rcases hI with hi | hi
    · exact eq_norm_add_sub_I (hi ▸ h)
    · apply eq_norm_add_sub_I
      simpa [hi, sub_eq_add_neg] using h.symm
  let g : ℝ →+* ℝ :=
    { toFun := fun x => (f (x : ℂ)).re
      map_one' := by simp
      map_zero' := by simp
      map_add' := by intros; simp
      map_mul' := by intros; simp [Complex.mul_re, him] }
  have hg : g = RingHom.id ℝ := Subsingleton.elim _ _
  have hx (x : ℝ) : f (x : ℂ) = (x : ℂ) :=
    Complex.ext (RingHom.congr_fun hg x) (him x)
  let a : ℂ →ₐ[ℝ] ℂ := { f with commutes' := hx }
  rcases Complex.real_algHom_eq_id_or_conj a with h | h
  · exact Or.inl (congrArg AlgHom.toRingHom h)
  · exact Or.inr (congrArg AlgHom.toRingHom h)

/-- A single finite bound on the entire image of the circle forces unit norm.
Powering a unit yields the upper inequality; applying it to its inverse yields the lower. -/
theorem rigidity_of_bounded_circle (f : ℂ →+* ℂ) (B : ℝ)
    (bound : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ B) : Standard f := by
  have leOne (z : ℂ) (hz : ‖z‖ = 1) : ‖f z‖ ≤ 1 := by
    by_contra! h
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B h
    have hz' : ‖z ^ k‖ = 1 := by simp [norm_pow, hz]
    have := bound (z ^ k) hz'
    rw [map_pow, norm_pow] at this
    exact (not_lt_of_ge this) hk
  apply rigidity_of_unit_circle f
  intro z hz
  have h := leOne z⁻¹ (by simp [hz])
  rw [map_inv₀, norm_inv] at h
  have hp : 0 < ‖f z‖ := norm_pos_iff.mpr <| fun he =>
    (by simp [f.injective (he.trans (map_zero f).symm)] at hz)
  exact le_antisymm (leOne z hz) ((inv_le_one₀ hp).mp h)

abbrev Coeff := ℕ → ℂ
def act (f : ℂ →+* ℂ) (a : Coeff) : Coeff := fun n => f (a n)

/-- Coefficients of L(s+i t,χ), including an irrelevant zeroth term. -/
def shift {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : Coeff :=
  fun n => χ (n : ZMod q) * Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)

private theorem shift_prime_pow {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (p k : ℕ) : shift χ t (p ^ k) = (shift χ t p) ^ k := by
  simp only [shift, Nat.cast_pow, map_pow, Real.log_pow, mul_pow]
  congr 1
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Prime-power subseries of the actual mathlib L-series. -/
theorem geometric_of_abs {p : ℕ} (hp : 1 < p) {a : Coeff} {v : ℂ} {s : ℝ}
    (hcoeff : ∀ k : ℕ, a (p ^ k) = v ^ k) (h : LSeriesSummable a (s : ℂ)) :
    ‖v‖ < (p : ℝ) ^ s := by
  have hn := (summable_norm_iff.mpr h : Summable (fun n => ‖LSeries.term a (s : ℂ) n‖))
  have hs := hn.comp_injective (Nat.pow_right_injective hp)
  have he (k : ℕ) : ‖LSeries.term a (s : ℂ) (p ^ k)‖ = (‖v‖ / (p : ℝ) ^ s) ^ k := by
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hp)
    rw [LSeries.norm_term_eq, if_neg (pow_ne_zero _ (by omega)), hcoeff, norm_pow,
      Complex.ofReal_re, Nat.cast_pow, ← Real.rpow_natCast_mul hp0.le, mul_comm (k : ℝ) s,
      Real.rpow_mul_natCast hp0.le, div_pow]
  have hg : Summable (fun k : ℕ => (‖v‖ / (p : ℝ) ^ s) ^ k) := hs.congr he
  have hlt := summable_geometric_iff_norm_lt_one.mp hg
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hp)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_one (Real.rpow_pos_of_pos hp0 s)] at hlt
  exact hlt

/-- The difficult implication (d) → (a) of Theorem 3.1, with a stronger
hypothesis economy: absolute convergence at one common real abscissa suffices. -/
theorem rigidity_of_shifts {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : 1 < p) (hunit : IsUnit (p : ZMod q))
    (f : ℂ →+* ℂ) (s : ℝ)
    (h : ∀ t : ℝ, LSeriesSummable (act f (shift χ t)) (s : ℂ)) : Standard f := by
  apply rigidity_of_bounded_circle f ((p : ℝ) ^ s)
  intro z hz
  obtain ⟨u, hu⟩ := Complex.norm_eq_one_iff z |>.mp hz
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hlog := ne_of_gt (Real.log_pos hp')
  let t := -u / Real.log (p : ℝ)
  have ht : -t * Real.log (p : ℝ) = u := by dsimp [t]; field_simp
  have hx := geometric_of_abs hp (a := act f (shift χ t)) (v := f (shift χ t p))
    (fun k => by simp [act, shift_prime_pow]) (h t)
  obtain ⟨w, hw⟩ := hunit
  have hc : ‖f (χ (p : ZMod q))‖ = 1 := by
    rw [← hw]
    exact DirichletCharacter.unit_norm_eq_one (χ.ringHomComp f) w
  simpa only [shift, ht, hu, map_mul, norm_mul, hc, one_mul] using hx.le

/-- Data used from a class of coefficient sequences: absolute convergence
in Re(s)>1, stability under conjugation, and a single family of vertical shifts.
These are explicit hypotheses when applying this theorem to the Selberg class. -/
structure ShiftFamily (S : Set Coeff) where
  conjugate : ∀ a ∈ S, act (starRingEnd ℂ) a ∈ S
  converges : ∀ a ∈ S, ∀ s : ℂ, 1 < s.re → LSeriesSummable a s
  witness : ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (p : ℕ),
    χ.IsPrimitive ∧ χ ≠ 1 ∧ p.Prime ∧ IsUnit (p : ZMod q) ∧ ∀ t : ℝ, shift χ t ∈ S

def Preserves (f : ℂ →+* ℂ) (S : Set Coeff) := ∀ a ∈ S, act f a ∈ S
def UniformHalfPlane (f : ℂ →+* ℂ) (S : Set Coeff) :=
  ∃ A : ℝ, ∀ a ∈ S, ∀ s : ℂ, A < s.re → LSeriesSummable (act f a) s
def ShiftHalfPlane (f : ℂ →+* ℂ) :=
  ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (p : ℕ) (A : ℝ),
    χ.IsPrimitive ∧ χ ≠ 1 ∧ p.Prime ∧ IsUnit (p : ZMod q) ∧
    ∀ (t : ℝ) (s : ℂ), A < s.re → LSeriesSummable (act f (shift χ t)) s

theorem standard_preserves {S : Set Coeff} (hs : ShiftFamily S) {f : ℂ →+* ℂ}
    (h : Standard f) : Preserves f S := by
  rcases h with rfl | rfl
  · exact fun a ha => ha
  · exact hs.conjugate

theorem preserves_uniform {S : Set Coeff} (hs : ShiftFamily S) {f : ℂ →+* ℂ}
    (h : Preserves f S) : UniformHalfPlane f S :=
  ⟨1, fun a ha => hs.converges _ (h a ha)⟩

theorem uniform_shift {S : Set Coeff} (hs : ShiftFamily S) {f : ℂ →+* ℂ}
    (h : UniformHalfPlane f S) : ShiftHalfPlane f := by
  obtain ⟨q, hq, χ, p, hpr, hne, hp, hu, hmem⟩ := hs.witness
  obtain ⟨A, hA⟩ := h
  exact ⟨q, hq, χ, p, A, hpr, hne, hp, hu, fun t => hA _ (hmem t)⟩

theorem shift_standard {f : ℂ →+* ℂ} (h : ShiftHalfPlane f) : Standard f := by
  obtain ⟨q, hq, χ, p, A, _, _, hp, hu, ht⟩ := h
  letI : NeZero q := hq
  exact rigidity_of_shifts χ hp.one_lt hu f (A+1)
    (fun t => ht t ((A+1 : ℝ) : ℂ) (by simp))

/-- The four equivalent predicates of Theorem 3.1, for any class with the
three independently stated analytic inputs above. -/
theorem four_conditions {S : Set Coeff} (hs : ShiftFamily S) (f : ℂ →+* ℂ) :
    (Standard f ↔ Preserves f S) ∧ (Preserves f S ↔ UniformHalfPlane f S) ∧
    (UniformHalfPlane f S ↔ ShiftHalfPlane f) := by
  have ab := @standard_preserves S hs f
  have bc := @preserves_uniform S hs f
  have cd := @uniform_shift S hs f
  have da := @shift_standard f
  exact ⟨⟨ab, da ∘ cd ∘ bc⟩, ⟨bc, ab ∘ da ∘ cd⟩, ⟨cd, bc ∘ ab ∘ da⟩⟩

/-- Corollary 3.3, the stabilising set of complex field automorphisms. -/
theorem stabilizer {S : Set Coeff} (hs : ShiftFamily S) (σ : ℂ ≃+* ℂ) :
    (act σ.toRingHom '' S = S) ↔ Standard σ.toRingHom := by
  constructor
  · intro h
    apply (four_conditions hs σ.toRingHom).1.mpr
    intro a ha
    rw [← h]
    exact ⟨a, ha, rfl⟩
  · intro h
    rcases h with hid | hc
    · rw [hid]
      exact Set.image_id S
    · rw [hc]
      apply Set.Subset.antisymm
      · rintro _ ⟨a, ha, rfl⟩; exact hs.conjugate a ha
      · intro a ha
        exact ⟨_, hs.conjugate a ha, by ext n; simp [act]⟩

/-- Equality of conductors in Proposition 4.1 via equality of the unit kernels. -/
theorem conductor_comp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ : ℂ ≃+* ℂ) :
    DirichletCharacter.conductor (χ.ringHomComp σ.toRingHom) = χ.conductor := by
  apply congrArg sInf
  ext d
  change DirichletCharacter.FactorsThrough _ d ↔ DirichletCharacter.FactorsThrough _ d
  by_cases hd : d ∣ q
  · rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd,
        DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
    have eqker : (χ.ringHomComp σ.toRingHom).toUnitHom.ker = χ.toUnitHom.ker := by
      ext w
      simp only [MonoidHom.mem_ker, Units.ext_iff]
      change σ (χ w) = 1 ↔ χ w = 1
      rw [← map_one σ, σ.injective.eq_iff, map_one]
    rw [eqker]
  · exact ⟨fun h => (hd h.dvd).elim, fun h => (hd h.dvd).elim⟩

theorem primitive_comp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ : ℂ ≃+* ℂ) :
    DirichletCharacter.IsPrimitive (χ.ringHomComp σ.toRingHom) ↔ χ.IsPrimitive := by
  unfold DirichletCharacter.IsPrimitive
  rw [conductor_comp]

/-- Proposition 5.1, the sign attached to the positive square root of n. -/
def rootSign (f : ℂ →+* ℂ) (n : ℕ) : ℂ :=
  f ((Real.sqrt n : ℝ) : ℂ) / ((Real.sqrt n : ℝ) : ℂ)

theorem rootSign_cases (f : ℂ →+* ℂ) {n : ℕ} (hn : 0 < n) :
    rootSign f n = 1 ∨ rootSign f n = -1 := by
  let r : ℂ := (Real.sqrt n : ℝ)
  have hr : r ≠ 0 := by dsimp [r]; exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  have hs : r ^ 2 = (n : ℂ) := by
    dsimp [r]; exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have he := eq_or_eq_neg_of_sq_eq_sq (f r) r (by rw [← map_pow, hs, map_natCast])
  change f r / r = 1 ∨ f r / r = -1
  rcases he with h | h <;> simp [h, hr]

theorem rootSign_mul (f : ℂ →+* ℂ) (m n : ℕ) :
    rootSign f (m*n) = rootSign f m * rootSign f n := by
  simp [rootSign, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), mul_div_mul_comm]

/-- Odd weight 2j+1 uses the integral normalisation n^j. -/
theorem odd_normalization (f : ℂ →+* ℂ) (a : ℂ) (n j : ℕ) :
    f (a / (n : ℂ)^j) = f a / (n : ℂ)^j := by simp

/-- Even weight 2j+2 uses n^j √n. The ratio of conjugate normalisations is the sign. -/
theorem even_normalization (f : ℂ →+* ℂ) (a : ℂ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    f (a / ((n : ℂ)^j * (Real.sqrt n : ℝ))) =
      rootSign f n * (f a / ((n : ℂ)^j * (Real.sqrt n : ℝ))) := by
  let r : ℂ := (Real.sqrt n : ℝ)
  have hr : r ≠ 0 := by dsimp [r]; exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  have hf : f r ≠ 0 := fun h => hr (f.injective (h.trans (map_zero f).symm))
  have hs : r ^ 2 = (n : ℂ) := by
    dsimp [r]; exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hsq : f r ^ 2 = r ^ 2 := by rw [← map_pow, hs, map_natCast]
  change f (a / ((n : ℂ)^j * r)) = (f r / r) * (f a / ((n : ℂ)^j * r))
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [map_div₀, map_mul, map_pow, map_natCast]
  field_simp
  linear_combination -(f a) * (n : ℂ)^j * hsq

/-- The non-transformed shifts satisfy the analytic convergence input on Re(s)>1. -/
theorem shift_converges {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (shift χ t) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ hs
  intro n _
  simpa only [shift, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] using χ.norm_le_one n

/-- Product of Dirichlet series, coefficient by coefficient (n>0). -/
def convolution (a b : Coeff) : Coeff :=
  fun n => ∑ d ∈ n.divisorsAntidiagonal, a d.1 * b d.2

theorem act_convolution (f : ℂ →+* ℂ) (a b : Coeff) :
    act f (convolution a b) = convolution (act f a) (act f b) := by
  funext n
  simp [act, convolution, map_sum]

/-- Formal products of primitive Dirichlet series. The series unit is represented
by its coefficients (including the conventional coefficient 0 at n=0). -/
inductive CharacterProducts : Coeff → Prop
  | one : CharacterProducts (fun n => if n = 1 then 1 else 0)
  | character {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h : χ.IsPrimitive) :
      CharacterProducts (fun n => if n = 0 then 0 else χ (n : ZMod q))
  | product {a b : Coeff} : CharacterProducts a → CharacterProducts b →
      CharacterProducts (convolution a b)

/-- Proposition 4.1, stability of the full multiplicative monoid. -/
theorem preserves_character_products (σ : ℂ ≃+* ℂ) {a : Coeff} (ha : CharacterProducts a) :
    CharacterProducts (act σ.toRingHom a) := by
  induction ha with
  | one =>
    convert CharacterProducts.one using 1
    funext n; by_cases h : n = 1 <;> simp [act, h]
  | character χ h =>
    convert CharacterProducts.character (χ.ringHomComp σ.toRingHom) ((primitive_comp χ σ).mpr h) using 1
    funext n; by_cases hn : n = 0 <;> simp [act, hn, MulChar.ringHomComp]
  | product _ _ ia ib =>
    rw [act_convolution]
    exact .product ia ib

/-- Corollary 4.2 needs only the indicated subfamily in a half-plane of absolute convergence. -/
theorem rigidity_of_maps_into {S : Set Coeff} {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime) (hu : IsUnit (p : ZMod q))
    (f : ℂ →+* ℂ) (s : ℝ) (conv : ∀ a ∈ S, LSeriesSummable a (s : ℂ))
    (maps : ∀ t : ℝ, act f (shift χ t) ∈ S) : Standard f :=
  rigidity_of_shifts χ hp.one_lt hu f s (fun t => conv _ (maps t))

/-- Section 6.1: tensoring unramified parameter lists multiplies the local power sums. -/
theorem satake_tensor {α β : Type*} (u : Finset α) (v : Finset β)
    (a : α → ℂ) (b : β → ℂ) (k : ℕ) :
    (∑ i ∈ u, ∑ j ∈ v, (a i * b j) ^ k) = (∑ i ∈ u, a i ^ k) * (∑ j ∈ v, b j ^ k) := by
  simp only [mul_pow, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- For a fixed character and one non-ramified base p>1, the common-half-plane
test itself is equivalent to being standard, independently of any Selberg axioms. -/
theorem fixed_character_test {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : 1 < p) (hu : IsUnit (p : ZMod q)) (f : ℂ →+* ℂ) :
    Standard f ↔ ∃ A : ℝ, ∀ (t : ℝ) (s : ℂ), A < s.re →
        LSeriesSummable (act f (shift χ t)) s := by
  constructor
  · intro h
    refine ⟨1, fun t s hs => ?_⟩
    apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ hs
    intro n _
    have bound : ‖shift χ t n‖ ≤ 1 := by
      simpa only [shift, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] using χ.norm_le_one n
    rcases h with rfl | rfl
    · exact bound
    · change ‖conj (shift χ t n)‖ ≤ 1
      rwa [Complex.norm_conj]
  · rintro ⟨A, h⟩
    exact rigidity_of_shifts χ hp hu f (A+1) (fun t => h t _ (by simp))

/-- The factorisation step of Proposition 4.1: equality on roots of unity
already implies equality of the two actions on the entire character monoid. -/
theorem agrees_on_character_products (f g : ℂ →+* ℂ)
    (roots : ∀ z : ℂ, (∃ k : ℕ, 0 < k ∧ z^k = 1) → f z = g z)
    {a : Coeff} (ha : CharacterProducts a) : act f a = act g a := by
  induction ha with
  | one => funext n; by_cases h : n = 1 <;> simp [act, h]
  | @character q _ χ _ =>
    funext n
    by_cases hn : n = 0
    · simp [hn, act]
    simp only [act, if_neg hn]
    by_cases h : IsUnit (n : ZMod q)
    · obtain ⟨u, hu⟩ := h
      rw [← hu]
      apply roots
      refine ⟨Nat.card (ZMod q)ˣ, Nat.card_pos, ?_⟩
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one]
    · simp [χ.map_nonunit h]
  | product _ _ ia ib => rw [act_convolution, act_convolution, ia, ib]

/-- Every sign pattern of character type is coded by a finite word on residues
and a finite set of exceptional primes. True denotes a negative sign. -/
abbrev Pattern := Nat.Primes → Bool
abbrev PatternCode := Σ q : ℕ, (Fin (q+1) → Bool) × Finset Nat.Primes

def decodePattern (x : PatternCode) (p : Nat.Primes) : Bool :=
  let b := x.2.1 ⟨(p : ℕ) % (x.1+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  if p ∈ x.2.2 then !b else b

def CharacterType (a : Pattern) : Prop :=
  ∃ (q : ℕ) (χ : DirichletCharacter ℂ (q+1)) (exceptions : Finset Nat.Primes),
    ∀ p : Nat.Primes, p ∉ exceptions →
      χ ((p : ℕ) : ZMod (q+1)) = if a p then (-1 : ℂ) else 1

theorem countable_character_type : {a : Pattern | CharacterType a}.Countable := by
  classical
  apply (Set.countable_range decodePattern).mono
  rintro a ⟨q, χ, E, h⟩
  let word : Fin (q+1) → Bool := fun i => decide (χ ((i : ℕ) : ZMod (q+1)) = -1)
  let base (p : Nat.Primes) := word ⟨(p : ℕ) % (q+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hb (p : Nat.Primes) : base p = decide (χ ((p : ℕ) : ZMod (q+1)) = -1) := by
    simp [base, word]
  refine ⟨⟨q, word, E.filter (fun p => a p ≠ base p)⟩, ?_⟩
  funext p
  change (if p ∈ E.filter (fun j => a j ≠ base j) then !(base p) else base p) = a p
  by_cases he : p ∈ E
  · simp only [Finset.mem_filter, he, true_and]
    cases ha : a p <;> cases hf : base p <;> simp
  · simp only [Finset.mem_filter, he, false_and, if_false, hb, h p he]
    cases a p <;> norm_num

/-- Cantor's diagonal on the infinitely many primes. -/
theorem uncountable_patterns : Uncountable Pattern := by
  classical
  apply uncountable_iff_forall_not_surjective.mpr
  intro f hf
  let e := Infinite.natEmbedding Nat.Primes
  let d : Pattern := fun p => !(f (Function.invFun e p) p)
  obtain ⟨n, hn⟩ := hf d
  have he := Function.leftInverse_invFun e.injective n
  have h := congrFun hn (e n)
  change f n (e n) = !(f (Function.invFun e (e n)) (e n)) at h
  rw [he] at h
  cases hval : f n (e n) <;> simp [hval] at h

theorem uncountably_many_noncharacter_patterns :
    ¬ {a : Pattern | ¬ CharacterType a}.Countable := by
  intro h
  haveI := uncountable_patterns
  apply Set.not_countable_univ (α := Pattern)
  apply (countable_character_type.union h).mono
  intro a _
  exact Classical.em (CharacterType a)

/-- Realise a prescribed root at a generator of a suitable prime modulus. -/
theorem primitive_character_with_value {z : ℂ} (hz : z ≠ 1) {k : ℕ} (hk : 0 < k)
    (hpow : z^k = 1) {p : ℕ} (hp : p.Prime) (hmod : Nat.ModEq k p 1) :
    ∃ χ : DirichletCharacter ℂ p, χ.IsPrimitive ∧ χ ≠ 1 ∧ ∃ u : (ZMod p)ˣ, χ u = z := by
  classical
  have hz0 : z ≠ 0 := by intro h; simp [h, hk.ne'] at hpow
  let v : ℂˣ := Units.mk0 _ hz0
  have hv : orderOf v ∣ k := orderOf_dvd_of_pow_eq_one (by
    apply Units.ext
    change z^k = 1
    exact hpow)
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hd : orderOf v ∣ orderOf u := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
    exact hv.trans ((Nat.modEq_iff_dvd' hp.one_le).mp hmod.symm)
  let χ : DirichletCharacter ℂ p := MulChar.ofUnitHom (monoidHomOfForallMemZpowers hu hd)
  have hχ : χ (u : ZMod p) = z := by
    dsimp only [χ]
    rw [MulChar.ofUnitHom_coe, monoidHomOfForallMemZpowers_apply_gen]
    rfl
  have hne : χ ≠ 1 := by
    intro he
    apply hz
    rw [← hχ, he]
    exact MulChar.one_apply_coe u
  have hprim : χ.IsPrimitive := by
    rcases (Nat.dvd_prime hp).mp (DirichletCharacter.conductor_dvd_level χ) with h | h
    · exact (hne ((DirichletCharacter.eq_one_iff_conductor_eq_one hp.ne_zero).mpr h)).elim
    · exact h
  exact ⟨χ, hprim, hne, u, hχ⟩

/-- Every nontrivial root occurs in the coefficient monoid of Proposition 4.1. -/
theorem realizes_root {z : ℂ} (hz : z ≠ 1) {k : ℕ} (hk : 0 < k) (hpow : z^k = 1) :
    ∃ (a : Coeff) (n : ℕ), CharacterProducts a ∧ a n = z := by
  obtain ⟨p, hp, _, hmod⟩ := Nat.exists_prime_gt_modEq_one 1 hk.ne'
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨χ, hprim, _, u, hχ⟩ := primitive_character_with_value hz hk hpow hp hmod
  let n := (u : ZMod p).val + p
  have hn : n ≠ 0 := by dsimp [n]; omega
  refine ⟨_, n, CharacterProducts.character χ hprim, ?_⟩
  simp only [if_neg hn]
  simpa [n] using hχ

/-- Faithfulness on the cyclotomic coefficients, both directions. -/
theorem character_products_iff_roots (f g : ℂ →+* ℂ) :
    (∀ a, CharacterProducts a → act f a = act g a) ↔
      ∀ z : ℂ, (∃ k : ℕ, 0 < k ∧ z^k = 1) → f z = g z := by
  constructor
  · intro h z hroot
    by_cases hz : z = 1
    · simp [hz]
    obtain ⟨k, hk, hpow⟩ := hroot
    obtain ⟨a, n, ha, han⟩ := realizes_root hz hk hpow
    simpa [act,han] using congrFun (h a ha) n
  · exact fun h a => agrees_on_character_products f g h

-- BEGIN FLARE WITNESS
abbrev testModulus : ℕ := 3
abbrev testPrime : ℕ := 2
theorem small_witness : Nat.Prime testModulus ∧ Nat.ModEq 2 testModulus 1 ∧
    Nat.Prime testPrime ∧ Nat.Coprime testPrime testModulus := by decide

/-- Independent global optimality check, without the upper limit used in the search. -/
theorem small_witness_minimal {q p : ℕ} (hq : q.Prime) (hm : Nat.ModEq 2 q 1) (hp : p.Prime) :
    testModulus * testPrime ≤ q*p := by
  have hq2 := hq.two_le
  have hq3 : 3 ≤ q := by
    change q % 2 = 1 % 2 at hm
    omega
  exact Nat.mul_le_mul hq3 hp.two_le
-- END FLARE WITNESS

/-- The actual existential condition (d) is equivalent to (a), without a class parameter.
The forward implication uses the explicit FLARE-selected modulus and testing prime. -/
theorem standard_iff_shift_halfPlane (f : ℂ →+* ℂ) : Standard f ↔ ShiftHalfPlane f := by
  constructor
  · intro h
    obtain ⟨hq, hm, hp, hu⟩ := small_witness
    letI : NeZero testModulus := ⟨hq.ne_zero⟩
    obtain ⟨χ, hprim, hn, _⟩ := primitive_character_with_value (z := (-1 : ℂ))
      (by norm_num) (k := 2) (by decide) (by norm_num) hq hm
    have hu' := (ZMod.isUnit_iff_coprime testPrime testModulus).mpr hu
    obtain ⟨A, hA⟩ := (fixed_character_test χ hp.one_lt hu' f).mp h
    exact ⟨testModulus, inferInstance, χ, testPrime, A, hprim, hn, hp, hu', hA⟩
  · exact shift_standard

end SelbergRigidity
