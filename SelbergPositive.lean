import SelbergPositiveEuler

/-! # Selberg classes indexed by the strictly positive integers

The positive definitions below use genuine series on ℕ+, the completed equation
on the open strip and an exponential Euler identity on some right half-plane.
The comparison proves the normalization at 1 and the full convergence domain
of the logarithmic series. It keeps the same finite-order convention.

The extended class is treated both with and without the zero series.
The distinction is independent of the unused coefficient at index zero.
-/

noncomputable section
open ComplexConjugate Filter Topology
namespace SelbergRigidity.Positive

abbrev Seq := ℕ+ → ℂ

def restrict (a : Coeff) : Seq := fun n => a n.val

def extend (c : ℂ) (u : Seq) : Coeff :=
  fun n => if h : 0 < n then u ⟨n, h⟩ else c

@[simp] theorem extend_zero (c : ℂ) (u : Seq) : extend c u 0 = c := by simp [extend]

@[simp] theorem restrict_extend (c : ℂ) (u : Seq) : restrict (extend c u) = u := by
  funext n
  simp [restrict, extend, n.pos]
  rfl

theorem restrict_eq_iff {a b : Coeff} :
    restrict a = restrict b ↔ ∀ n : ℕ, n ≠ 0 → a n = b n :=
  ⟨fun h n hn => congrFun h ⟨n, Nat.pos_of_ne_zero hn⟩,
   fun h => funext fun n => h n.val n.ne_zero⟩

theorem extend_restrict (a : Coeff) : extend (a 0) (restrict a) = a := by
  funext n
  rcases n.eq_zero_or_pos with rfl | hn
  · exact extend_zero _ _
  · simp [extend, hn, restrict]

def term (u : Seq) (s : ℂ) (n : ℕ+) : ℂ := u n / (n.val : ℂ) ^ s

private theorem reindex (a : Coeff) (s : ℂ) :
    term (restrict a) s = LSeries.term a s ∘ PNat.val := by
  funext n
  exact (LSeries.term_of_ne_zero n.ne_zero a s).symm

private theorem off_range (a : Coeff) (s : ℂ) (n : ℕ) (hn : n ∉ Set.range PNat.val) :
    LSeries.term a s n = 0 := by
  rcases n.eq_zero_or_pos with rfl | hp
  · rfl
  · exact (hn ⟨⟨n, hp⟩, rfl⟩).elim

theorem hasSum_iff (a : Coeff) (s z : ℂ) :
    HasSum (term (restrict a) s) z ↔ LSeriesHasSum a s z := by
  rw [reindex]
  exact PNat.coe_injective.hasSum_iff (off_range a s)

theorem absConv_iff (a : Coeff) (s : ℂ) :
    Summable (fun n => ‖term (restrict a) s n‖) ↔ LSeriesSummable a s := by
  rw [summable_norm_iff, reindex]
  exact PNat.coe_injective.summable_iff (off_range a s)

theorem series_eq (a : Coeff) (s : ℂ) :
    ∑' n, term (restrict a) s n = LSeries a s := by
  rw [reindex]
  exact PNat.coe_injective.tsum_eq (fun n hn => by_contra fun h => hn (off_range a s n h))

/-- The continued function may have an arbitrary value at its possible pole. -/
def Continuation (F : ℂ → ℂ) : Prop :=
  ∃ (m : ℕ) (G : ℂ → ℂ), Differentiable ℂ G ∧ FiniteOrder G ∧
    ∀ s : ℂ, s ≠ 1 → G s = (s - 1) ^ m * F s

/-- On the open strip both gamma factors are finite and nonzero. -/
def Completed (F : ℂ → ℂ) : Prop :=
  ∃ D : SelbergGammaData, ∀ s : ℂ, 0 < s.re → s.re < 1 →
    D.factor s * F s = D.omega * conj (D.factor (1 - conj s) * F (1 - conj s))

theorem factor_ne_zero (D : SelbergGammaData) {s : ℂ} (h : 0 < s.re) :
    D.factor s ≠ 0 := by
  refine mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
  apply Complex.Gamma_ne_zero_of_re_pos
  simpa using add_pos_of_pos_of_nonneg (mul_pos (D.lam_pos j) h) (D.mu_re j)

theorem inverseFactor_entire (D : SelbergGammaData) :
    Differentiable ℂ D.inverseFactor := by
  unfold SelbergGammaData.inverseFactor
  refine Differentiable.mul (by fun_prop) (Differentiable.finset_prod ?_)
  intro j _
  exact Complex.differentiable_one_div_Gamma.comp
    (show Differentiable ℂ (fun s : ℂ => (D.lam j : ℂ) * s + D.mu j) by fun_prop)

private theorem strip_points {s : ℂ} (h : 0 < s.re) (k : s.re < 1) :
    s ≠ 0 ∧ s ≠ 1 ∧ 0 < (1 - conj s).re := by
  exact ⟨fun e => by simp [e] at h, fun e => by simp [e] at k, by simpa using sub_pos.mpr k⟩

/-- Multiply by both pole-clearing powers before continuing the identity.
No values of Γ at its poles are used to cancel a factor. -/
theorem completed_iff {F : ℂ → ℂ} (hF : Continuation F) :
    Completed F ↔ SelbergFunctionalEquation F := by
  constructor
  · rintro ⟨D, h⟩
    obtain ⟨m, G, hG, _, he⟩ := hF
    let L := fun s : ℂ => G s * reflect D.inverseFactor (1 - s) * (-s) ^ m
    let R := fun s : ℂ => D.omega * reflect G (1 - s) * D.inverseFactor s * (s - 1) ^ m
    have hi := inverseFactor_entire D
    have hi' := reflect_differentiable hi
    have hg' := reflect_differentiable hG
    have hl : Differentiable ℂ L := by unfold L; fun_prop
    have hr : Differentiable ℂ R := by unfold R; fun_prop
    have eq (s : ℂ) (hs : s ≠ 0) (ht : s ≠ 1) :
        L s = R s ↔ F s * conj (D.inverseFactor (1 - conj s)) =
          D.omega * conj (F (1 - conj s)) * D.inverseFactor s := by
      have hw : 1 - conj s ≠ 1 := by simpa using hs
      have hn : (s - 1) ^ m * (-s) ^ m ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ht)) (pow_ne_zero _ (neg_ne_zero.mpr hs))
      simp only [L, R, reflect, map_sub, map_one, he s ht, he _ hw, map_mul, map_pow,
        Complex.conj_conj, sub_sub_cancel_left, map_neg]
      conv_rhs => rw [← mul_left_inj' hn]
      constructor <;> intro H <;> linear_combination H
    have hev : L =ᶠ[𝓝 (1/2 : ℂ)] R := by
      have ho : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 1} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)
      filter_upwards [ho.mem_nhds (show (1/2 : ℂ) ∈ _ by norm_num)] with z hz
      obtain ⟨hz₀, hz₁, hw⟩ := strip_points hz.1 hz.2
      exact (eq z hz₀ hz₁).mpr ((D.functionalEquation_iff F z (factor_ne_zero D hz.1)
        (factor_ne_zero D hw)).mpr (h z hz.1 hz.2))
    have hg := (Complex.analyticOnNhd_univ_iff_differentiable.mpr hl).eq_of_eventuallyEq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hr) hev
    exact ⟨D, fun s hs ht => (eq s hs ht).mp (congrFun hg s)⟩
  · rintro ⟨D, h⟩
    refine ⟨D, fun s hs ht => ?_⟩
    obtain ⟨h₀, h₁, hw⟩ := strip_points hs ht
    exact (D.functionalEquation_iff F s (factor_ne_zero D hs) (factor_ne_zero D hw)).mp
      (h s h₀ h₁)

/-! ## Positive-index axioms and comparison with the repository -/

/-- HasSum on ℕ+ is unconditional. For complex numbers this is equivalent to
absolute convergence together with equality to the prescribed value. -/
def Represents (u : Seq) (F : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → HasSum (term u s) (F s)

def Core (u : Seq) (F : ℂ → ℂ) : Prop :=
  Represents u F ∧ Continuation F ∧ Completed F

def Ramanujan (u : Seq) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ+, ‖u n‖ ≤ C * (n.val : ℝ) ^ ε

/-- S4 with a choice of analytic logarithm, avoiding principal-branch values.
No a(1) condition is built into this definition. -/
def Euler (F : ℂ → ℂ) : Prop :=
  ∃ (v : Seq) (θ C T : ℝ), θ < 1 / 2 ∧
    (∀ n : ℕ+, v n ≠ 0 → ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n.val = p ^ k) ∧
    (∀ n : ℕ+, ‖v n‖ ≤ C * (n.val : ℝ) ^ θ) ∧
    ∀ s : ℂ, T < s.re → ∃ z : ℂ, HasSum (term v s) z ∧ F s = Complex.exp z

def S : Set Seq := {u | ∃ F, Core u F ∧ Ramanujan u ∧ Euler F}
def SharpAll : Set Seq := {u | ∃ F, Core u F}
def Sharp : Set Seq := {u | u ≠ 0 ∧ u ∈ SharpAll}

theorem represents_iff (a : Coeff) (F : ℂ → ℂ) :
    Represents (restrict a) F ↔
      ConvergesRight a 1 ∧ ∀ s : ℂ, 1 < s.re → F s = LSeries a s := by
  simp only [Represents, hasSum_iff, LSeriesHasSum_iff, ConvergesRight]
  exact ⟨fun h => ⟨fun s hs => (h s hs).1, fun s hs => (h s hs).2.symm⟩,
    fun h s hs => ⟨h.1 s hs, (h.2 s hs).symm⟩⟩

theorem nonzero_iff (a : Coeff) :
    restrict a ≠ 0 ↔ ∃ n : ℕ, n ≠ 0 ∧ a n ≠ 0 := by
  constructor
  · intro h
    by_contra! h'
    exact h (funext fun n => h' n.val n.ne_zero)
  · rintro ⟨n, hn, ha⟩ he
    exact ha (congrFun he ⟨n, Nat.pos_of_ne_zero hn⟩)

theorem core_iff (a : Coeff) (F : ℂ → ℂ) :
    SelbergCore a F ↔ restrict a ≠ 0 ∧ Core (restrict a) F := by
  constructor
  · intro h
    exact ⟨(nonzero_iff a).mpr h.nonzero, (represents_iff a F).mpr ⟨h.converges, h.agrees⟩,
      h.continuation, (completed_iff h.continuation).mpr h.functionalEquation⟩
  · rintro ⟨hn, hr, hc, he⟩
    obtain ⟨h₁,h₂⟩ := (represents_iff a F).mp hr
    exact ⟨(nonzero_iff a).mp hn, h₁, h₂, hc, (completed_iff hc).mp he⟩

theorem ramanujan_iff (a : Coeff) : RamanujanBound a ↔ Ramanujan (restrict a) := by
  constructor
  · intro h ε hε
    obtain ⟨C,hC⟩ := h ε hε
    exact ⟨C, fun n => hC n.val n.ne_zero⟩
  · intro h ε hε
    obtain ⟨C,hC⟩ := h ε hε
    exact ⟨C, fun n hn => hC ⟨n, Nat.pos_of_ne_zero hn⟩⟩

theorem euler_iff {a : Coeff} {F : ℂ → ℂ} (ha : Represents (restrict a) F) :
    SelbergEulerProduct a F ↔ Euler F := by
  constructor
  · rintro ⟨_, b, θ, C, hθ, hsupp, hb, he⟩
    refine ⟨restrict b, θ, C, 1, hθ, fun n => hsupp n.val n.ne_zero,
      fun n => hb n.val n.ne_zero, fun s hs => ?_⟩
    exact ⟨LSeries b s, (hasSum_iff b s _).mpr (he s hs).1.LSeriesHasSum, (he s hs).2⟩
  · rintro ⟨v, θ, C, T, hθ, hsupp, hb, he⟩
    let b := extend 0 v
    have hr : restrict b = v := restrict_extend 0 v
    rw [← hr] at hsupp hb he
    have hs' : Supported b := fun n hn => hsupp ⟨n, Nat.pos_of_ne_zero hn⟩
    have hb' : ∀ n : ℕ, n ≠ 0 → ‖b n‖ ≤ C * (n : ℝ) ^ θ :=
      fun n hn => hb ⟨n, Nat.pos_of_ne_zero hn⟩
    obtain ⟨hc, hf⟩ := (represents_iff a F).mp ha
    have he' (s : ℂ) (hs : T < s.re) : LSeriesSummable b s ∧ F s = Complex.exp (LSeries b s) := by
      obtain ⟨z, hz, hF⟩ := he s hs
      have hh := (hasSum_iff b s z).mp hz
      exact ⟨hh.LSeriesSummable, by rw [hh.LSeries_eq, hF]⟩
    have hi : RightIdentity a b (max 1 T) := by
      refine ⟨fun s hs => hc s (max_lt_iff.mp hs).1,
        fun s hs => (he' s (max_lt_iff.mp hs).2).1, fun s hs => ?_⟩
      exact (hf s (max_lt_iff.mp hs).1).symm.trans (he' s (max_lt_iff.mp hs).2).2
    have hc' := log_converges hc hs' (fun _ hp => hi.prime_coeff hs' hp) hθ hb'
    exact ⟨hi.normalization hs', b, θ, C, hθ, hs', hb', fun s hs =>
      ⟨hc' s hs, (hf s hs).trans (extend_right_identity hi hc hc' hs)⟩⟩

/-- Exact classical comparison, for any choice of a(0). -/
theorem mem_selberg_iff (a : Coeff) : a ∈ SelbergClass ↔ restrict a ∈ S := by
  constructor
  · rintro ⟨F, hc, hr, he⟩
    have h := ((core_iff a F).mp hc).2
    exact ⟨F, h, (ramanujan_iff a).mp hr, (euler_iff h.1).mp he⟩
  · rintro ⟨F, hc, hr, he⟩
    have hp := (euler_iff hc.1).mpr he
    have hn : restrict a ≠ 0 := (nonzero_iff a).mpr ⟨1, one_ne_zero, by rw [hp.1]; exact one_ne_zero⟩
    exact ⟨F, (core_iff a F).mpr ⟨hn,hc⟩, (ramanujan_iff a).mpr hr, hp⟩

/-- Exact extended comparison with the nonzero convention of the repository. -/
theorem mem_extended_iff (a : Coeff) : a ∈ ExtendedSelbergClass ↔ restrict a ∈ Sharp := by
  constructor
  · rintro ⟨F, hc⟩
    obtain ⟨hn,h⟩ := (core_iff a F).mp hc
    exact ⟨hn,F,h⟩
  · rintro ⟨hn,F,h⟩
    exact ⟨F, (core_iff a F).mpr ⟨hn,h⟩⟩

theorem selberg_congr {a b : Coeff} (h : ∀ n : ℕ, n ≠ 0 → a n = b n) :
    a ∈ SelbergClass ↔ b ∈ SelbergClass := by
  rw [mem_selberg_iff, mem_selberg_iff, restrict_eq_iff.mpr h]

theorem extended_congr {a b : Coeff} (h : ∀ n : ℕ, n ≠ 0 → a n = b n) :
    a ∈ ExtendedSelbergClass ↔ b ∈ ExtendedSelbergClass := by
  rw [mem_extended_iff, mem_extended_iff, restrict_eq_iff.mpr h]


/-- Replacing one arbitrary value, even by a nonzero complex number, is harmless. -/
theorem update_zero (a : Coeff) (c : ℂ) :
    (Function.update a 0 c ∈ SelbergClass ↔ a ∈ SelbergClass) ∧
    (Function.update a 0 c ∈ ExtendedSelbergClass ↔ a ∈ ExtendedSelbergClass) := by
  have h : ∀ n : ℕ, n ≠ 0 → Function.update a 0 c n = a n :=
    fun _ hn => Function.update_of_ne hn _ _
  exact ⟨selberg_congr h, extended_congr h⟩

/-! ## Exact fibers and uniqueness of the positive coefficients -/

/-- The setoid on a class of sequences identifies only the unused coordinate. -/
def samePositive (A : Set Coeff) : Setoid A where
  r a b := ∀ n : ℕ, n ≠ 0 → a.val n = b.val n
  iseqv := ⟨fun _ _ _ => rfl, fun h n hn => (h n hn).symm,
    fun h k n hn => (h n hn).trans (k n hn)⟩

variable {A : Set Coeff} {B : Set Seq}

/-- The inverse on quotient classes uses the representative with a(0) = 0. -/
def quotientEquiv (h : ∀ a, a ∈ A ↔ restrict a ∈ B) :
    Quotient (samePositive A) ≃ B where
  toFun := Quotient.lift (fun a : A => (⟨restrict a.val, (h _).mp a.property⟩ : B))
    (fun _ _ e => Subtype.ext (restrict_eq_iff.mpr e))
  invFun u := Quotient.mk _ ⟨extend 0 u.val, (h _).mpr (by rw [restrict_extend]; exact u.property)⟩
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | _ a =>
      apply Quotient.sound
      exact restrict_eq_iff.mp (restrict_extend 0 (restrict a.val))
  right_inv u := Subtype.ext (restrict_extend 0 u.val)

def selbergQuotient : Quotient (samePositive SelbergClass) ≃ S :=
  quotientEquiv mem_selberg_iff

def extendedQuotient : Quotient (samePositive ExtendedSelbergClass) ≃ Sharp :=
  quotientEquiv mem_extended_iff

/-- Without taking the quotient the whole extra fiber is a free copy of ℂ. -/
def splitEquiv (h : ∀ a, a ∈ A ↔ restrict a ∈ B) : A ≃ ℂ × B where
  toFun a := (a.val 0, ⟨restrict a.val, (h _).mp a.property⟩)
  invFun x := ⟨extend x.1 x.2.val, (h _).mpr (by rw [restrict_extend]; exact x.2.property)⟩
  left_inv a := Subtype.ext (extend_restrict a.val)
  right_inv x := Prod.ext (extend_zero x.1 x.2.val) (Subtype.ext (restrict_extend x.1 x.2.val))

def selbergSplit : SelbergClass ≃ ℂ × S := splitEquiv mem_selberg_iff
def extendedSplit : ExtendedSelbergClass ≃ ℂ × Sharp := splitEquiv mem_extended_iff

/-- With the normalization a(0) = 0, restriction itself is a bijection. -/
def normalizedEquiv (h : ∀ a, a ∈ A ↔ restrict a ∈ B) :
    {a : Coeff // a ∈ A ∧ a 0 = 0} ≃ B where
  toFun a := ⟨restrict a.val, (h _).mp a.property.1⟩
  invFun u := ⟨extend 0 u.val, (h _).mpr (by rw [restrict_extend]; exact u.property),
    extend_zero 0 u.val⟩
  left_inv a := by
    apply Subtype.ext
    change extend 0 (restrict a.val) = a.val
    simpa only [a.property.2] using extend_restrict a.val
  right_inv u := Subtype.ext (restrict_extend 0 u.val)

/-- Recover precisely the positive coefficients from the values on Re(s)>1.
The arbitrary value at s=1 is not used. -/
theorem represents_injective {u v : Seq} {F G : ℂ → ℂ}
    (hu : Represents u F) (hv : Represents v G) :
    u = v ↔ ∀ s : ℂ, 1 < s.re → F s = G s := by
  constructor
  · rintro rfl s hs
    exact (hu s hs).unique (hv s hs)
  · intro he
    have hu' := (represents_iff (extend 0 u) F).mp (by simpa using hu)
    have hv' := (represents_iff (extend 0 v) G).mp (by simpa using hv)
    have heq : (fun x : ℝ => LSeries (extend 0 u) x) =ᶠ[atTop]
        (fun x : ℝ => LSeries (extend 0 v) x) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact (hu'.2 x hx).symm.trans ((he x hx).trans (hv'.2 x hx))
    have h := restrict_eq_iff.mpr (fun n hn => LSeries.eq_of_LSeries_eventually_eq
      (finite_abscissa hu'.1) (finite_abscissa hv'.1) heq (n := n) hn)
    simpa using h

/-! ## Distinguish the zero series from the missing coordinate -/

def constantSeq (c : ℝ) : Seq := fun n => if n = 1 then c else 0

def trivialData : SelbergGammaData where
  rank := 0
  Q := 1
  Q_pos := one_pos
  lam := Fin.elim0
  lam_pos := fun j => Fin.elim0 j
  mu := Fin.elim0
  mu_re := fun j => Fin.elim0 j
  omega := 1
  omega_norm := norm_one

theorem constant_core (c : ℝ) : Core (constantSeq c) (fun _ => (c : ℂ)) := by
  refine ⟨?_, ⟨0, fun _ => (c : ℂ), differentiable_const _, ?_, by simp⟩, ?_⟩
  · intro s _
    have h := hasSum_single (f := term (constantSeq c) s) (1 : ℕ+)
      (fun n hn => by simp [term, constantSeq, hn])
    simpa [term, constantSeq] using h
  · refine ⟨‖(c : ℂ)‖ + 1, 0, by positivity, fun z => ?_⟩
    rw [pow_zero, mul_one]
    exact le_trans (by linarith : ‖(c : ℂ)‖ ≤ ‖(c : ℂ)‖ + 1 + 1)
      (Real.add_one_le_exp _)
  · refine ⟨trivialData, fun s _ _ => ?_⟩
    simp [SelbergGammaData.factor, trivialData]

theorem zero_mem_sharpAll : (0 : Seq) ∈ SharpAll := by
  have he : constantSeq 0 = 0 := by funext n; simp [constantSeq]
  exact ⟨_, he ▸ constant_core 0⟩

theorem sharpAll_eq : SharpAll = insert 0 Sharp := by
  ext u
  change u ∈ SharpAll ↔ u = 0 ∨ (u ≠ 0 ∧ u ∈ SharpAll)
  by_cases hu : u = 0
  · simp [hu, zero_mem_sharpAll]
  · simp [hu]

theorem mem_sharpAll_iff (a : Coeff) :
    restrict a ∈ SharpAll ↔ a ∈ ExtendedSelbergClass ∨ ∀ n : ℕ, n ≠ 0 → a n = 0 := by
  rw [sharpAll_eq, Set.mem_insert_iff, mem_extended_iff, or_comm]
  exact or_congr_right (restrict_eq_iff (a := a) (b := 0))

/-- The two indexing conventions agree separately. Classical and extended
membership themselves differ, already for the constant function 2. -/
theorem two_separates : constantSeq 2 ∈ Sharp ∧ constantSeq 2 ∉ S := by
  constructor
  · refine ⟨fun he => ?_, _, constant_core 2⟩
    have h := congrFun he 1
    norm_num [constantSeq] at h
  · intro h
    obtain ⟨_, _, _, he⟩ := (mem_selberg_iff (extend 0 (constantSeq 2))).mpr (by simpa using h)
    have h₁ := he.1
    norm_num [extend, constantSeq] at h₁

theorem strict_inclusion : S ⊂ Sharp := by
  refine ⟨?_, fun h => two_separates.2 (h two_separates.1)⟩
  intro u hu
  have h := (mem_selberg_iff (extend 0 u)).mpr (by simpa using hu)
  simpa using (mem_extended_iff _).mp (selberg_subset_extended h)

end SelbergRigidity.Positive
