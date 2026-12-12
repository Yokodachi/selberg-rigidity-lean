# Coefficientwise Galois actions on the Selberg class

[Manuscript · Sylvain Julien](https://www.academia.edu/182718657/COEFFICIENTWISE_GALOIS_ACTIONS_ON_THE_SELBERG_CLASS_RIGIDITY_FROM_VERTICAL_SHIFTS) · [Proof snapshot](https://github.com/Yokodachi/selberg-rigidity-lean/tree/e7fc62285bbc5ddeee59e78e799bc27ae46c4598) · [French notes](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/docs/SelbergBridge.md) · [Discuss the proof](https://github.com/Yokodachi/selberg-rigidity-lean/pull/1)

Let a unital ring endomorphism $f$ of the complex numbers act on a Dirichlet series by replacing each $a_n$ with $f(a_n)$. The formalization proves that, for either class defined in the project, preservation forces $f$ to be the identity or complex conjugation. This also characterizes the setwise stabilizer among field automorphisms.

## Where to start

| Question | Lean source |
| --- | --- |
| What exactly is being preserved? | [The coefficient action](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/SelbergRigidity.lean#L77-L82) and [the two classes](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/SelbergClass.lean#L142-L166) |
| What are the four equivalent conditions? | [Predicates](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/SelbergRigidity.lean#L140-L147) and [theorems](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/SelbergUnconditional.lean#L31-L45) |
| Does the stabilizer theorem require an extra analytic hypothesis? | [Both statements take only an automorphism](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/SelbergUnconditional.lean#L47-L54) |
| Where are the three analytic inputs proved? | [Finite order](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/DirichletGrowth.lean#L115-L141), [functional equation](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/DirichletSelbergFE.lean#L298-L323), [logarithmic Euler product](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/DirichletSelbergEuler.lean#L89-L108) |

## Why a single prime suffices

Take the nonprincipal character $\chi_3$ modulo 3. At $n=2^k$ the shifted coefficients are $(-2^{-it})^k$. Absolute convergence of the transformed series at a common real point $u$ for every shift $t$ implies

$$
|f(-2^{-it})| < 2^u.
$$

This follows by restricting to a [geometric subseries](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/SelbergRigidity.lean#L90-L129). As $t$ varies, the argument covers the unit circle. Applying the same bound to every positive power of a point and its inverse gives $|f(z)|=1$ for every $|z|=1$. The [unit-circle lemma](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/SelbergRigidity.lean#L22-L75) then shows that $f$ fixes the reals and sends $i$ to $i$ or $-i$.

The [membership theorem](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/SelbergUnconditional.lean#L11-L29) places **all shifts of this particular character** in both classes. This avoids any assumption that either class is closed under arbitrary vertical shifts.

## Independent review

Feedback on any one of these questions is useful. Please [comment on PR #1](https://github.com/Yokodachi/selberg-rigidity-lean/pull/1) with the declaration name and a mathematical reference, or report the command and output of a reproduction attempt.

- **Functional equation.** Does the [reciprocal gamma formulation](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/SelbergClass.lean#L100-L131), with 0 and 1 excluded, capture the intended meromorphic identity at exceptional points? The equivalence at regular points is proved in the file.
- **Coefficient conventions.** The coefficient sequence is indexed by the natural numbers. The series ignores index zero. Do the [support, growth and normalization conditions](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/SelbergClass.lean#L144-L166) match the manuscript at all positive indices?
- **Quantifiers.** Compare [the common half-plane conditions](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/SelbergRigidity.lean#L140-L147) with Theorem 3.1 of the manuscript. The vertical shift ranges over all real numbers for one fixed character.

## Reproduce the checks

Use a fresh directory with Git, Bash and Elan installed. The checkout below selects the exact revision with all ten Lean modules.

```bash
git clone https://github.com/Yokodachi/selberg-rigidity-lean.git
cd selberg-rigidity-lean
git switch --detach e7fc62285bbc5ddeee59e78e799bc27ae46c4598
lake exe cache get Mathlib.NumberTheory.PrimesCongruentOne Mathlib.NumberTheory.LSeries.DirichletContinuation Mathlib.NumberTheory.DirichletCharacter.Bounds Mathlib.Data.Real.CompleteField Mathlib.NumberTheory.MulChar.Lemmas Mathlib.Analysis.SpecialFunctions.Complex.LogBounds Mathlib.Analysis.Complex.LocallyUniformLimit
bash tools/check.sh
```

[Lean 4.19.0](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/lean-toolchain) and [mathlib at c44e0c8](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/lake-manifest.json) are pinned. The [audit](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/tools/Audit.lean) checks seven signatures and the transitive axiom dependencies of 155 declarations. The local run reported only `propext`, `Classical.choice` and `Quot.sound`. This checks the formal statements. Their correspondence with the paper is a separate question for mathematical review.

## Citation

Sylvain Julien, *Selberg class rigidity in Lean 4*, [commit e7fc622](https://github.com/Yokodachi/selberg-rigidity-lean/commit/e7fc62285bbc5ddeee59e78e799bc27ae46c4598), 12 December 2026.
