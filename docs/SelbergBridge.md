# De la famille test à la classe de Selberg

Vérification du 12 décembre 2026 avec Lean 4.19.0 et mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.

## Énoncés obtenus

Dans [SelbergUnconditional.lean](../SelbergUnconditional.lean), les théorèmes
`selberg_four_conditions` et `extendedSelberg_four_conditions` prennent pour
seul argument un endomorphisme unitaire de ℂ. Pour chaque classe, la préservation
coefficient par coefficient équivaut à être l’identité ou la conjugaison complexe.
Les deux résultats sur le stabilisateur s’appellent `selberg_stabilizer_unconditional`
et `extendedSelberg_stabilizer`.

La définition des deux classes et les anciens théorèmes conditionnels restent
ceux du commit `b995146`. Les preuves ci-dessous fournissent chacun des trois
arguments de `selberg_four_conditions_of_dirichlet`. Pour la classe étendue,
`extendedSelberg_four_conditions_of_dirichlet` utilise seulement l’ordre fini
et l’équation fonctionnelle.

## Famille minimale : preuve achevée

Pour un caractère χ fixé, `minimalShifts χ` contient les coefficients des
fonctions L(s+it,χ) et leurs conjugués coefficient par coefficient, pour tout
t réel. `minimalShifts_least` prouve sa minimalité parmi les familles stables
par conjugaison contenant toutes ces translations. `conjugate_shift` établit
que le conjugué coefficientiel de `shift χ t` est `shift χ̄ (-t)`.

`testCharacter` est un choix mathématique parmi les caractères primitifs non
principaux modulo 3 ; son existence et ses propriétés sont prouvées. Le premier
2 est inversible modulo 3. Ce choix par `Classical.choice` n'ajoute pas d'axiome
analytique. `dirichlet_four_conditions` et `dirichlet_stabilizer` n'ont plus de
paramètre `ShiftFamily` à fournir.

Le choix (q,p) = (3,2) et sa minimalité sont démontrés séparément dans Lean.
La rigidité requiert une seule famille test. On n’applique aucune règle de
stabilité générale par translation verticale à une classe contenant des fonctions
ayant un pôle en 1.

## Correspondance avec mathlib

Les disponibilités ci-dessous concernent la révision fixée par le dépôt.

| Objet | Déclaration existante de mathlib | Raccord compilé ici |
| --- | --- | --- |
| Convergence absolue | `LSeriesSummable_of_bounded_of_one_lt_re`, `DirichletCharacter.norm_le_one` | `shift_converges`, `minimalShifts_converges` |
| Identification avec la fonction analytique | `DirichletCharacter.LFunction_eq_LSeries`, lois de `Complex.cpow` | `shift_term`, `LSeries_shift`, `shiftedLFunction_eq_LSeries` |
| Continuation entière, caractère non principal | `DirichletCharacter.differentiable_LFunction` | `shiftedLFunction_entire` |
| Fonction complétée entière | `DirichletCharacter.differentiable_completedLFunction` | `shiftedCompletedLFunction_entire` |
| Équation fonctionnelle primitive | `DirichletCharacter.IsPrimitive.completedLFunction_one_sub` | `shiftedCompletedLFunction_one_sub` |
| Relation avec le facteur gamma | `DirichletCharacter.LFunction_eq_completed_div_gammaFactor` | `shiftedLFunction_eq_completed_div_gammaFactor` |
| Produit eulérien convergent | `DirichletCharacter.LSeries_eulerProduct_hasProd` | `shiftedLFunction_eulerProduct` |
| Ramanujan | `DirichletCharacter.norm_le_one`, `Real.one_le_rpow` | `shift_ramanujan`, constante 1 |
| Conjugaison de Gamma | `Complex.Gamma_conj` | `SelbergGammaData.inverseFactor_conjugate` |
| Sommes et conjugaison | `Complex.conj_tsum`, `Complex.summable_conj` | `LSeries_conjugate`, `LSeriesSummable_conjugate_iff` |

Fichiers principaux de mathlib :

- [LSeries/DirichletContinuation.lean](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean)
- [EulerProduct/DirichletLSeries.lean](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/EulerProduct/DirichletLSeries.lean)
- [LSeries/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/NumberTheory/LSeries/Basic.lean)

## Axiomes conservés et conventions

`SelbergCore` comprend la non-nullité de la suite sur les indices positifs,
la convergence absolue, l'accord avec la série, une continuation méromorphe
avec seul pôle possible en 1, l'ordre fini de sa régularisée entière et
l'équation fonctionnelle. `SelbergClass` ajoute la borne de Ramanujan et
`SelbergEulerProduct`, qui exige un logarithme donné par une série absolument
convergente, supportée aux puissances positives de nombres premiers, avec
exposant θ<1/2 et a(1)=1. `ExtendedSelbergClass` conserve le noyau analytique
sans imposer Ramanujan ni le produit eulérien.

Le coefficient d'indice 0 est ignoré par `LSeries`. Les axiomes portent sur les
indices positifs. Une fonction entière G distincte de F est utilisée pour
régulariser un éventuel pôle : G(s)=(s−1)^m F(s) pour s≠1. La valeur artificielle
de F au pôle n'a donc pas d'effet.

L'ordre fini est exprimé par l'existence de C>0 et d entier naturel tels que
‖G(z)‖ ≤ exp(C(1+‖z‖)^d). Il ne s'agit pas d'une simple hypothèse d'holomorphie.
La stabilité de cette borne par réflexion et translation est prouvée :
`FiniteOrder.reflect` et `FiniteOrder.translate`.

Le facteur gamma est γ(s)=Q^s ∏Γ(λⱼs+μⱼ), avec Q>0, λⱼ>0, Re(μⱼ)≥0 et |ω|=1.
Dans Lean, Q^s est écrit exp(log(Q)s). L'équation est multipliée par les facteurs
gamma inverses, hors s=0 et s=1. `SelbergGammaData.functionalEquation_iff`
vérifie son équivalence avec l'équation complétée usuelle aux points où les
facteurs gamma sont réguliers et non nuls. Cela évite de confondre les valeurs
conventionnelles de Gamma aux pôles avec des limites.

Ces conventions suivent la présentation des cinq axiomes dans la section 2 de
[Li Zheng, A concise survey of the Selberg class of L-functions](https://personal.math.ubc.ca/~gerg/teaching/613-Winter2011/SelbergClass.pdf).
Il ne s'agit pas d'une identification avec une définition préexistante de
Selberg dans mathlib : aucune définition de la classe n'a été trouvée dans la
révision utilisée. Les théorèmes portent sur les définitions explicites de ce
dépôt ; une revue mathématique de leur fidélité reste utile.

## Preuves des trois arguments

### Équation fonctionnelle

[`DirichletSelbergFE.lean`](../DirichletSelbergFE.lean) donne une construction
générale pour un caractère primitif non principal de conducteur q et de parité a.
Pour la translation s ↦ s+it, les données de rang un sont

$$
Q=\sqrt{q/\pi}, \qquad \lambda=1/2, \qquad
\mu=(a+it)/2, \qquad \omega=\varepsilon_\chi Q^{-2it}.
$$

La preuve identifie la complétée duale par prolongement analytique.
L’involution fonctionnelle appliquée deux fois au point 2, où la complétée
est non nulle, donne la norme 1 du nombre racine. Le facteur du conducteur
est incorporé dans la complétée avant traduction. `DirichletFE.reciprocal_fe`
vaut en tout point, y compris aux pôles gamma. La preuve utilise les facteurs
réciproques et `DirichletFE.at_gamma_pole` vérifie les annulations correspondantes.
Pour χ₃, le lemme `testCharacter_odd` donne a = 1 et
`testCharacter_functionalEquation` fournit exactement `hfe`.

### Produit eulérien logarithmique

[`DirichletSelbergEuler.lean`](../DirichletSelbergEuler.lean) traite tout
caractère de Dirichlet de module positif. Pour un premier p et un entier k ≥ 1,
on pose

$$
b(p^k)=\frac{(\chi(p)p^{-it})^k}{k}
$$

et b(n) = 0 ailleurs. L’injectivité de (p,j) ↦ p^(j+1) rend cette définition
univoque. La borne |b(n)| ≤ 1 donne θ = 0 et la convergence absolue pour
Re(s) > 1 avant tout échange de sommes. Le développement local de −log(1−z)
est utilisé avec |z| ≤ 1/2. Le terme d’indice zéro de la série de mathlib est
nul selon la convention de division de Lean. La preuve l’écarte explicitement,
puis réindexe les termes restants et utilise le produit eulérien de mathlib.
Le théorème `testCharacter_eulerProduct` spécialise `dirichlet_shift_euler` à χ₃.

### Ordre fini

Dans [`DirichletRight.lean`](../DirichletRight.lean), les deux classes de
résidus non nulles modulo 3 sont regroupées sur Re(s) > 1. Pour Re(s) > 1/4,
le théorème des accroissements finis donne la majoration

$$
\left|(3n+1)^{-s}-(3n+2)^{-s}\right|
\le |s|(n+1)^{-5/4}.
$$

La série des différences converge localement uniformément. Son identification
avec L par le principe d’identité donne, pour Re(s) ≥ 1/2, la borne
|L(s,χ₃)| ≤ |s| ∑ₙ₌₀^∞ (n+1)^(−5/4). Cette étape ne suppose aucune
convergence absolue de la série de Dirichlet initiale sur la droite critique.

[`SelbergGammaBounds.lean`](../SelbergGammaBounds.lean) utilise l’intégrale
d’Euler pour obtenir |Γ(z)| ≤ Γ(Re z) sur Re z > 0. Une borne sur [1/4,2]
et la récurrence de Γ donnent une majoration exponentielle quadratique pour
Re z ≥ 1/4. La formule de réflexion traite 1/Γ(z), en séparant le cas
où le facteur réciproque est nul.

Pour Re(s) ≤ 1/2, [`DirichletGrowth.lean`](../DirichletGrowth.lean) pose
w = 1 − s̄ et z = (s+1)/2. Le facteur gamma en w est régulier et non nul,
donc on peut diviser du côté droit. Les deux arguments (w+1)/2 et 1−z ont
partie réelle au moins 1/4. Avec R = 1+|s|, `LevelThree.global_bound` obtient

$$
\exists C>0,\quad \forall s\in\mathbb C,\quad
|L(s,\chi_3)|\le \exp(C(1+|s|)^2).
$$

Le théorème `testCharacter_finiteOrder` fournit `hgrowth` avec d = 2.
L’exposant suffit à l’axiome. Il ne détermine pas l’ordre exact.

## Vérification et périmètre

Après avoir installé les dépendances indiquées dans le [README](../README.md),
exécuter `bash tools/check.sh`. Le script construit le projet, recompile les
dix modules en mode strict et vérifie [`tools/Audit.lean`](../tools/Audit.lean).
Sept exemples testent les types des trois preuves et des quatre applications.
L’audit parcourt les dépendances axiomatiques transitives de 155 déclarations
et refuse tout axiome autre que `propext`, `Classical.choice` ou `Quot.sound`.

Une relecture mathématique externe peut désormais se concentrer sur la
correspondance entre les prédicats du dépôt et les conventions de l’article,
en particulier le traitement des pôles et l’indice 0 des coefficients.
