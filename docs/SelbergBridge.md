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
est utilisé avec |z| ≤ 1/2. Le terme d’indice zéro du développement de Taylor de mathlib est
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

## Équivalence avec les séries indexées par les entiers positifs

Les déclarations de cette section appartiennent à `SelbergRigidity.Positive`.
Elles comparent les définitions du dépôt avec une formulation du § 2 du
[manuscrit de Sylvain Julien](https://www.academia.edu/182718657/COEFFICIENTWISE_GALOIS_ACTIONS_ON_THE_SELBERG_CLASS_RIGIDITY_FROM_VERTICAL_SHIFTS)
dans laquelle les coefficients ordinaires et logarithmiques ont pour domaine
`ℕ+`. Elles conservent la même définition de l’ordre fini.

### Pourquoi le quotient apparaît

Soit $r(a)=(a_n)_{n\ge 1}$. Pour toute valeur de $a_0$, le terme
`LSeries.term a s 0` vaut zéro par définition. La réindexation par l’injection
$\mathbb N_{>0}\hookrightarrow\mathbb N$ préserve la convergence absolue
et la somme prescrite (`absConv_iff`, `hasSum_iff`). Inversement, l’égalité
des sommes sur $\Re s>1$ détermine tous les coefficients positifs par
unicité des séries de Dirichlet (`represents_injective`).

Dans [SelbergPositive.lean](../SelbergPositive.lean), les définitions de
`S`, `Sharp` et `SharpAll` quantifient directement sur des suites positives.
Les deux équivalences d’appartenance sont

$$
a\in\mathrm{SelbergClass}\iff r(a)\in S,
\qquad
a\in\mathrm{ExtendedSelbergClass}\iff r(a)\in\mathrm{Sharp}.
$$

Les preuves s’appellent `mem_selberg_iff` et `mem_extended_iff`. Le théorème
`update_zero` autorise le remplacement de $a_0$ par tout complexe.
Pour chacune des deux paires de classes $(A,B)$ ci-dessus, on obtient

$$
A\simeq\mathbb C\times B,\qquad
A/{\sim}\ \simeq B,\qquad
\{a\in A:a_0=0\}\simeq B,
\quad a\sim a'\iff \forall n\ge1,\ a_n=a'_n.
$$

Les applications sont données par `splitEquiv`, `quotientEquiv` et
`normalizedEquiv`. L’inverse sur le quotient choisit le représentant de
coordonnée initiale nulle. En particulier, la restriction seule n’est pas
injective sur les suites non normalisées.

### Équation fonctionnelle

Sous l’hypothèse de continuation du dépôt, `completed_iff` établit
l’équivalence entre l’équation complétée dans $0<\Re s<1$ et l’équation
réciproque hors de $\{0,1\}$. Dans la bande, les deux facteurs gamma sont
réguliers et non nuls. Écrivons $G(s)=(s-1)^m F(s)$ hors de 1 et
$H=1/\gamma$, entière. Après élimination des dénominateurs, les deux
membres de

$$
G(s)\overline{H(1-\bar s)}(-s)^m
=\omega\,\overline{G(1-\bar s)} H(s)(s-1)^m
$$

sont entiers et coïncident dans la bande. Le principe d’identité donne
l’égalité sur tout le plan. Hors de 0 et 1, on simplifie les puissances
polynomiales, y compris aux zéros des facteurs gamma réciproques. On
n’attribue aucune valeur finie à un pôle de la fonction complétée.

### Normalisation et produit eulérien

`Euler F` demande, pour un réel $T$, une série $B(s)$ absolument convergente
sur $\Re s>T$ telle que $F=\exp B$ dans ce demi-plan. Les coefficients
$b_n$ sont supportés sur les $p^k$ avec $k\ge 1$ et vérifient
$|b_n|\le Cn^\theta$ pour un $\theta<1/2$. Cette formulation utilise
un logarithme analytique sans imposer de branche principale.

[SelbergPositiveEuler.lean](../SelbergPositiveEuler.lean) et `euler_iff`
justifient les deux clauses supplémentaires du dépôt.

1. Le support impose $b_1=0$. En faisant tendre $x$ réel vers $+\infty$,
   on obtient $a_1=\exp(b_1)=1$ (`RightIdentity.normalization`).
2. La dérivation de $F=\exp B$ donne $F'=FB'$. La convolution et l’unicité
   des coefficients donnent
   $a_n\log n=\sum_{de=n}a_d b_e\log e$. Pour $n=p$ premier, il vient
   $b_p=a_p$ (`RightIdentity.prime_coeff`).
3. La somme des termes premiers converge donc absolument sur $\Re s>1$.
   Pour $\delta=\Re s-\theta>1/2$ et $k\ge0$, la contribution de
   $p^{k+2}$ est au plus $C p^{-2\delta}2^{-k\delta}$, sommable en
   $(p,k)$. Ainsi $B$ converge absolument sur $\Re s>1$ (`log_converges`).
   Le principe d’identité étend $F=\exp B$ au même demi-plan
   (`extend_right_identity`). La réciproque prend $T=1$.

### Série nulle et rigidité

Le § 2 décrit la classe étendue par convergence et axiomes (S1) et (S2).
Si cette lecture admet la série nulle, la classe obtenue est exactement
`SharpAll = insert 0 Sharp` (`sharpAll_eq`). La condition de non-nullité du
dépôt exclut précisément cette série, quel que soit $a_0$. Par ailleurs,
la constante 2, de facteur gamma de rang nul et de racine 1, appartient
à `Sharp` et viole $a_1=1$ dans `S` (`two_separates`, `strict_inclusion`).

[SelbergPositiveRigidity.lean](../SelbergPositiveRigidity.lean) démontre
$r(f\circ a)=f\circ r(a)$ et transporte la préservation et les demi-plans
communs. Un endomorphisme unitaire de $\mathbb C$ fixe zéro et est injectif.
L’ajout de la série nulle ne change donc ni la préservation, ni la condition
de convergence, ni le stabilisateur.

| Classe sur ℕ+ | Quatre conditions | Stabilisateur |
| --- | --- | --- |
| Classique | `selberg_four` | `selberg_stabilizer` |
| Étendue sans série nulle | `extended_four` | `extended_stabilizer` |
| Étendue avec série nulle | `extended_all_four` | `extended_all_stabilizer` |

## Vérification et périmètre

Après avoir installé les dépendances indiquées dans le [README](../README.md),
exécuter `bash tools/check.sh`. Le script construit le projet, recompile les
treize modules en mode strict et vérifie [`tools/Audit.lean`](../tools/Audit.lean).
Les 25 exemples contrôlent les signatures, notamment les deux conventions pour
la série nulle et les équivalences de quotient. L’audit parcourt les dépendances
axiomatiques transitives de 235 déclarations et refuse tout axiome autre que
`propext`, `Classical.choice` ou `Quot.sound`.

Une relecture externe peut comparer les choix explicites de `Continuation`,
`Completed` et `Euler` à la formulation du § 2 du manuscrit.
