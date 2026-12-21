# Selberg class rigidity in Lean 4

**Which field automorphisms of ℂ preserve the Selberg class when applied to each Dirichlet coefficient?** Only the identity and complex conjugation. The same conclusion holds for the extended class, with no continuity assumption.

[**Read the four theorems**](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/SelbergUnconditional.lean#L31-L54) · [**Review the proof**](https://github.com/Yokodachi/selberg-rigidity-lean/pull/1) · [**Reproduce the checks**](REVIEW.md#reproduce-the-checks) · [**Manuscript by Sylvain Julien**](https://www.academia.edu/182718657/COEFFICIENTWISE_GALOIS_ACTIONS_ON_THE_SELBERG_CLASS_RIGIDITY_FROM_VERTICAL_SHIFTS)

The proof uses vertical shifts of a single Dirichlet L-function modulo 3. At the powers of 2, the coefficients form a geometric progression. Varying the shift sweeps out the unit circle. Absolute convergence then bounds the image of the whole circle at once.

**Checked revision** [`e7fc622`](https://github.com/Yokodachi/selberg-rigidity-lean/tree/e7fc62285bbc5ddeee59e78e799bc27ae46c4598) in [PR #1](https://github.com/Yokodachi/selberg-rigidity-lean/pull/1) · Lean 4.19.0 · mathlib · 155 declarations audited locally. Independent review of the [analytic definitions](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/SelbergClass.lean#L128-L166) is welcome. See the [English reading guide](REVIEW.md).

## Rigidité de la classe de Selberg

Quels automorphismes de ℂ préservent la classe de Selberg lorsqu’on les applique à chaque coefficient de Dirichlet ? **L’identité et la conjugaison complexe sont les deux seules possibilités**, pour la classe classique comme pour la classe étendue.

La [version vérifiée dans Lean](https://github.com/Yokodachi/selberg-rigidity-lean/tree/e7fc62285bbc5ddeee59e78e799bc27ae46c4598) figure dans la [PR nº 1](https://github.com/Yokodachi/selberg-rigidity-lean/pull/1). Elle établit les trois propriétés analytiques du caractère test modulo 3. Les [notes de preuve en français](https://github.com/Yokodachi/selberg-rigidity-lean/blob/e7fc62285bbc5ddeee59e78e799bc27ae46c4598/docs/SelbergBridge.md) explicitent les conventions qui restent à confronter au [manuscrit de Sylvain Julien](https://www.academia.edu/182718657/COEFFICIENTWISE_GALOIS_ACTIONS_ON_THE_SELBERG_CLASS_RIGIDITY_FROM_VERTICAL_SHIFTS).

> **Quelle version vérifier ?** Le [commit initial](https://github.com/Yokodachi/selberg-rigidity-lean/tree/1987c15bd459feb399d67a1a5d18a4452f439dd1) contient le théorème abstrait. Les questions d’appartenance à la classe de Selberg laissées ouvertes dans cette version sont résolues dans [`e7fc622`](https://github.com/Yokodachi/selberg-rigidity-lean/tree/e7fc62285bbc5ddeee59e78e799bc27ae46c4598). Pour vérifier les dix modules, suivre [ces commandes](REVIEW.md#reproduce-the-checks).

<details>
<summary>Détails et instructions de compilation propres à la branche affichée</summary>

## Résultat central

Pour chacune des deux classes de Selberg définies dans [SelbergClass.lean](SelbergClass.lean), un endomorphisme unitaire de ℂ préserve la classe coefficient par coefficient si et seulement s’il est l’identité ou la conjugaison complexe. Aucune hypothèse de continuité du morphisme n’intervient.

Les théorèmes de [SelbergUnconditional.lean](SelbergUnconditional.lean) prennent pour unique argument le morphisme ou l’automorphisme considéré.

| Classe | Équivalence des quatre conditions | Stabilisateur |
| --- | --- | --- |
| Classique | `selberg_four_conditions` | `selberg_stabilizer_unconditional` |
| Étendue | `extendedSelberg_four_conditions` | `extendedSelberg_stabilizer` |

Les quatre conditions expriment (a) le caractère standard du morphisme, (b) la préservation de la classe, (c) l’existence d’un demi-plan commun de convergence absolue pour toutes les séries transformées de la classe et (d) l’existence d’un tel demi-plan pour toutes les translations verticales d’une même fonction L de Dirichlet primitive non principale.

La preuve de (d) vers (a) utilise la sous-série aux puissances d’un premier, la convergence d’une série géométrique et l’argument complexe. Une borne uniforme sur l’image du cercle, appliquée aux puissances d’un point et de son inverse, impose la norme 1. Pour démontrer le lemme 3.2, on considère ensuite (x+i)/(x−i) pour x réel. Sa norme est 1. Les distances aux points i et −i montrent que l’image de x est réelle. L’unicité de l’endomorphisme de ℝ détermine alors les deux possibilités sur ℂ.

## Pourquoi le coefficient d’indice zéro est libre

[Les définitions sur ℕ+](SelbergPositive.lean) permettent de partir directement de la série du manuscrit. Dans l’espace de noms `SelbergRigidity.Positive`, `mem_selberg_iff` et `mem_extended_iff` prouvent les deux équivalences d’appartenance par restriction à $n\ge1$. Deux suites qui diffèrent seulement en zéro donnent la même série. Les équivalences `selbergQuotient` et `extendedQuotient` identifient chaque quotient à sa classe sur ℕ+.

La preuve déduit $a_1=1$ et $b_p=a_p$ de [l’identité eulérienne](SelbergPositiveEuler.lean) et traite les points exceptionnels de l’équation fonctionnelle par prolongement. [La rigidité sur ℕ+](SelbergPositiveRigidity.lean) vaut pour les deux conventions de classe étendue, avec ou sans la série identiquement nulle. Le [guide de lecture](docs/SelbergBridge.md#équivalence-avec-les-séries-indexées-par-les-entiers-positifs) explique la distinction entre la série nulle et la coordonnée $a_0$.

## Portée

| Passage de l’article | Ce que Lean vérifie dans ce dépôt |
| --- | --- |
| Lemme 3.2 et théorème 3.1 (a) ↔ (d) | Preuves sans hypothèse de continuité. Pour un caractère fixé, un seul point réel de convergence commun à toutes les translations suffit dans le sens de rigidité. |
| Théorème 3.1 (a)–(d), corollaire 3.3 | `four_conditions` donne les équivalences et `stabilizer` caractérise le stabilisateur pour toute famille `S` munie de `ShiftFamily S`. Les trois données sont la stabilité par conjugaison, la convergence absolue sur Re(s)>1 et l’appartenance des translations d’un caractère test. |
| Proposition 4.1 et corollaire 4.2 | Conservation du conducteur, de la primitivité et du monoïde de produits. Deux actions coïncident sur le monoïde si et seulement si elles coïncident sur toutes les racines de l’unité. Chacune des racines non triviales est réalisée par un caractère primitif de conducteur premier. Le test par ajout des translations est démontré. |
| Proposition 5.1 et définition 5.2 | Formules coefficientielles pour les poids pairs et impairs, signe de la racine carrée et multiplicativité. Les motifs de signes de type caractère forment un ensemble dénombrable, et leur complément est indénombrable. |
| Section 6.1 | L’identité locale reliant produit tensoriel et produit des sommes de puissances de paramètres de Satake est démontrée pour deux familles finies. |

## Les trois preuves analytiques du 12 décembre 2026

Le caractère test χ₃ est le caractère non principal modulo 3. Pour tout réel t, `testCharacter_mem_selberg` établit l’appartenance des coefficients de L(s+it,χ₃) à la classe classique. Les trois arguments analytiques des anciens théorèmes conditionnels sont désormais fournis par des preuves.

| Argument | Théorème Lean | Contenu |
| --- | --- | --- |
| `hgrowth` | [`testCharacter_finiteOrder`](DirichletGrowth.lean) | Borne globale exp(C(1 + ‖s‖)²) avec C > 0 |
| `hfe` | [`testCharacter_functionalEquation`](DirichletSelbergFE.lean) | Normalisation gamma de Selberg pour tout t réel |
| `heuler` | [`testCharacter_eulerProduct`](SelbergUnconditional.lean) | [Série logarithmique](DirichletSelbergEuler.lean) absolument convergente sur Re(s) > 1 avec θ = 0 |

Le [détail des preuves](docs/SelbergBridge.md) explique le passage d’une famille test à chaque classe et les conventions à examiner lors d’une relecture indépendante. Les quatre fichiers Lean du commit `b995146` restent inchangés.

**Autres limites.** L’identification du groupe cyclotomique à Gal(ℚᵃᵇ/ℚ) puis à ℤ̂ˣ, la réalisation de chaque motif de signes par Kummer, les entrées modulaires de Deligne et Shimura, ainsi que les prolongements de la section 6 ne sont pas démontrés ici. La question 5.4 reste ouverte dans le manuscrit.

## Reproduire

Avec Elan et Git installés, place-toi dans le dépôt et exécute les commandes suivantes. Le premier lancement utilise Internet pour le compilateur et les dépendances. Lean est fixé à la version 4.19.0 et le manifeste fixe les révisions de mathlib et de ses dépendances.

```sh
lake exe cache get Mathlib.NumberTheory.PrimesCongruentOne Mathlib.NumberTheory.LSeries.DirichletContinuation Mathlib.NumberTheory.DirichletCharacter.Bounds Mathlib.Data.Real.CompleteField Mathlib.NumberTheory.MulChar.Lemmas Mathlib.Analysis.SpecialFunctions.Complex.LogBounds Mathlib.Analysis.Complex.LocallyUniformLimit Mathlib.NumberTheory.LSeries.Injectivity
lake build
lake env lean -DwarningAsError=true tools/Audit.lean
```

Pour recompiler également chacun des treize modules avec les avertissements traités comme des erreurs, exécute `bash tools/check.sh` après téléchargement du cache. Ce script inclut la construction et l’audit.

[`tools/Audit.lean`](tools/Audit.lean) vérifie 25 signatures et contrôle les dépendances transitives de 235 déclarations. Une dépendance axiomatique autre que `propext`, `Classical.choice` ou `Quot.sound` fait échouer le contrôle.

## Rôle de FLARE

Le module JavaScript original est inclus dans `tools/FLARE.mjs`. Deux recherches se reproduisent avec Node 20 ou plus récent.

```sh
node tools/witness.mjs
node tools/audit-imports.mjs
```

La première recherche minimise le produit du conducteur premier impair et du premier de test distinct, dans l’intervalle entier de 2 à 31. Elle fournit le conducteur 3 et le premier 2. Lean valide les deux nombres et démontre séparément que le produit 6 est minimal même sans limite supérieure. Le témoin intervient dans la preuve de (a) vers (d).

La seconde recherche retire autant d’imports directs que possible parmi les sept lignes candidates, en conservant trois modules de base. Chaque essai est un fichier complet soumis à Lean avec les avertissements traités comme des erreurs. Le certificat se trouve dans `tools/imports.json`. Les dépendances transitives de mathlib sont toujours nécessaires.

</details>
