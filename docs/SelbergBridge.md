# De la famille test à la classe de Selberg

État vérifié le 11 décembre 2026. Base GitHub : `1987c15bd459feb399d67a1a5d18a4452f439dd1`.
Lean 4.19.0 ; mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

## Résultat et limite

L'interface `ShiftFamily` a maintenant une instance concrète inconditionnelle.
Les classes de Selberg classique et étendue sont définies par leurs axiomes
analytiques et leur stabilité par conjugaison est démontrée. **L'inclusion de la
famille test dans ces classes reste conditionnelle.** Aucun résultat de ce
changement ne prétend avoir achevé cette inclusion.

Les théorèmes conditionnels sont eux-mêmes compilés. Cela vérifie l'implication
à partir de leurs hypothèses ; cela ne vérifie pas ces hypothèses. Aucun énoncé
expérimental n'est introduit comme axiome.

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

Le résultat de FLARE déjà présent dans le dépôt, (q,p)=(3,2), est réutilisé.
`node tools/witness.mjs` a reproduit le produit minimal 6, avec 21 évaluations
et un écart de certification nul. Sa validité et sa minimalité globale restent
vérifiées séparément par Lean. FLARE n'est pas présenté comme une preuve des
obligations analytiques restantes.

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

## Obligations analytiques résiduelles

`selberg_four_conditions_of_dirichlet` réduit l'application aux trois arguments
ci-dessous. `extendedSelberg_four_conditions_of_dirichlet` n'utilise que les deux
premiers.

| Argument Lean | Contenu exact à démontrer | Limite de ce qui compile déjà |
| --- | --- | --- |
| `hgrowth : FiniteOrder testCharacter.LFunction` | Une majoration globale de croissance pour L(s,χ₃). La translation de cette borne est déjà prouvée. | La continuation entière ne donne pas l'ordre fini. Aucun théorème prêt à l'emploi pour cette borne n'a été trouvé dans les modules LSeries de la révision fixée. |
| `hfe : ∀ t, SelbergFunctionalEquation (shiftedLFunction testCharacter t)` | Convertir l'équation native de mathlib en les données gamma de Selberg : conjugaison de la fonction duale, normalisation du conducteur et des facteurs π, norme 1 du nombre racine. | `shiftedCompletedLFunction_one_sub` est prouvé mais n'a pas encore le type de cet argument. |
| `heuler : ∀ t, SelbergEulerProduct (shift testCharacter t) (shiftedLFunction testCharacter t)` | Construire b(p^k)=χ₃(p)^k p^(−ikt)/k, nul ailleurs ; prouver support, borne avec θ=0, sommabilité et identité exponentielle. | Un `HasProd` des facteurs locaux ne construit pas encore la série logarithmique indexée par les entiers. |

La normalisation gamma attendue est r=1, λ=1/2, μ=(a+it)/2, Q=√(3/π), où a est
la parité du caractère. Si ε est son nombre racine, le nombre racine translaté
pour cette normalisation est ε Q^(−2it). Ces paramètres sont une piste pour
`hfe`, **pas des données certifiées par le code actuel**. Le signe opposé −t du
côté dual est en revanche vérifié dans le théorème natif translaté.

Pour `heuler`, mathlib fournit aussi `DirichletCharacter.LSeries_eulerProduct_exp_log`,
exprimé comme exponentielle d'une somme de logarithmes sur les nombres premiers.
Il reste à développer les logarithmes locaux et à réindexer la double somme
par les puissances de premiers, avec justification de la sommabilité absolue.

L'inclusion visée concerne uniquement les translations d'une fonction L
primitive non principale. On ne suppose pas que toute la classe de Selberg est
stable par translation verticale : un pôle en 1 serait déplacé.

## Vérification

Les quatre modules du projet sont inclus dans `lake build`. Les commandes
complètes sont dans le README. Les modules sont aussi vérifiés avec
`-DwarningAsError=true`. `tools/Audit.lean` inspecte les axiomes transitifs des
déclarations publiques, y compris les instances concrètes et les théorèmes
conditionnels.

Les seules dépendances axiomatiques admises par le contrôle sont celles
standards de Lean : `propext`, `Classical.choice` et `Quot.sound`.
Il n'y a pas de `sorry`, `admit`, `sorryAx` ou axiome analytique ajouté.

La compilation ne constitue ni une évaluation indépendante de l'article,
ni une preuve des trois arguments encore demandés par l'application classique.
