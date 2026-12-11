# Actions galoisiennes coefficient par coefficient

Formalisation Lean 4 des résultats de Sylvain Julien sur la rigidité des translations verticales de fonctions L. L’article est daté du 3 décembre 2026. [Manuscrit sur Academia.edu](https://www.academia.edu/182718657/COEFFICIENTWISE_GALOIS_ACTIONS_ON_THE_SELBERG_CLASS_RIGIDITY_FROM_VERTICAL_SHIFTS)

## Résultat central

Pour un morphisme d’anneaux unitaire de ℂ dans ℂ, Lean démontre l’équivalence entre les conditions (a) et (d) du théorème 3.1. La première signifie que le morphisme est l’identité ou la conjugaison. La seconde porte sur la convergence absolue, dans un même demi-plan, des séries obtenues en appliquant ce morphisme aux coefficients de toutes les translations verticales d’une fonction L de Dirichlet primitive non principale. Les termes, la convergence, les caractères et les nombres complexes sont ceux de mathlib. Le théorème se nomme `standard_iff_shift_halfPlane`. Il vaut en particulier pour tout automorphisme de corps de ℂ.

La preuve de (d) vers (a) utilise la sous-série aux puissances d’un premier, la convergence d’une série géométrique et l’argument complexe. Une borne uniforme sur l’image du cercle, appliquée aux puissances d’un point et de son inverse, impose la norme 1. Pour démontrer le lemme 3.2, on considère ensuite (x+i)/(x−i) pour x réel. Sa norme est 1. Les distances aux points i et −i montrent que l’image de x est réelle. L’unicité de l’endomorphisme de ℝ détermine alors les deux possibilités sur ℂ.

## Portée

| Passage de l’article | Ce que Lean vérifie dans ce dépôt |
| --- | --- |
| Lemme 3.2 et théorème 3.1 (a) ↔ (d) | Preuves sans hypothèse de continuité. Pour un caractère fixé, un seul point réel de convergence commun à toutes les translations suffit dans le sens de rigidité. |
| Théorème 3.1 (a)–(d), corollaire 3.3 | `four_conditions` donne les équivalences et `stabilizer` caractérise le stabilisateur pour toute famille `S` munie de `ShiftFamily S`. Les trois données sont la stabilité par conjugaison, la convergence absolue sur Re(s)>1 et l’appartenance des translations d’un caractère test. |
| Proposition 4.1 et corollaire 4.2 | Conservation du conducteur, de la primitivité et du monoïde de produits. Deux actions coïncident sur le monoïde si et seulement si elles coïncident sur toutes les racines de l’unité. Chacune des racines non triviales est réalisée par un caractère primitif de conducteur premier. Le test par ajout des translations est démontré. |
| Proposition 5.1 et définition 5.2 | Formules coefficientielles pour les poids pairs et impairs, signe de la racine carrée et multiplicativité. Les motifs de signes de type caractère forment un ensemble dénombrable, et leur complément est indénombrable. |
| Section 6.1 | L’identité locale reliant produit tensoriel et produit des sommes de puissances de paramètres de Satake est démontrée pour deux familles finies. |

## Raccord analytique vérifié le 11 décembre 2026

`DirichletShiftFamily.lean` construit **une instance concrète sans hypothèse analytique restante** : `dirichletShiftFamily`. Son caractère test est primitif non principal modulo 3, avec le premier de test 2. La famille est la plus petite famille stable par conjugaison contenant toutes les translations de ce caractère. `dirichlet_four_conditions` et `dirichlet_stabilizer` sont donc des applications inconditionnelles du noyau abstrait.

`DirichletShiftAnalysis.lean` identifie les séries translatées aux fonctions L de mathlib et démontre leur continuation entière, la borne de Ramanujan, le produit eulérien et l’équation fonctionnelle translatée dans la normalisation de mathlib.

`SelbergClass.lean` donne les axiomes explicites des classes classique et étendue, y compris l’ordre fini et le produit eulérien logarithmique pour la classe classique. Leur stabilité par conjugaison est démontrée. Le transfert final à Selberg est **encore conditionnel** : `selberg_four_conditions_of_dirichlet` demande une borne d’ordre fini pour la fonction test non translatée, l’équation fonctionnelle dans la normalisation de Selberg pour ses translations, et le développement logarithmique du produit eulérien. Pour la classe étendue, les deux premières obligations suffisent. Ces obligations ne sont ni des axiomes globaux ni des `sorry` : ce sont des arguments explicites des théorèmes conditionnels.

Le [bilan détaillé](docs/SelbergBridge.md) indique les déclarations de mathlib utilisées, les preuves compilées, les conventions analytiques et les obligations résiduelles. L’inclusion complète des fonctions de test dans la classe de Selberg n’est pas encore revendiquée.

**Autres limites.** L’identification du groupe cyclotomique à Gal(ℚᵃᵇ/ℚ) puis à ℤ̂ˣ, la réalisation de chaque motif de signes par Kummer, les entrées modulaires de Deligne et Shimura, ainsi que les prolongements de la section 6 ne sont pas démontrés ici. La question 5.4 reste ouverte dans le manuscrit.

## Reproduire

Avec Elan et Git installés, place-toi dans le dépôt et exécute les commandes suivantes. Le premier lancement utilise Internet pour le compilateur et les dépendances. Lean est fixé à la version 4.19.0 et le manifeste fixe les révisions de mathlib et de ses dépendances.

```sh
lake exe cache get Mathlib/NumberTheory/PrimesCongruentOne.lean Mathlib/NumberTheory/LSeries/DirichletContinuation.lean Mathlib/NumberTheory/DirichletCharacter/Bounds.lean Mathlib/Data/Real/CompleteField.lean
lake build
lake env lean -DwarningAsError=true SelbergRigidity.lean
lake env lean -DwarningAsError=true DirichletShiftFamily.lean
lake env lean -DwarningAsError=true DirichletShiftAnalysis.lean
lake env lean -DwarningAsError=true SelbergClass.lean
lake env lean tools/Audit.lean
```

Le dernier contrôle affiche les axiomes transitifs de chaque théorème public.

## Rôle de FLARE

Le module JavaScript original est inclus dans `tools/FLARE.mjs`. Deux recherches se reproduisent avec Node 20 ou plus récent.

```sh
node tools/witness.mjs
node tools/audit-imports.mjs
```

La première recherche minimise le produit du conducteur premier impair et du premier de test distinct, dans l’intervalle entier de 2 à 31. Elle fournit le conducteur 3 et le premier 2. Lean valide les deux nombres et démontre séparément que le produit 6 est minimal même sans limite supérieure. Le témoin intervient dans la preuve de (a) vers (d).

La seconde recherche retire autant d’imports directs que possible parmi les sept lignes candidates, en conservant trois modules de base. Chaque essai est un fichier complet soumis à Lean avec les avertissements traités comme des erreurs. Le certificat se trouve dans `tools/imports.json`. Les dépendances transitives de mathlib sont toujours nécessaires.
