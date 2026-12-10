# Local indices, tree counts and the Wigert bound for Tamagawa products

This Lean library formalizes three unconditional results used in *Effective Subpolynomial Tamagawa Product Bounds for Higher-Genus Jacobians*.

- **Theorem 1.4, group-index calculation.** Let A be an abelian group with a finite-index subgroup isomorphic to d copies of the p-adic integers. Multiplication by a positive integer m has index |A[m]| times the d-th power of the p-part of m. If a finite quotient of A maps to another finite group and the return map has composite multiplication by m, the source quotient’s order is bounded by that index times the target order.
- **Lemma 3.2, subdivision count.** For a finite matroid, replacing each element by a series class of positive length gives exactly the sum, over its bases, of the products of the lengths of all omitted elements. With at most 3g−3 elements and dual rank at most g, the count is bounded by 2^(3g−3) times the g-th power of the total length, with the total replaced by 1 when necessary. This is the combinatorial formula for the stable dual graph in the paper.
- **Proposition 4.1, prime-norm split.** On any finite set of finite places of a number field, the local polynomial bounds and the weighted thickness budget imply the printed global bound with its explicit C₀ and additive exp(9) C₀ / 9. The proof derives the count of small places from the field degree.

The arithmetic BMY input is an isolated UNREFEREED proposition. It enters the passage from a bound involving both the radical and thickness to one involving the radical and field discriminant. None of the three compared declarations uses that input. The geometric construction of the stable model and Néron maps, the identification of the geometric component group with a graph Jacobian, and the full family sharpness theorem require additional formalization.

Run `scripts/check.sh` with the pinned Lean and Mathlib v4.35.0 to build the library and audit the named declarations (`PrintAxioms.lean` and `SupportingAxioms.lean`). The standalone challenge (`RegistryChallenge.lean`, 70 lines) has three deliberate statement-side `sorry` placeholders; all proof modules (`Tamagawa.lean`, `Tamagawa/*`, `RegistrySolution.lean`) have zero `sorry` and zero custom axioms. The standard sandbox comparison is `lake comparator --config=comparator.json`. See [WHAT_TO_READ.md](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv), and [AUDIT_NOTES.md](AUDIT_NOTES.md) for coverage and proof details.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
