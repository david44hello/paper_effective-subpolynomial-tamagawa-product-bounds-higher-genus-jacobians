# Local Indices, Series Subdivision, and Prime-Norm Split for Tamagawa Products — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.09 (December 10, 2026)  
**Paper:** *Effective Subpolynomial Tamagawa Product Bounds for Higher-Genus Jacobians* (14 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25068190 (v1.09: https://doi.org/10.5281/zenodo.25068191)  
**Hexagon:** https://hexagonmath.org/2612.01126

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of three unconditional local,
combinatorial, and analytic-arithmetic engines from *Effective Subpolynomial Tamagawa Product Bounds
for Higher-Genus Jacobians* (`v1.09`):

- **Three standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 70
  lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, 3 deliberate
  statement-side `sorry` placeholders):**
  1. **`Tamagawa.wild_component_index`** (**Theorem 1.4, Steps 2–3**): exact `p`-adic multiplication
     index `[A : mA] = |A[m]| * (p ^ v_p(m))^d` for an abelian group `A` with a finite-index
     subgroup isomorphic to `ℤ_p^d`, and the resulting component-quotient bound
     `|Φ| ≤ |Ψ| * |A[m]| * (p ^ v_p(m))^d` from a surjection `A →+ Φ` and trace relation
     `β ∘ α = m • id`.
  2. **`Tamagawa.series_tree_count`** (**Lemma 3.2, subdivision and cardinal estimates**): exact
     matroid basis count `∑_{T base} ∏_{e ∉ T} l(e)` under arbitrary positive series subdivision
     `seriesExpansion M l`, and the stable-genus upper bound `≤ 2^(3g-3) * max(1, ∑ l)^g` when
     `|E| ≤ 3g - 3` and `M✶.eRank ≤ g`.
  3. **`Tamagawa.wigert_prime_norm_bound`** (**Proposition 4.1, Step 2**): local-to-global
     prime-norm split over actual finite places of a number field `K` of degree `≤ D`, deriving the
     exact printed bound `log (∏_{v ∈ S} c(v)) ≤ C * (M / log M) + (exp 9 / 9) * C` with exact
     constant `C = (2 + D/9) * log B + 2g + g*D*(1 + log(1/log 2)/9)`.
- **Supporting unconditional modules (`lean/Tamagawa/`):** prove `wild_base_change_factor`
  (**Theorem 1.4**, final factor), `stable_edge_counts` (**Lemma 3.2**, stability edge/vertex/cycle
  count), and `split_node_equation`, `hyperelliptic_unit_root`, `split_component_group`
  (**Theorem 1.3**, Step 1 formal Hensel lift, `p`-adic factorial square root, and degree-zero
  cokernel `≃+ ℤ/2ℤ`).
- **Isolated `UNREFEREED` companion (`lean/Tamagawa/Companion/BMY.lean`, NEVER imported by
  `Tamagawa.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):** states the announced
  arithmetic Bogomolov–Miyaoka–Yau thickness inequality as an explicit named `Prop` interface
  (`ArithmeticBMYInput`, zero Lean axioms) and proves `product_from_bmy` conditionally.

All proof modules (`Tamagawa.lean`, `Tamagawa/*`, `RegistrySolution.lean`) build with **zero
`sorry`, zero custom Lean axioms, and zero `native_decide`**, depending strictly on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is
statement-side Comparator scaffolding containing three deliberate `sorry` placeholders.

**Not formalized in Lean:** Full geometric statements (**Theorems 1.1, 1.3, and 1.4**, **Corollary
1.2**, **Lemma 3.1**), including Néron models, stable reduction, Raynaud's component-group
comparison, bad-locus identification, and the global sharpness lower bound for the hyperelliptic
Jacobian family.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`Tamagawa/`), isolated conditional companion (`Tamagawa/Companion/`),
  standalone Palomar challenge and solution (`RegistryChallenge.lean`, `RegistrySolution.lean`),
  `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, `SupportingAxioms.lean`, claim map
  (`CLAIM_MAP.tsv`), proof notes (`AUDIT_NOTES.md`, `WHAT_TO_READ.md`), and verification script
  (`scripts/check.sh`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
