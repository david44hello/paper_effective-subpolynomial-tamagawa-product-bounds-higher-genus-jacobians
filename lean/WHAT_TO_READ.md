# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements correspond to the frozen `v1.09`
manuscript (*Effective Subpolynomial Tamagawa Product Bounds for Higher-Genus Jacobians*, Dave Goel,
December 10, 2026, 14 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All `3` declarations in `comparator.json` are **100% unconditional**, checked with exact definition
matching (`"definition_names": []`), and depend strictly on Mathlib and Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`Tamagawa.wild_component_index`** (**Theorem 1.4, Steps 2–3**, `thm:wild-bc`, proved in
   `Tamagawa/LocalIndex.lean`):
   - For an abelian group `A` containing a finite-index subgroup `U ≃+ (Fin d → ℤ_[p])` (`p` prime)
     and `m > 0`, proves the exact multiplication index
     `(nsmulAddMonoidHom m).range.index = Nat.card (nsmulAddMonoidHom m).ker * (p ^ padicValNat p m)^d`,
     and given a surjection `A →+ Φ` and maps `α : Φ →+ Ψ`, `β : Ψ →+ Φ` with `β (α x) = m • x`,
     proves `Nat.card Φ ≤ Nat.card Ψ * (Nat.card μ.ker * (p ^ padicValNat p m)^d)`.
2. **`Tamagawa.series_tree_count`** (**Lemma 3.2, subdivision and cardinal estimates**,
   `lem:kirchhoff`, proved in `Tamagawa/Subdivision.lean`):
   - For any finite matroid `M` on `E` and positive edge lengths `l : E → ℕ`, defines the series
     expansion `seriesExpansion M l := (M✶.comap Sigma.fst)✶` and proves the exact weighted basis
     count `∑_{T base} ∏_{e ∉ T} l(e)` together with the stable-genus bound
     `≤ 2^(3*g - 3) * (max 1 (∑ e, l e))^g` whenever `Fintype.card E ≤ 3*g - 3` and `M✶.eRank ≤ g`.
3. **`Tamagawa.wigert_prime_norm_bound`** (**Proposition 4.1, Step 2**, `prop:uncond-global`,
   proved in `Tamagawa/Wigert.lean` via `Tamagawa/PlaceLabels.lean`):
   - Over actual finite places `S : Finset (FinitePlace K)` of a number field `K` of degree `≤ D`,
     with `1 ≤ B`, `3 ≤ M`, weighted budget `∑ (1 + t v) * log N(v) ≤ M`, and pointwise local
     bounds `0 < c v ≤ B * max(1, t v)^g`, proves the exact printed Wigert prime-split estimate
     `log (∏_{v ∈ S} c v) ≤ C * (M / log M) + (exp 9 / 9) * C` with
     `C = (2 + D/9) * log B + 2*g + g*D*(1 + log(1/log 2)/9)`.

## 2. Supporting Unconditional Modules & Isolated `UNREFEREED` Companion

- **Supporting unconditional declarations** (probed in `SupportingAxioms.lean`):
  - `Tamagawa/LocalIndex.lean`: `wild_base_change_factor` (**Theorem 1.4**, final torsion factor);
  - `Tamagawa/StableData.lean`: `stable_edge_counts` (**Lemma 3.2**, stable dual-graph counts
    `≤ 2g - 2` vertices, `≤ 3g - 3` edges, cycle rank `≤ g`);
  - `Tamagawa/SplitNode.lean` & `Tamagawa/TwoComponents.lean`: `split_node_equation`,
    `hyperelliptic_unit_root`, `split_component_group` (**Theorem 1.3**, Step 1 formal Hensel
    lift, `p`-adic factorial square root, and degree-zero cokernel `≃+ ℤ/2ℤ`).
- **Isolated `UNREFEREED` companion** (`Tamagawa/Companion/BMY.lean`, **NEVER imported** by
  `Tamagawa.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):
  - Declares zero Lean axioms; encodes the announced arithmetic Bogomolov–Miyaoka–Yau thickness
    clause as an explicit named `Prop` interface (`ArithmeticBMYInput`) and proves
    `product_from_bmy` conditionally.

## 3. Not Formalized

- Full geometric **Theorems 1.1, 1.3, and 1.4**, **Corollary 1.2**, and **Lemma 3.1** (Néron models,
  stable reduction, Raynaud's component-group comparison, bad-locus identification, and the global
  sharpness asymptotic lower bound for the hyperelliptic Jacobian family).

## 4. Verification

See `scripts/check.sh`, `PrintAxioms.lean`, `SupportingAxioms.lean`, `CLAIM_MAP.tsv`, and
`AUDIT_NOTES.md`. Independently verified from a clean cold checkout on Lean `4.35.0` / Mathlib
`v4.35.0` with zero code defects, zero errors, and zero warnings:

- **Cold `bash scripts/check.sh`:** `Build completed successfully (3921 jobs)`, `0` errors and `0`
  warnings across all `10` zero-sorry proof modules (`RegistryChallenge` `3662` jobs with the exact
  `3` deliberate statement-side `sorry` placeholders).
- **Kernel axiom audits:** `PrintAxioms.lean` (`3/3` Comparator targets), `SupportingAxioms.lean`
  (`6/6` supporting declarations), and an independent all-declarations axiom probe (`10/10` public
  results including `Tamagawa.place_labels`, `Tamagawa.split_component_group`, and isolated
  `Tamagawa.Companion.product_from_bmy`) all report strictly standard axioms
  (`[propext, Classical.choice, Quot.sound]`, zero unpermitted axioms).
- **Independent `leanchecker` `.olean` replay:** `8/8` leaf modules accepted.
- **Sandboxed `bwrap` `lake comparator` suite (`4/4` PASS, `7/7` kernels, all `3` targets):**
  - Standard (`3,853` jobs): `Your solution is okay!` (Lean default kernel).
  - External standalone `nanoda 0.4.32`: `Your solution is okay!`.
  - Paranoid (`--paranoid`): `Your solution is okay!` across all `6/6` bundled kernels (`Lean
    paranoid`, `lean4lean` `49,929` declarations, `nanoda`, `con-leche --verified` `49,932`
    declarations, `con-ron --verified` `49,932` declarations, and `Lean default`).
  - Negative control (mutating `2^(3*g-3)` to `2^(3*g-2)` in `Tamagawa.series_tree_count` inside
    `RegistryChallenge.lean`): rejected cleanly (`exit 1`, statement mismatch on
    `Tamagawa.series_tree_count`).
