# An explicit Wigert-type product bound over finite places of a number field

**Dave Goel** · Lean 4.35.0 and Mathlib v4.35.0

The sole Comparator target is `Tamagawa.wigert_prime_norm_bound`. It gives the numerical estimate in Proposition 4.1, Step 2 of [*Effective Subpolynomial Tamagawa Product Bounds for Higher-Genus Jacobians*, v1.09](https://doi.org/10.5281/zenodo.25068191). The estimate converts local polynomial bounds and one weighted sum into an explicit bound for the product.

Let `K` be a number field of degree at most `D` over the rationals. Take any finite set `S` of finite places, including the empty set. Write `N(v)` for the absolute norm of the prime ideal at `v`. All logarithms are natural.

Let `g` and `D` be nonnegative integers and let `B ≥ 1` and `M ≥ 3` be real numbers. The functions `t` and `c` take nonnegative integer values. In particular, `t(v)` can be zero. Assume

```text
∑ over v in S of (1 + t(v)) log N(v) ≤ M
0 < c(v) ≤ B max(1, t(v))^g for every v in S.
```

Then

```text
C = (2 + D/9) log B + 2g + gD (1 + log(1/log 2)/9)
log (∏ over v in S of c(v)) ≤ C (M/log M) + exp(9) C/9.
```

The paper derives the two numerical hypotheses for Jacobians. The full geometric proposition, the global Tamagawa bound and the sharpness construction remain outside the formalization. The local index and matroid subdivision theorems remain supporting library results. A separate companion uses an unrefereed arithmetic Bogomolov–Miyaoka–Yau input. The compared proof is independent of that input.

## Reading and checking the proof

- [Proof of the estimate](lean/Tamagawa/Wigert.lean) and [finite-place count](lean/Tamagawa/PlaceLabels.lean)
- [How to verify](lean/README.md#how-to-verify) and [proof guide](lean/WHAT_TO_READ.md)
- [Comparison statement](lean/RegistryChallenge.lean), [solution imports](lean/RegistrySolution.lean) and [claim map](lean/CLAIM_MAP.tsv)
- [Paper record](https://doi.org/10.5281/zenodo.25068190) and [Hexagon](https://hexagonmath.org/2612.01126)

The independent challenge has one deliberate statement placeholder. The proof library and solution contain no proof placeholders or custom Lean axioms.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE). See also [NOTICE](NOTICE).
