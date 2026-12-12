# Reading the prime-norm estimate

**Author** Dave Goel

## The compared theorem

[RegistryChallenge.lean](RegistryChallenge.lean) states just `Tamagawa.wigert_prime_norm_bound`, the numerical part of Proposition 4.1, Step 2. In [the v1.09 paper](https://doi.org/10.5281/zenodo.25068191), page 9 gives the constant and the right side of (14). Pages 10–11 contain the prime-norm argument. The theorem is proved in [Tamagawa/Wigert.lean](Tamagawa/Wigert.lean).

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

## Why the estimate holds

Set `X = M + exp(9)`. Divide the places at the threshold `X/(log X)²`. For the small norms the key point is that the field degree controls the number of places above each rational prime. [PlaceLabels.lean](Tamagawa/PlaceLabels.lean) uses Mathlib's ramification and inertia degree sum to label each place by its prime and one of at most `D` positions. This bounds the number of small places by `D X/(log X)²`.

For larger norms, `log N(v)` is at least half of `log X`. The weighted budget controls the summed contribution. The proof combines the two estimates and uses `log X > 9` and `log X > log M` to obtain the stated additive term.

In the application, the paper obtains a weighted sum at most `M − 3`. The numerical theorem only needs the bound `M`. It takes the local bound and the budget as hypotheses and permits any natural exponent. The identification of the factors with Tamagawa numbers and the geometric proof of those hypotheses remain in the paper.

## Other library results

[RegistrySolution.lean](RegistrySolution.lean) imports the proof along with the local-index and series-subdivision modules. Only the prime-norm theorem appears in [comparator.json](comparator.json). The full [claim map](CLAIM_MAP.tsv) and [notes](AUDIT_NOTES.md) distinguish those supporting calculations from the geometric applications.

[The separate companion](Tamagawa/Companion/BMY.lean) imports `Tamagawa.Wigert` and applies the prime-norm estimate to a conditional transfer. That transfer assumes the unrefereed arithmetic input `ArithmeticBMYInput` and additional local and transfer hypotheses. The dependency runs in one direction. The estimate uses none of those inputs, and neither comparison module imports the companion. The three standard axioms in a kernel report do not discharge an explicit hypothesis.

## Verification results

The clean Lean 4.35.0 build passed. All nine axiom reports listed only Lean's standard axioms. Comparator accepted `wigert_prime_norm_bound` in standard, external NanoDa 0.4.32 and paranoid modes.

All seven library export checker runs passed typechecking. The runs used Lean 4.35.0 in default and paranoid modes, lean4lean in import mode, con-leche and con-ron in verified mode, bundled NanoDa and standalone NanoDa 0.4.32. The two NanoDa runs used one implementation. Both reported an error while printing axioms. The separate axiom probes succeeded.

See [How to verify](README.md#how-to-verify) for the build, dependency reports and sandbox comparison.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).
