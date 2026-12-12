# An explicit Wigert-type product bound over finite places of a number field

**Author** Dave Goel

The one compared theorem, [`Tamagawa.wigert_prime_norm_bound`](Tamagawa/Wigert.lean), covers the numerical part of [Proposition 4.1, Step 2](https://doi.org/10.5281/zenodo.25068191).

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

## How to verify

With the pinned Lean and Mathlib v4.35.0 and a Linux environment supporting the Comparator sandbox, run these commands from the `lean` directory.

```sh
bash scripts/check.sh
lake comparator --config=comparator.json
```

The first command checks the statement hashes, builds the project and inspects kernel dependencies. [PrintAxioms.lean](PrintAxioms.lean) checks the single compared theorem. [SupportingAxioms.lean](SupportingAxioms.lean) checks eight other declarations, including the conditional companion. The check fails if a requested report is missing or uses an axiom outside Lean's standard three.

The second command compares [RegistryChallenge.lean](RegistryChallenge.lean) with [RegistrySolution.lean](RegistrySolution.lean). Expect one intentional `sorry` warning in the challenge. The solution and proof library contain no `sorry`, custom axioms or `native_decide`. See the [proof guide](WHAT_TO_READ.md), [claim map](CLAIM_MAP.tsv) and [proof notes](AUDIT_NOTES.md).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).
