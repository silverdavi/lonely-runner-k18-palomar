# Lonely runner conjecture (`K = 18` companion): Palomar Registry package

Standalone Lean 4 + Mathlib Lake package formatted for mechanical [`leanprover/comparator`](https://github.com/leanprover/comparator) verification in the [Palomar Registry](https://palomar-registry.org/).

Companion manuscript and certificate archive: [github.com/silverdavi/lonely-runner/tree/k18](https://github.com/silverdavi/lonely-runner/tree/k18) · [doi:10.5281/zenodo.24822931](https://doi.org/10.5281/zenodo.24822931).

## Verified theorems on `Challenge.lean`

All 9 declarations in [`Challenge.lean`](./Challenge.lean) are proved unconditionally in [`Solution.lean`](./Solution.lean) using only `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx` and zero `Lean.ofReduceBool` (`native_decide`):

- `tight_18_325`, `tight_18_343` (`LonelyRunner/K18Numerics.lean`)
- `lrc_pred_prime_iff_heavyPairs` (`LonelyRunner/PrimeTwoLayer.lean`)
- `dyadic_critical_odd_mod4_eq_3`, `dyadic_critical_odd_le_5000`, `dyadic_critical_mixed_ge_19` (`LonelyRunner/DyadicCriticalSplit.lean`)
- `hasLR_of_prime_offset`, `hasLR_of_two_mul_add_three_prime`, `hasLR_punctured_triple_box` (`LonelyRunner/BoundedBeyond2K.lean`)

## Build

```bash
lake exe cache get
lake build Challenge Solution
```

**Author:** David H. Silver · Remiza · [ORCID 0000-0002-3071-304X](https://orcid.org/0000-0002-3071-304X) · MIT License
