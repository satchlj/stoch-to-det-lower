# A Lean certificate for the `1.948590306` lower bound

This repository proves, for one explicit probability mass function
`witnessP : Fin 5 × Fin 5 → ℝ`, that

```lean
theorem lower_bound_1948590306 :
    (1948590306 / 1000000000 : ℝ) ≤ T witnessP / tau witnessP
```

It also packages the result without naming the witness:

```lean
theorem exists_lower_bound_1948590306 :
    ∃ p : Fin 5 × Fin 5 → ℝ, IsPMF p ∧
      (1948590306 / 1000000000 : ℝ) ≤ T p / tau p
```

Here `T`, `tau`, `Latent`, `score`, and `IsDet` are David Lorell's definitions,
imported unchanged from
[`DLorell/stoch_to_det#2`](https://github.com/DLorell/stoch_to_det/pull/2) at
commit [`34e3f898`](https://github.com/DLorell/stoch_to_det/commit/34e3f898f114810942e669e5e73866030d784fae).
The `N = 2` soft witness has latent alphabet `Fin 2`.

## Verify

Install `elan`, then run:

```sh
lake build StochToDet1948
lake env lean Verify1948.lean
```

On a warm build, the eight exhaustive shards run concurrently and check all
`2^25` cuts in about one minute. The remaining proof takes a few seconds.

## Certificate

The proof combines an explicit stochastic `Fin 2` latent with an additive dual
certificate for the deterministic optimum. It checks every cut of the `5 × 5`
support using fixed-point integer bounds. Thirteen near-tight cuts are discharged
by exact rational inequalities. Rational interval bounds for logarithms and a
final exact rational comparison connect the computation to the real-valued
definitions.

`StochToDet1948/Implementation.lean` proves that the optimized array checker used
by the exhaustive computation equals the direct finite-sum checker. There are no
`sorry`, `admit`, custom `axiom`, or `implemented_by` declarations in the new
certificate sources.

The exhaustive finite propositions use Lean's `native_decide`; accordingly,
`#print axioms` reports the generated native-decision axioms in addition to
`propext`, `Classical.choice`, and `Quot.sound`. This is a compiler-backed Lean
certificate, not a proof whose final term is checked by the kernel alone.

The proof is split only where compilation benefits from it:

- `Data.lean`, `Certificate.lean`: the witness and dual certificate.
- `Fast.lean`, `Shard0.lean` through `Shard7.lean`: the exhaustive checker.
- `Implementation.lean`, `Coverage.lean`, `Sound.lean`: checker equivalence and
  soundness.
- `LogBounds.lean`, `Numerics.lean`: rational logarithm enclosures.
- `Bound.lean`, `Proof.lean`: the dual bound and final theorem.

The original `stoch_to_det/` tree is retained verbatim so that the theorem is
checked against the exact reference definitions. Its upstream results can still
be verified with `./verify.sh`.
