# Lean certificates for the `N = 2` lower bound

This repository proves the exact lower bound

```lean
theorem exists_lower_bound_1960073002187 :
    ∃ p : Fin 12 × Fin 12 → ℝ, IsPMF p ∧
      (1960073002187 / 1000000000000 : ℝ) ≤ T p / tau p
```

as `StochToDet1960.exists_lower_bound_1960073002187`.  In decimal notation,
the certified constant is `1.960073002187`.  The development also proves the
round-number corollary at `1.96` and retains the earlier `5 × 5` certificate at
`1.948590306`.

Here `T`, `tau`, `Latent`, `score`, and `IsDet` are David Lorell's definitions,
imported unchanged from
[`DLorell/stoch_to_det#2`](https://github.com/DLorell/stoch_to_det/pull/2) at
commit [`34e3f898`](https://github.com/DLorell/stoch_to_det/commit/34e3f898f114810942e669e5e73866030d784fae).
The soft witnesses use latent alphabet `Fin 2`.

## Verify `1.960073002187`

Install `elan`, then run from the repository root:

```sh
./verify1960.sh
```

The script builds the memory-heavy certificate modules sequentially, builds
the final theorem, runs `assert_no_sorry`, and prints its axiom dependencies.
Each large checker uses roughly 2.5 GB with Lean `v4.33.0-rc2`; a fully
parallel clean build is therefore intentionally avoided.

The expected axiom report contains Lean's standard generated
`ofReduceBool`/`native_decide` witnesses for the finite computations, together
with the usual Mathlib axioms.  It must not contain `sorryAx`.  This is a
compiler-backed Lean certificate rather than a proof whose entire final term
is reduced by the kernel alone.

## The `12 × 12` certificate

The witness in `StochToDet1960/Data.lean` is rational with denominator `2^48`.
The soft side is bounded by a rational entropy certificate.  The hard side is
proved using an additive dual price:

- masks of mass at most `1/4` are handled by an analytic information
  inequality;
- masks from mass `1/4` through `1` are covered by 150 tangent intervals;
- exact fixed-point LP duals and branch-and-bound trees certify every interval
  and corner condition in Lean.

The generated LP data use a compact decimal encoding.  Lean decodes each
certificate, checks the dual inequalities using `native_decide`, and checks
the array lengths, interval endpoints, corner fields, and complete coverage.
A decoding failure therefore cannot make the proof pass vacuously.

The main files are:

- `StochToDet1960/Data.lean`, `Numerics.lean`: witness and entropy bounds;
- `LPCertificate*.lean`, `LPCoverage*.lean`: exact dual data and coverage;
- `LPCore.lean`, `LPSound.lean`: checker and soundness;
- `ProofBase.lean`, `Proof.lean`: analytic bridge and final theorem;
- `Verify1960.lean`, `verify1960.sh`: reproducible no-sorry verification.

## Earlier certificates

The `1.948590306` theorem remains available as
`StochToDet1948.exists_lower_bound_1948590306`.  Verify it with:

```sh
lake build StochToDet1948
lake env lean Verify1948.lean
```

The original `stoch_to_det/` tree is retained verbatim so that both lower
bounds are checked against the exact reference definitions.  Its upstream
results can still be verified with `./verify.sh`.
