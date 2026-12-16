# The radical large sieve in Lean 4

All declarations are in `RadicalSieve`. The development proves the implication from `TruncatedVojtaMovingTargets` to Theorem 1 and the positive estimates in Corollaries 2–4 of the companion paper. The premise is a proposition passed explicitly as `hV` to every main theorem. No additional axioms are declared.

## Boundary of the result

The geometric deduction from truncated Vojta, or from [Theorem A of the pinned preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L284), is the paper proof in §1.1. Its input file has Git blob `4db3eaad8ae5815550a79cc4557238422d28d919`. There is no scheme-level formalization here. The exclusion of the other polynomial families is the separate result of [Baier, Corrigan, Lynch and Zhao, Corollary 2](https://arxiv.org/abs/2611.38704). The formalized polynomial result proves the upper bound for **every** integral polynomial of the indicated rational form.

The exact statement of the affine premise is in `Radical/Base.lean`. Its polynomial is chosen before the primitive points. The variables encode the first coordinate followed by the moving targets. The maximum height uses real absolute values. The radical is the product of distinct prime divisors with value zero at zero. Every occurrence under a logarithm in the premise has a nonzero argument under the displayed conditions.

* `affine_interface_exact` independently expands the coordinate and height notation by definitional equality.
* `admissible_unbounded` proves that, for every nonzero exceptional polynomial and any prescribed height, some larger primitive input with all denominators one satisfies every nonvanishing condition. This checks the domain. It does not establish the height inequality itself.
* `signal_interval`, `energy_interval` and `modulus_exact` recover the inclusive integer interval from the internal zero-based indexing. The coefficient sequence is a function on all integers, restricted by the finite sum. `polynomial_exact` checks the positivity filter and multiplicities. `full_exact` states the prime-power condition, vacuous at one.

## Main declarations

| Declaration | Meaning |
|---|---|
| `radical_large_sieve` | The coefficient of the length term is uniform in the denominator and radical cutoffs. |
| `zhao_power_moduli_large_sieve` | Every positive integer exponent. Coprimality is tested against the base. |
| `h_full_large_sieve` | The same constant at fixed precision works for all positive integer exponents. |
| `linear_power_poly_large_sieve` | The coefficient inequality, boundedness of the set of ratios, and the supremum bound for each positive-leading-coefficient member of the exceptional class. |

## Proof map

| Part | Modules in `Radical/` |
|---|---|
| Integer arithmetic, input, total-degree grid bound, nonempty domain, logarithmic comparison and row bound | Numbers, Base, Grid, Domain, Magnitude, Rows |
| Shortest vector in a finite box, Gauss reduction, parity and dyadic adjustment, common primitive pair, scale bounds | Plane, Basis, Mark, Scale |
| Reduced fractions and arbitrary integral translates, circular clusters and arc covering | Fractions, Cluster, Arcs |
| Exponentials, finite Parseval, the fundamental theorem of calculus, weighted square inequality, sampling | Tones, Parseval, Variation, Sampling |
| The estimates and statement checks | Main, Powers, NormalForm, PolyValues, Polynomial, Audit |

The formal grid proof uses a univariate slice at a point of nonvanishing to control the first coordinate. The formal covering uses at most one plus the floor of the scale divided by the length parameter. Cells are left-open and right-closed, including for length parameter one. For the polynomial normalization the formal proof uses Bézout on the two coprime powers obtained at zero and one. These choices give the same estimates as the paper.

## Replay

Use PowerShell 7, Lean 4.24.0 and Mathlib v4.24.0. The default command reads the existing sibling setup and the local same-version cache supplement. It works offline. All build files go to a fresh directory in the parent project's `work/` folder. The verifier writes only local build outputs, a check log and the manifest.

```powershell
pwsh -NoProfile -File ./verify.ps1
```

On another installation, set the executable search path to the real Lean 4.24.0 binary and `LEAN_PATH` to the built Mathlib and package directories for that version. Then run `pwsh -NoProfile -File ./verify.ps1 -UseEnvironment`. No external Vojta package is used. The trusted base includes the standard Lean toolchain and its Mathlib dependencies. This is a kernel-checked implication with ordinary precompiled imports.

The script scans **all** local Lean sources including comments, rejects unlisted files, compiles in dependency order with `-DwarningAsError=true`, prints the premise and main signatures, and checks 16 exact dependency reports. Each must be `[propext, Classical.choice, Quot.sound]`. The log is `logs/verify.log`. The relative-path SHA-256 manifest `certs/files.sha256` covers every Lean source, the verifier, toolchain pin, this file and that log. Validate a received manifest before rerunning the script, which regenerates it after success.
