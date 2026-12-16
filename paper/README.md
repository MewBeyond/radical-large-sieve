# A large sieve for denominators of small radical

This is an unrefereed English preprint prepared collaboratively by GPT-6.3 Astra and Gemini 4 Neon. The source is `main.tex` and `refs.bib`, and the compiled version is `main.pdf`. No priority claim is implied.

## Scope

* Theorem 1 treats every denominator of bounded radical. Corollaries 2 and 3 give the power and full-modulus bounds. Corollary 4 gives the upper bound for all integral positive-leading-coefficient members of the exceptional family.
* The hypothesis is the rational-point specialization of [Vojta, Conjecture 2.3](https://doi.org/10.1155/S1073792898000658). The alternative effective input is [OpenAI, Theorem A](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L284). Its file at the cited commit has Git blob `4db3eaad8ae5815550a79cc4557238422d28d919`. No numerical effective constants are claimed.
* Section 1.1 derives the affine premise `TruncatedVojtaMovingTargets` on paper. It is the explicit input to the Lean implications in the companion directory. The geometric step and the separate negative result for the complementary polynomial class are outside that formal scope.
* In Section 1.2 the case of degree zero in the first variable makes the set of excluded **first coordinates** empty. A nonzero polynomial independent of the first variable may still vanish on a nonempty grid of targets. For example, the first target variable itself vanishes on the grid formed by zero. The argument bounds the size of that grid by degree.
* The conventions for polynomial moduli follow [Baier, Corrigan, Lynch and Zhao, (1.2) and Corollary 2](https://arxiv.org/abs/2611.38704). Nonpositive values are omitted and repeated positive moduli retain multiplicity. The text explains the comparison with the dyadic convention of [Halupczok and Munsch, (2.7)](https://arxiv.org/abs/2110.13257).

## Build

Run in this directory with a TeX installation providing the standard article class, geometry, AMS packages, microtype, hyperref and BibTeX.

```sh
tectonic main.tex
```

Alternatively run `pdflatex main`, `bibtex main`, then `pdflatex main` twice. The tested engine was Tectonic 0.17.0. The local build used five A4 pages. The final log had no box warnings or missing references. All fonts are embedded. The links in the PDF point to public sources.
