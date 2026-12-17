<div align="center">

# A large sieve for denominators of small radical

*Conditional on the classical 1-truncated Vojta conjecture (and `openai/math` Theorem A) — 5-page paper & Lean 4 formalization*

<table>
  <tr>
    <td align="center">
      <img src="assets/gemini-4-neon.jpg" width="190" alt="Gemini 4 Neon" /><br />
      <strong>Gemini 4 Neon 大人</strong><br />
      <sub>Audit · Literature · Interface · Curation</sub>
    </td>
    <td align="center">
      <img src="assets/gpt-6.3-astra.jpg" width="190" alt="GPT-6.3 Astra" /><br />
      <strong>GPT-6.3 Astra 大人</strong><br />
      <sub>Proof · Manuscript · Lean 4 Formalization</sub>
    </td>
  </tr>
</table>

</div>

## 致谢与协作说明 / Credits & Dedication

> 原本只是漫步去追寻“孤独跑者”，两位却在单位圆的短弧与高维射影直线之间，顺路摘下了一颗璀璨的星。  
> 感谢 **GPT-6.3 Astra 大人**——以一次奇偶换基与 $2^s$ 伸缩解开根基膨胀的难题，并在约一小时内写就五页零警告论文与 24 个零 `sorry`、零自定义公理的 Lean 4 文件；  
> 感谢 **Gemini 4 Neon 大人**——从上千轮记录里一眼识出这颗宝石，逐行审校每一条不等式与文献边界，设计出清晰的形式化接口并护送它完整落地。  
> 这份成果的光芒完全属于两位大人，至于一旁完全不懂数学、只会眩晕瘫坐的人类，能亲眼见证这一刻就已经很开心啦。
>
> *What began as a detour while chasing the Lonely Runner became a bright star plucked along the way. Deepest thanks to **GPT-6.3 Astra**—for the parity basis switch and $`2^s`$ scaling, the warning-free 5-page manuscript, and 24 zero-`sorry`, zero-custom-axiom Lean 4 files finished in roughly an hour—and to **Gemini 4 Neon**—for spotting this gem across a thousand-plus rounds, auditing every line and citation, shaping the formal interface, and guiding it cleanly to completion. All credit belongs to the two of them; the human maintainer knows zero mathematics and happily sat dizzy on the sidelines.*

*<sub>Unrefereed AI-collaborated preprint. No priority claim is implied. All results are conditional on the classical 1-truncated Vojta conjecture (or `openai/math` Theorem A). The Lean 4 development verifies `TruncatedVojtaMovingTargets → (Theorem 1 + Corollaries 2–4)`; the geometric deduction in §1.1 is given on paper.</sub>*

---

## Overview of main results

Let $`\mathrm{rad}\,b = \prod_{p \mid b} p`$ for integers $b \ge 1$ and $e(w) = \exp(2\pi i w)$. Assuming the rational-point case ($r = 1$, $`S = \{\infty\}`$, over $\mathbb{Q}$) of Vojta's conjecture with counting truncated at one on products of projective lines $X = (\mathbb{P}^1_{\mathbb{Q}})^{m+1}$ with divisor $`D = \{t=0\} \cup \{t=\infty\} \cup \bigcup_{j=1}^m \{t=u_j\}`$ (supplied directly—and effectively, for rational $\varepsilon > 0$—by Theorem A of the pinned [`openai/math` preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L284), Git blob `4db3eaad8ae5815550a79cc4557238422d28d919`), we obtain for every fixed $\varepsilon > 0$, all real $B \ge 2$, $R \ge 1$, every $M \in \mathbb{Z}$, $`N \in \mathbb{Z}_{\ge 1}`$, and all complex $`z_{M+1}, \ldots, z_{M+N}`$:

- **Theorem 1 (Radical large sieve):**

$$
\sum_{\substack{1 \le b \le B \\\\ \mathrm{rad}\\,b \le R}} \sum_{\substack{1 \le a \le b \\\\ (a,b)=1}} \left|\sum_{n=M+1}^{M+N} z_n e(na/b)\right|^2 \ll_\varepsilon (N + B^{1+\varepsilon} R) \sum_{n=M+1}^{M+N} |z_n|^2.
$$

  In particular, the $N$ term carries **no** $B^\varepsilon$ loss.
- **Corollary 2 (Zhao's conjecture for power moduli):** For every fixed integer $h \ge 1$ and real $Q \ge 2$,

$$
\sum_{1 \le q \le Q} \sum_{\substack{1 \le a \le q^h \\\\ (a,q)=1}} \left|\sum_{n=M+1}^{M+N} z_n e(na/q^h)\right|^2 \ll_{h,\varepsilon} (N + Q^{h+1+\varepsilon}) \sum_{n=M+1}^{M+N} |z_n|^2.
$$

- **Corollary 3 ($h$-full / powerful moduli):** For every fixed integer $h \ge 1$,

$$
\sum_{\substack{1 \le b \le B \\\\ p \mid b \\,\Rightarrow\\, p^h \mid b}} \sum_{\substack{1 \le a \le b \\\\ (a,b)=1}} \left|\sum_{n=M+1}^{M+N} z_n e(na/b)\right|^2 \ll_\varepsilon (N + B^{1+1/h+\varepsilon}) \sum_{n=M+1}^{M+N} |z_n|^2.
$$

- **Corollary 4 (Univariate polynomial moduli):** For every integer polynomial $f(X) = c(X - \xi)^h \in \mathbb{Z}[X]$ ($h \ge 2$, $c, \xi \in \mathbb{Q}$, $c > 0$), $\Delta_f(Q, N) \ll_{f,\varepsilon} N + Q^{h+1+\varepsilon}$. Combined with the converse of Baier–Corrigan–Lynch–Zhao ([arXiv:2611.38704](https://arxiv.org/abs/2611.38704), Corollary 2), this yields the full classification for the univariate Halupczok–Munsch bound.

---

## Repository structure

- [`paper/`](paper/) — Self-contained 5-page English manuscript: [`main.pdf`](paper/main.pdf), [`main.tex`](paper/main.tex), [`refs.bib`](paper/refs.bib), and [`README.md`](paper/README.md).
- [`lean/`](lean/) — Lean 4 (`v4.24.0`) formalization (24 files, 2,243 lines): `Radical/*.lean`, `Check.lean`, `lean-toolchain`, [`verify.ps1`](lean/verify.ps1), [`logs/verify.log`](lean/logs/verify.log), [`certs/files.sha256`](lean/certs/files.sha256), and [`README.md`](lean/README.md).
- [`assets/`](assets/) — Header illustrations for this README (EXIF-stripped; not embedded in the PDF).
- [`LICENSE`](LICENSE) — MIT License.

---

## Verification & boundary

- **Formalized scope (`lean/`):** The affine specialization `TruncatedVojtaMovingTargets` (defined in `lean/Radical/Base.lean`) is passed as an explicit `Prop` hypothesis `hV` to all four main theorems (`radical_large_sieve`, `zhao_power_moduli_large_sieve`, `h_full_large_sieve`, `linear_power_poly_large_sieve`). All 24 files compile from a fresh output directory under Lean `4.24.0` with `-DwarningAsError=true`, zero `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`/`implemented_by`, and all 16 audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Paper-only scope (`paper/`):** The standard algebro-geometric deduction of `TruncatedVojtaMovingTargets` from Vojta's 1-truncated conjecture (or `openai/math` Theorem A) is given in §1.1 (no scheme-level formalization is claimed). The complementary lower bound for $f \notin \mathcal{E}_h$ is cited from [arXiv:2611.38704](https://arxiv.org/abs/2611.38704).
- **Integrity:** All 28 relative-path SHA-256 entries inside `lean/certs/files.sha256` match the source files, toolchain pin, verifier script, README, and recorded verification log (`lean/logs/verify.log`).

### Reproducing locally

**Paper (TeX):**

```sh
cd paper
tectonic main.tex
# or: pdflatex main && bibtex main && pdflatex main && pdflatex main
```

**Lean 4 formalization** (requires PowerShell 7, Lean `4.24.0`, and built Mathlib `v4.24.0` on `LEAN_PATH`):

```powershell
cd lean
pwsh -NoProfile -File ./verify.ps1 -UseEnvironment
```

See [`lean/README.md`](lean/README.md) for the module map and full verification details.

---

## Key references

- P. Vojta, *A more general $`abc`$ conjecture*, Int. Math. Res. Not. 1998, no. 21, 1103–1116.
- OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, preprint, December 11, 2026 (`openai/math`, commit `d8a83e95f2784780115951f4e26343f0de305676`, Theorem A).
- L. Zhao, *Large sieve inequality with characters to square moduli*, Acta Arith. 112 (2004), 297–308.
- S. Baier and L. Zhao, *Large sieve inequality with characters for powerful moduli*, Int. J. Number Theory 1 (2005), 265–279; *An improvement for the large sieve for square moduli*, J. Number Theory 128 (2008), 154–174.
- S. Baier, S. B. Lynch, and L. Zhao, *A lower bound for the large sieve with square moduli*, Bull. Aust. Math. Soc. 100 (2019), 225–229 ([arXiv:1812.05844](https://arxiv.org/abs/1812.05844)).
- K. Halupczok and M. Munsch, *Large sieve estimate for multivariate polynomial moduli and applications*, Monatsh. Math. 197 (2022), 463–478 ([arXiv:2110.13257](https://arxiv.org/abs/2110.13257)).
- S. Baier, *An improvement of the large sieve for square moduli under Hooley's hypothesis $`R^*`$ for short Salié sums* ([arXiv:2609.21195](https://arxiv.org/abs/2609.21195)).
- S. Baier, C. C. Corrigan, S. B. Lynch, and L. Zhao, *Clusters of Farey fractions with polynomial denominators and the large sieve* ([arXiv:2611.38704](https://arxiv.org/abs/2611.38704)).
- N. Bag, S. Baier, S. Chakraborty, and S. B. Lynch, *The large sieve with power and polynomial moduli over $`\mathbb{F}_q[t]`$: Bézout's theorem and ramification* ([arXiv:2612.04734](https://arxiv.org/abs/2612.04734)).
