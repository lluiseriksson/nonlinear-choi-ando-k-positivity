# Exact Nonlinear Choi–Jamiołkowski Equivalence, Schur–Weyl $k$-Positivity Staircases, and Shattering of Choi's $k=n$ Barrier for $\mathrm{U}(n)$-Covariant Quadratic Matrix Maps

**Author:** Lluis Eriksson (`editor@airr.science`)  
**Licenses:** `MIT` (code, Lean 4 formalization, certificates) · `CC-BY-4.0` (manuscript, figures)  
**Verification:** Lean 4.36.0 (`27` constructive theorems, `-DwarningAsError=true`, `0 sorry`, `0 Classical.choice`, `0 grind`) · AST-pure zero-float exact-$\mathbb{Q}$ Python (`16/16` certificates `C01–C16` + SHA-256 `MANIFEST.json`) · `68` adversarial `pytest` checks · 300-DPI figures · clean `pdflatex` manuscript.

---

## Core Results

For the four-parameter family of $\mathrm{U}(n)$-covariant homogeneous quadratic matrix maps ($n \ge 2$):
$$F_{\alpha,\beta,\gamma,\delta}(X) = \alpha(\operatorname{tr} X)^2 I_n + \beta\operatorname{tr}(X^2) I_n + \gamma(\operatorname{tr} X)X + \delta X^2 \qquad (X \in \mathcal{M}_n(\mathbb{C})),$$
we prove:

1. **Noether Gauge-Averaging & Exact Schur–Weyl Simultaneous Diagonalization:** The four symmetric-linearization Choi operators $(C_S, C_H, C_T, C_J) \in \mathcal{M}_{n^3}$ pairwise commute and split $\mathbb{C}^{n^3}$ into four orthogonal eigenspaces of dimensions $\frac{1}{2}n(n-1)(n+2)$, $\frac{1}{2}n(n-2)(n+1)$ (vanishing uniquely at $n=2$ via Cayley–Hamilton), $n$, and $n$. No skew-symmetric tensor linearization can ever enlarge the linear-CP cone.
2. **Exact Nonlinear Choi–Jamiołkowski Equivalence & $k=2n$ Saturation:** $F_{\alpha,\beta,\gamma,\delta}$ is nonlinear completely positive (NL-CP) $\iff$ $2n$-positive $\iff$ $C(\widetilde{F}_{\alpha,\beta,\gamma,\delta}) \succeq 0$ $\iff$ $\alpha+\beta \ge 0$, $\alpha+\beta+\frac{n+1}{2}(\gamma+\delta) \ge 0$, $\alpha-\beta+\frac{n-1}{2}(\gamma-\delta) \ge 0$, and (for $n \ge 3$) $\alpha-\beta \ge 0$. At $n=2$, $F(X)=(\operatorname{tr} X)^2 I_2 + 2\operatorname{tr}(X^2) I_2 + 2(\operatorname{tr} X) X$ is NL-CP despite $\alpha-\beta = -1 < 0$.
3. **Sharp Matrix-Square Stabilization:** $X \mapsto X^2$ is positive and Hermiticity-preserving yet not $2$-positive (exact $4\times 4$ integer rank-2 PSD witness); $c(\operatorname{tr} X)X - X^2$ collapses at $k=1$ ($c \ge 1$), while $c(\operatorname{tr} X)X + X^2$ jumps discontinuously from $c_1^+=0$ to $c_2^+=c_\infty^+=1$.
4. **Exact $k$-Positivity Staircase for $h_c(X) = c(\operatorname{tr} X)^2 I_n - X^2$:** $c_k^-(n) = \frac{\min(k,n)+1}{2}$ for all $n, k \ge 1$, saturating at $k=n$.
5. **Polynomial Choi–Ando Phenomenon & Shattering of Choi's $k=n$ Barrier:** $\varphi(X) = \operatorname{tr}(X^2)$ is unconditionally $2$-positive for all $n \ge 1$, fails $3$-positivity at $n=2$ via the $3$-Pauli witness ($\det=-32$), and saturates $c_4^{\mathrm{sc}}(n)=1$ via the $4$-Pauli witness with zero epsilons. Combining this with the $C_J$ spectral bound proves $p_{1/4}(X)=\frac{1}{4}(\operatorname{tr} X)^2 I_2 + X^2$ is $2$-positive ($n$-positive) yet fails $4$-positivity via our $2n$-block zero-sum duplex witness ($\frac{(n-1)-\varepsilon^2}{2+\varepsilon^2} \to \frac{n-1}{2}$, attaining $\frac{1}{3} > \frac{1}{4}$ at $n=2, \varepsilon=\frac{1}{2}$).

## Reproducing All Artifacts

```bash
lean -DwarningAsError=true lean/NonlinearChoiAndo.lean
python3 verify_nonlinear_choi_ando.py
pytest -v tests/test_adversarial.py
python3 scripts/generate_figures.py
```
