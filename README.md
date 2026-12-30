# The Fractional Chromatic Number of Dense Random Graphs

**James Kurz** · Independent Researcher · `james.kurz@gmail.com` · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

![The Fractional Chromatic Number of Dense Random Graphs](assets/social-preview.png)

Fix a constant edge probability $p \in (0, 1)$, and let $G_n$ be either $G(n, p)$ or $G(n, m)$ with $m/\binom{n}{2} = p + O(n^{-2})$. Write $\mu_k(n) = \binom{n}{k}(1 - p)^{\binom{k}{2}}$ for the expected number of $k$-independent sets, let $\alpha = \alpha_+(n)$ be the unique integer with $\mu_\alpha(n) \ge 1 > \mu_{\alpha + 1}(n)$, and define the phase parameter $\theta(n) = \ln \mu_\alpha(n) / \ln n \in [0, 1 + o(1))$.

For every fixed $\delta \in (0, 1/4)$ and every sequence $n \to \infty$ with $\theta(n) \in [\delta, 1 - \delta]$ (excluding endpoint phases where $\theta(n)$ approaches $0$ or $1$), the fractional chromatic number $\chi_f(G_n)$ satisfies the exact rational identity

$$\chi_f(G_n) \;=\; \frac{n - \nu(\mathcal{H}_\alpha(G_n))}{\alpha - 1} \qquad \text{w.h.p.},$$

where $\nu(\mathcal{H}_\alpha(G_n))$ is the matching number of the $\alpha$-uniform hypergraph $\mathcal{H}_\alpha(G_n)$ of $\alpha$-independent sets.

**Read the paper:** [`paper/paper.pdf`](paper/paper.pdf) (25 pages, LaTeX source in [`paper/paper.tex`](paper/paper.tex)).

## Main Results

- **Exact matching formula (Theorem 1.1):** For $G_n \in \{G(n, p), G(n, m)\}$ and $\theta(n) \in [\delta, 1 - \delta]$, $\chi_f(G_n) = (n - \nu(\mathcal{H}_\alpha(G_n)))/(\alpha - 1)$ w.h.p., achieved by a maximum matching of $\mathcal{H}_\alpha(G_n)$ together with an explicit positive fractional cover on the remaining $(\alpha - 1)$-independent sets.
- **Gaussian fluctuations and monotone width (Theorem 1.2):** Across $\theta(n) \in [\delta, 1 - \delta]$, $\chi_f(G_n)$ obeys a Gaussian central limit theorem in both $G(n, p)$ and $G(n, m)$ around an explicit finite-hypertree Möbius centering, with typical fluctuation width $\Theta(n^{\theta(n)/2}/\ln n)$. Unlike the ordinary chromatic number $\chi(G(n, 1/2))$ (whose width follows $\frac{1}{2}\max\{\theta, 1 - \theta\}$), the width of $\chi_f$ increases monotonically with $\theta$: at $\theta = \delta$, $\chi_f(G(n, 1/2))$ is narrower than $\chi(G(n, 1/2))$ by a factor of $n^{1/2 - \delta + o(1)}$.
- **One-sided failure below the isolated-vertex threshold (Theorem 1.3):** In $G(n, p)$, whenever $\mu_\alpha(n) = (c + o(1))\ln n$ with $c \in (0, e^{-2})$, the exact identity fails by at least $n^{1 - ce^2 + o(1)} / ((\alpha - 1)(\alpha - 2)) \to +\infty$ w.h.p. The intermediate region between $\mu_\alpha = e^{-2}\ln n$ and $\mu_\alpha = n^\delta$ remains open; Section 7 separately records a heuristic conjecture for the collar threshold at $\mu_\alpha = \max(e^{-2}, \frac{4}{e^2\ln b})\ln n$ (Conjecture 1.6).
- **Periodic integrality gap (Corollary 1.4):** Combining Theorem 1.1 with Heckel's theorem gives $\chi(G(n, p)) - \chi_f(G(n, p)) = \frac{2\log_b e - \theta(n) + x_0(n) + o(1)}{4(\log_b n)^2} n$ w.h.p. on $\theta(n) \in [\delta, 1 - \delta]$ ($b = 1/(1 - p)$), macroscopic below $p_c = 1 - e^{-2}$ and collapsing to $o(n/\log_b^2 n)$ above $\theta_c(p) = 2\log_b e$.
- **Exact integer round-up in the saturated phase (Corollary 1.5):** For fixed $p > 1 - e^{-2}$, $H = -1/\ln(1 - p)$, and any compact $X \subset (2H, 1)$, pairing Theorem 1.1 with our companion saturated-phase chromatic theorem ([Zenodo 10.5281/zenodo.25772324](https://doi.org/10.5281/zenodo.25772324)) yields $\chi(G_n) = \lceil \chi_f(G_n)\rceil$ w.h.p. in both $G(n, p)$ and $G(n, m)$ ($m = \lfloor p\binom{n}{2}\rfloor$) along $x_n \in X$, unlike the $\Theta(n/\ln^2 n)$ gap for $p < 1 - e^{-2}$.

## Verification and Scope

All probabilistic limit theorems (Theorems 1.1–1.3 and Corollaries 1.4–1.5) are proved on paper (with Corollary 1.5 conditional on the companion saturated-phase theorem in Zenodo `10.5281/zenodo.25772324`). Selected finite deterministic and finite-space steps are checked in Lean 4.37.0 in [`lean/`](lean/) (5 core modules covering LP duality, zero-conditioning $S_0$-deletion and leaf-peelable hypertree integrality, the discrete Venn quadratic energy identity, Gram row sums and truncated Neumann/Sherman–Morrison certificates, and product-Bernoulli Janson–Ruciński tails, hypergeometric transfer, and algebraic Heckel threshold identities; 61 audited declarations in `Audit.lean`, 0 `sorry`, strictly standard axioms). The script [`verify/verify_chif_exact.py`](verify/verify_chif_exact.py) checks finite random-graph samples (including $115$ small-$n$ HiGHS LP audits and real $G(n, p)$ $\alpha = 3$ certificates up to $n = 100{,}000$), 160-digit Stirling asymptotics, and discrete Venn identities.

```bash
# Python checks (requires numpy and scipy), YAML validation, and temp-dir LaTeX build
./verify_all.sh --python-only

# Full suite including 5-gate Lean 4.37.0 verification (requires elan / lake)
./verify_all.sh
```

## Repository Layout

- [`paper/paper.pdf`](paper/paper.pdf) and [`paper/paper.tex`](paper/paper.tex): 25-page manuscript.
- [`lean/`](lean/): Companion Lean 4.37.0 library (`ChifExact/`, `PalomarChallenge.lean`, `PalomarSolution.lean`, `Audit.lean`, `formalization.yaml`, `tools/`, `verify_all.sh`).
- [`verify/verify_chif_exact.py`](verify/verify_chif_exact.py): 6-suite Python verification script.
- [`verify_all.sh`](verify_all.sh), [`.github/workflows/verify.yml`](.github/workflows/verify.yml), [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE), and [`paper/LICENSE.md`](paper/LICENSE.md).

## Version History

- **`v1.0.0` (December 30, 2026):** Initial release.

## About and Disclosure

This manuscript, its companion Lean 4.37.0 library, and its verification script were developed with extensive AI assistance under the direction of James Kurz. The author has not verified every line of every proof by hand, and the manuscript has not yet undergone external peer review. Comments and corrections are welcome at `james.kurz@gmail.com`. Code and Lean files are released under the MIT License ([`LICENSE`](LICENSE)); the manuscript, figures, and documentation are released under CC BY 4.0 ([`paper/LICENSE.md`](paper/LICENSE.md)).
