# `ChifExact`: Companion Lean 4.37.0 Library

Companion finite-core formalization for *The Fractional Chromatic Number of Dense Random Graphs* by **James Kurz** (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`).

## Honest Scope Boundary

- **Proved in Lean 4.37.0 (zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`):** All six finite deterministic and finite-space probabilistic pillars across 5 core modules (37 audited core theorems + 24 verbatim Palomar flagship twins = 61 audited declarations in `Audit.lean`):
  1. `ChifExact/LPDuality.lean`: weak LP duality on Mathlib's `SimpleGraph`, isolated-vertex dual improvement, and exact primal-dual optimality $\chi_f(G) = (|V| - |M|)/(\alpha - 1)$.
  2. `ChifExact/BergeAndDeletion.lean`: zero-conditioning $S_0$-deletion determinism ($S_0 \subseteq S_{-v}$, $\Delta d_v \le Z_v$) and König / LP integrality $\nu = \tau^* = \tau$ for leaf-peelable linear hypergraphs.
  3. `ChifExact/VennEnergy.lean`: exact anchor-rule Venn quadratic energy identity, pair-overlap lower bound, tight-cluster equivalence relation, and trace edge-subadditivity.
  4. `ChifExact/SchurAndNeumann.lean`: exact Gram row-sum $(E\mathbf{1})_v = (\alpha - 1)\delta'_v$, Cauchy–Schwarz Schur bound, finite-truncation Neumann telescoping, Sherman–Morrison rank-1 update, and end-to-end strictly positive primal certificate.
  5. `ChifExact/TailAndGapBounds.lean`: product-Bernoulli Janson–Ruciński recursive factorial-moment tail bounds, hypergeometric-to-binomial transfer, and algebraic Heckel $p_c = 1 - e^{-2}$ transition identities.
- **Proved on paper (outside Lean):** All asymptotic random-graph concentration, Barbour–Holst–Janson Poisson approximation, Efron–Stein CLT, fixed-$2r$ trace assembly, Berge-acyclic to leaf-peelable reduction, Pittel $G(n, m)$ transfer, and Heckel integrality-gap assembly.

## 5-Gate Verification

```bash
./verify_all.sh
```

This runs: (1) toolchain and source hygiene (`module` headers, zero `sorry`/`axiom`/`native_decide` in built files), (2) `lake build --wfail` and `lake build PalomarChallenge`, (3) full kernel replay via `lake env leanchecker -v`, (4) 61-declaration `Audit.lean` + full reachable `tools/AxiomSweep.lean`, and (5) `tools/KernelCompare.lean` verifying 0 mismatches across all 24 Palomar theorem statements and definitions.
