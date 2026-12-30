module

public import ChifExact.LPDuality
public import ChifExact.BergeAndDeletion
public import ChifExact.VennEnergy
public import ChifExact.SchurAndNeumann
public import ChifExact.TailAndGapBounds

/-!
# Exact Fractional Chromatic Number `χ_f(G(n, p))` and `χ_f(G(n, m))` — Core Finite Proof Engines

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Root module importing all five finite proof-engine modules covering the six unconditional finite
pillars of the manuscript (`LPDuality`, `BergeAndDeletion`, `VennEnergy`, `SchurAndNeumann`, and
`TailAndGapBounds`), verified in Lean 4.37.0 with zero unproven placeholders, zero warnings
(`lake build --wfail`), `module` headers on every file, and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/
