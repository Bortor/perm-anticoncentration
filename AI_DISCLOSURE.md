# AI-Assistance and Verification Disclosure

This repository and the two accompanying manuscripts (*Sharp Anticoncentration and Arithmetic Structure for Permutation Sums* and *Log-Free Anticoncentration for Permutation Sums via Finite-Field Incidences*) were produced through an AI-assisted formal mathematics workflow. In the interest of full scientific transparency—and in alignment with the disclosure standards of [Hexagon](https://hexagonmath.org/) and [Lean Pool](https://github.com/LeanPool/lean-pool)—this document details the exact division of labor, tools used, and verification boundaries.

## 1. Roles and Division of Labor

- **Human Contributor (`Bortor Huang`, ORCID [`0009-0001-9124-6721`](https://orcid.org/0009-0001-9124-6721))**:
  - Selected the open problems and research targets, orchestrated the multi-agent research/formalization workflow, enforced counterexample-first and formal-verification discipline, reviewed audit summaries and editorial feedback, and managed manuscript packaging, licensing, and open-source release.
  - **Human mathematical verification level: `none`.** The human contributor does not have domain expertise in additive combinatorics or probability theory and has **not** verified the informal proofs in the LaTeX manuscripts line by line.
- **AI Systems Used**:
  - **Google Gemini (Antigravity / Gemini Neon & Helium)**: High-level proof strategy, workflow orchestration, manuscript editing, and independent cold-referee audits.
  - **DeepSeek V4.1 Flash 1214**: Mathematical derivations, Python counterexample screening, Lean 4 formalization and proof engineering, and independent cold-referee / Lean-alignment audits.
  - **Kimi K3.2 Flash**: Independent cross-model cold-referee audits, editorial screening, and Lean-vs-paper semantic alignment audits.

## 2. How Mathematical Correctness Is Certified

Because no human mathematician has hand-checked the informal prose line by line, mathematical correctness rests on **machine verification in Lean 4** rather than human authority:

1. **Zero `sorry`, Three Standard Axioms**: Every main theorem of both manuscripts is exported under a clean name in [`PermAnticoncentration.PublicAPI`](lean/PermAnticoncentration/PublicAPI.lean) and checked by [`PermAnticoncentration.VerifyAxioms`](lean/PermAnticoncentration/VerifyAxioms.lean) under **Lean `v4.37.0`**. Running
   ```bash
   cd lean
   lake exe cache get
   lake build PermAnticoncentration.PublicAPI PermAnticoncentration.VerifyAxioms
   ```
   verifies that all **23 exported declarations** depend strictly on Lean's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`), with **no `sorry`, no `admit`, no `unsafe`/`implemented_by`, and no custom axioms**.
2. **External Formalized Libraries (All Apache-2.0)**:
   - [`mathlib4`](https://github.com/leanprover-community/mathlib4) (`v4.37.0`)
   - [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers) (`PaperLib`, commit `8391c739`)
   - [`TauCetiProject/TauCeti`](https://github.com/TauCetiProject/TauCeti) (commit `8da081f`, transitive dependency via `PaperLib`)
3. **Cross-Model Adversarial Audits of Prose and Semantic Alignment**:
   - Multiple independent, non-leading, information-isolated reviews across DeepSeek, Kimi, and Gemini audited (i) the standalone LaTeX proofs from first principles and (ii) semantic equivalence between every LaTeX theorem statement/definition (`q_n`, `Q(L)`, `M(A)`, `non-constant`, `distinct`, `ProperSymGAP`, `PrimeNonConcentrated`, thresholds, and edge cases) and its Lean 4 signature in `PublicAPI.lean`.

## 3. Explicit Trust Boundary for Readers and Referees

An independent reader wishing to trust the results only needs to check three small things:
1. That `lake build PermAnticoncentration.PublicAPI PermAnticoncentration.VerifyAxioms` succeeds with only `[propext, Classical.choice, Quot.sound]`;
2. That the theorem statements and core definitions in [`PublicAPI.lean`](lean/PermAnticoncentration/PublicAPI.lean) and [`Defs.lean`](lean/PermAnticoncentration/Defs.lean) faithfully match the mathematical claims in the manuscripts (see Appendix A, Table 1 in each paper);
3. Standard trust in the Lean 4 kernel and the pinned Mathlib / PaperLib / TauCeti dependencies.

The informal LaTeX proofs are provided for human mathematical readability and exposition; if any minor discrepancy ever arises between the prose exposition and the formal Lean proof, the machine-checked Lean 4 formalization is authoritative.
