# Permutation Sum Anticoncentration (Lean 4 Formalization)

[![Lean 4 Build & Axiom Audit](https://github.com/Bortor/perm-anticoncentration/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/Bortor/perm-anticoncentration/actions/workflows/lean_ci.yml)

Lean 4 formalization accompanying two companion manuscripts on sharp and log-free anticoncentration for permutation inner products
$$L(\pi) = \sum_{i=1}^n a_i b_{\pi(i)}, \qquad \pi \sim \mathrm{Unif}(S_n).$$

- **Paper A (`paper_sharp/`, [Hexagon `2701.00945v1`](https://hexagonmath.org/2701.00945v1))**: *Sharp Anticoncentration and Arithmetic Structure for Permutation Sums* — resolves Conjecture 3.1 of Hunter–Pohoata–Zhu (`arXiv:2601.06019`), proving
  $$\lim_{n \to \infty} \frac{n^{5/2} q_n}{n!} = \frac{12}{\sqrt{2\pi}},$$
  together with a 1D affine arithmetic structure theorem at the $n^{-5/2}$ threshold.
- **Paper B (`paper_logfree/`, [Hexagon `2701.00955v1`](https://hexagonmath.org/2701.00955v1))**: *Log-Free Anticoncentration for Permutation Sums via Finite-Field Incidences* — removes the $n^{o(1)}$ and $(\log n)^2$ losses from Theorems 1.2 and 1.3 of Hunter–Pohoata–Zhu (`arXiv:2601.06019`) and the $\log n$ loss of Do–Nguyen–Phan–Tran–Vu (`arXiv:2512.21779`), proving $Q(L(\pi)) \le C_1/(n\sqrt{M(B)})$ for distinct $A$ and non-constant $B$, $Q(L(\pi)) \le C n^{-5/2}$ for distinct sequences, $Q(L(\pi)) \le C_2 n^{1/2}/\sqrt{M(A)M(B)}$ whenever $M(A)M(B) \ge C_* n^3 (\log n)^9$, and the log-free i.i.d. distinct-weight estimate $Q(\sum_{j=1}^\ell v_j X_j) \le C/(n\ell^{3/2})$.

## Verification & Trust Base

All 23 publication-facing declarations in [`PermAnticoncentration.PublicAPI`](lean/PermAnticoncentration/PublicAPI.lean) compile under **Lean `v4.37.0`** with **0 `sorry`** and depend **exclusively on Lean's three standard logical axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms.

External Lean libraries (all Apache-2.0):
- [`mathlib4`](https://github.com/leanprover-community/mathlib4) (`v4.37.0`)
- [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers) (`PaperLib`, commit `8391c739`) — Rudnev's point–plane incidence theorem, Szemerédi–Trotter incidence theorem, Chen–Fang combinatorial Berry–Esseen theorem, and torsion-free Freiman / generalized arithmetic progressions
- [`TauCetiProject/TauCeti`](https://github.com/TauCetiProject/TauCeti) (commit `8da081f`, pulled transitively via `PaperLib`) — Minkowski's second theorem and Gaussian density utilities

## Reproducing the Build and Axiom Audit

```bash
cd lean
lake exe cache get
lake build PermAnticoncentration.PublicAPI PermAnticoncentration.VerifyAxioms
```

`PermAnticoncentration.VerifyAxioms` runs `#print axioms` on every exported theorem in `PermAnticoncentration.PublicAPI`.

## Exported Declarations (`PermAnticoncentration.PublicAPI`)

### Paper A — Sharp Constant & Arithmetic Structure
| Paper Result | Lean Declaration (`PermAnticoncentration.*`) |
| --- | --- |
| Theorem 1.1 (HPZ Conjecture 3.1) | `sharp_constant_conjecture3` |
| Theorem 1.2 (Arithmetic structure at $n^{-5/2}$) | `near_extremal_arithmetic_structure` |
| Theorem 2.1 (Self-bounded permutation MGF) | `perm_self_bounded_mgf` |
| Proposition 2.2 (Weak Roos inequality) | `weak_roos_bound` |
| Proposition 3.3 (Permutation inverse theorem, $\theta_0 = 5/2$) | `dnptv_inverse_theorem` |
| Lemma 3.4 (Rank lower bound & rank-1 embedding) | `gap_rank_lower_bound`, `rank_one_double_embedding` |
| Lemma 3.5 (Prime-congruence stripping) | `prime_congruence_stripping` |
| Lemma 4.1 (Hypergeometric core conditioning) | `hypergeometric_core_conditioning` |
| Lemma 4.3 (Minor-arc Roos energy) | `minor_arc_energy_bound` |
| Proposition 4.4 (Uniform 1D permutation local CLT) | `uniform_perm_local_clt` |

### Paper B — Log-Free Multiset Anticoncentration
| Paper Result | Lean Declaration (`PermAnticoncentration.*`) |
| --- | --- |
| Theorem 1.1 (One-sided multiset bound) | `log_free_one_sided_multiset` |
| Corollary 1.2 ($O(n^{-5/2})$ for distinct sequences) | `sharp_distinct_anticoncentration` |
| Theorem 1.3 (Two-sided polylog & $n^{3+\varepsilon}$ bounds) | `log_free_two_sided_multiset`, `log_free_two_sided_power_threshold` |
| Theorem 1.4 (i.i.d. distinct-weight bound) | `log_free_iid_distinct_weights` |
| Lemma 2.3 (Splitting-prime ring homomorphism) | `splitting_prime_homomorphism` |
| Lemma 3.2 & 3.3(1) (Finite-field level-set incidences) | `rudnev_level_set_incidence`, `level_set_measure_bound` |
| Proposition 3.4 (Weight-independent good scale) | `common_good_scale` |
| Proposition 4.1(2) & Theorem 4.2 (Kesten & $\infty$-Rényi) | `weighted_kesten_bound`, `discrete_renyi_superadditivity` |
| Lemma 4.4(3) (Dyadic block weight bound) | `dyadic_block_decomposition` |

## Disclosure & License

The proof exploration, Lean 4 formalization, and manuscript drafting were conducted with extensive AI assistance (Google Gemini / Antigravity, DeepSeek V4.1 Flash 1214, and Kimi K3.2 Flash) under human direction (`Bortor Huang`, ORCID [`0009-0001-9124-6721`](https://orcid.org/0009-0001-9124-6721)). The human contributor has not verified the informal proofs line by line; mathematical correctness is certified by the Lean 4 kernel. See [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) for the complete division of labor, tools used, and trust boundary.

Released under the [Apache License 2.0](LICENSE).
