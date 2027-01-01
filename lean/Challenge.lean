module

public import Mathlib

/-!
# Sharp and Log-Free Anticoncentration for Permutation Sums — Statement Surface

This module states the seven headline theorems formalized in this repository using only Mathlib
definitions. They correspond to the main theorems of two companion preprints:

* **Paper A** (*Sharp Anticoncentration and Arithmetic Structure for Permutation Sums*,
  [Hexagon 2701.00945v1](https://hexagonmath.org/2701.00945v1)):
  - `PermAnticoncentration.sharp_constant_conjecture3` (Theorem 1.1): resolves Conjecture 3.1 of
    Hunter, Pohoata, and Zhu (`arXiv:2601.06019`), proving
    `lim_{n → ∞} n^(5/2) q_n / n! = 12 / √(2π)`.
  - `PermAnticoncentration.near_extremal_arithmetic_structure` (Theorem 1.2): near-extremal pairs
    achieving point probability at least `n^(-5/2)` admit `(1 - δ₀)n`-sized subsets mapping
    injectively into `{0, 1, ..., ⌊C(δ₀) n⌋}` under separate non-degenerate affine maps.

* **Paper B** (*Log-Free Anticoncentration for Permutation Sums via Finite-Field Incidences*,
  [Hexagon 2701.00955v1](https://hexagonmath.org/2701.00955v1)):
  - `PermAnticoncentration.log_free_one_sided_multiset` (Theorem 1.1): one-sided log-free multiset
    anticoncentration `Q(L(π)) ≤ C₁ / (n √(M(B)))` for distinct `A` and non-constant `B`.
  - `PermAnticoncentration.sharp_distinct_anticoncentration` (Corollary 1.2): sharp-order bound
    `Q(L(π)) ≤ C n^(-5/2)` for distinct real sequences.
  - `PermAnticoncentration.log_free_two_sided_multiset` (Theorem 1.3, polylogarithmic threshold):
    `Q(L(π)) ≤ C₂ n^(1/2) / √(M(A) M(B))` whenever `M(A) M(B) ≥ C_* n^3 (log n)^9`.
  - `PermAnticoncentration.log_free_two_sided_power_threshold` (Theorem 1.3, power threshold):
    for every `ε > 0` and sufficiently large `n`, `M(A) M(B) ≥ n^(3 + ε)` implies the same bound
    with an absolute constant `C₂` independent of `ε`.
  - `PermAnticoncentration.log_free_iid_distinct_weights` (Theorem 1.4): log-free i.i.d.
    distinct-weight bound `Q(∑_{j=1}^ℓ v_j X_j) ≤ C₃ / (n ℓ^(3/2))` for `X_j ~ Unif(A)`.
-/

@[expose] public section

open Filter
open scoped Topology BigOperators Classical

namespace PermAnticoncentration

noncomputable section

/-- Permutation inner product `L(π) = ∑_{i=1}^n w_i v_{π(i)}`. -/
def permSum {n : ℕ} (w v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, w i * v (π i)

/-- Exact point probability `ℙ_{π ~ Unif(S_n)}(∑_i w_i v_{π(i)} = x)`. -/
def permAtomProb {n : ℕ} (w v : Fin n → ℝ) (x : ℝ) : ℝ :=
  ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => permSum w v π = x).card : ℝ) /
    (Nat.factorial n : ℝ)

/-- Normalized extremal point probability `n^(5/2) q_n / n!`, where `q_n / n!` is the supremum of
`permAtomProb w v x` over all pairs of `n` distinct real numbers `w, v` and all targets `x ∈ ℝ`. -/
def qNorm (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((5 : ℝ) / 2) *
    sSup { p : ℝ | ∃ (w v : Fin n → ℝ) (x : ℝ),
      Function.Injective w ∧ Function.Injective v ∧ p = permAtomProb w v x }

/-- Exact point probability `ℙ(∑_{r=1}^k b_r X_r = x)` for `X_1, ..., X_k ~ Unif(a)` i.i.d. -/
def iidAtomProb {n k : ℕ} (a : Fin n → ℝ) (b : Fin k → ℝ) (x : ℝ) : ℝ :=
  ((Finset.univ.filter fun f : Fin k → Fin n => (∑ r : Fin k, b r * a (f r)) = x).card : ℝ) /
    ((n : ℝ) ^ k)

/-- Multiplicity of a real value `v` in a finite real tuple `b : Fin k → ℝ`. -/
def multOf {k : ℕ} (b : Fin k → ℝ) (v : ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin k => b j = v).card

/-- Unordered multiset of multiplicities of the distinct values of `b`. -/
def multProfile {k : ℕ} (b : Fin k → ℝ) : Multiset ℕ :=
  (Finset.univ.image b).val.map (fun v => multOf b v)

/-- Multiplicities `μ₁ ≥ μ₂ ≥ ⋯ ≥ μ_s` of the distinct values of `b` in nonincreasing order. -/
def sortedMult {k : ℕ} (b : Fin k → ℝ) : List ℕ :=
  (multProfile b).sort (fun a c : ℕ => a ≥ c)

/-- Hunter–Pohoata–Zhu multiset energy `M(w) = ∑_{i=1}^s (i - 1)^2 μ_i`, where `μ₁ ≥ ⋯ ≥ μ_s`
are the sorted multiplicities of the distinct values of `w`. Note `M(w) > 0` iff `w` is not
constant. -/
def multisetM {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin (sortedMult w).length,
    ((i.val : ℕ) : ℝ) ^ 2 * (((sortedMult w).get i : ℕ) : ℝ)

/-! ## Paper A: Sharp asymptotic constant and arithmetic structure -/

/-- **Paper A, Theorem 1.1** (Hunter–Pohoata–Zhu Conjecture 3.1):
`lim_{n → ∞} n^(5/2) q_n / n! = 12 / √(2π)`. -/
theorem sharp_constant_conjecture3 :
    Filter.Tendsto qNorm Filter.atTop
      (nhds (12 / Real.sqrt (2 * Real.pi))) := by
  sorry

/-- **Paper A, Theorem 1.2** (Arithmetic structure at threshold `n^(-5/2)`):
for every `δ₀ ∈ (0, 1/100)` there exist `C ≥ 1` and `N` such that whenever `n ≥ N` and distinct
`w, v : Fin n → ℝ` satisfy `Q(L(π)) ≥ n^(-5/2)`, subsets `J, K ⊆ Fin n` of size at least
`(1 - δ₀)n` map injectively into `{0, 1, ..., ⌊C n⌋}` under separate positive-scaling affine
maps. -/
theorem near_extremal_arithmetic_structure
    (δ0 : ℝ) (hδ0_pos : 0 < δ0) (hδ0_lt : δ0 < 1 / 100) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ w v : Fin n → ℝ,
      Function.Injective w → Function.Injective v →
      (∃ x, (n : ℝ) ^ (-(5 : ℝ) / 2) ≤ permAtomProb w v x) →
      ∃ (J K : Finset (Fin n)) (αW αV : ℝ) (βW βV : ℝ)
        (a : Fin n → ℤ) (b : Fin n → ℤ),
        (1 - δ0) * (n : ℝ) ≤ (J.card : ℝ) ∧
        (1 - δ0) * (n : ℝ) ≤ (K.card : ℝ) ∧
        0 < αW ∧ 0 < αV ∧
        (∀ j ∈ J, αW * (w j - βW) = (a j : ℝ) ∧ 0 ≤ a j ∧
          a j ≤ ⌊C * (n : ℝ)⌋) ∧
        (∀ k ∈ K, αV * (v k - βV) = (b k : ℝ) ∧ 0 ≤ b k ∧
          b k ≤ ⌊C * (n : ℝ)⌋) ∧
        Set.InjOn a J ∧ Set.InjOn b K := by
  sorry

/-! ## Paper B: Log-free multiset and i.i.d. anticoncentration -/

/-- **Paper B, Theorem 1.1** (One-sided log-free multiset anticoncentration):
for distinct `a : Fin n → ℝ` and non-constant `w : Fin n → ℝ` (`M(w) > 0`),
`Q(∑_i w_i a_{π(i)}) ≤ C / (n √(M(w)))`. -/
theorem log_free_one_sided_multiset :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n →
        ∀ (a : Fin n → ℝ), Function.Injective a →
        ∀ (w : Fin n → ℝ), 0 < multisetM w →
        ∀ (x : ℝ),
          permAtomProb w a x ≤ C / ((n : ℝ) * Real.sqrt (multisetM w)) := by
  sorry

/-- **Paper B, Corollary 1.2** (Sharp-order anticoncentration for distinct sequences):
for distinct `w, v : Fin n → ℝ`, `Q(∑_i w_i v_{π(i)}) ≤ C n^(-5/2)`. -/
theorem sharp_distinct_anticoncentration :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (w v : Fin n → ℝ), Function.Injective w → Function.Injective v →
          ∀ x : ℝ, permAtomProb w v x ≤ C * (n : ℝ) ^ (-(5 : ℝ) / 2) := by
  sorry

/-- **Paper B, Theorem 1.3 (polylogarithmic threshold)**:
whenever `M(a) M(b) ≥ C_* n^3 (log n)^9`,
`Q(∑_i a_i b_{π(i)}) ≤ C_abs √n / √(M(a) M(b))`. -/
theorem log_free_two_sided_multiset :
    ∃ (C_star C_abs : ℝ), 0 < C_star ∧ 0 < C_abs ∧
      ∀ (n : ℕ), 2 ≤ n →
        ∀ (a b : Fin n → ℝ),
          C_star * (n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 9 ≤
            multisetM a * multisetM b →
          ∀ (x : ℝ),
            permAtomProb a b x ≤
              C_abs * Real.sqrt (n : ℝ) / Real.sqrt (multisetM a * multisetM b) := by
  sorry

/-- **Paper B, Theorem 1.3 (power threshold with uniform constant)**:
there exists an absolute constant `C₂ > 0` such that for every `ε > 0` and all sufficiently
large `n`, `M(a) M(b) ≥ n^(3 + ε)` implies `Q(∑_i a_i b_{π(i)}) ≤ C₂ √n / √(M(a) M(b))`. -/
theorem log_free_two_sided_power_threshold :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ a b : Fin n → ℝ,
        (n : ℝ) ^ (3 + ε) ≤ multisetM a * multisetM b →
        ∀ x : ℝ,
          permAtomProb a b x ≤
            C2 * Real.sqrt (n : ℝ) / Real.sqrt (multisetM a * multisetM b) := by
  sorry

/-- **Paper B, Theorem 1.4** (Log-free i.i.d. distinct-weight anticoncentration):
for distinct `a : Fin n → ℝ` (`n ≥ 2`), distinct nonzero `v : Fin ℓ → ℝ` (`ℓ ≥ 1`), and
`X_1, ..., X_ℓ ~ Unif(a)` i.i.d., `Q(∑_j v_j X_j) ≤ C / (n ℓ^(3/2))`. -/
theorem log_free_iid_distinct_weights :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n ℓ : ℕ), 2 ≤ n → 1 ≤ ℓ →
        ∀ (a : Fin n → ℝ), Function.Injective a →
        ∀ (v : Fin ℓ → ℝ), Function.Injective v → (∀ j, v j ≠ 0) →
        ∀ (x : ℝ),
          iidAtomProb a v x ≤ C / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
  sorry

end

end PermAnticoncentration
