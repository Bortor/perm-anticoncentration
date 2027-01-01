module

public import Mathlib

@[expose] public section

open scoped BigOperators
open scoped Classical

namespace PermAnticoncentration

noncomputable section

/-- Sum of the permutation pairing. -/
def permSum {n : ℕ} (w v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, w i * v (π i)

/-- Exact atom probability of a permutation sum. -/
def permAtomProb {n : ℕ} (w v : Fin n → ℝ) (x : ℝ) : ℝ :=
  ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => permSum w v π = x).card : ℝ) /
    (Nat.factorial n : ℝ)

/-- Product of differences on a quadruple. -/
def quadProd {n : ℕ} (w v : Fin n → ℝ) (q : Fin n × Fin n × Fin n × Fin n) : ℝ :=
  (w q.1 - w q.2.1) * (v q.2.2.1 - v q.2.2.2)

/-- Number of quadruples whose product lies in `Q`. -/
def quadCount {n : ℕ} (w v : Fin n → ℝ) (Q : Finset ℝ) : ℕ :=
  (Finset.univ.filter fun q => quadProd w v q ∈ Q).card

/-- Number of quadruples with a prescribed product value. -/
def quadFiberCount {n : ℕ} (w v : Fin n → ℝ) (z : ℝ) : ℕ :=
  (Finset.univ.filter fun q => quadProd w v q = z).card

/-- Proper symmetric generalized arithmetic progression of rank `r`. -/
structure ProperSymGAP (r : ℕ) where
  gen : Fin r → ℝ
  lim : Fin r → ℕ
  toFinset : Finset ℝ
  mem_iff : ∀ y : ℝ, y ∈ toFinset ↔
    ∃ m : Fin r → ℤ, (∀ t, |m t| ≤ (lim t : ℤ)) ∧ y = ∑ t, (m t : ℝ) * gen t
  card_eq : toFinset.card = ∏ t : Fin r, (2 * lim t + 1)

end

end PermAnticoncentration
