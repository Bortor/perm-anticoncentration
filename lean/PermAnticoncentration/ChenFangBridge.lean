module

public import PaperLib.Probability.SteinMethod.CombinatorialCLT.BerryEsseen
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.PDF

@[expose] public section

open scoped BigOperators Classical NNReal
open MeasureTheory ProbabilityTheory Set

namespace PermAnticoncentration

noncomputable section

/-- **Zero-custom-axiom Chen–Fang / Bolthausen Combinatorial Berry–Esseen theorem (constant `451`)**:
proved directly from `PaperLib.Probability.SteinMethod.CombinatorialCLT.BerryEsseen`
(`ProbabilityTheory.bolthausen_combinatorial_clt`), using only `[propext, Classical.choice, Quot.sound]`. -/
theorem chen_fang_berry_esseen_proved :
    ∀ {m : ℕ}, 2 ≤ m → ∀ (c : Fin m → Fin m → ℝ) (M0 : ℝ),
      0 ≤ M0 →
      (∀ i, ∑ j : Fin m, c i j = 0) →
      (∀ j, ∑ i : Fin m, c i j = 0) →
      ((m : ℝ) - 1)⁻¹ * (∑ i : Fin m, ∑ j : Fin m, (c i j) ^ 2) = 1 →
      (∀ i j, |c i j| ≤ M0) →
      ∀ z : ℝ,
        |((Finset.univ.filter fun τ : Equiv.Perm (Fin m) => (∑ i : Fin m, c i (τ i)) ≤ z).card : ℝ) /
            (Nat.factorial m : ℝ) -
          (∫ x in Set.Iic z, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2))| ≤
        451 * M0 := by
  intro m hm c M0 hM0 hrow hcol hvar hbound z
  letI : MeasurableSpace (Equiv.Perm (Fin m)) := ⊤
  haveI : MeasurableSingletonClass (Equiv.Perm (Fin m)) := ⟨fun _ => trivial⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hsq : ∑ i : Fin m, ∑ j : Fin m, c i j ^ 2 = (m : ℝ) - 1 := by
    have hmul := congrArg (((m : ℝ) - 1) * ·) hvar
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hm1_pos.ne', one_mul] at hmul
    exact hmul
  have hdc : IsDoublyCenteredMatrix c := ⟨hrow, hcol⟩
  have hks := bolthausen_combinatorial_clt hm hdc hsq
  have hz_ks :
      |cdf ((Equiv.Perm.uniformMeasure (Fin m)).map (permLinearStat c)) z -
        cdf (gaussianReal 0 1) z| ≤
      (451 / (m : ℝ)) * ∑ i : Fin m, ∑ j : Fin m, |c i j| ^ 3 :=
    (abs_cdf_sub_le_kolmogorovSmirnovDist _ _ z).trans hks
  -- Identify the empirical permutation CDF.
  have hperm_cdf :
      cdf ((Equiv.Perm.uniformMeasure (Fin m)).map (permLinearStat c)) z =
        ((Finset.univ.filter fun τ : Equiv.Perm (Fin m) => (∑ i : Fin m, c i (τ i)) ≤ z).card : ℝ) /
          (Nat.factorial m : ℝ) := by
    have hmeas : Measurable (permLinearStat c) := fun _ _ => trivial
    rw [Measure.cdf_map _ _ hmeas.aemeasurable z]
    have hpre : permLinearStat c ⁻¹' Set.Iic z =
        {τ : Equiv.Perm (Fin m) | (∑ i : Fin m, c i (τ i)) ≤ z} := rfl
    rw [hpre, Equiv.Perm.uniformMeasure_real_setOf, Fintype.card_fin]
  -- Identify the standard normal CDF.
  have hgauss_cdf :
      cdf (gaussianReal 0 1) z =
        ∫ x in Set.Iic z, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero z,
      ← TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero z]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun x _ => ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    ring_nf
  -- Bound `∑ |c i j|^3 ≤ M0 * (m - 1)` and `(m - 1) / m ≤ 1`.
  have hcube_le : ∑ i : Fin m, ∑ j : Fin m, |c i j| ^ 3 ≤ M0 * ((m : ℝ) - 1) := by
    calc ∑ i : Fin m, ∑ j : Fin m, |c i j| ^ 3
        ≤ ∑ i : Fin m, ∑ j : Fin m, M0 * c i j ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have habs : |c i j| ^ 3 = |c i j| * c i j ^ 2 := by
            rw [pow_succ, sq_abs]; ring
          rw [habs]
          exact mul_le_mul_of_nonneg_right (hbound i j) (sq_nonneg _)
      _ = M0 * ∑ i : Fin m, ∑ j : Fin m, c i j ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ = M0 * ((m : ℝ) - 1) := by rw [hsq]
  have hrhs_le : (451 / (m : ℝ)) * ∑ i : Fin m, ∑ j : Fin m, |c i j| ^ 3 ≤ 451 * M0 := by
    calc (451 / (m : ℝ)) * ∑ i : Fin m, ∑ j : Fin m, |c i j| ^ 3
        ≤ (451 / (m : ℝ)) * (M0 * ((m : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hcube_le (by positivity)
      _ = 451 * M0 * (((m : ℝ) - 1) / (m : ℝ)) := by ring
      _ ≤ 451 * M0 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one hm_pos]
          linarith
      _ = 451 * M0 := by ring
  rw [hperm_cdf, hgauss_cdf] at hz_ks
  exact hz_ks.trans hrhs_le

end

end PermAnticoncentration
