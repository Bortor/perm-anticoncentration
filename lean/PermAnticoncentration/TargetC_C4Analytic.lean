module

public import PermAnticoncentration.DNPTV_Inverse
public import PermAnticoncentration.ChenFangBridge

@[expose] public section

open scoped BigOperators
open scoped Classical
open scoped NNReal
open scoped Topology
open Filter
open MeasureTheory

set_option maxHeartbeats 8000000

namespace PermAnticoncentration

noncomputable section

/-! ## Definitions -/

/-- Roos normalized energy `Φ(θ)` — definitionally equal to `roosPhi`. -/
def roosEnergy {m : ℕ} (a b : Fin m → ℤ) (θ : ℝ) : ℝ :=
  ((m : ℝ) ^ 3)⁻¹ *
    ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
      (|θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ) -
        (round (θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ)) : ℝ)|) ^ 2

/-- Integer permutation sum `L(τ) = ∑ i, a i * b (τ i)`. -/
def permIntSum {m : ℕ} (a b : Fin m → ℤ) (τ : Equiv.Perm (Fin m)) : ℤ :=
  ∑ i : Fin m, a i * b (τ i)

/-- Exact atom probability of integer permutation sum. -/
def permIntAtomProb {m : ℕ} (a b : Fin m → ℤ) (x : ℤ) : ℝ :=
  ((Finset.univ.filter fun τ : Equiv.Perm (Fin m) => permIntSum a b τ = x).card : ℝ) /
    (Nat.factorial m : ℝ)

/-- Characteristic function `φ(θ) = E_τ[exp(2πi θ L(τ))]`. -/
def permIntCharFun {m : ℕ} (a b : Fin m → ℤ) (θ : ℝ) : ℂ :=
  ((Nat.factorial m : ℝ) : ℂ)⁻¹ *
    ∑ τ : Equiv.Perm (Fin m),
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((permIntSum a b τ : ℤ) : ℂ))

/-- Matrix permutation sum and CDF for Chen–Fang Berry–Esseen. -/
def permArraySum {m : ℕ} (c : Fin m → Fin m → ℝ) (τ : Equiv.Perm (Fin m)) : ℝ :=
  ∑ i : Fin m, c i (τ i)

def permArrayCDF {m : ℕ} (c : Fin m → Fin m → ℝ) (z : ℝ) : ℝ :=
  ((Finset.univ.filter fun τ : Equiv.Perm (Fin m) => permArraySum c τ ≤ z).card : ℝ) /
    (Nat.factorial m : ℝ)

def stdNormalPDF (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)

def stdNormalCDF (z : ℝ) : ℝ :=
  ∫ x in Set.Iic z, stdNormalPDF x

/-- Mean of an integer sequence on `Fin m`. -/
def permIntMean {m : ℕ} (a : Fin m → ℤ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, (a i : ℝ)

/-- Centered sum of squares of an integer sequence on `Fin m`. -/
def permIntCenteredSq {m : ℕ} (a : Fin m → ℤ) : ℝ :=
  ∑ i : Fin m, ((a i : ℝ) - permIntMean a) ^ 2

/-- Variance of the integer permutation sum. -/
def permIntVariance {m : ℕ} (a b : Fin m → ℤ) : ℝ :=
  permIntCenteredSq a * permIntCenteredSq b / ((m : ℝ) - 1)

/-- Normalized centered matrix used in the Chen–Fang Berry–Esseen bound. -/
def permCenteredMatrix {m : ℕ} (a b : Fin m → ℤ) : Fin m → Fin m → ℝ :=
  fun i j => ((a i : ℝ) - permIntMean a) * ((b j : ℝ) - permIntMean b) /
    Real.sqrt (permIntVariance a b)

/-- Proved from `RoosElementary.lean` (zero custom axioms) via `DNPTV_Inverse.lean`. -/
theorem roos_char_bound :
  ∀ {m : ℕ}, 4 ≤ m → ∀ (a b : Fin m → ℤ) (θ : ℝ),
    ‖permIntCharFun a b θ‖ ≤ Real.exp (-roosConst * roosEnergy a b θ) :=
  fun hm a b θ => roos_char_bound_proved hm a b θ

/-- Proved from `PaperLib` (`bolthausen_combinatorial_clt`, constant `451`) via `ChenFangBridge.lean`. -/
theorem chen_fang_berry_esseen :
  ∀ {m : ℕ}, 2 ≤ m → ∀ (c : Fin m → Fin m → ℝ) (M0 : ℝ),
    0 ≤ M0 →
    (∀ i, ∑ j : Fin m, c i j = 0) →
    (∀ j, ∑ i : Fin m, c i j = 0) →
    ((m : ℝ) - 1)⁻¹ * (∑ i : Fin m, ∑ j : Fin m, (c i j) ^ 2) = 1 →
    (∀ i j, |c i j| ≤ M0) →
    ∀ z : ℝ, |permArrayCDF c z - stdNormalCDF z| ≤ 451 * M0 :=
  fun hm c M0 hM0 hrow hcol hvar hbound z => by
    unfold permArrayCDF permArraySum stdNormalCDF stdNormalPDF
    exact chen_fang_berry_esseen_proved hm c M0 hM0 hrow hcol hvar hbound z

/-! ## Gaussian density helper lemmas -/

private lemma stdNormalPDF_nonneg (x : ℝ) : 0 ≤ stdNormalPDF x := by
  unfold stdNormalPDF
  have hsqrt : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
  have hinv : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr hsqrt
  exact mul_nonneg hinv (le_of_lt (Real.exp_pos _))

private lemma stdNormalPDF_eq_gaussianPDFReal (x : ℝ) :
    stdNormalPDF x = ProbabilityTheory.gaussianPDFReal 0 1 x := by
  unfold stdNormalPDF ProbabilityTheory.gaussianPDFReal
  simp [NNReal.coe_one]

private lemma integrable_stdNormalPDF : Integrable stdNormalPDF volume := by
  have hEq : stdNormalPDF = ProbabilityTheory.gaussianPDFReal 0 1 :=
    funext stdNormalPDF_eq_gaussianPDFReal
  rw [hEq]
  exact ProbabilityTheory.integrable_gaussianPDFReal 0 1

private lemma integral_stdNormalPDF_eq_one :
    ∫ x : ℝ, stdNormalPDF x = 1 := by
  have hEq : stdNormalPDF = ProbabilityTheory.gaussianPDFReal 0 1 :=
    funext stdNormalPDF_eq_gaussianPDFReal
  rw [hEq]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    (by norm_num)

private lemma stdNormalPDF_continuous : Continuous stdNormalPDF := by
  unfold stdNormalPDF
  have harg : Continuous fun x : ℝ => -(x ^ 2) / 2 := by fun_prop
  exact continuous_const.mul (Real.continuous_exp.comp harg)

private lemma integral_sq_mul_stdNormalPDF_eq_one :
    ∫ x : ℝ, x ^ 2 * stdNormalPDF x = 1 := by
  let P : Measure ℝ := ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)
  have hvar : ProbabilityTheory.variance (fun x : ℝ => x) P = 1 := by
    have h := ProbabilityTheory.variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    simp [P]
  have hcalc : ∫ x : ℝ, x ^ 2 ∂P = 1 := by
    have h := ProbabilityTheory.variance_eq_integral (μ := P) (X := fun x : ℝ => x)
      measurable_id'.aemeasurable
    rw [hvar] at h
    have hmean : (∫ x : ℝ, x ∂P) = 0 := by simp [P]
    have h' : (1 : ℝ) = ∫ x : ℝ, (x - (0 : ℝ)) ^ 2 ∂P := by
      simpa [P, hmean] using h
    simpa [sub_zero] using h'.symm
  have hsmul := ProbabilityTheory.integral_gaussianReal_eq_integral_smul (μ := (0 : ℝ))
    (v := (1 : ℝ≥0)) (f := fun x : ℝ => x ^ 2) (by norm_num : (1 : ℝ≥0) ≠ 0)
  rw [hsmul] at hcalc
  calc
    ∫ x : ℝ, x ^ 2 * stdNormalPDF x
        = ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x • (x ^ 2) := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with x
          rw [smul_eq_mul, mul_comm, ← stdNormalPDF_eq_gaussianPDFReal x]
    _ = 1 := hcalc

private lemma integrable_sq_mul_stdNormalPDF :
    Integrable (fun x : ℝ => x ^ 2 * stdNormalPDF x) volume := by
  have hbase : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
      (s := (2 : ℝ)) (by norm_num)
    simpa [Real.rpow_ofNat] using h
  have hc := hbase.const_mul ((Real.sqrt (2 * Real.pi))⁻¹)
  refine hc.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  unfold stdNormalPDF
  have harg : -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
  rw [harg]
  ring

private lemma norm_exp_I_mul_real (t θ : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))‖ = 1 := by
  have harg : Complex.I * (t : ℂ) * (θ : ℂ) = Complex.I * ((t * θ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_I_mul_ofReal]

private lemma integrable_stdNormalPDF_complex :
    Integrable (fun x : ℝ => (stdNormalPDF x : ℂ)) volume := by
  refine Integrable.mono' integrable_stdNormalPDF ?_ ?_
  · exact (Complex.continuous_ofReal.comp stdNormalPDF_continuous).aestronglyMeasurable
  · filter_upwards with x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (stdNormalPDF_nonneg x)]

private lemma integrable_stdNormalPDF_complex_mul_exp (t : ℝ) :
    Integrable (fun x : ℝ => (stdNormalPDF x : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) volume := by
  refine Integrable.mono' integrable_stdNormalPDF ?_ ?_
  · exact (Continuous.mul (Complex.continuous_ofReal.comp stdNormalPDF_continuous)
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · filter_upwards with x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (stdNormalPDF_nonneg x), norm_exp_I_mul_real t x, mul_one]

private lemma stdNormalPDF_tail_sum_le {R : ℝ} (hR : 0 < R) :
    (∫ x in Set.Iic (-R), stdNormalPDF x) +
      (∫ x in Set.Ioi R, stdNormalPDF x) ≤ 1 / R ^ 2 := by
  let S : Set ℝ := Set.Iic (-R) ∪ Set.Ioi R
  have hS_meas : MeasurableSet S := measurableSet_Iic.union measurableSet_Ioi
  have hdisj : Disjoint (Set.Iic (-R)) (Set.Ioi R) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Iic] at hx1
    simp only [Set.mem_Ioi] at hx2
    exact absurd hx2 (not_lt.mpr (le_trans hx1 (by linarith)))
  have hR2pos : 0 < R ^ 2 := pow_pos hR 2
  have hmono : ∀ x ∈ S, stdNormalPDF x ≤ (x ^ 2 / R ^ 2) * stdNormalPDF x := by
    intro x hx
    have hpdf : 0 ≤ stdNormalPDF x := stdNormalPDF_nonneg x
    have hsq : R ^ 2 ≤ x ^ 2 := by
      rw [sq]
      rcases hx with hx | hx
      · -- x ≤ -R
        simp only [Set.mem_Iic] at hx
        have hxneg : x ≤ 0 := by linarith
        have habs : |R| ≤ |x| := by
          rw [abs_of_pos hR, abs_of_nonpos hxneg]
          linarith
        have h := (sq_le_sq (a := R) (b := x)).mpr habs
        simpa [sq] using h
      · simp only [Set.mem_Ioi] at hx
        have hxpos : 0 ≤ x := by linarith
        have habs : |R| ≤ |x| := by
          rw [abs_of_pos hR, abs_of_nonneg hxpos]
          linarith
        have h := (sq_le_sq (a := R) (b := x)).mpr habs
        simpa [sq] using h
    have h1 : (1 : ℝ) ≤ x ^ 2 / R ^ 2 := by
      rw [le_div_iff₀ hR2pos]
      linarith
    calc
      stdNormalPDF x = 1 * stdNormalPDF x := by ring
      _ ≤ (x ^ 2 / R ^ 2) * stdNormalPDF x :=
        mul_le_mul_of_nonneg_right h1 hpdf
  have hg_global : Integrable (fun x : ℝ => (x ^ 2 / R ^ 2) * stdNormalPDF x) volume := by
    have h := integrable_sq_mul_stdNormalPDF.const_mul ((R ^ 2)⁻¹)
    refine h.congr (Eventually.of_forall fun x => ?_)
    ring
  have hmono_int :
      (∫ x in S, stdNormalPDF x) ≤ ∫ x in S, (x ^ 2 / R ^ 2) * stdNormalPDF x :=
    setIntegral_mono_on integrable_stdNormalPDF.integrableOn hg_global.integrableOn
      hS_meas hmono
  have hsplit : (∫ x in S, stdNormalPDF x) =
      (∫ x in Set.Iic (-R), stdNormalPDF x) +
        (∫ x in Set.Ioi R, stdNormalPDF x) := by
    dsimp [S]
    exact setIntegral_union hdisj measurableSet_Ioi
      integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn
  have hrewrite : (∫ x in S, (x ^ 2 / R ^ 2) * stdNormalPDF x) =
      (R ^ 2)⁻¹ * ∫ x in S, x ^ 2 * stdNormalPDF x := by
    have hfun : (fun x : ℝ => (x ^ 2 / R ^ 2) * stdNormalPDF x) =
        fun x : ℝ => (R ^ 2)⁻¹ * (x ^ 2 * stdNormalPDF x) := by
      ext x
      ring
    rw [hfun, integral_const_mul]
  have htail_le : (∫ x in S, x ^ 2 * stdNormalPDF x) ≤ 1 := by
    have hle := setIntegral_le_integral (s := S) integrable_sq_mul_stdNormalPDF
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg x) (stdNormalPDF_nonneg x))
    rw [integral_sq_mul_stdNormalPDF_eq_one] at hle
    exact hle
  have hinv_nonneg : 0 ≤ (R ^ 2)⁻¹ := inv_nonneg.mpr hR2pos.le
  calc
    (∫ x in Set.Iic (-R), stdNormalPDF x) +
        (∫ x in Set.Ioi R, stdNormalPDF x)
        = ∫ x in S, stdNormalPDF x := hsplit.symm
    _ ≤ ∫ x in S, (x ^ 2 / R ^ 2) * stdNormalPDF x := hmono_int
    _ = (R ^ 2)⁻¹ * ∫ x in S, x ^ 2 * stdNormalPDF x := hrewrite
    _ ≤ (R ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left htail_le hinv_nonneg
    _ = 1 / R ^ 2 := by ring

private lemma exp_tail_sum_le {K : ℝ} (hK : 0 < K) :
    (∫ x in Set.Iic (-K), Real.exp (-(x ^ 2) / 2)) +
      (∫ x in Set.Ioi K, Real.exp (-(x ^ 2) / 2)) ≤
      Real.sqrt (2 * Real.pi) / K ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hEq : ∀ x : ℝ, Real.exp (-(x ^ 2) / 2) =
      Real.sqrt (2 * Real.pi) * stdNormalPDF x := by
    intro x
    unfold stdNormalPDF
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
  have hIic : (∫ x in Set.Iic (-K), Real.exp (-(x ^ 2) / 2)) =
      Real.sqrt (2 * Real.pi) * ∫ x in Set.Iic (-K), stdNormalPDF x := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Iic (fun x _ => hEq x)
  have hIoi : (∫ x in Set.Ioi K, Real.exp (-(x ^ 2) / 2)) =
      Real.sqrt (2 * Real.pi) * ∫ x in Set.Ioi K, stdNormalPDF x := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x _ => hEq x)
  have htail := stdNormalPDF_tail_sum_le hK
  have hmul := mul_le_mul_of_nonneg_left htail (le_of_lt hsqrt_pos)
  calc
    (∫ x in Set.Iic (-K), Real.exp (-(x ^ 2) / 2)) +
        (∫ x in Set.Ioi K, Real.exp (-(x ^ 2) / 2))
        = Real.sqrt (2 * Real.pi) *
            ((∫ x in Set.Iic (-K), stdNormalPDF x) +
              (∫ x in Set.Ioi K, stdNormalPDF x)) := by
          rw [hIic, hIoi, mul_add]
    _ ≤ Real.sqrt (2 * Real.pi) * (1 / K ^ 2) := hmul
    _ = Real.sqrt (2 * Real.pi) / K ^ 2 := by ring

private lemma integral_interval_eq_integral_sub_tails {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Integrable f volume) {R : ℝ} (hR : 0 < R) :
    ∫ x in (-R)..R, f x =
      (∫ x : ℝ, f x) - (∫ x in Set.Iic (-R), f x) - (∫ x in Set.Ioi R, f x) := by
  let s : Set ℝ := Set.Ioc (-R) R
  have hs : MeasurableSet s := measurableSet_Ioc
  have hdisj : Disjoint (Set.Iic (-R)) (Set.Ioi R) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Iic] at hx1
    simp only [Set.mem_Ioi] at hx2
    exact absurd hx2 (not_lt.mpr (le_trans hx1 (by linarith)))
  have hcompl : sᶜ = Set.Iic (-R) ∪ Set.Ioi R := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro hx
      by_cases h1 : x ≤ -R
      · exact Or.inl h1
      · right
        have hxgt : -R < x := lt_of_not_ge h1
        by_contra h2
        exact hx ⟨hxgt, le_of_not_gt h2⟩
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hcompl_int : (∫ x in sᶜ, f x) =
      (∫ x in Set.Iic (-R), f x) + (∫ x in Set.Ioi R, f x) := by
    rw [hcompl]
    exact setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn
  have hmain := integral_add_compl hs hf
  rw [hcompl_int] at hmain
  have hA : (∫ x in Set.Ioc (-R) R, f x) =
      (∫ x : ℝ, f x) -
        ((∫ x in Set.Iic (-R), f x) + (∫ x in Set.Ioi R, f x)) :=
    eq_sub_of_add_eq hmain
  rw [intervalIntegral.integral_of_le (by linarith [hR]), hA]
  abel

private lemma setIntegral_Iic_add_interval {f : ℝ → ℝ} (hf : Integrable f volume)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Set.Iic b, f x) = (∫ x in Set.Iic a, f x) + ∫ x in a..b, f x := by
  have hunion : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      by_cases h : x ≤ a
      · exact Or.inl h
      · exact Or.inr ⟨lt_of_not_ge h, hx⟩
    · rintro (h | h)
      · exact le_trans h hab
      · exact h.2
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact absurd hx2.1 (not_lt.mpr hx1)
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc hf.integrableOn hf.integrableOn,
    intervalIntegral.integral_of_le hab]

private lemma setIntegral_Iic_sub_interval {f : ℝ → ℝ} (hf : Integrable f volume)
    {a b : ℝ} (hba : b ≤ a) :
    (∫ x in Set.Iic b, f x) = (∫ x in Set.Iic a, f x) - ∫ x in b..a, f x := by
  have hunion : Set.Iic a = Set.Iic b ∪ Set.Ioc b a := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      by_cases h : x ≤ b
      · exact Or.inl h
      · exact Or.inr ⟨lt_of_not_ge h, hx⟩
    · rintro (h | h)
      · exact le_trans h hba
      · exact h.2
  have hdisj : Disjoint (Set.Iic b) (Set.Ioc b a) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact absurd hx2.1 (not_lt.mpr hx1)
  have h2 : (∫ x in Set.Iic a, f x) =
      (∫ x in Set.Iic b, f x) + ∫ x in Set.Ioc b a, f x := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hf.integrableOn hf.integrableOn]
  rw [← intervalIntegral.integral_of_le hba] at h2
  linarith

private lemma stdNormalCDF_hasDerivAt (x : ℝ) :
    HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
  have hfcont : Continuous stdNormalPDF := stdNormalPDF_continuous
  have hfint : Integrable stdNormalPDF volume := integrable_stdNormalPDF
  let C0 : ℝ := ∫ t in Set.Iic (0 : ℝ), stdNormalPDF t
  rcases lt_trichotomy x 0 with hxneg | hxzero | hxpos
  · have heq : stdNormalCDF =ᶠ[𝓝 x]
        fun z : ℝ => C0 - ∫ t in z..(0 : ℝ), stdNormalPDF t := by
      filter_upwards [Iio_mem_nhds hxneg] with z hz
      have hzle : z ≤ 0 := le_of_lt hz
      change (∫ t in Set.Iic z, stdNormalPDF t) =
        C0 - ∫ t in z..(0 : ℝ), stdNormalPDF t
      exact setIntegral_Iic_sub_interval hfint hzle
    have hleft := intervalIntegral.integral_hasDerivAt_left
      (f := stdNormalPDF) (a := x) (b := (0 : ℝ))
      (hfcont.intervalIntegrable x 0)
      hfcont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hfcont.continuousAt
    have hderiv : HasDerivAt (fun z : ℝ => C0 - ∫ t in z..(0 : ℝ), stdNormalPDF t)
        (stdNormalPDF x) x := by
      have h1 := hleft.neg
      have h2 := h1.const_add C0
      simpa [sub_eq_add_neg] using h2
    exact hderiv.congr_of_eventuallyEq heq
  · subst x
    have hIci : HasDerivWithinAt stdNormalCDF (stdNormalPDF 0) (Set.Ici (0 : ℝ)) 0 := by
      have hbase : HasDerivAt (fun z : ℝ => C0 + ∫ t in (0 : ℝ)..z, stdNormalPDF t)
          (stdNormalPDF 0) 0 := by
        have h0 := intervalIntegral.integral_hasDerivAt_right
          (f := stdNormalPDF) (a := (0 : ℝ)) (b := (0 : ℝ))
          (hfcont.intervalIntegrable 0 0)
          hfcont.aestronglyMeasurable.stronglyMeasurableAtFilter
          hfcont.continuousAt
        exact h0.const_add C0
      have heq : stdNormalCDF =ᶠ[𝓝[Set.Ici (0 : ℝ)] 0]
          fun z : ℝ => C0 + ∫ t in (0 : ℝ)..z, stdNormalPDF t := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hzle : (0 : ℝ) ≤ z := hz
        change (∫ t in Set.Iic z, stdNormalPDF t) =
          C0 + ∫ t in (0 : ℝ)..z, stdNormalPDF t
        exact setIntegral_Iic_add_interval hfint hzle
      exact hbase.hasDerivWithinAt.congr_of_eventuallyEq heq (by simp [stdNormalCDF, C0])
    have hIic : HasDerivWithinAt stdNormalCDF (stdNormalPDF 0) (Set.Iic (0 : ℝ)) 0 := by
      have hleft := intervalIntegral.integral_hasDerivAt_left
        (f := stdNormalPDF) (a := (0 : ℝ)) (b := (0 : ℝ))
        (hfcont.intervalIntegrable 0 0)
        hfcont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hfcont.continuousAt
      have hbase : HasDerivAt (fun z : ℝ => C0 - ∫ t in z..(0 : ℝ), stdNormalPDF t)
          (stdNormalPDF 0) 0 := by
        have h1 := hleft.neg
        have h2 := h1.const_add C0
        simpa [sub_eq_add_neg] using h2
      have heq : stdNormalCDF =ᶠ[𝓝[Set.Iic (0 : ℝ)] 0]
          fun z : ℝ => C0 - ∫ t in z..(0 : ℝ), stdNormalPDF t := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hzle : z ≤ 0 := hz
        change (∫ t in Set.Iic z, stdNormalPDF t) =
          C0 - ∫ t in z..(0 : ℝ), stdNormalPDF t
        exact setIntegral_Iic_sub_interval hfint hzle
      exact hbase.hasDerivWithinAt.congr_of_eventuallyEq heq (by simp [stdNormalCDF, C0])
    have hunion := hIci.union hIic
    have hset : (Set.Ici (0 : ℝ) ∪ Set.Iic (0 : ℝ)) = Set.univ := by
      ext z
      simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_univ, iff_true]
      exact le_total 0 z
    rw [hset] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · have heq : stdNormalCDF =ᶠ[𝓝 x]
        fun z : ℝ => C0 + ∫ t in (0 : ℝ)..z, stdNormalPDF t := by
      filter_upwards [Ioi_mem_nhds hxpos] with z hz
      have hzle : (0 : ℝ) ≤ z := le_of_lt hz
      change (∫ t in Set.Iic z, stdNormalPDF t) =
        C0 + ∫ t in (0 : ℝ)..z, stdNormalPDF t
      exact setIntegral_Iic_add_interval hfint hzle
    have hright := intervalIntegral.integral_hasDerivAt_right
      (f := stdNormalPDF) (a := (0 : ℝ)) (b := x)
      (hfcont.intervalIntegrable 0 x)
      hfcont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hfcont.continuousAt
    have hderiv : HasDerivAt (fun z : ℝ => C0 + ∫ t in (0 : ℝ)..z, stdNormalPDF t)
        (stdNormalPDF x) x := hright.const_add C0
    exact hderiv.congr_of_eventuallyEq heq

private lemma stdNormalCDF_continuous : Continuous stdNormalCDF :=
  continuous_iff_continuousAt.mpr fun x => (stdNormalCDF_hasDerivAt x).continuousAt

private lemma stdNormal_ibp (R t : ℝ) :
    (∫ x in (-R)..R, (stdNormalPDF x : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) =
      (stdNormalCDF R : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (R : ℂ)) -
        (stdNormalCDF (-R) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * ((-R : ℝ) : ℂ)) -
        Complex.I * (t : ℂ) * ∫ x in (-R)..R,
          (stdNormalCDF x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
  let u : ℝ → ℂ := fun x => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
  let u' : ℝ → ℂ := fun x => Complex.I * (t : ℂ) *
    Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
  let v : ℝ → ℂ := fun x => (stdNormalCDF x : ℂ)
  let v' : ℝ → ℂ := fun x => (stdNormalPDF x : ℂ)
  have hcont_lin : Continuous fun x : ℝ => Complex.I * (t : ℂ) * (x : ℂ) :=
    continuous_const.mul Complex.continuous_ofReal
  have hcont_u : Continuous u := Complex.continuous_exp.comp hcont_lin
  have hcont_u' : Continuous u' := continuous_const.mul hcont_u
  have hu_deriv : ∀ x ∈ Set.uIcc (-R) R, HasDerivAt u (u' x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hbase : HasDerivAt (fun y : ℝ => Complex.I * (t : ℂ) * (y : ℂ))
        (Complex.I * (t : ℂ)) x := by
      simpa using h1.const_mul (Complex.I * (t : ℂ))
    have hcexp := hbase.cexp
    simpa [u, u', mul_comm, mul_left_comm, mul_assoc] using hcexp
  have hv_deriv : ∀ x ∈ Set.uIcc (-R) R, HasDerivAt v (v' x) x := by
    intro x _
    exact (stdNormalCDF_hasDerivAt x).ofReal_comp
  have hv'_cont : Continuous v' := Complex.continuous_ofReal.comp stdNormalPDF_continuous
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
    (u := u) (u' := u') (v := v) (v' := v')
    hu_deriv hv_deriv (hcont_u'.intervalIntegrable (-R) R)
    (hv'_cont.intervalIntegrable (-R) R)
  have hLHS : (∫ x in (-R)..R, (stdNormalPDF x : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) =
      ∫ x in (-R)..R, u x * v' x := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [u, v']
    ring
  have hJ : (∫ x in (-R)..R, u' x * v x) =
      Complex.I * (t : ℂ) * ∫ x in (-R)..R,
        (stdNormalCDF x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
    have hfun : (fun x : ℝ => u' x * v x) =
        fun x : ℝ => Complex.I * (t : ℂ) *
          ((stdNormalCDF x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) := by
      ext x
      dsimp [u', v]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  calc
    (∫ x in (-R)..R, (stdNormalPDF x : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
        = ∫ x in (-R)..R, u x * v' x := hLHS
    _ = u R * v R - u (-R) * v (-R) - ∫ x in (-R)..R, u' x * v x := hIBP
    _ = (stdNormalCDF R : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (R : ℂ)) -
        (stdNormalCDF (-R) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * ((-R : ℝ) : ℂ)) -
        Complex.I * (t : ℂ) * ∫ x in (-R)..R,
          (stdNormalCDF x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
      rw [hJ]
      dsimp [u, v]
      ring

private lemma stdNormalPDF_complex_eq (x : ℝ) :
    (stdNormalPDF x : ℂ) =
      ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) * Complex.exp (-((x : ℂ) ^ 2) / 2) := by
  unfold stdNormalPDF
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
  have harg : ↑(-(x ^ 2) / 2 : ℝ) = -(((x : ℂ) ^ 2) / 2) := by
    push_cast
    ring
  rw [harg]
  congr 1
  ring_nf

private lemma integral_stdNormalPDF_mul_exp (t : ℝ) :
    (∫ x : ℝ, (stdNormalPDF x : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) =
      Complex.exp (-(((t : ℂ) ^ 2) / 2)) := by
  have hcpow : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 * Real.pi) : ℂ) := by
    have h1 : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1]
    have hexp_eq : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hexp_eq]
    rw [← Complex.ofReal_cpow (x := 2 * Real.pi) (by positivity) (y := (1 / 2 : ℝ))]
    congr 1
    rw [Real.sqrt_eq_rpow]
  have hb : 0 < ((1 / 2 : ℂ)).re := by norm_num
  have hf := fourierIntegral_gaussian (b := (1 / 2 : ℂ)) hb (t : ℂ)
  have hInt : (∫ x : ℝ, (stdNormalPDF x : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) =
      ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) *
        ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2) := by
    rw [← integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    have harg : -((x : ℂ) ^ 2) / 2 = -(1 / 2 : ℂ) * (x : ℂ) ^ 2 := by ring
    rw [stdNormalPDF_complex_eq x, harg]
    ring
  have hf' : (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
      Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2)) =
      ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-((t : ℂ) ^ 2) / (4 * (1 / 2 : ℂ))) := hf
  rw [hInt, hf', hcpow]
  have hden : (4 : ℂ) * (1 / 2 : ℂ) = 2 := by norm_num
  rw [hden]
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
  congr 1
  ring

private lemma integral_exp_gaussian_scaled {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * x ^ 2)
      = 1 / (Real.sqrt (2 * Real.pi) * σ) := by
  have h := integral_gaussian (b := 2 * Real.pi ^ 2 * σ ^ 2)
  rw [h]
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 ?_
  have hleft : (Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * σ ^ 2))) ^ 2 =
      Real.pi / (2 * Real.pi ^ 2 * σ ^ 2) := Real.sq_sqrt (by positivity)
  have hright : (1 / (Real.sqrt (2 * Real.pi) * σ)) ^ 2 =
      1 / (2 * Real.pi * σ ^ 2) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
  rw [hleft, hright]
  field_simp [Real.pi_ne_zero, hσ.ne']

/-! ## Variance lower bound -/

private lemma sum_range_linear_C4 (c : ℕ) :
    (∑ i ∈ Finset.range c, (i : ℝ)) = (c : ℝ) * ((c : ℝ) - 1) / 2 := by
  induction c with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private lemma sum_range_sq_C4 (c : ℕ) :
    (∑ i ∈ Finset.range c, (i : ℝ) ^ 2) =
      (c : ℝ) * ((c : ℝ) - 1) * (2 * (c : ℝ) - 1) / 6 := by
  induction c with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private lemma sum_sq_sub_range_C4 (c : ℕ) :
    (∑ i ∈ Finset.range c, ∑ j ∈ Finset.range c, ((i : ℝ) - (j : ℝ)) ^ 2) =
      (c : ℝ) ^ 2 * ((c : ℝ) ^ 2 - 1) / 6 := by
  have hlin := sum_range_linear_C4 c
  have hsq := sum_range_sq_C4 c
  have hinner : ∀ i : ℕ,
      (∑ j ∈ Finset.range c, ((i : ℝ) - (j : ℝ)) ^ 2) =
        (c : ℝ) * (i : ℝ) ^ 2 -
          2 * (i : ℝ) * (c : ℝ) * ((c : ℝ) - 1) / 2 +
          (c : ℝ) * ((c : ℝ) - 1) * (2 * (c : ℝ) - 1) / 6 := by
    intro i
    have h1 : (∑ j ∈ Finset.range c, ((i : ℝ) - (j : ℝ)) ^ 2) =
        ∑ j ∈ Finset.range c,
          ((i : ℝ) ^ 2 - 2 * (i : ℝ) * (j : ℝ) + (j : ℝ) ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h2 : (∑ j ∈ Finset.range c,
          ((i : ℝ) ^ 2 - 2 * (i : ℝ) * (j : ℝ) + (j : ℝ) ^ 2)) =
        (∑ j ∈ Finset.range c, (i : ℝ) ^ 2) -
          (∑ j ∈ Finset.range c, 2 * (i : ℝ) * (j : ℝ)) +
          (∑ j ∈ Finset.range c, (j : ℝ) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h3 : (∑ j ∈ Finset.range c, (i : ℝ) ^ 2) = (c : ℝ) * (i : ℝ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h4 : (∑ j ∈ Finset.range c, 2 * (i : ℝ) * (j : ℝ)) =
        2 * (i : ℝ) * (c : ℝ) * ((c : ℝ) - 1) / 2 := by
      rw [← Finset.mul_sum, hlin]
      ring
    rw [h1, h2, h3, h4, hsq]
  calc
    (∑ i ∈ Finset.range c, ∑ j ∈ Finset.range c, ((i : ℝ) - (j : ℝ)) ^ 2)
        = ∑ i ∈ Finset.range c,
            ((c : ℝ) * (i : ℝ) ^ 2 -
              2 * (i : ℝ) * (c : ℝ) * ((c : ℝ) - 1) / 2 +
              (c : ℝ) * ((c : ℝ) - 1) * (2 * (c : ℝ) - 1) / 6) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hinner i
    _ = (c : ℝ) * (∑ i ∈ Finset.range c, (i : ℝ) ^ 2) -
          (2 * (c : ℝ) * ((c : ℝ) - 1) / 2) * (∑ i ∈ Finset.range c, (i : ℝ)) +
          (c : ℝ) * ((c : ℝ) * ((c : ℝ) - 1) * (2 * (c : ℝ) - 1) / 6) := by
            have hs1 : (∑ i ∈ Finset.range c, (c : ℝ) * (i : ℝ) ^ 2) =
                (c : ℝ) * (∑ i ∈ Finset.range c, (i : ℝ) ^ 2) := by
              rw [Finset.mul_sum]
            have hs2 : (∑ i ∈ Finset.range c,
                  2 * (i : ℝ) * (c : ℝ) * ((c : ℝ) - 1) / 2) =
                (2 * (c : ℝ) * ((c : ℝ) - 1) / 2) *
                  (∑ i ∈ Finset.range c, (i : ℝ)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
            have hs3 : (∑ i ∈ Finset.range c,
                  ((c : ℝ) * ((c : ℝ) - 1) *
                    (2 * (c : ℝ) - 1) / 6)) =
                (c : ℝ) * ((c : ℝ) * ((c : ℝ) - 1) *
                  (2 * (c : ℝ) - 1) / 6) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            rw [hs1, hs2, hs3]
    _ = (c : ℝ) ^ 2 * ((c : ℝ) ^ 2 - 1) / 6 := by
            rw [hlin, hsq]
            ring

private lemma orderEmb_fin_sub_ge_C4 {c : ℕ} (u : Fin c ↪o ℤ) :
    ∀ i j : Fin c, i ≤ j → ((j.1 : ℤ) - (i.1 : ℤ)) ≤ u j - u i := by
  intro i j hij
  have hmain : ∀ k (hk : i.1 ≤ k) (hkc : k < c),
      ((k : ℤ) - (i.1 : ℤ)) ≤ u ⟨k, hkc⟩ - u i := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro hkc
      have hidx : (⟨i.1, hkc⟩ : Fin c) = i := by ext; rfl
      simp [hidx]
    | succ n hik ih =>
      intro hnc
      have hnlt : n < c := by omega
      have h1 := ih hnlt
      have hlt : (⟨n, hnlt⟩ : Fin c) < ⟨n + 1, hnc⟩ := by
        change n < n + 1
        omega
      have hmono := u.strictMono hlt
      have h2 : (1 : ℤ) ≤ u ⟨n + 1, hnc⟩ - u ⟨n, hnlt⟩ := by omega
      have hcast : (((n + 1 : ℕ) : ℤ) - (i.1 : ℤ)) =
          ((n : ℤ) - (i.1 : ℤ)) + 1 := by push_cast; ring
      rw [hcast]
      linarith
  exact hmain j.1 hij j.2

private lemma sum_sq_distinct_int_ge_exact (S : Finset ℤ) :
    ((S.card : ℝ) ^ 2 * ((S.card : ℝ) ^ 2 - 1)) / 6 ≤
      ∑ x ∈ S, ∑ y ∈ S, ((x - y : ℤ) : ℝ) ^ 2 := by
  classical
  let c : ℕ := S.card
  let u : Fin c ↪o ℤ := S.orderEmbOfFin rfl
  have hS_eq : S = (Finset.univ : Finset (Fin c)).image u := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem S rfl i
    · rw [Finset.card_image_of_injective (Finset.univ : Finset (Fin c)) u.injective]
      simp [c]
  have hsum_image : ∀ F : ℤ → ℝ,
      (∑ x ∈ S, F x) = ∑ i : Fin c, F (u i) := by
    intro F
    rw [hS_eq]
    simpa using (Finset.sum_image (f := F) (s := (Finset.univ : Finset (Fin c)))
      (g := u) u.injective.injOn)
  have hpair : ∀ i j : Fin c,
      (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2 ≤ ((u i - u j : ℤ) : ℝ) ^ 2 := by
    intro i j
    rcases le_total i.1 j.1 with hij | hij
    · have hle_int := orderEmb_fin_sub_ge_C4 u i j hij
      have hleR : ((j.1 : ℝ) - (i.1 : ℝ)) ≤ ((u j - u i : ℤ) : ℝ) := by
        have h' : (((j.1 : ℤ) - (i.1 : ℤ)) : ℝ) ≤ ((u j - u i : ℤ) : ℝ) := by
          exact_mod_cast hle_int
        push_cast at h'
        push_cast
        exact h'
      have hA0 : 0 ≤ (j.1 : ℝ) - (i.1 : ℝ) := by
        have h' : (0 : ℤ) ≤ (j.1 : ℤ) - (i.1 : ℤ) := by omega
        have h'' : (0 : ℝ) ≤ ((j.1 : ℤ) - (i.1 : ℤ) : ℤ) := by exact_mod_cast h'
        push_cast at h''
        exact h''
      have hB0 : 0 ≤ ((u j - u i : ℤ) : ℝ) := le_trans hA0 hleR
      have hsq : ((j.1 : ℝ) - (i.1 : ℝ)) ^ 2 ≤ ((u j - u i : ℤ) : ℝ) ^ 2 := by
        have hmul := mul_le_mul hleR hleR hA0 hB0
        simpa [pow_two] using hmul
      calc (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2
          = ((j.1 : ℝ) - (i.1 : ℝ)) ^ 2 := by ring
        _ ≤ ((u j - u i : ℤ) : ℝ) ^ 2 := hsq
        _ = ((u i - u j : ℤ) : ℝ) ^ 2 := by push_cast; ring
    · have hle_int := orderEmb_fin_sub_ge_C4 u j i hij
      have hleR : ((i.1 : ℝ) - (j.1 : ℝ)) ≤ ((u i - u j : ℤ) : ℝ) := by
        have h' : (((i.1 : ℤ) - (j.1 : ℤ)) : ℝ) ≤ ((u i - u j : ℤ) : ℝ) := by
          exact_mod_cast hle_int
        push_cast at h'
        push_cast
        exact h'
      have hA0 : 0 ≤ (i.1 : ℝ) - (j.1 : ℝ) := by
        have h' : (0 : ℤ) ≤ (i.1 : ℤ) - (j.1 : ℤ) := by omega
        have h'' : (0 : ℝ) ≤ ((i.1 : ℤ) - (j.1 : ℤ) : ℤ) := by exact_mod_cast h'
        push_cast at h''
        exact h''
      have hB0 : 0 ≤ ((u i - u j : ℤ) : ℝ) := le_trans hA0 hleR
      have hsq : ((i.1 : ℝ) - (j.1 : ℝ)) ^ 2 ≤ ((u i - u j : ℤ) : ℝ) ^ 2 := by
        have hmul := mul_le_mul hleR hleR hA0 hB0
        simpa [pow_two] using hmul
      calc (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2
          = ((i.1 : ℝ) - (j.1 : ℝ)) ^ 2 := by ring
        _ ≤ ((u i - u j : ℤ) : ℝ) ^ 2 := hsq
  have hsum_fin_le :
      (∑ i : Fin c, ∑ j : Fin c,
        ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2)) ≤
      ∑ i : Fin c, ∑ j : Fin c, ((u i - u j : ℤ) : ℝ) ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact hpair i j
  have hfin_eq_range :
      (∑ i : Fin c, ∑ j : Fin c,
        ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2)) =
      (∑ i ∈ Finset.range c, ∑ j ∈ Finset.range c,
        (((i : ℝ) - (j : ℝ)) ^ 2)) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ∑ j : Fin c, ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2)) c]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ => (((i : ℝ) - (j : ℝ)) ^ 2)) c]
  have hfin_ge : (((c : ℝ) ^ 2 * ((c : ℝ) ^ 2 - 1)) / 6) ≤
      ∑ i : Fin c, ∑ j : Fin c, ((u i - u j : ℤ) : ℝ) ^ 2 := by
    calc (((c : ℝ) ^ 2 * ((c : ℝ) ^ 2 - 1)) / 6)
        = (∑ i ∈ Finset.range c, ∑ j ∈ Finset.range c,
            (((i : ℝ) - (j : ℝ)) ^ 2)) := (sum_sq_sub_range_C4 c).symm
      _ = (∑ i : Fin c, ∑ j : Fin c,
            ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2)) := hfin_eq_range.symm
      _ ≤ ∑ i : Fin c, ∑ j : Fin c, ((u i - u j : ℤ) : ℝ) ^ 2 := hsum_fin_le
  have hsum_image2 :
      (∑ x ∈ S, ∑ y ∈ S, ((x - y : ℤ) : ℝ) ^ 2) =
      ∑ i : Fin c, ∑ j : Fin c, ((u i - u j : ℤ) : ℝ) ^ 2 := by
    calc
      (∑ x ∈ S, ∑ y ∈ S, ((x - y : ℤ) : ℝ) ^ 2)
          = ∑ x ∈ S, ∑ j : Fin c, ((x - u j : ℤ) : ℝ) ^ 2 := by
              apply Finset.sum_congr rfl
              intro x hx
              exact hsum_image (fun y => ((x - y : ℤ) : ℝ) ^ 2)
      _ = ∑ i : Fin c, ∑ j : Fin c, ((u i - u j : ℤ) : ℝ) ^ 2 := by
              exact hsum_image (fun x => ∑ j : Fin c, ((x - u j : ℤ) : ℝ) ^ 2)
  calc ((S.card : ℝ) ^ 2 * ((S.card : ℝ) ^ 2 - 1)) / 6
      = ((c : ℝ) ^ 2 * ((c : ℝ) ^ 2 - 1)) / 6 := by simp [c]
    _ ≤ ∑ i : Fin c, ∑ j : Fin c, ((u i - u j : ℤ) : ℝ) ^ 2 := hfin_ge
    _ = ∑ x ∈ S, ∑ y ∈ S, ((x - y : ℤ) : ℝ) ^ 2 := hsum_image2.symm

private lemma sum_pair_diff_sq_eq {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2) =
      2 * (m : ℝ) * ∑ i : Fin m, (f i - (m : ℝ)⁻¹ * ∑ j : Fin m, f j) ^ 2 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  let S : ℝ := ∑ i : Fin m, f i
  let Q : ℝ := ∑ i : Fin m, (f i) ^ 2
  have hsumQ : (∑ i : Fin m, (f i) ^ 2) = Q := rfl
  have hsumS : (∑ i : Fin m, f i) = S := rfl
  have hinner : ∀ i : Fin m,
      (∑ j : Fin m, (f i - f j) ^ 2) =
        (m : ℝ) * (f i) ^ 2 - 2 * f i * S + Q := by
    intro i
    have hsplit : (∑ j : Fin m, (f i - f j) ^ 2) =
        (∑ j : Fin m, (f i) ^ 2) - (∑ j : Fin m, 2 * f i * f j) +
          (∑ j : Fin m, (f j) ^ 2) := by
      have : (fun j : Fin m => (f i - f j) ^ 2) =
          fun j : Fin m => (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := by
        ext j
        ring
      rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hc : (∑ _j : Fin m, (f i) ^ 2) = (m : ℝ) * (f i) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : (∑ j : Fin m, 2 * f i * f j) = 2 * f i * S := by
      dsimp [S]
      rw [Finset.mul_sum]
    rw [hsplit, hc, hmul, hsumQ]
  have hterm : (∑ i : Fin m, 2 * f i * S) = 2 * S ^ 2 := by
    calc
      (∑ i : Fin m, 2 * f i * S) = (∑ i : Fin m, 2 * f i) * S := by
        rw [Finset.sum_mul]
      _ = (2 * ∑ i : Fin m, f i) * S := by rw [← Finset.mul_sum]
      _ = (2 * S) * S := by rw [hsumS]
      _ = 2 * S ^ 2 := by ring
  have hconstQ : (∑ _i : Fin m, Q) = (m : ℝ) * Q := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpair : (∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2) =
      2 * (m : ℝ) * Q - 2 * S ^ 2 := by
    calc
      (∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2)
          = ∑ i : Fin m, ((m : ℝ) * (f i) ^ 2 - 2 * f i * S + Q) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hinner i
      _ = (∑ i : Fin m, (m : ℝ) * (f i) ^ 2) -
            (∑ i : Fin m, 2 * f i * S) + (∑ _i : Fin m, Q) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (m : ℝ) * Q - 2 * S ^ 2 + (m : ℝ) * Q := by
            rw [← Finset.mul_sum, hsumQ, hterm, hconstQ]
      _ = 2 * (m : ℝ) * Q - 2 * S ^ 2 := by ring
  have hcenter :
      (∑ i : Fin m, (f i - (m : ℝ)⁻¹ * ∑ j : Fin m, f j) ^ 2) =
        Q - S ^ 2 / (m : ℝ) := by
    let μ : ℝ := (m : ℝ)⁻¹ * S
    change (∑ i : Fin m, (f i - μ) ^ 2) = Q - S ^ 2 / (m : ℝ)
    have h1 : (∑ i : Fin m, (f i - μ) ^ 2) =
        (∑ i : Fin m, (f i) ^ 2) - (∑ i : Fin m, 2 * μ * f i) +
          (∑ _i : Fin m, μ ^ 2) := by
      have : (fun i : Fin m => (f i - μ) ^ 2) =
          fun i : Fin m => (f i) ^ 2 - 2 * μ * f i + μ ^ 2 := by
        ext i
        ring
      rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have htermμ : (∑ i : Fin m, 2 * μ * f i) = 2 * μ * S := by
      dsimp [S]
      rw [Finset.mul_sum]
    have hconstμ : (∑ _i : Fin m, μ ^ 2) = (m : ℝ) * μ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h1, hsumQ, htermμ, hconstμ]
    dsimp [μ]
    field_simp [hmR]
    ring
  rw [hpair, hcenter]
  field_simp [hmR]

private lemma permIntCenteredSq_lower {m : ℕ} (hm : 4 ≤ m)
    (a : Fin m → ℤ) (ha : Function.Injective a) :
    (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 12 ≤ permIntCenteredSq a := by
  have hmpos : 0 < m := by omega
  let f : Fin m → ℝ := fun i => (a i : ℝ)
  let S : Finset ℤ := (Finset.univ : Finset (Fin m)).image a
  have hScard : S.card = m := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ ha]
    simp
  have hsum_image : ∀ F : ℤ → ℝ, (∑ x ∈ S, F x) = ∑ i : Fin m, F (a i) := by
    intro F
    have hS_eq : S = (Finset.univ : Finset (Fin m)).image a := rfl
    rw [hS_eq]
    simpa using (Finset.sum_image (f := F) (s := (Finset.univ : Finset (Fin m)))
      (g := a) ha.injOn)
  have hpair_sum : (∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2) =
      ∑ x ∈ S, ∑ y ∈ S, ((x - y : ℤ) : ℝ) ^ 2 := by
    calc
      (∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2)
          = ∑ i : Fin m, ∑ y ∈ S, (((a i : ℝ) - (y : ℝ)) ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            exact (hsum_image (fun y : ℤ => ((a i : ℝ) - (y : ℝ)) ^ 2)).symm
      _ = ∑ x ∈ S, ∑ y ∈ S, (((x : ℝ) - (y : ℝ)) ^ 2) := by
            exact (hsum_image (fun x : ℤ => ∑ y ∈ S, (((x : ℝ) - (y : ℝ)) ^ 2))).symm
      _ = ∑ x ∈ S, ∑ y ∈ S, ((x - y : ℤ) : ℝ) ^ 2 := by
            apply Finset.sum_congr rfl
            intro x _
            apply Finset.sum_congr rfl
            intro y _
            push_cast
            ring
  have hcenter_eq :
      (∑ i : Fin m, (f i - (m : ℝ)⁻¹ * ∑ j : Fin m, f j) ^ 2) =
        permIntCenteredSq a := by
    dsimp [permIntCenteredSq, permIntMean, f]
  have hpair_eq := sum_pair_diff_sq_eq hmpos f
  have hvar_id : 2 * (m : ℝ) * permIntCenteredSq a =
      ∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2 := by
    rw [hpair_eq, hcenter_eq]
  have hlower := sum_sq_distinct_int_ge_exact S
  rw [hScard] at hlower
  have hmul_le : 2 * (m : ℝ) * ((m : ℝ) * ((m : ℝ) ^ 2 - 1) / 12) ≤
      2 * (m : ℝ) * permIntCenteredSq a := by
    rw [hvar_id, hpair_sum]
    have harith : 2 * (m : ℝ) * ((m : ℝ) * ((m : ℝ) ^ 2 - 1) / 12) =
        (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) / 6 := by ring
    rw [harith]
    exact hlower
  have hm2pos : 0 < 2 * (m : ℝ) := by
    exact mul_pos (by norm_num) (by exact_mod_cast hmpos)
  exact le_of_mul_le_mul_left hmul_le hm2pos

theorem permInt_variance_lower {m : ℕ} (hm : 4 ≤ m)
    (a b : Fin m → ℤ) (ha : Function.Injective a) (hb : Function.Injective b) :
    (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 12 ≤ permIntCenteredSq a ∧
    (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 12 ≤ permIntCenteredSq b ∧
    (m : ℝ) ^ 5 / 144 ≤ permIntVariance a b := by
  have hSA := permIntCenteredSq_lower hm a ha
  have hSB := permIntCenteredSq_lower hm b hb
  refine ⟨hSA, hSB, ?_⟩
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hm1pos : 0 < (m : ℝ) - 1 := by linarith
  let T : ℝ := (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 12
  have hT0 : 0 ≤ T := by
    dsimp [T]
    have h2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 - 1 := by nlinarith [hm4]
    exact div_nonneg (mul_nonneg hmpos.le h2) (by norm_num)
  have hprod : T * T ≤ permIntCenteredSq a * permIntCenteredSq b := by
    exact mul_le_mul hSA hSB hT0 (le_trans hT0 hSA)
  have hquad : 0 ≤ (m : ℝ) ^ 2 - (m : ℝ) - 1 := by
    nlinarith [hm4, sq_nonneg ((m : ℝ) - 2)]
  have hquad_nonneg : 0 ≤ (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - (m : ℝ) - 1) / 144 := by
    exact div_nonneg (mul_nonneg (sq_nonneg (m : ℝ)) hquad) (by norm_num)
  have hTdiv : T * T / ((m : ℝ) - 1) =
      (m : ℝ) ^ 5 / 144 +
        (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - (m : ℝ) - 1) / 144 := by
    dsimp [T]
    field_simp [hm1pos.ne']
    ring
  have hle : (m : ℝ) ^ 5 / 144 ≤ T * T / ((m : ℝ) - 1) := by
    rw [hTdiv]
    linarith
  have hdiv_le : T * T / ((m : ℝ) - 1) ≤
      permIntCenteredSq a * permIntCenteredSq b / ((m : ℝ) - 1) :=
    div_le_div_of_nonneg_right hprod hm1pos.le
  unfold permIntVariance
  exact le_trans hle hdiv_le

private lemma permIntVariance_pos {m : ℕ} (hm : 4 ≤ m)
    (a b : Fin m → ℤ) (ha : Function.Injective a) (hb : Function.Injective b) :
    0 < permIntVariance a b := by
  have h := (permInt_variance_lower hm a b ha hb).2.2
  have hmpos : 0 < m := by omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hpos : 0 < (m : ℝ) ^ 5 / 144 := by
    exact div_pos (pow_pos hmR 5) (by norm_num)
  linarith

/-! ## Averaging identities over permutations -/

private def permFiber1 {m : ℕ} (i j : Fin m) : Finset (Equiv.Perm (Fin m)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin m))).filter fun τ => τ i = j

private def permFiber2 {m : ℕ} (i i' j j' : Fin m) : Finset (Equiv.Perm (Fin m)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin m))).filter fun τ => τ i = j ∧ τ i' = j'

private lemma permFiber1_card_eq {m : ℕ} (i j j' : Fin m) :
    (permFiber1 i j).card = (permFiber1 i j').card := by
  classical
  let σ : Equiv.Perm (Fin m) := Equiv.swap j j'
  have hσj : σ j = j' := by
    dsimp [σ]
    exact Equiv.swap_apply_left j j'
  have hσinvj : σ⁻¹ j' = j := by
    rw [← hσj]
    simp
  refine Finset.card_bij (fun τ _ => σ * τ) ?_ ?_ ?_
  · intro τ hτ
    have hτi : τ i = j := (Finset.mem_filter.mp hτ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Equiv.Perm.mul_apply, hτi, hσj]
  · intro τ1 hτ1 τ2 hτ2 heq
    have hcalc : σ⁻¹ * (σ * τ1) = σ⁻¹ * (σ * τ2) :=
      congrArg (fun f : Equiv.Perm (Fin m) => σ⁻¹ * f) heq
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, one_mul] at hcalc
    exact hcalc
  · intro τ hτ
    have hτi : τ i = j' := (Finset.mem_filter.mp hτ).2
    refine ⟨σ⁻¹ * τ, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      calc (σ⁻¹ * τ) i = σ⁻¹ (τ i) := Equiv.Perm.mul_apply _ _ _
        _ = σ⁻¹ j' := by rw [hτi]
        _ = j := hσinvj
    · rw [← mul_assoc, mul_inv_cancel, one_mul]

private lemma permFiber1_card {m : ℕ} (hm : 1 ≤ m) (i j : Fin m) :
    (permFiber1 i j).card = Nat.factorial (m - 1) := by
  classical
  let j0 : Fin m := ⟨0, hm⟩
  have hsum : (∑ j : Fin m, (permFiber1 i j).card) = Nat.factorial m := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun τ : Equiv.Perm (Fin m) => τ i)
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (t := (Finset.univ : Finset (Fin m)))
      (H := fun τ _ => Finset.mem_univ _)
    simpa [permFiber1, Fintype.card_perm, Fintype.card_fin] using h.symm
  have hsum_eq : (∑ j : Fin m, (permFiber1 i j).card) =
      (m : ℕ) * (permFiber1 i j0).card := by
    calc
      (∑ j : Fin m, (permFiber1 i j).card)
          = ∑ _j : Fin m, (permFiber1 i j0).card := by
            apply Finset.sum_congr rfl
            intro j _
            exact permFiber1_card_eq i j j0
      _ = (Fintype.card (Fin m)) * (permFiber1 i j0).card := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rfl
      _ = (m : ℕ) * (permFiber1 i j0).card := by simp
  have hfac : Nat.factorial m = m * Nat.factorial (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [Nat.factorial_succ]
    congr 1
    omega
  have hmpos : 0 < m := by omega
  have hcancel : (m : ℕ) * (permFiber1 i j0).card =
      (m : ℕ) * Nat.factorial (m - 1) := by
    rw [← hsum_eq, hsum, hfac]
  have hval := Nat.eq_of_mul_eq_mul_left hmpos hcancel
  rw [permFiber1_card_eq i j j0]
  exact hval

private lemma exists_perm_pair_apply {m : ℕ} {j j' j0 j0' : Fin m}
    (hjj : j ≠ j') (hjj0 : j0 ≠ j0') :
    ∃ σ : Equiv.Perm (Fin m), σ j = j0 ∧ σ j' = j0' := by
  classical
  let f : Fin 2 → Fin m := fun k => if k = 0 then j else j'
  let g : Fin 2 → Fin m := fun k => if k = 0 then j0 else j0'
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      exact hjj (by simpa [f] using hab)
    · exfalso
      exact hjj (by simpa [f] using hab.symm)
    · rfl
  have hg : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      exact hjj0 (by simpa [g] using hab)
    · exfalso
      exact hjj0 (by simpa [g] using hab.symm)
    · rfl
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨σ, ?_, ?_⟩
  · have h0 := hσ 0
    simpa [f, g] using h0
  · have h1 := hσ 1
    simpa [f, g] using h1

private lemma permFiber2_card_eq {m : ℕ} {i i' j j' j0 j0' : Fin m}
    (_hii : i ≠ i') (hjj : j ≠ j') (hjj0 : j0 ≠ j0') :
    (permFiber2 i i' j j').card = (permFiber2 i i' j0 j0').card := by
  classical
  obtain ⟨σ, hσj, hσj'⟩ := exists_perm_pair_apply hjj hjj0
  have hσinvj : σ⁻¹ j0 = j := by
    rw [← hσj]
    simp
  have hσinvj' : σ⁻¹ j0' = j' := by
    rw [← hσj']
    simp
  refine Finset.card_bij (fun τ _ => σ * τ) ?_ ?_ ?_
  · intro τ hτ
    have h12 := (Finset.mem_filter.mp hτ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, h12.1, hσj]
    · rw [Equiv.Perm.mul_apply, h12.2, hσj']
  · intro τ1 hτ1 τ2 hτ2 heq
    have hcalc : σ⁻¹ * (σ * τ1) = σ⁻¹ * (σ * τ2) :=
      congrArg (fun f : Equiv.Perm (Fin m) => σ⁻¹ * f) heq
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, one_mul] at hcalc
    exact hcalc
  · intro τ hτ
    have h12 := (Finset.mem_filter.mp hτ).2
    refine ⟨σ⁻¹ * τ, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · calc (σ⁻¹ * τ) i = σ⁻¹ (τ i) := Equiv.Perm.mul_apply _ _ _
          _ = σ⁻¹ j0 := by rw [h12.1]
          _ = j := hσinvj
      · calc (σ⁻¹ * τ) i' = σ⁻¹ (τ i') := Equiv.Perm.mul_apply _ _ _
          _ = σ⁻¹ j0' := by rw [h12.2]
          _ = j' := hσinvj'
    · rw [← mul_assoc, mul_inv_cancel, one_mul]

private lemma permFiber2_eq_empty_of {m : ℕ} {i i' j j' : Fin m}
    (hii : i ≠ i') (hjj : j = j') :
    permFiber2 i i' j j' = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro τ hτ
  have h12 := (Finset.mem_filter.mp hτ).2
  have heq : τ i = τ i' := by rw [h12.1, h12.2, hjj]
  exact hii (τ.injective heq)

private lemma permFiber2_card {m : ℕ} (hm : 2 ≤ m)
    (i i' : Fin m) (hii : i ≠ i') (j j' : Fin m) (hjj : j ≠ j') :
    (permFiber2 i i' j j').card = Nat.factorial (m - 2) := by
  classical
  have hmpos : 0 < m := by omega
  let j0 : Fin m := ⟨0, hmpos⟩
  let j1 : Fin m := ⟨1, by omega⟩
  have hj0j1 : j0 ≠ j1 := by
    intro h
    have hval := congrArg Fin.val h
    dsimp [j0, j1] at hval
    omega
  let D : Finset (Fin m × Fin m) := (Finset.univ : Finset (Fin m)).offDiag
  let C : ℕ := (permFiber2 i i' j0 j1).card
  have hcard_eq : ∀ j j' : Fin m, j ≠ j' →
      (permFiber2 i i' j j').card = C := by
    intro j j' hjj'
    dsimp [C]
    exact permFiber2_card_eq hii hjj' hj0j1
  have hg_maps : ∀ τ : Equiv.Perm (Fin m),
      (fun τ : Equiv.Perm (Fin m) => (τ i, τ i')) τ ∈ D := by
    intro τ
    dsimp [D]
    rw [Finset.mem_offDiag]
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    intro h
    exact hii (τ.injective h)
  have hcard_sum : Nat.factorial m =
      ∑ p ∈ D, ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
        fun τ : Equiv.Perm (Fin m) => (τ i, τ i') = p).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun τ : Equiv.Perm (Fin m) => (τ i, τ i'))
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (t := D) (H := fun τ _ => hg_maps τ)
    simpa [D, Fintype.card_perm, Fintype.card_fin] using h
  have hfiber_eq : ∀ p : Fin m × Fin m,
      ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
        fun τ : Equiv.Perm (Fin m) => (τ i, τ i') = p).card =
        (permFiber2 i i' p.1 p.2).card := by
    intro p
    apply congrArg Finset.card
    ext τ
    simp [permFiber2, Prod.ext_iff]
  have hsum_expand : Nat.factorial m =
      ∑ p ∈ D, (permFiber2 i i' p.1 p.2).card := by
    rw [hcard_sum]
    apply Finset.sum_congr rfl
    intro p hp
    exact hfiber_eq p
  have hsum_const : (∑ p ∈ D, (permFiber2 i i' p.1 p.2).card) = D.card * C := by
    calc
      (∑ p ∈ D, (permFiber2 i i' p.1 p.2).card)
          = ∑ _p ∈ D, C := by
            apply Finset.sum_congr rfl
            intro p hp
            have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
            exact hcard_eq p.1 p.2 hpne
      _ = D.card * C := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp
  have hDcard : D.card = m * (m - 1) := by
    dsimp [D]
    rw [Finset.offDiag_card]
    simp only [Finset.card_univ, Fintype.card_fin]
    have hdecomp : m * m = m * (m - 1) + m := by
      calc
        m * m = m * ((m - 1) + 1) := by
          congr 1
          omega
        _ = m * (m - 1) + m := by
          rw [Nat.mul_add, Nat.mul_one]
    rw [hdecomp, Nat.add_sub_cancel]
  have hfac_sum : Nat.factorial m = (m * (m - 1)) * C := by
    rw [hsum_expand, hsum_const, hDcard]
  have hfac1 : Nat.factorial m = m * Nat.factorial (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [Nat.factorial_succ]
    congr 1
    omega
  have hfac2 : Nat.factorial (m - 1) = (m - 1) * Nat.factorial (m - 2) := by
    conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega]
    rw [Nat.factorial_succ]
    congr 1
    omega
  have hfac : Nat.factorial m = (m * (m - 1)) * Nat.factorial (m - 2) := by
    rw [hfac1, hfac2]
    rw [Nat.mul_assoc]
  have hpos : 0 < m * (m - 1) := Nat.mul_pos hmpos (by omega)
  have hcancel : (m * (m - 1)) * C =
      (m * (m - 1)) * Nat.factorial (m - 2) := by
    rw [← hfac_sum, hfac]
  rw [hcard_eq j j' hjj]
  exact Nat.eq_of_mul_eq_mul_left hpos hcancel

private lemma sum_filter_ne_eq_neg {m : ℕ} (f : Fin m → ℝ) (i : Fin m)
    (h : (∑ x : Fin m, f x) = 0) :
    (∑ x ∈ (Finset.univ : Finset (Fin m)).filter (fun x => x ≠ i), f x) = - f i := by
  classical
  let A := (∑ x ∈ (Finset.univ : Finset (Fin m)).filter (fun x => x ≠ i), f x)
  let B := (∑ x ∈ (Finset.univ : Finset (Fin m)).filter (fun x => ¬ x ≠ i), f x)
  have hsplit : A + B = ∑ x : Fin m, f x := by
    dsimp [A, B]
    exact Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun x => x ≠ i) (f := f)
  have hsingle : B = f i := by
    dsimp [B]
    have hset : (Finset.univ : Finset (Fin m)).filter (fun x => ¬ x ≠ i) = {i} := by
      ext x
      simp
    rw [hset]
    simp
  rw [hsingle] at hsplit
  linarith

private lemma permArraySum_sq_avg {m : ℕ} (hm : 2 ≤ m)
    (c : Fin m → Fin m → ℝ)
    (hrow : ∀ i : Fin m, ∑ j : Fin m, c i j = 0)
    (hcol : ∀ j : Fin m, ∑ i : Fin m, c i j = 0) :
    (Nat.factorial m : ℝ)⁻¹ *
        (∑ τ : Equiv.Perm (Fin m), (permArraySum c τ) ^ 2) =
      ((m : ℝ) - 1)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, (c i j) ^ 2 := by
  classical
  have hsq_expand : ∀ τ : Equiv.Perm (Fin m),
      (permArraySum c τ) ^ 2 =
        ∑ i : Fin m, ∑ i' : Fin m, c i (τ i) * c i' (τ i') := by
    intro τ
    unfold permArraySum
    rw [sq, Fintype.sum_mul_sum]
  have hsum_sq : (∑ τ : Equiv.Perm (Fin m), (permArraySum c τ) ^ 2) =
      ∑ τ : Equiv.Perm (Fin m), ∑ i : Fin m, ∑ i' : Fin m,
        c i (τ i) * c i' (τ i') := by
    apply Finset.sum_congr rfl
    intro τ _
    exact hsq_expand τ
  have hswap :
      (∑ τ : Equiv.Perm (Fin m), ∑ i : Fin m, ∑ i' : Fin m,
        c i (τ i) * c i' (τ i')) =
      ∑ i : Fin m, ∑ i' : Fin m, ∑ τ : Equiv.Perm (Fin m),
        c i (τ i) * c i' (τ i') := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  have hdiag : ∀ i : Fin m,
      (∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i (τ i)) =
        ((Nat.factorial (m - 1) : ℕ) : ℝ) * ∑ j : Fin m, (c i j) ^ 2 := by
    intro i
    have hfib := Finset.sum_fiberwise'
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (g := fun τ : Equiv.Perm (Fin m) => τ i)
      (f := fun j : Fin m => (c i j) ^ 2)
    have hL :
        (∑ j : Fin m, ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))) with
          τ i = j, (c i j) ^ 2) =
        ((Nat.factorial (m - 1) : ℕ) : ℝ) * ∑ j : Fin m, (c i j) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
          fun τ : Equiv.Perm (Fin m) => τ i = j).card : ℕ) : ℝ) =
          ((Nat.factorial (m - 1) : ℕ) : ℝ) := by
        have hcardN : (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
            fun τ : Equiv.Perm (Fin m) => τ i = j).card) = Nat.factorial (m - 1) := by
          have := permFiber1_card (by omega : 1 ≤ m) i j
          simpa [permFiber1] using this
        exact_mod_cast hcardN
      rw [hcard]
    have hsq : (∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i (τ i)) =
        ∑ τ : Equiv.Perm (Fin m), (c i (τ i)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro τ _
      ring
    rw [hsq, ← hfib]
    exact hL
  have hoff : ∀ i i' : Fin m, i ≠ i' →
      (∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i' (τ i')) =
        ((Nat.factorial (m - 2) : ℕ) : ℝ) *
          ∑ j : Fin m, ∑ j' : Fin m,
            if j ≠ j' then c i j * c i' j' else 0 := by
    intro i i' hii
    let D : Finset (Fin m × Fin m) := (Finset.univ : Finset (Fin m)).offDiag
    have hmaps : ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
        (fun τ : Equiv.Perm (Fin m) => (τ i, τ i')) τ ∈ D := by
      intro τ _
      dsimp [D]
      rw [Finset.mem_offDiag]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      intro h
      exact hii (τ.injective h)
    have hfib := Finset.sum_fiberwise_of_maps_to'
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (t := D) (g := fun τ : Equiv.Perm (Fin m) => (τ i, τ i'))
      (f := fun p : Fin m × Fin m => c i p.1 * c i' p.2) hmaps
    have hL :
        (∑ p ∈ D, ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))) with
          (τ i, τ i') = p, c i p.1 * c i' p.2) =
        ((Nat.factorial (m - 2) : ℕ) : ℝ) *
          ∑ p ∈ D, c i p.1 * c i' p.2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hpne : p.1 ≠ p.2 := by
        have hmem := hp
        dsimp [D] at hmem
        exact (Finset.mem_offDiag.mp hmem).2.2
      have hfilt : ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
          fun τ : Equiv.Perm (Fin m) => (τ i, τ i') = p) =
          permFiber2 i i' p.1 p.2 := by
        ext τ
        simp only [permFiber2, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        · rintro ⟨h1, h2⟩
          exact Prod.ext h1 h2
      have hcardf : (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
          fun τ : Equiv.Perm (Fin m) => (τ i, τ i') = p).card : ℕ) =
          Nat.factorial (m - 2) := by
        rw [hfilt]
        exact permFiber2_card hm i i' hii p.1 p.2 hpne
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcardR : ((((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
          fun τ : Equiv.Perm (Fin m) => (τ i, τ i') = p).card : ℕ) : ℝ) =
          ((Nat.factorial (m - 2) : ℕ) : ℝ) := by
        exact_mod_cast hcardf
      rw [hcardR]
    have hDsum : (∑ p ∈ D, c i p.1 * c i' p.2) =
        ∑ j : Fin m, ∑ j' : Fin m,
          if j ≠ j' then c i j * c i' j' else 0 := by
      have hD_eq : D = (Finset.univ : Finset (Fin m × Fin m)).filter
          (fun p : Fin m × Fin m => p.1 ≠ p.2) := by
        ext p
        simp [D, Finset.mem_offDiag]
      rw [hD_eq, Finset.sum_filter, Fintype.sum_prod_type]
    rw [← hfib, ← hDsum]
    exact hL
  have hsplit_i : ∀ i : Fin m,
      (∑ i' : Fin m, ∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i' (τ i')) =
        (∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i (τ i)) +
          ∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
            ∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i' (τ i') := by
    intro i
    let f : Fin m → ℝ := fun i' =>
      ∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i' (τ i')
    have h := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin m))) (p := fun i' => i' ≠ i) (f := f)
    have hsingle :
        (∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => ¬ i' ≠ i), f i') =
          f i := by
      have hset : (Finset.univ : Finset (Fin m)).filter (fun i' => ¬ i' ≠ i) = {i} := by
        ext x
        simp
      rw [hset]
      simp
    calc
      (∑ i' : Fin m, f i') = ∑ i' ∈ (Finset.univ : Finset (Fin m)), f i' := by simp
      _ = (∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i), f i') +
            (∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => ¬ i' ≠ i), f i') := h.symm
      _ = f i + (∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i), f i') := by
            rw [hsingle, add_comm]
      _ = (∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i (τ i)) +
            ∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
              ∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i' (τ i') := by
            rfl
  have hsum_split :
      (∑ i : Fin m, ∑ i' : Fin m, ∑ τ : Equiv.Perm (Fin m),
        c i (τ i) * c i' (τ i')) =
      (∑ i : Fin m, ∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i (τ i)) +
        ∑ i : Fin m, ∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
          ∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i' (τ i') := by
    calc
      (∑ i : Fin m, ∑ i' : Fin m, ∑ τ : Equiv.Perm (Fin m),
          c i (τ i) * c i' (τ i'))
          = ∑ i : Fin m,
              ((∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i (τ i)) +
                ∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
                  ∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i' (τ i')) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hsplit_i i
      _ = (∑ i : Fin m, ∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i (τ i)) +
            ∑ i : Fin m, ∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
              ∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i' (τ i') := by
            rw [Finset.sum_add_distrib]
  have hdiag_all :
      (∑ i : Fin m, ∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i (τ i)) =
      ((Nat.factorial (m - 1) : ℕ) : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (c i j) ^ 2 := by
    calc
      (∑ i : Fin m, ∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i (τ i))
          = ∑ i : Fin m,
              (((Nat.factorial (m - 1) : ℕ) : ℝ) * ∑ j : Fin m, (c i j) ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hdiag i
      _ = ((Nat.factorial (m - 1) : ℕ) : ℝ) *
            ∑ i : Fin m, ∑ j : Fin m, (c i j) ^ 2 := by
            rw [Finset.mul_sum]
  have hT :
      (∑ i : Fin m, ∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
        ∑ j : Fin m, ∑ j' : Fin m,
          if j ≠ j' then c i j * c i' j' else 0) =
      ∑ i : Fin m, ∑ j : Fin m, (c i j) ^ 2 := by
    have hcol_off : ∀ i j : Fin m,
        (∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
          c i' j) = - c i j := by
      intro i j
      exact sum_filter_ne_eq_neg (fun i' => c i' j) i (hcol j)
    have hrow_off : ∀ i j : Fin m,
        (∑ j' ∈ (Finset.univ : Finset (Fin m)).filter (fun j' => j' ≠ j),
          c i j') = - c i j := by
      intro i j
      exact sum_filter_ne_eq_neg (fun j' => c i j') j (hrow i)
    calc
      (∑ i : Fin m, ∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
        ∑ j : Fin m, ∑ j' : Fin m,
          if j ≠ j' then c i j * c i' j' else 0)
          = ∑ i : Fin m, ∑ j : Fin m, ∑ j' : Fin m,
              ∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
                if j ≠ j' then c i j * c i' j' else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_comm]
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ j' : Fin m,
              if j ≠ j' then c i j *
                (∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
                  c i' j') else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro j' _
            by_cases hjj' : j ≠ j'
            · simp_rw [if_pos hjj']
              rw [Finset.mul_sum]
            · simp [if_neg hjj']
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ j' : Fin m,
              if j ≠ j' then c i j * (- c i j') else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro j' _
            by_cases hjj' : j ≠ j'
            · simp_rw [if_pos hjj']
              rw [hcol_off i j']
            · simp [if_neg hjj']
      _ = ∑ i : Fin m, ∑ j : Fin m, (c i j) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            have hsum_if : (∑ j' : Fin m,
                (if j ≠ j' then c i j * (- c i j') else 0)) =
                ∑ j' ∈ (Finset.univ : Finset (Fin m)).filter (fun j' => j ≠ j'),
                  c i j * (- c i j') := by
              rw [Finset.sum_filter]
            rw [hsum_if, ← Finset.mul_sum]
            have hneg :
                (∑ j' ∈ (Finset.univ : Finset (Fin m)).filter (fun j' => j ≠ j'),
                  (- c i j')) = - ∑ j' ∈
                    (Finset.univ : Finset (Fin m)).filter (fun j' => j ≠ j'), c i j' := by
              rw [Finset.sum_neg_distrib]
            have hfilter :
                (Finset.univ : Finset (Fin m)).filter (fun j' => j ≠ j') =
                  (Finset.univ : Finset (Fin m)).filter (fun j' => j' ≠ j) := by
              ext j'
              simp [ne_comm]
            rw [hneg, hfilter, hrow_off i j]
            ring
  have hoff_i : ∀ i : Fin m,
      (∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
        ∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i' (τ i')) =
      ((Nat.factorial (m - 2) : ℕ) : ℝ) *
        (∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
          ∑ j : Fin m, ∑ j' : Fin m,
            if j ≠ j' then c i j * c i' j' else 0) := by
    intro i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i' hi
    have hne : i' ≠ i := (Finset.mem_filter.mp hi).2
    exact hoff i i' (Ne.symm hne)
  have hoff_all :
      (∑ i : Fin m, ∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
        ∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i' (τ i')) =
      ((Nat.factorial (m - 2) : ℕ) : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (c i j) ^ 2 := by
    calc
      (∑ i : Fin m, ∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
          ∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i' (τ i'))
          = ∑ i : Fin m,
              (((Nat.factorial (m - 2) : ℕ) : ℝ) *
                (∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
                  ∑ j : Fin m, ∑ j' : Fin m,
                    if j ≠ j' then c i j * c i' j' else 0)) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hoff_i i
      _ = ((Nat.factorial (m - 2) : ℕ) : ℝ) *
            (∑ i : Fin m, ∑ i' ∈
              (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
              ∑ j : Fin m, ∑ j' : Fin m,
                if j ≠ j' then c i j * c i' j' else 0) := by
            rw [Finset.mul_sum]
      _ = ((Nat.factorial (m - 2) : ℕ) : ℝ) *
            ∑ i : Fin m, ∑ j : Fin m, (c i j) ^ 2 := by rw [hT]
  have hmain_sum :
      (∑ τ : Equiv.Perm (Fin m), (permArraySum c τ) ^ 2) =
        ((Nat.factorial (m - 1) : ℕ) : ℝ) * (∑ i : Fin m, ∑ j : Fin m, (c i j) ^ 2) +
          ((Nat.factorial (m - 2) : ℕ) : ℝ) * (∑ i : Fin m, ∑ j : Fin m, (c i j) ^ 2) := by
    calc
      (∑ τ : Equiv.Perm (Fin m), (permArraySum c τ) ^ 2)
          = ∑ i : Fin m, ∑ i' : Fin m, ∑ τ : Equiv.Perm (Fin m),
              c i (τ i) * c i' (τ i') := by rw [hsum_sq, hswap]
      _ = (∑ i : Fin m, ∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i (τ i)) +
            ∑ i : Fin m, ∑ i' ∈ (Finset.univ : Finset (Fin m)).filter (fun i' => i' ≠ i),
              ∑ τ : Equiv.Perm (Fin m), c i (τ i) * c i' (τ i') := hsum_split
      _ = ((Nat.factorial (m - 1) : ℕ) : ℝ) * (∑ i : Fin m, ∑ j : Fin m, (c i j) ^ 2) +
            ((Nat.factorial (m - 2) : ℕ) : ℝ) * (∑ i : Fin m, ∑ j : Fin m, (c i j) ^ 2) := by
            rw [hdiag_all, hoff_all]
  have hfac1 : Nat.factorial m = m * Nat.factorial (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [Nat.factorial_succ]
    congr 1
    omega
  have hfac2 : Nat.factorial (m - 1) = (m - 1) * Nat.factorial (m - 2) := by
    conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega]
    rw [Nat.factorial_succ]
    congr 1
    omega
  have hmpos : 0 < m := by omega
  have hmRpos : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hm1pos : 0 < (m : ℝ) - 1 := by
    have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    linarith
  have hfac1R : (Nat.factorial m : ℝ) = (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
    exact_mod_cast hfac1
  have hfac2R : (Nat.factorial (m - 1) : ℝ) =
      ((m : ℝ) - 1) * (Nat.factorial (m - 2) : ℝ) := by
    have hcast : (((m - 1 : ℕ)) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hfac2
  have hfact2pos : (0 : ℝ) < (Nat.factorial (m - 2) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m - 2)
  have hNconv : ((Nat.factorial m : ℝ)⁻¹) *
      (((Nat.factorial (m - 1) : ℕ) : ℝ) + ((Nat.factorial (m - 2) : ℕ) : ℝ)) =
      ((m : ℝ) - 1)⁻¹ := by
    rw [hfac1R, hfac2R]
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmRpos
    have hm1ne : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm1pos
    have hfne : (Nat.factorial (m - 2) : ℝ) ≠ 0 := ne_of_gt hfact2pos
    field_simp [hmne, hm1ne, hfne]
    ring
  let Sdiag : ℝ := ∑ i : Fin m, ∑ j : Fin m, (c i j) ^ 2
  change ((Nat.factorial m : ℝ)⁻¹) *
      (∑ τ : Equiv.Perm (Fin m), (permArraySum c τ) ^ 2) =
      ((m : ℝ) - 1)⁻¹ * Sdiag
  calc
    ((Nat.factorial m : ℝ)⁻¹) *
        (∑ τ : Equiv.Perm (Fin m), (permArraySum c τ) ^ 2)
        = ((Nat.factorial m : ℝ)⁻¹) *
            (((Nat.factorial (m - 1) : ℕ) : ℝ) * Sdiag +
              ((Nat.factorial (m - 2) : ℕ) : ℝ) * Sdiag) := by
              rw [hmain_sum]
    _ = (((Nat.factorial m : ℝ)⁻¹) *
          (((Nat.factorial (m - 1) : ℕ) : ℝ) +
            ((Nat.factorial (m - 2) : ℕ) : ℝ))) * Sdiag := by ring
    _ = ((m : ℝ) - 1)⁻¹ * Sdiag := by rw [hNconv]

private lemma sum_sub_mean {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) :
    (∑ i : Fin m, (f i - (m : ℝ)⁻¹ * ∑ j : Fin m, f j)) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hconst : (∑ _i : Fin m, (m : ℝ)⁻¹ * ∑ j : Fin m, f j) =
      (m : ℝ) * ((m : ℝ)⁻¹ * ∑ j : Fin m, f j) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, hconst]
  have hcancel : (m : ℝ) * ((m : ℝ)⁻¹ * ∑ j : Fin m, f j) =
      ∑ j : Fin m, f j := by
    rw [← mul_assoc, mul_inv_cancel₀ hmR, one_mul]
  rw [hcancel, sub_self]

theorem permInt_exact_variance {m : ℕ} (hm : 4 ≤ m)
    (a b : Fin m → ℤ) (ha : Function.Injective a) (hb : Function.Injective b) :
    (∀ i : Fin m, ∑ j : Fin m, permCenteredMatrix a b i j = 0) ∧
    (∀ j : Fin m, ∑ i : Fin m, permCenteredMatrix a b i j = 0) ∧
    ((m : ℝ) - 1)⁻¹ *
        (∑ i : Fin m, ∑ j : Fin m, (permCenteredMatrix a b i j) ^ 2) = 1 ∧
    (∀ τ : Equiv.Perm (Fin m),
      permArraySum (permCenteredMatrix a b) τ =
        ((permIntSum a b τ : ℝ) - (m : ℝ) * permIntMean a * permIntMean b) /
          Real.sqrt (permIntVariance a b)) ∧
    ((Nat.factorial m : ℝ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin m),
        (permArraySum (permCenteredMatrix a b) τ) ^ 2) = 1 := by
  classical
  have hmpos : 0 < m := by omega
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hmpos)
  have hmR4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmRpos : 0 < (m : ℝ) := by linarith
  have hs2pos : 0 < permIntVariance a b := permIntVariance_pos hm a b ha hb
  have hs_pos : 0 < Real.sqrt (permIntVariance a b) := Real.sqrt_pos.mpr hs2pos
  have hs_ne : Real.sqrt (permIntVariance a b) ≠ 0 := hs_pos.ne'
  have hrow : ∀ i : Fin m, ∑ j : Fin m, permCenteredMatrix a b i j = 0 := by
    intro i
    have hsumB : (∑ j : Fin m, ((b j : ℝ) - permIntMean b)) = 0 := by
      dsimp [permIntMean]
      exact sum_sub_mean hmpos (fun j : Fin m => (b j : ℝ))
    calc
      (∑ j : Fin m, permCenteredMatrix a b i j)
          = ∑ j : Fin m,
              ((((a i : ℝ) - permIntMean a) / Real.sqrt (permIntVariance a b)) *
                ((b j : ℝ) - permIntMean b)) := by
            apply Finset.sum_congr rfl
            intro j _
            unfold permCenteredMatrix
            ring
      _ = (((a i : ℝ) - permIntMean a) / Real.sqrt (permIntVariance a b)) *
            ∑ j : Fin m, ((b j : ℝ) - permIntMean b) := by
            rw [Finset.mul_sum]
      _ = 0 := by rw [hsumB, mul_zero]
  have hcol : ∀ j : Fin m, ∑ i : Fin m, permCenteredMatrix a b i j = 0 := by
    intro j
    have hsumA : (∑ i : Fin m, ((a i : ℝ) - permIntMean a)) = 0 := by
      dsimp [permIntMean]
      exact sum_sub_mean hmpos (fun i : Fin m => (a i : ℝ))
    calc
      (∑ i : Fin m, permCenteredMatrix a b i j)
          = ∑ i : Fin m,
              (((a i : ℝ) - permIntMean a) *
                (((b j : ℝ) - permIntMean b) / Real.sqrt (permIntVariance a b))) := by
            apply Finset.sum_congr rfl
            intro i _
            unfold permCenteredMatrix
            ring
      _ = (∑ i : Fin m, ((a i : ℝ) - permIntMean a)) *
            (((b j : ℝ) - permIntMean b) / Real.sqrt (permIntVariance a b)) := by
            rw [Finset.sum_mul]
      _ = 0 := by rw [hsumA, zero_mul]
  have hsumSq_c :
      (∑ i : Fin m, ∑ j : Fin m, (permCenteredMatrix a b i j) ^ 2) =
        (permIntCenteredSq a * permIntCenteredSq b) / permIntVariance a b := by
    have hinner : ∀ i : Fin m,
        (∑ j : Fin m, ((((a i : ℝ) - permIntMean a) *
            ((b j : ℝ) - permIntMean b)) / Real.sqrt (permIntVariance a b)) ^ 2) =
          ((((a i : ℝ) - permIntMean a) ^ 2 / permIntVariance a b) *
            ∑ j : Fin m, ((b j : ℝ) - permIntMean b) ^ 2) := by
      intro i
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      field_simp [hs_ne]
      rw [Real.sq_sqrt hs2pos.le]
    calc
      (∑ i : Fin m, ∑ j : Fin m, (permCenteredMatrix a b i j) ^ 2)
          = ∑ i : Fin m,
              ∑ j : Fin m, ((((a i : ℝ) - permIntMean a) *
                ((b j : ℝ) - permIntMean b)) / Real.sqrt (permIntVariance a b)) ^ 2 := by
            rfl
      _ = ∑ i : Fin m,
              ((((a i : ℝ) - permIntMean a) ^ 2 / permIntVariance a b) *
                ∑ j : Fin m, ((b j : ℝ) - permIntMean b) ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hinner i
      _ = (∑ i : Fin m,
              (((a i : ℝ) - permIntMean a) ^ 2 / permIntVariance a b)) *
            ∑ j : Fin m, ((b j : ℝ) - permIntMean b) ^ 2 := by
            rw [Finset.sum_mul]
      _ = (permIntCenteredSq a / permIntVariance a b) * permIntCenteredSq b := by
            congr 1
            rw [← Finset.sum_div]
            rfl
      _ = (permIntCenteredSq a * permIntCenteredSq b) / permIntVariance a b := by
            ring
  have hSA_pos : 0 < permIntCenteredSq a := by
    have hlow := (permInt_variance_lower hm a b ha hb).1
    have hpos : 0 < (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 12 := by
      apply div_pos
      · apply mul_pos hmRpos
        nlinarith [hmR4]
      · norm_num
    linarith
  have hSB_pos : 0 < permIntCenteredSq b := by
    have hlow := (permInt_variance_lower hm a b ha hb).2.1
    have hpos : 0 < (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 12 := by
      apply div_pos
      · apply mul_pos hmRpos
        nlinarith [hmR4]
      · norm_num
    linarith
  have hnorm : ((m : ℝ) - 1)⁻¹ *
      (∑ i : Fin m, ∑ j : Fin m, (permCenteredMatrix a b i j) ^ 2) = 1 := by
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
      linarith
    rw [hsumSq_c]
    unfold permIntVariance
    field_simp [hm1_ne, hSA_pos.ne', hSB_pos.ne']
  have hsum_a : (∑ i : Fin m, (a i : ℝ)) = (m : ℝ) * permIntMean a := by
    dsimp [permIntMean]
    rw [← mul_assoc, mul_inv_cancel₀ hmR, one_mul]
  have hsum_b : (∑ i : Fin m, (b i : ℝ)) = (m : ℝ) * permIntMean b := by
    dsimp [permIntMean]
    rw [← mul_assoc, mul_inv_cancel₀ hmR, one_mul]
  have hrepr : ∀ τ : Equiv.Perm (Fin m),
      permArraySum (permCenteredMatrix a b) τ =
        ((permIntSum a b τ : ℝ) - (m : ℝ) * permIntMean a * permIntMean b) /
          Real.sqrt (permIntVariance a b) := by
    intro τ
    have hbτ : (∑ i : Fin m, (b (τ i) : ℝ)) = (m : ℝ) * permIntMean b := by
      have hcomp : (∑ i : Fin m, (b (τ i) : ℝ)) = ∑ j : Fin m, (b j : ℝ) :=
        Equiv.sum_comp τ (fun j : Fin m => (b j : ℝ))
      rw [hcomp, hsum_b]
    have hL : (∑ i : Fin m, (a i : ℝ) * (b (τ i) : ℝ)) = (permIntSum a b τ : ℝ) := by
      unfold permIntSum
      push_cast
      rfl
    have hterm2 : (∑ i : Fin m, permIntMean a * (b (τ i) : ℝ)) =
        permIntMean a * ((m : ℝ) * permIntMean b) := by
      rw [← Finset.mul_sum, hbτ]
    have hterm3 : (∑ i : Fin m, permIntMean b * (a i : ℝ)) =
        permIntMean b * ((m : ℝ) * permIntMean a) := by
      rw [← Finset.mul_sum, hsum_a]
    have hterm4 : (∑ _i : Fin m, permIntMean a * permIntMean b) =
        (m : ℝ) * (permIntMean a * permIntMean b) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hinner :
        (∑ i : Fin m, (((a i : ℝ) - permIntMean a) * ((b (τ i) : ℝ) - permIntMean b))) =
          (permIntSum a b τ : ℝ) - (m : ℝ) * permIntMean a * permIntMean b := by
      have hsplit :
          (∑ i : Fin m, (((a i : ℝ) - permIntMean a) * ((b (τ i) : ℝ) - permIntMean b))) =
            (∑ i : Fin m, ((a i : ℝ) * (b (τ i) : ℝ) -
              permIntMean a * (b (τ i) : ℝ) -
              permIntMean b * (a i : ℝ) +
              permIntMean a * permIntMean b)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        hL, hterm2, hterm3, hterm4]
      ring
    calc
      permArraySum (permCenteredMatrix a b) τ
          = ∑ i : Fin m, ((((a i : ℝ) - permIntMean a) *
              ((b (τ i) : ℝ) - permIntMean b)) / Real.sqrt (permIntVariance a b)) := rfl
      _ = (1 / Real.sqrt (permIntVariance a b)) *
            ∑ i : Fin m, (((a i : ℝ) - permIntMean a) * ((b (τ i) : ℝ) - permIntMean b)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = (1 / Real.sqrt (permIntVariance a b)) *
            ((permIntSum a b τ : ℝ) - (m : ℝ) * permIntMean a * permIntMean b) := by
            rw [hinner]
      _ = ((permIntSum a b τ : ℝ) - (m : ℝ) * permIntMean a * permIntMean b) /
            Real.sqrt (permIntVariance a b) := by ring
  have hvar : ((Nat.factorial m : ℝ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin m),
        (permArraySum (permCenteredMatrix a b) τ) ^ 2) = 1 := by
    rw [permArraySum_sq_avg (by omega : 2 ≤ m) (permCenteredMatrix a b) hrow hcol]
    exact hnorm
  exact ⟨hrow, hcol, hnorm, hrepr, hvar⟩

/-! ## Exact Fourier inversion on `ℤ` -/

private lemma integral_exp_int (k : ℤ) :
    (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ))) =
      if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp
    norm_num
  · let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hpi) hI) hkC
    have hfun : (fun θ : ℝ =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ))) =
        fun θ : ℝ => Complex.exp (c * (θ : ℂ)) := by
      ext θ
      rfl
    rw [hfun]
    let f : ℝ → ℂ := fun θ => Complex.exp (c * (θ : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt f (c * f θ) θ := by
      intro θ _
      have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
      have hbase : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c θ := by
        simpa using h1.const_mul c
      have hcexp := hbase.cexp
      simpa [f, mul_comm, mul_left_comm, mul_assoc] using hcexp
    have hcont_cf : Continuous (fun θ : ℝ => c * f θ) := by
      apply continuous_const.mul
      exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := f) (f' := fun θ : ℝ => c * f θ)
      hderiv (hcont_cf.intervalIntegrable (-1 / 2) (1 / 2))
    have hmul := intervalIntegral.integral_const_mul c
      (fun θ : ℝ => Complex.exp (c * (θ : ℂ))) (μ := volume)
      (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    have hhalf : c * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I * (k : ℂ) := by
      dsimp [c]
      push_cast
      ring
    have hneg : c * ((-1 / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I * (k : ℂ)) := by
      dsimp [c]
      push_cast
      ring
    have hnum_zero : f (1 / 2) - f (-1 / 2) = 0 := by
      have hexp : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) =
          Complex.exp (c * ((-1 / 2 : ℝ) : ℂ)) := by
        rw [hhalf, hneg, Complex.exp_eq_exp_iff_exists_int]
        refine ⟨k, ?_⟩
        ring
      dsimp [f]
      rw [hexp, sub_self]
    have hFTC2 : c * (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (c * (θ : ℂ))) = 0 := by
      rw [← hmul, hFTC, hnum_zero]
    have hint_zero : (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (c * (θ : ℂ))) = 0 := by
      rcases mul_eq_zero.mp hFTC2 with hc | hint
      · exact absurd hc hc_ne
      · exact hint
    rw [if_neg hk]
    exact hint_zero

theorem permIntAtomProb_eq_integral {m : ℕ} (a b : Fin m → ℤ) (x : ℤ) :
    permIntAtomProb a b x =
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))) *
          permIntCharFun a b θ).re := by
  classical
  let N : ℝ := Nat.factorial m
  have hprob_sum : permIntAtomProb a b x =
      N⁻¹ * ∑ τ : Equiv.Perm (Fin m),
        (if permIntSum a b τ = x then (1 : ℝ) else 0) := by
    unfold permIntAtomProb
    have hsum' : (∑ τ : Equiv.Perm (Fin m),
        (if permIntSum a b τ = x then (1 : ℝ) else 0)) =
        ((Finset.univ.filter fun τ : Equiv.Perm (Fin m) =>
          permIntSum a b τ = x).card : ℝ) := by
      simp
    change ((Finset.univ.filter fun τ : Equiv.Perm (Fin m) =>
        permIntSum a b τ = x).card : ℝ) / (Nat.factorial m : ℝ) =
      (Nat.factorial m : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin m),
        (if permIntSum a b τ = x then (1 : ℝ) else 0)
    rw [hsum', div_eq_mul_inv]
    ring
  have hpoint : ∀ θ : ℝ,
      Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))) *
        permIntCharFun a b θ =
      (N : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin m),
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
          (((permIntSum a b τ : ℤ) : ℂ) - (x : ℂ))) := by
    intro θ
    calc
      Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))) *
          permIntCharFun a b θ
          = Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))) *
              ((N : ℂ)⁻¹ *
                ∑ τ : Equiv.Perm (Fin m),
                  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                    ((permIntSum a b τ : ℤ) : ℂ))) := by
              unfold permIntCharFun
              rfl
      _ = (N : ℂ)⁻¹ *
              (Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))) *
                ∑ τ : Equiv.Perm (Fin m),
                  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                    ((permIntSum a b τ : ℤ) : ℂ))) := by ring
      _ = (N : ℂ)⁻¹ *
              ∑ τ : Equiv.Perm (Fin m),
                (Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))) *
                  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                    ((permIntSum a b τ : ℤ) : ℂ))) := by
              rw [Finset.mul_sum]
      _ = (N : ℂ)⁻¹ *
              ∑ τ : Equiv.Perm (Fin m),
                Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                  (((permIntSum a b τ : ℤ) : ℂ) - (x : ℂ))) := by
              congr 1
              apply Finset.sum_congr rfl
              intro τ _
              rw [← Complex.exp_add]
              congr 1
              ring
  have hRHS_int :
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))) *
          permIntCharFun a b θ) =
      (N : ℂ)⁻¹ * ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ∑ τ : Equiv.Perm (Fin m),
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            (((permIntSum a b τ : ℤ) : ℂ) - (x : ℂ))) := by
    calc
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))) *
          permIntCharFun a b θ)
          = ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
              ((N : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin m),
                Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                  (((permIntSum a b τ : ℤ) : ℂ) - (x : ℂ)))) := by
              apply intervalIntegral.integral_congr
              intro θ _
              exact hpoint θ
      _ = (N : ℂ)⁻¹ * ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
              ∑ τ : Equiv.Perm (Fin m),
                Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                  (((permIntSum a b τ : ℤ) : ℂ) - (x : ℂ))) := by
              rw [intervalIntegral.integral_const_mul]
  have hsum_int :
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ∑ τ : Equiv.Perm (Fin m),
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            (((permIntSum a b τ : ℤ) : ℂ) - (x : ℂ)))) =
      ∑ τ : Equiv.Perm (Fin m),
        (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            (((permIntSum a b τ : ℤ) : ℂ) - (x : ℂ)))) := by
    refine intervalIntegral.integral_finsetSum
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (f := fun τ : Equiv.Perm (Fin m) => fun θ : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
          (((permIntSum a b τ : ℤ) : ℂ) - (x : ℂ)))) ?_
    intro τ _
    apply Continuous.intervalIntegrable
    apply Complex.continuous_exp.comp
    have hlin : Continuous (fun θ : ℝ =>
        2 * Real.pi * Complex.I * (θ : ℂ) *
          (((permIntSum a b τ : ℤ) : ℂ) - (x : ℂ))) := by
      convert (continuous_const.mul Complex.continuous_ofReal :
        Continuous (fun θ : ℝ =>
          (2 * Real.pi * Complex.I *
            (((permIntSum a b τ : ℤ) : ℂ) - (x : ℂ))) * (θ : ℂ))) using 1
      ext θ
      simp only [Pi.mul_apply]
      ring_nf
    exact hlin
  have hsum_eval :
      (∑ τ : Equiv.Perm (Fin m),
        (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            (((permIntSum a b τ : ℤ) : ℂ) - (x : ℂ))))) =
      ∑ τ : Equiv.Perm (Fin m),
        (if permIntSum a b τ = x then (1 : ℂ) else 0) := by
    apply Finset.sum_congr rfl
    intro τ _
    calc
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
          (((permIntSum a b τ : ℤ) : ℂ) - (x : ℂ))))
          = ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                ((permIntSum a b τ - x : ℤ) : ℂ) * (θ : ℂ)) := by
              apply intervalIntegral.integral_congr
              intro θ _
              apply congrArg Complex.exp
              push_cast
              ring_nf
      _ = if permIntSum a b τ - x = 0 then (1 : ℂ) else 0 :=
              integral_exp_int (permIntSum a b τ - x)
      _ = if permIntSum a b τ = x then (1 : ℂ) else 0 := by
              by_cases h : permIntSum a b τ = x
              · simp [h]
              · have h0 : permIntSum a b τ - x ≠ 0 := by
                  intro hh
                  exact h (sub_eq_zero.mp hh)
                simp [h0, h]
  have hcomplex :
      (N : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin m),
        (if permIntSum a b τ = x then (1 : ℂ) else 0) =
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))) *
          permIntCharFun a b θ := by
    rw [hRHS_int, hsum_int, hsum_eval]
  have hcastC :
      (((N⁻¹ * ∑ τ : Equiv.Perm (Fin m),
        (if permIntSum a b τ = x then (1 : ℝ) else 0) : ℝ)) : ℂ) =
      (N : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin m),
        (if permIntSum a b τ = x then (1 : ℂ) else 0) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro τ _
    by_cases h : permIntSum a b τ = x
    · simp [h]
    · simp [h]
  rw [hprob_sum, ← hcomplex]
  rw [← hcastC, Complex.ofReal_re]

/-! ## Truncation-at-`R` characteristic function comparison -/

private def clipR (R u : ℝ) : ℝ := max (-R) (min R u)

private lemma neg_le_clipR (R u : ℝ) : -R ≤ clipR R u := le_max_left _ _

private lemma clipR_le {R : ℝ} (hR : 0 < R) (u : ℝ) : clipR R u ≤ R :=
  max_le (by linarith) (min_le_left _ _)

private lemma clipR_eq_self {R u : ℝ} (h1 : -R ≤ u) (h2 : u ≤ R) :
    clipR R u = u := by
  unfold clipR
  rw [min_eq_right h2, max_eq_right h1]

private lemma intervalIntegral_indicator_Ici {R u : ℝ} (hR : 0 < R) (f : ℝ → ℂ) :
    (∫ x in (-R)..R, (if u ≤ x then (1 : ℂ) else 0) * f x) =
      ∫ x in clipR R u..R, f x := by
  have hind : (fun x : ℝ => (if u ≤ x then (1 : ℂ) else 0) * f x) =
      Set.indicator (Set.Ici u) f := by
    ext x
    by_cases hx : u ≤ x
    · simp [hx, Set.mem_Ici]
    · simp [hx, Set.mem_Ici]
  rw [hind, intervalIntegral.integral_of_le (by linarith [hR])]
  have hiff : ∀ x : ℝ, x ≠ clipR R u →
      (x ∈ (Set.Ioc (-R) R) ∩ (Set.Ici u) ↔ x ∈ Set.Ioc (clipR R u) R) := by
    intro x hne
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hxu⟩
      simp only [Set.mem_Ici] at hxu
      refine ⟨?_, hx2⟩
      rcases le_or_gt u R with huR | huR
      · have hv : clipR R u = max (-R) u := by
          unfold clipR
          rw [min_eq_right huR]
        rw [hv] at hne ⊢
        rcases le_or_gt (-R) u with hmR | hmR
        · rw [max_eq_right hmR] at hne ⊢
          exact lt_of_le_of_ne hxu (Ne.symm hne)
        · rw [max_eq_left hmR.le]
          exact hx1
      · have huRle : R ≤ u := huR.le
        have hv : clipR R u = R := by
          unfold clipR
          rw [min_eq_left huRle, max_eq_right (by linarith [hR])]
        rw [hv] at hne ⊢
        linarith
    · rintro ⟨hvx, hx2⟩
      have hnegv : -R ≤ clipR R u := neg_le_clipR R u
      refine ⟨⟨by linarith, hx2⟩, ?_⟩
      rw [Set.mem_Ici]
      rcases le_or_gt u R with huR | huR
      · have hv : clipR R u = max (-R) u := by
          unfold clipR
          rw [min_eq_right huR]
        rw [hv] at hvx
        rcases le_or_gt (-R) u with hmR | hmR
        · rw [max_eq_right hmR] at hvx
          exact le_of_lt hvx
        · rw [max_eq_left hmR.le] at hvx
          have hux : u < x := by linarith
          exact hux.le
      · have huRle : R ≤ u := huR.le
        have hv : clipR R u = R := by
          unfold clipR
          rw [min_eq_left huRle, max_eq_right (by linarith [hR])]
        rw [hv] at hvx
        linarith
  have hset_ae : (((Set.Ioc (-R) R) ∩ (Set.Ici u) : Set ℝ)) =ᵐ[volume]
      Set.Ioc (clipR R u) R := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (Real.volume_singleton (a := clipR R u))
      intro x hx
      by_contra hne
      exact hx.2 ((hiff x hne).mp hx.1)
    · refine measure_mono_null ?_ (Real.volume_singleton (a := clipR R u))
      intro x hx
      by_contra hne
      exact hx.2 ((hiff x hne).mpr hx.1)
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hset_ae,
    ← intervalIntegral.integral_of_le (clipR_le hR u)]

private lemma exp_clipR_eq {R t u : ℝ} (hR : 0 < R) :
    Complex.exp (Complex.I * (t : ℂ) * (clipR R u : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * (R : ℂ)) -
        Complex.I * (t : ℂ) * ∫ x in (-R)..R,
          (if u ≤ x then (1 : ℂ) else 0) *
            Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
  let f : ℝ → ℂ := fun x => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
  change f (clipR R u) =
      f R - Complex.I * (t : ℂ) * ∫ x in (-R)..R,
        (if u ≤ x then (1 : ℂ) else 0) * f x
  have hderiv : ∀ x ∈ Set.uIcc (clipR R u) R,
      HasDerivAt f (Complex.I * (t : ℂ) * f x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hbase : HasDerivAt (fun y : ℝ => Complex.I * (t : ℂ) * (y : ℂ))
        (Complex.I * (t : ℂ)) x := by
      simpa using h1.const_mul (Complex.I * (t : ℂ))
    have hcexp := hbase.cexp
    simpa [f, mul_comm, mul_left_comm, mul_assoc] using hcexp
  have hcont : Continuous (fun x : ℝ => Complex.I * (t : ℂ) * f x) := by
    apply continuous_const.mul
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (f' := fun x : ℝ => Complex.I * (t : ℂ) * f x)
    hderiv (hcont.intervalIntegrable (clipR R u) R)
  have hmul := intervalIntegral.integral_const_mul (Complex.I * (t : ℂ)) f
    (μ := volume) (a := clipR R u) (b := R)
  have h1 := hFTC
  rw [hmul] at h1
  have hid := intervalIntegral_indicator_Ici (u := u) hR f
  have h2 : Complex.I * (t : ℂ) * ∫ x in (-R)..R,
      (if u ≤ x then (1 : ℂ) else 0) * f x = f R - f (clipR R u) := by
    rw [hid]
    exact h1
  rw [h2]
  ring

private lemma intervalIntegrable_indicator_mul_exp {R t u : ℝ} (hR : 0 < R) :
    IntervalIntegrable (fun θ : ℝ =>
      (if u ≤ θ then (1 : ℂ) else 0) *
        Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))) volume (-R) R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hR])]
  refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ 1 ?_
  · apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · exact Measurable.ite measurableSet_Ici measurable_const measurable_const
    · exact Complex.continuous_exp.measurable.comp
        (continuous_const.mul Complex.continuous_ofReal).measurable
  · filter_upwards with θ
    have hnorm : ‖Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))‖ = 1 :=
      norm_exp_I_mul_real t θ
    by_cases h : u ≤ θ
    · simp [h, hnorm]
    · simp [h]

private lemma permArrayCDF_eq_sum {m : ℕ} (c : Fin m → Fin m → ℝ) (z : ℝ) :
    permArrayCDF c z =
      (Nat.factorial m : ℝ)⁻¹ *
        ∑ τ : Equiv.Perm (Fin m),
          (if permArraySum c τ ≤ z then (1 : ℝ) else 0) := by
  classical
  unfold permArrayCDF
  have hsum : (∑ τ : Equiv.Perm (Fin m),
      (if permArraySum c τ ≤ z then (1 : ℝ) else 0)) =
      ((Finset.univ.filter fun τ : Equiv.Perm (Fin m) =>
        permArraySum c τ ≤ z).card : ℝ) := by
    simp
  rw [hsum, div_eq_mul_inv]
  ring

private lemma ofReal_permArrayCDF {m : ℕ} (c : Fin m → Fin m → ℝ) (z : ℝ) :
    (permArrayCDF c z : ℂ) =
      ((Nat.factorial m : ℝ) : ℂ)⁻¹ *
        ∑ τ : Equiv.Perm (Fin m),
          (if permArraySum c τ ≤ z then (1 : ℂ) else 0) := by
  rw [permArrayCDF_eq_sum]
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  by_cases h : permArraySum c τ ≤ z
  · simp [h]
  · simp [h]

private lemma average_exp_clipR_eq {m : ℕ} (c : Fin m → Fin m → ℝ)
    {t R : ℝ} (hR : 0 < R) :
    ((Nat.factorial m : ℝ) : ℂ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin m),
        Complex.exp (Complex.I * (t : ℂ) *
          (clipR R (permArraySum c τ) : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * (R : ℂ)) -
        Complex.I * (t : ℂ) * ∫ θ in (-R)..R,
          (permArrayCDF c θ : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) := by
  classical
  let Nℂ : ℂ := ((Nat.factorial m : ℝ) : ℂ)
  have hNne : Nℂ ≠ 0 := by
    dsimp [Nℂ]
    have hpos : 0 < Nat.factorial m := Nat.factorial_pos m
    have hposR : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast hpos
    exact Complex.ofReal_ne_zero.mpr hposR.ne'
  let g : Equiv.Perm (Fin m) → ℝ → ℂ := fun τ θ =>
    (if permArraySum c τ ≤ θ then (1 : ℂ) else 0) *
      Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))
  have hpoint : ∀ τ : Equiv.Perm (Fin m),
      Complex.exp (Complex.I * (t : ℂ) *
        (clipR R (permArraySum c τ) : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ) * (R : ℂ)) -
          Complex.I * (t : ℂ) * ∫ θ in (-R)..R, g τ θ := by
    intro τ
    exact exp_clipR_eq hR
  have hsum_const :
      (∑ _τ : Equiv.Perm (Fin m),
        Complex.exp (Complex.I * (t : ℂ) * (R : ℂ))) =
      Nℂ * Complex.exp (Complex.I * (t : ℂ) * (R : ℂ)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp [Nℂ]
  have hswap :
      (∑ τ : Equiv.Perm (Fin m), ∫ θ in (-R)..R, g τ θ) =
      ∫ θ in (-R)..R, ∑ τ : Equiv.Perm (Fin m), g τ θ := by
    exact (intervalIntegral.integral_finsetSum
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m)))) (f := g)
      (fun τ _ => intervalIntegrable_indicator_mul_exp hR)).symm
  have hint_eq :
      (∫ θ in (-R)..R, ∑ τ : Equiv.Perm (Fin m), g τ θ) =
      ∫ θ in (-R)..R,
        (∑ τ : Equiv.Perm (Fin m),
          (if permArraySum c τ ≤ θ then (1 : ℂ) else 0)) *
          Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp [g]
    rw [Finset.sum_mul]
  have hCDF_int :
      Nℂ⁻¹ * (∫ θ in (-R)..R, ∑ τ : Equiv.Perm (Fin m), g τ θ) =
      ∫ θ in (-R)..R, (permArrayCDF c θ : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) := by
    calc
      Nℂ⁻¹ * (∫ θ in (-R)..R, ∑ τ : Equiv.Perm (Fin m), g τ θ)
          = Nℂ⁻¹ * ∫ θ in (-R)..R,
              (∑ τ : Equiv.Perm (Fin m),
                (if permArraySum c τ ≤ θ then (1 : ℂ) else 0)) *
                Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) := by
              rw [hint_eq]
      _ = ∫ θ in (-R)..R,
            Nℂ⁻¹ * ((∑ τ : Equiv.Perm (Fin m),
                (if permArraySum c τ ≤ θ then (1 : ℂ) else 0)) *
                Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))) := by
              rw [intervalIntegral.integral_const_mul]
      _ = ∫ θ in (-R)..R, (permArrayCDF c θ : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) := by
              apply intervalIntegral.integral_congr
              intro θ _
              dsimp only
              rw [ofReal_permArrayCDF c θ]
              ring
  calc
    Nℂ⁻¹ * ∑ τ : Equiv.Perm (Fin m),
        Complex.exp (Complex.I * (t : ℂ) *
          (clipR R (permArraySum c τ) : ℂ))
        = Nℂ⁻¹ * ∑ τ : Equiv.Perm (Fin m),
            (Complex.exp (Complex.I * (t : ℂ) * (R : ℂ)) -
              Complex.I * (t : ℂ) * ∫ θ in (-R)..R, g τ θ) := by
            congr 1
            apply Finset.sum_congr rfl
            intro τ _
            exact hpoint τ
    _ = Nℂ⁻¹ * ((∑ _τ : Equiv.Perm (Fin m),
            Complex.exp (Complex.I * (t : ℂ) * (R : ℂ))) -
          Complex.I * (t : ℂ) * ∑ τ : Equiv.Perm (Fin m),
            ∫ θ in (-R)..R, g τ θ) := by
            congr 1
            rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = Nℂ⁻¹ * (Nℂ * Complex.exp (Complex.I * (t : ℂ) * (R : ℂ)) -
          Complex.I * (t : ℂ) * (∫ θ in (-R)..R,
            ∑ τ : Equiv.Perm (Fin m), g τ θ)) := by
            rw [hsum_const, hswap]
    _ = Complex.exp (Complex.I * (t : ℂ) * (R : ℂ)) -
          Complex.I * (t : ℂ) * (∫ θ in (-R)..R,
            (permArrayCDF c θ : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))) := by
            have h1 : Nℂ⁻¹ * (Nℂ * Complex.exp (Complex.I * (t : ℂ) * (R : ℂ))) =
                Complex.exp (Complex.I * (t : ℂ) * (R : ℂ)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hNne, one_mul]
            have h2 : Nℂ⁻¹ * (Complex.I * (t : ℂ) *
                (∫ θ in (-R)..R, ∑ τ : Equiv.Perm (Fin m), g τ θ)) =
                Complex.I * (t : ℂ) * (∫ θ in (-R)..R,
                  (permArrayCDF c θ : ℂ) *
                    Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))) := by
              rw [← mul_assoc, mul_comm Nℂ⁻¹ (Complex.I * (t : ℂ)), mul_assoc,
                hCDF_int]
            rw [mul_sub, h1, h2]

private lemma intervalIntegrable_permArrayCDF_mul_exp {m : ℕ}
    (c : Fin m → Fin m → ℝ) {t R : ℝ} (hR : 0 < R) :
    IntervalIntegrable (fun θ : ℝ => (permArrayCDF c θ : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))) volume (-R) R := by
  classical
  let g : Equiv.Perm (Fin m) → ℝ → ℂ := fun τ θ =>
    (if permArraySum c τ ≤ θ then (1 : ℂ) else 0) *
      Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))
  have hsum : IntervalIntegrable (fun θ : ℝ =>
      ∑ τ : Equiv.Perm (Fin m), g τ θ) volume (-R) R := by
      have h := IntervalIntegrable.sum (Finset.univ : Finset (Equiv.Perm (Fin m)))
        (f := g) (fun τ _ => intervalIntegrable_indicator_mul_exp hR)
      have hfun : (∑ τ : Equiv.Perm (Fin m), g τ) =
          fun θ : ℝ => ∑ τ : Equiv.Perm (Fin m), g τ θ := by
        ext θ
        rw [Finset.sum_apply]
      rwa [hfun] at h
  have hscaled : IntervalIntegrable (fun θ : ℝ =>
      ((Nat.factorial m : ℝ) : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin m), g τ θ)
      volume (-R) R := hsum.const_mul _
  refine hscaled.congr ?_
  intro θ _
  dsimp [g]
  rw [ofReal_permArrayCDF c θ]
  rw [Finset.mul_sum]
  rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [Complex.ofReal_natCast]
  ring

private lemma stdNormalPDF_complex_tail_bound {s : Set ℝ} (hs : MeasurableSet s)
    (t : ℝ) (e : ℂ) (he : ‖e‖ = 1) :
    ‖(∫ x in s, (stdNormalPDF x : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) -
      (∫ x in s, (stdNormalPDF x : ℂ)) * e‖ ≤
    2 * (∫ x in s, stdNormalPDF x) := by
  have hint1 : IntegrableOn (fun x : ℝ => (stdNormalPDF x : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) s volume :=
    (integrable_stdNormalPDF_complex_mul_exp t).integrableOn
  have hint2 : IntegrableOn (fun x : ℝ => (stdNormalPDF x : ℂ) * e) s volume :=
    (integrable_stdNormalPDF_complex.mul_const e).integrableOn
  have hEq : (∫ x in s, (stdNormalPDF x : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) -
      (∫ x in s, (stdNormalPDF x : ℂ)) * e =
      ∫ x in s, (stdNormalPDF x : ℂ) *
        (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - e) := by
    have h2 : (∫ x in s, (stdNormalPDF x : ℂ)) * e =
        ∫ x in s, (stdNormalPDF x : ℂ) * e := by
      rw [integral_mul_const]
    rw [h2, ← integral_sub hint1 hint2]
    apply setIntegral_congr_fun hs
    intro x _
    ring
  have hbound : ∀ x ∈ s,
      ‖(stdNormalPDF x : ℂ) *
        (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - e)‖ ≤
        2 * stdNormalPDF x := by
    intro x _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (stdNormalPDF_nonneg x)]
    have hdiff : ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - e‖ ≤ 2 := by
      calc
        ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - e‖
            ≤ ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ + ‖e‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_exp_I_mul_real t x, he]
        _ = 2 := by norm_num
    calc
      stdNormalPDF x * ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - e‖
          ≤ stdNormalPDF x * 2 :=
            mul_le_mul_of_nonneg_left hdiff (stdNormalPDF_nonneg x)
      _ = 2 * stdNormalPDF x := by ring
  have hIntDiff : IntegrableOn (fun x : ℝ => (stdNormalPDF x : ℂ) *
      (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - e)) s volume := by
    refine (integrableOn_congr_fun (s := s)
      (f := fun x : ℝ => (stdNormalPDF x : ℂ) *
        (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - e))
      (g := fun x : ℝ => (stdNormalPDF x : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - (stdNormalPDF x : ℂ) * e)
      (fun x _ => by ring) hs).mpr ?_
    exact hint1.sub hint2
  rw [hEq]
  calc
    ‖∫ x in s, (stdNormalPDF x : ℂ) *
        (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - e)‖
        ≤ ∫ x in s, ‖(stdNormalPDF x : ℂ) *
            (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - e)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ x in s, 2 * stdNormalPDF x := by
          apply setIntegral_mono_on
          · exact hIntDiff.norm
          · exact (integrable_stdNormalPDF.const_mul (2 : ℝ)).integrableOn
          · exact hs
          · exact hbound
    _ = 2 * ∫ x in s, stdNormalPDF x := by
          rw [integral_const_mul]

theorem charFun_approx_of_berry_esseen {m : ℕ}
    (c : Fin m → Fin m → ℝ) (δ : ℝ)
    (hcdf : ∀ z : ℝ, |permArrayCDF c z - stdNormalCDF z| ≤ δ)
    (hvar : ((Nat.factorial m : ℝ)⁻¹) *
      ∑ τ : Equiv.Perm (Fin m), (permArraySum c τ) ^ 2 = 1) :
    ∀ (t : ℝ) (R : ℝ), 0 < R →
      ‖((Nat.factorial m : ℝ) : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin m),
          Complex.exp (Complex.I * (t : ℂ) * (permArraySum c τ : ℂ)) -
        (Real.exp (-(t ^ 2) / 2) : ℂ)‖ ≤
        2 * R * |t| * δ + 4 / R ^ 2 := by
  classical
  intro t R hR
  let N : ℝ := Nat.factorial m
  have hNpos : 0 < N := by
    dsimp [N]
    exact_mod_cast Nat.factorial_pos m
  have hNinv_norm : ‖((N : ℂ)⁻¹)‖ = N⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNpos]
  have hNinv_nonneg : 0 ≤ N⁻¹ := inv_nonneg.mpr hNpos.le
  have hδ0 : 0 ≤ δ := by
    have h := hcdf 0
    have h0 : 0 ≤ |permArrayCDF c 0 - stdNormalCDF 0| := abs_nonneg _
    linarith
  let X : Equiv.Perm (Fin m) → ℝ := fun τ => permArraySum c τ
  let A : ℂ := (N : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin m),
    Complex.exp (Complex.I * (t : ℂ) * (X τ : ℂ))
  let Aclip : ℂ := (N : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin m),
    Complex.exp (Complex.I * (t : ℂ) * (clipR R (X τ) : ℂ))
  let eR : ℂ := Complex.exp (Complex.I * (t : ℂ) * (R : ℂ))
  let eL : ℂ := Complex.exp (Complex.I * (t : ℂ) * ((-R : ℝ) : ℂ))
  let K : ℂ := ∫ θ in (-R)..R, (stdNormalCDF θ : ℂ) *
    Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))
  let B : ℂ := eR - Complex.I * (t : ℂ) * K
  let G : ℂ := Complex.exp (-(((t : ℂ) ^ 2) / 2))
  have hterm : ∀ τ : Equiv.Perm (Fin m),
      ‖Complex.exp (Complex.I * (t : ℂ) * (X τ : ℂ)) -
        Complex.exp (Complex.I * (t : ℂ) * (clipR R (X τ) : ℂ))‖ ≤
        if R < |X τ| then (2 : ℝ) else 0 := by
    intro τ
    by_cases hx : R < |X τ|
    · rw [if_pos hx]
      calc
        ‖Complex.exp (Complex.I * (t : ℂ) * (X τ : ℂ)) -
            Complex.exp (Complex.I * (t : ℂ) * (clipR R (X τ) : ℂ))‖
            ≤ ‖Complex.exp (Complex.I * (t : ℂ) * (X τ : ℂ))‖ +
                ‖Complex.exp (Complex.I * (t : ℂ) * (clipR R (X τ) : ℂ))‖ :=
              norm_sub_le _ _
        _ = 1 + 1 := by
              rw [norm_exp_I_mul_real t (X τ),
                norm_exp_I_mul_real t (clipR R (X τ))]
        _ = 2 := by norm_num
    · rw [if_neg hx]
      have hle : |X τ| ≤ R := le_of_not_gt hx
      have hbounds := abs_le.mp hle
      have hself : clipR R (X τ) = X τ := clipR_eq_self hbounds.1 hbounds.2
      simp [hself]
  have hA_clip : ‖A - Aclip‖ ≤ 2 / R ^ 2 := by
    have hdiff : A - Aclip = (N : ℂ)⁻¹ *
        ∑ τ : Equiv.Perm (Fin m),
          (Complex.exp (Complex.I * (t : ℂ) * (X τ : ℂ)) -
            Complex.exp (Complex.I * (t : ℂ) * (clipR R (X τ) : ℂ))) := by
      dsimp [A, Aclip]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff]
    calc
      ‖(N : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin m),
          (Complex.exp (Complex.I * (t : ℂ) * (X τ : ℂ)) -
            Complex.exp (Complex.I * (t : ℂ) * (clipR R (X τ) : ℂ)))‖
          = ‖(N : ℂ)⁻¹‖ * ‖∑ τ : Equiv.Perm (Fin m),
              (Complex.exp (Complex.I * (t : ℂ) * (X τ : ℂ)) -
                Complex.exp (Complex.I * (t : ℂ) * (clipR R (X τ) : ℂ)))‖ :=
            norm_mul _ _
      _ ≤ ‖(N : ℂ)⁻¹‖ * ∑ τ : Equiv.Perm (Fin m),
              ‖Complex.exp (Complex.I * (t : ℂ) * (X τ : ℂ)) -
                Complex.exp (Complex.I * (t : ℂ) * (clipR R (X τ) : ℂ))‖ := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            exact norm_sum_le _ _
      _ ≤ N⁻¹ * ∑ τ : Equiv.Perm (Fin m),
              (if R < |X τ| then (2 : ℝ) else 0) := by
            rw [hNinv_norm]
            apply mul_le_mul_of_nonneg_left ?_ hNinv_nonneg
            apply Finset.sum_le_sum
            intro τ _
            exact hterm τ
      _ ≤ N⁻¹ * ∑ τ : Equiv.Perm (Fin m), (2 * (X τ) ^ 2 / R ^ 2) := by
            apply mul_le_mul_of_nonneg_left ?_ hNinv_nonneg
            apply Finset.sum_le_sum
            intro τ _
            by_cases hx : R < |X τ|
            · rw [if_pos hx]
              have hR2pos : 0 < R ^ 2 := pow_pos hR 2
              have hsq : R ^ 2 < (X τ) ^ 2 := by
                have h := (sq_lt_sq (a := R) (b := X τ)).mpr ?_
                · exact h
                · simpa [abs_of_pos hR] using hx
              have hle : (2 : ℝ) ≤ 2 * (X τ) ^ 2 / R ^ 2 := by
                rw [le_div_iff₀ hR2pos]
                linarith
              exact hle
            · rw [if_neg hx]
              have hR2pos : 0 < R ^ 2 := pow_pos hR 2
              exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg (X τ))) hR2pos.le
      _ = N⁻¹ * ((2 / R ^ 2) * ∑ τ : Equiv.Perm (Fin m), (X τ) ^ 2) := by
            congr 1
            have hsum2 : (∑ τ : Equiv.Perm (Fin m), (2 * (X τ) ^ 2 / R ^ 2)) =
                (2 / R ^ 2) * ∑ τ : Equiv.Perm (Fin m), (X τ) ^ 2 := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro τ _
              ring
            exact hsum2
      _ = 2 / R ^ 2 := by
            have hxsum : N⁻¹ * ∑ τ : Equiv.Perm (Fin m), (X τ) ^ 2 = 1 := by
              simpa [N, X] using hvar
            calc
              N⁻¹ * ((2 / R ^ 2) * ∑ τ : Equiv.Perm (Fin m), (X τ) ^ 2)
                  = (2 / R ^ 2) * (N⁻¹ * ∑ τ : Equiv.Perm (Fin m), (X τ) ^ 2) := by
                    ring
              _ = 2 / R ^ 2 := by rw [hxsum, mul_one]
  have hAclip_eq : Aclip = eR - Complex.I * (t : ℂ) *
      ∫ θ in (-R)..R, (permArrayCDF c θ : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) := by
    dsimp [Aclip, eR]
    have h := average_exp_clipR_eq (c := c) (t := t) (R := R) hR
    simpa [N, X] using h
  have hKint : IntervalIntegrable (fun θ : ℝ => (stdNormalCDF θ : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))) volume (-R) R := by
    apply Continuous.intervalIntegrable
    exact (Complex.continuous_ofReal.comp stdNormalCDF_continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hJint := intervalIntegrable_permArrayCDF_mul_exp (c := c) (t := t) hR
  have hAclip_B : ‖Aclip - B‖ ≤ 2 * R * |t| * δ := by
    have hdiff : Aclip - B =
        - (Complex.I * (t : ℂ)) * ∫ θ in (-R)..R,
          ((permArrayCDF c θ : ℂ) - (stdNormalCDF θ : ℂ)) *
            Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) := by
      have hint_sub :
          (∫ θ in (-R)..R, ((permArrayCDF c θ : ℂ) - (stdNormalCDF θ : ℂ)) *
            Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))) =
          (∫ θ in (-R)..R, (permArrayCDF c θ : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))) -
          ∫ θ in (-R)..R, (stdNormalCDF θ : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) := by
        rw [← intervalIntegral.integral_sub hJint hKint]
        apply intervalIntegral.integral_congr
        intro θ _
        ring
      rw [hAclip_eq]
      dsimp [B, K]
      rw [hint_sub]
      ring
    rw [hdiff]
    have hconst_int : ‖∫ θ in (-R)..R,
        ((permArrayCDF c θ : ℂ) - (stdNormalCDF θ : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))‖ ≤ δ * |R - (-R)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro θ _
      have hc := hcdf θ
      have hcast : ‖((permArrayCDF c θ : ℂ) - (stdNormalCDF θ : ℂ))‖ =
          |permArrayCDF c θ - stdNormalCDF θ| := by
        have hdiffcast : ((permArrayCDF c θ : ℂ) - (stdNormalCDF θ : ℂ)) =
            ((permArrayCDF c θ - stdNormalCDF θ : ℝ) : ℂ) := by
          rw [Complex.ofReal_sub]
        rw [hdiffcast, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_mul, hcast, norm_exp_I_mul_real t θ, mul_one]
      exact hc
    have hfactor_norm : ‖-(Complex.I * (t : ℂ))‖ = |t| := by
      rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    calc
      ‖-(Complex.I * (t : ℂ)) * ∫ θ in (-R)..R,
          ((permArrayCDF c θ : ℂ) - (stdNormalCDF θ : ℂ)) *
            Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))‖
          = ‖-(Complex.I * (t : ℂ))‖ * ‖∫ θ in (-R)..R,
              ((permArrayCDF c θ : ℂ) - (stdNormalCDF θ : ℂ)) *
                Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))‖ := norm_mul _ _
      _ = |t| * ‖∫ θ in (-R)..R,
              ((permArrayCDF c θ : ℂ) - (stdNormalCDF θ : ℂ)) *
                Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))‖ := by
            rw [hfactor_norm]
      _ ≤ |t| * (δ * |R - (-R)|) :=
            mul_le_mul_of_nonneg_left hconst_int (abs_nonneg t)
      _ = 2 * R * |t| * δ := by
            have hRdiff : |R - (-R)| = 2 * R := by
              have : R - (-R) = 2 * R := by ring
              rw [this, abs_of_pos (by linarith : (0 : ℝ) < 2 * R)]
            rw [hRdiff]
            ring
  have hG : G = ∫ x : ℝ, (stdNormalPDF x : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
    dsimp [G]
    exact (integral_stdNormalPDF_mul_exp t).symm
  let Rinter : ℂ := ∫ x in (-R)..R, (stdNormalPDF x : ℂ) *
    Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
  let tailL : ℂ := ∫ x in Set.Iic (-R), (stdNormalPDF x : ℂ) *
    Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
  let tailR : ℂ := ∫ x in Set.Ioi R, (stdNormalPDF x : ℂ) *
    Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
  let tailProbL : ℝ := ∫ x in Set.Iic (-R), stdNormalPDF x
  let tailProbR : ℝ := ∫ x in Set.Ioi R, stdNormalPDF x
  have hsplit : G = Rinter + tailL + tailR := by
    have h' : Rinter = (∫ x : ℝ, (stdNormalPDF x : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) - tailL - tailR := by
      dsimp [Rinter, tailL, tailR]
      exact integral_interval_eq_integral_sub_tails
        (integrable_stdNormalPDF_complex_mul_exp t) hR
    rw [← hG] at h'
    rw [h']
    abel
  have hB_eq : B = Rinter + ((1 : ℂ) - (stdNormalCDF R : ℂ)) * eR +
      (stdNormalCDF (-R) : ℂ) * eL := by
    dsimp [B, Rinter, K, eR, eL]
    rw [stdNormal_ibp R t]
    ring
  have hCDFneg : (stdNormalCDF (-R) : ℂ) =
      ∫ x in Set.Iic (-R), (stdNormalPDF x : ℂ) := by
    unfold stdNormalCDF
    have h : (∫ x in Set.Iic (-R), (stdNormalPDF x : ℂ)) =
        ((∫ x in Set.Iic (-R), stdNormalPDF x : ℝ) : ℂ) :=
      integral_ofReal
    exact h.symm
  have hCDFpos_real : (1 : ℝ) - stdNormalCDF R =
      ∫ x in Set.Ioi R, stdNormalPDF x := by
    have hunion : Set.Iic R ∪ Set.Ioi R = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact le_or_gt x R
    have hdisj : Disjoint (Set.Iic R) (Set.Ioi R) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Set.mem_Iic] at hx1
      simp only [Set.mem_Ioi] at hx2
      exact absurd hx2 (not_lt.mpr hx1)
    have hsplit_int := setIntegral_union hdisj measurableSet_Ioi
      integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn
    rw [hunion, setIntegral_univ, integral_stdNormalPDF_eq_one] at hsplit_int
    unfold stdNormalCDF
    linarith
  have hCDFpos : (1 : ℂ) - (stdNormalCDF R : ℂ) =
      ∫ x in Set.Ioi R, (stdNormalPDF x : ℂ) := by
    have h : (∫ x in Set.Ioi R, (stdNormalPDF x : ℂ)) =
        ((∫ x in Set.Ioi R, stdNormalPDF x : ℝ) : ℂ) :=
      integral_ofReal
    rw [← hCDFpos_real] at h
    rw [h, Complex.ofReal_sub, Complex.ofReal_one]
  have heR : ‖eR‖ = 1 := by
    dsimp [eR]
    exact norm_exp_I_mul_real t R
  have heL : ‖eL‖ = 1 := by
    dsimp [eL]
    exact norm_exp_I_mul_real t (-R)
  have hTailL := stdNormalPDF_complex_tail_bound (s := Set.Iic (-R))
    measurableSet_Iic t eL heL
  have hTailR := stdNormalPDF_complex_tail_bound (s := Set.Ioi R)
    measurableSet_Ioi t eR heR
  have hGB : ‖G - B‖ ≤ 2 / R ^ 2 := by
    have hB_eq2 : B = Rinter +
        (∫ x in Set.Ioi R, (stdNormalPDF x : ℂ)) * eR +
        (∫ x in Set.Iic (-R), (stdNormalPDF x : ℂ)) * eL := by
      rw [hB_eq, hCDFpos, hCDFneg]
    have hdecomp : G - B =
        (tailL - (∫ x in Set.Iic (-R), (stdNormalPDF x : ℂ)) * eL) +
        (tailR - (∫ x in Set.Ioi R, (stdNormalPDF x : ℂ)) * eR) := by
      rw [hsplit, hB_eq2]
      abel
    calc
      ‖G - B‖ = ‖(tailL - (∫ x in Set.Iic (-R), (stdNormalPDF x : ℂ)) * eL) +
          (tailR - (∫ x in Set.Ioi R, (stdNormalPDF x : ℂ)) * eR)‖ := by
            rw [hdecomp]
      _ ≤ ‖tailL - (∫ x in Set.Iic (-R), (stdNormalPDF x : ℂ)) * eL‖ +
            ‖tailR - (∫ x in Set.Ioi R, (stdNormalPDF x : ℂ)) * eR‖ :=
            norm_add_le _ _
      _ ≤ 2 * tailProbL + 2 * tailProbR := by
            have hL := hTailL
            have hR' := hTailR
            dsimp [tailL, tailR, tailProbL, tailProbR]
            linarith
      _ = 2 * (tailProbL + tailProbR) := by ring
      _ ≤ 2 / R ^ 2 := by
            have htail := stdNormalPDF_tail_sum_le hR
            dsimp [tailProbL, tailProbR]
            have h1 : 2 * ((∫ x in Set.Iic (-R), stdNormalPDF x) +
                (∫ x in Set.Ioi R, stdNormalPDF x)) ≤ 2 * (1 / R ^ 2) := by
              linarith
            have h2 : 2 * (1 / R ^ 2) = 2 / R ^ 2 := by ring
            linarith
  have hnormBG : ‖B - G‖ = ‖G - B‖ := norm_sub_rev B G
  have hGB' : ‖B - G‖ ≤ 2 / R ^ 2 := by
    rwa [hnormBG]
  have hA_final : ‖A - G‖ ≤ 2 * R * |t| * δ + 4 / R ^ 2 := by
    have heq : A - G = (A - Aclip) + (Aclip - B) + (B - G) := by abel
    calc
      ‖A - G‖ = ‖(A - Aclip) + (Aclip - B) + (B - G)‖ := by rw [heq]
      _ ≤ ‖(A - Aclip) + (Aclip - B)‖ + ‖B - G‖ := norm_add_le _ _
      _ ≤ (‖A - Aclip‖ + ‖Aclip - B‖) + ‖B - G‖ := by
            have h := norm_add_le (A - Aclip) (Aclip - B)
            linarith
      _ ≤ (2 / R ^ 2 + 2 * R * |t| * δ) + 2 / R ^ 2 := by
            linarith [hA_clip, hAclip_B, hGB']
      _ = 2 * R * |t| * δ + 4 / R ^ 2 := by ring
  have hG_real : G = (Real.exp (-(t ^ 2) / 2) : ℂ) := by
    dsimp [G]
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have htarget :
      ‖((Nat.factorial m : ℝ) : ℂ)⁻¹ *
          ∑ τ : Equiv.Perm (Fin m),
            Complex.exp (Complex.I * (t : ℂ) * (permArraySum c τ : ℂ)) -
        (Real.exp (-(t ^ 2) / 2) : ℂ)‖ ≤
        2 * R * |t| * δ + 4 / R ^ 2 := by
    have heq : ((Nat.factorial m : ℝ) : ℂ)⁻¹ *
          ∑ τ : Equiv.Perm (Fin m),
            Complex.exp (Complex.I * (t : ℂ) * (permArraySum c τ : ℂ)) -
        (Real.exp (-(t ^ 2) / 2) : ℂ) = A - G := by
      rw [hG_real]
    rw [heq]
    exact hA_final
  exact htarget

private lemma charFun_approx_of_berry_esseen_rpow {m : ℕ}
    (c : Fin m → Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hcdf : ∀ z : ℝ, |permArrayCDF c z - stdNormalCDF z| ≤ δ)
    (hvar : ((Nat.factorial m : ℝ)⁻¹) *
      ∑ τ : Equiv.Perm (Fin m), (permArraySum c τ) ^ 2 = 1) :
    ∀ t : ℝ,
      ‖((Nat.factorial m : ℝ) : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin m),
          Complex.exp (Complex.I * (t : ℂ) * (permArraySum c τ : ℂ)) -
        (Real.exp (-(t ^ 2) / 2) : ℂ)‖ ≤
        (2 * |t| + 4) * δ ^ ((2 : ℝ) / 3) := by
  intro t
  have hRpos : 0 < δ ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hδ _
  have hmain := charFun_approx_of_berry_esseen c δ hcdf hvar t
    (δ ^ (-(1 : ℝ) / 3)) hRpos
  have hRδ : (δ ^ (-(1 : ℝ) / 3)) * δ = δ ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add_one hδ.ne']
    congr 1
    norm_num
  have hR2 : (δ ^ (-(1 : ℝ) / 3)) ^ 2 = (δ ^ ((2 : ℝ) / 3))⁻¹ := by
    rw [pow_two, ← Real.rpow_add hδ]
    have hExp : -(1 : ℝ) / 3 + -(1 : ℝ) / 3 = -((2 : ℝ) / 3) := by norm_num
    rw [hExp]
    rw [Real.rpow_neg hδ.le ((2 : ℝ) / 3)]
  have hterm1 : 2 * (δ ^ (-(1 : ℝ) / 3)) * |t| * δ =
      2 * |t| * δ ^ ((2 : ℝ) / 3) := by
    rw [show 2 * (δ ^ (-(1 : ℝ) / 3)) * |t| * δ =
        2 * |t| * ((δ ^ (-(1 : ℝ) / 3)) * δ) by ring]
    rw [hRδ]
  have hterm2 : 4 / (δ ^ (-(1 : ℝ) / 3)) ^ 2 = 4 * δ ^ ((2 : ℝ) / 3) := by
    rw [div_eq_mul_inv, hR2, inv_inv]
  calc
    ‖((Nat.factorial m : ℝ) : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin m),
        Complex.exp (Complex.I * (t : ℂ) * (permArraySum c τ : ℂ)) -
      (Real.exp (-(t ^ 2) / 2) : ℂ)‖
        ≤ 2 * (δ ^ (-(1 : ℝ) / 3)) * |t| * δ +
            4 / (δ ^ (-(1 : ℝ) / 3)) ^ 2 := hmain
    _ = 2 * |t| * δ ^ ((2 : ℝ) / 3) + 4 * δ ^ ((2 : ℝ) / 3) := by
          rw [hterm1, hterm2]
    _ = (2 * |t| + 4) * δ ^ ((2 : ℝ) / 3) := by ring

private lemma permCentered_charFun_eq {m : ℕ} (hm : 4 ≤ m)
    (a b : Fin m → ℤ) (ha : Function.Injective a) (hb : Function.Injective b)
    (θ : ℝ) :
    ((Nat.factorial m : ℝ) : ℂ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin m),
        Complex.exp (Complex.I *
          ((2 * Real.pi * Real.sqrt (permIntVariance a b) * θ : ℝ) : ℂ) *
          (permArraySum (permCenteredMatrix a b) τ : ℂ)) =
      Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) *
          (((m : ℝ) * permIntMean a * permIntMean b : ℝ) : ℂ))) *
        permIntCharFun a b θ := by
  classical
  let s : ℝ := Real.sqrt (permIntVariance a b)
  let C : ℝ := (m : ℝ) * permIntMean a * permIntMean b
  change ((Nat.factorial m : ℝ) : ℂ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin m),
        Complex.exp (Complex.I * ((2 * Real.pi * s * θ : ℝ) : ℂ) *
          (permArraySum (permCenteredMatrix a b) τ : ℂ)) =
      Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ))) *
        permIntCharFun a b θ
  have hs2pos : 0 < permIntVariance a b := permIntVariance_pos hm a b ha hb
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs2pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hsC_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
  have hex := permInt_exact_variance hm a b ha hb
  have hrepr := hex.2.2.2.1
  have hpoint : ∀ τ : Equiv.Perm (Fin m),
      Complex.exp (Complex.I * ((2 * Real.pi * s * θ : ℝ) : ℂ) *
          (permArraySum (permCenteredMatrix a b) τ : ℂ)) =
        Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            ((permIntSum a b τ : ℤ) : ℂ)) := by
    intro τ
    have hLval : (permArraySum (permCenteredMatrix a b) τ : ℂ) =
        ((((permIntSum a b τ : ℤ) : ℂ) - (C : ℂ)) / (s : ℂ)) := by
      rw [hrepr τ]
      dsimp [s, C]
      push_cast
      ring
    rw [hLval, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hsC_ne]
    ring
  calc
    ((Nat.factorial m : ℝ) : ℂ)⁻¹ *
        ∑ τ : Equiv.Perm (Fin m),
          Complex.exp (Complex.I * ((2 * Real.pi * s * θ : ℝ) : ℂ) *
            (permArraySum (permCenteredMatrix a b) τ : ℂ))
        = ((Nat.factorial m : ℝ) : ℂ)⁻¹ *
            ∑ τ : Equiv.Perm (Fin m),
              (Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ))) *
                Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                  ((permIntSum a b τ : ℤ) : ℂ))) := by
            congr 1
            apply Finset.sum_congr rfl
            intro τ _
            exact hpoint τ
    _ = Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ))) *
          (((Nat.factorial m : ℝ) : ℂ)⁻¹ *
            ∑ τ : Equiv.Perm (Fin m),
              Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                ((permIntSum a b τ : ℤ) : ℂ))) := by
            have hsum_mul :
                (∑ τ : Equiv.Perm (Fin m),
                  (Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ))) *
                    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                      ((permIntSum a b τ : ℤ) : ℂ)))) =
                Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ))) *
                  ∑ τ : Equiv.Perm (Fin m),
                    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                      ((permIntSum a b τ : ℤ) : ℂ)) := by
                  rw [Finset.mul_sum]
            rw [hsum_mul]
            ring
    _ = Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ))) *
          permIntCharFun a b θ := by
            unfold permIntCharFun
            rfl

/-! ## Arc estimates for Lemma C4 -/

private lemma abs_sub_round_eq_abs_of_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |x - (round x : ℝ)| = |x| := by
  have hx' := abs_le.mp hx
  by_cases hlt : x < 1 / 2
  · have hround : round x = 0 := round_eq_zero_iff.mpr ⟨hx'.1, hlt⟩
    rw [hround]
    simp
  · have hxeq : x = 1 / 2 := le_antisymm hx'.2 (le_of_not_gt hlt)
    subst hxeq
    have hround : round ((1 / 2 : ℝ)) = 1 := by
      simp
    rw [hround]
    norm_num

private lemma sum_pair_diff_sq_int {m : ℕ} (hm : 0 < m) (a : Fin m → ℤ) :
    (∑ i : Fin m, ∑ j : Fin m, ((a i - a j : ℤ) : ℝ) ^ 2) =
      2 * (m : ℝ) * permIntCenteredSq a := by
  have hpair := sum_pair_diff_sq_eq hm (fun i : Fin m => (a i : ℝ))
  have hcast : (∑ i : Fin m, ∑ j : Fin m, ((a i - a j : ℤ) : ℝ) ^ 2) =
      ∑ i : Fin m, ∑ j : Fin m, ((a i : ℝ) - (a j : ℝ)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  have hcenter :
      (∑ i : Fin m, ((a i : ℝ) - (m : ℝ)⁻¹ * ∑ j : Fin m, (a j : ℝ)) ^ 2) =
        permIntCenteredSq a := by
    dsimp [permIntCenteredSq, permIntMean]
  rw [hcast, hpair, hcenter]

private lemma roosEnergy_eq_of_small {m : ℕ} (a b : Fin m → ℤ) (θ : ℝ)
    (hsmall : ∀ i j k l : Fin m,
      |θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ)| ≤ 1 / 2) :
    roosEnergy a b θ =
      ((m : ℝ) ^ 3)⁻¹ * θ ^ 2 *
        (∑ i : Fin m, ∑ j : Fin m, ((a i - a j : ℤ) : ℝ) ^ 2) *
        (∑ k : Fin m, ∑ l : Fin m, ((b k - b l : ℤ) : ℝ) ^ 2) := by
  have hterm : ∀ i j k l : Fin m,
      (|θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ) -
        (round (θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ)) : ℝ)|) ^ 2 =
      θ ^ 2 * (((a i - a j : ℤ) : ℝ) ^ 2 * ((b k - b l : ℤ) : ℝ) ^ 2) := by
    intro i j k l
    rw [abs_sub_round_eq_abs_of_le_half (hsmall i j k l), abs_mul, abs_mul]
    rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
    ring
  have hsum_term :
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        (|θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ) -
          (round (θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ)) : ℝ)|) ^ 2) =
      θ ^ 2 *
        (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          (((a i - a j : ℤ) : ℝ) ^ 2 * ((b k - b l : ℤ) : ℝ) ^ 2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    exact hterm i j k l
  have hfac :
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        (((a i - a j : ℤ) : ℝ) ^ 2 * ((b k - b l : ℤ) : ℝ) ^ 2)) =
      (∑ i : Fin m, ∑ j : Fin m, ((a i - a j : ℤ) : ℝ) ^ 2) *
        (∑ k : Fin m, ∑ l : Fin m, ((b k - b l : ℤ) : ℝ) ^ 2) := by
    let SB : ℝ := ∑ k : Fin m, ∑ l : Fin m, ((b k - b l : ℤ) : ℝ) ^ 2
    have hinner : ∀ i j : Fin m,
        (∑ k : Fin m, ∑ l : Fin m,
          (((a i - a j : ℤ) : ℝ) ^ 2 * ((b k - b l : ℤ) : ℝ) ^ 2)) =
        (((a i - a j : ℤ) : ℝ) ^ 2) * SB := by
      intro i j
      dsimp [SB]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
    calc
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        (((a i - a j : ℤ) : ℝ) ^ 2 * ((b k - b l : ℤ) : ℝ) ^ 2))
          = ∑ i : Fin m, ∑ j : Fin m,
              ((((a i - a j : ℤ) : ℝ) ^ 2) * SB) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact hinner i j
      _ = ∑ i : Fin m,
            ((∑ j : Fin m, ((a i - a j : ℤ) : ℝ) ^ 2) * SB) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_mul]
      _ = (∑ i : Fin m, ∑ j : Fin m, ((a i - a j : ℤ) : ℝ) ^ 2) * SB := by
            rw [Finset.sum_mul]
      _ = (∑ i : Fin m, ∑ j : Fin m, ((a i - a j : ℤ) : ℝ) ^ 2) *
            (∑ k : Fin m, ∑ l : Fin m, ((b k - b l : ℤ) : ℝ) ^ 2) := rfl
  unfold roosEnergy
  rw [hsum_term, hfac]
  ring

private lemma permIntVariance_nonneg {m : ℕ} (hm : 4 ≤ m) (a b : Fin m → ℤ) :
    0 ≤ permIntVariance a b := by
  have hSA : 0 ≤ permIntCenteredSq a := by
    unfold permIntCenteredSq
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSB : 0 ≤ permIntCenteredSq b := by
    unfold permIntCenteredSq
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hm1pos : 0 < (m : ℝ) - 1 := by
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  unfold permIntVariance
  exact div_nonneg (mul_nonneg hSA hSB) hm1pos.le

private lemma roosEnergy_ge_of_abs_le_quarter {m : ℕ} (hm : 4 ≤ m)
    (C3 : ℝ) (hC3 : 1 ≤ C3) (a b : Fin m → ℤ)
    (ha_range : ∀ i, 0 ≤ a i ∧ (a i : ℝ) ≤ C3 * (m : ℝ))
    (hb_range : ∀ k, 0 ≤ b k ∧ (b k : ℝ) ≤ C3 * (m : ℝ))
    {θ : ℝ} (hθ : |θ| ≤ 1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2)) :
    2 * permIntVariance a b * θ ^ 2 ≤ roosEnergy a b θ := by
  have hmpos : 0 < m := by omega
  have hmRpos : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hC3pos : 0 < C3 := lt_of_lt_of_le zero_lt_one hC3
  have ha_diff : ∀ i j : Fin m,
      |((a i - a j : ℤ) : ℝ)| ≤ C3 * (m : ℝ) := by
    intro i j
    have hi := ha_range i
    have hj := ha_range j
    have hi0 : (0 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast hi.1
    have hj0 : (0 : ℝ) ≤ (a j : ℝ) := by exact_mod_cast hj.1
    have hsub : ((a i - a j : ℤ) : ℝ) = (a i : ℝ) - (a j : ℝ) := by
      push_cast
      ring
    rw [hsub, abs_le]
    constructor <;> linarith [hi0, hi.2, hj0, hj.2]
  have hb_diff : ∀ k l : Fin m,
      |((b k - b l : ℤ) : ℝ)| ≤ C3 * (m : ℝ) := by
    intro k l
    have hk := hb_range k
    have hl := hb_range l
    have hk0 : (0 : ℝ) ≤ (b k : ℝ) := by exact_mod_cast hk.1
    have hl0 : (0 : ℝ) ≤ (b l : ℝ) := by exact_mod_cast hl.1
    have hsub : ((b k - b l : ℤ) : ℝ) = (b k : ℝ) - (b l : ℝ) := by
      push_cast
      ring
    rw [hsub, abs_le]
    constructor <;> linarith [hk0, hk.2, hl0, hl.2]
  have hC3m_nonneg : 0 ≤ C3 * (m : ℝ) := mul_nonneg hC3pos.le hmRpos.le
  have hsmall : ∀ i j k l : Fin m,
      |θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ)| ≤ 1 / 2 := by
    intro i j k l
    have hA := ha_diff i j
    have hB := hb_diff k l
    rw [abs_mul, abs_mul]
    have hθ_nonneg : 0 ≤ |θ| := abs_nonneg θ
    have hden_nonneg : 0 ≤ 4 * C3 ^ 2 * (m : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C3)) (sq_nonneg (m : ℝ))
    have h1 : |θ| * |((a i - a j : ℤ) : ℝ)| ≤
        (1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2)) * (C3 * (m : ℝ)) := by
      apply mul_le_mul hθ hA (abs_nonneg _)
      exact div_nonneg (by norm_num) hden_nonneg
    have h2 : |θ| * |((a i - a j : ℤ) : ℝ)| *
          |((b k - b l : ℤ) : ℝ)| ≤
        (1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2)) * (C3 * (m : ℝ)) *
          (C3 * (m : ℝ)) := by
      apply mul_le_mul h1 hB (abs_nonneg _)
      exact mul_nonneg (div_nonneg (by norm_num) hden_nonneg) hC3m_nonneg
    have hval : (1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2)) * (C3 * (m : ℝ)) *
        (C3 * (m : ℝ)) = 1 / 4 := by
      field_simp [hC3pos.ne', hmRpos.ne']
    rw [hval] at h2
    linarith
  have henergy := roosEnergy_eq_of_small a b θ hsmall
  have hpairA := sum_pair_diff_sq_int hmpos a
  have hpairB := sum_pair_diff_sq_int hmpos b
  have henergy2 : roosEnergy a b θ =
      (4 * ((m : ℝ) - 1) / (m : ℝ)) * permIntVariance a b * θ ^ 2 := by
    rw [henergy, hpairA, hpairB]
    unfold permIntVariance
    have hmne : (m : ℝ) ≠ 0 := hmRpos.ne'
    have hm1ne : (m : ℝ) - 1 ≠ 0 := by
      have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    field_simp [hmne, hm1ne]
    ring
  have hcoef : (2 : ℝ) ≤ 4 * ((m : ℝ) - 1) / (m : ℝ) := by
    rw [le_div_iff₀ hmRpos]
    have hmR4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [hmR4]
  have hvar_nonneg := permIntVariance_nonneg hm a b
  have hsq_nonneg : 0 ≤ θ ^ 2 := sq_nonneg θ
  calc
    2 * permIntVariance a b * θ ^ 2
        = (2 : ℝ) * (permIntVariance a b * θ ^ 2) := by ring
    _ ≤ (4 * ((m : ℝ) - 1) / (m : ℝ)) * (permIntVariance a b * θ ^ 2) := by
          apply mul_le_mul_of_nonneg_right hcoef
          exact mul_nonneg hvar_nonneg hsq_nonneg
    _ = roosEnergy a b θ := by rw [henergy2]; ring

private lemma norm_permIntCharFun_le_intermediate {m : ℕ} (hm : 4 ≤ m)
    (C3 : ℝ) (hC3 : 1 ≤ C3) (a b : Fin m → ℤ)
    (ha_range : ∀ i, 0 ≤ a i ∧ (a i : ℝ) ≤ C3 * (m : ℝ))
    (hb_range : ∀ k, 0 ≤ b k ∧ (b k : ℝ) ≤ C3 * (m : ℝ))
    {θ : ℝ} (hθ : |θ| ≤ 1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2)) :
    ‖permIntCharFun a b θ‖ ≤ Real.exp (-(2 * roosConst) * permIntVariance a b * θ ^ 2) := by
  have hroos := roos_char_bound hm a b θ
  have hge := roosEnergy_ge_of_abs_le_quarter hm C3 hC3 a b ha_range hb_range hθ
  have hcpos := roosConst_pos
  calc
    ‖permIntCharFun a b θ‖ ≤ Real.exp (-roosConst * roosEnergy a b θ) := hroos
    _ ≤ Real.exp (-(2 * roosConst) * permIntVariance a b * θ ^ 2) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hge, hcpos]

private lemma norm_permIntCharFun_le_minor {m : ℕ} (hm : 4 ≤ m)
    (a b : Fin m → ℤ) {θ : ℝ}
    (hminor : (5 / roosConst) * Real.log (m : ℝ) < roosEnergy a b θ) :
    ‖permIntCharFun a b θ‖ ≤ (m : ℝ) ^ (-(5 : ℝ)) := by
  have hmpos : 0 < m := by omega
  have hmRpos : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hroos := roos_char_bound hm a b θ
  have hcpos := roosConst_pos
  have hmul : 5 * Real.log (m : ℝ) < roosConst * roosEnergy a b θ := by
    have h := mul_lt_mul_of_pos_left hminor hcpos
    have hsimp : roosConst * (5 / roosConst * Real.log (m : ℝ)) = 5 * Real.log (m : ℝ) := by
      field_simp [hcpos.ne']
    rwa [hsimp] at h
  calc
    ‖permIntCharFun a b θ‖ ≤ Real.exp (-roosConst * roosEnergy a b θ) := hroos
    _ ≤ Real.exp (-(5 * Real.log (m : ℝ))) := by
          apply Real.exp_le_exp.mpr
          linarith
    _ = (m : ℝ) ^ (-(5 : ℝ)) := by
          rw [show -(5 * Real.log (m : ℝ)) =
              Real.log (m : ℝ) * (-(5 : ℝ)) by ring]
          rw [Real.rpow_def_of_pos hmRpos (-(5 : ℝ))]

private lemma continuous_permIntCharFun {m : ℕ} (a b : Fin m → ℤ) :
    Continuous (fun θ : ℝ => permIntCharFun a b θ) := by
  classical
  unfold permIntCharFun
  have hsum : Continuous (fun θ : ℝ =>
      ∑ τ : Equiv.Perm (Fin m),
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
          ((permIntSum a b τ : ℤ) : ℂ))) := by
    apply continuous_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin m)))
    intro τ _
    apply Complex.continuous_exp.comp
    have hlin : Continuous (fun θ : ℝ =>
        (2 * (Real.pi : ℂ) * Complex.I * ((permIntSum a b τ : ℤ) : ℂ)) * (θ : ℂ)) :=
      continuous_const.mul Complex.continuous_ofReal
    convert hlin using 1
    ext θ
    ring
  exact continuous_const.mul hsum

private lemma abs_sub_permIntMean_le {m : ℕ} (hm : 1 ≤ m) (C3 : ℝ)
    (a : Fin m → ℤ) (ha_range : ∀ i, 0 ≤ a i ∧ (a i : ℝ) ≤ C3 * (m : ℝ))
    (i : Fin m) :
    |(a i : ℝ) - permIntMean a| ≤ C3 * (m : ℝ) := by
  have hmpos : 0 < m := by omega
  have hmRpos : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hC3m_nonneg : 0 ≤ C3 * (m : ℝ) :=
    le_trans (show (0 : ℝ) ≤ (a i : ℝ) by exact_mod_cast (ha_range i).1)
      (ha_range i).2
  have hμA0 : 0 ≤ permIntMean a := by
    unfold permIntMean
    exact mul_nonneg (inv_nonneg.mpr hmRpos.le)
      (Finset.sum_nonneg fun j _ =>
        (show (0 : ℝ) ≤ (a j : ℝ) by exact_mod_cast (ha_range j).1))
  have hμA_le : permIntMean a ≤ C3 * (m : ℝ) := by
    unfold permIntMean
    have hsum_le : (∑ j : Fin m, (a j : ℝ)) ≤ (m : ℝ) * (C3 * (m : ℝ)) := by
      calc
        (∑ j : Fin m, (a j : ℝ)) ≤ ∑ _j : Fin m, (C3 * (m : ℝ)) :=
          Finset.sum_le_sum fun j _ => (ha_range j).2
        _ = (m : ℝ) * (C3 * (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      (m : ℝ)⁻¹ * (∑ j : Fin m, (a j : ℝ))
          ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (C3 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hmRpos.le)
      _ = C3 * (m : ℝ) := by field_simp [hmRpos.ne']
  have hai := ha_range i
  have hai0 : (0 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast hai.1
  rw [abs_le]
  constructor <;> linarith [hai0, hai.2, hμA0, hμA_le]

private lemma inv_sqrt_variance_le {m : ℕ} (hm : 4 ≤ m)
    (a b : Fin m → ℤ) (ha : Function.Injective a) (hb : Function.Injective b) :
    1 / Real.sqrt (permIntVariance a b) ≤ 12 * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
  have hmpos : 0 < m := by omega
  have hmRpos : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hσ2ge := (permInt_variance_lower hm a b ha hb).2.2
  have hσ2pos := permIntVariance_pos hm a b ha hb
  have hsqrt_pos : 0 < Real.sqrt (permIntVariance a b) := Real.sqrt_pos.mpr hσ2pos
  have hy_pos : 0 < 12 * (m : ℝ) ^ (-(5 : ℝ) / 2) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hmRpos _)
  refine le_of_sq_le_sq ?_ (le_of_lt hy_pos)
  have hleft : (1 / Real.sqrt (permIntVariance a b)) ^ 2 =
      1 / permIntVariance a b := by
    rw [div_pow, one_pow, Real.sq_sqrt hσ2pos.le]
  have hpow2 : ((m : ℝ) ^ (-(5 : ℝ) / 2)) ^ 2 = (m : ℝ) ^ (-(5 : ℝ)) := by
    rw [sq, ← Real.rpow_add hmRpos]
    congr 1
    norm_num
  have hrpow_inv : (m : ℝ) ^ (-(5 : ℝ)) = ((m : ℝ) ^ 5)⁻¹ := by
    rw [show (-(5 : ℝ)) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hmRpos.le, Real.rpow_natCast]
  have hright : (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) ^ 2 = 144 * ((m : ℝ) ^ 5)⁻¹ := by
    rw [mul_pow, hpow2, hrpow_inv]
    norm_num
  rw [hleft, hright]
  have hm5pos : (0 : ℝ) < (m : ℝ) ^ 5 / 144 :=
    div_pos (pow_pos hmRpos 5) (by norm_num)
  have hinv := one_div_le_one_div_of_le hm5pos hσ2ge
  have hEq : 1 / ((m : ℝ) ^ 5 / 144) = 144 * ((m : ℝ) ^ 5)⁻¹ := by
    have hm5ne : ((m : ℝ) ^ 5) ≠ 0 := pow_ne_zero 5 hmRpos.ne'
    field_simp [hm5ne]
  rwa [hEq] at hinv

private lemma abs_permCenteredMatrix_le {m : ℕ} (hm : 4 ≤ m)
    (C3 : ℝ) (hC3 : 1 ≤ C3) (a b : Fin m → ℤ)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (ha_range : ∀ i, 0 ≤ a i ∧ (a i : ℝ) ≤ C3 * (m : ℝ))
    (hb_range : ∀ k, 0 ≤ b k ∧ (b k : ℝ) ≤ C3 * (m : ℝ)) :
    ∀ i j : Fin m,
      |permCenteredMatrix a b i j| ≤ 12 * C3 ^ 2 * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
  intro i j
  have hmpos : 0 < m := by omega
  have hmRpos : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hC3pos : 0 < C3 := lt_of_lt_of_le zero_lt_one hC3
  have hAi := abs_sub_permIntMean_le (by omega : 1 ≤ m) C3 a ha_range i
  have hBj := abs_sub_permIntMean_le (by omega : 1 ≤ m) C3 b hb_range j
  have hs_pos : 0 < Real.sqrt (permIntVariance a b) :=
    Real.sqrt_pos.mpr (permIntVariance_pos hm a b ha hb)
  have hinvσ := inv_sqrt_variance_le hm a b ha hb
  have hC3m_nonneg : 0 ≤ C3 * (m : ℝ) := mul_nonneg hC3pos.le hmRpos.le
  have hm2_pow : (m : ℝ) ^ 2 * (m : ℝ) ^ (-(5 : ℝ) / 2) =
      (m : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [show (m : ℝ) ^ 2 = (m : ℝ) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
    rw [← Real.rpow_add hmRpos]
    congr 1
    norm_num
  unfold permCenteredMatrix
  rw [abs_div, abs_mul, abs_of_pos hs_pos]
  calc
    |(a i : ℝ) - permIntMean a| * |(b j : ℝ) - permIntMean b| /
          Real.sqrt (permIntVariance a b)
        ≤ (C3 * (m : ℝ)) * (C3 * (m : ℝ)) / Real.sqrt (permIntVariance a b) := by
          apply div_le_div_of_nonneg_right ?_ hs_pos.le
          exact mul_le_mul hAi hBj (abs_nonneg _) hC3m_nonneg
    _ = ((C3 * (m : ℝ)) * (C3 * (m : ℝ))) *
          (1 / Real.sqrt (permIntVariance a b)) := by ring
    _ ≤ ((C3 * (m : ℝ)) * (C3 * (m : ℝ))) *
          (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) := by
          apply mul_le_mul_of_nonneg_left hinvσ
          exact mul_nonneg hC3m_nonneg hC3m_nonneg
    _ = 12 * C3 ^ 2 * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [show (C3 * (m : ℝ)) * (C3 * (m : ℝ)) *
              (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) =
              12 * C3 ^ 2 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (-(5 : ℝ) / 2)) by ring]
          rw [hm2_pow]

private lemma exists_rpow_neg_le (ε : ℝ) (hε : 0 < ε) (r : ℝ) (hr : 0 < r) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (m : ℝ) ^ (-r) ≤ ε := by
  let K : ℝ := max 1 ((1 / ε) ^ (1 / r))
  have hden : 0 < 1 / ε := div_pos zero_lt_one hε
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKge : (1 / ε) ^ (1 / r) ≤ K := le_max_right _ _
  have hKge1 : 1 ≤ K := le_max_left _ _
  obtain ⟨M, hM⟩ := exists_nat_gt K
  refine ⟨max M 1, ?_⟩
  intro m hm
  have hm1 : 1 ≤ m := le_trans (le_max_right M 1) hm
  have hmM : M ≤ m := le_trans (le_max_left M 1) hm
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm1
  have hMc : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmM
  have hmK : K < (m : ℝ) := lt_of_lt_of_le hM hMc
  have hm_ge_root : (1 / ε) ^ (1 / r) ≤ (m : ℝ) :=
    le_of_lt (lt_of_le_of_lt hKge hmK)
  have hpow : (1 / ε) ≤ (m : ℝ) ^ r := by
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hden.le _) hm_ge_root hr.le
    have hleft : ((1 / ε) ^ (1 / r)) ^ r = 1 / ε := by
      rw [← Real.rpow_mul hden.le]
      have hexp : (1 / r) * r = (1 : ℝ) := by field_simp [hr.ne']
      rw [hexp, Real.rpow_one]
    rw [hleft] at hrpow
    exact hrpow
  rw [Real.rpow_neg hmpos.le r]
  rw [inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hmpos r)]
  calc
    (1 : ℝ) = (1 / ε) * ε := by field_simp [hε.ne']
    _ ≤ (m : ℝ) ^ r * ε := mul_le_mul_of_nonneg_right hpow hε.le

private lemma exists_log_sq_mul_rpow_neg_le (ε : ℝ) (hε : 0 < ε)
    (r : ℝ) (hr : 0 < r) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (-r) ≤ ε := by
  let K : ℝ := max 1 (16 / (r ^ 2 * ε))
  have hdenpos : 0 < r ^ 2 * ε := mul_pos (pow_pos hr 2) hε
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKge : 16 / (r ^ 2 * ε) ≤ K := le_max_right _ _
  obtain ⟨M, hM⟩ := exists_nat_gt (K ^ (2 / r))
  refine ⟨max M 1, ?_⟩
  intro m hm
  have hm1 : 1 ≤ m := le_trans (le_max_right M 1) hm
  have hmM : M ≤ m := le_trans (le_max_left M 1) hm
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm1
  have hMc : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmM
  have hpow_gt : K ^ (2 / r) < (m : ℝ) := lt_of_lt_of_le hM hMc
  have hKpow : (K ^ (2 / r)) ^ (r / 2) = K := by
    rw [← Real.rpow_mul hKpos.le]
    have hexp : (2 / r) * (r / 2) = (1 : ℝ) := by field_simp [hr.ne']
    rw [hexp, Real.rpow_one]
  have hmr_ge : K ≤ (m : ℝ) ^ (r / 2) := by
    calc
      K = (K ^ (2 / r)) ^ (r / 2) := hKpow.symm
      _ ≤ (m : ℝ) ^ (r / 2) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hKpos.le _) (le_of_lt hpow_gt)
              (by linarith [hr])
  have hlog := Real.log_natCast_le_rpow_div m (show (0 : ℝ) < r / 4 by linarith [hr])
  have hlog_bound : Real.log (m : ℝ) ≤ (4 / r) * (m : ℝ) ^ (r / 4) := by
    have hdiv : (m : ℝ) ^ (r / 4) / (r / 4) =
        (4 / r) * (m : ℝ) ^ (r / 4) := by
      field_simp [hr.ne']
    rwa [hdiv] at hlog
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hm1)
  have hcoef_nonneg : 0 ≤ (4 / r) * (m : ℝ) ^ (r / 4) :=
    mul_nonneg (div_nonneg (by norm_num) hr.le) (Real.rpow_nonneg hmpos.le _)
  have hsq_le : (Real.log (m : ℝ)) ^ 2 ≤ (4 / r) ^ 2 * (m : ℝ) ^ (r / 2) := by
    have hmul := mul_le_mul hlog_bound hlog_bound hlog_nonneg hcoef_nonneg
    have hpow : ((m : ℝ) ^ (r / 4)) ^ 2 = (m : ℝ) ^ (r / 2) := by
      rw [sq, ← Real.rpow_add hmpos]
      congr 1
      ring
    calc
      (Real.log (m : ℝ)) ^ 2 = (Real.log (m : ℝ)) * (Real.log (m : ℝ)) := by ring
      _ ≤ ((4 / r) * (m : ℝ) ^ (r / 4)) *
            ((4 / r) * (m : ℝ) ^ (r / 4)) := hmul
      _ = ((4 / r) ^ 2) * (((m : ℝ) ^ (r / 4)) ^ 2) := by ring
      _ = (4 / r) ^ 2 * (m : ℝ) ^ (r / 2) := by rw [hpow]
  have hmain : (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (-r) ≤
      (4 / r) ^ 2 * (m : ℝ) ^ (-(r / 2)) := by
    have hmul := mul_le_mul_of_nonneg_right hsq_le (Real.rpow_nonneg hmpos.le (-r))
    have hprod : (m : ℝ) ^ (r / 2) * (m : ℝ) ^ (-r) = (m : ℝ) ^ (-(r / 2)) := by
      rw [← Real.rpow_add hmpos]
      congr 1
      ring
    calc
      (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (-r)
          ≤ ((4 / r) ^ 2 * (m : ℝ) ^ (r / 2)) * (m : ℝ) ^ (-r) := hmul
      _ = (4 / r) ^ 2 * ((m : ℝ) ^ (r / 2) * (m : ℝ) ^ (-r)) := by ring
      _ = (4 / r) ^ 2 * (m : ℝ) ^ (-(r / 2)) := by rw [hprod]
  have hinv : (m : ℝ) ^ (-(r / 2)) ≤ ε / (4 / r) ^ 2 := by
    have hden_pos : 0 < 16 / (r ^ 2 * ε) := div_pos (by norm_num) hdenpos
    have hinvK : K⁻¹ ≤ (16 / (r ^ 2 * ε))⁻¹ := inv_anti₀ hden_pos hKge
    have hstep1 : (m : ℝ) ^ (-(r / 2)) ≤ K⁻¹ := by
      rw [Real.rpow_neg hmpos.le (r / 2)]
      exact inv_anti₀ hKpos hmr_ge
    calc
      (m : ℝ) ^ (-(r / 2)) ≤ K⁻¹ := hstep1
      _ ≤ (16 / (r ^ 2 * ε))⁻¹ := hinvK
      _ = ε / (4 / r) ^ 2 := by
            field_simp [hr.ne', hε.ne']
            ring
  calc
    (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (-r)
        ≤ (4 / r) ^ 2 * (m : ℝ) ^ (-(r / 2)) := hmain
    _ ≤ (4 / r) ^ 2 * (ε / (4 / r) ^ 2) := by
          apply mul_le_mul_of_nonneg_left hinv
          exact sq_nonneg _
    _ = ε := by
          have h4r_ne : (4 / r) ≠ 0 := by
            exact div_ne_zero (by norm_num) hr.ne'
          field_simp [h4r_ne]

private lemma exists_log_mul_rpow_neg_le (ε : ℝ) (hε : 0 < ε)
    (r : ℝ) (hr : 0 < r) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      Real.log (m : ℝ) * (m : ℝ) ^ (-r) ≤ ε := by
  obtain ⟨M1, h1⟩ := exists_rpow_neg_le (ε / 2) (by linarith [hε]) r hr
  obtain ⟨M2, h2⟩ := exists_log_sq_mul_rpow_neg_le (ε / 2) (by linarith [hε]) r hr
  refine ⟨max M1 M2, ?_⟩
  intro m hm
  have hM1 : M1 ≤ m := le_trans (le_max_left M1 M2) hm
  have hM2 : M2 ≤ m := le_trans (le_max_right M1 M2) hm
  have hb1 := h1 m hM1
  have hb2 := h2 m hM2
  have hmpos : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hp : 0 ≤ (m : ℝ) ^ (-r) := Real.rpow_nonneg hmpos _
  have hlog_le : Real.log (m : ℝ) ≤ 1 + (Real.log (m : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (Real.log (m : ℝ) - 1 / 2)]
  have hmul := mul_le_mul_of_nonneg_right hlog_le hp
  calc
    Real.log (m : ℝ) * (m : ℝ) ^ (-r)
        ≤ (1 + (Real.log (m : ℝ)) ^ 2) * (m : ℝ) ^ (-r) := hmul
    _ = (m : ℝ) ^ (-r) + (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (-r) := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hb1 hb2
    _ = ε := by ring

private lemma exists_log_expr_mul_rpow_neg_le (ε : ℝ) (hε : 0 < ε)
    (r : ℝ) (hr : 0 < r) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      (1 + (Real.log (m : ℝ)) ^ 2) * (m : ℝ) ^ (-r) ≤ ε := by
  obtain ⟨M1, h1⟩ := exists_rpow_neg_le (ε / 2) (by linarith [hε]) r hr
  obtain ⟨M2, h2⟩ := exists_log_sq_mul_rpow_neg_le (ε / 2) (by linarith [hε]) r hr
  refine ⟨max M1 M2, ?_⟩
  intro m hm
  have hM1 : M1 ≤ m := le_trans (le_max_left M1 M2) hm
  have hM2 : M2 ≤ m := le_trans (le_max_right M1 M2) hm
  have hb1 := h1 m hM1
  have hb2 := h2 m hM2
  calc
    (1 + (Real.log (m : ℝ)) ^ 2) * (m : ℝ) ^ (-r)
        = (m : ℝ) ^ (-r) + (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (-r) := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hb1 hb2
    _ = ε := by ring

private lemma exp_neg_log_sq_le_inv {m : ℕ} (hm : 1 ≤ m)
    (hT : 1 ≤ Real.log (m : ℝ)) :
    Real.exp (-((Real.log (m : ℝ)) ^ 2)) ≤ (m : ℝ)⁻¹ := by
  have hmRpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hTpos : 0 < Real.log (m : ℝ) := by linarith
  have hle : -((Real.log (m : ℝ)) ^ 2) ≤ -(Real.log (m : ℝ)) := by
    have hsq : Real.log (m : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 := by
      calc
        Real.log (m : ℝ) = Real.log (m : ℝ) * 1 := by ring
        _ ≤ Real.log (m : ℝ) * Real.log (m : ℝ) :=
            mul_le_mul_of_nonneg_left hT hTpos.le
        _ = (Real.log (m : ℝ)) ^ 2 := by ring
    linarith
  calc
    Real.exp (-((Real.log (m : ℝ)) ^ 2))
        ≤ Real.exp (-(Real.log (m : ℝ))) := Real.exp_le_exp.mpr hle
    _ = (m : ℝ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log hmRpos]

private lemma intervalIntegral_norm_le_of_ae {a b C : ℝ} (hab : a ≤ b)
    {f : ℝ → ℂ} (hf : Continuous f) (_hC : 0 ≤ C)
    (h : ∀ᵐ x ∂volume.restrict (Set.Icc a b), ‖f x‖ ≤ C) :
    (∫ x in a..b, ‖f x‖) ≤ C * (b - a) := by
  have hfi : IntervalIntegrable (fun x : ℝ => ‖f x‖) volume a b :=
    (hf.norm).intervalIntegrable a b
  have hgi : IntervalIntegrable (fun _ : ℝ => C) volume a b :=
    continuous_const.intervalIntegrable a b
  have hmono : (∫ x in a..b, ‖f x‖) ≤ ∫ _x in a..b, C := by
    exact intervalIntegral.integral_mono_ae_restrict hab hfi hgi h
  rw [intervalIntegral.integral_const] at hmono
  simpa [smul_eq_mul, mul_comm] using hmono

private lemma intervalIntegral_norm_le_const_of_forall {a b C : ℝ} (hab : a ≤ b)
    {f : ℝ → ℂ} (hf : Continuous f) (_hC : 0 ≤ C)
    (h : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ C) :
    (∫ x in a..b, ‖f x‖) ≤ C * (b - a) := by
  have hfi : IntervalIntegrable (fun x : ℝ => ‖f x‖) volume a b :=
    (hf.norm).intervalIntegrable a b
  have hgi : IntervalIntegrable (fun _ : ℝ => C) volume a b :=
    continuous_const.intervalIntegrable a b
  have hmono : (∫ x in a..b, ‖f x‖) ≤ ∫ _x in a..b, C :=
    intervalIntegral.integral_mono_on hab hfi hgi h
  rw [intervalIntegral.integral_const] at hmono
  simpa [smul_eq_mul, mul_comm] using hmono

theorem lemma_C4_upper_from_minor
    (C3 : ℝ) (hC3 : 1 ≤ C3) (ε : ℝ) (hε : 0 < ε) :
    ∃ M0 : ℕ, 100 ≤ M0 ∧
      ∀ (m : ℕ), M0 ≤ m →
        ∀ (a b : Fin m → ℤ),
          Function.Injective a → Function.Injective b →
          (∀ i, 0 ≤ a i ∧ (a i : ℝ) ≤ C3 * (m : ℝ)) →
          (∀ k, 0 ≤ b k ∧ (b k : ℝ) ≤ C3 * (m : ℝ)) →
          (∀ θ : ℝ, 1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2) < |θ| → |θ| ≤ 1 / 2 →
            (5 / roosConst) * Real.log (m : ℝ) < roosEnergy a b θ) →
          ∀ x : ℤ,
            permIntAtomProb a b x ≤
              (12 / Real.sqrt (2 * Real.pi) + ε) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
  classical
  have hC3pos : 0 < C3 := lt_of_lt_of_le zero_lt_one hC3
  have hC3sq : 1 ≤ C3 ^ 2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hC3 2
  let cδ : ℝ := 5412 * C3 ^ 2
  have hcδ_pos : 0 < cδ := mul_pos (by norm_num) (pow_pos hC3pos 2)
  let Kcent : ℝ := 96 * (Real.pi + 1) * cδ ^ ((2 : ℝ) / 3)
  have hKcent_pos : 0 < Kcent := by
    dsimp [Kcent]
    apply mul_pos
    · apply mul_pos (by norm_num)
      linarith [Real.pi_pos]
    · exact Real.rpow_pos_of_pos hcδ_pos _
  obtain ⟨M_split, hM_split⟩ :=
    exists_log_mul_rpow_neg_le (1 / (48 * C3 ^ 2)) (by
      apply div_pos zero_lt_one
      exact mul_pos (by norm_num) (pow_pos hC3pos 2)) (1 / 2) (by norm_num)
  have hnum_inter_pos : 0 < 2 * C3 ^ 2 * ε :=
    mul_pos (mul_pos (by norm_num) (pow_pos hC3pos 2)) hε
  obtain ⟨M_inter, hM_inter⟩ :=
    exists_rpow_neg_le (2 * C3 ^ 2 * ε / 3)
      (div_pos hnum_inter_pos (by norm_num)) (1 / 2) (by norm_num)
  obtain ⟨M_minor, hM_minor⟩ :=
    exists_rpow_neg_le (ε / 3) (div_pos hε (by norm_num)) (5 / 2) (by norm_num)
  obtain ⟨M_cent, hM_cent⟩ :=
    exists_log_expr_mul_rpow_neg_le (ε / (3 * Kcent))
      (div_pos hε (mul_pos (by norm_num) hKcent_pos)) (1 / 3) (by norm_num)
  have hM_roos_ex : ∃ M_roos : ℕ, ∀ m : ℕ, M_roos ≤ m → 1 / (2 * roosConst) ≤ Real.log (m : ℝ) := by
    refine ⟨Nat.ceil (Real.exp (1 / (2 * roosConst))) + 1, fun m hm => ?_⟩
    have hexp_pos : 0 < Real.exp (1 / (2 * roosConst)) := Real.exp_pos _
    have hle : Real.exp (1 / (2 * roosConst)) ≤ (m : ℝ) := by
      have h1 : Real.exp (1 / (2 * roosConst)) ≤ (Nat.ceil (Real.exp (1 / (2 * roosConst))) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp (1 / (2 * roosConst))) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (show Nat.ceil (Real.exp (1 / (2 * roosConst))) ≤ m by omega)
      exact h1.trans h2
    calc 1 / (2 * roosConst) = Real.log (Real.exp (1 / (2 * roosConst))) := (Real.log_exp _).symm
      _ ≤ Real.log (m : ℝ) := Real.log_le_log hexp_pos hle
  obtain ⟨M_roos, hM_roos⟩ := hM_roos_ex
  let M0 : ℕ := 100 + M_split + M_inter + M_minor + M_cent + M_roos
  refine ⟨M0, by dsimp [M0]; omega, ?_⟩
  intro m hmM a b ha hb ha_range hb_range hminor x
  have hm100 : 100 ≤ m := by dsimp [M0] at hmM; omega
  have hm4 : 4 ≤ m := by omega
  have hmpos : 0 < m := by omega
  have hmRpos : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hM_split_le : M_split ≤ m := by dsimp [M0] at hmM; omega
  have hM_inter_le : M_inter ≤ m := by dsimp [M0] at hmM; omega
  have hM_minor_le : M_minor ≤ m := by dsimp [M0] at hmM; omega
  have hM_cent_le : M_cent ≤ m := by dsimp [M0] at hmM; omega
  have hM_roos_le : M_roos ≤ m := by dsimp [M0] at hmM; omega
  let T : ℝ := Real.log (m : ℝ)
  have hTpos : 0 < T := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hTnonneg : 0 ≤ T := hTpos.le
  have hT_ge1 : 1 ≤ T := by
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
    have hexp : Real.exp 1 < (m : ℝ) := lt_of_lt_of_le Real.exp_one_lt_three hm3
    have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
    rw [Real.log_exp] at hlog
    simpa [T] using hlog.le
  let σ : ℝ := Real.sqrt (permIntVariance a b)
  have hσ2pos : 0 < permIntVariance a b := permIntVariance_pos hm4 a b ha hb
  have hσpos : 0 < σ := Real.sqrt_pos.mpr hσ2pos
  have hinvσ : 1 / σ ≤ 12 * (m : ℝ) ^ (-(5 : ℝ) / 2) :=
    inv_sqrt_variance_le hm4 a b ha hb
  let aa : ℝ := T / σ
  let bb : ℝ := 1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2)
  have hlog_mid : T * (m : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 / (48 * C3 ^ 2) := by
    have h := hM_split m hM_split_le
    have h' := h
    rw [show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring] at h'
    simpa [T] using h'
  have hpow_mid : (m : ℝ) ^ (-(5 : ℝ) / 2) =
      (m : ℝ) ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-(2 : ℝ)) := by
    rw [show (-(5 : ℝ) / 2) = (-(1 : ℝ) / 2) + (-(2 : ℝ)) by norm_num]
    exact Real.rpow_add hmRpos (-(1 : ℝ) / 2) (-(2 : ℝ))
  have haa_le_bb : aa ≤ bb := by
    calc
      aa = T * (1 / σ) := by dsimp [aa]; ring
      _ ≤ T * (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) := by
            apply mul_le_mul_of_nonneg_left hinvσ hTnonneg
      _ = 12 * (T * (m : ℝ) ^ (-(1 : ℝ) / 2)) * (m : ℝ) ^ (-(2 : ℝ)) := by
            rw [hpow_mid]
            ring
      _ ≤ 12 * (1 / (48 * C3 ^ 2)) * (m : ℝ) ^ (-(2 : ℝ)) := by
            apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hmRpos.le _)
            exact mul_le_mul_of_nonneg_left hlog_mid (by norm_num)
      _ = bb := by
            dsimp [bb]
            have hm2r : (m : ℝ) ^ (-(2 : ℝ)) = ((m : ℝ) ^ 2)⁻¹ := by
              rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
                Real.rpow_neg hmRpos.le, Real.rpow_natCast]
            rw [hm2r]
            have hm2ne : ((m : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hmRpos.ne'
            have hC3ne : C3 ≠ 0 := hC3pos.ne'
            field_simp [hm2ne, hC3ne]
            ring
  have haa_pos : 0 < aa := div_pos hTpos hσpos
  have hbb_pos : 0 < bb := by
    dsimp [bb]
    apply one_div_pos.mpr
    exact mul_pos (mul_pos (by norm_num) (pow_pos hC3pos 2)) (pow_pos hmRpos 2)
  have hbb_le_half : bb ≤ 1 / 2 := by
    dsimp [bb]
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hm1 2
    have hprod : (1 : ℝ) ≤ C3 ^ 2 * (m : ℝ) ^ 2 := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ C3 ^ 2 * (m : ℝ) ^ 2 :=
              mul_le_mul hC3sq hm2 zero_le_one (le_trans zero_le_one hC3sq)
    nlinarith [hprod]
  let c : Fin m → Fin m → ℝ := permCenteredMatrix a b
  have hex := permInt_exact_variance hm4 a b ha hb
  have hrow := hex.1
  have hcol := hex.2.1
  have hnorm := hex.2.2.1
  have hvar := hex.2.2.2.2
  have hc_bound : ∀ i j : Fin m, |c i j| ≤ 12 * C3 ^ 2 * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
    intro i j
    exact abs_permCenteredMatrix_le hm4 C3 hC3 a b ha hb ha_range hb_range i j
  have hM0bound_nonneg : 0 ≤ 12 * C3 ^ 2 * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C3))
      (Real.rpow_nonneg hmRpos.le _)
  have hcdf_raw := chen_fang_berry_esseen (by omega : 2 ≤ m) c
    (12 * C3 ^ 2 * (m : ℝ) ^ (-(1 : ℝ) / 2)) hM0bound_nonneg hrow hcol hnorm hc_bound
  let δ : ℝ := 5412 * C3 ^ 2 * (m : ℝ) ^ (-(1 : ℝ) / 2)
  have hδ_eq : δ = cδ * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
    dsimp [δ, cδ]
  have hδ_pos : 0 < δ := by
    rw [hδ_eq]
    exact mul_pos hcδ_pos (Real.rpow_pos_of_pos hmRpos _)
  have hcdf : ∀ z : ℝ, |permArrayCDF c z - stdNormalCDF z| ≤ δ := by
    intro z
    have h := hcdf_raw z
    have hEq : 451 * (12 * C3 ^ 2 * (m : ℝ) ^ (-(1 : ℝ) / 2)) = δ := by
      dsimp [δ]
      ring
    rwa [hEq] at h
  have hδ_pow : δ ^ ((2 : ℝ) / 3) =
      cδ ^ ((2 : ℝ) / 3) * (m : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [hδ_eq, Real.mul_rpow hcδ_pos.le (Real.rpow_nonneg hmRpos.le _)]
    congr 1
    rw [← Real.rpow_mul hmRpos.le]
    congr 1
    norm_num
  have haprox := charFun_approx_of_berry_esseen_rpow (c := c) hδ_pos hcdf hvar
  have hfactor_norm :
      ∀ θ : ℝ, ‖Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) *
        (((m : ℝ) * permIntMean a * permIntMean b : ℝ) : ℂ)))‖ = 1 := by
    intro θ
    have harg : -(2 * Real.pi * Complex.I * (θ : ℂ) *
        (((m : ℝ) * permIntMean a * permIntMean b : ℝ) : ℂ)) =
        Complex.I * ((-(2 * Real.pi * θ *
          ((m : ℝ) * permIntMean a * permIntMean b)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_I_mul_ofReal]
  have hchar_theta : ∀ θ : ℝ,
      ‖permIntCharFun a b θ‖ ≤
        Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2)) +
          (2 * |2 * Real.pi * σ * θ| + 4) * δ ^ ((2 : ℝ) / 3) := by
    intro θ
    have hrel := permCentered_charFun_eq hm4 a b ha hb θ
    have hn : ‖((Nat.factorial m : ℝ) : ℂ)⁻¹ *
          ∑ τ : Equiv.Perm (Fin m),
            Complex.exp (Complex.I * ((2 * Real.pi * σ * θ : ℝ) : ℂ) *
              (permArraySum (permCenteredMatrix a b) τ : ℂ))‖ =
        ‖permIntCharFun a b θ‖ := by
      have h := congrArg (fun z : ℂ => ‖z‖) hrel
      dsimp [σ] at h ⊢
      simpa only [norm_mul, hfactor_norm θ, one_mul] using h
    have happroxθ := haprox (2 * Real.pi * σ * θ)
    have hGauss_norm :
        ‖(Real.exp (-((2 * Real.pi * σ * θ) ^ 2) / 2) : ℂ)‖ =
          Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2)) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      congr 1
      ring
    rw [← hn]
    calc
      ‖((Nat.factorial m : ℝ) : ℂ)⁻¹ *
          ∑ τ : Equiv.Perm (Fin m),
            Complex.exp (Complex.I * ((2 * Real.pi * σ * θ : ℝ) : ℂ) *
              (permArraySum (permCenteredMatrix a b) τ : ℂ))‖
          = ‖(((Nat.factorial m : ℝ) : ℂ)⁻¹ *
                ∑ τ : Equiv.Perm (Fin m),
                  Complex.exp (Complex.I * ((2 * Real.pi * σ * θ : ℝ) : ℂ) *
                    (permArraySum (permCenteredMatrix a b) τ : ℂ)) -
                (Real.exp (-((2 * Real.pi * σ * θ) ^ 2) / 2) : ℂ)) +
                (Real.exp (-((2 * Real.pi * σ * θ) ^ 2) / 2) : ℂ)‖ := by
              congr 1
              ring
      _ ≤ ‖(((Nat.factorial m : ℝ) : ℂ)⁻¹ *
                ∑ τ : Equiv.Perm (Fin m),
                  Complex.exp (Complex.I * ((2 * Real.pi * σ * θ : ℝ) : ℂ) *
                    (permArraySum (permCenteredMatrix a b) τ : ℂ)) -
                (Real.exp (-((2 * Real.pi * σ * θ) ^ 2) / 2) : ℂ))‖ +
              ‖(Real.exp (-((2 * Real.pi * σ * θ) ^ 2) / 2) : ℂ)‖ :=
            norm_add_le _ _
      _ ≤ (2 * |2 * Real.pi * σ * θ| + 4) * δ ^ ((2 : ℝ) / 3) +
            Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2)) := by
            linarith [happroxθ, hGauss_norm]
      _ = Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2)) +
            (2 * |2 * Real.pi * σ * θ| + 4) * δ ^ ((2 : ℝ) / 3) := by ring
  have hδrpow_nonneg : 0 ≤ δ ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hδ_pos.le _
  have hpoint_central : ∀ θ ∈ Set.Icc (-aa) aa,
      ‖permIntCharFun a b θ‖ ≤
        Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2)) +
          (4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3) := by
    intro θ hθ
    have hθ_abs : |θ| ≤ aa := abs_le.mpr hθ
    have hσ_nonneg : 0 ≤ 2 * Real.pi * σ :=
      mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hσpos.le
    have ht_abs : |2 * Real.pi * σ * θ| ≤ 2 * Real.pi * T := by
      calc
        |2 * Real.pi * σ * θ| = |2 * Real.pi * σ| * |θ| := by rw [abs_mul]
        _ = (2 * Real.pi * σ) * |θ| := by rw [abs_of_nonneg hσ_nonneg]
        _ ≤ (2 * Real.pi * σ) * aa :=
              mul_le_mul_of_nonneg_left hθ_abs hσ_nonneg
        _ = 2 * Real.pi * T := by
              dsimp [aa]
              field_simp [hσpos.ne']
    have herr : (2 * |2 * Real.pi * σ * θ| + 4) * δ ^ ((2 : ℝ) / 3) ≤
        (4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3) := by
      apply mul_le_mul_of_nonneg_right ?_ hδrpow_nonneg
      linarith
    have hh := hchar_theta θ
    linarith
  have hcentral_main_le :
      (∫ θ in (-aa)..aa, Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2))) ≤
        1 / (Real.sqrt (2 * Real.pi) * σ) := by
    let f : ℝ → ℝ := fun θ => Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2))
    have hb_pos : 0 < 2 * Real.pi ^ 2 * σ ^ 2 := by
      apply mul_pos
      · apply mul_pos (by norm_num) (pow_pos Real.pi_pos 2)
      · exact pow_pos hσpos 2
    have hf_int : Integrable f volume := by
      have h := integrable_exp_neg_mul_sq (b := 2 * Real.pi ^ 2 * σ ^ 2) hb_pos
      refine h.congr (Eventually.of_forall fun x => ?_)
      dsimp [f]
      congr 1
      ring
    have hf_nonneg : 0 ≤ᵐ[volume] f :=
      Eventually.of_forall fun x => le_of_lt (Real.exp_pos _)
    have hle := setIntegral_le_integral (s := Set.Ioc (-aa) aa) hf_int hf_nonneg
    have hval : (∫ x : ℝ, f x) = 1 / (Real.sqrt (2 * Real.pi) * σ) := by
      have hEq : (∫ x : ℝ, Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2) * x ^ 2)) =
          ∫ x : ℝ, f x := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with x
        dsimp [f]
        congr 1
        ring
      rw [← hEq]
      exact integral_exp_gaussian_scaled hσpos
    rw [hval] at hle
    rwa [intervalIntegral.integral_of_le (by linarith : (-aa) ≤ aa)]
  have hcentral_int :
      (∫ θ in (-aa)..aa, ‖permIntCharFun a b θ‖) ≤
        1 / (Real.sqrt (2 * Real.pi) * σ) +
          (4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3) * (2 * aa) := by
    have hfint : IntervalIntegrable (fun θ : ℝ => ‖permIntCharFun a b θ‖)
        volume (-aa) aa :=
      (continuous_permIntCharFun a b).norm.intervalIntegrable (-aa) aa
    have hg1cont : Continuous (fun θ : ℝ =>
        Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2))) := by
      apply Real.continuous_exp.comp
      fun_prop
    have hg1int : IntervalIntegrable (fun θ : ℝ =>
        Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2))) volume (-aa) aa :=
      hg1cont.intervalIntegrable (-aa) aa
    have hg2int : IntervalIntegrable (fun _θ : ℝ =>
        (4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3)) volume (-aa) aa :=
      continuous_const.intervalIntegrable (-aa) aa
    have hgint : IntervalIntegrable (fun θ : ℝ =>
        Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2)) +
          (4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3)) volume (-aa) aa :=
      hg1int.add hg2int
    have hmono := intervalIntegral.integral_mono_on (by linarith : (-aa) ≤ aa)
      hfint hgint hpoint_central
    rw [intervalIntegral.integral_add hg1int hg2int] at hmono
    have hconst_int : (∫ _θ in (-aa)..aa,
        (4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3)) =
        (4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3) * (aa - (-aa)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hconst_int] at hmono
    have hdiff : aa - (-aa) = 2 * aa := by ring
    rw [hdiff] at hmono
    exact le_trans hmono (add_le_add_left hcentral_main_le _)
  have hcentral_error :
      (4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3) * (2 * aa) ≤
        (ε / 3) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
    have hce_eq : (4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3) * (2 * aa) =
        (8 * Real.pi * T ^ 2 + 8 * T) * δ ^ ((2 : ℝ) / 3) / σ := by
      dsimp [aa]
      field_simp [hσpos.ne']
      ring
    rw [hce_eq]
    have hTbound : 8 * Real.pi * T ^ 2 + 8 * T ≤
        8 * (Real.pi + 1) * (1 + T ^ 2) := by
      nlinarith [sq_nonneg (T - 1 / 2), Real.pi_pos]
    have hbase_nonneg : 0 ≤ δ ^ ((2 : ℝ) / 3) * (1 / σ) :=
      mul_nonneg hδrpow_nonneg (one_div_nonneg.mpr hσpos.le)
    have hstep1 : (8 * Real.pi * T ^ 2 + 8 * T) * δ ^ ((2 : ℝ) / 3) / σ ≤
        8 * (Real.pi + 1) * (1 + T ^ 2) * δ ^ ((2 : ℝ) / 3) * (1 / σ) := by
      have h := mul_le_mul_of_nonneg_right hTbound hbase_nonneg
      calc
        (8 * Real.pi * T ^ 2 + 8 * T) * δ ^ ((2 : ℝ) / 3) / σ
            = (8 * Real.pi * T ^ 2 + 8 * T) * (δ ^ ((2 : ℝ) / 3) * (1 / σ)) := by
                field_simp [hσpos.ne']
        _ ≤ (8 * (Real.pi + 1) * (1 + T ^ 2)) *
              (δ ^ ((2 : ℝ) / 3) * (1 / σ)) := h
        _ = 8 * (Real.pi + 1) * (1 + T ^ 2) * δ ^ ((2 : ℝ) / 3) * (1 / σ) := by ring
    have hstep1' : 8 * (Real.pi + 1) * (1 + T ^ 2) * δ ^ ((2 : ℝ) / 3) *
          (1 / σ) ≤ 8 * (Real.pi + 1) * (1 + T ^ 2) * δ ^ ((2 : ℝ) / 3) *
            (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) := by
      have hcoef_nonneg : 0 ≤ 8 * (Real.pi + 1) * (1 + T ^ 2) *
          δ ^ ((2 : ℝ) / 3) := by
        apply mul_nonneg
        · apply mul_nonneg
          · apply mul_nonneg (by norm_num)
            linarith [Real.pi_pos]
          · nlinarith [sq_nonneg T]
        · exact hδrpow_nonneg
      exact mul_le_mul_of_nonneg_left hinvσ hcoef_nonneg
    have hstep2 : 8 * (Real.pi + 1) * (1 + T ^ 2) * δ ^ ((2 : ℝ) / 3) *
          (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) =
        Kcent * ((1 + T ^ 2) * (m : ℝ) ^ (-(1 : ℝ) / 3)) *
          (m : ℝ) ^ (-(5 : ℝ) / 2) := by
      rw [hδ_pow]
      dsimp [Kcent]
      ring
    have hMcent_bound :
        (1 + T ^ 2) * (m : ℝ) ^ (-(1 : ℝ) / 3) ≤ ε / (3 * Kcent) := by
      have h := hM_cent m hM_cent_le
      have h' := h
      rw [show -(1 / 3 : ℝ) = -(1 : ℝ) / 3 by ring] at h'
      simpa [T] using h'
    have hm52_nonneg : 0 ≤ (m : ℝ) ^ (-(5 : ℝ) / 2) :=
      Real.rpow_nonneg hmRpos.le _
    calc
      (8 * Real.pi * T ^ 2 + 8 * T) * δ ^ ((2 : ℝ) / 3) / σ
          ≤ 8 * (Real.pi + 1) * (1 + T ^ 2) * δ ^ ((2 : ℝ) / 3) * (1 / σ) := hstep1
      _ ≤ 8 * (Real.pi + 1) * (1 + T ^ 2) * δ ^ ((2 : ℝ) / 3) *
            (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) := hstep1'
      _ = Kcent * ((1 + T ^ 2) * (m : ℝ) ^ (-(1 : ℝ) / 3)) *
            (m : ℝ) ^ (-(5 : ℝ) / 2) := hstep2
      _ ≤ Kcent * (ε / (3 * Kcent)) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_right ?_ hm52_nonneg
            exact mul_le_mul_of_nonneg_left hMcent_bound (le_of_lt hKcent_pos)
      _ = (ε / 3) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
            field_simp [ne_of_gt hKcent_pos]
  have hfactor_norm_exp_zero : ∀ θ : ℝ,
      ‖Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ)))‖ = 1 := by
    intro θ
    have harg : -(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ)) =
        Complex.I * ((-(2 * Real.pi * θ * (x : ℝ)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_I_mul_ofReal]
  have hphi_norm_cont : Continuous (fun θ : ℝ => ‖permIntCharFun a b θ‖) :=
    (continuous_permIntCharFun a b).norm
  have hcomplex_int : IntervalIntegrable (fun θ : ℝ =>
      Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))) *
        permIntCharFun a b θ) volume (-1 / 2) (1 / 2) := by
    apply Continuous.intervalIntegrable
    apply Continuous.mul
    · apply Complex.continuous_exp.comp
      have hlin : Continuous (fun θ : ℝ =>
          (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) * (θ : ℂ)) :=
        continuous_const.mul Complex.continuous_ofReal
      convert hlin using 1
      ext θ
      ring
    · exact continuous_permIntCharFun a b
  have hatom_bound : permIntAtomProb a b x ≤
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖permIntCharFun a b θ‖ := by
    rw [permIntAtomProb_eq_integral a b x]
    have hre : (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))) *
          permIntCharFun a b θ).re) =
        (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))) *
            permIntCharFun a b θ).re := by
      simpa [Complex.reCLM_apply] using
        (Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
          (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) hcomplex_int)
    rw [← hre]
    have hf_re_int : IntervalIntegrable (fun θ : ℝ =>
        (Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))) *
          permIntCharFun a b θ).re) volume (-1 / 2) (1 / 2) := by
      apply Continuous.intervalIntegrable
      apply Complex.continuous_re.comp
      apply Continuous.mul
      · apply Complex.continuous_exp.comp
        have hlin : Continuous (fun θ : ℝ =>
            (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) * (θ : ℂ)) :=
          continuous_const.mul Complex.continuous_ofReal
        convert hlin using 1
        ext θ
        ring
      · exact continuous_permIntCharFun a b
    have hnorm_int : IntervalIntegrable (fun θ : ℝ => ‖permIntCharFun a b θ‖)
        volume (-1 / 2) (1 / 2) := hphi_norm_cont.intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on
      (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) hf_re_int hnorm_int ?_
    · exact hmono
    · intro θ _
      calc
        (Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))) *
            permIntCharFun a b θ).re
            ≤ ‖Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))) *
                permIntCharFun a b θ‖ := Complex.re_le_norm _
        _ = ‖permIntCharFun a b θ‖ := by
              rw [norm_mul, hfactor_norm_exp_zero θ, one_mul]
  have harc_split :
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖permIntCharFun a b θ‖) =
        (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖permIntCharFun a b θ‖) +
          (∫ θ in (-bb)..(-aa), ‖permIntCharFun a b θ‖) +
          (∫ θ in (-aa)..aa, ‖permIntCharFun a b θ‖) +
          (∫ θ in aa..bb, ‖permIntCharFun a b θ‖) +
          (∫ θ in bb..(1 / 2 : ℝ), ‖permIntCharFun a b θ‖) := by
    have hint_all : ∀ p q : ℝ, IntervalIntegrable (fun θ : ℝ => ‖permIntCharFun a b θ‖)
        volume p q := fun p q => hphi_norm_cont.intervalIntegrable p q
    have hA := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-1 / 2) (-bb)) (hint_all (-bb) (1 / 2))
    have hB := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-bb) (-aa)) (hint_all (-aa) (1 / 2))
    have hC := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-aa) aa) (hint_all aa (1 / 2))
    have hD := intervalIntegral.integral_add_adjacent_intervals
      (hint_all aa bb) (hint_all bb (1 / 2))
    rw [← hA, ← hB, ← hC, ← hD]
    ring
  have hminor_left_ae : ∀ᵐ θ ∂volume.restrict (Set.Icc (-1 / 2 : ℝ) (-bb)),
      ‖permIntCharFun a b θ‖ ≤ (m : ℝ) ^ (-(5 : ℝ)) := by
    have hae_ne : ∀ᵐ θ : ℝ, θ ≠ -bb := by
      rw [MeasureTheory.ae_iff]
      have hset : {θ : ℝ | ¬ θ ≠ -bb} = {-bb} := by ext θ; simp
      rw [hset]
      exact Real.volume_singleton
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (s := Set.Icc (-1 / 2 : ℝ) (-bb)) hae_ne] with θ hmem hne
    have hθnonpos : θ ≤ 0 := by linarith [hmem.2, hbb_pos.le]
    have hθ_abs_gt : 1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2) < |θ| := by
      rw [abs_of_nonpos hθnonpos]
      have hlt : θ < -bb := lt_of_le_of_ne hmem.2 hne
      dsimp [bb] at hlt ⊢
      linarith
    have hθ_abs_le : |θ| ≤ 1 / 2 := by
      rw [abs_of_nonpos hθnonpos]
      linarith [hmem.1]
    exact norm_permIntCharFun_le_minor hm4 a b (hminor θ hθ_abs_gt hθ_abs_le)
  have hminor_right_ae : ∀ᵐ θ ∂volume.restrict (Set.Icc bb (1 / 2 : ℝ)),
      ‖permIntCharFun a b θ‖ ≤ (m : ℝ) ^ (-(5 : ℝ)) := by
    have hae_ne : ∀ᵐ θ : ℝ, θ ≠ bb := by
      rw [MeasureTheory.ae_iff]
      have hset : {θ : ℝ | ¬ θ ≠ bb} = {bb} := by ext θ; simp
      rw [hset]
      exact Real.volume_singleton
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (s := Set.Icc bb (1 / 2 : ℝ)) hae_ne] with θ hmem hne
    have hθnonneg : 0 ≤ θ := by linarith [hmem.1, hbb_pos.le]
    have hθ_abs_gt : 1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2) < |θ| := by
      rw [abs_of_nonneg hθnonneg]
      have hlt : bb < θ := lt_of_le_of_ne hmem.1 (Ne.symm hne)
      dsimp [bb] at hlt ⊢
      linarith
    have hθ_abs_le : |θ| ≤ 1 / 2 := by
      rw [abs_of_nonneg hθnonneg]
      linarith [hmem.2]
    exact norm_permIntCharFun_le_minor hm4 a b (hminor θ hθ_abs_gt hθ_abs_le)
  have hC5_nonneg : 0 ≤ (m : ℝ) ^ (-(5 : ℝ)) := Real.rpow_nonneg hmRpos.le _
  have hminor_left :
      (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖permIntCharFun a b θ‖) ≤
        (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) := by
    have hlen : (-1 / 2 : ℝ) ≤ -bb := by linarith
    have h := intervalIntegral_norm_le_of_ae hlen (continuous_permIntCharFun a b)
      hC5_nonneg hminor_left_ae
    calc
      (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖permIntCharFun a b θ‖)
          ≤ (m : ℝ) ^ (-(5 : ℝ)) * ((-bb) - (-1 / 2)) := h
      _ = (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) := by ring
  have hminor_right :
      (∫ θ in bb..(1 / 2 : ℝ), ‖permIntCharFun a b θ‖) ≤
        (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) := by
    have hlen : bb ≤ 1 / 2 := hbb_le_half
    have h := intervalIntegral_norm_le_of_ae hlen (continuous_permIntCharFun a b)
      hC5_nonneg hminor_right_ae
    exact h
  have hminor_total :
      (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖permIntCharFun a b θ‖) +
        (∫ θ in bb..(1 / 2 : ℝ), ‖permIntCharFun a b θ‖) ≤
        (m : ℝ) ^ (-(5 : ℝ)) := by
    have hsum_le : (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖permIntCharFun a b θ‖) +
        (∫ θ in bb..(1 / 2 : ℝ), ‖permIntCharFun a b θ‖) ≤
        (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) +
          (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) :=
      add_le_add hminor_left hminor_right
    have h1 : 2 * (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) ≤
        (m : ℝ) ^ (-(5 : ℝ)) := by
      have h2 : 2 * (1 / 2 - bb) ≤ 1 := by linarith [hbb_pos.le]
      calc
        2 * (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb)
            = (m : ℝ) ^ (-(5 : ℝ)) * (2 * (1 / 2 - bb)) := by ring
        _ ≤ (m : ℝ) ^ (-(5 : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left h2 hC5_nonneg
        _ = (m : ℝ) ^ (-(5 : ℝ)) := by ring
    calc
      (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖permIntCharFun a b θ‖) +
          (∫ θ in bb..(1 / 2 : ℝ), ‖permIntCharFun a b θ‖)
          ≤ (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) +
              (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) := hsum_le
      _ = 2 * (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) := by ring
      _ ≤ (m : ℝ) ^ (-(5 : ℝ)) := h1
  have hpow5_split : (m : ℝ) ^ (-(5 : ℝ)) =
      (m : ℝ) ^ (-(5 : ℝ) / 2) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
    rw [← Real.rpow_add hmRpos]
    congr 1
    norm_num
  have hminor_bound :
      (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖permIntCharFun a b θ‖) +
        (∫ θ in bb..(1 / 2 : ℝ), ‖permIntCharFun a b θ‖) ≤
        (ε / 3) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
    have hM := hM_minor m hM_minor_le
    have hM' : (m : ℝ) ^ (-(5 : ℝ) / 2) ≤ ε / 3 := by
      have h' := hM
      rw [show -(5 / 2 : ℝ) = -(5 : ℝ) / 2 by ring] at h'
      exact h'
    have hm52_nonneg : 0 ≤ (m : ℝ) ^ (-(5 : ℝ) / 2) :=
      Real.rpow_nonneg hmRpos.le _
    have h1 : (m : ℝ) ^ (-(5 : ℝ)) ≤
        (ε / 3) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
      rw [hpow5_split]
      exact mul_le_mul_of_nonneg_right hM' hm52_nonneg
    exact le_trans hminor_total h1
  have hinter_pt : ∀ θ : ℝ, |θ| ≤ bb → aa ≤ |θ| →
      ‖permIntCharFun a b θ‖ ≤ (m : ℝ)⁻¹ := by
    intro θ hθhigh hθlow
    have hint := norm_permIntCharFun_le_intermediate hm4 C3 hC3 a b ha_range hb_range
      (by simpa [bb] using hθhigh)
    have hθ_sq : T ^ 2 ≤ permIntVariance a b * θ ^ 2 := by
      have h1 : T ≤ σ * |θ| := by
        calc
          T = (T / σ) * σ := by field_simp [hσpos.ne']
          _ = aa * σ := by dsimp [aa]
          _ ≤ |θ| * σ := mul_le_mul_of_nonneg_right hθlow hσpos.le
          _ = σ * |θ| := by ring
      have h2 : T ^ 2 ≤ (σ * |θ|) ^ 2 := by
        nlinarith [h1, hTnonneg, mul_nonneg hσpos.le (abs_nonneg θ)]
      have h3 : (σ * |θ|) ^ 2 = permIntVariance a b * θ ^ 2 := by
        dsimp [σ]
        rw [mul_pow, sq_abs, Real.sq_sqrt hσ2pos.le]
      linarith
    have hexp_le : Real.exp (-(2 * roosConst) * permIntVariance a b * θ ^ 2) ≤ (m : ℝ)⁻¹ := by
      have hroos_T : 1 ≤ 2 * roosConst * T := by
        have h1 : 1 / (2 * roosConst) ≤ T := by simpa [T] using hM_roos m hM_roos_le
        have h2 : 0 < 2 * roosConst := mul_pos (by norm_num) roosConst_pos
        have h3 := mul_le_mul_of_nonneg_left h1 h2.le
        rwa [mul_one_div_cancel h2.ne'] at h3
      have hmono : -(2 * roosConst) * permIntVariance a b * θ ^ 2 ≤ -T := by
        have h1 : T ≤ 2 * roosConst * T ^ 2 := by nlinarith [hroos_T, hTnonneg]
        have h2 : 2 * roosConst * T ^ 2 ≤ 2 * roosConst * (permIntVariance a b * θ ^ 2) :=
          mul_le_mul_of_nonneg_left hθ_sq (by linarith [roosConst_pos])
        linarith
      calc
        Real.exp (-(2 * roosConst) * permIntVariance a b * θ ^ 2)
            ≤ Real.exp (-T) := Real.exp_le_exp.mpr hmono
        _ = (m : ℝ)⁻¹ := by
              dsimp [T]
              rw [Real.exp_neg, Real.exp_log hmRpos]
    exact le_trans hint hexp_le
  have hinter_left :
      (∫ θ in (-bb)..(-aa), ‖permIntCharFun a b θ‖) ≤
        (m : ℝ)⁻¹ * (bb - aa) := by
    have hle : (-bb : ℝ) ≤ -aa := by linarith
    have hpt : ∀ θ ∈ Set.Icc (-bb) (-aa), ‖permIntCharFun a b θ‖ ≤ (m : ℝ)⁻¹ := by
      intro θ hθ
      have hθnonpos : θ ≤ 0 := by linarith [hθ.2, haa_pos.le]
      have hθabs_high : |θ| ≤ bb := by
        rw [abs_of_nonpos hθnonpos]
        linarith [hθ.1]
      have hθabs_low : aa ≤ |θ| := by
        rw [abs_of_nonpos hθnonpos]
        linarith [hθ.2]
      exact hinter_pt θ hθabs_high hθabs_low
    have h := intervalIntegral_norm_le_const_of_forall hle (continuous_permIntCharFun a b)
      (inv_nonneg.mpr hmRpos.le) hpt
    calc
      (∫ θ in (-bb)..(-aa), ‖permIntCharFun a b θ‖)
          ≤ (m : ℝ)⁻¹ * ((-aa) - (-bb)) := h
      _ = (m : ℝ)⁻¹ * (bb - aa) := by ring
  have hinter_right :
      (∫ θ in aa..bb, ‖permIntCharFun a b θ‖) ≤
        (m : ℝ)⁻¹ * (bb - aa) := by
    have hle : aa ≤ bb := haa_le_bb
    have hpt : ∀ θ ∈ Set.Icc aa bb, ‖permIntCharFun a b θ‖ ≤ (m : ℝ)⁻¹ := by
      intro θ hθ
      have hθnonneg : 0 ≤ θ := by linarith [hθ.1, haa_pos.le]
      have hθabs_high : |θ| ≤ bb := by
        rw [abs_of_nonneg hθnonneg]
        linarith [hθ.2]
      have hθabs_low : aa ≤ |θ| := by
        rw [abs_of_nonneg hθnonneg]
        linarith [hθ.1]
      exact hinter_pt θ hθabs_high hθabs_low
    have h := intervalIntegral_norm_le_const_of_forall hle (continuous_permIntCharFun a b)
      (inv_nonneg.mpr hmRpos.le) hpt
    exact h
  have hinter_bound :
      (∫ θ in (-bb)..(-aa), ‖permIntCharFun a b θ‖) +
        (∫ θ in aa..bb, ‖permIntCharFun a b θ‖) ≤
        (ε / 3) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
    have hsum_le :
        (∫ θ in (-bb)..(-aa), ‖permIntCharFun a b θ‖) +
          (∫ θ in aa..bb, ‖permIntCharFun a b θ‖) ≤
          (m : ℝ)⁻¹ * (bb - aa) + (m : ℝ)⁻¹ * (bb - aa) :=
      add_le_add hinter_left hinter_right
    have hbb_minus : bb - aa ≤ bb := by linarith [haa_pos.le]
    have h1 : (m : ℝ)⁻¹ * (bb - aa) + (m : ℝ)⁻¹ * (bb - aa) ≤
        2 * ((m : ℝ)⁻¹ * bb) := by
      have hmul := mul_le_mul_of_nonneg_left hbb_minus (inv_nonneg.mpr hmRpos.le)
      linarith
    have hm3r : (m : ℝ) ^ (-(3 : ℝ)) = ((m : ℝ) ^ 3)⁻¹ := by
      rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hmRpos.le, Real.rpow_natCast]
    have h2 : 2 * ((m : ℝ)⁻¹ * bb) =
        (1 / (2 * C3 ^ 2)) * (m : ℝ) ^ (-(3 : ℝ)) := by
      rw [hm3r]
      dsimp [bb]
      field_simp [hC3pos.ne', hmRpos.ne']
      ring
    have hM := hM_inter m hM_inter_le
    have hM' : (m : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * C3 ^ 2 * ε / 3 := by
      have h' := hM
      rw [show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring] at h'
      exact h'
    have hm52_nonneg : 0 ≤ (m : ℝ) ^ (-(5 : ℝ) / 2) :=
      Real.rpow_nonneg hmRpos.le _
    have hden_nonneg : 0 ≤ 2 * C3 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg C3)
    have hcoef_nonneg : 0 ≤ (1 / (2 * C3 ^ 2)) * (m : ℝ) ^ (-(5 : ℝ) / 2) :=
      mul_nonneg (div_nonneg (by norm_num) hden_nonneg) hm52_nonneg
    have h3 : (1 / (2 * C3 ^ 2)) * (m : ℝ) ^ (-(3 : ℝ)) ≤
        (ε / 3) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hM' hcoef_nonneg
      have hpow : (m : ℝ) ^ (-(3 : ℝ)) =
          (m : ℝ) ^ (-(5 : ℝ) / 2) * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_add hmRpos]
        congr 1
        norm_num
      calc
        (1 / (2 * C3 ^ 2)) * (m : ℝ) ^ (-(3 : ℝ))
            = ((1 / (2 * C3 ^ 2)) * (m : ℝ) ^ (-(5 : ℝ) / 2)) *
                (m : ℝ) ^ (-(1 : ℝ) / 2) := by
                rw [hpow]
                ring
        _ ≤ ((1 / (2 * C3 ^ 2)) * (m : ℝ) ^ (-(5 : ℝ) / 2)) *
              (2 * C3 ^ 2 * ε / 3) := hmul
        _ = (ε / 3) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
              have hC3ne : C3 ≠ 0 := hC3pos.ne'
              field_simp [hC3ne]
    calc
      (∫ θ in (-bb)..(-aa), ‖permIntCharFun a b θ‖) +
          (∫ θ in aa..bb, ‖permIntCharFun a b θ‖)
          ≤ (m : ℝ)⁻¹ * (bb - aa) + (m : ℝ)⁻¹ * (bb - aa) := hsum_le
      _ ≤ 2 * ((m : ℝ)⁻¹ * bb) := h1
      _ = (1 / (2 * C3 ^ 2)) * (m : ℝ) ^ (-(3 : ℝ)) := h2
      _ ≤ (ε / 3) * (m : ℝ) ^ (-(5 : ℝ) / 2) := h3
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  have hmain_le :
      1 / (Real.sqrt (2 * Real.pi) * σ) ≤
        12 / Real.sqrt (2 * Real.pi) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
    have h1 : 1 / (Real.sqrt (2 * Real.pi) * σ) =
        (1 / Real.sqrt (2 * Real.pi)) * (1 / σ) := by
      field_simp [hsqrt_pos.ne', hσpos.ne']
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hinvσ (one_div_nonneg.mpr hsqrt_pos.le)
    calc
      (1 / Real.sqrt (2 * Real.pi)) * (1 / σ)
          ≤ (1 / Real.sqrt (2 * Real.pi)) * (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) := h2
      _ = 12 / Real.sqrt (2 * Real.pi) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by ring
  have hcentral_le' :
      (∫ θ in (-aa)..aa, ‖permIntCharFun a b θ‖) ≤
        1 / (Real.sqrt (2 * Real.pi) * σ) +
          (ε / 3) * (m : ℝ) ^ (-(5 : ℝ) / 2) :=
    le_trans hcentral_int (add_le_add_right hcentral_error _)
  have htotal_bound :
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖permIntCharFun a b θ‖) ≤
        (12 / Real.sqrt (2 * Real.pi) + ε) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
    rw [harc_split]
    have htarget_eq : (12 / Real.sqrt (2 * Real.pi) + ε) *
        (m : ℝ) ^ (-(5 : ℝ) / 2) =
        12 / Real.sqrt (2 * Real.pi) * (m : ℝ) ^ (-(5 : ℝ) / 2) +
          ε * (m : ℝ) ^ (-(5 : ℝ) / 2) := by ring
    rw [htarget_eq]
    have htrip : 3 * ((ε / 3) * (m : ℝ) ^ (-(5 : ℝ) / 2)) =
        ε * (m : ℝ) ^ (-(5 : ℝ) / 2) := by ring
    linarith [hmain_le, hcentral_le', hminor_bound, hinter_bound, htrip]
  exact le_trans hatom_bound htotal_bound

/-! ## Matching lower bound for Lemma C4 -/

private lemma exists_log_ge (K : ℝ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → K ≤ Real.log (m : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (Real.exp K))
  refine ⟨M, fun m hm => ?_⟩
  have hM1 : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
  have hMexp : Real.exp K < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
  have hmM : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans (le_of_lt hM1) hmM)
  have hexp_lt : Real.exp K < (m : ℝ) := lt_of_lt_of_le hMexp hmM
  have hlog := Real.log_lt_log (Real.exp_pos K) hexp_lt
  rw [Real.log_exp] at hlog
  exact le_of_lt hlog

private lemma exists_log_cube_mul_rpow_neg_le (ε : ℝ) (hε : 0 < ε)
    (r : ℝ) (hr : 0 < r) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      (Real.log (m : ℝ)) ^ 3 * (m : ℝ) ^ (-r) ≤ ε := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  obtain ⟨M1, h1⟩ := exists_log_sq_mul_rpow_neg_le (Real.sqrt ε) hsqrt_pos (r / 2)
    (by linarith)
  obtain ⟨M2, h2⟩ := exists_log_mul_rpow_neg_le (Real.sqrt ε) hsqrt_pos (r / 2)
    (by linarith)
  refine ⟨max (max M1 M2) 1, ?_⟩
  intro m hm
  have hm1 : 1 ≤ m := le_trans (le_max_right (max M1 M2) 1) hm
  have hM1 : M1 ≤ m := le_trans (le_max_left M1 M2)
    (le_trans (le_max_left (max M1 M2) 1) hm)
  have hM2 : M2 ≤ m := le_trans (le_max_right M1 M2)
    (le_trans (le_max_left (max M1 M2) 1) hm)
  have hb1 := h1 m hM1
  have hb2 := h2 m hM2
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm1
  have hmnonneg : 0 ≤ (m : ℝ) := hmpos.le
  have hprod_nonneg : 0 ≤ (m : ℝ) ^ (-(r / 2)) :=
    Real.rpow_nonneg hmnonneg _
  by_cases hlog : Real.log (m : ℝ) ≤ 0
  · have hcube_nonpos : (Real.log (m : ℝ)) ^ 3 ≤ 0 := by
      have hsq := sq_nonneg (Real.log (m : ℝ))
      have hcube_eq : (Real.log (m : ℝ)) ^ 3 =
          Real.log (m : ℝ) * (Real.log (m : ℝ)) ^ 2 := by ring
      rw [hcube_eq]
      exact mul_nonpos_of_nonpos_of_nonneg hlog hsq
    have hmr_nonneg : 0 ≤ (m : ℝ) ^ (-r) := Real.rpow_nonneg hmnonneg _
    have hle : (Real.log (m : ℝ)) ^ 3 * (m : ℝ) ^ (-r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcube_nonpos hmr_nonneg
    linarith
  · push Not at hlog
    have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := hlog.le
    have hb1_nonneg : 0 ≤ (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (-(r / 2)) :=
      mul_nonneg (sq_nonneg _) hprod_nonneg
    have hb2_nonneg : 0 ≤ Real.log (m : ℝ) * (m : ℝ) ^ (-(r / 2)) :=
      mul_nonneg hlog_nonneg hprod_nonneg
    have hmul := mul_le_mul hb1 hb2 hb2_nonneg (le_of_lt hsqrt_pos)
    have hsqrt_sq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    have hEq : ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (-(r / 2))) *
          (Real.log (m : ℝ) * (m : ℝ) ^ (-(r / 2))) =
        (Real.log (m : ℝ)) ^ 3 * (m : ℝ) ^ (-r) := by
      have hpow : (m : ℝ) ^ (-(r / 2)) * (m : ℝ) ^ (-(r / 2)) =
          (m : ℝ) ^ (-r) := by
        rw [← Real.rpow_add hmpos]
        congr 1
        ring
      calc
        ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (-(r / 2))) *
            (Real.log (m : ℝ) * (m : ℝ) ^ (-(r / 2)))
            = (Real.log (m : ℝ)) ^ 3 *
                ((m : ℝ) ^ (-(r / 2)) * (m : ℝ) ^ (-(r / 2))) := by ring
        _ = (Real.log (m : ℝ)) ^ 3 * (m : ℝ) ^ (-r) := by rw [hpow]
    rw [hEq] at hmul
    rwa [hsqrt_sq] at hmul

private lemma fin_val_int_injective (m : ℕ) :
    Function.Injective (fun i : Fin m => (i.1 : ℤ)) := by
  intro i j h
  apply Fin.ext
  exact Int.ofNat_inj.mp h

private lemma id_permIntMean {m : ℕ} (hm : 1 ≤ m) :
    permIntMean (fun i : Fin m => (i.1 : ℤ)) = ((m : ℝ) - 1) / 2 := by
  unfold permIntMean
  have hsum :
      (∑ i : Fin m, (((fun i : Fin m => (i.1 : ℤ)) i : ℤ) : ℝ)) =
        ∑ i ∈ Finset.range m, (i : ℝ) := by
    have hcast : (∑ i : Fin m, (((fun i : Fin m => (i.1 : ℤ)) i : ℤ) : ℝ)) =
        ∑ i : Fin m, (i.1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp
    rw [hcast]
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ)) m
  rw [hsum, sum_range_linear_C4]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  field_simp [hmR]

private lemma id_permIntCenteredSq {m : ℕ} (hm : 1 ≤ m) :
    permIntCenteredSq (fun i : Fin m => (i.1 : ℤ)) =
      (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 12 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  let c : ℝ := ((m : ℝ) - 1) / 2
  unfold permIntCenteredSq
  have hcast : ∀ i : Fin m,
      (((fun j : Fin m => (j.1 : ℤ)) i : ℤ) : ℝ) = (i.1 : ℝ) := by
    intro i
    simp
  simp_rw [hcast]
  rw [show permIntMean (fun i : Fin m => (i.1 : ℤ)) = c from id_permIntMean hm]
  have hsum : (∑ i : Fin m, ((i.1 : ℝ) - c) ^ 2) =
      ∑ i ∈ Finset.range m, ((i : ℝ) - c) ^ 2 := by
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ) - c) ^ 2) m
  rw [hsum]
  have hexpand : (∑ i ∈ Finset.range m, ((i : ℝ) - c) ^ 2) =
      (∑ i ∈ Finset.range m, (i : ℝ) ^ 2) -
        2 * c * (∑ i ∈ Finset.range m, (i : ℝ)) +
        (m : ℝ) * c ^ 2 := by
    calc
      (∑ i ∈ Finset.range m, ((i : ℝ) - c) ^ 2)
          = ∑ i ∈ Finset.range m, ((i : ℝ) ^ 2 - 2 * c * (i : ℝ) + c ^ 2) := by
              apply Finset.sum_congr rfl
              intro i _
              ring
      _ = (∑ i ∈ Finset.range m, (i : ℝ) ^ 2) -
            (∑ i ∈ Finset.range m, 2 * c * (i : ℝ)) +
            (∑ _i ∈ Finset.range m, c ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i ∈ Finset.range m, (i : ℝ) ^ 2) -
            2 * c * (∑ i ∈ Finset.range m, (i : ℝ)) +
            (m : ℝ) * c ^ 2 := by
              have h2c : (∑ i ∈ Finset.range m, 2 * c * (i : ℝ)) =
                  2 * c * (∑ i ∈ Finset.range m, (i : ℝ)) := by
                rw [Finset.mul_sum]
              have hc2 : (∑ _i ∈ Finset.range m, c ^ 2) = (m : ℝ) * c ^ 2 := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              rw [h2c, hc2]
  rw [hexpand, sum_range_sq_C4, sum_range_linear_C4]
  dsimp [c]
  field_simp [hmR]
  ring

private lemma id_permIntVariance {m : ℕ} (hm : 4 ≤ m) :
    permIntVariance (fun i : Fin m => (i.1 : ℤ)) (fun i : Fin m => (i.1 : ℤ)) =
      (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) ^ 2 / (144 * ((m : ℝ) - 1)) := by
  unfold permIntVariance
  simp_rw [id_permIntCenteredSq (m := m) (by omega)]
  have hm1ne : (m : ℝ) - 1 ≠ 0 := by
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  field_simp [hm1ne]
  ring

private lemma id_permIntVariance_le {m : ℕ} (hm : 4 ≤ m) :
    permIntVariance (fun i : Fin m => (i.1 : ℤ)) (fun i : Fin m => (i.1 : ℤ)) ≤
      (m : ℝ) ^ 5 / 144 * (1 + 1 / (m : ℝ)) := by
  have hmpos : 0 < m := by omega
  have hmRpos : 0 < (m : ℝ) := by exact_mod_cast hmpos
  rw [id_permIntVariance hm]
  have hm1ne : (m : ℝ) - 1 ≠ 0 := by
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hle : (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) ^ 2 / (144 * ((m : ℝ) - 1)) =
      ((m : ℝ) ^ 5 + (m : ℝ) ^ 4 - (m : ℝ) ^ 3 - (m : ℝ) ^ 2) / 144 := by
    field_simp [hm1ne]
    ring
  have hRHS : (m : ℝ) ^ 5 / 144 * (1 + 1 / (m : ℝ)) =
      ((m : ℝ) ^ 5 + (m : ℝ) ^ 4) / 144 := by
    field_simp [hmRpos.ne']
  rw [hle, hRHS]
  apply div_le_div_of_nonneg_right ?_ (by norm_num : (0 : ℝ) ≤ 144)
  have hm3m2 : 0 ≤ (m : ℝ) ^ 3 + (m : ℝ) ^ 2 := by
    have h3 : 0 ≤ (m : ℝ) ^ 3 := pow_nonneg hmRpos.le 3
    have h2 : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
    linarith
  linarith

private lemma inv_sqrt_identity_variance_ge {m : ℕ} (hm : 4 ≤ m) :
    (1 - 1 / (2 * (m : ℝ))) * (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) ≤
      1 / Real.sqrt (permIntVariance (fun i : Fin m => (i.1 : ℤ))
        (fun i : Fin m => (i.1 : ℤ))) := by
  have hmpos : 0 < m := by omega
  have hmRpos : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hid := fin_val_int_injective m
  have hs2pos : 0 < permIntVariance (fun i : Fin m => (i.1 : ℤ))
      (fun i : Fin m => (i.1 : ℤ)) := permIntVariance_pos hm _ _ hid hid
  have hs2le := id_permIntVariance_le hm
  have hb_pos : 0 < 1 / Real.sqrt (permIntVariance (fun i : Fin m => (i.1 : ℤ))
      (fun i : Fin m => (i.1 : ℤ))) :=
    one_div_pos.mpr (Real.sqrt_pos.mpr hs2pos)
  have ha_nonneg : 0 ≤ (1 - 1 / (2 * (m : ℝ))) *
      (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) := by
    apply mul_nonneg
    · have h1 : 1 / (2 * (m : ℝ)) ≤ 1 := by
        rw [div_le_one (mul_pos (by norm_num) hmRpos)]
        nlinarith [hm4R]
      linarith
    · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hmRpos.le _)
  refine le_of_sq_le_sq ?_ hb_pos.le
  have hleft : ((1 - 1 / (2 * (m : ℝ))) * (12 * (m : ℝ) ^ (-(5 : ℝ) / 2))) ^ 2 =
      144 * ((m : ℝ) ^ 5)⁻¹ * (1 - 1 / (2 * (m : ℝ))) ^ 2 := by
    have hpow2 : ((m : ℝ) ^ (-(5 : ℝ) / 2)) ^ 2 = ((m : ℝ) ^ 5)⁻¹ := by
      rw [sq, ← Real.rpow_add hmRpos]
      have hexp : -(5 : ℝ) / 2 + -(5 : ℝ) / 2 = -(5 : ℝ) := by norm_num
      rw [hexp, show (-(5 : ℝ)) = -((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hmRpos.le, Real.rpow_natCast]
    rw [mul_pow, mul_pow, hpow2]
    ring
  have hright : (1 / Real.sqrt (permIntVariance (fun i : Fin m => (i.1 : ℤ))
      (fun i : Fin m => (i.1 : ℤ)))) ^ 2 =
      1 / permIntVariance (fun i : Fin m => (i.1 : ℤ)) (fun i : Fin m => (i.1 : ℤ)) := by
    rw [div_pow, one_pow, Real.sq_sqrt hs2pos.le]
  rw [hleft, hright]
  have hupper_pos : 0 < (m : ℝ) ^ 5 / 144 * (1 + 1 / (m : ℝ)) := by
    apply mul_pos (div_pos (pow_pos hmRpos 5) (by norm_num))
    have : 0 < 1 / (m : ℝ) := one_div_pos.mpr hmRpos
    linarith
  have hinv : 1 / ((m : ℝ) ^ 5 / 144 * (1 + 1 / (m : ℝ))) ≤
      1 / permIntVariance (fun i : Fin m => (i.1 : ℤ)) (fun i : Fin m => (i.1 : ℤ)) :=
    one_div_le_one_div_of_le hs2pos hs2le
  have hEq_upper : 1 / ((m : ℝ) ^ 5 / 144 * (1 + 1 / (m : ℝ))) =
      144 * ((m : ℝ) ^ 5)⁻¹ * (1 / (1 + 1 / (m : ℝ))) := by
    field_simp [hmRpos.ne']
  have hfactor_le : (1 - 1 / (2 * (m : ℝ))) ^ 2 ≤ 1 / (1 + 1 / (m : ℝ)) := by
    have hden_pos : 0 < 1 + 1 / (m : ℝ) := by
      have : 0 < 1 / (m : ℝ) := one_div_pos.mpr hmRpos
      linarith
    rw [le_div_iff₀ hden_pos]
    have hprod : (1 - 1 / (2 * (m : ℝ))) ^ 2 * (1 + 1 / (m : ℝ)) ≤ 1 := by
      have hEq : 1 - (1 - 1 / (2 * (m : ℝ))) ^ 2 * (1 + 1 / (m : ℝ)) =
          (3 * (m : ℝ) - 1) / (4 * (m : ℝ) ^ 3) := by
        field_simp [hmRpos.ne']
        ring
      have hnonneg : 0 ≤ (3 * (m : ℝ) - 1) / (4 * (m : ℝ) ^ 3) := by
        apply div_nonneg
        · linarith
        · exact mul_nonneg (by norm_num) (pow_nonneg hmRpos.le 3)
      linarith
    exact hprod
  calc
    144 * ((m : ℝ) ^ 5)⁻¹ * (1 - 1 / (2 * (m : ℝ))) ^ 2
        = 144 * ((m : ℝ) ^ 5)⁻¹ * (1 - 1 / (2 * (m : ℝ))) ^ 2 := rfl
    _ ≤ 144 * ((m : ℝ) ^ 5)⁻¹ * (1 / (1 + 1 / (m : ℝ))) := by
          apply mul_le_mul_of_nonneg_left hfactor_le
          exact mul_nonneg (by norm_num) (inv_nonneg.mpr (pow_nonneg hmRpos.le 5))
    _ = 1 / ((m : ℝ) ^ 5 / 144 * (1 + 1 / (m : ℝ))) := hEq_upper.symm
    _ ≤ 1 / permIntVariance (fun i : Fin m => (i.1 : ℤ))
        (fun i : Fin m => (i.1 : ℤ)) := hinv

private lemma gaussian_interval_lower {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    (1 / (Real.sqrt (2 * Real.pi) * σ)) * (1 - 1 / (4 * Real.pi ^ 2 * T ^ 2)) ≤
      ∫ θ in (-(T / σ))..(T / σ), Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2)) := by
  let c : ℝ := 2 * Real.pi * σ
  have hc_pos : 0 < c := by
    dsimp [c]
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) hσ
  have hc_ne : c ≠ 0 := hc_pos.ne'
  let K : ℝ := 2 * Real.pi * T
  have hK_pos : 0 < K := by
    dsimp [K]
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) hT
  have hcomp :
      (∫ θ in (-(T / σ))..(T / σ), Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2))) =
        c⁻¹ * ∫ s in (-K)..K, Real.exp (-(s ^ 2) / 2) := by
    let f : ℝ → ℝ := fun s => Real.exp (-(s ^ 2) / 2)
    have hfcomp : (fun θ : ℝ => Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2))) =
        fun θ : ℝ => f (c * θ) := by
      ext θ
      dsimp [f, c]
      congr 1
      ring
    rw [hfcomp, intervalIntegral.integral_comp_mul_left (f := f) hc_ne]
    have h1 : c * (-(T / σ)) = -K := by
      dsimp [c, K]
      field_simp [hσ.ne']
    have h2 : c * (T / σ) = K := by
      dsimp [c, K]
      field_simp [hσ.ne']
    rw [h1, h2, smul_eq_mul]
  have hJ_lower : Real.sqrt (2 * Real.pi) * (1 - 1 / K ^ 2) ≤
      ∫ s in (-K)..K, Real.exp (-(s ^ 2) / 2) := by
    let g : ℝ → ℝ := fun s => Real.exp (-(s ^ 2) / 2)
    have hg_int : Integrable g volume := by
      have h := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
      refine h.congr (Eventually.of_forall fun s => ?_)
      dsimp [g]
      congr 1
      ring
    have hg_full : (∫ s : ℝ, g s) = Real.sqrt (2 * Real.pi) := by
      have hEq : (∫ s : ℝ, Real.exp (-(1 / 2 : ℝ) * s ^ 2)) = ∫ s : ℝ, g s := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with s
        dsimp [g]
        congr 1
        ring
      rw [← hEq]
      have h := integral_gaussian (b := (1 / 2 : ℝ))
      have hsqrt : Real.sqrt (Real.pi / (1 / 2 : ℝ)) = Real.sqrt (2 * Real.pi) := by
        congr 1
        field_simp
      simpa [hsqrt, mul_comm] using h
    have hsplit := integral_interval_eq_integral_sub_tails hg_int hK_pos
    have htail := exp_tail_sum_le hK_pos
    have htail' : (∫ x in Set.Iic (-K), g x) + (∫ x in Set.Ioi K, g x) ≤
        Real.sqrt (2 * Real.pi) / K ^ 2 := by
      simpa [g] using htail
    rw [hg_full] at hsplit
    have h1 : (∫ x in Set.Iic (-K), g x) + (∫ x in Set.Ioi K, g x) =
        Real.sqrt (2 * Real.pi) - ∫ s in (-K)..K, g s := by
      linarith
    have h2 : Real.sqrt (2 * Real.pi) - Real.sqrt (2 * Real.pi) / K ^ 2 ≤
        ∫ s in (-K)..K, g s := by
      linarith
    have h3 : Real.sqrt (2 * Real.pi) - Real.sqrt (2 * Real.pi) / K ^ 2 =
        Real.sqrt (2 * Real.pi) * (1 - 1 / K ^ 2) := by ring
    rw [h3] at h2
    exact h2
  have hfin : c⁻¹ * (Real.sqrt (2 * Real.pi) * (1 - 1 / K ^ 2)) =
      (1 / (Real.sqrt (2 * Real.pi) * σ)) *
        (1 - 1 / (4 * Real.pi ^ 2 * T ^ 2)) := by
    have hsqrt_div : Real.sqrt (2 * Real.pi) / (2 * Real.pi) =
        (Real.sqrt (2 * Real.pi))⁻¹ := Real.sqrt_div_self
    have hleft_eq : c⁻¹ * (Real.sqrt (2 * Real.pi) * (1 - 1 / K ^ 2)) =
        (Real.sqrt (2 * Real.pi) / (2 * Real.pi * σ)) *
          (1 - 1 / (4 * Real.pi ^ 2 * T ^ 2)) := by
      dsimp [c, K]
      field_simp [hσ.ne', hT.ne']
      ring
    rw [hleft_eq]
    have hfrac : Real.sqrt (2 * Real.pi) / (2 * Real.pi * σ) =
        (1 / Real.sqrt (2 * Real.pi)) * (1 / σ) := by
      calc
        Real.sqrt (2 * Real.pi) / (2 * Real.pi * σ)
            = (Real.sqrt (2 * Real.pi) / (2 * Real.pi)) * (1 / σ) := by
                field_simp [hσ.ne']
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * (1 / σ) := by rw [hsqrt_div]
        _ = (1 / Real.sqrt (2 * Real.pi)) * (1 / σ) := by ring
    rw [hfrac]
    ring
  calc
    (1 / (Real.sqrt (2 * Real.pi) * σ)) * (1 - 1 / (4 * Real.pi ^ 2 * T ^ 2))
        = c⁻¹ * (Real.sqrt (2 * Real.pi) * (1 - 1 / K ^ 2)) := hfin.symm
    _ ≤ c⁻¹ * ∫ s in (-K)..K, Real.exp (-(s ^ 2) / 2) := by
          apply mul_le_mul_of_nonneg_left hJ_lower (inv_nonneg.mpr hc_pos.le)
    _ = ∫ θ in (-(T / σ))..(T / σ),
          Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2)) := hcomp.symm

theorem lemma_C4_lower_bound_from_minor
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M0 : ℕ, 100 ≤ M0 ∧
      ∀ (m : ℕ), M0 ≤ m →
        (∀ θ : ℝ, 1 / (4 * (1 : ℝ) ^ 2 * (m : ℝ) ^ 2) < |θ| → |θ| ≤ 1 / 2 →
          (5 / roosConst) * Real.log (m : ℝ) < roosEnergy
            (fun i : Fin m => (i.1 : ℤ)) (fun i : Fin m => (i.1 : ℤ)) θ) →
        ∃ x0 : ℤ,
          (12 / Real.sqrt (2 * Real.pi) - ε) * (m : ℝ) ^ (-(5 : ℝ) / 2) ≤
            permIntAtomProb (fun i : Fin m => (i.1 : ℤ))
              (fun i : Fin m => (i.1 : ℤ)) x0 := by
  classical
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pos2 : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos (by norm_num) hpi_pos)
  let Kcent1 : ℝ := 96 * (Real.pi + 1) * (5412 : ℝ) ^ ((2 : ℝ) / 3)
  have hKcent1_pos : 0 < Kcent1 := by
    dsimp [Kcent1]
    apply mul_pos
    · apply mul_pos (by norm_num); linarith
    · exact Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨M_split, hM_split⟩ :=
    exists_log_mul_rpow_neg_le (1 / 48) (by norm_num) (1 / 2) (by norm_num)
  obtain ⟨M_minor, hM_minor⟩ :=
    exists_rpow_neg_le (ε / 8) (div_pos hε (by norm_num)) (5 / 2) (by norm_num)
  obtain ⟨M_inter, hM_inter⟩ :=
    exists_rpow_neg_le (ε / 4) (div_pos hε (by norm_num)) (1 / 2) (by norm_num)
  obtain ⟨M_cent1, hM_cent1⟩ :=
    exists_log_expr_mul_rpow_neg_le (ε / (8 * Kcent1))
      (div_pos hε (mul_pos (by norm_num) hKcent1_pos)) (1 / 3) (by norm_num)
  have hcosden_pos : 0 < 8 * (Real.pi ^ 2 * 1728) :=
    mul_pos (by norm_num) (mul_pos (pow_pos hpi_pos 2) (by norm_num))
  obtain ⟨M_cos, hM_cos⟩ :=
    exists_log_cube_mul_rpow_neg_le (ε / (8 * (Real.pi ^ 2 * 1728)))
      (div_pos hε hcosden_pos) 5 (by norm_num)
  obtain ⟨M_loss_m, hM_loss_m⟩ :=
    exists_rpow_neg_le (ε * Real.sqrt (2 * Real.pi) / 48)
      (div_pos (mul_pos hε hsqrt_pos2) (by norm_num)) 1 (by norm_num)
  obtain ⟨M_log1, hM_log1⟩ := exists_log_ge 1
  let Klog : ℝ := Real.sqrt (24 / (Real.sqrt (2 * Real.pi) * Real.pi ^ 2 * ε))
  obtain ⟨M_log, hM_log⟩ := exists_log_ge Klog
  have hM_roos_ex : ∃ M_roos : ℕ, ∀ m : ℕ, M_roos ≤ m → 1 / (2 * roosConst) ≤ Real.log (m : ℝ) := by
    refine ⟨Nat.ceil (Real.exp (1 / (2 * roosConst))) + 1, fun m hm => ?_⟩
    have hexp_pos : 0 < Real.exp (1 / (2 * roosConst)) := Real.exp_pos _
    have hle : Real.exp (1 / (2 * roosConst)) ≤ (m : ℝ) := by
      have h1 : Real.exp (1 / (2 * roosConst)) ≤ (Nat.ceil (Real.exp (1 / (2 * roosConst))) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp (1 / (2 * roosConst))) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (show Nat.ceil (Real.exp (1 / (2 * roosConst))) ≤ m by omega)
      exact h1.trans h2
    calc 1 / (2 * roosConst) = Real.log (Real.exp (1 / (2 * roosConst))) := (Real.log_exp _).symm
      _ ≤ Real.log (m : ℝ) := Real.log_le_log hexp_pos hle
  obtain ⟨M_roos, hM_roos⟩ := hM_roos_ex
  let M0 : ℕ := 100 + M_split + M_minor + M_inter + M_cent1 + M_cos + M_loss_m + M_log1 + M_log + M_roos
  refine ⟨M0, by dsimp [M0]; omega, ?_⟩
  intro m hmM hminor
  have hm100 : 100 ≤ m := by dsimp [M0] at hmM; omega
  have hm4 : 4 ≤ m := by omega
  have hmpos : 0 < m := by omega
  have hmRpos : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hM_split_le : M_split ≤ m := by dsimp [M0] at hmM; omega
  have hM_minor_le : M_minor ≤ m := by dsimp [M0] at hmM; omega
  have hM_inter_le : M_inter ≤ m := by dsimp [M0] at hmM; omega
  have hM_cent1_le : M_cent1 ≤ m := by dsimp [M0] at hmM; omega
  have hM_cos_le : M_cos ≤ m := by dsimp [M0] at hmM; omega
  have hM_loss_m_le : M_loss_m ≤ m := by dsimp [M0] at hmM; omega
  have hM_log1_le : M_log1 ≤ m := by dsimp [M0] at hmM; omega
  have hM_log_le : M_log ≤ m := by dsimp [M0] at hmM; omega
  have hM_roos_le : M_roos ≤ m := by dsimp [M0] at hmM; omega
  let aid : Fin m → ℤ := fun i => (i.1 : ℤ)
  have hid : Function.Injective aid := fin_val_int_injective m
  have ha_range : ∀ i : Fin m, 0 ≤ aid i ∧ (aid i : ℝ) ≤ (1 : ℝ) * (m : ℝ) := by
    intro i
    constructor
    · change (0 : ℤ) ≤ (i.1 : ℤ)
      exact_mod_cast Nat.zero_le i.1
    · have hcast : (aid i : ℝ) = (i.1 : ℝ) := by simp [aid]
      have hlt : (i.1 : ℝ) < (m : ℝ) := by exact_mod_cast i.2
      rw [hcast]
      linarith
  let c : Fin m → Fin m → ℝ := permCenteredMatrix aid aid
  have hex := permInt_exact_variance hm4 aid aid hid hid
  have hrow := hex.1
  have hcol := hex.2.1
  have hnorm := hex.2.2.1
  have hvar := hex.2.2.2.2
  let T : ℝ := Real.log (m : ℝ)
  have hTpos : 0 < T := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hTnonneg : 0 ≤ T := hTpos.le
  have hT_ge1 : 1 ≤ T := by
    have h := hM_log1 m hM_log1_le
    simpa [T] using h
  let σ : ℝ := Real.sqrt (permIntVariance aid aid)
  have hσ2pos : 0 < permIntVariance aid aid := permIntVariance_pos hm4 aid aid hid hid
  have hσpos : 0 < σ := Real.sqrt_pos.mpr hσ2pos
  have hinvσ : 1 / σ ≤ 12 * (m : ℝ) ^ (-(5 : ℝ) / 2) :=
    inv_sqrt_variance_le hm4 aid aid hid hid
  let δ : ℝ := 5412 * (m : ℝ) ^ (-(1 : ℝ) / 2)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hmRpos _)
  have hδ_eq : δ = (5412 : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 2) := rfl
  have hδ_pow : δ ^ ((2 : ℝ) / 3) =
      (5412 : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [hδ_eq, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hmRpos.le _)]
    congr 1
    rw [← Real.rpow_mul hmRpos.le]
    congr 1
    norm_num
  have hc_bound : ∀ i j : Fin m, |c i j| ≤ 12 * (1 : ℝ) ^ 2 * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
    intro i j
    exact abs_permCenteredMatrix_le hm4 (1 : ℝ) (by norm_num) aid aid hid hid ha_range ha_range i j
  have hc_bound' : ∀ i j : Fin m, |c i j| ≤ 12 * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
    intro i j
    have h := hc_bound i j
    simpa using h
  have hM0bound_nonneg : 0 ≤ 12 * (m : ℝ) ^ (-(1 : ℝ) / 2) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hmRpos.le _)
  have hcdf_raw := chen_fang_berry_esseen (by omega : 2 ≤ m) c
    (12 * (m : ℝ) ^ (-(1 : ℝ) / 2)) hM0bound_nonneg hrow hcol hnorm hc_bound'
  have hcdf : ∀ z : ℝ, |permArrayCDF c z - stdNormalCDF z| ≤ δ := by
    intro z
    have h := hcdf_raw z
    have hEq : 451 * (12 * (m : ℝ) ^ (-(1 : ℝ) / 2)) = δ := by
      dsimp [δ]
      ring
    rwa [hEq] at h
  have haprox := charFun_approx_of_berry_esseen_rpow (c := c) hδ_pos hcdf hvar
  let C : ℝ := (m : ℝ) * permIntMean aid * permIntMean aid
  let x0 : ℤ := round C
  have hCdiff : |C - (x0 : ℝ)| ≤ 1 / 2 := by
    dsimp [x0]
    exact abs_sub_round C
  let aa : ℝ := T / σ
  let bb : ℝ := 1 / (4 * (1 : ℝ) ^ 2 * (m : ℝ) ^ 2)
  have hlog_mid : T * (m : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 / 48 := by
    have h := hM_split m hM_split_le
    have h' := h
    rw [show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring] at h'
    simpa [T] using h'
  have hpow_mid : (m : ℝ) ^ (-(5 : ℝ) / 2) =
      (m : ℝ) ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-(2 : ℝ)) := by
    rw [show (-(5 : ℝ) / 2) = (-(1 : ℝ) / 2) + (-(2 : ℝ)) by norm_num]
    exact Real.rpow_add hmRpos (-(1 : ℝ) / 2) (-(2 : ℝ))
  have haa_le_bb : aa ≤ bb := by
    calc
      aa = T * (1 / σ) := by dsimp [aa]; ring
      _ ≤ T * (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) := by
            apply mul_le_mul_of_nonneg_left hinvσ hTnonneg
      _ = 12 * (T * (m : ℝ) ^ (-(1 : ℝ) / 2)) * (m : ℝ) ^ (-(2 : ℝ)) := by
            rw [hpow_mid]; ring
      _ ≤ 12 * (1 / 48) * (m : ℝ) ^ (-(2 : ℝ)) := by
            apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hmRpos.le _)
            exact mul_le_mul_of_nonneg_left hlog_mid (by norm_num)
      _ = bb := by
            dsimp [bb]
            have hm2r : (m : ℝ) ^ (-(2 : ℝ)) = ((m : ℝ) ^ 2)⁻¹ := by
              rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
                Real.rpow_neg hmRpos.le, Real.rpow_natCast]
            rw [hm2r]
            have hm2ne : ((m : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hmRpos.ne'
            field_simp [hm2ne]
            ring
  have haa_pos : 0 < aa := div_pos hTpos hσpos
  have hbb_pos : 0 < bb := by
    dsimp [bb]
    apply one_div_pos.mpr
    exact mul_pos (mul_pos (by norm_num) (pow_pos (by norm_num) 2)) (pow_pos hmRpos 2)
  have hbb_le_half : bb ≤ 1 / 2 := by
    dsimp [bb]
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hm1 2
    nlinarith [hm2]
  let ψ : ℝ → ℂ := fun θ => ((Nat.factorial m : ℝ) : ℂ)⁻¹ *
    ∑ τ : Equiv.Perm (Fin m),
      Complex.exp (Complex.I * ((2 * Real.pi * σ * θ : ℝ) : ℂ) *
        (permArraySum c τ : ℂ))
  have hψrel : ∀ θ : ℝ, ψ θ =
      Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ))) *
        permIntCharFun aid aid θ := by
    intro θ
    have h := permCentered_charFun_eq hm4 aid aid hid hid θ
    simpa [ψ, c, σ, C] using h
  let F : ℝ → ℂ := fun θ =>
    Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x0 : ℂ))) *
      permIntCharFun aid aid θ
  have hFψ : ∀ θ : ℝ, F θ =
      Complex.exp ((2 * Real.pi * θ * (C - (x0 : ℝ)) : ℝ) * Complex.I) * ψ θ := by
    intro θ
    have hφψ : permIntCharFun aid aid θ =
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ)) * ψ θ := by
      have h0 : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ))) = 1 := by
        rw [← Complex.exp_add]
        have hzero : 2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ) +
            -(2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ)) = 0 := by ring
        rw [hzero, Complex.exp_zero]
      calc
        permIntCharFun aid aid θ
            = (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ)) *
                Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ)))) *
                permIntCharFun aid aid θ := by rw [h0, one_mul]
        _ = Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ)) *
              (Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ))) *
                permIntCharFun aid aid θ) := by ring
        _ = Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ)) * ψ θ := by
              rw [← hψrel θ]
    calc
      F θ = Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x0 : ℂ))) *
          (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (C : ℂ)) * ψ θ) := by
            dsimp [F]
            rw [hφψ]
      _ = Complex.exp ((2 * Real.pi * θ * (C - (x0 : ℝ)) : ℝ) * Complex.I) * ψ θ := by
            rw [← mul_assoc, ← Complex.exp_add]
            congr 1
            congr 1
            push_cast
            ring
  have hF_cont : Continuous F := by
    apply Continuous.mul
    · apply Complex.continuous_exp.comp
      have hlin : Continuous (fun θ : ℝ =>
          (-(2 * (Real.pi : ℂ) * Complex.I * (x0 : ℂ))) * (θ : ℂ)) :=
        continuous_const.mul Complex.continuous_ofReal
      convert hlin using 1
      ext θ
      ring
    · exact continuous_permIntCharFun aid aid
  have hchar_real_lower : ∀ θ ∈ Set.Icc (-aa) aa,
      Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2)) -
          (Real.pi ^ 2 * T ^ 2 / (2 * σ ^ 2)) -
          (4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3) ≤ (F θ).re := by
    intro θ hθ
    have hθ_abs : |θ| ≤ aa := abs_le.mpr hθ
    have hσ_nonneg : 0 ≤ 2 * Real.pi * σ :=
      mul_nonneg (mul_nonneg (by norm_num) hpi_pos.le) hσpos.le
    let t : ℝ := 2 * Real.pi * σ * θ
    let u : ℝ := 2 * Real.pi * θ * (C - (x0 : ℝ))
    let r : ℝ := Real.exp (-(t ^ 2) / 2)
    let e : ℂ := ψ θ - (r : ℂ)
    have ht_abs : |t| ≤ 2 * Real.pi * T := by
      dsimp [t]
      calc
        |2 * Real.pi * σ * θ| = |2 * Real.pi * σ| * |θ| := by rw [abs_mul]
        _ = (2 * Real.pi * σ) * |θ| := by rw [abs_of_nonneg hσ_nonneg]
        _ ≤ (2 * Real.pi * σ) * aa :=
              mul_le_mul_of_nonneg_left hθ_abs hσ_nonneg
        _ = 2 * Real.pi * T := by
              dsimp [aa]
              field_simp [hσpos.ne']
    have hu_abs : |u| ≤ Real.pi * T / σ := by
      have h2pi_pos : 0 < 2 * Real.pi := mul_pos (by norm_num) hpi_pos
      have hstep : |2 * Real.pi| * |θ| * |C - (x0 : ℝ)| ≤
          |2 * Real.pi| * aa * (1 / 2) := by
        apply mul_le_mul ?_ hCdiff (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) haa_pos.le)
        exact mul_le_mul_of_nonneg_left hθ_abs (abs_nonneg _)
      have h2pi_abs : |2 * Real.pi| = 2 * Real.pi := abs_of_pos h2pi_pos
      calc
        |u| = |2 * Real.pi| * |θ| * |C - (x0 : ℝ)| := by
              dsimp [u]
              rw [abs_mul, abs_mul]
        _ ≤ |2 * Real.pi| * aa * (1 / 2) := hstep
        _ = Real.pi * T / σ := by
              rw [h2pi_abs]
              dsimp [aa]
              field_simp [hσpos.ne']
    have hu_sq : u ^ 2 ≤ (Real.pi * T / σ) ^ 2 := by
      have hv_nonneg : 0 ≤ Real.pi * T / σ :=
        div_nonneg (mul_nonneg hpi_pos.le hTnonneg) hσpos.le
      exact (sq_le_sq (a := u) (b := Real.pi * T / σ)).mpr
        (by simpa [abs_of_nonneg hv_nonneg] using hu_abs)
    have hu2_bound : u ^ 2 / 2 ≤ Real.pi ^ 2 * T ^ 2 / (2 * σ ^ 2) := by
      have h' : u ^ 2 / 2 ≤ (Real.pi * T / σ) ^ 2 / 2 :=
        div_le_div_of_nonneg_right hu_sq (by norm_num)
      have hEq : (Real.pi * T / σ) ^ 2 / 2 = Real.pi ^ 2 * T ^ 2 / (2 * σ ^ 2) := by
        field_simp [hσpos.ne']
      linarith
    have hδ_pow_nonneg : 0 ≤ δ ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hδ_pos.le _
    have herr_le : (2 * |t| + 4) * δ ^ ((2 : ℝ) / 3) ≤
        (4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3) := by
      apply mul_le_mul_of_nonneg_right ?_ hδ_pow_nonneg
      linarith
    have hr_eq : r = Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2)) := by
      dsimp [r, t]
      congr 1
      ring
    have he_norm : ‖ψ θ - (r : ℂ)‖ ≤ (2 * |t| + 4) * δ ^ ((2 : ℝ) / 3) := by
      have h := haprox t
      simpa [ψ, t, r] using h
    have hA_norm : ‖Complex.exp ((u : ℂ) * Complex.I)‖ = 1 := by
      simp
    have hre_e : -((2 * |t| + 4) * δ ^ ((2 : ℝ) / 3)) ≤
        (Complex.exp ((u : ℂ) * Complex.I) * e).re := by
      have h := Complex.re_le_norm (-(Complex.exp ((u : ℂ) * Complex.I) * e))
      rw [Complex.neg_re, norm_neg, norm_mul, hA_norm, one_mul] at h
      have hn : ‖e‖ ≤ (2 * |t| + 4) * δ ^ ((2 : ℝ) / 3) := he_norm
      linarith
    have hF_decomp : F θ =
        Complex.exp ((u : ℂ) * Complex.I) * ((r : ℂ) + e) := by
      rw [hFψ θ]
      dsimp [u, e]
      ring
    have hF_re_split : (F θ).re =
        (Complex.exp ((u : ℂ) * Complex.I) * (r : ℂ)).re +
          (Complex.exp ((u : ℂ) * Complex.I) * e).re := by
      rw [hF_decomp, mul_add, Complex.add_re]
    have hfirst_re : (Complex.exp ((u : ℂ) * Complex.I) * (r : ℂ)).re =
        Real.cos u * r := by
      rw [Complex.mul_re]
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos_lower : 1 - u ^ 2 / 2 ≤ Real.cos u :=
      Real.one_sub_sq_div_two_le_cos
    have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
    have hfirst_lower : (1 - u ^ 2 / 2) * r ≤ Real.cos u * r :=
      mul_le_mul_of_nonneg_right hcos_lower hr_nonneg
    have hu2_nonneg : 0 ≤ u ^ 2 / 2 := div_nonneg (sq_nonneg u) (by norm_num)
    have hr_le_one : r ≤ 1 := by
      dsimp [r]
      calc
        Real.exp (-(t ^ 2) / 2) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
        _ = 1 := Real.exp_zero
    have hprod_le : (u ^ 2 / 2) * r ≤ u ^ 2 / 2 :=
      mul_le_of_le_one_right hu2_nonneg hr_le_one
    have hF_lower1 : r - u ^ 2 / 2 - (2 * |t| + 4) * δ ^ ((2 : ℝ) / 3) ≤
        (F θ).re := by
      rw [hF_re_split, hfirst_re]
      have hAe := hre_e
      nlinarith [hfirst_lower, hprod_le, hAe]
    have hF_lower2 : Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2)) -
        Real.pi ^ 2 * T ^ 2 / (2 * σ ^ 2) -
        (4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3) ≤ (F θ).re := by
      rw [hr_eq] at hF_lower1
      linarith [hF_lower1, hu2_bound, herr_le]
    exact hF_lower2
  have hFint_aa : IntervalIntegrable F volume (-aa) aa := hF_cont.intervalIntegrable _ _
  have hre_central : (∫ θ in (-aa)..aa, F θ).re =
      ∫ θ in (-aa)..aa, (F θ).re := by
    simpa [Complex.reCLM_apply] using
      (Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (a := (-aa)) (b := aa)
        hFint_aa).symm
  let lowerFun : ℝ → ℝ := fun θ =>
    Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2)) -
      Real.pi ^ 2 * T ^ 2 / (2 * σ ^ 2) -
      (4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3)
  have hlower_cont : Continuous lowerFun := by
    dsimp [lowerFun]
    apply Continuous.sub
    · apply Continuous.sub
      · apply Real.continuous_exp.comp
        fun_prop
      · exact continuous_const
    · exact continuous_const
  have hre_cont : Continuous (fun θ : ℝ => (F θ).re) :=
    Complex.continuous_re.comp hF_cont
  have hpoint_lower_all : ∀ θ ∈ Set.Icc (-aa) aa,
      lowerFun θ ≤ (F θ).re := by
    intro θ hθ
    exact hchar_real_lower θ hθ
  have hlow_int : IntervalIntegrable lowerFun volume (-aa) aa :=
    hlower_cont.intervalIntegrable _ _
  have hre_int : IntervalIntegrable (fun θ : ℝ => (F θ).re) volume (-aa) aa :=
    hre_cont.intervalIntegrable _ _
  have hmono_lower := intervalIntegral.integral_mono_on (by linarith : (-aa) ≤ aa)
    hlow_int hre_int hpoint_lower_all
  have hlow_eval : (∫ θ in (-aa)..aa, lowerFun θ) =
      (∫ θ in (-aa)..aa, Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2))) -
        (Real.pi ^ 2 * T ^ 2 / (2 * σ ^ 2)) * (aa - (-aa)) -
        ((4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3)) * (aa - (-aa)) := by
    have h1 : IntervalIntegrable (fun θ : ℝ =>
        Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2))) volume (-aa) aa := by
      apply Continuous.intervalIntegrable
      apply Real.continuous_exp.comp
      fun_prop
    have h2 : IntervalIntegrable (fun _ : ℝ =>
        Real.pi ^ 2 * T ^ 2 / (2 * σ ^ 2)) volume (-aa) aa :=
      continuous_const.intervalIntegrable (-aa) aa
    have h3 : IntervalIntegrable (fun _ : ℝ =>
        (4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3)) volume (-aa) aa :=
      continuous_const.intervalIntegrable (-aa) aa
    have hsub : lowerFun = fun θ : ℝ =>
        (Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2)) -
          Real.pi ^ 2 * T ^ 2 / (2 * σ ^ 2)) -
          ((4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3)) := rfl
    rw [hsub, intervalIntegral.integral_sub (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hGaa_lower :
      (1 / (Real.sqrt (2 * Real.pi) * σ)) *
          (1 - 1 / (4 * Real.pi ^ 2 * T ^ 2)) ≤
        ∫ θ in (-aa)..aa, Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2)) := by
    simpa [aa] using gaussian_interval_lower (σ := σ) (T := T) hσpos hTpos
  have hc1_eq : (Real.pi ^ 2 * T ^ 2 / (2 * σ ^ 2)) * (aa - (-aa)) =
      Real.pi ^ 2 * T ^ 3 / σ ^ 3 := by
    dsimp [aa]
    field_simp [hσpos.ne']
    ring
  have hc2_eq : ((4 * Real.pi * T + 4) * δ ^ ((2 : ℝ) / 3)) * (aa - (-aa)) =
      (8 * Real.pi * T ^ 2 + 8 * T) * δ ^ ((2 : ℝ) / 3) / σ := by
    dsimp [aa]
    field_simp [hσpos.ne']
    ring
  have hcentralF_re_lower :
      (1 / (Real.sqrt (2 * Real.pi) * σ)) *
          (1 - 1 / (4 * Real.pi ^ 2 * T ^ 2)) -
        Real.pi ^ 2 * T ^ 3 / σ ^ 3 -
        (8 * Real.pi * T ^ 2 + 8 * T) * δ ^ ((2 : ℝ) / 3) / σ ≤
        (∫ θ in (-aa)..aa, F θ).re := by
    rw [hre_central]
    have hmono := hmono_lower
    rw [hlow_eval, hc1_eq, hc2_eq] at hmono
    calc
      (1 / (Real.sqrt (2 * Real.pi) * σ)) *
            (1 - 1 / (4 * Real.pi ^ 2 * T ^ 2)) -
          Real.pi ^ 2 * T ^ 3 / σ ^ 3 -
          (8 * Real.pi * T ^ 2 + 8 * T) * δ ^ ((2 : ℝ) / 3) / σ
          ≤ (∫ θ in (-aa)..aa, Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * θ ^ 2))) -
              Real.pi ^ 2 * T ^ 3 / σ ^ 3 -
              (8 * Real.pi * T ^ 2 + 8 * T) * δ ^ ((2 : ℝ) / 3) / σ := by
            linarith [hGaa_lower]
      _ ≤ ∫ θ in (-aa)..aa, (F θ).re := hmono
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := hsqrt_pos2.ne'
  have hT_ge_Klog : Klog ≤ T := by
    have h := hM_log m hM_log_le
    simpa [T] using h
  have hKlog_nonneg : 0 ≤ Klog := Real.sqrt_nonneg _
  have hKlog_sq : Klog ^ 2 = 24 / (Real.sqrt (2 * Real.pi) * Real.pi ^ 2 * ε) := by
    dsimp [Klog]
    rw [Real.sq_sqrt]
    exact div_nonneg (by norm_num)
      (mul_pos (mul_pos hsqrt_pos2 (pow_pos hpi_pos 2)) hε).le
  have hT_sq_ge : 24 / (Real.sqrt (2 * Real.pi) * Real.pi ^ 2 * ε) ≤ T ^ 2 := by
    rw [← hKlog_sq]
    exact pow_le_pow_left₀ hKlog_nonneg hT_ge_Klog 2
  have hApos : 0 < Real.sqrt (2 * Real.pi) * Real.pi ^ 2 * ε :=
    mul_pos (mul_pos hsqrt_pos2 (pow_pos hpi_pos 2)) hε
  have hmain_cos_bound :
      (12 / Real.sqrt (2 * Real.pi)) * (1 / (4 * Real.pi ^ 2 * T ^ 2)) ≤ ε / 8 := by
    have hmain : 24 ≤ (Real.sqrt (2 * Real.pi) * Real.pi ^ 2 * ε) * T ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hT_sq_ge (le_of_lt hApos)
      have hleft : (Real.sqrt (2 * Real.pi) * Real.pi ^ 2 * ε) *
          (24 / (Real.sqrt (2 * Real.pi) * Real.pi ^ 2 * ε)) = 24 := by
        field_simp [ne_of_gt hApos]
      rwa [hleft] at hmul
    have hmain' : (24 : ℝ) ≤
        ε * (Real.sqrt (2 * Real.pi) * Real.pi ^ 2 * T ^ 2) := by
      calc 24 ≤ (Real.sqrt (2 * Real.pi) * Real.pi ^ 2 * ε) * T ^ 2 := hmain
        _ = ε * (Real.sqrt (2 * Real.pi) * Real.pi ^ 2 * T ^ 2) := by ring
    have hden_pos : 0 < Real.sqrt (2 * Real.pi) * Real.pi ^ 2 * T ^ 2 :=
      mul_pos (mul_pos hsqrt_pos2 (pow_pos hpi_pos 2)) (pow_pos hTpos 2)
    calc
      (12 / Real.sqrt (2 * Real.pi)) * (1 / (4 * Real.pi ^ 2 * T ^ 2))
          = 3 / (Real.sqrt (2 * Real.pi) * Real.pi ^ 2 * T ^ 2) := by
              field_simp [hsqrt_ne, hTpos.ne']
              ring
      _ ≤ ε / 8 := by
            rw [div_le_iff₀ hden_pos]
            have hEq : (ε / 8) * (Real.sqrt (2 * Real.pi) * Real.pi ^ 2 * T ^ 2) =
                (ε * (Real.sqrt (2 * Real.pi) * Real.pi ^ 2 * T ^ 2)) / 8 := by ring
            linarith
  have hm_inv_rpow : (m : ℝ) ^ (-(1 : ℝ)) = (m : ℝ)⁻¹ := by
    simpa using Real.rpow_neg_one (m : ℝ)
  have hmain_loss_bound :
      (12 / Real.sqrt (2 * Real.pi)) * (1 / (2 * (m : ℝ))) ≤ ε / 8 := by
    have hbase := hM_loss_m m hM_loss_m_le
    rw [hm_inv_rpow] at hbase
    have hcoef_nonneg : 0 ≤ 6 / Real.sqrt (2 * Real.pi) :=
      div_nonneg (by norm_num) hsqrt_pos2.le
    have hmul := mul_le_mul_of_nonneg_left hbase hcoef_nonneg
    calc
      (12 / Real.sqrt (2 * Real.pi)) * (1 / (2 * (m : ℝ)))
          = (6 / Real.sqrt (2 * Real.pi)) * (m : ℝ)⁻¹ := by
              field_simp [hsqrt_ne, hmRpos.ne']
              ring
      _ ≤ (6 / Real.sqrt (2 * Real.pi)) *
            (ε * Real.sqrt (2 * Real.pi) / 48) := hmul
      _ = ε / 8 := by
            field_simp [hsqrt_ne]
            ring
  let rT : ℝ := 1 / (4 * Real.pi ^ 2 * T ^ 2)
  have hrT_nonneg : 0 ≤ rT := by
    dsimp [rT]
    exact div_nonneg zero_le_one
      (mul_pos (mul_pos (by norm_num) (pow_pos hpi_pos 2)) (pow_pos hTpos 2)).le
  have hrT_le_one : rT ≤ 1 := by
    dsimp [rT]
    rw [div_le_one (mul_pos (mul_pos (by norm_num) (pow_pos hpi_pos 2)) (pow_pos hTpos 2))]
    have hT2 : 1 ≤ T ^ 2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hT_ge1 2
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by
      nlinarith [sq_nonneg (Real.pi - 3), hpi3]
    have hprod : (9 : ℝ) ≤ Real.pi ^ 2 * T ^ 2 := by
      calc
        (9 : ℝ) = 9 * 1 := by ring
        _ ≤ Real.pi ^ 2 * T ^ 2 :=
            mul_le_mul hpi2.le hT2 zero_le_one (by linarith [hpi2])
    have h36 : (36 : ℝ) ≤ 4 * (Real.pi ^ 2 * T ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 4)
      norm_num at h
      exact h
    have hEq : 4 * Real.pi ^ 2 * T ^ 2 = 4 * (Real.pi ^ 2 * T ^ 2) := by ring
    have hfour : (1 : ℝ) ≤ 4 * Real.pi ^ 2 * T ^ 2 := by linarith
    exact hfour
  have hinvσ_lower : (1 - 1 / (2 * (m : ℝ))) *
      (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) ≤ 1 / σ := by
    simpa [σ] using inv_sqrt_identity_variance_ge hm4
  have hmain0_lower :
      (12 / Real.sqrt (2 * Real.pi)) * (m : ℝ) ^ (-(5 : ℝ) / 2) -
          (ε / 4) * (m : ℝ) ^ (-(5 : ℝ) / 2) ≤
        (1 / (Real.sqrt (2 * Real.pi) * σ)) *
          (1 - 1 / (4 * Real.pi ^ 2 * T ^ 2)) := by
    have hstep1 : (1 / (Real.sqrt (2 * Real.pi) * σ)) * (1 - rT) =
        (1 / Real.sqrt (2 * Real.pi)) * ((1 / σ) * (1 - rT)) := by
      field_simp [hsqrt_ne, hσpos.ne']
    have hstep2 : (1 / Real.sqrt (2 * Real.pi)) *
          (((1 - 1 / (2 * (m : ℝ))) * (12 * (m : ℝ) ^ (-(5 : ℝ) / 2))) *
            (1 - rT)) ≤
        (1 / Real.sqrt (2 * Real.pi)) * ((1 / σ) * (1 - rT)) := by
      apply mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hsqrt_pos2.le)
      apply mul_le_mul_of_nonneg_right hinvσ_lower
      linarith [hrT_le_one]
    have hm52_nonneg : 0 ≤ (m : ℝ) ^ (-(5 : ℝ) / 2) :=
      Real.rpow_nonneg hmRpos.le _
    have ha_nonneg : 0 ≤ 1 / (2 * (m : ℝ)) :=
      div_nonneg zero_le_one (mul_pos (by norm_num) hmRpos).le
    have hprod_ge : 1 - 1 / (2 * (m : ℝ)) - rT ≤
        (1 - 1 / (2 * (m : ℝ))) * (1 - rT) := by
      have h_ar : 0 ≤ (1 / (2 * (m : ℝ))) * rT := mul_nonneg ha_nonneg hrT_nonneg
      nlinarith
    have hcoef_nonneg : 0 ≤ (12 / Real.sqrt (2 * Real.pi)) *
        (m : ℝ) ^ (-(5 : ℝ) / 2) :=
      mul_nonneg (div_nonneg (by norm_num) hsqrt_pos2.le) hm52_nonneg
    have hprod_le := mul_le_mul_of_nonneg_left hprod_ge hcoef_nonneg
    have hprod_le' : (12 / Real.sqrt (2 * Real.pi)) *
          (m : ℝ) ^ (-(5 : ℝ) / 2) *
          (1 - 1 / (2 * (m : ℝ)) - rT) ≤
        (1 / Real.sqrt (2 * Real.pi)) *
          (((1 - 1 / (2 * (m : ℝ))) * (12 * (m : ℝ) ^ (-(5 : ℝ) / 2))) *
            (1 - rT)) := by
      rw [show (1 / Real.sqrt (2 * Real.pi)) *
            (((1 - 1 / (2 * (m : ℝ))) * (12 * (m : ℝ) ^ (-(5 : ℝ) / 2))) *
              (1 - rT)) =
          (12 / Real.sqrt (2 * Real.pi)) * (m : ℝ) ^ (-(5 : ℝ) / 2) *
            ((1 - 1 / (2 * (m : ℝ))) * (1 - rT)) by ring]
      exact hprod_le
    have hmain_decomp :
        (12 / Real.sqrt (2 * Real.pi)) * (m : ℝ) ^ (-(5 : ℝ) / 2) *
            (1 - 1 / (2 * (m : ℝ)) - rT) =
          (12 / Real.sqrt (2 * Real.pi)) * (m : ℝ) ^ (-(5 : ℝ) / 2) -
            (12 / Real.sqrt (2 * Real.pi)) * (1 / (2 * (m : ℝ))) *
              (m : ℝ) ^ (-(5 : ℝ) / 2) -
            (12 / Real.sqrt (2 * Real.pi)) * rT *
              (m : ℝ) ^ (-(5 : ℝ) / 2) := by ring
    have hterm_a : (12 / Real.sqrt (2 * Real.pi)) * (1 / (2 * (m : ℝ))) *
          (m : ℝ) ^ (-(5 : ℝ) / 2) ≤ (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hmain_loss_bound hm52_nonneg
    have hterm_r : (12 / Real.sqrt (2 * Real.pi)) * rT *
          (m : ℝ) ^ (-(5 : ℝ) / 2) ≤ (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
      apply mul_le_mul_of_nonneg_right ?_ hm52_nonneg
      dsimp [rT]
      exact hmain_cos_bound
    rw [show (1 / (Real.sqrt (2 * Real.pi) * σ)) *
          (1 - 1 / (4 * Real.pi ^ 2 * T ^ 2)) =
        (1 / (Real.sqrt (2 * Real.pi) * σ)) * (1 - rT) from rfl]
    calc
      (12 / Real.sqrt (2 * Real.pi)) * (m : ℝ) ^ (-(5 : ℝ) / 2) -
            (ε / 4) * (m : ℝ) ^ (-(5 : ℝ) / 2)
          = (12 / Real.sqrt (2 * Real.pi)) * (m : ℝ) ^ (-(5 : ℝ) / 2) -
              (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) -
              (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by ring
      _ ≤ (12 / Real.sqrt (2 * Real.pi)) * (m : ℝ) ^ (-(5 : ℝ) / 2) -
            (12 / Real.sqrt (2 * Real.pi)) * (1 / (2 * (m : ℝ))) *
              (m : ℝ) ^ (-(5 : ℝ) / 2) -
            (12 / Real.sqrt (2 * Real.pi)) * rT *
              (m : ℝ) ^ (-(5 : ℝ) / 2) := by linarith [hterm_a, hterm_r]
      _ = (12 / Real.sqrt (2 * Real.pi)) * (m : ℝ) ^ (-(5 : ℝ) / 2) *
            (1 - 1 / (2 * (m : ℝ)) - rT) := hmain_decomp.symm
      _ ≤ (1 / Real.sqrt (2 * Real.pi)) *
            (((1 - 1 / (2 * (m : ℝ))) * (12 * (m : ℝ) ^ (-(5 : ℝ) / 2))) *
              (1 - rT)) := hprod_le'
      _ ≤ (1 / Real.sqrt (2 * Real.pi)) * ((1 / σ) * (1 - rT)) := hstep2
      _ = (1 / (Real.sqrt (2 * Real.pi) * σ)) * (1 - rT) := hstep1.symm
  have hm52_nonneg : 0 ≤ (m : ℝ) ^ (-(5 : ℝ) / 2) :=
    Real.rpow_nonneg hmRpos.le _
  have hcos_bound :
      Real.pi ^ 2 * T ^ 3 / σ ^ 3 ≤ (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
    have hcosM := hM_cos m hM_cos_le
    have hinvσ_cube : (σ⁻¹) ^ 3 ≤ (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) ^ 3 := by
      simpa [one_div] using
        pow_le_pow_left₀ (le_of_lt (one_div_pos.mpr hσpos)) hinvσ 3
    have h1 : T ^ 3 / σ ^ 3 ≤ T ^ 3 * (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) ^ 3 := by
      rw [div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_left hinvσ_cube (pow_nonneg hTnonneg 3)
    have hpow3 : ((m : ℝ) ^ (-(5 : ℝ) / 2)) ^ 3 =
        (m : ℝ) ^ (-(5 : ℝ)) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ (-(5 : ℝ) / 2)) 3]
      rw [← Real.rpow_mul hmRpos.le, ← Real.rpow_add hmRpos]
      congr 1
      ring
    have hE : Real.pi ^ 2 * T ^ 3 / σ ^ 3 =
        Real.pi ^ 2 * (T ^ 3 / σ ^ 3) := by ring
    calc
      Real.pi ^ 2 * T ^ 3 / σ ^ 3
          = Real.pi ^ 2 * (T ^ 3 / σ ^ 3) := hE
      _ ≤ Real.pi ^ 2 *
            (T ^ 3 * (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) ^ 3) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg hpi_pos.le 2)
      _ = (Real.pi ^ 2 * 1728) * (T ^ 3 * (m : ℝ) ^ (-(5 : ℝ))) *
            (m : ℝ) ^ (-(5 : ℝ) / 2) := by
            rw [mul_pow, hpow3]
            ring
      _ ≤ (Real.pi ^ 2 * 1728) *
            (ε / (8 * (Real.pi ^ 2 * 1728))) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_right ?_ hm52_nonneg
            apply mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (pow_nonneg hpi_pos.le 2) (by norm_num))
            simpa [T] using hcosM
      _ = (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
            have hdenne : Real.pi ^ 2 * 1728 ≠ 0 :=
              mul_ne_zero (pow_ne_zero 2 hpi_pos.ne') (by norm_num)
            field_simp [hdenne]
  have hcent_bound :
      (8 * Real.pi * T ^ 2 + 8 * T) * δ ^ ((2 : ℝ) / 3) / σ ≤
        (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
    have hcentM := hM_cent1 m hM_cent1_le
    have hcentM' : (1 + T ^ 2) * (m : ℝ) ^ (-(1 : ℝ) / 3) ≤
        ε / (8 * Kcent1) := by
      have h' := hcentM
      rw [show -(1 / 3 : ℝ) = -(1 : ℝ) / 3 by ring] at h'
      simpa [T] using h'
    have hm13_nonneg : 0 ≤ (m : ℝ) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_nonneg hmRpos.le _
    have hTle : T ≤ T ^ 2 := by
      calc
        T = T * 1 := by ring
        _ ≤ T * T := mul_le_mul_of_nonneg_left hT_ge1 hTnonneg
        _ = T ^ 2 := by ring
    have hA : 8 * Real.pi * T ^ 2 + 8 * T ≤ 8 * (Real.pi + 1) * T ^ 2 := by
      have h8T : 8 * T ≤ 8 * T ^ 2 := mul_le_mul_of_nonneg_left hTle (by norm_num)
      nlinarith [h8T]
    have hstep1 :
        (8 * Real.pi * T ^ 2 + 8 * T) * δ ^ ((2 : ℝ) / 3) / σ ≤
          8 * (Real.pi + 1) * T ^ 2 *
            ((5412 : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ (-(1 : ℝ) / 3)) *
            (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) := by
      rw [hδ_pow, div_eq_mul_inv]
      have hinvσ_inv : σ⁻¹ ≤ 12 * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
        simpa [one_div] using hinvσ
      have hfac_nonneg : 0 ≤ (5412 : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ (-(1 : ℝ) / 3) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) hm13_nonneg
      have hprod_nonneg : 0 ≤ 8 * (Real.pi + 1) * T ^ 2 *
          ((5412 : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ (-(1 : ℝ) / 3)) := by
        apply mul_nonneg
        · apply mul_nonneg (mul_nonneg (by norm_num) (by linarith [hpi_pos])) (sq_nonneg T)
        · exact hfac_nonneg
      calc
        (8 * Real.pi * T ^ 2 + 8 * T) *
              ((5412 : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ (-(1 : ℝ) / 3)) * σ⁻¹
            ≤ (8 * (Real.pi + 1) * T ^ 2) *
                ((5412 : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ (-(1 : ℝ) / 3)) * σ⁻¹ := by
                apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hσpos.le)
                exact mul_le_mul_of_nonneg_right hA hfac_nonneg
        _ ≤ (8 * (Real.pi + 1) * T ^ 2) *
                ((5412 : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ (-(1 : ℝ) / 3)) *
                (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) := by
                exact mul_le_mul_of_nonneg_left hinvσ_inv hprod_nonneg
    have hstep2 :
        8 * (Real.pi + 1) * T ^ 2 *
            ((5412 : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ (-(1 : ℝ) / 3)) *
            (12 * (m : ℝ) ^ (-(5 : ℝ) / 2)) =
          Kcent1 * (T ^ 2 * (m : ℝ) ^ (-(1 : ℝ) / 3)) *
            (m : ℝ) ^ (-(5 : ℝ) / 2) := by
      dsimp [Kcent1]
      ring
    have hstep3 :
        Kcent1 * (T ^ 2 * (m : ℝ) ^ (-(1 : ℝ) / 3)) *
            (m : ℝ) ^ (-(5 : ℝ) / 2) ≤
          Kcent1 * ((1 + T ^ 2) * (m : ℝ) ^ (-(1 : ℝ) / 3)) *
            (m : ℝ) ^ (-(5 : ℝ) / 2) := by
      apply mul_le_mul_of_nonneg_right ?_ hm52_nonneg
      apply mul_le_mul_of_nonneg_left ?_ hKcent1_pos.le
      have hT2_le : T ^ 2 * (m : ℝ) ^ (-(1 : ℝ) / 3) ≤
          (1 + T ^ 2) * (m : ℝ) ^ (-(1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right (by linarith) hm13_nonneg
      exact hT2_le
    have hstep4 :
        Kcent1 * ((1 + T ^ 2) * (m : ℝ) ^ (-(1 : ℝ) / 3)) *
            (m : ℝ) ^ (-(5 : ℝ) / 2) ≤
          (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
      calc
        Kcent1 * ((1 + T ^ 2) * (m : ℝ) ^ (-(1 : ℝ) / 3)) *
              (m : ℝ) ^ (-(5 : ℝ) / 2)
            ≤ Kcent1 * (ε / (8 * Kcent1)) *
                (m : ℝ) ^ (-(5 : ℝ) / 2) := by
                apply mul_le_mul_of_nonneg_right ?_ hm52_nonneg
                exact mul_le_mul_of_nonneg_left hcentM' hKcent1_pos.le
        _ = (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
                field_simp [ne_of_gt hKcent1_pos]
    exact le_trans hstep1 (le_trans (le_of_eq hstep2) (le_trans hstep3 hstep4))
  have hmain0_lower' :
      (12 / Real.sqrt (2 * Real.pi) - ε / 4) *
          (m : ℝ) ^ (-(5 : ℝ) / 2) ≤
        (1 / (Real.sqrt (2 * Real.pi) * σ)) *
          (1 - 1 / (4 * Real.pi ^ 2 * T ^ 2)) := by
    have hEq : (12 / Real.sqrt (2 * Real.pi) - ε / 4) *
        (m : ℝ) ^ (-(5 : ℝ) / 2) =
        (12 / Real.sqrt (2 * Real.pi)) * (m : ℝ) ^ (-(5 : ℝ) / 2) -
          (ε / 4) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by ring
    rw [hEq]
    exact hmain0_lower
  have hcentralF_re_bound :
      (12 / Real.sqrt (2 * Real.pi) - ε / 2) *
          (m : ℝ) ^ (-(5 : ℝ) / 2) ≤
        (∫ θ in (-aa)..aa, F θ).re := by
    have hEq : (12 / Real.sqrt (2 * Real.pi) - ε / 2) *
        (m : ℝ) ^ (-(5 : ℝ) / 2) =
        (12 / Real.sqrt (2 * Real.pi) - ε / 4) *
            (m : ℝ) ^ (-(5 : ℝ) / 2) -
          (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) -
          (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by ring
    rw [hEq]
    linarith [hmain0_lower', hcentralF_re_lower, hcos_bound, hcent_bound]
  have harc_split_perm :
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖permIntCharFun aid aid θ‖) =
        (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖permIntCharFun aid aid θ‖) +
          (∫ θ in (-bb)..(-aa), ‖permIntCharFun aid aid θ‖) +
          (∫ θ in (-aa)..aa, ‖permIntCharFun aid aid θ‖) +
          (∫ θ in aa..bb, ‖permIntCharFun aid aid θ‖) +
          (∫ θ in bb..(1 / 2 : ℝ), ‖permIntCharFun aid aid θ‖) := by
    have hint_all : ∀ p q : ℝ,
        IntervalIntegrable (fun θ : ℝ => ‖permIntCharFun aid aid θ‖)
          volume p q := fun p q =>
      (continuous_permIntCharFun aid aid).norm.intervalIntegrable p q
    have hA := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-1 / 2) (-bb)) (hint_all (-bb) (1 / 2))
    have hB := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-bb) (-aa)) (hint_all (-aa) (1 / 2))
    have hC := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-aa) aa) (hint_all aa (1 / 2))
    have hD := intervalIntegral.integral_add_adjacent_intervals
      (hint_all aa bb) (hint_all bb (1 / 2))
    rw [← hA, ← hB, ← hC, ← hD]
    ring
  have hminor_left_ae :
      ∀ᵐ θ ∂volume.restrict (Set.Icc (-1 / 2 : ℝ) (-bb)),
        ‖permIntCharFun aid aid θ‖ ≤ (m : ℝ) ^ (-(5 : ℝ)) := by
    have hae_ne : ∀ᵐ θ : ℝ, θ ≠ -bb := by
      rw [MeasureTheory.ae_iff]
      have hset : {θ : ℝ | ¬ θ ≠ -bb} = {-bb} := by ext θ; simp
      rw [hset]
      exact Real.volume_singleton
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (s := Set.Icc (-1 / 2 : ℝ) (-bb)) hae_ne] with θ hmem hne
    have hθnonpos : θ ≤ 0 := by linarith [hmem.2, hbb_pos.le]
    have hθ_abs_gt : 1 / (4 * (1 : ℝ) ^ 2 * (m : ℝ) ^ 2) < |θ| := by
      rw [abs_of_nonpos hθnonpos]
      have hlt : θ < -bb := lt_of_le_of_ne hmem.2 hne
      dsimp [bb] at hlt ⊢
      linarith
    have hθ_abs_le : |θ| ≤ 1 / 2 := by
      rw [abs_of_nonpos hθnonpos]
      linarith [hmem.1]
    exact norm_permIntCharFun_le_minor hm4 aid aid (hminor θ hθ_abs_gt hθ_abs_le)
  have hminor_right_ae :
      ∀ᵐ θ ∂volume.restrict (Set.Icc bb (1 / 2 : ℝ)),
        ‖permIntCharFun aid aid θ‖ ≤ (m : ℝ) ^ (-(5 : ℝ)) := by
    have hae_ne : ∀ᵐ θ : ℝ, θ ≠ bb := by
      rw [MeasureTheory.ae_iff]
      have hset : {θ : ℝ | ¬ θ ≠ bb} = {bb} := by ext θ; simp
      rw [hset]
      exact Real.volume_singleton
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (s := Set.Icc bb (1 / 2 : ℝ)) hae_ne] with θ hmem hne
    have hθnonneg : 0 ≤ θ := by linarith [hmem.1, hbb_pos.le]
    have hθ_abs_gt : 1 / (4 * (1 : ℝ) ^ 2 * (m : ℝ) ^ 2) < |θ| := by
      rw [abs_of_nonneg hθnonneg]
      have hlt : bb < θ := lt_of_le_of_ne hmem.1 (Ne.symm hne)
      dsimp [bb] at hlt ⊢
      linarith
    have hθ_abs_le : |θ| ≤ 1 / 2 := by
      rw [abs_of_nonneg hθnonneg]
      linarith [hmem.2]
    exact norm_permIntCharFun_le_minor hm4 aid aid (hminor θ hθ_abs_gt hθ_abs_le)
  have hC5_nonneg : 0 ≤ (m : ℝ) ^ (-(5 : ℝ)) := Real.rpow_nonneg hmRpos.le _
  have hminor_left :
      (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖permIntCharFun aid aid θ‖) ≤
        (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) := by
    have hlen : (-1 / 2 : ℝ) ≤ -bb := by linarith [hbb_le_half]
    have h := intervalIntegral_norm_le_of_ae hlen (continuous_permIntCharFun aid aid)
      hC5_nonneg hminor_left_ae
    calc
      (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖permIntCharFun aid aid θ‖)
          ≤ (m : ℝ) ^ (-(5 : ℝ)) * ((-bb) - (-1 / 2)) := h
      _ = (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) := by ring
  have hminor_right :
      (∫ θ in bb..(1 / 2 : ℝ), ‖permIntCharFun aid aid θ‖) ≤
        (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) := by
    have h := intervalIntegral_norm_le_of_ae hbb_le_half
      (continuous_permIntCharFun aid aid) hC5_nonneg hminor_right_ae
    exact h
  have hminor_total :
      (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖permIntCharFun aid aid θ‖) +
        (∫ θ in bb..(1 / 2 : ℝ), ‖permIntCharFun aid aid θ‖) ≤
        (m : ℝ) ^ (-(5 : ℝ)) := by
    have hsum_le :
        (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖permIntCharFun aid aid θ‖) +
          (∫ θ in bb..(1 / 2 : ℝ), ‖permIntCharFun aid aid θ‖) ≤
          (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) +
            (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) :=
      add_le_add hminor_left hminor_right
    have h2 : 2 * (1 / 2 - bb) ≤ 1 := by linarith [hbb_pos.le]
    calc
      (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖permIntCharFun aid aid θ‖) +
          (∫ θ in bb..(1 / 2 : ℝ), ‖permIntCharFun aid aid θ‖)
          ≤ (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) +
              (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) := hsum_le
      _ = 2 * (m : ℝ) ^ (-(5 : ℝ)) * (1 / 2 - bb) := by ring
      _ = (m : ℝ) ^ (-(5 : ℝ)) * (2 * (1 / 2 - bb)) := by ring
      _ ≤ (m : ℝ) ^ (-(5 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left h2 hC5_nonneg
      _ = (m : ℝ) ^ (-(5 : ℝ)) := by ring
  have hpow5_split : (m : ℝ) ^ (-(5 : ℝ)) =
      (m : ℝ) ^ (-(5 : ℝ) / 2) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
    rw [← Real.rpow_add hmRpos]
    congr 1
    norm_num
  have hminor_bound :
      (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖permIntCharFun aid aid θ‖) +
        (∫ θ in bb..(1 / 2 : ℝ), ‖permIntCharFun aid aid θ‖) ≤
        (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
    have hM := hM_minor m hM_minor_le
    have hM' : (m : ℝ) ^ (-(5 : ℝ) / 2) ≤ ε / 8 := by
      have h' := hM
      rw [show -(5 / 2 : ℝ) = -(5 : ℝ) / 2 by ring] at h'
      exact h'
    have h1 : (m : ℝ) ^ (-(5 : ℝ)) ≤
        (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
      rw [hpow5_split]
      exact mul_le_mul_of_nonneg_right hM' hm52_nonneg
    exact le_trans hminor_total h1
  have hinter_pt : ∀ θ : ℝ, |θ| ≤ bb → aa ≤ |θ| →
      ‖permIntCharFun aid aid θ‖ ≤ (m : ℝ)⁻¹ := by
    intro θ hθhigh hθlow
    have hint := norm_permIntCharFun_le_intermediate hm4 (1 : ℝ) (by norm_num)
      aid aid ha_range ha_range (by simpa [bb] using hθhigh)
    have hθ_sq : T ^ 2 ≤ permIntVariance aid aid * θ ^ 2 := by
      have h1 : T ≤ σ * |θ| := by
        calc
          T = (T / σ) * σ := by field_simp [hσpos.ne']
          _ = aa * σ := by dsimp [aa]
          _ ≤ |θ| * σ := mul_le_mul_of_nonneg_right hθlow hσpos.le
          _ = σ * |θ| := by ring
      have h2 : T ^ 2 ≤ (σ * |θ|) ^ 2 := by
        nlinarith [h1, hTnonneg, mul_nonneg hσpos.le (abs_nonneg θ)]
      have h3 : (σ * |θ|) ^ 2 = permIntVariance aid aid * θ ^ 2 := by
        dsimp [σ]
        rw [mul_pow, sq_abs, Real.sq_sqrt hσ2pos.le]
      linarith
    have hexp_le : Real.exp (-(2 * roosConst) * permIntVariance aid aid * θ ^ 2) ≤ (m : ℝ)⁻¹ := by
      have hroos_T : 1 ≤ 2 * roosConst * T := by
        have h1 : 1 / (2 * roosConst) ≤ T := by simpa [T] using hM_roos m hM_roos_le
        have h2 : 0 < 2 * roosConst := mul_pos (by norm_num) roosConst_pos
        have h3 := mul_le_mul_of_nonneg_left h1 h2.le
        rwa [mul_one_div_cancel h2.ne'] at h3
      have hmono : -(2 * roosConst) * permIntVariance aid aid * θ ^ 2 ≤ -T := by
        have h1 : T ≤ 2 * roosConst * T ^ 2 := by nlinarith [hroos_T, hTnonneg]
        have h2 : 2 * roosConst * T ^ 2 ≤ 2 * roosConst * (permIntVariance aid aid * θ ^ 2) :=
          mul_le_mul_of_nonneg_left hθ_sq (by linarith [roosConst_pos])
        linarith
      calc
        Real.exp (-(2 * roosConst) * permIntVariance aid aid * θ ^ 2)
            ≤ Real.exp (-T) := Real.exp_le_exp.mpr hmono
        _ = (m : ℝ)⁻¹ := by
              dsimp [T]
              rw [Real.exp_neg, Real.exp_log hmRpos]
    exact le_trans hint hexp_le
  have hinter_left :
      (∫ θ in (-bb)..(-aa), ‖permIntCharFun aid aid θ‖) ≤
        (m : ℝ)⁻¹ * (bb - aa) := by
    have hle : (-bb : ℝ) ≤ -aa := by linarith [haa_le_bb]
    have hpt : ∀ θ ∈ Set.Icc (-bb) (-aa),
        ‖permIntCharFun aid aid θ‖ ≤ (m : ℝ)⁻¹ := by
      intro θ hθ
      have hθnonpos : θ ≤ 0 := by linarith [hθ.2, haa_pos.le]
      have hθabs_high : |θ| ≤ bb := by
        rw [abs_of_nonpos hθnonpos]
        linarith [hθ.1]
      have hθabs_low : aa ≤ |θ| := by
        rw [abs_of_nonpos hθnonpos]
        linarith [hθ.2]
      exact hinter_pt θ hθabs_high hθabs_low
    have h := intervalIntegral_norm_le_const_of_forall hle
      (continuous_permIntCharFun aid aid) (inv_nonneg.mpr hmRpos.le) hpt
    calc
      (∫ θ in (-bb)..(-aa), ‖permIntCharFun aid aid θ‖)
          ≤ (m : ℝ)⁻¹ * ((-aa) - (-bb)) := h
      _ = (m : ℝ)⁻¹ * (bb - aa) := by ring
  have hinter_right :
      (∫ θ in aa..bb, ‖permIntCharFun aid aid θ‖) ≤
        (m : ℝ)⁻¹ * (bb - aa) := by
    have hpt : ∀ θ ∈ Set.Icc aa bb,
        ‖permIntCharFun aid aid θ‖ ≤ (m : ℝ)⁻¹ := by
      intro θ hθ
      have hθnonneg : 0 ≤ θ := by linarith [hθ.1, haa_pos.le]
      have hθabs_high : |θ| ≤ bb := by
        rw [abs_of_nonneg hθnonneg]
        linarith [hθ.2]
      have hθabs_low : aa ≤ |θ| := by
        rw [abs_of_nonneg hθnonneg]
        linarith [hθ.1]
      exact hinter_pt θ hθabs_high hθabs_low
    have h := intervalIntegral_norm_le_const_of_forall haa_le_bb
      (continuous_permIntCharFun aid aid) (inv_nonneg.mpr hmRpos.le) hpt
    exact h
  have hinter_bound :
      (∫ θ in (-bb)..(-aa), ‖permIntCharFun aid aid θ‖) +
        (∫ θ in aa..bb, ‖permIntCharFun aid aid θ‖) ≤
        (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
    have hsum_le :
        (∫ θ in (-bb)..(-aa), ‖permIntCharFun aid aid θ‖) +
          (∫ θ in aa..bb, ‖permIntCharFun aid aid θ‖) ≤
          (m : ℝ)⁻¹ * (bb - aa) + (m : ℝ)⁻¹ * (bb - aa) :=
      add_le_add hinter_left hinter_right
    have hbb_minus : bb - aa ≤ bb := by linarith [haa_pos.le]
    have h1 : (m : ℝ)⁻¹ * (bb - aa) + (m : ℝ)⁻¹ * (bb - aa) ≤
        2 * ((m : ℝ)⁻¹ * bb) := by
      have hmul := mul_le_mul_of_nonneg_left hbb_minus (inv_nonneg.mpr hmRpos.le)
      linarith
    have hm3r : (m : ℝ) ^ (-(3 : ℝ)) = ((m : ℝ) ^ 3)⁻¹ := by
      rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hmRpos.le, Real.rpow_natCast]
    have h2 : 2 * ((m : ℝ)⁻¹ * bb) = (1 / 2) * (m : ℝ) ^ (-(3 : ℝ)) := by
      rw [hm3r]
      dsimp [bb]
      field_simp [hmRpos.ne']
      ring
    have h3 : (1 / 2) * (m : ℝ) ^ (-(3 : ℝ)) ≤
        (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
      have hM := hM_inter m hM_inter_le
      have hM' : (m : ℝ) ^ (-(1 : ℝ) / 2) ≤ ε / 4 := by
        have h' := hM
        rw [show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring] at h'
        exact h'
      have hpow : (m : ℝ) ^ (-(3 : ℝ)) =
          (m : ℝ) ^ (-(5 : ℝ) / 2) * (m : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_add hmRpos]
        congr 1
        norm_num
      have hcoef_nonneg : 0 ≤ (1 / 2) * (m : ℝ) ^ (-(5 : ℝ) / 2) :=
        mul_nonneg (by norm_num) hm52_nonneg
      have hmul := mul_le_mul_of_nonneg_left hM' hcoef_nonneg
      calc
        (1 / 2) * (m : ℝ) ^ (-(3 : ℝ))
            = ((1 / 2) * (m : ℝ) ^ (-(5 : ℝ) / 2)) *
                (m : ℝ) ^ (-(1 : ℝ) / 2) := by
                rw [hpow]
                ring
        _ ≤ ((1 / 2) * (m : ℝ) ^ (-(5 : ℝ) / 2)) * (ε / 4) := hmul
        _ = (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by ring
    calc
      (∫ θ in (-bb)..(-aa), ‖permIntCharFun aid aid θ‖) +
          (∫ θ in aa..bb, ‖permIntCharFun aid aid θ‖)
          ≤ (m : ℝ)⁻¹ * (bb - aa) + (m : ℝ)⁻¹ * (bb - aa) := hsum_le
      _ ≤ 2 * ((m : ℝ)⁻¹ * bb) := h1
      _ = (1 / 2) * (m : ℝ) ^ (-(3 : ℝ)) := h2
      _ ≤ (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := h3
  let I1 : ℂ := ∫ θ in (-1 / 2 : ℝ)..(-bb), F θ
  let I2 : ℂ := ∫ θ in (-bb)..(-aa), F θ
  let I4 : ℂ := ∫ θ in aa..bb, F θ
  let I5 : ℂ := ∫ θ in bb..(1 / 2 : ℝ), F θ
  let outside : ℂ := I1 + I2 + I4 + I5
  have hfactor_norm_exp_zero : ∀ θ : ℝ,
      ‖Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (x0 : ℂ)))‖ = 1 := by
    intro θ
    have harg : -(2 * Real.pi * Complex.I * (θ : ℂ) * (x0 : ℂ)) =
        Complex.I * ((-(2 * Real.pi * θ * (x0 : ℝ)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_I_mul_ofReal]
  have hF_norm_aux : ∀ θ : ℝ,
      ‖F θ‖ = ‖permIntCharFun aid aid θ‖ := by
    intro θ
    dsimp [F]
    rw [norm_mul, hfactor_norm_exp_zero θ, one_mul]
  have hF_split :
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F θ) =
        (∫ θ in (-1 / 2 : ℝ)..(-bb), F θ) +
          (∫ θ in (-bb)..(-aa), F θ) +
          (∫ θ in (-aa)..aa, F θ) +
          (∫ θ in aa..bb, F θ) +
          (∫ θ in bb..(1 / 2 : ℝ), F θ) := by
    have hint_all : ∀ p q : ℝ, IntervalIntegrable F volume p q :=
      fun p q => hF_cont.intervalIntegrable p q
    have hA := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-1 / 2) (-bb)) (hint_all (-bb) (1 / 2))
    have hB := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-bb) (-aa)) (hint_all (-aa) (1 / 2))
    have hC := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-aa) aa) (hint_all aa (1 / 2))
    have hD := intervalIntegral.integral_add_adjacent_intervals
      (hint_all aa bb) (hint_all bb (1 / 2))
    rw [← hA, ← hB, ← hC, ← hD]
    ring
  have hF_split_ce :
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F θ) =
        (∫ θ in (-aa)..aa, F θ) + outside := by
    rw [hF_split]
    dsimp [outside, I1, I2, I4, I5]
    ring
  have hatom_eq : permIntAtomProb aid aid x0 =
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F θ).re := by
    simpa [F] using permIntAtomProb_eq_integral aid aid x0
  have hatom_eq' : permIntAtomProb aid aid x0 =
      (∫ θ in (-aa)..aa, F θ).re + outside.re := by
    rw [hatom_eq, hF_split_ce, Complex.add_re]
  have hI1_int : ‖I1‖ ≤ ∫ θ in (-1 / 2 : ℝ)..(-bb), ‖F θ‖ := by
    dsimp [I1]
    exact intervalIntegral.norm_integral_le_integral_norm (by linarith [hbb_le_half])
  have hI5_int : ‖I5‖ ≤ ∫ θ in bb..(1 / 2 : ℝ), ‖F θ‖ := by
    dsimp [I5]
    exact intervalIntegral.norm_integral_le_integral_norm hbb_le_half
  have hI2_int : ‖I2‖ ≤ ∫ θ in (-bb)..(-aa), ‖F θ‖ := by
    dsimp [I2]
    exact intervalIntegral.norm_integral_le_integral_norm (by linarith : (-bb : ℝ) ≤ -aa)
  have hI4_int : ‖I4‖ ≤ ∫ θ in aa..bb, ‖F θ‖ := by
    dsimp [I4]
    exact intervalIntegral.norm_integral_le_integral_norm haa_le_bb
  have hI1_eq : (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖F θ‖) =
      ∫ θ in (-1 / 2 : ℝ)..(-bb), ‖permIntCharFun aid aid θ‖ := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact hF_norm_aux θ
  have hI5_eq : (∫ θ in bb..(1 / 2 : ℝ), ‖F θ‖) =
      ∫ θ in bb..(1 / 2 : ℝ), ‖permIntCharFun aid aid θ‖ := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact hF_norm_aux θ
  have hI2_eq : (∫ θ in (-bb)..(-aa), ‖F θ‖) =
      ∫ θ in (-bb)..(-aa), ‖permIntCharFun aid aid θ‖ := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact hF_norm_aux θ
  have hI4_eq : (∫ θ in aa..bb, ‖F θ‖) =
      ∫ θ in aa..bb, ‖permIntCharFun aid aid θ‖ := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact hF_norm_aux θ
  have hout_norm_le : ‖outside‖ ≤ ‖I1‖ + ‖I2‖ + ‖I4‖ + ‖I5‖ := by
    dsimp [outside]
    have hA := norm_add_le (I1 + I2 + I4) I5
    have hB := norm_add_le (I1 + I2) I4
    have hC := norm_add_le I1 I2
    linarith
  have hout_bound : ‖outside‖ ≤ (ε / 4) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
    have hsum1 : ‖I1‖ + ‖I5‖ ≤ (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
      calc
        ‖I1‖ + ‖I5‖
            ≤ (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖F θ‖) +
                (∫ θ in bb..(1 / 2 : ℝ), ‖F θ‖) := add_le_add hI1_int hI5_int
        _ = (∫ θ in (-1 / 2 : ℝ)..(-bb), ‖permIntCharFun aid aid θ‖) +
              (∫ θ in bb..(1 / 2 : ℝ), ‖permIntCharFun aid aid θ‖) := by
                rw [hI1_eq, hI5_eq]
        _ ≤ (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := hminor_bound
    have hsum2 : ‖I2‖ + ‖I4‖ ≤ (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
      calc
        ‖I2‖ + ‖I4‖
            ≤ (∫ θ in (-bb)..(-aa), ‖F θ‖) +
                (∫ θ in aa..bb, ‖F θ‖) := add_le_add hI2_int hI4_int
        _ = (∫ θ in (-bb)..(-aa), ‖permIntCharFun aid aid θ‖) +
              (∫ θ in aa..bb, ‖permIntCharFun aid aid θ‖) := by
                rw [hI2_eq, hI4_eq]
        _ ≤ (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) := hinter_bound
    have hEq : (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) +
        (ε / 8) * (m : ℝ) ^ (-(5 : ℝ) / 2) =
        (ε / 4) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by ring
    linarith [hout_norm_le, hsum1, hsum2, hEq]
  have hfinal_ge :
      (12 / Real.sqrt (2 * Real.pi) - ε / 2) *
          (m : ℝ) ^ (-(5 : ℝ) / 2) -
        (ε / 4) * (m : ℝ) ^ (-(5 : ℝ) / 2) ≤
        permIntAtomProb aid aid x0 := by
    rw [hatom_eq']
    have hre_lower : -‖outside‖ ≤ outside.re := by
      have h := Complex.abs_re_le_norm outside
      exact (abs_le.mp h).1
    calc
      (12 / Real.sqrt (2 * Real.pi) - ε / 2) *
            (m : ℝ) ^ (-(5 : ℝ) / 2) -
          (ε / 4) * (m : ℝ) ^ (-(5 : ℝ) / 2)
          ≤ (∫ θ in (-aa)..aa, F θ).re - ‖outside‖ := by
              linarith [hcentralF_re_bound, hout_bound]
      _ ≤ (∫ θ in (-aa)..aa, F θ).re + outside.re := by linarith [hre_lower]
  have hleft_eq :
      (12 / Real.sqrt (2 * Real.pi) - ε / 2) *
          (m : ℝ) ^ (-(5 : ℝ) / 2) -
        (ε / 4) * (m : ℝ) ^ (-(5 : ℝ) / 2) =
      (12 / Real.sqrt (2 * Real.pi) - 3 * ε / 4) *
        (m : ℝ) ^ (-(5 : ℝ) / 2) := by ring
  have hprob_ge :
      (12 / Real.sqrt (2 * Real.pi) - 3 * ε / 4) *
          (m : ℝ) ^ (-(5 : ℝ) / 2) ≤
        permIntAtomProb aid aid x0 := by
    rw [← hleft_eq]
    exact hfinal_ge
  have htarget_le :
      (12 / Real.sqrt (2 * Real.pi) - ε) *
          (m : ℝ) ^ (-(5 : ℝ) / 2) ≤
        (12 / Real.sqrt (2 * Real.pi) - 3 * ε / 4) *
          (m : ℝ) ^ (-(5 : ℝ) / 2) := by
    apply mul_le_mul_of_nonneg_right ?_ hm52_nonneg
    linarith [hε]
  exact ⟨x0, le_trans htarget_le hprob_ge⟩

#print axioms permInt_variance_lower
#print axioms permIntAtomProb_eq_integral
#print axioms lemma_C4_upper_from_minor
#print axioms lemma_C4_lower_bound_from_minor

end

end PermAnticoncentration
