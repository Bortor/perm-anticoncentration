module

public import PermAnticoncentration.FreimanIso

@[expose] public section

open scoped BigOperators
open scoped Classical
open scoped Pointwise

namespace PermAnticoncentration

noncomputable section

set_option maxHeartbeats 4000000

/-! ## Character sums on `ZMod p` -/

private lemma stdAddChar_val_eq {N : ℕ} [NeZero N] (z : ZMod N) :
    ZMod.stdAddChar z =
      Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℝ) / (N : ℝ))) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  have hcast : ((z.val : ℕ) : ZMod N) = ((z.val : ℤ) : ZMod N) := by
    norm_num
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private lemma stdAddChar_norm {N : ℕ} [NeZero N] (z : ZMod N) :
    ‖ZMod.stdAddChar z‖ = 1 := by
  rw [stdAddChar_val_eq]
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((z.val : ℝ) / (N : ℝ)) =
      (((2 * Real.pi * ((z.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma stdAddChar_conj_eq_neg {N : ℕ} [NeZero N] (z : ZMod N) :
    (starRingEnd ℂ) (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  have hnorm := stdAddChar_norm z
  have hinv : (ZMod.stdAddChar z)⁻¹ = (starRingEnd ℂ) (ZMod.stdAddChar z) :=
    Complex.inv_eq_conj hnorm
  rw [← hinv]
  exact (AddChar.map_neg_eq_inv (ZMod.stdAddChar (N := N)) z).symm

private lemma sum_stdAddChar_mul_eq (N : ℕ) [NeZero N] (a : ZMod N) :
    (∑ t : ZMod N, ZMod.stdAddChar (t * a)) =
      if a = 0 then (N : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := N)) a
    (ZMod.isPrimitive_stdAddChar N)
  simpa [ZMod.card] using h

private lemma stdAddChar_finset_sum {N : ℕ} [NeZero N] {ι : Type*}
    (s : Finset ι) (f : ι → ZMod N) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma stdAddChar_univ_sum {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (f : ι → ZMod N) :
    ZMod.stdAddChar (∑ i : ι, f i) = ∏ i : ι, ZMod.stdAddChar (f i) := by
  simpa using stdAddChar_finset_sum (Finset.univ : Finset ι) f

private lemma stdAddChar_sub {N : ℕ} [NeZero N] (a b : ZMod N) :
    ZMod.stdAddChar (a - b) =
      ZMod.stdAddChar a * (starRingEnd ℂ) (ZMod.stdAddChar b) := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, ← stdAddChar_conj_eq_neg]

private lemma stdAddChar_re_eq_cos {N : ℕ} [NeZero N] (z : ZMod N) :
    (ZMod.stdAddChar z).re =
      Real.cos (2 * Real.pi * (z.val : ℝ) / (N : ℝ)) := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((z.val : ℝ) / (N : ℝ)) =
      (((2 * Real.pi * (z.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [stdAddChar_val_eq, harg, Complex.exp_ofReal_mul_I_re]

private lemma stdAddChar_normSq {N : ℕ} [NeZero N] (z : ZMod N) :
    Complex.normSq (ZMod.stdAddChar z) = 1 := by
  rw [Complex.normSq_eq_norm_sq, stdAddChar_norm]
  norm_num

/-! ## The Bernoulli Fourier kernel -/

/-- The average of the two values `1` and `χ(r b_i)` (i.e. average over `ξ_i ∈ {0,1}`). -/
private noncomputable def charAvg {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (i : Fin m) (r : ZMod p) : ℂ :=
  (1 + ZMod.stdAddChar (r * b i)) / 2

private noncomputable def phiNormSq {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (i : Fin m) (r : ZMod p) : ℝ :=
  Complex.normSq (charAvg b i r)

private noncomputable def PhiE {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (r : ZMod p) : ℝ :=
  ∑ i : Fin m, (1 - phiNormSq b i r)

private noncomputable def boolProb {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (y : ZMod p) : ℝ :=
  ((Finset.univ.filter fun η : Fin m → Bool =>
      (∑ i : Fin m, if η i then b i else 0) = y).card : ℝ) / (2 : ℝ) ^ m

private lemma charAvg_zero {p m : ℕ} [NeZero p] (b : Fin m → ZMod p) (i : Fin m) :
    charAvg b i 0 = 1 := by
  unfold charAvg
  rw [zero_mul, AddChar.map_zero_eq_one]
  norm_num

private lemma charAvg_norm_le_one {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (i : Fin m) (r : ZMod p) : ‖charAvg b i r‖ ≤ 1 := by
  unfold charAvg
  have h := norm_add_le (1 : ℂ) (ZMod.stdAddChar (r * b i))
  have h2 := stdAddChar_norm (r * b i)
  rw [norm_div]
  have h2' : ‖(2 : ℂ)‖ = 2 := by norm_num
  have h1 : ‖(1 : ℂ) + ZMod.stdAddChar (r * b i)‖ ≤ 2 := by
    calc ‖(1 : ℂ) + ZMod.stdAddChar (r * b i)‖
        ≤ ‖(1 : ℂ)‖ + ‖ZMod.stdAddChar (r * b i)‖ := norm_add_le _ _
      _ = 2 := by rw [norm_one, h2]; norm_num
  rw [h2']
  linarith

private lemma phiNormSq_nonneg {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (i : Fin m) (r : ZMod p) : 0 ≤ phiNormSq b i r := by
  unfold phiNormSq
  exact Complex.normSq_nonneg _

private lemma phiNormSq_le_one {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (i : Fin m) (r : ZMod p) : phiNormSq b i r ≤ 1 := by
  unfold phiNormSq
  rw [Complex.normSq_eq_norm_sq]
  have h := charAvg_norm_le_one b i r
  have h0 : 0 ≤ ‖charAvg b i r‖ := norm_nonneg _
  nlinarith [pow_le_pow_left₀ h0 h 2]

private lemma PhiE_nonneg {p m : ℕ} [NeZero p] (b : Fin m → ZMod p) (r : ZMod p) :
    0 ≤ PhiE b r := by
  unfold PhiE
  apply Finset.sum_nonneg
  intro i _
  linarith [phiNormSq_le_one b i r]

private lemma PhiE_zero {p m : ℕ} [NeZero p] (b : Fin m → ZMod p) :
    PhiE b 0 = 0 := by
  unfold PhiE phiNormSq
  simp [charAvg_zero]

private lemma two_phiNormSq_eq {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (i : Fin m) (r : ZMod p) :
    2 * phiNormSq b i r = 1 + (ZMod.stdAddChar (r * b i)).re := by
  unfold phiNormSq charAvg
  set χ : ℂ := ZMod.stdAddChar (r * b i) with hχ
  have hns : χ.re * χ.re + χ.im * χ.im = 1 := by
    have h := stdAddChar_normSq (r * b i)
    rw [← hχ, Complex.normSq_apply] at h
    exact h
  have hre : (((1 + χ) / 2 : ℂ)).re = (1 + χ.re) / 2 := by simp
  have him : (((1 + χ) / 2 : ℂ)).im = χ.im / 2 := by simp
  rw [Complex.normSq_apply, hre, him]
  nlinarith

private lemma one_sub_phiNormSq_eq {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (i : Fin m) (r : ZMod p) :
    1 - phiNormSq b i r =
      (1 / 4 : ℝ) * ‖ZMod.stdAddChar (r * b i) - 1‖ ^ 2 := by
  have h2 := two_phiNormSq_eq b i r
  have hns : Complex.normSq (ZMod.stdAddChar (r * b i) - 1) =
      2 - 2 * (ZMod.stdAddChar (r * b i)).re := by
    rw [Complex.normSq_sub, Complex.normSq_one, stdAddChar_normSq]
    simp
    ring
  rw [Complex.normSq_eq_norm_sq] at hns
  nlinarith

private noncomputable def cosVal (p : ℕ) [NeZero p] (z : ZMod p) : ℝ :=
  Real.cos (2 * Real.pi * (z.val : ℝ) / (p : ℝ))

private lemma cosVal_eq_re {p : ℕ} [NeZero p] (z : ZMod p) :
    cosVal p z = (ZMod.stdAddChar z).re := by
  rw [cosVal, stdAddChar_re_eq_cos]

private lemma ofReal_cosVal {p : ℕ} [NeZero p] (z : ZMod p) :
    (cosVal p z : ℂ) =
      (ZMod.stdAddChar z + ZMod.stdAddChar (-z)) / 2 := by
  rw [cosVal_eq_re, Complex.re_eq_add_conj]
  rw [stdAddChar_conj_eq_neg]

private noncomputable def cosSum {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (r : ZMod p) : ℝ :=
  ∑ i : Fin m, cosVal p (r * b i)

private lemma cosSum_eq {p m : ℕ} [NeZero p] (b : Fin m → ZMod p) (r : ZMod p) :
    cosSum b r = (m : ℝ) - 2 * PhiE b r := by
  unfold cosSum PhiE
  have hterm : ∀ i : Fin m,
      cosVal p (r * b i) = 1 - 2 * (1 - phiNormSq b i r) := by
    intro i
    rw [cosVal_eq_re]
    have h2 := two_phiNormSq_eq b i r
    linarith
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  have hsum : (∑ i : Fin m, (1 : ℝ)) = (m : ℝ) := by simp
  have hmul : (∑ i : Fin m, 2 * (1 - phiNormSq b i r)) =
      2 * ∑ i : Fin m, (1 - phiNormSq b i r) := by
    rw [Finset.mul_sum]
  rw [hsum, hmul]

/-! ## Fourier inversion for the Bernoulli sum -/

private lemma boolProb_eq_fourier {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (y : ZMod p) :
    ((boolProb b y : ℝ) : ℂ) =
      ((p : ℂ)⁻¹) * ∑ r : ZMod p, ZMod.stdAddChar (-(r * y)) *
        ∏ i : Fin m, charAvg b i r := by
  classical
  let F : Finset (Fin m → Bool) :=
    Finset.univ.filter fun η : Fin m → Bool =>
      (∑ i : Fin m, if η i then b i else 0) = y
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  have h2C : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hFsum : (F.card : ℂ) = ∑ η : Fin m → Bool,
      (if (∑ i : Fin m, if η i then b i else 0) = y then (1 : ℂ) else 0) := by
    have h := Finset.sum_boole (R := ℂ)
      (fun η : Fin m → Bool => (∑ i : Fin m, if η i then b i else 0) = y)
      (Finset.univ : Finset (Fin m → Bool))
    rw [← h]
  have hind : ∀ η : Fin m → Bool,
      (if (∑ i : Fin m, if η i then b i else 0) = y then (1 : ℂ) else 0) =
        ((p : ℂ)⁻¹) * ∑ r : ZMod p,
          ZMod.stdAddChar (r * ((∑ i : Fin m, if η i then b i else 0) - y)) := by
    intro η
    let a : ZMod p := (∑ i : Fin m, if η i then b i else 0) - y
    have hsum := sum_stdAddChar_mul_eq p a
    by_cases h : (∑ i : Fin m, if η i then b i else 0) = y
    · have ha : a = 0 := sub_eq_zero.mpr h
      rw [if_pos h, hsum, if_pos ha]
      field_simp [hpC]
    · have ha : a ≠ 0 := fun hz => h (sub_eq_zero.mp hz)
      rw [if_neg h, hsum, if_neg ha]
      simp
  have hcomplex : (F.card : ℂ) =
      ((p : ℂ)⁻¹) * ∑ r : ZMod p, ZMod.stdAddChar (-(r * y)) *
        ∏ i : Fin m, (1 + ZMod.stdAddChar (r * b i)) := by
    rw [hFsum]
    calc
      (∑ η : Fin m → Bool,
          (if (∑ i : Fin m, if η i then b i else 0) = y then (1 : ℂ) else 0))
          = ∑ η : Fin m → Bool, ((p : ℂ)⁻¹) * ∑ r : ZMod p,
              ZMod.stdAddChar (r * ((∑ i : Fin m, if η i then b i else 0) - y)) := by
            apply Finset.sum_congr rfl
            intro η _
            exact hind η
      _ = ((p : ℂ)⁻¹) * ∑ η : Fin m → Bool, ∑ r : ZMod p,
              ZMod.stdAddChar (r * ((∑ i : Fin m, if η i then b i else 0) - y)) := by
            rw [← Finset.mul_sum]
      _ = ((p : ℂ)⁻¹) * ∑ r : ZMod p, ∑ η : Fin m → Bool,
              ZMod.stdAddChar (r * ((∑ i : Fin m, if η i then b i else 0) - y)) := by
            congr 1
            rw [Finset.sum_comm]
      _ = ((p : ℂ)⁻¹) * ∑ r : ZMod p, ZMod.stdAddChar (-(r * y)) *
            ∏ i : Fin m, (1 + ZMod.stdAddChar (r * b i)) := by
            congr 1
            apply Finset.sum_congr rfl
            intro r _
            have hterm : ∀ η : Fin m → Bool,
                ZMod.stdAddChar (r * ((∑ i : Fin m, if η i then b i else 0) - y)) =
                  ZMod.stdAddChar (-(r * y)) *
                    ∏ i : Fin m, ZMod.stdAddChar (r * (if η i then b i else 0)) := by
              intro η
              have harg : r * ((∑ i : Fin m, if η i then b i else 0) - y) =
                  -(r * y) + ∑ i : Fin m, r * (if η i then b i else 0) := by
                rw [mul_sub, Finset.mul_sum]
                ring
              rw [harg, AddChar.map_add_eq_mul,
                stdAddChar_univ_sum (fun i : Fin m => r * (if η i then b i else 0))]
            simp_rw [hterm]
            rw [← Finset.mul_sum]
            congr 1
            -- sum over Boolean functions factors
            have hprod : (∑ η : Fin m → Bool,
                ∏ i : Fin m, ZMod.stdAddChar (r * (if η i then b i else 0))) =
                ∏ i : Fin m, (ZMod.stdAddChar (0 : ZMod p) +
                  ZMod.stdAddChar (r * b i)) := by
              rw [← Fintype.prod_sum
                (f := fun (i : Fin m) (b0 : Bool) =>
                  ZMod.stdAddChar (r * (if b0 then b i else 0)))]
              simp [add_comm]
            rw [hprod]
            simp
  have hprod_eq : ∀ r : ZMod p,
      (∏ i : Fin m, (1 + ZMod.stdAddChar (r * b i))) =
        (2 : ℂ) ^ m * ∏ i : Fin m, charAvg b i r := by
    intro r
    have hfactor : ∀ i : Fin m,
        (1 + ZMod.stdAddChar (r * b i)) = (2 : ℂ) * charAvg b i r := by
      intro i
      unfold charAvg
      field_simp
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hcast : ((boolProb b y : ℝ) : ℂ) = (F.card : ℂ) / (2 : ℂ) ^ m := by
    unfold boolProb
    push_cast
    rfl
  rw [hcast, hcomplex]
  simp_rw [hprod_eq]
  have hsumfactor : (∑ r : ZMod p, ZMod.stdAddChar (-(r * y)) *
      ((2 : ℂ) ^ m * ∏ i : Fin m, charAvg b i r)) =
      (2 : ℂ) ^ m * ∑ r : ZMod p,
        ZMod.stdAddChar (-(r * y)) * ∏ i : Fin m, charAvg b i r := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hsumfactor]
  calc ((p : ℂ)⁻¹ * ((2 : ℂ) ^ m * ∑ r : ZMod p,
        ZMod.stdAddChar (-(r * y)) * ∏ i : Fin m, charAvg b i r)) / (2 : ℂ) ^ m
      = ((2 : ℂ) ^ m * ((p : ℂ)⁻¹ * ∑ r : ZMod p,
          ZMod.stdAddChar (-(r * y)) * ∏ i : Fin m, charAvg b i r)) /
            (2 : ℂ) ^ m := by ring
    _ = (p : ℂ)⁻¹ * ∑ r : ZMod p,
          ZMod.stdAddChar (-(r * y)) * ∏ i : Fin m, charAvg b i r := by
          field_simp [h2C]

private lemma boolProb_le_fourier {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (y : ZMod p) :
    boolProb b y ≤ ((p : ℝ)⁻¹) * ∑ r : ZMod p, ∏ i : Fin m, ‖charAvg b i r‖ := by
  classical
  have hnonneg : 0 ≤ boolProb b y := by
    unfold boolProb
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg 2) m)
  have hnorm_eq : boolProb b y = ‖((boolProb b y : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  rw [hnorm_eq, boolProb_eq_fourier]
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hpinv_norm : ‖((p : ℂ)⁻¹)‖ = (p : ℝ)⁻¹ := by
    rw [norm_inv]
    congr 1
    simp
  calc ‖((p : ℂ)⁻¹) * ∑ r : ZMod p, ZMod.stdAddChar (-(r * y)) *
        ∏ i : Fin m, charAvg b i r‖
      ≤ ‖((p : ℂ)⁻¹)‖ * ‖∑ r : ZMod p, ZMod.stdAddChar (-(r * y)) *
          ∏ i : Fin m, charAvg b i r‖ := norm_mul_le _ _
    _ ≤ (p : ℝ)⁻¹ * ∑ r : ZMod p,
          ‖ZMod.stdAddChar (-(r * y)) * ∏ i : Fin m, charAvg b i r‖ := by
        rw [hpinv_norm]
        apply mul_le_mul_of_nonneg_left (norm_sum_le _ _)
        exact inv_nonneg.mpr (le_of_lt hpR)
    _ = (p : ℝ)⁻¹ * ∑ r : ZMod p, ∏ i : Fin m, ‖charAvg b i r‖ := by
        congr 1
        apply Finset.sum_congr rfl
        intro r _
        rw [norm_mul, stdAddChar_norm, one_mul, norm_prod]

/-! ## Exponential decay bound -/

private lemma le_exp_neg_one_sub_sq_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ≤ Real.exp (-(1 - u ^ 2) / 2) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu
  · exact le_of_lt (Real.exp_pos _)
  · have hlog : Real.log u ≤ -(1 - u ^ 2) / 2 := by
      have h1 := Real.log_le_sub_one_of_pos hu
      have h2 : u - 1 ≤ -(1 - u ^ 2) / 2 := by
        nlinarith [sq_nonneg (u - 1)]
      linarith
    calc u = Real.exp (Real.log u) := (Real.exp_log hu).symm
      _ ≤ Real.exp (-(1 - u ^ 2) / 2) := Real.exp_le_exp.mpr hlog

private lemma prod_charAvg_le_exp {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (r : ZMod p) :
    (∏ i : Fin m, ‖charAvg b i r‖) ≤ Real.exp (-(PhiE b r) / 2) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ‖charAvg b i r‖ ≤ Real.exp (-(1 - phiNormSq b i r) / 2) := by
    intro i _
    have h0 : 0 ≤ ‖charAvg b i r‖ := norm_nonneg _
    have h1 : ‖charAvg b i r‖ ≤ 1 := charAvg_norm_le_one b i r
    have hsq : ‖charAvg b i r‖ ^ 2 = phiNormSq b i r := by
      unfold phiNormSq
      rw [Complex.normSq_eq_norm_sq]
    have h := le_exp_neg_one_sub_sq_half h0 h1
    rwa [hsq] at h
  have hsum_neg : (∑ i : Fin m, (-(1 - phiNormSq b i r) / 2)) =
      -(PhiE b r) / 2 := by
    unfold PhiE
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  calc (∏ i : Fin m, ‖charAvg b i r‖)
      ≤ ∏ i : Fin m, Real.exp (-(1 - phiNormSq b i r) / 2) :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) hterm
    _ = Real.exp (∑ i : Fin m, (-(1 - phiNormSq b i r) / 2)) := by
        rw [Real.exp_sum]
    _ = Real.exp (-(PhiE b r) / 2) := by rw [hsum_neg]

/-! ## Exact even cosine moment -/

private def halaszCountMod {p m : ℕ} [NeZero p] (b : Fin m → ZMod p) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun q : (Fin (2 * r) → Fin m) × (Fin (2 * r) → Bool) =>
    (∑ j : Fin (2 * r),
      (if q.2 j then (1 : ZMod p) else -1) * b (q.1 j)) = 0).card

private lemma prod_add_eq_sum_bool {N : ℕ} {R : Type*} [CommSemiring R]
    (u v : Fin N → R) :
    (∏ j : Fin N, (u j + v j)) =
      ∑ eps : Fin N → Bool,
        ∏ j : Fin N, (if eps j then u j else v j) := by
  classical
  have h := Fintype.prod_sum (R := R)
    (f := fun (j : Fin N) (b0 : Bool) => if b0 then u j else v j)
  simpa [Fintype.sum_bool] using h

private lemma cos_moment_complex {p m r : ℕ} [NeZero p] (b : Fin m → ZMod p) :
    ((p : ℂ)⁻¹) * ∑ ξ : ZMod p, ((cosSum b ξ : ℂ) ^ (2 * r)) =
      (halaszCountMod b r : ℂ) / (2 : ℂ) ^ (2 * r) := by
  classical
  let N : ℕ := 2 * r
  let χ : ZMod p → ℂ := ZMod.stdAddChar
  let term : ZMod p → Fin m → ℂ := fun ξ i =>
    (χ (ξ * b i) + χ (-(ξ * b i))) / 2
  have hCsum : ∀ ξ : ZMod p, (cosSum b ξ : ℂ) = ∑ i : Fin m, term ξ i := by
    intro ξ
    unfold cosSum term
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [ofReal_cosVal]
  have hχneg : ∀ (ξ : ZMod p) (i : Fin m),
      χ (-(ξ * b i)) = χ (ξ * ((-1 : ZMod p) * b i)) := by
    intro ξ i
    congr 1
    ring
  have hprod_char : ∀ (ξ : ZMod p) (idx : Fin N → Fin m) (eps : Fin N → Bool),
      (∏ j : Fin N, (if eps j then χ (ξ * b (idx j)) else χ (-(ξ * b (idx j))))) =
        χ (ξ * ∑ j : Fin N,
          (if eps j then (1 : ZMod p) else (-1 : ZMod p)) * b (idx j)) := by
    intro ξ idx eps
    have hterm : ∀ j : Fin N,
        (if eps j then χ (ξ * b (idx j)) else χ (-(ξ * b (idx j)))) =
          χ ((ξ * (if eps j then (1 : ZMod p) else (-1 : ZMod p))) * b (idx j)) := by
      intro j
      by_cases h : eps j
      · simp [h]
      · simp [h]
    simp_rw [hterm]
    rw [← stdAddChar_univ_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hξ : ∀ ξ : ZMod p,
      ((cosSum b ξ : ℂ) ^ N) =
        (1 / 2 : ℂ) ^ N * ∑ idx : Fin N → Fin m,
          ∑ eps : Fin N → Bool,
            χ (ξ * ∑ j : Fin N,
              (if eps j then (1 : ZMod p) else (-1 : ZMod p)) * b (idx j)) := by
    intro ξ
    rw [hCsum ξ, Fintype.sum_pow]
    have hstep : ∀ idx : Fin N → Fin m,
        (∏ j : Fin N, term ξ (idx j)) =
          (1 / 2 : ℂ) ^ N * ∑ eps : Fin N → Bool,
            χ (ξ * ∑ j : Fin N,
              (if eps j then (1 : ZMod p) else (-1 : ZMod p)) * b (idx j)) := by
      intro idx
      have hterm : ∀ j : Fin N,
          term ξ (idx j) =
            (1 / 2 : ℂ) * (χ (ξ * b (idx j)) + χ (-(ξ * b (idx j)))) := by
        intro j
        dsimp [term]
        ring
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [prod_add_eq_sum_bool (fun j : Fin N => χ (ξ * b (idx j)))
        (fun j : Fin N => χ (-(ξ * b (idx j))))]
      congr 1
      apply Finset.sum_congr rfl
      intro eps _
      exact hprod_char ξ idx eps
    calc (∑ idx : Fin N → Fin m, ∏ j : Fin N, term ξ (idx j))
        = ∑ idx : Fin N → Fin m,
            ((1 / 2 : ℂ) ^ N * ∑ eps : Fin N → Bool,
              χ (ξ * ∑ j : Fin N,
                (if eps j then (1 : ZMod p) else (-1 : ZMod p)) * b (idx j))) := by
          apply Finset.sum_congr rfl
          intro idx _
          exact hstep idx
      _ = (1 / 2 : ℂ) ^ N * ∑ idx : Fin N → Fin m,
            ∑ eps : Fin N → Bool,
              χ (ξ * ∑ j : Fin N,
                (if eps j then (1 : ZMod p) else (-1 : ZMod p)) * b (idx j)) := by
          rw [Finset.mul_sum]
  have hsumξ : (∑ ξ : ZMod p, ((cosSum b ξ : ℂ) ^ N)) =
      (1 / 2 : ℂ) ^ N *
        ∑ idx : Fin N → Fin m, ∑ eps : Fin N → Bool,
          (if (∑ j : Fin N,
              (if eps j then (1 : ZMod p) else (-1 : ZMod p)) * b (idx j)) = 0
            then (p : ℂ) else 0) := by
    calc (∑ ξ : ZMod p, ((cosSum b ξ : ℂ) ^ N))
        = ∑ ξ : ZMod p,
            ((1 / 2 : ℂ) ^ N * ∑ idx : Fin N → Fin m,
              ∑ eps : Fin N → Bool,
                χ (ξ * ∑ j : Fin N,
                  (if eps j then (1 : ZMod p) else (-1 : ZMod p)) * b (idx j))) := by
          apply Finset.sum_congr rfl
          intro ξ _
          exact hξ ξ
      _ = (1 / 2 : ℂ) ^ N * ∑ ξ : ZMod p,
            ∑ idx : Fin N → Fin m, ∑ eps : Fin N → Bool,
              χ (ξ * ∑ j : Fin N,
                (if eps j then (1 : ZMod p) else (-1 : ZMod p)) * b (idx j)) := by
          rw [← Finset.mul_sum]
      _ = (1 / 2 : ℂ) ^ N * ∑ idx : Fin N → Fin m,
            ∑ eps : Fin N → Bool, ∑ ξ : ZMod p,
              χ (ξ * ∑ j : Fin N,
                (if eps j then (1 : ZMod p) else (-1 : ZMod p)) * b (idx j)) := by
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro idx _
          rw [Finset.sum_comm]
      _ = (1 / 2 : ℂ) ^ N *
            ∑ idx : Fin N → Fin m, ∑ eps : Fin N → Bool,
              (if (∑ j : Fin N,
                  (if eps j then (1 : ZMod p) else (-1 : ZMod p)) * b (idx j)) = 0
                then (p : ℂ) else 0) := by
          congr 1
          apply Finset.sum_congr rfl
          intro idx _
          apply Finset.sum_congr rfl
          intro eps _
          exact sum_stdAddChar_mul_eq p _
  have hcount : (∑ idx : Fin N → Fin m, ∑ eps : Fin N → Bool,
        (if (∑ j : Fin N,
            (if eps j then (1 : ZMod p) else (-1 : ZMod p)) * b (idx j)) = 0
          then (p : ℂ) else 0)) =
      (halaszCountMod b r : ℂ) * (p : ℂ) := by
    have hcard : (halaszCountMod b r : ℂ) =
        ∑ q : (Fin (2 * r) → Fin m) × (Fin (2 * r) → Bool),
          (if (∑ j : Fin (2 * r),
              (if q.2 j then (1 : ZMod p) else (-1 : ZMod p)) * b (q.1 j)) = 0
            then (1 : ℂ) else 0) := by
      unfold halaszCountMod
      rw [← Finset.sum_boole (R := ℂ)
        (p := fun q : (Fin (2 * r) → Fin m) × (Fin (2 * r) → Bool) =>
          (∑ j : Fin (2 * r),
            (if q.2 j then (1 : ZMod p) else (-1 : ZMod p)) * b (q.1 j)) = 0)
        (Finset.univ : Finset ((Fin (2 * r) → Fin m) × (Fin (2 * r) → Bool)))]
    dsimp only [N]
    rw [hcard, Finset.sum_mul]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro idx _
    apply Finset.sum_congr rfl
    intro eps _
    split_ifs <;> simp
  have hpow2 : (1 / 2 : ℂ) ^ N * (2 : ℂ) ^ N = 1 := by
    rw [← mul_pow]
    norm_num
  have hhalf : (1 / 2 : ℂ) ^ N = ((2 : ℂ) ^ N)⁻¹ := by
    rw [← inv_pow]
    norm_num
  dsimp only [N] at hsumξ hcount hpow2 hhalf ⊢
  rw [hsumξ, hcount]
  rw [hhalf]
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have h2C : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  dsimp only [N] at h2C
  field_simp [hpC, h2C]

private lemma cos_moment_real {p m r : ℕ} [NeZero p] (b : Fin m → ZMod p) :
    ((p : ℝ)⁻¹) * ∑ ξ : ZMod p, (cosSum b ξ) ^ (2 * r) =
      (halaszCountMod b r : ℝ) / (2 : ℝ) ^ (2 * r) := by
  apply Complex.ofReal_inj.mp
  have hsumcast : ((∑ ξ : ZMod p, (cosSum b ξ) ^ (2 * r) : ℝ) : ℂ) =
      ∑ ξ : ZMod p, ((cosSum b ξ : ℂ) ^ (2 * r)) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro ξ _
    exact Complex.ofReal_pow _ _
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, hsumcast]
  push_cast
  have h := cos_moment_complex (p := p) (m := m) (r := r) b
  simpa using h

/-! ## Subadditivity of `sqrt PhiE` -/

private lemma sqrt_sum_sq_add_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (x i + y i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, x i ^ 2) + Real.sqrt (∑ i ∈ s, y i ^ 2) := by
  have hRHS : 0 ≤ Real.sqrt (∑ i ∈ s, x i ^ 2) + Real.sqrt (∑ i ∈ s, y i ^ 2) := by
    have h1 := Real.sqrt_nonneg (∑ i ∈ s, x i ^ 2)
    have h2 := Real.sqrt_nonneg (∑ i ∈ s, y i ^ 2)
    linarith
  rw [Real.sqrt_le_iff]
  refine ⟨hRHS, ?_⟩
  have hCS : (∑ i ∈ s, x i * y i) ≤
      Real.sqrt (∑ i ∈ s, x i ^ 2) * Real.sqrt (∑ i ∈ s, y i ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt s x y
  have hsum : (∑ i ∈ s, (x i + y i) ^ 2) =
      (∑ i ∈ s, x i ^ 2) + 2 * (∑ i ∈ s, x i * y i) + (∑ i ∈ s, y i ^ 2) := by
    calc
      (∑ i ∈ s, (x i + y i) ^ 2)
          = ∑ i ∈ s, (x i ^ 2 + 2 * (x i * y i) + y i ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = (∑ i ∈ s, (x i ^ 2 + 2 * (x i * y i))) + ∑ i ∈ s, y i ^ 2 :=
            Finset.sum_add_distrib
      _ = ((∑ i ∈ s, x i ^ 2) + ∑ i ∈ s, 2 * (x i * y i)) + ∑ i ∈ s, y i ^ 2 := by
            rw [Finset.sum_add_distrib]
      _ = (∑ i ∈ s, x i ^ 2) + 2 * (∑ i ∈ s, x i * y i) + (∑ i ∈ s, y i ^ 2) := by
            rw [← Finset.mul_sum]
  have hsqx : (Real.sqrt (∑ i ∈ s, x i ^ 2)) ^ 2 = ∑ i ∈ s, x i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))
  have hsqy : (Real.sqrt (∑ i ∈ s, y i ^ 2)) ^ 2 = ∑ i ∈ s, y i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (y i)))
  nlinarith

private lemma PhiE_eq_quarter_sum {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (r : ZMod p) :
    PhiE b r = (1 / 4 : ℝ) * ∑ i : Fin m,
      ‖ZMod.stdAddChar (r * b i) - 1‖ ^ 2 := by
  unfold PhiE
  simp_rw [one_sub_phiNormSq_eq]
  rw [Finset.mul_sum]

private lemma sqrt_PhiE_add_le {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (r s : ZMod p) :
    Real.sqrt (PhiE b (r + s)) ≤
      Real.sqrt (PhiE b r) + Real.sqrt (PhiE b s) := by
  let X : Fin m → ℝ := fun i => ‖ZMod.stdAddChar (r * b i) - 1‖
  let Y : Fin m → ℝ := fun i => ‖ZMod.stdAddChar (s * b i) - 1‖
  let A : ℝ := ∑ i : Fin m, ‖ZMod.stdAddChar ((r + s) * b i) - 1‖ ^ 2
  let B : ℝ := ∑ i : Fin m, (X i) ^ 2
  let C : ℝ := ∑ i : Fin m, (Y i) ^ 2
  have htri : ∀ i : Fin m,
      ‖ZMod.stdAddChar ((r + s) * b i) - 1‖ ≤ X i + Y i := by
    intro i
    have harg : (r + s) * b i = r * b i + s * b i := by ring
    have hmul : ZMod.stdAddChar ((r + s) * b i) =
        ZMod.stdAddChar (r * b i) * ZMod.stdAddChar (s * b i) := by
      rw [harg, AddChar.map_add_eq_mul]
    rw [hmul]
    have hdecomp : ZMod.stdAddChar (r * b i) * ZMod.stdAddChar (s * b i) - 1 =
        (ZMod.stdAddChar (r * b i) - 1) * ZMod.stdAddChar (s * b i) +
          (ZMod.stdAddChar (s * b i) - 1) := by ring
    rw [hdecomp]
    have h1 := norm_add_le
      ((ZMod.stdAddChar (r * b i) - 1) * ZMod.stdAddChar (s * b i))
      (ZMod.stdAddChar (s * b i) - 1)
    have h2 := stdAddChar_norm (s * b i)
    calc ‖(ZMod.stdAddChar (r * b i) - 1) * ZMod.stdAddChar (s * b i) +
          (ZMod.stdAddChar (s * b i) - 1)‖
        ≤ ‖(ZMod.stdAddChar (r * b i) - 1) * ZMod.stdAddChar (s * b i)‖ +
            ‖ZMod.stdAddChar (s * b i) - 1‖ := h1
      _ = ‖ZMod.stdAddChar (r * b i) - 1‖ * ‖ZMod.stdAddChar (s * b i)‖ +
            ‖ZMod.stdAddChar (s * b i) - 1‖ := by rw [norm_mul]
      _ = X i + Y i := by rw [h2, mul_one]
  have hA_le : A ≤ (Real.sqrt B + Real.sqrt C) ^ 2 := by
    have hsum_sq : A ≤ ∑ i : Fin m, (X i + Y i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (htri i) 2
    have hmink := sqrt_sum_sq_add_le (Finset.univ : Finset (Fin m)) X Y
    have hsum_nonneg : 0 ≤ ∑ i : Fin m, (X i + Y i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hsq : (∑ i : Fin m, (X i + Y i) ^ 2) ≤
        (Real.sqrt B + Real.sqrt C) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmink 2
      rwa [Real.sq_sqrt hsum_nonneg] at h
    exact le_trans hsum_sq hsq
  have hsqrt_quarter : ∀ D : ℝ, 0 ≤ D →
      Real.sqrt ((1 / 4 : ℝ) * D) = (1 / 2 : ℝ) * Real.sqrt D := by
    intro D hD
    rw [Real.sqrt_mul (by norm_num) D]
    have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h14]
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hPhi_le : PhiE b (r + s) ≤
      (Real.sqrt (PhiE b r) + Real.sqrt (PhiE b s)) ^ 2 := by
    rw [PhiE_eq_quarter_sum b (r + s), PhiE_eq_quarter_sum b r, PhiE_eq_quarter_sum b s]
    change (1 / 4 : ℝ) * A ≤ (Real.sqrt ((1 / 4 : ℝ) * B) +
      Real.sqrt ((1 / 4 : ℝ) * C)) ^ 2
    rw [hsqrt_quarter B hB_nonneg, hsqrt_quarter C hC_nonneg]
    have hAB := mul_le_mul_of_nonneg_left hA_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    calc (1 / 4 : ℝ) * A
        ≤ (1 / 4 : ℝ) * (Real.sqrt B + Real.sqrt C) ^ 2 := hAB
      _ = ((1 / 2 : ℝ) * Real.sqrt B + (1 / 2 : ℝ) * Real.sqrt C) ^ 2 := by ring
  have hRHS_nonneg : 0 ≤ Real.sqrt (PhiE b r) + Real.sqrt (PhiE b s) := by positivity
  rw [Real.sqrt_le_iff]
  exact ⟨hRHS_nonneg, hPhi_le⟩

private def sumsetPow {p : ℕ} [DecidableEq (ZMod p)] (S : Finset (ZMod p)) :
    ℕ → Finset (ZMod p)
  | 0 => {0}
  | k + 1 => S + sumsetPow S k

private lemma sqrt_PhiE_nsmul_le {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (r : ZMod p) (k : ℕ) :
    Real.sqrt (PhiE b (k • r)) ≤ (k : ℝ) * Real.sqrt (PhiE b r) := by
  induction k with
  | zero =>
      simp only [zero_nsmul, Nat.cast_zero, zero_mul]
      rw [PhiE_zero b, Real.sqrt_zero]
  | succ k ih =>
      calc Real.sqrt (PhiE b ((k + 1) • r))
          = Real.sqrt (PhiE b (k • r + r)) := by rw [succ_nsmul]
        _ ≤ Real.sqrt (PhiE b (k • r)) + Real.sqrt (PhiE b r) :=
            sqrt_PhiE_add_le b (k • r) r
        _ ≤ (k : ℝ) * Real.sqrt (PhiE b r) + Real.sqrt (PhiE b r) :=
            add_le_add ih le_rfl
        _ = ((k + 1 : ℕ) : ℝ) * Real.sqrt (PhiE b r) := by push_cast; ring

private lemma finset_add_singleton_zero {p : ℕ} [DecidableEq (ZMod p)]
    (S : Finset (ZMod p)) : S + ({0} : Finset (ZMod p)) = S := by
  ext x
  rw [Finset.mem_add]
  constructor
  · rintro ⟨s, hs, z, hz, rfl⟩
    simp only [Finset.mem_singleton] at hz
    subst hz
    simpa using hs
  · intro hx
    exact ⟨x, hx, 0, Finset.mem_singleton_self 0, add_zero x⟩

private lemma sumsetPow_nonempty {p : ℕ} [DecidableEq (ZMod p)]
    {S : Finset (ZMod p)} (hS : S.Nonempty) :
    ∀ k : ℕ, (sumsetPow S k).Nonempty := by
  intro k
  induction k with
  | zero =>
      exact Finset.singleton_nonempty 0
  | succ k ih =>
      change (S + sumsetPow S k).Nonempty
      obtain ⟨s, hs⟩ := hS
      obtain ⟨u, hu⟩ := ih
      refine ⟨s + u, ?_⟩
      rw [Finset.mem_add]
      exact ⟨s, hs, u, hu, rfl⟩

private lemma sqrt_PhiE_sumsetPow_le {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (S : Finset (ZMod p)) (t0 : ℝ)
    (hS : ∀ r ∈ S, PhiE b r ≤ t0) :
    ∀ k : ℕ, 1 ≤ k → ∀ r ∈ sumsetPow S k,
      Real.sqrt (PhiE b r) ≤ (k : ℝ) * Real.sqrt t0 := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
      intro hk r hr
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        have hmem : r ∈ S + ({0} : Finset (ZMod p)) := by
          simp only [sumsetPow] at hr
          simpa using hr
        rw [finset_add_singleton_zero] at hmem
        have hle := Real.sqrt_le_sqrt (hS r hmem)
        simpa using hle
      · simp only [sumsetPow] at hr
        rcases Finset.mem_add.mp hr with ⟨s, hsS, u, hu, rfl⟩
        have htri := sqrt_PhiE_add_le b s u
        have hS_le : Real.sqrt (PhiE b s) ≤ Real.sqrt t0 :=
          Real.sqrt_le_sqrt (hS s hsS)
        have hu_le : Real.sqrt (PhiE b u) ≤ (k : ℝ) * Real.sqrt t0 :=
          ih hkpos u hu
        calc Real.sqrt (PhiE b (s + u))
            ≤ Real.sqrt (PhiE b s) + Real.sqrt (PhiE b u) := htri
          _ ≤ Real.sqrt t0 + (k : ℝ) * Real.sqrt t0 := add_le_add hS_le hu_le
          _ = ((k + 1 : ℕ) : ℝ) * Real.sqrt t0 := by push_cast; ring

private lemma PhiE_sumsetPow_le {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (S : Finset (ZMod p)) (t0 : ℝ) (hS : ∀ r ∈ S, PhiE b r ≤ t0)
    (ht0 : 0 ≤ t0) :
    ∀ k : ℕ, 1 ≤ k → ∀ r ∈ sumsetPow S k,
      PhiE b r ≤ (k : ℝ) ^ 2 * t0 := by
  intro k hk r hr
  have hsqrt := sqrt_PhiE_sumsetPow_le b S t0 hS k hk r hr
  have h0 := PhiE_nonneg b r
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  rw [Real.sq_sqrt h0] at hsq
  rw [mul_pow, Real.sq_sqrt ht0] at hsq
  exact hsq

/-! ## Iterated Cauchy--Davenport -/

private lemma nat_min_mono_right {a b c : ℕ} (h : a ≤ b) : min c a ≤ min c b := by
  by_cases hca : c ≤ a
  · rw [Nat.min_eq_left hca, Nat.min_eq_left (le_trans hca h)]
  · have hca' : a ≤ c := le_of_not_ge hca
    rw [Nat.min_eq_right hca']
    exact le_min hca' h

private lemma card_sumsetPow_ge {p : ℕ} (hp : Nat.Prime p) (S : Finset (ZMod p))
    (hS : S.Nonempty) :
    ∀ k : ℕ, 1 ≤ k → min p (k * S.card - (k - 1)) ≤ (sumsetPow S k).card := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        have h1 : sumsetPow S 1 = S + sumsetPow S 0 := rfl
        have h2 : sumsetPow S 0 = {0} := rfl
        rw [h1, h2, finset_add_singleton_zero]
        have hcardle : S.card ≤ p := by
          calc S.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
            _ = p := by rw [Finset.card_univ, ZMod.card]
        have hmin : min p (1 * S.card - (1 - 1)) = S.card := by
          simp only [one_mul, Nat.sub_zero, Nat.sub_self]
          exact Nat.min_eq_right hcardle
        rw [hmin]
      · have hSne := sumsetPow_nonempty hS k
        let T := sumsetPow S k
        have hcd := ZMod.cauchy_davenport hp hS hSne
        change min p (S.card + T.card - 1) ≤ (S + T).card at hcd
        change min p ((k + 1) * S.card - (k + 1 - 1)) ≤ (S + T).card
        by_cases hTp : T.card = p
        · have hTuniv : T = Finset.univ := by
            apply Finset.eq_univ_of_card
            rw [hTp, ZMod.card]
          have hSU : S + T = Finset.univ := by
            rw [hTuniv]
            rw [Finset.eq_univ_iff_forall]
            intro x
            obtain ⟨s, hs⟩ := hS
            rw [Finset.mem_add]
            exact ⟨s, hs, x - s, Finset.mem_univ _, add_sub_cancel s x⟩
          rw [hSU, Finset.card_univ, ZMod.card]
          exact Nat.min_le_left _ _
        · have hTlt : T.card < p := by
            have hle : T.card ≤ p := by
              calc T.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
                _ = p := by rw [Finset.card_univ, ZMod.card]
            omega
          have hIH : min p (k * S.card - (k - 1)) ≤ T.card := ih hkpos
          have hXle : k * S.card - (k - 1) ≤ T.card := by
            by_cases hle : k * S.card - (k - 1) ≤ p
            · rw [Nat.min_eq_right hle] at hIH
              exact hIH
            · have hge : p ≤ k * S.card - (k - 1) := le_of_not_ge hle
              rw [Nat.min_eq_left hge] at hIH
              omega
          have hSpos : 1 ≤ S.card := Nat.succ_le_of_lt (Finset.card_pos.mpr hS)
          have harith : (k + 1) * S.card - (k + 1 - 1) ≤ S.card + T.card - 1 := by
            have hmul : (k + 1) * S.card = S.card + k * S.card := by ring
            have hm1 : k + 1 - 1 = k := by omega
            rw [hmul, hm1]
            omega
          have hmono : min p ((k + 1) * S.card - (k + 1 - 1)) ≤
              min p (S.card + T.card - 1) := nat_min_mono_right harith
          exact le_trans hmono hcd

/-! ## Low-frequency sets and their cardinality bounds -/

private noncomputable def Elevel {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (t : ℝ) : Finset (ZMod p) :=
  Finset.univ.filter fun r => PhiE b r ≤ t

private lemma zero_mem_Elevel {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    {t : ℝ} (ht : 0 ≤ t) : (0 : ZMod p) ∈ Elevel b t := by
  simp [Elevel, PhiE_zero, ht]

private lemma sum_cosVal_mul_eq_zero {p : ℕ} [NeZero p] {z : ZMod p}
    (hz : z ≠ 0) :
    (∑ ξ : ZMod p, cosVal p (ξ * z)) = 0 := by
  have h := congrArg Complex.re (sum_stdAddChar_mul_eq p z)
  rw [if_neg hz] at h
  simp at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro ξ _
  exact cosVal_eq_re (ξ * z)

private lemma Ebase_card_div_le {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (hb : ∀ i, b i ≠ 0) (hm : 1 ≤ m) :
    ((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ) ≤ 2 / 3 := by
  classical
  let pfun : ZMod p → Prop := fun r => PhiE b r ≤ (m : ℝ) / 4
  let E := Elevel b ((m : ℝ) / 4)
  let Ec := Finset.univ.filter fun r : ZMod p => ¬ pfun r
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcsum_zero : (∑ r : ZMod p, cosSum b r) = 0 := by
    unfold cosSum
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    exact sum_cosVal_mul_eq_zero (hb i)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (ZMod p)) pfun (fun r => cosSum b r)
  have hE_lower : (E.card : ℝ) * ((m : ℝ) / 2) ≤ ∑ r ∈ E, cosSum b r := by
    have hterm : ∀ r ∈ E, (m : ℝ) / 2 ≤ cosSum b r := by
      intro r hr
      have hle : PhiE b r ≤ (m : ℝ) / 4 := (Finset.mem_filter.mp hr).2
      have hcs := cosSum_eq b r
      linarith
    calc (E.card : ℝ) * ((m : ℝ) / 2) = ∑ r ∈ E, ((m : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ E, cosSum b r := Finset.sum_le_sum hterm
  have hEc_lower : (Ec.card : ℝ) * (-(m : ℝ)) ≤ ∑ r ∈ Ec, cosSum b r := by
    have hterm : ∀ r ∈ Ec, (-(m : ℝ)) ≤ cosSum b r := by
      intro r _
      calc (-(m : ℝ)) = ∑ _i : Fin m, (-1 : ℝ) := by simp
        _ ≤ ∑ i : Fin m, cosVal p (r * b i) := by
          apply Finset.sum_le_sum
          intro i _
          exact Real.neg_one_le_cos _
    calc (Ec.card : ℝ) * (-(m : ℝ)) = ∑ r ∈ Ec, (-(m : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Ec, cosSum b r := Finset.sum_le_sum hterm
  have hcard_split := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod p))) pfun
  have hcard_tot : (E.card : ℝ) + (Ec.card : ℝ) = (p : ℝ) := by
    have h := hcard_split
    rw [Finset.card_univ, ZMod.card] at h
    exact_mod_cast h
  have hsum_lower : (E.card : ℝ) * ((m : ℝ) / 2) +
      (Ec.card : ℝ) * (-(m : ℝ)) ≤ ∑ r : ZMod p, cosSum b r := by
    calc (E.card : ℝ) * ((m : ℝ) / 2) + (Ec.card : ℝ) * (-(m : ℝ))
        ≤ ∑ r ∈ E, cosSum b r + ∑ r ∈ Ec, cosSum b r :=
          add_le_add hE_lower hEc_lower
      _ = ∑ r : ZMod p, cosSum b r := by
          dsimp [E, Ec]
          exact hsplit
  rw [hcsum_zero] at hsum_lower
  have hmulpos : 0 < (3 / 2 : ℝ) * (m : ℝ) := by positivity
  have hkey : (E.card : ℝ) * (3 / 2 : ℝ) * (m : ℝ) ≤ (p : ℝ) * (m : ℝ) := by
    have hEcard : (Ec.card : ℝ) = (p : ℝ) - (E.card : ℝ) := by linarith
    rw [hEcard] at hsum_lower
    nlinarith
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hratio : ((E.card : ℝ) * (3 / 2 : ℝ) * (m : ℝ)) / (p : ℝ) ≤ (m : ℝ) := by
    rw [div_le_iff₀ hpR]
    linarith
  have hdivm : (E.card : ℝ) * (3 / 2 : ℝ) ≤ (p : ℝ) := by
    by_contra h
    have hp_lt : (p : ℝ) < (E.card : ℝ) * (3 / 2 : ℝ) := lt_of_not_ge h
    have := mul_lt_mul_of_pos_right hp_lt hmR
    nlinarith [hkey]
  change (E.card : ℝ) / (p : ℝ) ≤ 2 / 3
  rw [div_le_iff₀ hpR]
  nlinarith [hdivm]

private lemma Ebase_card_lt_p {p m : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (hb : ∀ i, b i ≠ 0) (hm : 1 ≤ m) :
    (Elevel b ((m : ℝ) / 4)).card < p := by
  have hdiv := Ebase_card_div_le b hb hm
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hltR : ((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ) < 1 :=
    lt_of_le_of_lt hdiv (by norm_num)
  have hlt : ((Elevel b ((m : ℝ) / 4)).card : ℝ) < (p : ℝ) :=
    (div_lt_one hpR).mp hltR
  exact_mod_cast hlt

private lemma Ebase_card_markov {p m r : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (hm : 1 ≤ m) :
    ((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ) ≤
      (halaszCountMod b r : ℝ) / (m : ℝ) ^ (2 * r) := by
  classical
  let E := Elevel b ((m : ℝ) / 4)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hpow_ge : ∀ ξ ∈ E, ((m : ℝ) / 2) ^ (2 * r) ≤ (cosSum b ξ) ^ (2 * r) := by
    intro ξ hξ
    have hPhi : PhiE b ξ ≤ (m : ℝ) / 4 := (Finset.mem_filter.mp hξ).2
    have hcs : cosSum b ξ = (m : ℝ) - 2 * PhiE b ξ := cosSum_eq b ξ
    have hc : (m : ℝ) / 2 ≤ cosSum b ξ := by linarith
    have hc0 : 0 ≤ (m : ℝ) / 2 := by positivity
    exact pow_le_pow_left₀ hc0 hc (2 * r)
  have hE_sum_ge : (E.card : ℝ) * ((m : ℝ) / 2) ^ (2 * r) ≤
      ∑ ξ ∈ E, (cosSum b ξ) ^ (2 * r) := by
    calc (E.card : ℝ) * ((m : ℝ) / 2) ^ (2 * r)
        = ∑ ξ ∈ E, ((m : ℝ) / 2) ^ (2 * r) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ξ ∈ E, (cosSum b ξ) ^ (2 * r) := Finset.sum_le_sum hpow_ge
  have hterm_nonneg : ∀ ξ : ZMod p, 0 ≤ (cosSum b ξ) ^ (2 * r) := by
    intro ξ
    rw [show 2 * r = r * 2 by omega, pow_mul]
    exact sq_nonneg _
  have hE_sum_le_all : ∑ ξ ∈ E, (cosSum b ξ) ^ (2 * r) ≤
      ∑ ξ : ZMod p, (cosSum b ξ) ^ (2 * r) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
    intro ξ _ _
    exact hterm_nonneg ξ
  have hmoment := cos_moment_real (p := p) (m := m) (r := r) b
  have hsum_all : (∑ ξ : ZMod p, (cosSum b ξ) ^ (2 * r)) =
      (p : ℝ) * ((halaszCountMod b r : ℝ) / (2 : ℝ) ^ (2 * r)) := by
    calc (∑ ξ : ZMod p, (cosSum b ξ) ^ (2 * r))
        = (p : ℝ) * ((p : ℝ)⁻¹ * ∑ ξ : ZMod p, (cosSum b ξ) ^ (2 * r)) := by
          field_simp [hpR.ne']
      _ = (p : ℝ) * ((halaszCountMod b r : ℝ) / (2 : ℝ) ^ (2 * r)) := by rw [hmoment]
  have hbound : (E.card : ℝ) * ((m : ℝ) / 2) ^ (2 * r) ≤
      (p : ℝ) * ((halaszCountMod b r : ℝ) / (2 : ℝ) ^ (2 * r)) :=
    le_trans hE_sum_ge (le_trans hE_sum_le_all (le_of_eq hsum_all))
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * r) := pow_pos (by norm_num) _
  have hbound' : (E.card : ℝ) * (m : ℝ) ^ (2 * r) ≤
      (p : ℝ) * (halaszCountMod b r : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hbound (le_of_lt h2pos)
    rw [div_pow] at h
    field_simp [h2pos.ne'] at h
    nlinarith [h]
  have hmNpos : (0 : ℝ) < (m : ℝ) ^ (2 * r) := pow_pos hmR _
  change (E.card : ℝ) / (p : ℝ) ≤
    (halaszCountMod b r : ℝ) / (m : ℝ) ^ (2 * r)
  rw [div_le_iff₀ hpR]
  have hgoal : (E.card : ℝ) ≤ (p : ℝ) *
      ((halaszCountMod b r : ℝ) / (m : ℝ) ^ (2 * r)) := by
    have hmul : (p : ℝ) * ((halaszCountMod b r : ℝ) / (m : ℝ) ^ (2 * r)) =
        ((p : ℝ) * (halaszCountMod b r : ℝ)) / (m : ℝ) ^ (2 * r) := by
      field_simp [hmNpos.ne']
    rw [hmul, le_div_iff₀ hmNpos]
    exact hbound'
  calc (E.card : ℝ) ≤ (p : ℝ) *
        ((halaszCountMod b r : ℝ) / (m : ℝ) ^ (2 * r)) := hgoal
    _ = ((halaszCountMod b r : ℝ) / (m : ℝ) ^ (2 * r)) * (p : ℝ) := by ring

private lemma floor_half_le_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    x / 2 ≤ (Nat.floor x : ℝ) := by
  have hm1 : 1 ≤ Nat.floor x := Nat.le_floor (a := x) (n := 1) (by simpa using hx)
  have hm1R : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hm1
  have hlt := Nat.lt_floor_add_one x
  linarith

private lemma Elevel_shell_le {p m : ℕ} [NeZero p] (hp : Nat.Prime p)
    (b : Fin m → ZMod p) (hb : ∀ i, b i ≠ 0) (hm : 1 ≤ m)
    {t : ℝ} (ht1 : 1 ≤ t) (htm : t ≤ (m : ℝ) / 4) :
    ((Elevel b t).card : ℝ) / (p : ℝ) ≤
      4 * Real.sqrt (t / (m : ℝ)) *
        (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) + 1 / (p : ℝ) := by
  classical
  let S := Elevel b t
  let E := Elevel b ((m : ℝ) / 4)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have htpos : (0 : ℝ) < t := by linarith
  have hmtpos : (0 : ℝ) < (m : ℝ) / t := div_pos hmR htpos
  have hS_nonempty : S.Nonempty := by
    refine ⟨0, ?_⟩
    exact zero_mem_Elevel b (le_trans zero_le_one ht1)
  have hS_Phi : ∀ r ∈ S, PhiE b r ≤ t := by
    intro r hr
    exact (Finset.mem_filter.mp hr).2
  let x : ℝ := (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / t)
  let k : ℕ := Nat.floor x
  have hratio4 : (4 : ℝ) ≤ (m : ℝ) / t := by
    rw [le_div_iff₀ htpos]
    linarith
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt ((m : ℝ) / t) := by
    have h := Real.sqrt_le_sqrt hratio4
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h4] at h
  have hx_ge1 : 1 ≤ x := by
    dsimp [x]
    linarith
  have hk1 : 1 ≤ k := Nat.le_floor (a := x) (n := 1) (by simpa using hx_ge1)
  have hk_le_x : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hk_ge_half : x / 2 ≤ (k : ℝ) := floor_half_le_of_one_le hx_ge1
  have hk_sq_le : (k : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * ((m : ℝ) / t) := by
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (k : ℝ)) hk_le_x 2
    have hx_sq : x ^ 2 = (1 / 4 : ℝ) * ((m : ℝ) / t) := by
      dsimp [x]
      rw [mul_pow, Real.sq_sqrt (le_of_lt hmtpos)]
      ring
    rwa [hx_sq] at hp
  have hkt : (k : ℝ) ^ 2 * t ≤ (m : ℝ) / 4 := by
    have h := mul_le_mul_of_nonneg_right hk_sq_le (le_of_lt htpos)
    field_simp [htpos.ne'] at h
    linarith
  have hsubset : sumsetPow S k ⊆ E := by
    intro r hr
    have hPhi := PhiE_sumsetPow_le b S t hS_Phi (le_of_lt htpos) k hk1 r hr
    have hle : PhiE b r ≤ (m : ℝ) / 4 := le_trans hPhi hkt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hle⟩
  have hcd := card_sumsetPow_ge hp S hS_nonempty k hk1
  have hcard_sub : (sumsetPow S k).card ≤ E.card := Finset.card_le_card hsubset
  have hE_lt : E.card < p := Ebase_card_lt_p b hb hm
  have hcd_le : min p (k * S.card - (k - 1)) ≤ E.card := le_trans hcd hcard_sub
  have hA_le : k * S.card - (k - 1) ≤ E.card := by
    by_cases hle : k * S.card - (k - 1) ≤ p
    · rw [Nat.min_eq_right hle] at hcd_le
      exact hcd_le
    · have hge : p ≤ k * S.card - (k - 1) := le_of_not_ge hle
      rw [Nat.min_eq_left hge] at hcd_le
      omega
  have hSpos : 1 ≤ S.card := Nat.succ_le_of_lt (Finset.card_pos.mpr hS_nonempty)
  have hkS_le : k * S.card ≤ E.card + k := by
    have hbase : k - 1 ≤ k * S.card := by
      have h1 : k ≤ k * S.card := by
        calc k = k * 1 := by rw [mul_one]
          _ ≤ k * S.card := Nat.mul_le_mul_left k hSpos
      omega
    have hseq : k * S.card - (k - 1) + (k - 1) = k * S.card :=
      Nat.sub_add_cancel hbase
    omega
  have hkRpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hnatR : (k : ℝ) * (S.card : ℝ) ≤ (E.card : ℝ) + (k : ℝ) := by
    exact_mod_cast hkS_le
  have hS_le_Ediv : (S.card : ℝ) ≤ (E.card : ℝ) / (k : ℝ) + 1 := by
    have hnum : (S.card : ℝ) ≤ ((E.card : ℝ) + (k : ℝ)) / (k : ℝ) := by
      rw [le_div_iff₀ hkRpos]
      nlinarith [hnatR]
    have hsplit : ((E.card : ℝ) + (k : ℝ)) / (k : ℝ) =
        (E.card : ℝ) / (k : ℝ) + 1 := by
      field_simp [hkRpos.ne']
    rwa [hsplit] at hnum
  have hSp_le : (S.card : ℝ) / (p : ℝ) ≤
      (1 / (k : ℝ)) * ((E.card : ℝ) / (p : ℝ)) + 1 / (p : ℝ) := by
    calc (S.card : ℝ) / (p : ℝ)
        = (1 / (p : ℝ)) * (S.card : ℝ) := by ring
      _ ≤ (1 / (p : ℝ)) * ((E.card : ℝ) / (k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hS_le_Ediv (by positivity)
      _ = (1 / (k : ℝ)) * ((E.card : ℝ) / (p : ℝ)) + 1 / (p : ℝ) := by
          field_simp [hpR.ne', hkRpos.ne']
  have hk_ge_quarter : (1 / 4 : ℝ) * Real.sqrt ((m : ℝ) / t) ≤ (k : ℝ) := by
    dsimp [x] at hk_ge_half
    linarith
  have hcpos : (0 : ℝ) < (1 / 4 : ℝ) * Real.sqrt ((m : ℝ) / t) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr hmtpos)
  have h1k := one_div_le_one_div_of_le hcpos hk_ge_quarter
  have hsqrt_inv : (1 : ℝ) / ((1 / 4 : ℝ) * Real.sqrt ((m : ℝ) / t)) =
      4 * Real.sqrt ((t : ℝ) / (m : ℝ)) := by
    have htm_inv : (t : ℝ) / (m : ℝ) = ((m : ℝ) / t)⁻¹ := by
      field_simp [hmR.ne', htpos.ne']
    have hsne : Real.sqrt ((m : ℝ) / t) ≠ 0 := (Real.sqrt_pos.mpr hmtpos).ne'
    rw [htm_inv, Real.sqrt_inv]
    field_simp [hsne]
  have h1k_le : (1 : ℝ) / (k : ℝ) ≤ 4 * Real.sqrt ((t : ℝ) / (m : ℝ)) := by
    rwa [hsqrt_inv] at h1k
  have hEratio_nonneg : 0 ≤ (E.card : ℝ) / (p : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right h1k_le hEratio_nonneg
  change (S.card : ℝ) / (p : ℝ) ≤
    4 * Real.sqrt (t / (m : ℝ)) * ((E.card : ℝ) / (p : ℝ)) + 1 / (p : ℝ)
  linarith [hSp_le, hmul]

private lemma sum_half_sign_eq_zero {R : Type*} [CommRing R] (r : ℕ) :
    (∑ j : Fin (2 * r), (if j.val < r then (1 : R) else -1)) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < r then (1 : R) else -1) (2 * r)]
  rw [show 2 * r = r + r by omega]
  rw [Finset.sum_range_add]
  have h1 : (∑ j ∈ Finset.range r, (if j < r then (1 : R) else -1)) =
      ∑ _j ∈ Finset.range r, (1 : R) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < r := Finset.mem_range.mp hj
    simp [hjlt]
  have h2 : (∑ j ∈ Finset.range r,
      (if r + j < r then (1 : R) else -1)) =
      ∑ _j ∈ Finset.range r, (-1 : R) := by
    apply Finset.sum_congr rfl
    intro j _
    have hnot : ¬ (r + j < r) := by omega
    simp [hnot]
  rw [h1, h2]
  simp [Finset.sum_const]

private lemma halasz_count_ge_one {R : Type*} [CommRing R] {m r : ℕ}
    (b : Fin m → R) (hm : 1 ≤ m) :
    (Finset.univ.filter fun q : (Fin (2 * r) → Fin m) × (Fin (2 * r) → Bool) =>
      (∑ j : Fin (2 * r),
        (if q.2 j then (1 : R) else -1) * b (q.1 j)) = 0).card ≥ 1 := by
  let i0 : Fin m := ⟨0, by omega⟩
  let q0 : (Fin (2 * r) → Fin m) × (Fin (2 * r) → Bool) :=
    (fun _ => i0, fun j => decide (j.val < r))
  have hsum0 : (∑ j : Fin (2 * r),
      (if q0.2 j then (1 : R) else (-1 : R)) * b (q0.1 j)) = 0 := by
    dsimp [q0]
    rw [← Finset.sum_mul]
    have hsign : (∑ j : Fin (2 * r),
        (if q0.2 j then (1 : R) else (-1 : R))) = 0 := by
      simpa [q0, decide_eq_true_eq] using sum_half_sign_eq_zero (R := R) r
    rw [hsign, zero_mul]
  have hmem : q0 ∈ Finset.univ.filter fun q :
      (Fin (2 * r) → Fin m) × (Fin (2 * r) → Bool) =>
      (∑ j : Fin (2 * r),
        (if q.2 j then (1 : R) else -1) * b (q.1 j)) = 0 := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q0, hsum0⟩
  exact Finset.card_pos.mpr ⟨q0, hmem⟩

private lemma halaszCountMod_ge_one {p m r : ℕ} [NeZero p] (b : Fin m → ZMod p)
    (hm : 1 ≤ m) : 1 ≤ halaszCountMod b r := by
  simpa [halaszCountMod] using
    halasz_count_ge_one (R := ZMod p) (m := m) (r := r) b hm

private lemma sqrt_add_one_le (j : ℕ) :
    Real.sqrt ((j : ℝ) + 1) ≤ (j : ℝ) + 1 := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith

private lemma exp_neg_half_nat_le (j : ℕ) :
    Real.exp (-(j : ℝ) / 2) ≤ (2 / 3 : ℝ) ^ j := by
  have hexp_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
    rw [h32] at h
    have hle : (1 : ℝ) / Real.exp (1 / 2) ≤ 1 / (3 / 2) :=
      one_div_le_one_div_of_le (by norm_num) h
    have h2 : (1 : ℝ) / (3 / 2) = 2 / 3 := by norm_num
    rw [h2] at hle
    simpa [Real.exp_neg, one_div] using hle
  have hpow : Real.exp (-(j : ℝ) / 2) = (Real.exp (-(1 / 2 : ℝ))) ^ j := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpow]
  exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_half_le j

private lemma shell_sum_le_nine (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1),
      (2 / 3 : ℝ) ^ j * Real.sqrt ((j : ℝ) + 1)) ≤ 9 := by
  have hrnorm : ‖(2 / 3 : ℝ)‖ < 1 := by norm_num
  have hHas := hasSum_choose_mul_geometric_of_norm_lt_one (k := 1)
    (r := (2 / 3 : ℝ)) hrnorm
  let f : ℕ → ℝ := fun j => ((j : ℝ) + 1) * (2 / 3 : ℝ) ^ j
  have hHas_f : HasSum f 9 := by
    have hfun : f = fun n : ℕ =>
        ((n + 1).choose 1 : ℝ) * (2 / 3 : ℝ) ^ n := by
      funext n
      simp [f]
    have hval : (1 / (1 - (2 / 3 : ℝ)) ^ (1 + 1)) = 9 := by norm_num
    rw [hfun, ← hval]
    exact hHas
  have hterm : ∀ j ∈ Finset.range (N + 1),
      (2 / 3 : ℝ) ^ j * Real.sqrt ((j : ℝ) + 1) ≤ f j := by
    intro j _
    have hpow_nonneg : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ j := by positivity
    have hsqrt := sqrt_add_one_le j
    dsimp [f]
    nlinarith
  calc (∑ j ∈ Finset.range (N + 1),
        (2 / 3 : ℝ) ^ j * Real.sqrt ((j : ℝ) + 1))
      ≤ ∑ j ∈ Finset.range (N + 1), f j := Finset.sum_le_sum hterm
    _ ≤ ∑' j : ℕ, f j :=
        hHas_f.summable.sum_le_tsum (Finset.range (N + 1))
          (fun j _ => by dsimp [f]; positivity)
    _ = 9 := hHas_f.tsum_eq

private lemma exp_minor_eq {m : ℕ} {r : ℕ} (hm : 1 ≤ m) :
    Real.exp (-(2 * ((2 * r + 1 : ℕ) : ℝ) * Real.log (m : ℝ)) / 2) =
      1 / (m : ℝ) ^ (2 * r + 1) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have harg : -(2 * ((2 * r + 1 : ℕ) : ℝ) * Real.log (m : ℝ)) / 2 =
      ((2 * r + 1 : ℕ) : ℝ) * (-Real.log (m : ℝ)) := by
    push_cast
    ring
  rw [harg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hmR, inv_pow, one_div]

private lemma near_exp_sum_le {p m r : ℕ} [NeZero p] (hp : Nat.Prime p)
    (b : Fin m → ZMod p) (hb : ∀ i, b i ≠ 0) (hm : 1 ≤ m)
    (hT : 2 * ((2 * r + 1 : ℕ) : ℝ) * Real.log (m : ℝ) + 1 ≤ (m : ℝ) / 4) :
    ((p : ℝ)⁻¹) *
        (∑ ξ ∈ (Finset.univ : Finset (ZMod p)).filter
          (fun ξ => PhiE b ξ < 2 * ((2 * r + 1 : ℕ) : ℝ) * Real.log (m : ℝ)),
          Real.exp (-(PhiE b ξ) / 2)) ≤
      36 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) / Real.sqrt (m : ℝ) +
        (2 * ((2 * r + 1 : ℕ) : ℝ) * Real.log (m : ℝ) + 1) / (p : ℝ) := by
  classical
  let T0 : ℝ := 2 * ((2 * r + 1 : ℕ) : ℝ) * Real.log (m : ℝ)
  let E := Elevel b ((m : ℝ) / 4)
  let near := (Finset.univ : Finset (ZMod p)).filter fun ξ => PhiE b ξ < T0
  let N := Nat.floor T0
  let g : ZMod p → ℕ := fun ξ => Nat.floor (PhiE b ξ)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hT0_nonneg : 0 ≤ T0 := by
    have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have hcoef : (0 : ℝ) ≤ 2 * ((2 * r + 1 : ℕ) : ℝ) := by positivity
    dsimp [T0]
    exact mul_nonneg hcoef hlog
  have hT0_le : T0 + 1 ≤ (m : ℝ) / 4 := by simpa [T0] using hT
  have hmap : ∀ ξ ∈ near, g ξ ∈ Finset.range (N + 1) := by
    intro ξ hξ
    have hlt : PhiE b ξ < T0 := (Finset.mem_filter.mp hξ).2
    have hfloor_le : (g ξ : ℝ) ≤ PhiE b ξ := Nat.floor_le (PhiE_nonneg b ξ)
    have hleT : (g ξ : ℝ) ≤ T0 := le_of_lt (lt_of_le_of_lt hfloor_le hlt)
    have hgle : g ξ ≤ N := Nat.le_floor (a := T0) (n := g ξ) hleT
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hgle)
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := near)
    (t := Finset.range (N + 1)) (g := g) hmap
    (fun ξ : ZMod p => Real.exp (-(PhiE b ξ) / 2))
  have hshell_all : ∀ j ∈ Finset.range (N + 1),
      (∑ ξ ∈ near.filter (fun ξ => g ξ = j), Real.exp (-(PhiE b ξ) / 2)) ≤
        (2 / 3 : ℝ) ^ j * (Elevel b ((j : ℝ) + 1)).card := by
    intro j hj
    have hj_le_N : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hN_le_T0 : (N : ℝ) ≤ T0 := Nat.floor_le hT0_nonneg
    have hj_le_T0 : (j : ℝ) ≤ T0 :=
      le_trans (Nat.cast_le.mpr hj_le_N) hN_le_T0
    have hj1_le_m4 : ((j : ℝ) + 1) ≤ (m : ℝ) / 4 := by linarith
    have hterm : ∀ ξ ∈ near.filter (fun ξ => g ξ = j),
        Real.exp (-(PhiE b ξ) / 2) ≤ (2 / 3 : ℝ) ^ j := by
      intro ξ hξ
      have hξnear : ξ ∈ near := (Finset.mem_filter.mp hξ).1
      have hgj : g ξ = j := (Finset.mem_filter.mp hξ).2
      have hfloor_le : (g ξ : ℝ) ≤ PhiE b ξ := Nat.floor_le (PhiE_nonneg b ξ)
      have h1 : Real.exp (-(PhiE b ξ) / 2) ≤ Real.exp (-((g ξ : ℝ)) / 2) := by
        apply Real.exp_le_exp.mpr
        linarith
      have h2 := exp_neg_half_nat_le (g ξ)
      have h12 := le_trans h1 h2
      simpa [hgj] using h12
    have hsubset : near.filter (fun ξ => g ξ = j) ⊆
        Elevel b ((j : ℝ) + 1) := by
      intro ξ hξ
      have hgj : g ξ = j := (Finset.mem_filter.mp hξ).2
      have hfloor_lt : PhiE b ξ < (g ξ : ℝ) + 1 := Nat.lt_floor_add_one (PhiE b ξ)
      rw [hgj] at hfloor_lt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, le_of_lt hfloor_lt⟩
    have hcard_le : (near.filter (fun ξ => g ξ = j)).card ≤
        (Elevel b ((j : ℝ) + 1)).card := Finset.card_le_card hsubset
    have hpow_nonneg : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ j := by positivity
    calc (∑ ξ ∈ near.filter (fun ξ => g ξ = j), Real.exp (-(PhiE b ξ) / 2))
        ≤ ∑ _ξ ∈ near.filter (fun ξ => g ξ = j), (2 / 3 : ℝ) ^ j :=
          Finset.sum_le_sum hterm
      _ = ((near.filter (fun ξ => g ξ = j)).card : ℝ) * (2 / 3 : ℝ) ^ j := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Elevel b ((j : ℝ) + 1)).card * (2 / 3 : ℝ) ^ j := by
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hpow_nonneg
      _ = (2 / 3 : ℝ) ^ j * (Elevel b ((j : ℝ) + 1)).card := by ring
  have hshell_bound : ∀ j ∈ Finset.range (N + 1),
      ((p : ℝ)⁻¹) *
        (∑ ξ ∈ near.filter (fun ξ => g ξ = j), Real.exp (-(PhiE b ξ) / 2)) ≤
        (2 / 3 : ℝ) ^ j *
          (4 * Real.sqrt (((j : ℝ) + 1) / (m : ℝ)) *
            (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) + 1 / (p : ℝ)) := by
    intro j hj
    have hj_le_N : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hN_le_T0 : (N : ℝ) ≤ T0 := Nat.floor_le hT0_nonneg
    have hj_le_T0 : (j : ℝ) ≤ T0 :=
      le_trans (Nat.cast_le.mpr hj_le_N) hN_le_T0
    have hj1_ge1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hj1_le_m4 : ((j : ℝ) + 1) ≤ (m : ℝ) / 4 := by linarith
    have hsh := Elevel_shell_le hp b hb hm (t := (j : ℝ) + 1) hj1_ge1 hj1_le_m4
    have hf := hshell_all j hj
    have hpow_nonneg : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ j := by positivity
    have hEratio_nonneg : 0 ≤
        ((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ) := by positivity
    calc ((p : ℝ)⁻¹) *
          (∑ ξ ∈ near.filter (fun ξ => g ξ = j), Real.exp (-(PhiE b ξ) / 2))
        ≤ ((p : ℝ)⁻¹) *
            ((2 / 3 : ℝ) ^ j * (Elevel b ((j : ℝ) + 1)).card) :=
          mul_le_mul_of_nonneg_left hf (by positivity)
      _ = (2 / 3 : ℝ) ^ j * (((Elevel b ((j : ℝ) + 1)).card : ℝ) / (p : ℝ)) := by
          field_simp [hpR.ne']
      _ ≤ (2 / 3 : ℝ) ^ j *
          (4 * Real.sqrt (((j : ℝ) + 1) / (m : ℝ)) *
            (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) + 1 / (p : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hsh hpow_nonneg
  have hsum_bound :
      ((p : ℝ)⁻¹) * ∑ ξ ∈ near, Real.exp (-(PhiE b ξ) / 2) ≤
        (∑ j ∈ Finset.range (N + 1),
          (2 / 3 : ℝ) ^ j *
            (4 * Real.sqrt (((j : ℝ) + 1) / (m : ℝ)) *
              (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) + 1 / (p : ℝ))) := by
    rw [← hfiber, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact hshell_bound j hj
  have hsplit_geo :
      (∑ j ∈ Finset.range (N + 1),
        (2 / 3 : ℝ) ^ j *
          (4 * Real.sqrt (((j : ℝ) + 1) / (m : ℝ)) *
            (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) + 1 / (p : ℝ))) ≤
      4 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) / Real.sqrt (m : ℝ) *
        (∑ j ∈ Finset.range (N + 1),
          (2 / 3 : ℝ) ^ j * Real.sqrt ((j : ℝ) + 1)) +
        ((N : ℝ) + 1) / (p : ℝ) := by
    have hm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
    have hsum_div : (∑ j ∈ Finset.range (N + 1),
        (2 / 3 : ℝ) ^ j * Real.sqrt (((j : ℝ) + 1) / (m : ℝ))) =
        (1 / Real.sqrt (m : ℝ)) *
          (∑ j ∈ Finset.range (N + 1),
            (2 / 3 : ℝ) ^ j * Real.sqrt ((j : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hj1_nonneg : (0 : ℝ) ≤ (j : ℝ) + 1 :=
        add_nonneg (Nat.cast_nonneg j) zero_le_one
      rw [Real.sqrt_div hj1_nonneg]
      field_simp [hm_pos.ne']
    have hcollapse : ∀ j ∈ Finset.range (N + 1),
        (2 / 3 : ℝ) ^ j *
          (4 * Real.sqrt (((j : ℝ) + 1) / (m : ℝ)) *
            (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) + 1 / (p : ℝ)) =
        (4 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) *
            ((2 / 3 : ℝ) ^ j * Real.sqrt (((j : ℝ) + 1) / (m : ℝ)))) +
          (2 / 3 : ℝ) ^ j * (1 / (p : ℝ)) := by
      intro j _
      ring
    have hc1 : (∑ j ∈ Finset.range (N + 1),
        4 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) *
          ((2 / 3 : ℝ) ^ j * Real.sqrt (((j : ℝ) + 1) / (m : ℝ)))) =
        4 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) *
          (∑ j ∈ Finset.range (N + 1),
            (2 / 3 : ℝ) ^ j * Real.sqrt (((j : ℝ) + 1) / (m : ℝ))) := by
      rw [Finset.mul_sum]
    have htail : (∑ j ∈ Finset.range (N + 1),
        (2 / 3 : ℝ) ^ j * (1 / (p : ℝ))) ≤ ((N : ℝ) + 1) / (p : ℝ) := by
      have hterm : ∀ j ∈ Finset.range (N + 1),
          (2 / 3 : ℝ) ^ j * (1 / (p : ℝ)) ≤ (1 : ℝ) / (p : ℝ) := by
        intro j _
        have hpoweq : (2 / 3 : ℝ) ^ j ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        have h1p : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
        nlinarith
      calc (∑ j ∈ Finset.range (N + 1),
            (2 / 3 : ℝ) ^ j * (1 / (p : ℝ)))
          ≤ ∑ _j ∈ Finset.range (N + 1), (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum hterm
        _ = ((N + 1 : ℕ) : ℝ) * (1 / (p : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
        _ = ((N : ℝ) + 1) / (p : ℝ) := by push_cast; ring
    calc (∑ j ∈ Finset.range (N + 1),
          (2 / 3 : ℝ) ^ j *
            (4 * Real.sqrt (((j : ℝ) + 1) / (m : ℝ)) *
              (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) + 1 / (p : ℝ)))
        = (∑ j ∈ Finset.range (N + 1),
            4 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) *
              ((2 / 3 : ℝ) ^ j * Real.sqrt (((j : ℝ) + 1) / (m : ℝ)))) +
            (∑ j ∈ Finset.range (N + 1),
              (2 / 3 : ℝ) ^ j * (1 / (p : ℝ))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl hcollapse
      _ = 4 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) *
            (∑ j ∈ Finset.range (N + 1),
              (2 / 3 : ℝ) ^ j * Real.sqrt (((j : ℝ) + 1) / (m : ℝ))) +
            (∑ j ∈ Finset.range (N + 1),
              (2 / 3 : ℝ) ^ j * (1 / (p : ℝ))) := by rw [hc1]
      _ ≤ 4 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) *
            (∑ j ∈ Finset.range (N + 1),
              (2 / 3 : ℝ) ^ j * Real.sqrt (((j : ℝ) + 1) / (m : ℝ))) +
            ((N : ℝ) + 1) / (p : ℝ) := add_le_add le_rfl htail
      _ = 4 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) / Real.sqrt (m : ℝ) *
            (∑ j ∈ Finset.range (N + 1),
              (2 / 3 : ℝ) ^ j * Real.sqrt ((j : ℝ) + 1)) +
            ((N : ℝ) + 1) / (p : ℝ) := by
          rw [hsum_div]
          field_simp [hm_pos.ne']
  have hEratio_nonneg : 0 ≤
      ((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ) := by positivity
  have hfirst_nonneg : 0 ≤ 4 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) /
      Real.sqrt (m : ℝ) := by positivity
  have hgeo9 := shell_sum_le_nine N
  have hfirst_le : 4 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) /
        Real.sqrt (m : ℝ) *
        (∑ j ∈ Finset.range (N + 1),
          (2 / 3 : ℝ) ^ j * Real.sqrt ((j : ℝ) + 1)) ≤
      36 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) / Real.sqrt (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hgeo9 hfirst_nonneg
    calc 4 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) /
          Real.sqrt (m : ℝ) *
          (∑ j ∈ Finset.range (N + 1),
            (2 / 3 : ℝ) ^ j * Real.sqrt ((j : ℝ) + 1))
        ≤ 4 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) /
            Real.sqrt (m : ℝ) * 9 := this
      _ = 36 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) /
            Real.sqrt (m : ℝ) := by ring
  have hN_le : (N : ℝ) + 1 ≤ T0 + 1 := by
    have hN_le_T0 : (N : ℝ) ≤ T0 := Nat.floor_le hT0_nonneg
    linarith
  have hN_div_le : ((N : ℝ) + 1) / (p : ℝ) ≤ (T0 + 1) / (p : ℝ) :=
    div_le_div_of_nonneg_right hN_le (le_of_lt hpR)
  have hfinal_near :
      ((p : ℝ)⁻¹) * ∑ ξ ∈ near, Real.exp (-(PhiE b ξ) / 2) ≤
        36 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) / Real.sqrt (m : ℝ) +
          (T0 + 1) / (p : ℝ) := by
    calc ((p : ℝ)⁻¹) * ∑ ξ ∈ near, Real.exp (-(PhiE b ξ) / 2)
        ≤ (∑ j ∈ Finset.range (N + 1),
            (2 / 3 : ℝ) ^ j *
              (4 * Real.sqrt (((j : ℝ) + 1) / (m : ℝ)) *
                (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) + 1 / (p : ℝ))) :=
          hsum_bound
      _ ≤ 4 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) /
            Real.sqrt (m : ℝ) *
            (∑ j ∈ Finset.range (N + 1),
              (2 / 3 : ℝ) ^ j * Real.sqrt ((j : ℝ) + 1)) +
            ((N : ℝ) + 1) / (p : ℝ) := hsplit_geo
      _ ≤ 36 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) /
            Real.sqrt (m : ℝ) + (T0 + 1) / (p : ℝ) :=
          add_le_add hfirst_le hN_div_le
  simpa [near, T0] using hfinal_near

private lemma boolProb_le_large {p m r : ℕ} [NeZero p] (hp : Nat.Prime p)
    (b : Fin m → ZMod p) (hb : ∀ i, b i ≠ 0) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hT : 2 * ((2 * r + 1 : ℕ) : ℝ) * Real.log (m : ℝ) + 1 ≤ (m : ℝ) / 4)
    (hpLarge : 4 * (m : ℝ) ^ (2 * r + 2) < (p : ℝ)) :
    ∀ y : ZMod p, boolProb b y ≤
      38 * (halaszCountMod b r : ℝ) /
        ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) := by
  classical
  intro y
  let T0 : ℝ := 2 * ((2 * r + 1 : ℕ) : ℝ) * Real.log (m : ℝ)
  let E := Elevel b ((m : ℝ) / 4)
  let P : ZMod p → Prop := fun ξ => T0 ≤ PhiE b ξ
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hT0_le : T0 + 1 ≤ (m : ℝ) / 4 := by simpa [T0] using hT
  have hT0_nonneg : 0 ≤ T0 := by
    have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have hcoef : (0 : ℝ) ≤ 2 * ((2 * r + 1 : ℕ) : ℝ) := by positivity
    dsimp [T0]
    exact mul_nonneg hcoef hlog
  have hdenpos : (0 : ℝ) < (m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ) :=
    mul_pos (pow_pos hmR _) (Real.sqrt_pos.mpr hmR)
  have hR1 : (1 : ℝ) ≤ (halaszCountMod b r : ℝ) := by
    exact_mod_cast halaszCountMod_ge_one (p := p) b hm
  have hfourier := boolProb_le_fourier b y
  have hexp : boolProb b y ≤
      ((p : ℝ)⁻¹) * ∑ ξ : ZMod p, Real.exp (-(PhiE b ξ) / 2) := by
    refine le_trans hfourier ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro ξ _
    exact prod_charAvg_le_exp b ξ
  let minor := (Finset.univ : Finset (ZMod p)).filter P
  let near := (Finset.univ : Finset (ZMod p)).filter fun ξ => ¬ P ξ
  have hsplit : (∑ ξ : ZMod p, Real.exp (-(PhiE b ξ) / 2)) =
      (∑ ξ ∈ minor, Real.exp (-(PhiE b ξ) / 2)) +
      (∑ ξ ∈ near, Real.exp (-(PhiE b ξ) / 2)) := by
    dsimp [minor, near]
    exact (Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (ZMod p)) P
      (fun ξ => Real.exp (-(PhiE b ξ) / 2))).symm
  have hminor_sum : ((p : ℝ)⁻¹) *
      (∑ ξ ∈ minor, Real.exp (-(PhiE b ξ) / 2)) ≤ Real.exp (-(T0) / 2) := by
    have hterm : ∀ ξ ∈ minor, Real.exp (-(PhiE b ξ) / 2) ≤ Real.exp (-T0 / 2) := by
      intro ξ hξ
      have hge : T0 ≤ PhiE b ξ := (Finset.mem_filter.mp hξ).2
      apply Real.exp_le_exp.mpr
      linarith
    have hsum_le : (∑ ξ ∈ minor, Real.exp (-(PhiE b ξ) / 2)) ≤
        ∑ ξ ∈ minor, Real.exp (-T0 / 2) := Finset.sum_le_sum hterm
    have hminor_le_all : (∑ ξ ∈ minor, Real.exp (-T0 / 2)) ≤
        ∑ _ξ : ZMod p, Real.exp (-T0 / 2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ minor)
      intro _ _ _
      positivity
    have hall : (∑ _ξ : ZMod p, Real.exp (-T0 / 2)) =
        (p : ℝ) * Real.exp (-T0 / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card]
    calc ((p : ℝ)⁻¹) * (∑ ξ ∈ minor, Real.exp (-(PhiE b ξ) / 2))
        ≤ ((p : ℝ)⁻¹) * ((p : ℝ) * Real.exp (-T0 / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_trans hsum_le (by rw [← hall]; exact hminor_le_all)
      _ = Real.exp (-T0 / 2) := by field_simp [hpR.ne']
  have hminor_R : Real.exp (-T0 / 2) ≤
      (halaszCountMod b r : ℝ) / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) := by
    have hexp_eq : Real.exp (-T0 / 2) = 1 / (m : ℝ) ^ (2 * r + 1) := by
      dsimp [T0]
      exact exp_minor_eq (m := m) (r := r) hm
    rw [hexp_eq]
    have hsqrt_le_m : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      have h := Real.sqrt_le_sqrt (show (m : ℝ) ≤ (m : ℝ) ^ 2 by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith)
      rwa [Real.sqrt_sq (le_of_lt hmR)] at h
    have hden_le : (m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ) ≤ (m : ℝ) ^ (2 * r + 1) := by
      calc (m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)
          ≤ (m : ℝ) ^ (2 * r) * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_le_m (by positivity)
        _ = (m : ℝ) ^ (2 * r + 1) := by ring
    have h1 : 1 / (m : ℝ) ^ (2 * r + 1) ≤
        1 / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) :=
      one_div_le_one_div_of_le hdenpos hden_le
    have h2 : (1 : ℝ) / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) ≤
        (halaszCountMod b r : ℝ) / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) :=
      div_le_div_of_nonneg_right hR1 (le_of_lt hdenpos)
    exact le_trans h1 h2
  have hnear_sum : ((p : ℝ)⁻¹) *
      (∑ ξ ∈ near, Real.exp (-(PhiE b ξ) / 2)) ≤
      36 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) / Real.sqrt (m : ℝ) +
        (T0 + 1) / (p : ℝ) := by
    have hnear_eq : near = (Finset.univ : Finset (ZMod p)).filter
        (fun ξ => PhiE b ξ < T0) := by
      ext ξ
      simp [near, P, not_le]
    rw [hnear_eq]
    have hT : 2 * ((2 * r + 1 : ℕ) : ℝ) * Real.log (m : ℝ) + 1 ≤ (m : ℝ) / 4 := hT
    have h := near_exp_sum_le hp b hb hm hT
    simpa [T0] using h
  have hnear_shell : 36 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) /
      Real.sqrt (m : ℝ) ≤
      36 * ((halaszCountMod b r : ℝ) / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ))) := by
    have hmarkov := Ebase_card_markov (p := p) (m := m) (r := r) b hm
    have hcoeff : (0 : ℝ) ≤ 36 / Real.sqrt (m : ℝ) := by positivity
    calc 36 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) / Real.sqrt (m : ℝ)
        = (36 / Real.sqrt (m : ℝ)) *
            (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) := by ring
      _ ≤ (36 / Real.sqrt (m : ℝ)) *
            ((halaszCountMod b r : ℝ) / (m : ℝ) ^ (2 * r)) :=
          mul_le_mul_of_nonneg_left hmarkov hcoeff
      _ = 36 * ((halaszCountMod b r : ℝ) /
            ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ))) := by
          field_simp [hmR.ne']
  have htail : (T0 + 1) / (p : ℝ) ≤
      (halaszCountMod b r : ℝ) / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) := by
    have hmT_pos : (0 : ℝ) < (m : ℝ) / 4 := by positivity
    have hApos : (0 : ℝ) < 4 * (m : ℝ) ^ (2 * r + 2) := by positivity
    have h1 : (T0 + 1) / (p : ℝ) ≤ ((m : ℝ) / 4) / (p : ℝ) :=
      div_le_div_of_nonneg_right hT0_le (le_of_lt hpR)
    have h2 : ((m : ℝ) / 4) / (p : ℝ) ≤
        ((m : ℝ) / 4) / (4 * (m : ℝ) ^ (2 * r + 2)) := by
      rw [div_le_div_iff₀ hpR hApos]
      nlinarith [hmT_pos, hpLarge]
    have h3 : ((m : ℝ) / 4) / (4 * (m : ℝ) ^ (2 * r + 2)) =
        1 / (16 * (m : ℝ) ^ (2 * r + 1)) := by
      field_simp [hmR.ne']
      ring
    have hsqrt_le_m : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      have h := Real.sqrt_le_sqrt (show (m : ℝ) ≤ (m : ℝ) ^ 2 by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith)
      rwa [Real.sqrt_sq (le_of_lt hmR)] at h
    have hden_le : (m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ) ≤
        16 * (m : ℝ) ^ (2 * r + 1) := by
      calc (m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)
          ≤ (m : ℝ) ^ (2 * r) * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_le_m (by positivity)
        _ = (m : ℝ) ^ (2 * r + 1) := by ring
        _ ≤ 16 * (m : ℝ) ^ (2 * r + 1) := by nlinarith [pow_pos hmR (2 * r + 1)]
    have h4 : 1 / (16 * (m : ℝ) ^ (2 * r + 1)) ≤
        1 / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) :=
      one_div_le_one_div_of_le hdenpos hden_le
    have h5 : (1 : ℝ) / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) ≤
        (halaszCountMod b r : ℝ) / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) :=
      div_le_div_of_nonneg_right hR1 (le_of_lt hdenpos)
    calc (T0 + 1) / (p : ℝ) ≤ ((m : ℝ) / 4) / (p : ℝ) := h1
      _ ≤ ((m : ℝ) / 4) / (4 * (m : ℝ) ^ (2 * r + 2)) := h2
      _ = 1 / (16 * (m : ℝ) ^ (2 * r + 1)) := h3
      _ ≤ 1 / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) := h4
      _ ≤ (halaszCountMod b r : ℝ) /
            ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) := h5
  have hcalc : boolProb b y ≤
      (halaszCountMod b r : ℝ) / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) +
      (36 * ((halaszCountMod b r : ℝ) /
          ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ))) +
        (halaszCountMod b r : ℝ) / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ))) := by
    calc boolProb b y
        ≤ ((p : ℝ)⁻¹) * ∑ ξ : ZMod p, Real.exp (-(PhiE b ξ) / 2) := hexp
      _ = ((p : ℝ)⁻¹) * (∑ ξ ∈ minor, Real.exp (-(PhiE b ξ) / 2)) +
            ((p : ℝ)⁻¹) * (∑ ξ ∈ near, Real.exp (-(PhiE b ξ) / 2)) := by
          rw [hsplit]
          ring
      _ ≤ Real.exp (-T0 / 2) +
            (36 * (((Elevel b ((m : ℝ) / 4)).card : ℝ) / (p : ℝ)) / Real.sqrt (m : ℝ) +
              (T0 + 1) / (p : ℝ)) := add_le_add hminor_sum hnear_sum
      _ ≤ (halaszCountMod b r : ℝ) / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) +
            (36 * ((halaszCountMod b r : ℝ) /
                ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ))) +
              (halaszCountMod b r : ℝ) / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ))) := by
          apply add_le_add hminor_R
          apply add_le_add hnear_shell htail
  calc boolProb b y
      ≤ (halaszCountMod b r : ℝ) / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) +
          (36 * ((halaszCountMod b r : ℝ) /
              ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ))) +
            (halaszCountMod b r : ℝ) / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ))) := hcalc
    _ = 38 * (halaszCountMod b r : ℝ) /
          ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) := by ring

/-! ## Freiman embedding and transfer to `ZMod p` -/

private lemma int_eq_zero_of_dvd_of_abs_lt {p : ℕ} {d : ℤ} (hdvd : (p : ℤ) ∣ d)
    (habs : |d| < (p : ℤ)) : d = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  by_contra hk0
  have hkne : k ≠ 0 := by
    intro h
    exact hk0 (by simp [h])
  have hkabs : (1 : ℤ) ≤ |k| := by
    rcases lt_or_gt_of_ne hkne with hneg | hpos
    · have : k ≤ -1 := by omega
      rw [abs_of_neg (by omega)]
      omega
    · rw [abs_of_pos hpos]
      omega
  have hpne : 0 < p := by
    by_contra hp0
    have : p = 0 := by omega
    subst this
    simp at habs
  have habs_eq : |(p : ℤ) * k| = (p : ℤ) * |k| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (p : ℤ))]
  rw [habs_eq] at habs
  have hge : (p : ℤ) * |k| ≥ (p : ℤ) := by
    have hp1 : (p : ℤ) ≥ 1 := by exact_mod_cast hpne
    nlinarith
  linarith

private lemma intCast_eq_of_abs_le {p : ℕ} {M : ℕ} {x y : ℤ}
    (hp : 2 * M < p) (hx : |x| ≤ (M : ℤ)) (hy : |y| ≤ (M : ℤ))
    (h : ((x : ℤ) : ZMod p) = ((y : ℤ) : ZMod p)) : x = y := by
  have hdvd : (p : ℤ) ∣ (y - x) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mp h
  have habs : |y - x| < (p : ℤ) := by
    have h1 : |y - x| ≤ |y| + |x| := abs_sub _ _
    have h2 : |y| + |x| ≤ 2 * (M : ℤ) := by linarith
    have h3 : (2 * (M : ℤ)) < (p : ℤ) := by exact_mod_cast hp
    linarith
  have hzero := int_eq_zero_of_dvd_of_abs_lt hdvd habs
  linarith

private lemma freiman_sum_iff {V : Finset ℝ} {K : ℕ} {φ : ℝ → ℤ}
    (hφ : ∀ (s1 s2 : Multiset ℝ),
      (∀ x ∈ s1, x ∈ V) → (∀ x ∈ s2, x ∈ V) →
      s1.card ≤ K → s2.card ≤ K →
      (s1.sum = s2.sum ↔ (s1.map φ).sum = (s2.map φ).sum))
    {n : ℕ} (hn : n ≤ K) (f g : Fin n → ℝ)
    (hf : ∀ i, f i ∈ V) (hg : ∀ i, g i ∈ V) :
    (∑ i, f i = ∑ i, g i) ↔ (∑ i, φ (f i) = ∑ i, φ (g i)) := by
  let s1 : Multiset ℝ := Finset.univ.val.map f
  let s2 : Multiset ℝ := Finset.univ.val.map g
  have hs1card : s1.card = n := by simp [s1]
  have hs2card : s2.card = n := by simp [s2]
  have hs1sum : s1.sum = ∑ i, f i := by
    have h := Finset.sum_eq_multiset_sum (Finset.univ : Finset (Fin n)) f
    simpa [s1] using h.symm
  have hs2sum : s2.sum = ∑ i, g i := by
    have h := Finset.sum_eq_multiset_sum (Finset.univ : Finset (Fin n)) g
    simpa [s2] using h.symm
  have hs1map : (s1.map φ).sum = ∑ i, φ (f i) := by
    have h := Finset.sum_eq_multiset_sum (Finset.univ : Finset (Fin n))
      (fun i => φ (f i))
    have hmap : s1.map φ = Finset.univ.val.map (fun i => φ (f i)) := by
      dsimp [s1]
      rw [Multiset.map_map]
      rfl
    rw [hmap, ← h]
  have hs2map : (s2.map φ).sum = ∑ i, φ (g i) := by
    have h := Finset.sum_eq_multiset_sum (Finset.univ : Finset (Fin n))
      (fun i => φ (g i))
    have hmap : s2.map φ = Finset.univ.val.map (fun i => φ (g i)) := by
      dsimp [s2]
      rw [Multiset.map_map]
      rfl
    rw [hmap, ← h]
  have hs1mem : ∀ x ∈ s1, x ∈ V := by
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact hf i
  have hs2mem : ∀ x ∈ s2, x ∈ V := by
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact hg i
  have h := hφ s1 s2 hs1mem hs2mem (by rw [hs1card]; exact hn)
    (by rw [hs2card]; exact hn)
  rw [hs1sum, hs2sum, hs1map, hs2map] at h
  exact h

private def bernoulliCount {m : ℕ} (a : Fin m → ℝ) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun η : Fin m → Bool =>
    (∑ i : Fin m, if η i then a i else 0) = x).card

private def halaszCountReal {m : ℕ} (a : Fin m → ℝ) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun q : (Fin (2 * r) → Fin m) × (Fin (2 * r) → Bool) =>
    (∑ j : Fin (2 * r),
      (if q.2 j then (1 : ℝ) else -1) * a (q.1 j)) = 0).card

private lemma halaszCountReal_ge_one {m : ℕ} {r : ℕ} (a : Fin m → ℝ)
    (hm : 1 ≤ m) : 1 ≤ halaszCountReal a r := by
  simpa [halaszCountReal] using
    halasz_count_ge_one (R := ℝ) (m := m) (r := r) a hm

private lemma bernoulli_count_transfer {p m : ℕ} [NeZero p]
    {V : Finset ℝ} {K : ℕ} {φ : ℝ → ℤ}
    (hφ0 : φ 0 = 0)
    (hφ : ∀ (s1 s2 : Multiset ℝ),
      (∀ x ∈ s1, x ∈ V) → (∀ x ∈ s2, x ∈ V) →
      s1.card ≤ K → s2.card ≤ K →
      (s1.sum = s2.sum ↔ (s1.map φ).sum = (s2.map φ).sum))
    (a : Fin m → ℝ) (x : ℝ) (hm : 1 ≤ m) (hKm : m ≤ K)
    (ha0 : ∀ i, a i ∈ V) (hxV : x ∈ V) (h0V : (0 : ℝ) ∈ V)
    (B : ℕ) (hB_ai : ∀ i, |φ (a i)| ≤ (B : ℤ)) (hB_x : |φ x| ≤ (B : ℤ))
    (h2mB : 2 * m * B < p) :
    let b : Fin m → ZMod p := fun i => (φ (a i) : ZMod p)
    let y : ZMod p := (φ x : ZMod p)
    bernoulliCount a x =
      (Finset.univ.filter fun η : Fin m → Bool =>
        (∑ i : Fin m, if η i then b i else 0) = y).card := by
  classical
  let b : Fin m → ZMod p := fun i => (φ (a i) : ZMod p)
  let y : ZMod p := (φ x : ZMod p)
  let i0 : Fin m := ⟨0, by omega⟩
  let gx : Fin m → ℝ := fun i => if i = i0 then x else 0
  have hgxV : ∀ i, gx i ∈ V := by
    intro i
    dsimp [gx]
    split_ifs
    · exact hxV
    · exact h0V
  have hsum_gx : (∑ i : Fin m, gx i) = x := by
    rw [Finset.sum_eq_single i0]
    · simp [gx]
    · intro i _ hi
      simp [gx, hi]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  have hint_abs : ∀ η : Fin m → Bool,
      |∑ i : Fin m, if η i then φ (a i) else 0| ≤ ((m * B : ℕ) : ℤ) := by
    intro η
    have h1 : |∑ i : Fin m, if η i then φ (a i) else 0| ≤
        ∑ i : Fin m, |if η i then φ (a i) else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : (∑ i : Fin m, |if η i then φ (a i) else 0|) ≤
        ∑ _i : Fin m, (B : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact hB_ai i
      · simp
    have h3 : (∑ _i : Fin m, (B : ℤ)) = ((m * B : ℕ) : ℤ) := by
      simp [Finset.sum_const]
    exact le_trans h1 (le_trans h2 (le_of_eq h3))
  have hη_iff : ∀ η : Fin m → Bool,
      (∑ i : Fin m, if η i then a i else 0) = x ↔
        (∑ i : Fin m, if η i then b i else 0) = y := by
    intro η
    let f : Fin m → ℝ := fun i => if η i then a i else 0
    have hfV : ∀ i, f i ∈ V := by
      intro i
      dsimp [f]
      split_ifs
      · exact ha0 i
      · exact h0V
    have hmap_f : (∑ i : Fin m, φ (f i)) =
        ∑ i : Fin m, if η i then φ (a i) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [f]
      split_ifs <;> simp [hφ0]
    have hmap_g : (∑ i : Fin m, φ (gx i)) = φ x := by
      rw [Finset.sum_eq_single i0]
      · simp [gx]
      · intro i _ hi
        simp [gx, hi, hφ0]
      · intro h
        exact absurd (Finset.mem_univ i0) h
    have hfreiman := freiman_sum_iff hφ hKm f gx hfV hgxV
    have hreal_iff : (∑ i : Fin m, f i) = x ↔
        (∑ i : Fin m, φ (f i)) = φ x := by
      have h1 : (∑ i : Fin m, f i) = x ↔
          (∑ i : Fin m, f i) = ∑ i : Fin m, gx i := by rw [hsum_gx]
      have h2 : (∑ i : Fin m, φ (f i)) = φ x ↔
          (∑ i : Fin m, φ (f i)) = ∑ i : Fin m, φ (gx i) := by rw [hmap_g]
      exact h1.trans (hfreiman.trans h2.symm)
    have hsum_abs_f : |∑ i : Fin m, φ (f i)| ≤ ((m * B : ℕ) : ℤ) := by
      simpa [hmap_f] using hint_abs η
    have hB_le_mB : B ≤ m * B := by
      calc B = 1 * B := (one_mul B).symm
        _ ≤ m * B := Nat.mul_le_mul_right B hm
    have hx_abs_m : |φ x| ≤ ((m * B : ℕ) : ℤ) := by
      have hle : (B : ℤ) ≤ ((m * B : ℕ) : ℤ) := by exact_mod_cast hB_le_mB
      exact le_trans hB_x hle
    have h2M_lt : 2 * (m * B) < p := by
      have hEq : 2 * (m * B) = 2 * m * B := by ring
      rwa [hEq]
    have hint_iff : (∑ i : Fin m, φ (f i)) = φ x ↔
        ((∑ i : Fin m, φ (f i) : ℤ) : ZMod p) = y := by
      constructor
      · intro h
        simp [y, h]
      · intro hcast
        exact intCast_eq_of_abs_le (p := p) (M := m * B) h2M_lt hsum_abs_f hx_abs_m hcast
    have hcast_f : ((∑ i : Fin m, φ (f i) : ℤ) : ZMod p) =
        ∑ i : Fin m, if η i then b i else 0 := by
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      dsimp [f, b]
      split_ifs
      · rfl
      · simp [hφ0]
    change (∑ i : Fin m, f i) = x ↔
      (∑ i : Fin m, if η i then b i else 0) = y
    rw [hreal_iff, hint_iff, hcast_f]
  have hcard : (Finset.univ.filter fun η : Fin m → Bool =>
      (∑ i : Fin m, if η i then a i else 0) = x).card =
      (Finset.univ.filter fun η : Fin m → Bool =>
        (∑ i : Fin m, if η i then b i else 0) = y).card := by
    congr 1
    ext η
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hη_iff η
  simpa [bernoulliCount, b, y] using hcard

private lemma halasz_count_transfer {p m r : ℕ} [NeZero p]
    {V : Finset ℝ} {K : ℕ} {φ : ℝ → ℤ}
    (hφ0 : φ 0 = 0)
    (hφ : ∀ (s1 s2 : Multiset ℝ),
      (∀ x ∈ s1, x ∈ V) → (∀ x ∈ s2, x ∈ V) →
      s1.card ≤ K → s2.card ≤ K →
      (s1.sum = s2.sum ↔ (s1.map φ).sum = (s2.map φ).sum))
    (a : Fin m → ℝ) (hK2r : 2 * r ≤ K)
    (ha : ∀ i, a i ∈ V) (hnega : ∀ i, -a i ∈ V) (h0V : (0 : ℝ) ∈ V)
    (hφ_neg : ∀ i, φ (-a i) = -φ (a i))
    (B : ℕ) (hB_ai : ∀ i, |φ (a i)| ≤ (B : ℤ))
    (h2rB : 2 * r * B < p) :
    let b : Fin m → ZMod p := fun i => (φ (a i) : ZMod p)
    halaszCountMod b r = halaszCountReal a r := by
  classical
  let b : Fin m → ZMod p := fun i => (φ (a i) : ZMod p)
  have hq_iff : ∀ q : (Fin (2 * r) → Fin m) × (Fin (2 * r) → Bool),
      ((∑ j : Fin (2 * r),
        (if q.2 j then (1 : ZMod p) else -1) * b (q.1 j)) = 0) ↔
      ((∑ j : Fin (2 * r),
        (if q.2 j then (1 : ℝ) else -1) * a (q.1 j)) = 0) := by
    intro q
    let f : Fin (2 * r) → ℝ := fun j =>
      if q.2 j then a (q.1 j) else -a (q.1 j)
    have hfV : ∀ j, f j ∈ V := by
      intro j
      dsimp [f]
      split_ifs
      · exact ha (q.1 j)
      · exact hnega (q.1 j)
    have hreal_f : (∑ j : Fin (2 * r),
        (if q.2 j then (1 : ℝ) else -1) * a (q.1 j)) = ∑ j : Fin (2 * r), f j := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [f]
      split_ifs <;> ring
    have hfreiman := freiman_sum_iff hφ hK2r f (fun _ : Fin (2 * r) => (0 : ℝ))
      hfV (fun _ => h0V)
    have hmap_f : (∑ j : Fin (2 * r), φ (f j)) =
        ∑ j : Fin (2 * r),
          (if q.2 j then (1 : ℤ) else -1) * φ (a (q.1 j)) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [f]
      split_ifs
      · simp
      · simp [hφ_neg]
    have hmap_zero : (∑ j : Fin (2 * r), φ (0 : ℝ)) = 0 := by
      simp [hφ0]
    have hint_abs : |∑ j : Fin (2 * r),
        (if q.2 j then (1 : ℤ) else -1) * φ (a (q.1 j))| ≤
        ((2 * r * B : ℕ) : ℤ) := by
      have h1 : |∑ j : Fin (2 * r),
          (if q.2 j then (1 : ℤ) else -1) * φ (a (q.1 j))| ≤
          ∑ j : Fin (2 * r),
            |(if q.2 j then (1 : ℤ) else -1) * φ (a (q.1 j))| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : (∑ j : Fin (2 * r),
            |(if q.2 j then (1 : ℤ) else -1) * φ (a (q.1 j))|) ≤
          ∑ _j : Fin (2 * r), (B : ℤ) := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs
        · simpa using hB_ai (q.1 j)
        · simp [hB_ai (q.1 j)]
      have h3 : (∑ _j : Fin (2 * r), (B : ℤ)) = ((2 * r * B : ℕ) : ℤ) := by
        simp [Finset.sum_const]
      exact le_trans h1 (le_trans h2 (le_of_eq h3))
    have hcast_q : ((∑ j : Fin (2 * r),
        (if q.2 j then (1 : ℤ) else -1) * φ (a (q.1 j)) : ℤ) : ZMod p) =
        ∑ j : Fin (2 * r),
          (if q.2 j then (1 : ZMod p) else -1) * b (q.1 j) := by
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      dsimp [b]
    have hint_zero_iff : (((∑ j : Fin (2 * r),
        (if q.2 j then (1 : ℤ) else -1) * φ (a (q.1 j)) : ℤ) : ZMod p) = 0) ↔
        ((∑ j : Fin (2 * r),
          (if q.2 j then (1 : ℤ) else -1) * φ (a (q.1 j))) = 0) := by
      constructor
      · intro hz
        have hdvd : (p : ℤ) ∣ (∑ j : Fin (2 * r),
            (if q.2 j then (1 : ℤ) else -1) * φ (a (q.1 j))) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
        have habs_lt : |∑ j : Fin (2 * r),
            (if q.2 j then (1 : ℤ) else -1) * φ (a (q.1 j))| < (p : ℤ) := by
          have hle := hint_abs
          have hltNat : 2 * r * B < p := h2rB
          have hltInt := (Int.ofNat_lt.mpr hltNat : ((2 * r * B : ℕ) : ℤ) < (p : ℤ))
          linarith
        exact int_eq_zero_of_dvd_of_abs_lt hdvd habs_lt
      · intro hz
        rw [hz]
        simp
    have hreal_zero_iff : (∑ j : Fin (2 * r), f j = 0) ↔
        (∑ j : Fin (2 * r),
          (if q.2 j then (1 : ℤ) else -1) * φ (a (q.1 j)) = 0) := by
      have hzero_g : (∑ _j : Fin (2 * r), (0 : ℝ)) = 0 := by simp
      have hzero_phi0 : (∑ _j : Fin (2 * r), φ (0 : ℝ)) = 0 := by
        simp [hφ0]
      have h1 : (∑ j : Fin (2 * r), f j) = 0 ↔
          (∑ j : Fin (2 * r), f j) = ∑ _j : Fin (2 * r), (0 : ℝ) := by
        rw [hzero_g]
      have h2 : (∑ j : Fin (2 * r), φ (f j)) = ∑ _j : Fin (2 * r), φ (0 : ℝ) ↔
          (∑ j : Fin (2 * r), φ (f j)) = 0 := by
        rw [hzero_phi0]
      have h3 : (∑ j : Fin (2 * r), φ (f j)) = 0 ↔
          (∑ j : Fin (2 * r),
            (if q.2 j then (1 : ℤ) else -1) * φ (a (q.1 j)) = 0) := by
        rw [hmap_f]
      exact h1.trans (hfreiman.trans (h2.trans h3))
    constructor
    · intro hmod
      rw [← hcast_q] at hmod
      have hint0 := (hint_zero_iff).mp hmod
      have hreal0 := (hreal_zero_iff).mpr hint0
      rw [hreal_f]
      exact hreal0
    · intro hreal
      have hreal_f0 : (∑ j : Fin (2 * r), f j) = 0 := by
        rw [← hreal_f]
        exact hreal
      have hint0 := (hreal_zero_iff).mp hreal_f0
      have hcast0 : (((∑ j : Fin (2 * r),
          (if q.2 j then (1 : ℤ) else -1) * φ (a (q.1 j)) : ℤ) : ZMod p) = 0) :=
        (hint_zero_iff).mpr hint0
      rw [hcast_q] at hcast0
      exact hcast0
  have hfilter : (Finset.univ.filter fun q :
      (Fin (2 * r) → Fin m) × (Fin (2 * r) → Bool) =>
      (∑ j : Fin (2 * r),
        (if q.2 j then (1 : ZMod p) else -1) * b (q.1 j)) = 0) =
      (Finset.univ.filter fun q :
      (Fin (2 * r) → Fin m) × (Fin (2 * r) → Bool) =>
      (∑ j : Fin (2 * r),
        (if q.2 j then (1 : ℝ) else -1) * a (q.1 j)) = 0) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hq_iff q
  simpa [halaszCountMod, halaszCountReal, b] using congrArg Finset.card hfilter

private lemma bernoulli_bound_analytic {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hT : 2 * ((2 * r + 1 : ℕ) : ℝ) * Real.log (m : ℝ) + 1 ≤ (m : ℝ) / 4) :
    ∀ (a : Fin m → ℝ), (∀ i, a i ≠ 0) → ∀ x : ℝ,
      ((bernoulliCount a x : ℝ) / (2 : ℝ) ^ m) ≤
        38 * (halaszCountReal a r : ℝ) /
          ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) := by
  classical
  intro a ha x
  let V : Finset ℝ := (({0, x} : Finset ℝ) ∪ Finset.univ.image a) ∪
    Finset.univ.image (fun i => -a i)
  let K : ℕ := m + 2 * r + 2
  obtain ⟨φ, hφ0, hφ⟩ := tao_vu_freiman_iso_Z V K
  have h0V : (0 : ℝ) ∈ V := by simp [V]
  have hxV : x ∈ V := by simp [V]
  have haV : ∀ i, a i ∈ V := by
    intro i
    simp [V]
  have hnegV : ∀ i, -a i ∈ V := by
    intro i
    simp [V]
  have hKm : m ≤ K := by dsimp [K]; omega
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  have hK2 : 2 ≤ K := by dsimp [K]; omega
  have hK2r : 2 * r ≤ K := by dsimp [K]; omega
  have hφa_ne : ∀ i, φ (a i) ≠ 0 := by
    intro i hz
    have hmap : (∑ _j : Fin 1, φ (a i)) = (∑ _j : Fin 1, φ (0 : ℝ)) := by
      simp [hz, hφ0]
    have hreal := (freiman_sum_iff hφ hK1 (fun _ : Fin 1 => a i)
      (fun _ : Fin 1 => (0 : ℝ)) (fun _ => haV i) (fun _ => h0V)).mpr hmap
    have hai0 : a i = 0 := by simpa using hreal
    exact ha i hai0
  have hφ_neg : ∀ i, φ (-a i) = -φ (a i) := by
    intro i
    let f : Fin 2 → ℝ := fun j => if j = 0 then a i else -a i
    have hfV : ∀ j, f j ∈ V := by
      intro j
      dsimp [f]
      split_ifs
      · exact haV i
      · exact hnegV i
    have hsum0 : (∑ j : Fin 2, f j) = ∑ _j : Fin 2, (0 : ℝ) := by
      rw [Fin.sum_univ_two]
      simp [f]
    have hmap := (freiman_sum_iff hφ hK2 f (fun _ : Fin 2 => (0 : ℝ))
      hfV (fun _ => h0V)).mp hsum0
    rw [Fin.sum_univ_two] at hmap
    simp [f, hφ0] at hmap
    linarith
  let i0 : Fin m := ⟨0, by omega⟩
  let B : ℕ := (∑ i : Fin m, (φ (a i)).natAbs) + (φ x).natAbs
  have hBpos : 0 < B := by
    have hpos_i : 0 < (φ (a i0)).natAbs := Int.natAbs_pos.mpr (hφa_ne i0)
    have hle_sum : (φ (a i0)).natAbs ≤ ∑ i : Fin m, (φ (a i)).natAbs :=
      Finset.single_le_sum (f := fun i => (φ (a i)).natAbs)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ i0)
    have : 0 < ∑ i : Fin m, (φ (a i)).natAbs := lt_of_lt_of_le hpos_i hle_sum
    dsimp [B]
    omega
  have hB_ai : ∀ i, |φ (a i)| ≤ (B : ℤ) := by
    intro i
    rw [Int.abs_eq_natAbs]
    have h1 : (φ (a i)).natAbs ≤ ∑ j : Fin m, (φ (a j)).natAbs :=
      Finset.single_le_sum (f := fun j => (φ (a j)).natAbs)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : (φ (a i)).natAbs ≤ B := by
      dsimp [B]
      omega
    exact_mod_cast h2
  have hB_x : |φ x| ≤ (B : ℤ) := by
    rw [Int.abs_eq_natAbs]
    have h2 : (φ x).natAbs ≤ B := by
      dsimp [B]
      omega
    exact_mod_cast h2
  let Nbound : ℕ := max (max (2 * m * B) (2 * r * B)) (4 * m ^ (2 * r + 2))
  obtain ⟨p, hp_ge, hpprime⟩ := Nat.exists_infinite_primes (Nbound + 1)
  have hp_gt_N : Nbound < p := by omega
  have hp_gt_2mB : 2 * m * B < p := by
    apply lt_of_le_of_lt _ hp_gt_N
    calc 2 * m * B ≤ max (2 * m * B) (2 * r * B) := le_max_left _ _
      _ ≤ Nbound := le_max_left _ _
  have hp_gt_2rB : 2 * r * B < p := by
    apply lt_of_le_of_lt _ hp_gt_N
    calc 2 * r * B ≤ max (2 * m * B) (2 * r * B) := le_max_right _ _
      _ ≤ Nbound := le_max_left _ _
  have hp_gt_4m : 4 * m ^ (2 * r + 2) < p := by
    apply lt_of_le_of_lt _ hp_gt_N
    exact le_max_right _ _
  haveI : NeZero p := ⟨hpprime.ne_zero⟩
  have hpLarge : 4 * (m : ℝ) ^ (2 * r + 2) < (p : ℝ) := by
    exact_mod_cast hp_gt_4m
  let b : Fin m → ZMod p := fun i => (φ (a i) : ZMod p)
  let y : ZMod p := (φ x : ZMod p)
  have hB_le_mB : B ≤ m * B := by
    calc B = 1 * B := (one_mul B).symm
      _ ≤ m * B := Nat.mul_le_mul_right B hm
  have h2B_lt_p : 2 * B < p := by
    have h2B_le : 2 * B ≤ 2 * m * B := by
      have h := Nat.mul_le_mul_left 2 hB_le_mB
      simpa [mul_assoc] using h
    exact lt_of_le_of_lt h2B_le hp_gt_2mB
  have hb : ∀ i, b i ≠ 0 := by
    intro i hzero
    have hcast : ((φ (a i) : ℤ) : ZMod p) = ((0 : ℤ) : ZMod p) := by
      simpa [b] using hzero
    have hphi0 : φ (a i) = 0 :=
      intCast_eq_of_abs_le (p := p) (M := B) h2B_lt_p (hB_ai i) (by simp) hcast
    exact hφa_ne i hphi0
  have hbc := bernoulli_count_transfer (p := p) (m := m) hφ0 hφ a x hm hKm
    haV hxV h0V B hB_ai hB_x hp_gt_2mB
  have hbc' : bernoulliCount a x =
      (Finset.univ.filter fun η : Fin m → Bool =>
        (∑ i : Fin m, if η i then b i else 0) = y).card := by
    simpa [b, y] using hbc
  have hRc := halasz_count_transfer (p := p) (m := m) (r := r) hφ0 hφ a hK2r
    haV hnegV h0V hφ_neg B hB_ai hp_gt_2rB
  have hR_eq : halaszCountMod b r = halaszCountReal a r := by
    simpa [b] using hRc
  have hprob : ((bernoulliCount a x : ℝ) / (2 : ℝ) ^ m) = boolProb b y := by
    unfold boolProb
    rw [hbc']
  have hlarge := boolProb_le_large (p := p) hpprime b hb hm hr hT hpLarge y
  rw [← hprob, hR_eq] at hlarge
  exact hlarge

/-! ## Threshold, small `m`, and the three main theorems -/

private def halaszThreshold (r : ℕ) : ℕ := (64 * (2 * r + 1) + 16) ^ 2

private lemma threshold_pos (r : ℕ) : 0 < halaszThreshold r := by
  dsimp [halaszThreshold]
  apply pow_pos
  omega

private lemma threshold_log_ineq {r m : ℕ} (hm : halaszThreshold r ≤ m) :
    2 * ((2 * r + 1 : ℕ) : ℝ) * Real.log (m : ℝ) + 1 ≤ (m : ℝ) / 4 := by
  let A : ℝ := ((2 * r + 1 : ℕ) : ℝ)
  have hA_ge1 : (1 : ℝ) ≤ A := by
    dsimp [A]
    have : (1 : ℕ) ≤ 2 * r + 1 := by omega
    exact_mod_cast this
  have hmpos_nat : 0 < m := lt_of_lt_of_le (threshold_pos r) hm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos_nat
  have hlog_le : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    have h := Real.log_le_rpow_div (x := (m : ℝ)) (ε := (1 / 2 : ℝ))
      (le_of_lt hmR) (by norm_num)
    have hsqrt : (m : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
    rw [hsqrt] at h
    have hdiv : Real.sqrt (m : ℝ) / (1 / 2 : ℝ) = 2 * Real.sqrt (m : ℝ) := by ring
    rwa [hdiv] at h
  let T : ℝ := 64 * A + 16
  have hT_nonneg : 0 ≤ T := by dsimp [T]; positivity
  have hT_eq : (halaszThreshold r : ℝ) = T ^ 2 := by
    dsimp [halaszThreshold, T, A]
    push_cast
    ring
  have hThr_le : (halaszThreshold r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcsq_le : T ^ 2 ≤ (m : ℝ) := by rwa [hT_eq] at hThr_le
  have hsqrt_ge_T : T ≤ Real.sqrt (m : ℝ) := by
    calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq hT_nonneg).symm
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hcsq_le
  have ht_nonneg : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
  have ht_ge32A : 32 * A ≤ Real.sqrt (m : ℝ) := by
    have hT_ge : 32 * A ≤ T := by dsimp [T]; nlinarith
    exact le_trans hT_ge hsqrt_ge_T
  have ht_ge4 : (4 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have hT_ge : (4 : ℝ) ≤ T := by dsimp [T]; nlinarith
    exact le_trans hT_ge hsqrt_ge_T
  have hprod : 32 * A * Real.sqrt (m : ℝ) ≤
      Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
    mul_le_mul_of_nonneg_right ht_ge32A ht_nonneg
  have h1 : 4 * A * Real.sqrt (m : ℝ) ≤ (Real.sqrt (m : ℝ)) ^ 2 / 8 := by
    nlinarith [hprod]
  have h2 : (1 : ℝ) ≤ (Real.sqrt (m : ℝ)) ^ 2 / 8 := by
    nlinarith [ht_ge4, ht_nonneg]
  have hsqrt_sq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hmR)
  have hlog_bound : 2 * A * Real.log (m : ℝ) + 1 ≤
      4 * A * Real.sqrt (m : ℝ) + 1 := by
    nlinarith [hlog_le, hA_ge1, ht_nonneg]
  have hfinal : 4 * A * Real.sqrt (m : ℝ) + 1 ≤ (m : ℝ) / 4 := by
    calc 4 * A * Real.sqrt (m : ℝ) + 1
        ≤ (Real.sqrt (m : ℝ)) ^ 2 / 4 := by nlinarith [h1, h2]
      _ = (m : ℝ) / 4 := by rw [hsqrt_sq]
  have hA_eq : A = ((2 * r + 1 : ℕ) : ℝ) := rfl
  rw [← hA_eq]
  exact le_trans hlog_bound hfinal

private lemma bernoulli_bound_small {r m : ℕ} (hm : 1 ≤ m)
    (hmlt : m < halaszThreshold r) :
    ∀ (a : Fin m → ℝ), (∀ i, a i ≠ 0) → ∀ x : ℝ,
      ((bernoulliCount a x : ℝ) / (2 : ℝ) ^ m) ≤
        (max (38 : ℝ) ((halaszThreshold r : ℝ) ^ (2 * r + 1))) *
          (halaszCountReal a r : ℝ) /
          ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) := by
  classical
  intro a ha x
  let C : ℝ := max 38 ((halaszThreshold r : ℝ) ^ (2 * r + 1))
  let M : ℕ := halaszThreshold r
  have hMge1 : 1 ≤ M := threshold_pos r
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le (threshold_pos r) (le_refl M))
  have hdenpos : (0 : ℝ) < (m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ) :=
    mul_pos (pow_pos hmR _) (Real.sqrt_pos.mpr hmR)
  have hleft_le_one : ((bernoulliCount a x : ℝ) / (2 : ℝ) ^ m) ≤ 1 := by
    have hnat_le : bernoulliCount a x ≤ 2 ^ m := by
      have h1 : bernoulliCount a x ≤ Fintype.card (Fin m → Bool) :=
        Finset.card_le_univ _
      have h2 : Fintype.card (Fin m → Bool) = 2 ^ m := by
        simp
      omega
    have hreal_le : (bernoulliCount a x : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast hnat_le
    rw [div_le_one (pow_pos (by norm_num : (0 : ℝ) < 2) m)]
    exact hreal_le
  have hR1 : (1 : ℝ) ≤ (halaszCountReal a r : ℝ) := by
    exact_mod_cast halaszCountReal_ge_one (r := r) a hm
  have hC_ge_M : (M : ℝ) ^ (2 * r + 1) ≤ C := by
    dsimp [C]
    exact le_max_right _ _
  have hm_le_M : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_of_lt hmlt)
  have hsqrt_le_M : Real.sqrt (m : ℝ) ≤ (M : ℝ) := by
    have hsqrt_le_sqrtM : Real.sqrt (m : ℝ) ≤ Real.sqrt (M : ℝ) :=
      Real.sqrt_le_sqrt hm_le_M
    have hsqrtM_le_M : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
      have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMge1
      have hM_le_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
      have h := Real.sqrt_le_sqrt hM_le_sq
      rwa [Real.sqrt_sq (le_of_lt hMpos)] at h
    exact le_trans hsqrt_le_sqrtM hsqrtM_le_M
  have hden_le_C : (m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ) ≤ C := by
    have hpow_le : (m : ℝ) ^ (2 * r) ≤ (M : ℝ) ^ (2 * r) :=
      pow_le_pow_left₀ (le_of_lt hmR) hm_le_M (2 * r)
    have hprod_le : (m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ) ≤
        (M : ℝ) ^ (2 * r) * (M : ℝ) :=
      mul_le_mul hpow_le hsqrt_le_M (Real.sqrt_nonneg _) (by positivity)
    have hMpow : (M : ℝ) ^ (2 * r) * (M : ℝ) = (M : ℝ) ^ (2 * r + 1) := by
      rw [pow_succ]
    exact le_trans (hMpow ▸ hprod_le) hC_ge_M
  have hCpos : 0 < C := lt_of_lt_of_le hdenpos hden_le_C
  have hRHS_ge_one : (1 : ℝ) ≤ C * (halaszCountReal a r : ℝ) /
      ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) := by
    rw [le_div_iff₀ hdenpos]
    have hC_le_CR : C ≤ C * (halaszCountReal a r : ℝ) := by
      calc C = C * 1 := (mul_one C).symm
        _ ≤ C * (halaszCountReal a r : ℝ) :=
          mul_le_mul_of_nonneg_left hR1 (le_of_lt hCpos)
    linarith
  exact le_trans hleft_le_one hRHS_ge_one

private lemma bernoulli_count_eq_rademacher_count {m : ℕ} (a : Fin m → ℝ) (x : ℝ) :
    bernoulliCount a x =
      (Finset.univ.filter fun ε : Fin m → Bool =>
        (∑ i : Fin m, (if ε i then (1 : ℝ) else (-1 : ℝ)) * a i) =
          2 * x - ∑ i : Fin m, a i).card := by
  unfold bernoulliCount
  congr 1
  ext ε
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum : (∑ i : Fin m, (if ε i then (1 : ℝ) else (-1 : ℝ)) * a i) =
      2 * (∑ i : Fin m, (if ε i then a i else 0)) - ∑ i : Fin m, a i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [hsum]
  constructor
  · intro h
    rw [h]
  · intro h
    linarith

theorem halasz_1977_r_energy_proved :
    ∀ (r : ℕ), 1 ≤ r →
      ∃ C_r : ℝ, 0 < C_r ∧
        ∀ (m : ℕ), 1 ≤ m →
          ∀ (a : Fin m → ℝ), (∀ i, a i ≠ 0) →
            ∀ (x : ℝ),
              ((Finset.univ.filter fun ξ : Fin m → Bool =>
                  (∑ i : Fin m, (if ξ i then a i else 0)) = x).card : ℝ) / ((2 : ℝ) ^ m) ≤
                C_r *
                  (((Finset.univ.filter fun p : (Fin (2 * r) → Fin m) × (Fin (2 * r) → Bool) =>
                      (∑ j : Fin (2 * r), (if p.2 j then (1 : ℝ) else -1) * a (p.1 j)) = 0).card : ℝ)) /
                    ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) := by
  intro r hr
  let C : ℝ := max 38 ((halaszThreshold r : ℝ) ^ (2 * r + 1))
  have hCpos : 0 < C := by
    have h38 : (0 : ℝ) < 38 := by norm_num
    exact lt_of_lt_of_le h38 (le_max_left _ _)
  refine ⟨C, hCpos, ?_⟩
  intro m hm a ha x
  change ((bernoulliCount a x : ℝ) / (2 : ℝ) ^ m) ≤
    C * (halaszCountReal a r : ℝ) / ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ))
  by_cases hmlt : m < halaszThreshold r
  · have h := bernoulli_bound_small hm hmlt a ha x
    simpa [C] using h
  · have hmge : halaszThreshold r ≤ m := le_of_not_gt hmlt
    have hT := threshold_log_ineq (r := r) (m := m) hmge
    have h := bernoulli_bound_analytic hr hm hT a ha x
    have hC38 : (38 : ℝ) ≤ C := le_max_left _ _
    have hRnonneg : (0 : ℝ) ≤ (halaszCountReal a r : ℝ) := Nat.cast_nonneg _
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hdenpos : (0 : ℝ) < (m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ) :=
      mul_pos (pow_pos hmR _) (Real.sqrt_pos.mpr hmR)
    have hmul : 38 * (halaszCountReal a r : ℝ) ≤ C * (halaszCountReal a r : ℝ) :=
      mul_le_mul_of_nonneg_right hC38 hRnonneg
    calc ((bernoulliCount a x : ℝ) / (2 : ℝ) ^ m)
        ≤ 38 * (halaszCountReal a r : ℝ) /
            ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) := h
      _ ≤ C * (halaszCountReal a r : ℝ) /
            ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) :=
          div_le_div_of_nonneg_right hmul (le_of_lt hdenpos)

theorem halasz_1977_r_energy_rademacher_proved :
    ∀ (r : ℕ), 1 ≤ r →
      ∃ C_r : ℝ, 0 < C_r ∧
        ∀ (m : ℕ), 1 ≤ m →
          ∀ (a : Fin m → ℝ), (∀ i, a i ≠ 0) →
            ∀ (x : ℝ),
              ((Finset.univ.filter fun ε : Fin m → Bool =>
                  (∑ i : Fin m, (if ε i then (1 : ℝ) else (-1 : ℝ)) * a i) = x).card : ℝ) / ((2 : ℝ) ^ m) ≤
                C_r *
                  (((Finset.univ.filter fun p : (Fin (2 * r) → Fin m) × (Fin (2 * r) → Bool) =>
                      (∑ j : Fin (2 * r), (if p.2 j then (1 : ℝ) else -1) * a (p.1 j)) = 0).card : ℝ)) /
                    ((m : ℝ) ^ (2 * r) * Real.sqrt (m : ℝ)) := by
  intro r hr
  obtain ⟨C_r, hCpos, hB⟩ := halasz_1977_r_energy_proved r hr
  refine ⟨C_r, hCpos, ?_⟩
  intro m hm a ha x
  let S : ℝ := ∑ i : Fin m, a i
  let y : ℝ := (x + S) / 2
  have hcard := bernoulli_count_eq_rademacher_count a y
  have hy : 2 * y - ∑ i : Fin m, a i = x := by
    dsimp [y, S]
    ring
  rw [hy] at hcard
  rw [← hcard]
  simpa [bernoulliCount] using hB m hm a ha y

private lemma rademacher_two_terms_eq_zero {t : ℕ} {v : Fin t → ℝ}
    (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    {i0 i1 : Fin t} {e0 e1 : Bool}
    (h : (if e0 then (1 : ℝ) else -1) * v i0 +
      (if e1 then (1 : ℝ) else -1) * v i1 = 0) :
    e1 = !e0 ∧ i1 = i0 := by
  cases e0 <;> cases e1
  · simp at h
    have h0 := hpos i0
    have h1 := hpos i1
    linarith
  · simp at h
    have hv : v i1 = v i0 := by linarith
    have hi : i1 = i0 := hinj hv
    exact ⟨rfl, hi⟩
  · simp at h
    have hv : v i0 = v i1 := by linarith
    have hi : i0 = i1 := hinj hv
    exact ⟨rfl, hi.symm⟩
  · simp at h
    have h0 := hpos i0
    have h1 := hpos i1
    linarith

private lemma halaszCountReal_one_le {t : ℕ} (v : Fin t → ℝ)
    (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i) :
    halaszCountReal v 1 ≤ 4 * t := by
  classical
  let F : Finset ((Fin 2 → Fin t) × (Fin 2 → Bool)) :=
    Finset.univ.filter fun q : (Fin 2 → Fin t) × (Fin 2 → Bool) =>
      (∑ j : Fin 2, (if q.2 j then (1 : ℝ) else -1) * v (q.1 j)) = 0
  have hFcard : halaszCountReal v 1 = F.card := rfl
  let f : (Fin 2 → Fin t) × (Fin 2 → Bool) → Fin t × Bool :=
    fun q => (q.1 0, q.2 0)
  have hinjOn : Set.InjOn f (F : Set ((Fin 2 → Fin t) × (Fin 2 → Bool))) := by
    intro q hq r hr heq
    rcases q with ⟨qi, qe⟩
    rcases r with ⟨ri, re⟩
    have hqF : (qi, qe) ∈ F := by simpa using hq
    have hrF : (ri, re) ∈ F := by simpa using hr
    simp only [f, Prod.mk.injEq] at heq
    obtain ⟨hqi0, hqe0⟩ := heq
    have hq_sum : (∑ j : Fin 2,
        (if qe j then (1 : ℝ) else -1) * v (qi j)) = 0 := by
      simpa using (Finset.mem_filter.mp hqF).2
    have hr_sum : (∑ j : Fin 2,
        (if re j then (1 : ℝ) else -1) * v (ri j)) = 0 := by
      simpa using (Finset.mem_filter.mp hrF).2
    rw [Fin.sum_univ_two] at hq_sum hr_sum
    have hdetq := rademacher_two_terms_eq_zero hinj hpos hq_sum
    have hdetr := rademacher_two_terms_eq_zero hinj hpos hr_sum
    apply Prod.ext
    · funext j
      fin_cases j <;> simp [hqi0, hdetq.2, hdetr.2]
    · funext j
      fin_cases j <;> simp [hqe0, hdetq.1, hdetr.1]
  have hcardle : F.card ≤ (Finset.univ : Finset (Fin t × Bool)).card :=
    Finset.card_le_card_of_injOn f (by intro q _; simp) hinjOn
  have huniv : (Finset.univ : Finset (Fin t × Bool)).card = 2 * t := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have hcardle' : halaszCountReal v 1 ≤ 2 * t := by
    rw [hFcard]
    rwa [huniv] at hcardle
  omega

theorem stanley_1980_erdos_moser_proved :
    ∃ C_S : ℝ, 0 < C_S ∧
      ∀ (t : ℕ), 1 ≤ t →
        ∀ (v : Fin t → ℝ), StrictMono v → (∀ i, 0 < v i) →
          ∀ (x : ℝ),
            ((Finset.univ.filter fun ε : Fin t → Bool =>
              (∑ i : Fin t, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card : ℝ) /
              ((2 : ℝ) ^ t) ≤ C_S / ((t : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C1, hC1pos, hB⟩ := halasz_1977_r_energy_rademacher_proved 1 (by norm_num)
  refine ⟨4 * C1, by positivity, ?_⟩
  intro t ht v hvmono hvpos x
  have hinj : Function.Injective v := hvmono.injective
  have hvne : ∀ i, v i ≠ 0 := fun i => ne_of_gt (hvpos i)
  have hrad := hB t ht v hvne x
  have hR1 : (halaszCountReal v 1 : ℝ) ≤ 4 * (t : ℝ) := by
    exact_mod_cast halaszCountReal_one_le v hinj hvpos
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hsqrtpos : (0 : ℝ) < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr htpos
  have hdenpos : (0 : ℝ) < (t : ℝ) ^ (2 * 1) * Real.sqrt (t : ℝ) := by positivity
  have hbound : ((Finset.univ.filter fun ε : Fin t → Bool =>
      (∑ i : Fin t, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card : ℝ) /
        (2 : ℝ) ^ t ≤ C1 * (4 * (t : ℝ)) / ((t : ℝ) ^ (2 * 1) * Real.sqrt (t : ℝ)) := by
    calc ((Finset.univ.filter fun ε : Fin t → Bool =>
          (∑ i : Fin t, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card : ℝ) /
            (2 : ℝ) ^ t
        ≤ C1 * (halaszCountReal v 1 : ℝ) /
            ((t : ℝ) ^ (2 * 1) * Real.sqrt (t : ℝ)) := by
          simpa [halaszCountReal] using hrad
      _ ≤ C1 * (4 * (t : ℝ)) /
            ((t : ℝ) ^ (2 * 1) * Real.sqrt (t : ℝ)) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hdenpos)
          exact mul_le_mul_of_nonneg_left hR1 (le_of_lt hC1pos)
  have hpow : (t : ℝ) ^ (3 / 2 : ℝ) = (t : ℝ) * Real.sqrt (t : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add htpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hgoal_rhs : 4 * C1 / (t : ℝ) ^ (3 / 2 : ℝ) =
      C1 * (4 * (t : ℝ)) / ((t : ℝ) ^ (2 * 1) * Real.sqrt (t : ℝ)) := by
    rw [hpow]
    field_simp [htpos.ne', hsqrtpos.ne']
  calc ((Finset.univ.filter fun ε : Fin t → Bool =>
        (∑ i : Fin t, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card : ℝ) /
          (2 : ℝ) ^ t
      ≤ C1 * (4 * (t : ℝ)) / ((t : ℝ) ^ (2 * 1) * Real.sqrt (t : ℝ)) := hbound
    _ = (4 * C1) / ((t : ℝ) ^ (3 / 2 : ℝ)) := by rw [hgoal_rhs]

end

end PermAnticoncentration
