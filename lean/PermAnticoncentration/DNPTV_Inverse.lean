module

public import PermAnticoncentration.Defs
public import PermAnticoncentration.RoosElementary
public import PermAnticoncentration.LongRangeInverse

@[expose] public section

open scoped BigOperators
open scoped Classical
open Filter

set_option maxHeartbeats 4000000

namespace PermAnticoncentration

noncomputable section

/-- `k`-fold iterated sumset `kX = {x₁ + ⋯ + xₖ : xᵢ ∈ X}` in `ℝ`. -/
def iterSumset : ℕ → Finset ℝ → Finset ℝ
  | 0, _ => {0}
  | k + 1, X => (iterSumset k X).biUnion fun s => X.image fun x => s + x

/-- Proved with zero custom axioms in `LongRangeInverse.lean` from `PaperLib` Freiman + Minkowski
    second theorem + two-sided coalescence + `shrinkDiv` (Nguyen–Vu, Adv. Math. 226(6) (2011),
    Theorem 3.2). -/
theorem nguyen_vu_long_range_inverse :
    ∀ (γ : ℝ), 0 < γ →
      ∃ (R : ℕ) (C : ℝ), 0 < C ∧
        ∀ (X : Finset ℝ) (k : ℕ),
          (0 : ℝ) ∈ X → 2 ≤ k →
          ((iterSumset k X).card : ℝ) ≤ (k : ℝ) ^ γ * (X.card : ℝ) →
          ∃ (r : ℕ) (Q : ProperSymGAP r),
            r ≤ R ∧
            X ⊆ Q.toFinset ∧
            (Q.toFinset.card : ℝ) ≤ C * ((k : ℝ) ^ (-(r : ℝ))) * ((iterSumset k X).card : ℝ) := by
  intro γ hγ
  obtain ⟨R, C, hC, hmain⟩ := nguyen_vu_long_range_inverse_proved γ hγ
  refine ⟨R, C, hC, fun X k h0 hk hcard => ?_⟩
  have heq : Finset.iterSum k X = iterSumset k X :=
    iterSum_eq_rec iterSumset (fun _ => rfl) (fun _ _ => rfl) k X
  rw [← heq] at hcard ⊢
  exact hmain X k h0 hk hcard

/-! ## Distance to the nearest integer -/

private noncomputable def distZ (x : ℝ) : ℝ := |x - (round x : ℝ)|

private lemma distZ_nonneg (x : ℝ) : 0 ≤ distZ x := abs_nonneg _

private lemma distZ_le_half (x : ℝ) : distZ x ≤ 1 / 2 := abs_sub_round x

private lemma distZ_add_int (x : ℝ) (k : ℤ) : distZ (x + (k : ℝ)) = distZ x := by
  unfold distZ
  rw [round_add_intCast]
  have h : x + (k : ℝ) - ((round x + k : ℤ) : ℝ) = x - (round x : ℝ) := by
    push_cast
    ring
  rw [h]

private lemma distZ_sub_le (x y : ℝ) : distZ (x - y) ≤ distZ x + distZ y := by
  unfold distZ
  have h := round_le (x - y) (round x - round y)
  have hcast : (((round x - round y : ℤ) : ℝ)) = (round x : ℝ) - (round y : ℝ) := by
    push_cast
    ring
  rw [hcast] at h
  have hring : (x - y) - ((round x : ℝ) - (round y : ℝ)) =
      (x - (round x : ℝ)) - (y - (round y : ℝ)) := by ring
  rw [hring] at h
  refine le_trans h ?_
  calc |(x - (round x : ℝ)) - (y - (round y : ℝ))|
      = |(x - (round x : ℝ)) + (-(y - (round y : ℝ)))| := by rw [sub_eq_add_neg]
    _ ≤ |x - (round x : ℝ)| + |-(y - (round y : ℝ))| := abs_add_le _ _
    _ = |x - (round x : ℝ)| + |y - (round y : ℝ)| := by rw [abs_neg]

private lemma cos_pi_sq_le_one_sub_four_distZ_sq (z : ℝ) :
    (Real.cos (Real.pi * z)) ^ 2 ≤ 1 - 4 * (distZ z) ^ 2 := by
  set r : ℤ := round z with hr
  set u : ℝ := z - (r : ℝ) with hu
  have hdist : distZ z = |u| := by
    unfold distZ
    rw [← hr, ← hu]
  have hsin_shift : Real.sin (Real.pi * z) = (-1 : ℝ) ^ r * Real.sin (Real.pi * u) := by
    have hz : z = u + (r : ℝ) := by rw [hu]; ring
    rw [hz, show Real.pi * (u + (r : ℝ)) = Real.pi * u + (r : ℝ) * Real.pi by ring,
      Real.sin_add_int_mul_pi]
  have hsin_sq : (Real.sin (Real.pi * z)) ^ 2 = (Real.sin (Real.pi * u)) ^ 2 := by
    rw [hsin_shift, mul_pow]
    have hneg : ((-1 : ℝ) ^ r) ^ 2 = 1 := by
      rw [sq, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      have : r + r = 2 * r := by ring
      rw [this]
      have h2 : (-1 : ℝ) ^ (2 * r) = ((-1 : ℝ) ^ (2 : ℤ)) ^ r := by
        rw [zpow_mul]
      rw [h2]
      norm_num
    rw [hneg, one_mul]
  have hcos : (Real.cos (Real.pi * z)) ^ 2 = 1 - (Real.sin (Real.pi * z)) ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (Real.pi * z)
    linarith
  have hu_half : |u| ≤ 1 / 2 := by
    rw [← hdist]
    exact distZ_le_half z
  have hpi_u : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [hu_half, Real.pi_pos]
  have hsin_lb : 2 * |u| ≤ |Real.sin (Real.pi * u)| := by
    have h := Real.mul_abs_le_abs_sin hpi_u
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcalc : 2 / Real.pi * |Real.pi * u| = 2 * |u| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp [hpi_ne]
    rwa [hcalc] at h
  have hsin_sq_lb : 4 * |u| ^ 2 ≤ (Real.sin (Real.pi * u)) ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg u)) hsin_lb 2
    rw [mul_pow, sq_abs, sq_abs] at h
    norm_num at h
    rw [sq_abs]
    exact h
  have hdist_sq : (distZ z) ^ 2 = |u| ^ 2 := by rw [hdist]
  rw [hcos, hsin_sq, hdist_sq]
  linarith [hsin_sq_lb]

private lemma sum_quad_ne (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      if i ≠ j ∧ k ≠ l then (1 : ℝ) else 0) =
      (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, (if i ≠ j then (1 : ℝ) else 0)) = (n : ℝ) - 1 := by
    intro i
    have h1 : (∑ j : Fin n, (if i ≠ j then (1 : ℝ) else 0)) =
        (∑ _j : Fin n, (1 : ℝ)) - (∑ j : Fin n, if i = j then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [h1]
    have h2 : (∑ j : Fin n, if i = j then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [if_neg (Ne.symm hj)]
      · intro hi
        simp at hi
    rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp
  have hinner : ∀ i j : Fin n,
      (∑ k : Fin n, ∑ l : Fin n, (if i ≠ j ∧ k ≠ l then (1 : ℝ) else 0)) =
        (if i ≠ j then (1 : ℝ) else 0) * ((n : ℝ) * ((n : ℝ) - 1)) := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, true_and, if_true]
      calc
        (∑ k : Fin n, ∑ l : Fin n, (if k ≠ l then (1 : ℝ) else 0))
            = ∑ k : Fin n, ((n : ℝ) - 1) := by
              apply Finset.sum_congr rfl
              intro k _
              have h := hrow k
              -- same sum over l
              simpa [ne_comm] using h
        _ = (n : ℝ) * ((n : ℝ) - 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 1 * ((n : ℝ) * ((n : ℝ) - 1)) := by ring
  calc
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      if i ≠ j ∧ k ≠ l then (1 : ℝ) else 0)
        = ∑ i : Fin n, ∑ j : Fin n,
            (if i ≠ j then (1 : ℝ) else 0) * ((n : ℝ) * ((n : ℝ) - 1)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact hinner i j
    _ = (∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then (1 : ℝ) else 0)) *
          ((n : ℝ) * ((n : ℝ) - 1)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
    _ = ((n : ℝ) * ((n : ℝ) - 1)) * ((n : ℝ) * ((n : ℝ) - 1)) := by
          congr 1
          calc
            (∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then (1 : ℝ) else 0))
                = ∑ i : Fin n, ((n : ℝ) - 1) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  exact hrow i
            _ = (n : ℝ) * ((n : ℝ) - 1) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by ring

theorem cor_roos_array_exists :
    ∃ c_R : ℝ, 0 < c_R ∧ c_R ≤ 1 / 2 ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ (a : Fin n → Fin n → ℝ) (θ : ℝ),
        ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
          ∑ π : Equiv.Perm (Fin n),
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
              ((∑ i : Fin n, a i (π i) : ℝ) : ℂ))‖ ≤
          Real.exp (-(c_R / (n : ℝ) ^ 3) *
            ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (|θ * (a i k - a j k - a i l + a j l) -
                (round (θ * (a i k - a j k - a i l + a j l)) : ℝ)|) ^ 2) := by
  classical
  obtain ⟨c0, hc0, hroos⟩ := corollary_3_2_roos_weak_zero_axiom
  let c_R : ℝ := min c0 (1 / 2)
  have hc_pos : 0 < c_R := lt_min hc0 (by norm_num)
  have hc_le : c_R ≤ 1 / 2 := min_le_right _ _
  have hc_le0 : c_R ≤ c0 := min_le_left _ _
  refine ⟨c_R, hc_pos, hc_le, ?_⟩
  intro n hn a θ
  have hraw := hroos n hn a θ
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) = (Nat.factorial n : ℂ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hlhs :
      ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n),
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            ((∑ i : Fin n, a i (π i) : ℝ) : ℂ))‖ =
      ‖(∑ σ : Equiv.Perm (Fin n),
          Complex.exp (2 * Real.pi * Complex.I *
            (θ * ∑ k : Fin n, a k (σ k)))) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℂ)‖ := by
    rw [hcard, div_eq_inv_mul]
    apply congrArg norm
    apply congrArg₂ (· * ·)
    · push_cast; rfl
    · apply Finset.sum_congr rfl
      intro σ _
      apply congrArg Complex.exp
      push_cast
      ring
  have hS_nonneg :
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (|θ * (a i k - a j k - a i l + a j l) -
          (round (θ * (a i k - a j k - a i l + a j l)) : ℝ)|) ^ 2 := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    apply Finset.sum_nonneg; intro k _
    apply Finset.sum_nonneg; intro l _
    exact sq_nonneg _
  have hmono :
      -c0 / ((n : ℝ) ^ 3) *
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (distToInt (θ * (a i k - a j k - a i l + a j l))) ^ 2) ≤
      -(c_R / (n : ℝ) ^ 3) *
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (|θ * (a i k - a j k - a i l + a j l) -
            (round (θ * (a i k - a j k - a i l + a j l)) : ℝ)|) ^ 2) := by
    have hEqS :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (distToInt (θ * (a i k - a j k - a i l + a j l))) ^ 2) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (|θ * (a i k - a j k - a i l + a j l) -
            (round (θ * (a i k - a j k - a i l + a j l)) : ℝ)|) ^ 2) := by
      rfl
    rw [hEqS]
    have hn3_nonneg : 0 ≤ (n : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg n) 3
    have hdiv : c_R / (n : ℝ) ^ 3 ≤ c0 / (n : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right hc_le0 hn3_nonneg
    have hmul := mul_le_mul_of_nonneg_right hdiv hS_nonneg
    have hrew : -c0 / (n : ℝ) ^ 3 = -(c0 / (n : ℝ) ^ 3) := neg_div _ _
    rw [hrew]
    linarith
  rw [hlhs]
  exact hraw.trans (Real.exp_le_exp.mpr hmono)

/-- Universal positive Roos constant `c_R ∈ (0, 1/2]` extracted from `RoosElementary.lean`. -/
noncomputable def roosConst : ℝ := Classical.choose cor_roos_array_exists

theorem roosConst_pos : 0 < roosConst := (Classical.choose_spec cor_roos_array_exists).1

theorem roosConst_le_half : roosConst ≤ 1 / 2 := (Classical.choose_spec cor_roos_array_exists).2.1

theorem cor_roos_array {n : ℕ} (hn : 2 ≤ n) (a : Fin n → Fin n → ℝ) (θ : ℝ) :
    ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin n),
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((∑ i : Fin n, a i (π i) : ℝ) : ℂ))‖ ≤
      Real.exp (-(roosConst / (n : ℝ) ^ 3) *
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (|θ * (a i k - a j k - a i l + a j l) -
            (round (θ * (a i k - a j k - a i l + a j l)) : ℝ)|) ^ 2) :=
  (Classical.choose_spec cor_roos_array_exists).2.2 hn a θ

theorem roos_char_bound_proved {m : ℕ} (hm : 4 ≤ m) (a b : Fin m → ℤ) (θ : ℝ) :
    ‖((Nat.factorial m : ℝ) : ℂ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin m),
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (((∑ i : Fin m, a i * b (τ i) : ℤ) : ℂ)))‖ ≤
      Real.exp (-roosConst *
        (((m : ℝ) ^ 3)⁻¹ *
          ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            (|θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ) -
              (round (θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ)) : ℝ)|) ^ 2)) := by
  classical
  let aMat : Fin m → Fin m → ℝ := fun i j => (a i : ℝ) * (b j : ℝ)
  have hm2 : 2 ≤ m := by omega
  have hcor := cor_roos_array hm2 aMat θ
  have hcast_sum : ∀ τ : Equiv.Perm (Fin m),
      ((∑ i : Fin m, a i * b (τ i) : ℤ) : ℂ) =
        ((∑ i : Fin m, aMat i (τ i) : ℝ) : ℂ) := by
    intro τ
    have h1 : ((∑ i : Fin m, a i * b (τ i) : ℤ) : ℝ) =
        ∑ i : Fin m, aMat i (τ i) := by
      dsimp [aMat]
      push_cast
      rfl
    rw [← h1]
    norm_cast
  have hsum_perm :
      (∑ τ : Equiv.Perm (Fin m),
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
          (((∑ i : Fin m, a i * b (τ i) : ℤ) : ℂ)))) =
      (∑ τ : Equiv.Perm (Fin m),
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
          ((∑ i : Fin m, aMat i (τ i) : ℝ) : ℂ))) := by
    apply Finset.sum_congr rfl
    intro τ _
    apply congrArg Complex.exp
    rw [hcast_sum τ]
  have hLHS :
      ‖((Nat.factorial m : ℝ) : ℂ)⁻¹ *
        ∑ τ : Equiv.Perm (Fin m),
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            (((∑ i : Fin m, a i * b (τ i) : ℤ) : ℂ)))‖ =
      ‖((Nat.factorial m : ℝ) : ℂ)⁻¹ *
        ∑ τ : Equiv.Perm (Fin m),
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            ((∑ i : Fin m, aMat i (τ i) : ℝ) : ℂ))‖ := by
    rw [hsum_perm]
  have hdiff : ∀ i j k l : Fin m,
      aMat i k - aMat j k - aMat i l + aMat j l =
        ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ) := by
    intro i j k l
    dsimp [aMat]
    push_cast
    ring
  have hS :
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        (distZ (θ * (aMat i k - aMat j k - aMat i l + aMat j l))) ^ 2) =
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        (|θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ) -
          (round (θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ)) : ℝ)|) ^ 2) := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    rw [hdiff i j k l]
    simp only [distZ, mul_assoc]
  have hmne : (m : ℝ) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  have hexp :
      -(roosConst / (m : ℝ) ^ 3) *
        (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          (distZ (θ * (aMat i k - aMat j k - aMat i l + aMat j l))) ^ 2) =
      -roosConst *
        (((m : ℝ) ^ 3)⁻¹ *
          ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            (|θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ) -
              (round (θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ)) : ℝ)|) ^ 2) := by
    rw [hS]
    field_simp [hmne]
  calc
    ‖((Nat.factorial m : ℝ) : ℂ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin m),
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
          (((∑ i : Fin m, a i * b (τ i) : ℤ) : ℂ)))‖
        = ‖((Nat.factorial m : ℝ) : ℂ)⁻¹ *
          ∑ τ : Equiv.Perm (Fin m),
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
              ((∑ i : Fin m, aMat i (τ i) : ℝ) : ℂ))‖ := hLHS
    _ ≤ Real.exp (-(roosConst / (m : ℝ) ^ 3) *
          (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            (distZ (θ * (aMat i k - aMat j k - aMat i l + aMat j l))) ^ 2)) := hcor
    _ = Real.exp (-roosConst *
          (((m : ℝ) ^ 3)⁻¹ *
            ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
              (|θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ) -
                (round (θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ)) : ℝ)|) ^ 2)) := by
          rw [hexp]

private lemma int_eq_zero_of_abs_lt_of_dvd {B z : ℤ} (hB : 0 < B)
    (hdvd : B ∣ z) (hz : |z| < B) : z = 0 := by
  rcases hdvd with ⟨c, rfl⟩
  rw [abs_mul, abs_of_pos hB] at hz
  by_contra h
  have hc : c ≠ 0 := by
    intro hc
    apply h
    simp [hc]
  have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hc
  have hc0 : 0 ≤ |c| := abs_nonneg c
  nlinarith

private lemma int_eq_zero_of_sum_pow_eq_zero {d : ℕ} (B : ℤ) (hB : 0 < B)
    (δ : Fin d → ℤ) (hbound : ∀ i, |δ i| < B)
    (hsum : ∑ i : Fin d, δ i * B ^ i.1 = 0) : ∀ i, δ i = 0 := by
  induction d with
  | zero =>
      intro i
      exact Fin.elim0 i
  | succ d ih =>
      rw [Fin.sum_univ_succ] at hsum
      have hfac : (∑ i : Fin d, δ i.succ * B ^ (i.succ).1) =
          B * (∑ i : Fin d, δ i.succ * B ^ i.1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.val_succ, pow_succ]
        ring
      rw [hfac] at hsum
      simp only [Fin.val_zero, pow_zero, mul_one] at hsum
      have hδ0 : δ 0 = 0 := by
        have hdvd : B ∣ δ 0 := by
          refine ⟨-(∑ i : Fin d, δ i.succ * B ^ i.1), ?_⟩
          linarith
        exact int_eq_zero_of_abs_lt_of_dvd hB hdvd (hbound 0)
      have hrest : (∑ i : Fin d, δ i.succ * B ^ i.1) = 0 := by
        rw [hδ0, zero_add] at hsum
        exact (mul_eq_zero.mp hsum).resolve_left (ne_of_gt hB)
      have hsucc : ∀ i : Fin d, δ i.succ = 0 :=
        ih (fun i => δ i.succ) (fun i => hbound i.succ) hrest
      intro i
      refine Fin.cases ?_ ?_ i
      · exact hδ0
      · intro j
        exact hsucc j

private lemma multiset_sum_abs_le_card_mul (s : Multiset ℤ) (M : ℤ)
    (h : ∀ a ∈ s, |a| ≤ M) : |s.sum| ≤ (s.card : ℤ) * M := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.sum_cons, Multiset.card_cons]
      have h1 : |a + s.sum| ≤ |a| + |s.sum| := abs_add_le _ _
      have h2 : |a| ≤ M := h a (by simp)
      have h3 : |s.sum| ≤ (s.card : ℤ) * M := ih (fun x hx => h x (by simp [hx]))
      have hcast : ((s.card + 1 : ℕ) : ℤ) = (s.card : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      nlinarith [h1, h2, h3]

private lemma int_cast_multiset_sum_rat (s : Multiset ℤ) :
    ((s.sum : ℤ) : ℚ) = (s.map (fun z : ℤ => (z : ℚ))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp [Multiset.sum_cons, ih]

private lemma multiset_sum_map_div_rat (s : Multiset ℤ) (D : ℚ) :
    (s.map (fun z : ℤ => (z : ℚ) / D)).sum = ((s.map (fun z : ℤ => (z : ℚ))).sum) / D := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp [Multiset.sum_cons, ih, add_div]

private lemma multiset_sum_map_div_eq (s : Multiset ℝ) (f : ℝ → ℤ) (D : ℚ) :
    (s.map (fun x => ((f x : ℚ) / D))).sum = (((s.map f).sum : ℤ) : ℚ) / D := by
  have hmap : (s.map (fun x => ((f x : ℚ) / D))) =
      (s.map f).map (fun z : ℤ => (z : ℚ) / D) := by
    rw [Multiset.map_map]
    rfl
  rw [hmap, multiset_sum_map_div_rat]
  rw [← int_cast_multiset_sum_rat]

theorem tao_vu_freiman_iso_Z (V : Finset ℝ) (K : ℕ) :
    ∃ φ : ℝ → ℤ,
      φ 0 = 0 ∧
      ∀ (s1 s2 : Multiset ℝ),
        (∀ x ∈ s1, x ∈ V) → (∀ x ∈ s2, x ∈ V) →
        s1.card ≤ K → s2.card ≤ K →
        (s1.sum = s2.sum ↔ (s1.map φ).sum = (s2.map φ).sum) := by
  classical
  let W : Submodule ℚ ℝ := Submodule.span ℚ (V : Set ℝ)
  haveI hfin : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ V.finite_toSet
  let d : ℕ := Module.finrank ℚ W
  let b : Module.Basis (Fin d) ℚ W := Module.finBasis ℚ W
  let f : W →ₗ[ℚ] (Fin d →₀ ℚ) := b.repr.toLinearMap
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := W) f
  have hL_apply : ∀ (x : ℝ) (hx : x ∈ W), L x = b.repr ⟨x, hx⟩ := by
    intro x hx
    have hx' := congrArg (fun g : W →ₗ[ℚ] (Fin d →₀ ℚ) => g ⟨x, hx⟩) hL
    simpa [f] using hx'
  let D : ℕ := ∏ x ∈ V, ∏ i : Fin d, (L x i).den
  have hDpos : 0 < D := by
    apply Finset.prod_pos
    intro x _
    apply Finset.prod_pos
    intro i _
    exact (L x i).den_pos
  have hD_dvd : ∀ x ∈ V, ∀ i : Fin d, (L x i).den ∣ D := by
    intro x hx i
    have hxprod : (∏ j : Fin d, (L x j).den) ∣ D :=
      Finset.dvd_prod_of_mem (fun y => ∏ j : Fin d, (L y j).den) hx
    exact dvd_trans (Finset.dvd_prod_of_mem (fun j : Fin d => (L x j).den)
      (Finset.mem_univ i)) hxprod
  let c : ℝ → Fin d → ℤ := fun x i => ((D : ℚ) * L x i).num
  have hc_spec : ∀ x ∈ V, ∀ i : Fin d, ((c x i : ℚ) / (D : ℚ)) = L x i := by
    intro x hx i
    let q : ℚ := L x i
    have hqden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    let k : ℕ := D / q.den
    have hDcast : (D : ℚ) = (k : ℚ) * (q.den : ℚ) := by
      have hdiv : q.den ∣ D := hD_dvd x hx i
      dsimp [k]
      rw [← Nat.cast_mul, Nat.div_mul_cancel hdiv]
    have hdivcast : (D : ℚ) / (q.den : ℚ) = (k : ℚ) := by
      rw [div_eq_iff hqden]
      exact hDcast
    have hDq : (D : ℚ) * q = (((k : ℤ) * q.num : ℤ) : ℚ) := by
      calc
        (D : ℚ) * q = (D : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [Rat.num_div_den q]
        _ = ((D : ℚ) / (q.den : ℚ)) * (q.num : ℚ) := by ring
        _ = (k : ℚ) * (q.num : ℚ) := by rw [hdivcast]
        _ = (((k : ℤ) * q.num : ℤ) : ℚ) := by push_cast; ring
    have hden1 : ((D : ℚ) * q).den = 1 := by
      rw [hDq, Rat.den_intCast]
    have hc_eq : (c x i : ℚ) = (D : ℚ) * q := by
      have h := Rat.coe_int_num_of_den_eq_one hden1
      dsimp [c, q]
      exact h
    rw [hc_eq]
    have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hDpos)
    field_simp [hDne]
    rfl
  let M : ℕ := max 1 (∑ x ∈ V, ∑ i : Fin d, (c x i).natAbs)
  let B : ℤ := 2 * (K : ℤ) * (M : ℤ) + 3
  have hM0 : 0 ≤ (M : ℤ) := by positivity
  have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast le_max_left 1 _
  have hBpos : 0 < B := by
    dsimp [B]
    have hK0 : (0 : ℤ) ≤ (K : ℤ) := by positivity
    nlinarith
  have hM_le : ∀ x ∈ V, ∀ i : Fin d, (c x i).natAbs ≤ M := by
    intro x hx i
    have h1 : (c x i).natAbs ≤ ∑ j : Fin d, (c x j).natAbs :=
      Finset.single_le_sum (f := fun j : Fin d => (c x j).natAbs)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : (∑ j : Fin d, (c x j).natAbs) ≤
        ∑ y ∈ V, ∑ j : Fin d, (c y j).natAbs :=
      Finset.single_le_sum (f := fun y => ∑ j : Fin d, (c y j).natAbs)
        (fun y _ => Nat.zero_le _) hx
    exact (h1.trans h2).trans (le_max_right _ _)
  have hM_le_int : ∀ x ∈ V, ∀ i : Fin d, |c x i| ≤ (M : ℤ) := by
    intro x hx i
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hM_le x hx i
  let φ : ℝ → ℤ := fun x => ∑ i : Fin d, c x i * B ^ i.1
  have hphi_sum : ∀ s : Multiset ℝ,
      (s.map φ).sum = ∑ i : Fin d, (s.map fun x => c x i).sum * B ^ i.1 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, ih]
        change (∑ i : Fin d, c x i * B ^ i.1) +
            (∑ i : Fin d, (s.map fun y => c y i).sum * B ^ i.1) =
          ∑ i : Fin d, (c x i + (s.map fun y => c y i).sum) * B ^ i.1
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [add_mul]
  have hL_map : ∀ s : Multiset ℝ, L s.sum = (s.map L).sum := by
    intro s
    simpa using L.toAddMonoidHom.map_multiset_sum s
  have hcoeff_sum : ∀ (s : Multiset ℝ) (i : Fin d),
      ((s.map L).sum) i = (s.map fun x => L x i).sum := by
    intro s i
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
        simp [Multiset.map_cons, Multiset.sum_cons, ih, Finsupp.add_apply]
  have hmem_W : ∀ (s : Multiset ℝ), (∀ x ∈ s, x ∈ V) → s.sum ∈ W := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp [W]
    | cons x s ih =>
        rw [Multiset.sum_cons]
        have hxW : x ∈ W := Submodule.subset_span (by
          exact (Finset.mem_coe).mpr (hs x (by simp)))
        exact W.add_mem hxW (ih (fun y hy => hs y (by simp [hy])))
  have hinj : ∀ x ∈ W, ∀ y ∈ W, L x = L y → x = y := by
    intro x hx y hy hxy
    have hrepr : b.repr ⟨x, hx⟩ = b.repr ⟨y, hy⟩ := by
      rw [← hL_apply x hx, ← hL_apply y hy]
      exact hxy
    have hsub : (⟨x, hx⟩ : W) = ⟨y, hy⟩ := by
      have := congrArg (fun z => b.repr.symm z) hrepr
      simpa using this
    exact congrArg Subtype.val hsub
  refine ⟨φ, ?_, ?_⟩
  · simp [φ, c]
  · intro s1 s2 h1V h2V hcard1 hcard2
    constructor
    · intro hsum
      have hLsum : L s1.sum = L s2.sum := by rw [hsum]
      have hcoef : ∀ i : Fin d,
          (s1.map fun x => c x i).sum = (s2.map fun x => c x i).sum := by
        intro i
        have hLi : ((s1.map L).sum) i = ((s2.map L).sum) i := by
          rw [← hL_map s1, ← hL_map s2]
          exact congrArg (fun z : Fin d →₀ ℚ => z i) hLsum
        rw [hcoeff_sum s1 i, hcoeff_sum s2 i] at hLi
        let g : ℝ → ℚ := fun x => (c x i : ℚ) / (D : ℚ)
        have hgmap1 : (s1.map fun x => L x i) = s1.map g := by
          apply Multiset.map_congr rfl
          intro x hx
          exact (hc_spec x (h1V x hx) i).symm
        have hgmap2 : (s2.map fun x => L x i) = s2.map g := by
          apply Multiset.map_congr rfl
          intro x hx
          exact (hc_spec x (h2V x hx) i).symm
        rw [hgmap1, hgmap2] at hLi
        have hsum_g1 : (s1.map g).sum =
            (((s1.map fun x => c x i).sum : ℤ) : ℚ) / (D : ℚ) := by
          dsimp [g]
          exact multiset_sum_map_div_eq s1 (fun x => c x i) (D : ℚ)
        have hsum_g2 : (s2.map g).sum =
            (((s2.map fun x => c x i).sum : ℤ) : ℚ) / (D : ℚ) := by
          dsimp [g]
          exact multiset_sum_map_div_eq s2 (fun x => c x i) (D : ℚ)
        rw [hsum_g1, hsum_g2] at hLi
        have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hDpos)
        have hrat : (((s1.map fun x => c x i).sum : ℤ) : ℚ) =
            (((s2.map fun x => c x i).sum : ℤ) : ℚ) := by
          exact (div_left_inj' hDne).mp hLi
        exact Int.cast_injective hrat
      rw [hphi_sum s1, hphi_sum s2]
      apply Finset.sum_congr rfl
      intro i _
      rw [hcoef i]
    · intro hphi_eq
      let δ : Fin d → ℤ := fun i =>
        (s1.map fun x => c x i).sum - (s2.map fun x => c x i).sum
      have hδsum : ∑ i : Fin d, δ i * B ^ i.1 = 0 := by
        have h := hphi_eq
        rw [hphi_sum s1, hphi_sum s2] at h
        calc
          (∑ i : Fin d, δ i * B ^ i.1)
              = ∑ i : Fin d,
                  ((s1.map fun x => c x i).sum * B ^ i.1 -
                    (s2.map fun x => c x i).sum * B ^ i.1) := by
                apply Finset.sum_congr rfl
                intro i _
                dsimp [δ]
                rw [sub_mul]
          _ = (∑ i : Fin d, (s1.map fun x => c x i).sum * B ^ i.1) -
                (∑ i : Fin d, (s2.map fun x => c x i).sum * B ^ i.1) :=
                by rw [Finset.sum_sub_distrib]
          _ = 0 := by rw [h, sub_self]
      have hbound : ∀ i : Fin d, |δ i| < B := by
        intro i
        have hA : |(s1.map fun x => c x i).sum| ≤ (K : ℤ) * (M : ℤ) := by
          have hterm : ∀ a ∈ s1.map (fun x => c x i), |a| ≤ (M : ℤ) := by
            intro a ha
            rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
            exact hM_le_int x (h1V x hx) i
          have hle := multiset_sum_abs_le_card_mul (s1.map fun x => c x i)
            (M : ℤ) hterm
          have hcardZ : (s1.card : ℤ) ≤ (K : ℤ) := by exact_mod_cast hcard1
          have hcard0 : (0 : ℤ) ≤ (s1.card : ℤ) := by positivity
          have hmul : (s1.card : ℤ) * (M : ℤ) ≤ (K : ℤ) * (M : ℤ) := by
            exact mul_le_mul_of_nonneg_right hcardZ hM0
          calc
            |(s1.map fun x => c x i).sum| ≤ ((s1.map fun x => c x i).card : ℤ) * (M : ℤ) := hle
            _ = (s1.card : ℤ) * (M : ℤ) := by simp
            _ ≤ (K : ℤ) * (M : ℤ) := hmul
        have hC : |(s2.map fun x => c x i).sum| ≤ (K : ℤ) * (M : ℤ) := by
          have hterm : ∀ a ∈ s2.map (fun x => c x i), |a| ≤ (M : ℤ) := by
            intro a ha
            rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
            exact hM_le_int x (h2V x hx) i
          have hle := multiset_sum_abs_le_card_mul (s2.map fun x => c x i)
            (M : ℤ) hterm
          have hcardZ : (s2.card : ℤ) ≤ (K : ℤ) := by exact_mod_cast hcard2
          have hcard0 : (0 : ℤ) ≤ (s2.card : ℤ) := by positivity
          have hmul : (s2.card : ℤ) * (M : ℤ) ≤ (K : ℤ) * (M : ℤ) := by
            exact mul_le_mul_of_nonneg_right hcardZ hM0
          calc
            |(s2.map fun x => c x i).sum| ≤ ((s2.map fun x => c x i).card : ℤ) * (M : ℤ) := hle
            _ = (s2.card : ℤ) * (M : ℤ) := by simp
            _ ≤ (K : ℤ) * (M : ℤ) := hmul
        have htri : |δ i| ≤ |(s1.map fun x => c x i).sum| +
            |(s2.map fun x => c x i).sum| := by
          dsimp [δ]
          calc
            |(s1.map fun x => c x i).sum - (s2.map fun x => c x i).sum|
                = |(s1.map fun x => c x i).sum + (-(s2.map fun x => c x i).sum)| := by
                  rw [sub_eq_add_neg]
            _ ≤ |(s1.map fun x => c x i).sum| + |-(s2.map fun x => c x i).sum| :=
                  abs_add_le _ _
            _ = |(s1.map fun x => c x i).sum| + |(s2.map fun x => c x i).sum| := by rw [abs_neg]
        dsimp [B]
        linarith
      have hδzero : ∀ i, δ i = 0 :=
        int_eq_zero_of_sum_pow_eq_zero B hBpos δ hbound hδsum
      have hcoef : ∀ i : Fin d,
          (s1.map fun x => c x i).sum = (s2.map fun x => c x i).sum := by
        intro i
        exact sub_eq_zero.mp (hδzero i)
      have hL_eq : L s1.sum = L s2.sum := by
        ext i
        rw [hL_map s1, hL_map s2, hcoeff_sum s1 i, hcoeff_sum s2 i]
        have hmapL : ∀ (s : Multiset ℝ), (∀ x ∈ s, x ∈ V) →
          (s.map fun x => L x i).sum = (((s.map fun x => c x i).sum : ℤ) : ℚ) / (D : ℚ) := by
          intro s hs
          have hmap : (s.map fun x => L x i) =
              s.map (fun x => (c x i : ℚ) / (D : ℚ)) := by
            apply Multiset.map_congr rfl
            intro x hx
            exact (hc_spec x (hs x hx) i).symm
          rw [hmap]
          exact multiset_sum_map_div_eq s (fun x => c x i) (D : ℚ)
        rw [hmapL s1 h1V, hmapL s2 h2V]
        rw [hcoef i]
      exact hinj s1.sum (hmem_W s1 h1V) s2.sum (hmem_W s2 h2V) hL_eq

/-! ## Infrastructure for the DNPTV finite-field argument -/

private lemma distZ_add_le (x y : ℝ) : distZ (x + y) ≤ distZ x + distZ y := by
  unfold distZ
  have h := round_le (x + y) (round x + round y)
  have hcast : (((round x + round y : ℤ)) : ℝ) =
      (round x : ℝ) + (round y : ℝ) := by
    push_cast
    ring
  rw [hcast] at h
  refine le_trans h ?_
  have hring : (x + y) - ((round x : ℝ) + (round y : ℝ)) =
      (x - (round x : ℝ)) + (y - (round y : ℝ)) := by ring
  rw [hring]
  exact abs_add_le _ _

private lemma distZ_multiset_sum_le (s : Multiset ℝ) :
    distZ s.sum ≤ (s.map distZ).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [distZ]
  | cons x s ih =>
      rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
      calc
        distZ (x + s.sum) ≤ distZ x + distZ s.sum := distZ_add_le _ _
        _ ≤ distZ x + (s.map distZ).sum := by linarith

private lemma multiset_sum_sq_le_card_mul_sum_sq {α : Type*} (s : Multiset α)
    (f : α → ℝ) :
    ((s.map f).sum) ^ 2 ≤ (s.card : ℝ) * (s.map fun x => (f x) ^ 2).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
        Multiset.map_cons, Multiset.sum_cons]
      push_cast
      by_cases hcard : s.card = 0
      · have hs0 : s = 0 := Multiset.card_eq_zero.mp hcard
        subst hs0
        simp
      · have hkpos : (0 : ℝ) < (s.card : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hcard
        set k : ℝ := (s.card : ℝ)
        set S : ℝ := (s.map f).sum
        set Q : ℝ := (s.map fun x => (f x) ^ 2).sum
        have hIH : S ^ 2 ≤ k * Q := ih
        have hd : 0 ≤ k * Q - S ^ 2 := by linarith
        have hB : 0 ≤ k * (f a) ^ 2 + Q - 2 * f a * S := by
          have hid : 4 * k * (k * (f a) ^ 2 + Q - 2 * f a * S) =
              4 * (k * f a - S) ^ 2 + 4 * (k * Q - S ^ 2) := by ring
          have hnn : 0 ≤ 4 * k * (k * (f a) ^ 2 + Q - 2 * f a * S) := by
            have h1 : 0 ≤ 4 * (k * f a - S) ^ 2 := by positivity
            have h2 : 0 ≤ 4 * (k * Q - S ^ 2) := by linarith
            linarith
          nlinarith [hnn, hkpos]
        have hgoal : 0 ≤ (k + 1) * (f a ^ 2 + Q) - (f a + S) ^ 2 := by
          linarith [hB, hd]
        dsimp [k, S, Q] at hgoal
        linarith

private lemma cos_two_pi_ge_one_sub_twenty_distZ_sq (z : ℝ) :
    1 - 20 * (distZ z) ^ 2 ≤ Real.cos (2 * Real.pi * z) := by
  let r : ℤ := round z
  let u : ℝ := z - (r : ℝ)
  have hdist : distZ z = |u| := by
    unfold distZ
    rw [show round z = r from rfl, show z - (r : ℝ) = u from rfl]
  have hu_half : |u| ≤ 1 / 2 := by
    rw [← hdist]
    exact distZ_le_half z
  have hz : z = u + (r : ℝ) := by dsimp [u]; ring
  have hcos_shift : Real.cos (2 * Real.pi * z) = Real.cos (2 * Real.pi * u) := by
    have harg : 2 * Real.pi * z = 2 * Real.pi * u + (r : ℝ) * (2 * Real.pi) := by
      rw [hz]; ring
    rw [harg]
    exact Real.cos_add_int_mul_two_pi (2 * Real.pi * u) r
  have hcos_id : Real.cos (2 * Real.pi * u) =
      1 - 2 * (Real.sin (Real.pi * u)) ^ 2 := by
    have h := Real.cos_two_mul_eq_one_sub (Real.pi * u)
    have harg : 2 * Real.pi * u = 2 * (Real.pi * u) := by ring
    rw [harg]
    exact h
  have hsin_sq : (Real.sin (Real.pi * u)) ^ 2 ≤ (Real.pi * u) ^ 2 :=
    Real.sin_sq_le_sq
  have hpi2 : (2 : ℝ) * Real.pi ^ 2 ≤ 20 := by
    have := Real.pi_lt_d2
    have := Real.pi_pos
    nlinarith
  rw [hcos_shift, hcos_id, hdist]
  have h1 : 2 * (Real.sin (Real.pi * u)) ^ 2 ≤ 2 * (Real.pi * u) ^ 2 := by
    nlinarith [hsin_sq]
  have h2 : 2 * (Real.pi * u) ^ 2 = 2 * Real.pi ^ 2 * u ^ 2 := by ring
  have h3 : 2 * Real.pi ^ 2 * u ^ 2 ≤ 20 * u ^ 2 := by
    exact mul_le_mul_of_nonneg_right hpi2 (sq_nonneg u)
  rw [sq_abs]
  nlinarith [h1, h2, h3]

private lemma sum_half_pow_Icc (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, ((1 : ℝ) / 2) ^ m) = 1 - ((1 : ℝ) / 2) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hle : 1 ≤ N + 1 := by omega
      have hstep := Finset.sum_Icc_succ_top (a := 1) (b := N) (by omega)
        (fun m : ℕ => ((1 : ℝ) / 2) ^ m)
      rw [hstep, ih, pow_succ]
      ring

private lemma sum_exp_neg_Icc_lt_one (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, Real.exp (-(m : ℝ))) < 1 := by
  have hterm : ∀ m ∈ Finset.Icc 1 N,
      Real.exp (-(m : ℝ)) ≤ ((1 : ℝ) / 2) ^ m := by
    intro m _
    have hexp_eq : Real.exp (-(m : ℝ)) = (Real.exp (-1)) ^ m := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp_eq]
    apply pow_le_pow_left₀ (le_of_lt (Real.exp_pos (-1)))
    have h2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have hinv := (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).2 h2
    rw [Real.exp_neg]
    simpa using hinv.le
  have hsum_le : (∑ m ∈ Finset.Icc 1 N, Real.exp (-(m : ℝ))) ≤
      ∑ m ∈ Finset.Icc 1 N, ((1 : ℝ) / 2) ^ m :=
    Finset.sum_le_sum hterm
  have hsum_half := sum_half_pow_Icc N
  have hpos : 0 < ((1 : ℝ) / 2) ^ N := by positivity
  linarith

private lemma rpow_mul_exp_neg_le (r : ℕ) {m : ℝ} (hm : 1 ≤ m) :
    m ^ ((r : ℝ) / 2) * Real.exp (-m + 2) ≤
      Real.exp (2 + (r : ℝ) ^ 2 / 4) := by
  have hm0 : 0 ≤ m := by linarith
  have hmpos : 0 < m := by linarith
  have hlog : Real.log m ≤ 2 * Real.sqrt m := by
    have h1 : Real.log (Real.sqrt m) ≤ Real.sqrt m := Real.log_le_self (Real.sqrt_nonneg m)
    have hsqrt_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
    have h2 : Real.log (Real.sqrt m) = Real.log m / 2 := Real.log_sqrt hm0
    rw [h2] at h1
    linarith
  have hlog_mul : Real.log m * ((r : ℝ) / 2) ≤ (r : ℝ) * Real.sqrt m := by
    have hr0 : 0 ≤ (r : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (r : ℝ) / 2)
    nlinarith
  have hsqrt_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
  have hamgm : (r : ℝ) * Real.sqrt m ≤ m + (r : ℝ) ^ 2 / 4 := by
    have hsq := sq_nonneg (Real.sqrt m - (r : ℝ) / 2)
    nlinarith [hsqrt_sq]
  have hexp_le : Real.log m * ((r : ℝ) / 2) + (-m + 2) ≤
      2 + (r : ℝ) ^ 2 / 4 := by
    linarith [hlog_mul, hamgm]
  calc
    m ^ ((r : ℝ) / 2) * Real.exp (-m + 2)
        = Real.exp (Real.log m * ((r : ℝ) / 2)) * Real.exp (-m + 2) := by
          rw [Real.rpow_def_of_pos hmpos]
    _ = Real.exp (Real.log m * ((r : ℝ) / 2) + (-m + 2)) := by
          rw [← Real.exp_add]
    _ ≤ Real.exp (2 + (r : ℝ) ^ 2 / 4) := Real.exp_le_exp.mpr hexp_le

/-! ## Character sums on `ZMod` -/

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

private lemma sum_stdAddChar_mul_eq (N : ℕ) [NeZero N] (a : ZMod N) :
    (∑ t : ZMod N, ZMod.stdAddChar (t * a)) =
      if a = 0 then (N : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := N)) a
    (ZMod.isPrimitive_stdAddChar N)
  simpa [ZMod.card] using h

private lemma norm_stdAddChar {N : ℕ} [NeZero N] (z : ZMod N) :
    ‖ZMod.stdAddChar z‖ = 1 := by
  rw [stdAddChar_val_eq]
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((z.val : ℝ) / (N : ℝ)) =
      (((2 * Real.pi * ((z.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma cos_arg_eq_stdAddChar_re {N : ℕ} [NeZero N] (z : ZMod N) :
    Real.cos (2 * Real.pi * ((z.val : ℝ) / (N : ℝ))) = (ZMod.stdAddChar z).re := by
  rw [stdAddChar_val_eq]
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((z.val : ℝ) / (N : ℝ)) =
      (((2 * Real.pi * ((z.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

private lemma stdAddChar_conj_eq_neg {N : ℕ} [NeZero N] (z : ZMod N) :
    (starRingEnd ℂ) (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  have hnorm := norm_stdAddChar z
  have hinv : (ZMod.stdAddChar z)⁻¹ = (starRingEnd ℂ) (ZMod.stdAddChar z) :=
    Complex.inv_eq_conj hnorm
  rw [← hinv]
  exact (AddChar.map_neg_eq_inv (ZMod.stdAddChar (N := N)) z).symm

private lemma zmod_val_mul_sub_dvd {N : ℕ} [NeZero N] (t : ZMod N) (z : ℤ) :
    ∃ k : ℤ, (t.val : ℤ) * z = ((t * (z : ZMod N)).val : ℤ) + (N : ℤ) * k := by
  let a : ℤ := (t.val : ℤ) * z
  let b : ℤ := ((t * (z : ZMod N)).val : ℤ)
  have hcast : (a : ZMod N) = (b : ZMod N) := by
    dsimp [a, b]
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val t]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdvd : (N : ℤ) ∣ b - a :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).mp hcast
  rcases hdvd with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  dsimp [a, b] at hk ⊢
  linarith

private lemma zmod_val_mul_real_eq {N : ℕ} [NeZero N] (t : ZMod N) (z : ℤ) :
    ∃ k : ℤ, (t.val : ℝ) / (N : ℝ) * (z : ℝ) =
      (((t * (z : ZMod N)).val : ℝ) / (N : ℝ)) + (k : ℝ) := by
  obtain ⟨k, hk⟩ := zmod_val_mul_sub_dvd t z
  have hNpos : 0 < (N : ℝ) := by
    have hNnz : N ≠ 0 := NeZero.ne N
    exact_mod_cast Nat.pos_of_ne_zero hNnz
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hkR : (t.val : ℝ) * (z : ℝ) =
      (((t * (z : ZMod N)).val : ℝ) + (N : ℝ) * (k : ℝ)) := by
    exact_mod_cast hk
  refine ⟨k, ?_⟩
  field_simp [hNne]
  linarith [hkR]

private lemma distZ_zmod_mul_val {N : ℕ} [NeZero N] (t : ZMod N) (z : ℤ) :
    distZ ((t.val : ℝ) / (N : ℝ) * (z : ℝ)) =
      distZ (((t * (z : ZMod N)).val : ℝ) / (N : ℝ)) := by
  obtain ⟨k, hk⟩ := zmod_val_mul_real_eq t z
  rw [hk, distZ_add_int]

private lemma stdAddChar_zmod_mul_val {N : ℕ} [NeZero N] (t : ZMod N) (z : ℤ) :
    ZMod.stdAddChar (t * (z : ZMod N)) =
      Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℝ) / (N : ℝ) * (z : ℝ))) := by
  rw [stdAddChar_val_eq, Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨k, hk⟩ := zmod_val_mul_real_eq t z
  refine ⟨-k, ?_⟩
  have hkC := congrArg (fun r : ℝ => (r : ℂ)) hk
  push_cast at hkC
  push_cast
  rw [hkC]
  ring

private lemma iterSumset_exists_multiset :
    ∀ (k : ℕ) (X : Finset ℝ) (y : ℝ),
      y ∈ iterSumset k X →
      ∃ s : Multiset ℝ, (∀ x ∈ s, x ∈ X) ∧ s.card = k ∧ s.sum = y := by
  intro k
  induction k with
  | zero =>
      intro X y hy
      simp [iterSumset] at hy
      subst y
      exact ⟨0, by simp, by simp, by simp⟩
  | succ k ih =>
      intro X y hy
      simp only [iterSumset, Finset.mem_biUnion, Finset.mem_image] at hy
      rcases hy with ⟨s0, hs0, x, hx, rfl⟩
      obtain ⟨s, hsX, hscard, hsum⟩ := ih X s0 hs0
      refine ⟨Multiset.cons x s, ?_, ?_, ?_⟩
      · intro z hz
        rcases Multiset.mem_cons.mp hz with rfl | hz
        · exact hx
        · exact hsX z hz
      · simp [Multiset.card_cons, hscard]
      · simp [Multiset.sum_cons, hsum, add_comm]

private lemma permAtomProb_le_of_fourier
    {n : ℕ} (w v : Fin n → ℝ) (x : ℝ)
    (a_int : Fin n → Fin n → ℤ) (x_int : ℤ)
    {p : ℕ} [NeZero p] (hp0 : 0 < p)
    (hperm : ∀ π : Equiv.Perm (Fin n),
      permSum w v π = x ↔
        ((∑ i : Fin n, a_int i (π i) : ℤ) : ZMod p) = (x_int : ZMod p))
    (S : ZMod p → ℝ)
    (hbound : ∀ t : ZMod p,
      ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n),
          Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℝ) / (p : ℝ)) *
            (((∑ i : Fin n, a_int i (π i) : ℤ) : ℂ)))‖ ≤
      Real.exp (-(roosConst / (n : ℝ) ^ 3) * S t)) :
    permAtomProb w v x ≤ (p : ℝ)⁻¹ *
      ∑ t : ZMod p, Real.exp (-(roosConst / (n : ℝ) ^ 3) * S t) := by
  classical
  set ρ : ℝ := permAtomProb w v x with hρdef
  have hρ_nonneg : 0 ≤ ρ := by
    rw [hρdef]
    unfold permAtomProb
    positivity
  have hpC : (p : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hp0)
  have hpRpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hpRne : (p : ℝ) ≠ 0 := ne_of_gt hpRpos
  have hfact_pos : 0 < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hfact_ne : ((Nat.factorial n : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hfact_pos)
  have hind : ∀ π : Equiv.Perm (Fin n),
      (if permSum w v π = x then (1 : ℂ) else 0) =
        (p : ℂ)⁻¹ * ∑ t : ZMod p,
          ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p)) := by
    intro π
    let a : ZMod p := (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p)
    have ha_zero : a = 0 ↔ permSum w v π = x := by
      dsimp [a]
      have hcast : (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p) =
          ((∑ i : Fin n, a_int i (π i) : ℤ) : ZMod p) - (x_int : ZMod p) :=
        Int.cast_sub _ _
      rw [hcast, sub_eq_zero]
      exact (hperm π).symm
    have hsum := sum_stdAddChar_mul_eq p a
    by_cases hc : permSum w v π = x
    · have ha : a = 0 := ha_zero.mpr hc
      rw [if_pos hc]
      rw [show (∑ t : ZMod p,
          ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p))) =
          ∑ t : ZMod p, ZMod.stdAddChar (t * a) from rfl]
      rw [hsum, if_pos ha]
      field_simp [hpC]
    · have ha : a ≠ 0 := fun h => hc (ha_zero.mp h)
      rw [if_neg hc]
      rw [show (∑ t : ZMod p,
          ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p))) =
          ∑ t : ZMod p, ZMod.stdAddChar (t * a) from rfl]
      rw [hsum, if_neg ha]
      simp
  have hsum_boole : (∑ π : Equiv.Perm (Fin n),
        (if permSum w v π = x then (1 : ℝ) else 0)) =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => permSum w v π = x).card : ℝ) := by
    exact (Finset.sum_boole (R := ℝ)
      (fun π : Equiv.Perm (Fin n) => permSum w v π = x)
      (Finset.univ : Finset (Equiv.Perm (Fin n))))
  have hρ_eq_sum : ρ = (Nat.factorial n : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), (if permSum w v π = x then (1 : ℝ) else 0) := by
    rw [hρdef]
    unfold permAtomProb
    rw [div_eq_mul_inv, hsum_boole, mul_comm]
  have hρ_complex : ((ρ : ℝ) : ℂ) =
      ((Nat.factorial n : ℝ) : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), (if permSum w v π = x then (1 : ℂ) else 0) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hρ_eq_sum
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum] at h
    rw [h]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    by_cases hc : permSum w v π = x <;> simp [hc]
  have hcomplex : ((ρ : ℝ) : ℂ) =
      (p : ℂ)⁻¹ *
        ∑ t : ZMod p,
          ((Nat.factorial n : ℝ) : ℂ)⁻¹ *
            ∑ π : Equiv.Perm (Fin n),
              ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p)) := by
    have hsum_ind :
        (∑ π : Equiv.Perm (Fin n), (if permSum w v π = x then (1 : ℂ) else 0)) =
          (p : ℂ)⁻¹ * ∑ t : ZMod p, ∑ π : Equiv.Perm (Fin n),
            ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p)) := by
      calc
        (∑ π : Equiv.Perm (Fin n), (if permSum w v π = x then (1 : ℂ) else 0))
            = ∑ π : Equiv.Perm (Fin n),
                (p : ℂ)⁻¹ * ∑ t : ZMod p,
                  ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p)) := by
              apply Finset.sum_congr rfl
              intro π _
              exact hind π
        _ = (p : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∑ t : ZMod p,
                  ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p)) := by
              rw [Finset.mul_sum]
        _ = (p : ℂ)⁻¹ * ∑ t : ZMod p, ∑ π : Equiv.Perm (Fin n),
                  ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p)) := by
              rw [Finset.sum_comm]
    calc
      ((ρ : ℝ) : ℂ)
          = ((Nat.factorial n : ℝ) : ℂ)⁻¹ *
              (∑ π : Equiv.Perm (Fin n), (if permSum w v π = x then (1 : ℂ) else 0)) := hρ_complex
      _ = ((Nat.factorial n : ℝ) : ℂ)⁻¹ *
              ((p : ℂ)⁻¹ * ∑ t : ZMod p, ∑ π : Equiv.Perm (Fin n),
                ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p))) := by
            rw [hsum_ind]
      _ = (p : ℂ)⁻¹ *
              (((Nat.factorial n : ℝ) : ℂ)⁻¹ *
                ∑ t : ZMod p, ∑ π : Equiv.Perm (Fin n),
                  ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p))) := by
            ring
      _ = (p : ℂ)⁻¹ *
              ∑ t : ZMod p,
                ((Nat.factorial n : ℝ) : ℂ)⁻¹ *
                  ∑ π : Equiv.Perm (Fin n),
                    ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p)) := by
            congr 1
            rw [Finset.mul_sum]
  have hinner_le : ∀ t : ZMod p,
      ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n),
          ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p))‖ ≤
      Real.exp (-(roosConst / (n : ℝ) ^ 3) * S t) := by
    intro t
    let c : ℂ := ZMod.stdAddChar (-(t * (x_int : ZMod p)))
    have hc_norm : ‖c‖ = 1 := norm_stdAddChar _
    have hsplit : ∀ π : Equiv.Perm (Fin n),
        ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p)) =
          c * ZMod.stdAddChar (t * ((∑ i : Fin n, a_int i (π i) : ℤ) : ZMod p)) := by
      intro π
      have hsub : t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p) =
          t * ((∑ i : Fin n, a_int i (π i) : ℤ) : ZMod p) +
            (-(t * (x_int : ZMod p))) := by
        push_cast
        ring
      rw [hsub, AddChar.map_add_eq_mul]
      simp [c, mul_comm]
    have hsum_split :
        (∑ π : Equiv.Perm (Fin n),
          ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p))) =
        c * ∑ π : Equiv.Perm (Fin n),
          ZMod.stdAddChar (t * ((∑ i : Fin n, a_int i (π i) : ℤ) : ZMod p)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro π _
      exact hsplit π
    have hexpeq :
        (∑ π : Equiv.Perm (Fin n),
          ZMod.stdAddChar (t * ((∑ i : Fin n, a_int i (π i) : ℤ) : ZMod p))) =
        ∑ π : Equiv.Perm (Fin n),
          Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℝ) / (p : ℝ)) *
            (((∑ i : Fin n, a_int i (π i) : ℤ) : ℂ))) := by
      apply Finset.sum_congr rfl
      intro π _
      rw [stdAddChar_zmod_mul_val t (∑ i : Fin n, a_int i (π i))]
      congr 1
      push_cast
      ring
    calc
      ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n),
          ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p))‖
          = ‖c * (((Nat.factorial n : ℝ) : ℂ)⁻¹ *
              ∑ π : Equiv.Perm (Fin n),
                ZMod.stdAddChar (t * ((∑ i : Fin n, a_int i (π i) : ℤ) : ZMod p)))‖ := by
            rw [hsum_split]
            congr 1
            ring
      _ = ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
              ∑ π : Equiv.Perm (Fin n),
                ZMod.stdAddChar (t * ((∑ i : Fin n, a_int i (π i) : ℤ) : ZMod p))‖ := by
            rw [norm_mul, hc_norm, one_mul]
      _ = ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
              ∑ π : Equiv.Perm (Fin n),
                Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℝ) / (p : ℝ)) *
                  (((∑ i : Fin n, a_int i (π i) : ℤ) : ℂ)))‖ := by
            rw [hexpeq]
      _ ≤ Real.exp (-(roosConst / (n : ℝ) ^ 3) * S t) := hbound t
  calc
    ρ = ‖((ρ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ_nonneg]
    _ = ‖(p : ℂ)⁻¹ *
        ∑ t : ZMod p,
          ((Nat.factorial n : ℝ) : ℂ)⁻¹ *
            ∑ π : Equiv.Perm (Fin n),
              ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p))‖ := by
      rw [hcomplex]
    _ ≤ (p : ℝ)⁻¹ *
        ∑ t : ZMod p, Real.exp (-(roosConst / (n : ℝ) ^ 3) * S t) := by
      have h1 : ‖(p : ℂ)⁻¹ *
          ∑ t : ZMod p,
            ((Nat.factorial n : ℝ) : ℂ)⁻¹ *
              ∑ π : Equiv.Perm (Fin n),
                ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p))‖ ≤
          ‖(p : ℂ)⁻¹‖ *
            ∑ t : ZMod p,
              ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
                ∑ π : Equiv.Perm (Fin n),
                  ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p))‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      have hpinv : ‖(p : ℂ)⁻¹‖ = (p : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_natCast]
      have hsum_le :
          (∑ t : ZMod p,
              ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
                ∑ π : Equiv.Perm (Fin n),
                  ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p))‖) ≤
          ∑ t : ZMod p, Real.exp (-(roosConst / (n : ℝ) ^ 3) * S t) :=
        Finset.sum_le_sum (fun t _ => hinner_le t)
      calc
        ‖(p : ℂ)⁻¹ *
          ∑ t : ZMod p,
            ((Nat.factorial n : ℝ) : ℂ)⁻¹ *
              ∑ π : Equiv.Perm (Fin n),
                ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p))‖
            ≤ ‖(p : ℂ)⁻¹‖ *
              ∑ t : ZMod p,
                ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
                  ∑ π : Equiv.Perm (Fin n),
                    ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p))‖ := h1
        _ = (p : ℝ)⁻¹ *
              ∑ t : ZMod p,
                ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
                  ∑ π : Equiv.Perm (Fin n),
                    ZMod.stdAddChar (t * (((∑ i : Fin n, a_int i (π i) : ℤ) - x_int : ℤ) : ZMod p))‖ := by
              rw [hpinv]
        _ ≤ (p : ℝ)⁻¹ *
              ∑ t : ZMod p, Real.exp (-(roosConst / (n : ℝ) ^ 3) * S t) := by
              apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpRpos.le)
              exact hsum_le

private lemma parseval_zmod (N : ℕ) [NeZero N] (L : Finset (ZMod N)) :
    (∑ a : ZMod N,
      Complex.normSq (∑ t ∈ L, ZMod.stdAddChar (a * t))) =
      (N : ℝ) * (L.card : ℝ) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  calc
    (∑ a : ZMod N,
        (Complex.normSq (∑ t ∈ L, ZMod.stdAddChar (a * t)) : ℂ))
        = ∑ a : ZMod N,
            (∑ t ∈ L, ZMod.stdAddChar (a * t)) *
              (starRingEnd ℂ) (∑ t ∈ L, ZMod.stdAddChar (a * t)) := by
          apply Finset.sum_congr rfl
          intro a _
          exact (Complex.mul_conj _).symm
    _ = ∑ a : ZMod N, ∑ t ∈ L, ∑ u ∈ L,
            ZMod.stdAddChar (a * t) *
              (starRingEnd ℂ) (ZMod.stdAddChar (a * u)) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [map_sum, Finset.sum_mul_sum]
    _ = ∑ a : ZMod N, ∑ t ∈ L, ∑ u ∈ L,
            ZMod.stdAddChar (a * t) * ZMod.stdAddChar (-(a * u)) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro u _
          rw [stdAddChar_conj_eq_neg]
    _ = ∑ t ∈ L, ∑ u ∈ L, ∑ a : ZMod N,
            ZMod.stdAddChar (a * t) * ZMod.stdAddChar (-(a * u)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_comm]
    _ = ∑ t ∈ L, ∑ u ∈ L, (if t - u = 0 then (N : ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro u _
          have hprod : ∀ a : ZMod N,
              ZMod.stdAddChar (a * t) * ZMod.stdAddChar (-(a * u)) =
                ZMod.stdAddChar (a * (t - u)) := by
            intro a
            have h : a * t + -(a * u) = a * (t - u) := by ring
            rw [← h, AddChar.map_add_eq_mul]
          simp_rw [hprod]
          exact sum_stdAddChar_mul_eq N (t - u)
    _ = (N : ℂ) * (L.card : ℂ) := by
          calc
            (∑ t ∈ L, ∑ u ∈ L, (if t - u = 0 then (N : ℂ) else 0))
                = ∑ t ∈ L, (N : ℂ) := by
                  apply Finset.sum_congr rfl
                  intro t ht
                  rw [Finset.sum_eq_single t]
                  · simp
                  · intro u _ hut
                    have hne : t - u ≠ 0 := by
                      intro h
                      exact hut (sub_eq_zero.mp h).symm
                    simp [hne]
                  · intro hnot
                    exact absurd ht hnot
            _ = (N : ℂ) * (L.card : ℂ) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  ring

private lemma dual_card_le (N : ℕ) [NeZero N] (hN : 0 < N)
    (L : Finset (ZMod N)) (hLpos : 0 < L.card) :
    (Finset.univ.filter fun a : ZMod N =>
      (∑ t ∈ L, (distZ (((a * t).val : ℝ) / (N : ℝ))) ^ 2) ≤
        (L.card : ℝ) / 40).card ≤ 4 * (N : ℝ) / (L.card : ℝ) := by
  classical
  let dualS : ZMod N → ℝ := fun a =>
    ∑ t ∈ L, (distZ (((a * t).val : ℝ) / (N : ℝ))) ^ 2
  let dualSet : Finset (ZMod N) :=
    Finset.univ.filter fun a => dualS a ≤ (L.card : ℝ) / 40
  let T : ZMod N → ℝ := fun a =>
    ∑ t ∈ L, Real.cos (2 * Real.pi * (((a * t).val : ℝ) / (N : ℝ)))
  let C : ZMod N → ℂ := fun a => ∑ t ∈ L, ZMod.stdAddChar (a * t)
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hLposR : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast hLpos
  have hT_eq : ∀ a : ZMod N, T a = (C a).re := by
    intro a
    dsimp [T, C]
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro t _
    exact cos_arg_eq_stdAddChar_re (a * t)
  have hT_ge : ∀ a ∈ dualSet, (L.card : ℝ) / 2 ≤ T a := by
    intro a ha
    have hdual : dualS a ≤ (L.card : ℝ) / 40 := (Finset.mem_filter.mp ha).2
    have hsum_le :
        (∑ t ∈ L, (1 - 20 * (distZ (((a * t).val : ℝ) / (N : ℝ))) ^ 2)) ≤ T a := by
      apply Finset.sum_le_sum
      intro t _
      exact cos_two_pi_ge_one_sub_twenty_distZ_sq _
    have hsum_eq :
        (∑ t ∈ L, (1 - 20 * (distZ (((a * t).val : ℝ) / (N : ℝ))) ^ 2)) =
          (L.card : ℝ) - 20 * dualS a := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      dsimp [dualS]
      rw [Finset.mul_sum]
    linarith
  have hT_sq : ∀ a ∈ dualSet,
      ((L.card : ℝ) / 2) ^ 2 ≤ Complex.normSq (C a) := by
    intro a ha
    have hge := hT_ge a ha
    have hnonneg : 0 ≤ T a := by linarith [hLposR]
    calc
      ((L.card : ℝ) / 2) ^ 2 ≤ (T a) ^ 2 := by
        have hbase_nonneg : 0 ≤ (L.card : ℝ) / 2 := by linarith [hLposR]
        exact pow_le_pow_left₀ hbase_nonneg hge 2
      _ = ((C a).re) ^ 2 := by rw [hT_eq a]
      _ ≤ Complex.normSq (C a) := by
        simpa [sq] using Complex.re_sq_le_normSq (C a)
  have hsum_lower :
      (dualSet.card : ℝ) * ((L.card : ℝ) / 2) ^ 2 ≤
        ∑ a : ZMod N, Complex.normSq (C a) := by
    calc
      (dualSet.card : ℝ) * ((L.card : ℝ) / 2) ^ 2
          = ∑ a ∈ dualSet, ((L.card : ℝ) / 2) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ dualSet, Complex.normSq (C a) :=
            Finset.sum_le_sum (fun a ha => hT_sq a ha)
      _ ≤ ∑ a : ZMod N, Complex.normSq (C a) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ dualSet)
            intro a _ _
            exact Complex.normSq_nonneg _
  have hparseval : (∑ a : ZMod N, Complex.normSq (C a)) =
      (N : ℝ) * (L.card : ℝ) := by
    dsimp [C]
    exact parseval_zmod N L
  have hmain :
      (dualSet.card : ℝ) * ((L.card : ℝ) / 2) ^ 2 ≤ (N : ℝ) * (L.card : ℝ) := by
    rw [← hparseval]
    exact hsum_lower
  have hsq_pos : 0 < ((L.card : ℝ) / 2) ^ 2 := by positivity
  have hle_div :
      (dualSet.card : ℝ) ≤ ((N : ℝ) * (L.card : ℝ)) / ((L.card : ℝ) / 2) ^ 2 :=
    (le_div_iff₀ hsq_pos).2 hmain
  have hrewrite :
      ((N : ℝ) * (L.card : ℝ)) / ((L.card : ℝ) / 2) ^ 2 =
        4 * (N : ℝ) / (L.card : ℝ) := by
    field_simp [ne_of_gt hLposR]
    ring
  rw [hrewrite] at hle_div
  exact hle_div

private lemma int_cast_multiset_sum_real (s : Multiset ℤ) :
    ((s.sum : ℤ) : ℝ) = (s.map (fun z : ℤ => (z : ℝ))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp [Multiset.sum_cons, ih]

private lemma int_cast_multiset_sum_zmod {N : ℕ} (s : Multiset ℤ) :
    ((s.sum : ℤ) : ZMod N) = (s.map (fun z : ℤ => (z : ZMod N))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp [Multiset.sum_cons, ih]

private lemma multiset_sum_map_le_card_mul {α : Type*} (s : Multiset α)
    (f : α → ℝ) (M : ℝ) (h : ∀ x ∈ s, f x ≤ M) :
    (s.map f).sum ≤ (s.card : ℝ) * M := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      push_cast
      have ha := h a (by simp)
      have his := ih (fun x hx => h x (by simp [hx]))
      nlinarith

private noncomputable def roosW : ℝ := 2 / roosConst
private noncomputable def roosK160 : ℝ := 40 * roosW
private noncomputable def roosK640 : ℝ := 4 * roosK160
private noncomputable def roosK15360 : ℝ := 96 * roosK160

private lemma roosW_ge4 : 4 ≤ roosW := by
  dsimp [roosW]
  have hcpos := roosConst_pos
  have hcle := roosConst_le_half
  rw [le_div_iff₀ hcpos]
  linarith

private lemma roosW_pos : 0 < roosW := lt_of_lt_of_le (by norm_num) roosW_ge4
private lemma roosK160_ge160 : 160 ≤ roosK160 := by dsimp [roosK160]; linarith [roosW_ge4]
private lemma roosK160_pos : 0 < roosK160 := lt_of_lt_of_le (by norm_num) roosK160_ge160
private lemma roosK640_pos : 0 < roosK640 := by dsimp [roosK640]; linarith [roosK160_pos]
private lemma roosK15360_pos : 0 < roosK15360 := by dsimp [roosK15360]; linarith [roosK160_pos]

private lemma k_rpow_neg_bound {n' m k : ℝ} (hn' : 0 < n') (hm : 0 < m)
    (hks : Real.sqrt (n' / (roosK160 * m)) / 2 ≤ k) (r : ℕ) :
    k ^ (-(r : ℝ)) ≤
      (2 : ℝ) ^ (r : ℝ) * roosK160 ^ ((r : ℝ) / 2) *
        m ^ ((r : ℝ) / 2) * (n') ^ (-(r : ℝ) / 2) := by
  have hKpos : 0 < roosK160 := roosK160_pos
  have hxpos : 0 < n' / (roosK160 * m) := by positivity
  have hbpos : 0 < Real.sqrt (n' / (roosK160 * m)) / 2 := by positivity
  have hneg : -(r : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg r)
  have hk_le : k ^ (-(r : ℝ)) ≤
      (Real.sqrt (n' / (roosK160 * m)) / 2) ^ (-(r : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hbpos hks hneg
  refine le_trans hk_le ?_
  have hb_eq : Real.sqrt (n' / (roosK160 * m)) / 2 =
      (2 : ℝ)⁻¹ * (n' / (roosK160 * m)) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    ring
  rw [hb_eq]
  have hbase0 : 0 ≤ (2 : ℝ)⁻¹ := by norm_num
  have hsqrt0 : 0 ≤ (n' / (roosK160 * m)) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (le_of_lt hxpos) _
  rw [Real.mul_rpow hbase0 hsqrt0]
  have h2 : ((2 : ℝ)⁻¹) ^ (-(r : ℝ)) = (2 : ℝ) ^ (r : ℝ) := by
    rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
  have hsqrtneg : ((n' / (roosK160 * m)) ^ (1 / 2 : ℝ)) ^ (-(r : ℝ)) =
      (n' / (roosK160 * m)) ^ (-(r : ℝ) / 2) := by
    rw [← Real.rpow_mul (le_of_lt hxpos) (1 / 2 : ℝ) (-(r : ℝ))]
    congr 1
    ring
  rw [h2, hsqrtneg]
  have hxexpr : (n' / (roosK160 * m)) ^ (-(r : ℝ) / 2) =
      (n') ^ (-(r : ℝ) / 2) * (roosK160 * m) ^ ((r : ℝ) / 2) := by
    rw [Real.div_rpow (le_of_lt hn') (by positivity : 0 ≤ roosK160 * m) (-(r : ℝ) / 2)]
    have hneg_eq : -(r : ℝ) / 2 = -((r : ℝ) / 2) := by ring
    rw [hneg_eq, Real.rpow_neg (by positivity : 0 ≤ roosK160 * m) ((r : ℝ) / 2)]
    rw [div_eq_mul_inv, inv_inv]
  have h160m : (roosK160 * m : ℝ) ^ ((r : ℝ) / 2) =
      roosK160 ^ ((r : ℝ) / 2) * m ^ ((r : ℝ) / 2) := by
    exact Real.mul_rpow hKpos.le (le_of_lt hm)
  rw [hxexpr, h160m]
  ring_nf
  exact le_rfl

private lemma sum_quad_type {n : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin n × Fin n × Fin n × Fin n → α) :
    (∑ q : Fin n × Fin n × Fin n × Fin n, f q) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f (i, j, k, l) := by
  simp only [Fintype.sum_prod_type]

theorem dnptv_inverse_prod_eps_proved :
    ∀ (ε : ℝ), 0 < ε → ε < 1 →
      ∃ (R : ℕ) (C1 : ℝ) (N1 : ℕ), 0 < C1 ∧
        ∀ (n : ℕ), N1 ≤ n →
          ∀ (w v : Fin n → ℝ) (x : ℝ),
            (n : ℝ) ^ (-(5 : ℝ) / 2) ≤ permAtomProb w v x →
            ∃ (r : ℕ) (Q : ProperSymGAP r),
              r ≤ R ∧
              (Q.toFinset.card : ℝ) ≤ C1 * (permAtomProb w v x)⁻¹ * (n : ℝ) ^ (-(r : ℝ) / 2) ∧
              (1 - ε) * (n : ℝ) ^ 4 ≤ (quadCount w v Q.toFinset : ℝ) := by
  intro ε hε0 hε1
  obtain ⟨R, Cnv, hCnvpos, hNV⟩ := nguyen_vu_long_range_inverse 10 (by norm_num)
  let Aeps : ℝ := max 1 ((ε / 2)⁻¹)
  have hAeps1 : 1 ≤ Aeps := le_max_left _ _
  have hAeps_pos : 0 < Aeps := by linarith
  let C1 : ℝ := Cnv * 4 * Real.exp (2 + (R : ℝ) ^ 2 / 4) *
    (2 : ℝ) ^ (R : ℝ) * roosK160 ^ ((R : ℝ) / 2) * Aeps ^ ((R : ℝ) / 2)
  have hC1pos : 0 < C1 := by
    have hKpos := roosK160_pos
    dsimp [C1]
    positivity
  have h2n : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := Filter.eventually_ge_atTop 2
  have hεn : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ ε * (n : ℝ) := by
    have hT : Tendsto (fun n : ℕ => ε * (n : ℝ)) Filter.atTop Filter.atTop :=
      Tendsto.const_mul_atTop hε0 tendsto_natCast_atTop_atTop
    exact hT.eventually (Filter.eventually_ge_atTop 2)
  have hpow1 : ∀ᶠ n : ℕ in Filter.atTop,
      roosK15360 / ε ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
    have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 4))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 4)).comp
        tendsto_natCast_atTop_atTop
    exact hT.eventually (Filter.eventually_ge_atTop (roosK15360 / ε))
  have hpow2 : ∀ᶠ n : ℕ in Filter.atTop,
      4 * Real.exp 1 * (roosK15360 / ε) ^ 5 ≤ (n : ℝ) ^ ((5 : ℝ) / 4) := by
    have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 4))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (5 : ℝ) / 4)).comp
        tendsto_natCast_atTop_atTop
    exact hT.eventually (Filter.eventually_ge_atTop _)
  have hevent : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (w v : Fin n → ℝ) (x : ℝ),
        (n : ℝ) ^ (-(5 : ℝ) / 2) ≤ permAtomProb w v x →
        ∃ (r : ℕ) (Q : ProperSymGAP r),
          r ≤ R ∧
          (Q.toFinset.card : ℝ) ≤ C1 * (permAtomProb w v x)⁻¹ * (n : ℝ) ^ (-(r : ℝ) / 2) ∧
          (1 - ε) * (n : ℝ) ^ 4 ≤ (quadCount w v Q.toFinset : ℝ) := by
    filter_upwards [h2n, hεn, hpow1, hpow2] with n hn2 hεn hpow1 hpow2
    intro w v x hρ_ge
    have hnpos : 0 < n := by omega
    have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hnR2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    let ρ : ℝ := permAtomProb w v x
    have hρ_pos : 0 < ρ := by
      have hbase_pos : 0 < (n : ℝ) ^ (-(5 : ℝ) / 2) := Real.rpow_pos_of_pos hnRpos _
      dsimp [ρ]
      linarith
    let n' : ℕ := Nat.floor (ε * (n : ℝ))
    have hn'2 : 2 ≤ n' := by
      dsimp [n']
      exact Nat.le_floor hεn
    have hn'pos : 0 < n' := by omega
    have hn'Rpos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'pos
    have hn'_le_epsn : (n' : ℝ) ≤ ε * (n : ℝ) := by
      dsimp [n']
      exact Nat.floor_le (by positivity)
    have hn'_lt : ε * (n : ℝ) < (n' : ℝ) + 1 := by
      have h := Nat.lt_succ_floor (ε * (n : ℝ))
      dsimp [n']
      have h' : ε * (n : ℝ) < ((Nat.floor (ε * (n : ℝ)) : ℕ) : ℝ) + 1 := by
        have hh : ε * (n : ℝ) < ((Nat.floor (ε * (n : ℝ))).succ : ℝ) := h
        simpa [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using hh
      exact h'
    have hn'_ge : (ε / 2) * (n : ℝ) ≤ (n' : ℝ) := by
      have : ε * (n : ℝ) - 1 ≤ (n' : ℝ) := by linarith
      linarith
    have hn'_le_epsn' : ε * (n : ℝ) ≤ (n : ℝ) := by
      calc ε * (n : ℝ) ≤ 1 * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hε1.le hnRpos.le
        _ = (n : ℝ) := one_mul _
    have hn'_le_nR : (n' : ℝ) ≤ (n : ℝ) := by linarith
    let K : ℕ := max (2 * n) (4 * n + 4)
    have hK_ge_2n : 2 * n ≤ K := le_max_left _ _
    have hK_ge_4n4 : 4 * n + 4 ≤ K := le_max_right _ _
    have hK_ge_2 : 2 ≤ K := by omega
    have hK_ge_3 : 3 ≤ K := by omega
    let V_prod : Finset ℝ :=
      (Finset.univ : Finset (Fin n × Fin n)).image fun ij => w ij.1 * v ij.2
    let V_quad : Finset ℝ :=
      (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).image fun q =>
        quadProd w v q
    let V_base : Finset ℝ := (({0, x} : Finset ℝ) ∪ V_prod) ∪ V_quad
    have hV_base_zero : (0 : ℝ) ∈ V_base := by
      dsimp [V_base]
      simp
    have hV_base_x : x ∈ V_base := by
      dsimp [V_base]
      simp
    have hV_base_prod : ∀ i j : Fin n, w i * v j ∈ V_base := by
      intro i j
      have hmem : w i * v j ∈ V_prod := by
        dsimp [V_prod]
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
      dsimp [V_base]
      simp [hmem]
    have hV_base_quad : ∀ q : Fin n × Fin n × Fin n × Fin n,
        quadProd w v q ∈ V_base := by
      intro q
      have hmem : quadProd w v q ∈ V_quad := by
        dsimp [V_quad]
        exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
      dsimp [V_base]
      simp [hmem]
    obtain ⟨φ, hφ0, hφiso⟩ := tao_vu_freiman_iso_Z V_base K
    let maxAbs : ℕ := 1 + ∑ y ∈ V_base, (φ y).natAbs
    have hmaxAbs_ge1 : 1 ≤ maxAbs := by dsimp [maxAbs]; omega
    have hmaxAbs0 : (0 : ℤ) ≤ (maxAbs : ℤ) := by
      exact_mod_cast (show 0 ≤ maxAbs by omega)
    have hmaxAbs1 : (1 : ℤ) ≤ (maxAbs : ℤ) := by exact_mod_cast hmaxAbs_ge1
    have hφ_le_maxAbs : ∀ y ∈ V_base, (φ y).natAbs ≤ maxAbs := by
      intro y hy
      have hle : (φ y).natAbs ≤ ∑ z ∈ V_base, (φ z).natAbs :=
        Finset.single_le_sum (f := fun z => (φ z).natAbs)
          (fun z _ => Nat.zero_le _) hy
      dsimp [maxAbs]
      omega
    have hφ_abs_le : ∀ y ∈ V_base, |φ y| ≤ (maxAbs : ℤ) := by
      intro y hy
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hφ_le_maxAbs y hy
    let pThresh : ℕ := max (n ^ 6) (2 * K * maxAbs + 10)
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (pThresh + 1)
    have hp_gt : pThresh < p := by omega
    have hp_two : 2 ≤ p := hp_prime.two_le
    have hp_pos : 0 < p := by omega
    haveI : NeZero p := ⟨by omega⟩
    have hp_gt_n6 : n ^ 6 < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
    have hp_gt_2K : 2 * K * maxAbs + 10 < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
    have hp_gt_2K' : 2 * K * maxAbs < p := by omega
    have hpRpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    let a_int : Fin n → Fin n → ℤ := fun i j => φ (w i * v j)
    let x_int : ℤ := φ x
    have hquad_int : ∀ i j k l : Fin n,
        a_int i k - a_int j k - a_int i l + a_int j l =
          φ (quadProd w v (i, j, k, l)) := by
      intro i j k l
      let m1 : Multiset ℝ :=
        Multiset.cons (w i * v k) (Multiset.cons (w j * v l) 0)
      let m2 : Multiset ℝ :=
        Multiset.cons (w j * v k)
          (Multiset.cons (w i * v l)
            (Multiset.cons (quadProd w v (i, j, k, l)) 0))
      have hm1V : ∀ z ∈ m1, z ∈ V_base := by
        intro z hz
        simp [m1] at hz
        rcases hz with rfl | rfl
        · exact hV_base_prod i k
        · exact hV_base_prod j l
      have hm2V : ∀ z ∈ m2, z ∈ V_base := by
        intro z hz
        simp [m2] at hz
        rcases hz with rfl | rfl | rfl
        · exact hV_base_prod j k
        · exact hV_base_prod i l
        · exact hV_base_quad (i, j, k, l)
      have hm1card : m1.card ≤ K := by
        have : m1.card = 2 := by simp [m1]
        omega
      have hm2card : m2.card ≤ K := by
        have : m2.card = 3 := by simp [m2]
        omega
      have hsum12 : m1.sum = m2.sum := by
        simp [m1, m2, quadProd]
        ring
      have hφsum := (hφiso m1 m2 hm1V hm2V hm1card hm2card).mp hsum12
      have hφsum' : a_int i k + a_int j l =
          a_int j k + a_int i l + φ (quadProd w v (i, j, k, l)) := by
        have h := hφsum
        simp [m1, m2, Multiset.sum_cons] at h
        dsimp [a_int]
        omega
      omega
    let permMs : Equiv.Perm (Fin n) → Multiset ℝ := fun π =>
      (Finset.univ : Finset (Fin n)).val.map fun i => w i * v (π i)
    have hpermMs_mem : ∀ π, ∀ z ∈ permMs π, z ∈ V_base := by
      intro π z hz
      rcases Multiset.mem_map.mp hz with ⟨i, _, rfl⟩
      exact hV_base_prod i (π i)
    have hpermMs_card : ∀ π, (permMs π).card ≤ K := by
      intro π
      have hcard : (permMs π).card = n := by
        dsimp [permMs]
        simp
      omega
    have hpermMs_sum : ∀ π, (permMs π).sum = permSum w v π := by
      intro π
      dsimp [permMs, permSum]
    have hperm_map : ∀ π : Equiv.Perm (Fin n),
        ((permMs π).map φ).sum = ∑ i : Fin n, a_int i (π i) := by
      intro π
      dsimp [permMs, a_int]
      rw [Multiset.map_map]
      change (Finset.univ.val.map (fun i => φ (w i * v (π i)))).sum =
        ∑ i : Fin n, φ (w i * v (π i))
      rfl
    have hperm_int : ∀ π : Equiv.Perm (Fin n),
        permSum w v π = x ↔ (∑ i : Fin n, a_int i (π i)) = x_int := by
      intro π
      let mx : Multiset ℝ := Multiset.cons x 0
      have hmxV : ∀ z ∈ mx, z ∈ V_base := by
        intro z hz
        simp [mx] at hz
        rw [hz]
        exact hV_base_x
      have hmxcard : mx.card ≤ K := by
        have : mx.card = 1 := by simp [mx]
        omega
      have hmxsum : mx.sum = x := by simp [mx]
      have hmxmap : (mx.map φ).sum = x_int := by simp [mx, x_int]
      have hcore := hφiso (permMs π) mx (hpermMs_mem π) hmxV (hpermMs_card π) hmxcard
      rw [hpermMs_sum π, hmxsum, hperm_map π, hmxmap] at hcore
      exact hcore
    have hperm_mod : ∀ π : Equiv.Perm (Fin n),
        permSum w v π = x ↔
          ((∑ i : Fin n, a_int i (π i) : ℤ) : ZMod p) = (x_int : ZMod p) := by
      intro π
      rw [hperm_int π]
      constructor
      · intro h; rw [h]
      · intro hmod
        let S : ℤ := ∑ i : Fin n, a_int i (π i)
        change (S : ZMod p) = (x_int : ZMod p) at hmod
        have hS_abs : |S| ≤ (K : ℤ) * (maxAbs : ℤ) := by
          have hterm : ∀ a ∈ (permMs π).map φ, |a| ≤ (maxAbs : ℤ) := by
            intro a ha
            rcases Multiset.mem_map.mp ha with ⟨z, hz, rfl⟩
            exact hφ_abs_le z (hpermMs_mem π z hz)
          have hle := multiset_sum_abs_le_card_mul ((permMs π).map φ) (maxAbs : ℤ) hterm
          have hsum_eq : ((permMs π).map φ).sum = S := by
            dsimp [S]; exact hperm_map π
          rw [hsum_eq] at hle
          have hcard_le : ((permMs π).map φ).card ≤ K := by
            rw [Multiset.card_map]; exact hpermMs_card π
          have hcardZ : (((permMs π).map φ).card : ℤ) ≤ (K : ℤ) := by exact_mod_cast hcard_le
          have hmul := mul_le_mul_of_nonneg_right hcardZ hmaxAbs0
          calc
            |S| ≤ (((permMs π).map φ).card : ℤ) * (maxAbs : ℤ) := hle
            _ ≤ (K : ℤ) * (maxAbs : ℤ) := hmul
        have hx_abs : |x_int| ≤ (maxAbs : ℤ) := by
          dsimp [x_int]; exact hφ_abs_le x hV_base_x
        have hMle_KM : (maxAbs : ℤ) ≤ (K : ℤ) * (maxAbs : ℤ) := by
          calc
            (maxAbs : ℤ) = 1 * (maxAbs : ℤ) := by ring
            _ ≤ (K : ℤ) * (maxAbs : ℤ) := by
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast (show 1 ≤ K by omega)) hmaxAbs0
        have hxS_abs : |x_int - S| ≤ 2 * (K : ℤ) * (maxAbs : ℤ) := by
          have htri : |x_int - S| ≤ |x_int| + |S| := by
            calc
              |x_int - S| = |x_int + (-S)| := by rw [sub_eq_add_neg]
              _ ≤ |x_int| + |-S| := abs_add_le _ _
              _ = |x_int| + |S| := by rw [abs_neg]
          linarith
        have hp_gt_2KZ : 2 * (K : ℤ) * (maxAbs : ℤ) < (p : ℤ) := by
          exact_mod_cast hp_gt_2K'
        have hpZpos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
        have hdvd : (p : ℤ) ∣ x_int - S :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub S x_int p).mp hmod
        have hzero : x_int - S = 0 :=
          int_eq_zero_of_abs_lt_of_dvd hpZpos hdvd (by linarith)
        change S = x_int
        omega
    let Sfun : ZMod p → ℝ := fun t =>
      ∑ q : Fin n × Fin n × Fin n × Fin n,
        (distZ (((t.val : ℝ) / (p : ℝ)) * (φ (quadProd w v q) : ℝ))) ^ 2
    have hSfun_nonneg : ∀ t, 0 ≤ Sfun t := by
      intro t
      dsimp [Sfun]
      apply Finset.sum_nonneg
      intro q _
      exact sq_nonneg _
    have hcardQ4_nat : Fintype.card (Fin n × Fin n × Fin n × Fin n) = n ^ 4 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring
    have hcardQ4R : (Fintype.card (Fin n × Fin n × Fin n × Fin n) : ℝ) =
        (n : ℝ) ^ 4 := by
      rw [hcardQ4_nat]
      push_cast
      ring
    have hSfun_le : ∀ t, Sfun t ≤ (n : ℝ) ^ 4 / 4 := by
      intro t
      dsimp [Sfun]
      calc
        (∑ q : Fin n × Fin n × Fin n × Fin n,
            (distZ (((t.val : ℝ) / (p : ℝ)) * (φ (quadProd w v q) : ℝ))) ^ 2)
            ≤ ∑ q : Fin n × Fin n × Fin n × Fin n, (1 / 4 : ℝ) := by
              apply Finset.sum_le_sum
              intro q _
              have hd := distZ_le_half (((t.val : ℝ) / (p : ℝ)) *
                (φ (quadProd w v q) : ℝ))
              have hd0 := distZ_nonneg (((t.val : ℝ) / (p : ℝ)) *
                (φ (quadProd w v q) : ℝ))
              have hsq := pow_le_pow_left₀ hd0 hd 2
              calc
                (distZ (((t.val : ℝ) / (p : ℝ)) *
                    (φ (quadProd w v q) : ℝ))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := hsq
                _ = 1 / 4 := by norm_num
        _ = (n : ℝ) ^ 4 / 4 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardQ4R]
              ring
    have hFourier_hbound : ∀ t : ZMod p,
        ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
          ∑ π : Equiv.Perm (Fin n),
            Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℝ) / (p : ℝ)) *
              (((∑ i : Fin n, a_int i (π i) : ℤ) : ℂ)))‖ ≤
        Real.exp (-(roosConst / (n : ℝ) ^ 3) * Sfun t) := by
      intro t
      let aMat : Fin n → Fin n → ℝ := fun i j => (a_int i j : ℝ)
      have hcor := cor_roos_array hn2 aMat ((t.val : ℝ) / (p : ℝ))
      have hLHS_eq :
          ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
            ∑ π : Equiv.Perm (Fin n),
              Complex.exp (2 * Real.pi * Complex.I * (((t.val : ℝ) / (p : ℝ)) : ℂ) *
                ((∑ i : Fin n, aMat i (π i) : ℝ) : ℂ))‖ =
          ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
            ∑ π : Equiv.Perm (Fin n),
              Complex.exp (2 * Real.pi * Complex.I * (((t.val : ℝ) / (p : ℝ)) : ℂ) *
                (((∑ i : Fin n, a_int i (π i) : ℤ) : ℂ)))‖ := by
        have hsum_exp :
            (∑ π : Equiv.Perm (Fin n),
              Complex.exp (2 * Real.pi * Complex.I * (((t.val : ℝ) / (p : ℝ)) : ℂ) *
                ((∑ i : Fin n, aMat i (π i) : ℝ) : ℂ))) =
            (∑ π : Equiv.Perm (Fin n),
              Complex.exp (2 * Real.pi * Complex.I * (((t.val : ℝ) / (p : ℝ)) : ℂ) *
                (((∑ i : Fin n, a_int i (π i) : ℤ) : ℂ)))) := by
          apply Finset.sum_congr rfl
          intro π _
          apply congrArg Complex.exp
          congr 1
          have hcast : ((∑ i : Fin n, aMat i (π i) : ℝ) : ℂ) =
              (((∑ i : Fin n, a_int i (π i) : ℤ) : ℂ)) := by
            dsimp [aMat]
            push_cast
            rfl
          rw [hcast]
        rw [hsum_exp]
      have hRHS_eq :
          Real.exp (-(roosConst / (n : ℝ) ^ 3) *
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (distZ (((t.val : ℝ) / (p : ℝ)) *
                (aMat i k - aMat j k - aMat i l + aMat j l))) ^ 2)) =
          Real.exp (-(roosConst / (n : ℝ) ^ 3) * Sfun t) := by
        congr 1
        dsimp [Sfun]
        apply congrArg (fun x : ℝ => -(roosConst / (n : ℝ) ^ 3) * x)
        rw [sum_quad_type (fun q : Fin n × Fin n × Fin n × Fin n =>
          (distZ (((t.val : ℝ) / (p : ℝ)) * (φ (quadProd w v q) : ℝ))) ^ 2)]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        have hdiff : aMat i k - aMat j k - aMat i l + aMat j l =
            (φ (quadProd w v (i, j, k, l)) : ℝ) := by
          dsimp [aMat]
          exact_mod_cast hquad_int i j k l
        rw [hdiff]
      calc
        ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
          ∑ π : Equiv.Perm (Fin n),
            Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℝ) / (p : ℝ)) *
              (((∑ i : Fin n, a_int i (π i) : ℤ) : ℂ)))‖
            = ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
                ∑ π : Equiv.Perm (Fin n),
                  Complex.exp (2 * Real.pi * Complex.I * (((t.val : ℝ) / (p : ℝ)) : ℂ) *
                    ((∑ i : Fin n, aMat i (π i) : ℝ) : ℂ))‖ := hLHS_eq.symm
        _ ≤ Real.exp (-(roosConst / (n : ℝ) ^ 3) *
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (distZ (((t.val : ℝ) / (p : ℝ)) *
                (aMat i k - aMat j k - aMat i l + aMat j l))) ^ 2)) := by
              simpa [distZ] using hcor
        _ = Real.exp (-(roosConst / (n : ℝ) ^ 3) * Sfun t) := hRHS_eq
    have hFourier := permAtomProb_le_of_fourier w v x a_int x_int hp_pos hperm_mod Sfun hFourier_hbound
    have hWpos : 0 < roosW := roosW_pos
    have hWge4 : 4 ≤ roosW := roosW_ge4
    let level : ℕ → Finset (ZMod p) := fun m =>
      Finset.univ.filter fun t =>
        roosW * ((m : ℝ) - 1) * (n : ℝ) ^ 3 ≤ Sfun t ∧
          Sfun t ≤ roosW * (m : ℝ) * (n : ℝ) ^ 3
    have hn3pos : 0 < (n : ℝ) ^ 3 := by positivity
    have hlevel_cover : ∀ t : ZMod p,
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ n + 1 ∧ t ∈ level m := by
      intro t
      let xS : ℝ := Sfun t / (roosW * (n : ℝ) ^ 3)
      have hxS_nonneg : 0 ≤ xS := by
        dsimp [xS]
        exact div_nonneg (hSfun_nonneg t) (by positivity)
      have hxS_le : xS ≤ (n : ℝ) := by
        dsimp [xS]
        calc
          Sfun t / (roosW * (n : ℝ) ^ 3) ≤ ((n : ℝ) ^ 4 / 4) / (roosW * (n : ℝ) ^ 3) := by
            exact div_le_div_of_nonneg_right (hSfun_le t) (by positivity)
          _ = (n : ℝ) / (4 * roosW) := by
            field_simp [ne_of_gt hnRpos, ne_of_gt hWpos]
          _ ≤ (n : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [hnRpos, hWge4]
      let m : ℕ := Nat.floor xS + 1
      have hm_ge1 : 1 ≤ m := by dsimp [m]; omega
      have hfloor_le_x : (Nat.floor xS : ℝ) ≤ xS := Nat.floor_le hxS_nonneg
      have hm_le : m ≤ n + 1 := by
        have hfloor_le_n : Nat.floor xS ≤ n := by
          have hR : (Nat.floor xS : ℝ) ≤ (n : ℝ) := hfloor_le_x.trans hxS_le
          exact_mod_cast hR
        dsimp [m]
        omega
      have hm1_eq : ((m : ℝ) - 1) = (Nat.floor xS : ℝ) := by
        dsimp [m]
        push_cast
        ring
      have hxS_mul : xS * (roosW * (n : ℝ) ^ 3) = Sfun t := by
        dsimp [xS]
        field_simp [ne_of_gt hn3pos, ne_of_gt hWpos]
      have hlower : roosW * ((m : ℝ) - 1) * (n : ℝ) ^ 3 ≤ Sfun t := by
        rw [hm1_eq]
        have hmul := mul_le_mul_of_nonneg_right hfloor_le_x
          (show 0 ≤ roosW * (n : ℝ) ^ 3 by positivity)
        nlinarith [hmul, hxS_mul]
      have hup_lt : xS < (m : ℝ) := by
        have h := Nat.lt_succ_floor xS
        dsimp [m]
        have hh : xS < ((Nat.floor xS).succ : ℝ) := h
        simpa [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using hh
      have hupper : Sfun t ≤ roosW * (m : ℝ) * (n : ℝ) ^ 3 := by
        have hlt : Sfun t < roosW * (m : ℝ) * (n : ℝ) ^ 3 := by
          have hmul := mul_lt_mul_of_pos_right hup_lt
            (show 0 < roosW * (n : ℝ) ^ 3 by positivity)
          nlinarith [hmul, hxS_mul]
        linarith
      refine ⟨m, hm_ge1, hm_le, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlower, hupper⟩
    have hρp_pos : 0 < ρ * (p : ℝ) := mul_pos hρ_pos hpRpos
    have hlevel_bound : ρ * (p : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 (n + 1),
          (level m).card * Real.exp (-2 * ((m : ℝ) - 1)) := by
      have hFourier_p : ρ * (p : ℝ) ≤
          ∑ t : ZMod p, Real.exp (-(roosConst / (n : ℝ) ^ 3) * Sfun t) := by
        have h := mul_le_mul_of_nonneg_right hFourier hpRpos.le
        have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpRpos
        calc
          ρ * (p : ℝ) = permAtomProb w v x * (p : ℝ) := rfl
          _ ≤ ((p : ℝ)⁻¹ *
                ∑ t : ZMod p, Real.exp (-(roosConst / (n : ℝ) ^ 3) * Sfun t)) * (p : ℝ) := h
          _ = ∑ t : ZMod p, Real.exp (-(roosConst / (n : ℝ) ^ 3) * Sfun t) := by
            field_simp [hpne]
      have hpt : ∀ t : ZMod p,
          Real.exp (-(roosConst / (n : ℝ) ^ 3) * Sfun t) ≤
            ∑ m ∈ Finset.Icc 1 (n + 1),
              if t ∈ level m then Real.exp (-2 * ((m : ℝ) - 1)) else 0 := by
        intro t
        obtain ⟨m, hm1, hmn, hmt⟩ := hlevel_cover t
        have hmemIcc : m ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨hm1, hmn⟩
        have hlev_lower : roosW * ((m : ℝ) - 1) * (n : ℝ) ^ 3 ≤ Sfun t :=
          (Finset.mem_filter.mp hmt).2.1
        have hterm_le : Real.exp (-(roosConst / (n : ℝ) ^ 3) * Sfun t) ≤
            Real.exp (-2 * ((m : ℝ) - 1)) := by
          apply Real.exp_le_exp.mpr
          have hcpos := roosConst_pos
          have h2 : 2 * ((m : ℝ) - 1) ≤ (roosConst / (n : ℝ) ^ 3) * Sfun t := by
            have hmul := mul_le_mul_of_nonneg_left hlev_lower (div_pos hcpos hn3pos).le
            have hsimp : (roosConst / (n : ℝ) ^ 3) * (roosW * ((m : ℝ) - 1) * (n : ℝ) ^ 3) =
                2 * ((m : ℝ) - 1) := by
              dsimp [roosW]
              field_simp [hcpos.ne', hn3pos.ne']
            rwa [hsimp] at hmul
          linarith
        have hnonneg : ∀ m' ∈ Finset.Icc 1 (n + 1),
            0 ≤ (if t ∈ level m' then Real.exp (-2 * ((m' : ℝ) - 1)) else 0) := by
          intro m' _
          split_ifs <;> positivity
        have hsingle := Finset.single_le_sum hnonneg hmemIcc
        have hterm_eq : (if t ∈ level m then Real.exp (-2 * ((m : ℝ) - 1)) else 0) =
            Real.exp (-2 * ((m : ℝ) - 1)) := by rw [if_pos hmt]
        rw [hterm_eq] at hsingle
        linarith
      calc
        ρ * (p : ℝ) ≤ ∑ t : ZMod p,
            Real.exp (-(roosConst / (n : ℝ) ^ 3) * Sfun t) := hFourier_p
        _ ≤ ∑ t : ZMod p, ∑ m ∈ Finset.Icc 1 (n + 1),
              if t ∈ level m then Real.exp (-2 * ((m : ℝ) - 1)) else 0 :=
            Finset.sum_le_sum (fun t _ => hpt t)
        _ = ∑ m ∈ Finset.Icc 1 (n + 1),
              (level m).card * Real.exp (-2 * ((m : ℝ) - 1)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro m _
            rw [← Finset.sum_filter]
            have hfilter : (Finset.univ.filter fun t : ZMod p => t ∈ level m) = level m := by
              ext t
              simp
            rw [hfilter, Finset.sum_const, nsmul_eq_mul]
    have hm_exists : ∃ m ∈ Finset.Icc 1 (n + 1),
        ρ * (p : ℝ) ≤ (level m).card * Real.exp (-(m : ℝ) + 2) := by
      by_contra h
      have hterm_le : ∀ m ∈ Finset.Icc 1 (n + 1),
          (level m).card * Real.exp (-2 * ((m : ℝ) - 1)) <
            (ρ * (p : ℝ)) * Real.exp (-(m : ℝ)) := by
        intro m hm
        have hnot : ¬ (ρ * (p : ℝ) ≤ (level m).card * Real.exp (-(m : ℝ) + 2)) := by
          intro hle
          exact h ⟨m, hm, hle⟩
        have hlt : (level m).card * Real.exp (-(m : ℝ) + 2) < ρ * (p : ℝ) :=
          lt_of_not_ge hnot
        have heq : (level m).card * Real.exp (-2 * ((m : ℝ) - 1)) =
            ((level m).card * Real.exp (-(m : ℝ) + 2)) * Real.exp (-(m : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
        rw [heq]
        exact mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
      have hsum_lt : (∑ m ∈ Finset.Icc 1 (n + 1),
            (level m).card * Real.exp (-2 * ((m : ℝ) - 1))) < ρ * (p : ℝ) := by
        have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 (n + 1) :=
          Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hsum_lt1 : (∑ m ∈ Finset.Icc 1 (n + 1),
            (level m).card * Real.exp (-2 * ((m : ℝ) - 1))) <
            ∑ m ∈ Finset.Icc 1 (n + 1),
              (ρ * (p : ℝ)) * Real.exp (-(m : ℝ)) := by
          apply Finset.sum_lt_sum
          · intro m hm
            exact (hterm_le m hm).le
          · exact ⟨1, hmem1, hterm_le 1 hmem1⟩
        have hsum_rhs : (∑ m ∈ Finset.Icc 1 (n + 1),
              (ρ * (p : ℝ)) * Real.exp (-(m : ℝ))) =
            (ρ * (p : ℝ)) * ∑ m ∈ Finset.Icc 1 (n + 1), Real.exp (-(m : ℝ)) := by
          rw [Finset.mul_sum]
        have hsum_exp_lt := sum_exp_neg_Icc_lt_one (n + 1)
        have hlt_rho : (ρ * (p : ℝ)) *
              (∑ m ∈ Finset.Icc 1 (n + 1), Real.exp (-(m : ℝ))) < ρ * (p : ℝ) := by
          have h := mul_lt_mul_of_pos_left hsum_exp_lt hρp_pos
          simpa using h
        linarith
      linarith
    obtain ⟨m, hmIcc, hweight⟩ := hm_exists
    have hm_ge1 : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
    have hm_le_n1 : m ≤ n + 1 := (Finset.mem_Icc.mp hmIcc).2
    have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    have hmRpos : (0 : ℝ) < (m : ℝ) := by linarith
    let Lm : Finset (ZMod p) := level m
    have hLm_card_pos : 0 < Lm.card := by
      by_contra hcard
      have hzero : Lm.card = 0 := by omega
      have hw := hweight
      rw [hzero] at hw
      simp at hw
      linarith [hρp_pos]
    have hLm_card_le_p : (Lm.card : ℝ) ≤ (p : ℝ) := by
      have hle : Lm.card ≤ (Finset.univ : Finset (ZMod p)).card :=
        Finset.card_le_card (Finset.subset_univ Lm)
      rw [Finset.card_univ, ZMod.card] at hle
      exact_mod_cast hle
    have hρ_le_exp : ρ ≤ Real.exp (-(m : ℝ) + 2) := by
      have hmul : (Lm.card : ℝ) * Real.exp (-(m : ℝ) + 2) ≤
          (p : ℝ) * Real.exp (-(m : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hLm_card_le_p (Real.exp_pos _).le
      have hle := hweight.trans hmul
      rw [mul_comm ((p : ℝ)) (Real.exp (-(m : ℝ) + 2))] at hle
      exact (mul_le_mul_iff_of_pos_right hpRpos).mp hle
    have hm_log_le : (m : ℝ) ≤ (5 / 2 : ℝ) * Real.log (n : ℝ) + 2 := by
      have hlog_le_log : Real.log ρ ≤ Real.log (Real.exp (-(m : ℝ) + 2)) :=
        Real.log_le_log hρ_pos hρ_le_exp
      have hlog_ge : Real.log ((n : ℝ) ^ (-(5 : ℝ) / 2)) ≤ Real.log ρ := by
        apply Real.log_le_log (Real.rpow_pos_of_pos hnRpos _)
        exact hρ_ge
      have hlogn_neg : Real.log ((n : ℝ) ^ (-(5 : ℝ) / 2)) =
          -(5 / 2 : ℝ) * Real.log (n : ℝ) := by
        rw [Real.log_rpow hnRpos]
        ring
      rw [Real.log_exp] at hlog_le_log
      linarith
    have hlog_n_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have hroot_nonneg : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_nonneg hnRpos.le _
      have h1 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.log_le_self hroot_nonneg
      have h2 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 4)) =
          (1 / 4 : ℝ) * Real.log (n : ℝ) := by
        rw [Real.log_rpow hnRpos]
      linarith
    have hroot_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hm_nquarter : (m : ℝ) ≤ 12 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      nlinarith [hm_log_le, hlog_n_le, hroot_ge1]
    have hK160pos : 0 < roosK160 := roosK160_pos
    have hK160ge : 160 ≤ roosK160 := roosK160_ge160
    have hK640pos : 0 < roosK640 := roosK640_pos
    have hK15360pos : 0 < roosK15360 := roosK15360_pos
    let k : ℕ := Nat.floor (Real.sqrt ((n' : ℝ) / (roosK160 * (m : ℝ))))
    have hx_ge4 : 4 ≤ (n' : ℝ) / (roosK160 * (m : ℝ)) := by
      have hdenpos : 0 < roosK160 * (m : ℝ) := by positivity
      have hroot_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hnRpos _
      have hεroot : (ε / 2) * (roosK15360 / ε) ≤ (ε / 2) * (n : ℝ) ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hpow1 (by positivity)
      have hεroot' : (ε / 2) * (roosK15360 / ε) = 48 * roosK160 := by
        dsimp [roosK15360]
        field_simp [ne_of_gt hε0]
        ring
      have h7680 : 48 * roosK160 * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n' : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hεroot hroot_pos.le
        rw [hεroot'] at hmul
        have hleft : (ε / 2) * (n : ℝ) ^ ((3 : ℝ) / 4) *
            (n : ℝ) ^ ((1 : ℝ) / 4) = (ε / 2) * (n : ℝ) := by
          have hrootmul : (n : ℝ) ^ ((3 : ℝ) / 4) *
              (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) := by
            rw [← Real.rpow_add hnRpos]
            norm_num
          rw [mul_assoc, hrootmul]
        rw [hleft] at hmul
        exact hmul.trans hn'_ge
      have h640 : 4 * roosK160 * (m : ℝ) ≤ 48 * roosK160 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        have h := mul_le_mul_of_nonneg_left hm_nquarter (by positivity : (0 : ℝ) ≤ 4 * roosK160)
        have h' : 4 * roosK160 * (12 * (n : ℝ) ^ ((1 : ℝ) / 4)) =
            48 * roosK160 * (n : ℝ) ^ ((1 : ℝ) / 4) := by ring
        linarith
      rw [le_div_iff₀ hdenpos]
      have h4 : 4 * (roosK160 * (m : ℝ)) = 4 * roosK160 * (m : ℝ) := by ring
      rw [h4]
      exact h640.trans h7680
    have hsqrt_ge2 : 2 ≤ Real.sqrt ((n' : ℝ) / (roosK160 * (m : ℝ))) := by
      have hsq : (Real.sqrt ((n' : ℝ) / (roosK160 * (m : ℝ)))) ^ 2 =
          (n' : ℝ) / (roosK160 * (m : ℝ)) := Real.sq_sqrt (by positivity)
      have hnn := Real.sqrt_nonneg ((n' : ℝ) / (roosK160 * (m : ℝ)))
      have h4 : (2 : ℝ) ^ 2 ≤ (Real.sqrt ((n' : ℝ) / (roosK160 * (m : ℝ)))) ^ 2 := by
        rw [hsq]
        norm_num
        exact hx_ge4
      exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) hnn).mp h4
    have hk_ge2 : 2 ≤ k := by
      dsimp [k]
      exact Nat.le_floor hsqrt_ge2
    have hk_floor_lt : Real.sqrt ((n' : ℝ) / (roosK160 * (m : ℝ))) < (k : ℝ) + 1 := by
      have h := Nat.lt_succ_floor (Real.sqrt ((n' : ℝ) / (roosK160 * (m : ℝ))))
      dsimp [k]
      have h' : Real.sqrt ((n' : ℝ) / (roosK160 * (m : ℝ))) <
          ((Nat.floor (Real.sqrt ((n' : ℝ) / (roosK160 * (m : ℝ)))) : ℕ) : ℝ) + 1 := by
        have hh : Real.sqrt ((n' : ℝ) / (roosK160 * (m : ℝ))) <
            ((Nat.floor (Real.sqrt ((n' : ℝ) / (roosK160 * (m : ℝ))))).succ : ℝ) := h
        simpa [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using hh
      exact h'
    have hk_sqrt_lower : Real.sqrt ((n' : ℝ) / (roosK160 * (m : ℝ))) / 2 ≤ (k : ℝ) := by
      linarith
    have hk_le_n : k ≤ n := by
      have hden_ge1 : 1 ≤ roosK160 * (m : ℝ) := by nlinarith [hmR1, hK160ge]
      have hx_le_n' : (n' : ℝ) / (roosK160 * (m : ℝ)) ≤ (n' : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        exact le_mul_of_one_le_right hn'Rpos.le hden_ge1
      have hx_le_n : (n' : ℝ) / (roosK160 * (m : ℝ)) ≤ (n : ℝ) := by linarith
      have hsqrt_le_sqrtn : Real.sqrt ((n' : ℝ) / (roosK160 * (m : ℝ))) ≤ Real.sqrt (n : ℝ) := by
        apply Real.sqrt_le_sqrt
        linarith
      have hsqrtn_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have hsq_le : (Real.sqrt (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
          rw [Real.sq_sqrt hnRpos.le]
          nlinarith [hnR2]
        have hnn := Real.sqrt_nonneg (n : ℝ)
        exact (sq_le_sq₀ hnn hnRpos.le).mp hsq_le
      have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt ((n' : ℝ) / (roosK160 * (m : ℝ))) := by
        dsimp [k]
        exact Nat.floor_le (Real.sqrt_nonneg _)
      have hkR : (k : ℝ) ≤ (n : ℝ) := hk_le_sqrt.trans (hsqrt_le_sqrtn.trans hsqrtn_le_n)
      exact_mod_cast hkR
    have hk_le_K : k ≤ K := by omega
    have hk_sq_le_x : (k : ℝ) ^ 2 ≤ (n' : ℝ) / (roosK160 * (m : ℝ)) := by
      have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt ((n' : ℝ) / (roosK160 * (m : ℝ))) := by
        dsimp [k]
        exact Nat.floor_le (Real.sqrt_nonneg _)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have hsq := pow_le_pow_left₀ hk0 hk_le_sqrt 2
      rwa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n' : ℝ) / (roosK160 * (m : ℝ)))] at hsq
    let Tval : ℝ := roosW * (m : ℝ) * (Lm.card : ℝ) / (n' : ℝ)
    let Zval : ℝ → ℝ := fun y =>
      ∑ t ∈ Lm, (distZ (((t.val : ℝ) / (p : ℝ)) * (φ y : ℝ))) ^ 2
    let Xq : Fin n × Fin n × Fin n × Fin n → ℝ := fun q => Zval (quadProd w v q)
    have hZval_nonneg : ∀ y, 0 ≤ Zval y := by
      intro y
      dsimp [Zval]
      apply Finset.sum_nonneg
      intro t _
      exact sq_nonneg _
    have hXq_nonneg : ∀ q, 0 ≤ Xq q := fun q => hZval_nonneg _
    have hTval_pos : 0 < Tval := by
      have hcardRpos : (0 : ℝ) < (Lm.card : ℝ) := by exact_mod_cast hLm_card_pos
      dsimp [Tval]
      exact div_pos (mul_pos (mul_pos hWpos hmRpos) hcardRpos) hn'Rpos
    have hsum_Xq : (∑ q : Fin n × Fin n × Fin n × Fin n, Xq q) ≤
        roosW * (m : ℝ) * (n : ℝ) ^ 3 * (Lm.card : ℝ) := by
      have hswap : (∑ q : Fin n × Fin n × Fin n × Fin n, Xq q) =
          ∑ t ∈ Lm, Sfun t := by
        dsimp [Xq, Zval, Sfun]
        rw [Finset.sum_comm]
      rw [hswap]
      calc
        (∑ t ∈ Lm, Sfun t) ≤ ∑ t ∈ Lm, roosW * (m : ℝ) * (n : ℝ) ^ 3 := by
          apply Finset.sum_le_sum
          intro t ht
          exact (Finset.mem_filter.mp ht).2.2
        _ = roosW * (m : ℝ) * (n : ℝ) ^ 3 * (Lm.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
    let B' : Finset (Fin n × Fin n × Fin n × Fin n) :=
      Finset.univ.filter fun q => Xq q ≤ Tval
    let Bad : Finset (Fin n × Fin n × Fin n × Fin n) :=
      Finset.univ.filter fun q => Tval < Xq q
    have hBad_bound : (Bad.card : ℝ) ≤ (n' : ℝ) * (n : ℝ) ^ 3 := by
      have hBad_sum : (Bad.card : ℝ) * Tval ≤
          ∑ q : Fin n × Fin n × Fin n × Fin n, Xq q := by
        have h1 : (Bad.card : ℝ) * Tval = ∑ q ∈ Bad, Tval := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [h1]
        calc
          (∑ q ∈ Bad, Tval) ≤ ∑ q ∈ Bad, Xq q := by
            apply Finset.sum_le_sum
            intro q hq
            exact le_of_lt (Finset.mem_filter.mp hq).2
          _ ≤ ∑ q : Fin n × Fin n × Fin n × Fin n, Xq q := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bad)
            intro q _ _
            exact hXq_nonneg q
      have hBad_le := hBad_sum.trans hsum_Xq
      have hTval_eq : Tval = roosW * (m : ℝ) * (Lm.card : ℝ) / (n' : ℝ) := rfl
      have hcardRpos : (0 : ℝ) < (Lm.card : ℝ) := by exact_mod_cast hLm_card_pos
      have hfactor_pos : 0 < roosW * (m : ℝ) * (Lm.card : ℝ) :=
        mul_pos (mul_pos hWpos hmRpos) hcardRpos
      have h1 : (Bad.card : ℝ) * (roosW * (m : ℝ) * (Lm.card : ℝ)) ≤
          (roosW * (m : ℝ) * (n : ℝ) ^ 3 * (Lm.card : ℝ)) * (n' : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hBad_le hn'Rpos.le
        have hleft : ((Bad.card : ℝ) * Tval) * (n' : ℝ) =
            (Bad.card : ℝ) * (roosW * (m : ℝ) * (Lm.card : ℝ)) := by
          rw [hTval_eq]
          field_simp [ne_of_gt hn'Rpos]
        rw [hleft] at h
        exact h
      have hleft_eq : (Bad.card : ℝ) * (roosW * (m : ℝ) * (Lm.card : ℝ)) =
          (roosW * (m : ℝ) * (Lm.card : ℝ)) * (Bad.card : ℝ) := by ring
      have hright_eq : (roosW * (m : ℝ) * (n : ℝ) ^ 3 * (Lm.card : ℝ)) * (n' : ℝ) =
          (roosW * (m : ℝ) * (Lm.card : ℝ)) * ((n' : ℝ) * (n : ℝ) ^ 3) := by ring
      rw [hleft_eq, hright_eq] at h1
      exact le_of_mul_le_mul_left h1 hfactor_pos
    have hB'_lower : (1 - ε) * (n : ℝ) ^ 4 ≤ (B'.card : ℝ) := by
      have hpartition : B'.card + Bad.card =
          Fintype.card (Fin n × Fin n × Fin n × Fin n) := by
        have hBad_eq : Bad = Finset.univ.filter fun q =>
            ¬ (Xq q ≤ Tval) := by
          ext q
          simp [Bad, not_le]
        rw [hBad_eq]
        have htemp := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)))
          (p := fun q => Xq q ≤ Tval)
        dsimp [B']
        exact htemp
      have hneq : (n : ℝ) ≠ 0 := ne_of_gt hnRpos
      have hn'_ratio : (n' : ℝ) / (n : ℝ) ≤ ε := by
        rw [div_le_iff₀ hnRpos]
        linarith [hn'_le_epsn]
      have hmul_le : (1 - ε) * (n : ℝ) ^ 4 ≤
          (1 - (n' : ℝ) / (n : ℝ)) * (n : ℝ) ^ 4 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      have hmid : (1 - (n' : ℝ) / (n : ℝ)) * (n : ℝ) ^ 4 =
          (n : ℝ) ^ 4 - (n' : ℝ) * (n : ℝ) ^ 3 := by
        field_simp [hneq]
      have hB_eq : (B'.card : ℝ) = (n : ℝ) ^ 4 - (Bad.card : ℝ) := by
        have hpartR : (B'.card : ℝ) + (Bad.card : ℝ) = (n : ℝ) ^ 4 := by
          have hR : ((B'.card + Bad.card : ℕ) : ℝ) = (n : ℝ) ^ 4 := by
            rw [hpartition, hcardQ4R]
          push_cast at hR
          exact hR
        linarith
      calc
        (1 - ε) * (n : ℝ) ^ 4 ≤ (1 - (n' : ℝ) / (n : ℝ)) * (n : ℝ) ^ 4 := hmul_le
        _ = (n : ℝ) ^ 4 - (n' : ℝ) * (n : ℝ) ^ 3 := hmid
        _ ≤ (B'.card : ℝ) := by
          rw [hB_eq]
          linarith [hBad_bound]
    let X_R : Finset ℝ := insert 0 (B'.image (quadProd w v))
    have hX_R_zero : (0 : ℝ) ∈ X_R := Finset.mem_insert_self 0 _
    have hX_R_subset_V : X_R ⊆ V_base := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hV_base_zero
      · rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
        exact hV_base_quad q
    have hX_R_card_pos : 0 < X_R.card := Finset.card_pos.mpr ⟨0, hX_R_zero⟩
    have hX_R_Zval_le : ∀ y ∈ X_R, Zval y ≤ Tval := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · have hzero : Zval (0 : ℝ) = 0 := by
          dsimp [Zval]
          apply Finset.sum_eq_zero
          intro t _
          rw [hφ0]
          simp [distZ]
        linarith [hTval_pos]
      · rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
        exact (Finset.mem_filter.mp hq).2
    let dualSet : Finset (ZMod p) :=
      Finset.univ.filter fun a =>
        (∑ t ∈ Lm, (distZ (((a * t).val : ℝ) / (p : ℝ))) ^ 2) ≤
          (Lm.card : ℝ) / 40
    have hdual_card : (dualSet.card : ℝ) ≤ 4 * (p : ℝ) / (Lm.card : ℝ) := by
      have h := dual_card_le p hp_pos Lm hLm_card_pos
      simpa [dualSet] using h
    let rep : (y : ℝ) → y ∈ iterSumset k X_R → Multiset ℝ :=
      fun y hy => Classical.choose (iterSumset_exists_multiset k X_R y hy)
    have hrep : ∀ (y : ℝ) (hy : y ∈ iterSumset k X_R),
        (∀ x ∈ rep y hy, x ∈ X_R) ∧ (rep y hy).card = k ∧ (rep y hy).sum = y :=
      fun y hy => Classical.choose_spec (iterSumset_exists_multiset k X_R y hy)
    let fMap : ℝ → ZMod p := fun y =>
      if hy : y ∈ iterSumset k X_R then
        ((rep y hy).map fun x => (φ x : ZMod p)).sum
      else 0
    have hfMap_eq : ∀ (y : ℝ) (hy : y ∈ iterSumset k X_R),
        fMap y = ((rep y hy).map fun x => (φ x : ZMod p)).sum := by
      intro y hy
      dsimp [fMap]
      rw [dif_pos hy]
    have hSmod : ∀ (s : Multiset ℝ),
        (((s.map φ).sum : ℤ) : ZMod p) =
          (s.map fun x => (φ x : ZMod p)).sum := by
      intro s
      have hcast := int_cast_multiset_sum_zmod (N := p) (s.map φ)
      have hmap : ((s.map φ).map (fun z : ℤ => (z : ZMod p))) =
          s.map (fun x => (φ x : ZMod p)) := by
        rw [Multiset.map_map]
        rfl
      rw [hcast, hmap]
    have hSabs : ∀ (s : Multiset ℝ), (∀ x ∈ s, x ∈ X_R) → s.card = k →
        |(s.map φ).sum| ≤ (k : ℤ) * (maxAbs : ℤ) := by
      intro s hsX hsk
      have hterm : ∀ a ∈ s.map φ, |a| ≤ (maxAbs : ℤ) := by
        intro a ha
        rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
        exact hφ_abs_le x (hX_R_subset_V (hsX x hx))
      have hle := multiset_sum_abs_le_card_mul (s.map φ) (maxAbs : ℤ) hterm
      have hcard : ((s.map φ).card : ℤ) = (k : ℤ) := by
        rw [Multiset.card_map, hsk]
      rwa [hcard] at hle
    have hfMap_mem : ∀ (y : ℝ) (hy : y ∈ iterSumset k X_R), fMap y ∈ dualSet := by
      intro y hy
      let s : Multiset ℝ := rep y hy
      have hsX : ∀ x ∈ s, x ∈ X_R := (hrep y hy).1
      have hsk : s.card = k := (hrep y hy).2.1
      have hsy : s.sum = y := (hrep y hy).2.2
      let S : ℤ := (s.map φ).sum
      have hSm : (S : ZMod p) = fMap y := by
        dsimp [S]
        rw [hSmod s]
        rw [hfMap_eq y hy]
      have hterm_bound : ∀ t ∈ Lm,
          (distZ (((fMap y * t).val : ℝ) / (p : ℝ))) ^ 2 ≤
            (k : ℝ) * (s.map fun x =>
              (distZ (((t.val : ℝ) / (p : ℝ)) * (φ x : ℝ))) ^ 2).sum := by
        intro t ht
        let g : ℝ → ℝ := fun x => (t.val : ℝ) / (p : ℝ) * (φ x : ℝ)
        have hdist_sum : distZ (((fMap y * t).val : ℝ) / (p : ℝ)) ≤
            (s.map fun x => distZ (g x)).sum := by
          have hleft := distZ_zmod_mul_val t S
          rw [hSm] at hleft
          have hcomm : t * fMap y = fMap y * t := mul_comm _ _
          rw [hcomm] at hleft
          rw [← hleft]
          have hS_real : (S : ℝ) = (s.map fun x => (φ x : ℝ)).sum := by
            dsimp [S]
            rw [int_cast_multiset_sum_real (s.map φ)]
            rw [Multiset.map_map]
            rfl
          have hlin : (t.val : ℝ) / (p : ℝ) * (S : ℝ) =
              (s.map fun x => g x).sum := by
            rw [hS_real]
            dsimp [g]
            rw [Multiset.sum_map_mul_left]
          rw [hlin]
          have hd := distZ_multiset_sum_le (s.map fun x => g x)
          rw [Multiset.map_map] at hd
          exact hd
        have hd0 := distZ_nonneg (((fMap y * t).val : ℝ) / (p : ℝ))
        have h1 : (distZ (((fMap y * t).val : ℝ) / (p : ℝ))) ^ 2 ≤
            ((s.map fun x => distZ (g x)).sum) ^ 2 :=
          pow_le_pow_left₀ hd0 hdist_sum 2
        have h2 := multiset_sum_sq_le_card_mul_sum_sq s (fun x => distZ (g x))
        have hcard_eq : (s.card : ℝ) = (k : ℝ) := by exact_mod_cast hsk
        rw [hcard_eq] at h2
        exact h1.trans h2
      have hdual_le :
          (∑ t ∈ Lm, (distZ (((fMap y * t).val : ℝ) / (p : ℝ))) ^ 2) ≤
            (k : ℝ) * (∑ t ∈ Lm,
              (s.map fun x =>
                (distZ (((t.val : ℝ) / (p : ℝ)) * (φ x : ℝ))) ^ 2).sum) := by
        calc
          (∑ t ∈ Lm, (distZ (((fMap y * t).val : ℝ) / (p : ℝ))) ^ 2)
              ≤ ∑ t ∈ Lm, (k : ℝ) *
                  (s.map fun x =>
                    (distZ (((t.val : ℝ) / (p : ℝ)) * (φ x : ℝ))) ^ 2).sum :=
                Finset.sum_le_sum hterm_bound
          _ = (k : ℝ) * (∑ t ∈ Lm,
                  (s.map fun x =>
                    (distZ (((t.val : ℝ) / (p : ℝ)) * (φ x : ℝ))) ^ 2).sum) := by
                rw [Finset.mul_sum]
      have hswap2 :
          (∑ t ∈ Lm, (s.map fun x =>
            (distZ (((t.val : ℝ) / (p : ℝ)) * (φ x : ℝ))) ^ 2).sum) =
          (s.map Zval).sum := by
        induction s using Multiset.induction_on with
        | empty => simp [Zval]
        | cons x s ih =>
            have hstep : (∑ t ∈ Lm, (Multiset.map (fun y =>
                (distZ (((t.val : ℝ) / (p : ℝ)) * (φ y : ℝ))) ^ 2)
                (Multiset.cons x s)).sum) =
                (∑ t ∈ Lm, (distZ (((t.val : ℝ) / (p : ℝ)) * (φ x : ℝ))) ^ 2) +
                (∑ t ∈ Lm, (Multiset.map (fun y =>
                  (distZ (((t.val : ℝ) / (p : ℝ)) * (φ y : ℝ))) ^ 2) s).sum) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro t _
              rw [Multiset.map_cons, Multiset.sum_cons]
            rw [hstep, ih, Multiset.map_cons, Multiset.sum_cons]
      have hZsum_le : (s.map Zval).sum ≤ (k : ℝ) * Tval := by
        have h := multiset_sum_map_le_card_mul s Zval Tval
          (fun x hx => hX_R_Zval_le x (hsX x hx))
        rw [hsk] at h
        exact h
      have hk_sq_le : (k : ℝ) ^ 2 * Tval ≤ (Lm.card : ℝ) / 40 := by
        have hTval_def : Tval = roosW * (m : ℝ) * (Lm.card : ℝ) / (n' : ℝ) := rfl
        rw [hTval_def]
        set C : ℝ := (Lm.card : ℝ) with hCdef
        have hfac_nonneg : 0 ≤ roosW * (m : ℝ) * C / (n' : ℝ) :=
          div_nonneg (mul_nonneg (mul_nonneg hWpos.le hmRpos.le)
            (by rw [hCdef]; exact_mod_cast hLm_card_pos.le)) hn'Rpos.le
        have hmul := mul_le_mul_of_nonneg_right hk_sq_le_x hfac_nonneg
        have hsimp : (n' : ℝ) / (roosK160 * (m : ℝ)) *
            (roosW * (m : ℝ) * C / (n' : ℝ)) = C / 40 := by
          have hn'ne : (n' : ℝ) ≠ 0 := ne_of_gt hn'Rpos
          have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmRpos
          dsimp [roosK160]
          field_simp [hn'ne, hmne, hWpos.ne']
        rwa [hsimp] at hmul
      have hfinal_dual :
          (∑ t ∈ Lm, (distZ (((fMap y * t).val : ℝ) / (p : ℝ))) ^ 2) ≤
            (Lm.card : ℝ) / 40 := by
        calc
          (∑ t ∈ Lm, (distZ (((fMap y * t).val : ℝ) / (p : ℝ))) ^ 2)
              ≤ (k : ℝ) * (∑ t ∈ Lm,
                  (s.map fun x =>
                    (distZ (((t.val : ℝ) / (p : ℝ)) * (φ x : ℝ))) ^ 2).sum) := hdual_le
          _ = (k : ℝ) * (s.map Zval).sum := by rw [hswap2]
          _ ≤ (k : ℝ) * ((k : ℝ) * Tval) := by
                apply mul_le_mul_of_nonneg_left hZsum_le
                positivity
          _ = (k : ℝ) ^ 2 * Tval := by ring
          _ ≤ (Lm.card : ℝ) / 40 := hk_sq_le
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfinal_dual⟩
    have hfMap_inj : ∀ y1 ∈ iterSumset k X_R, ∀ y2 ∈ iterSumset k X_R,
        fMap y1 = fMap y2 → y1 = y2 := by
      intro y1 hy1 y2 hy2 hfeq
      let s1 : Multiset ℝ := rep y1 hy1
      let s2 : Multiset ℝ := rep y2 hy2
      have hs1 := hrep y1 hy1
      have hs2 := hrep y2 hy2
      let S1 : ℤ := (s1.map φ).sum
      let S2 : ℤ := (s2.map φ).sum
      have hS1mod : (S1 : ZMod p) = fMap y1 := by
        dsimp [S1]
        rw [hSmod s1, hfMap_eq y1 hy1]
      have hS2mod : (S2 : ZMod p) = fMap y2 := by
        dsimp [S2]
        rw [hSmod s2, hfMap_eq y2 hy2]
      have hmod : (S1 : ZMod p) = (S2 : ZMod p) := by rw [hS1mod, hS2mod, hfeq]
      have hS1_abs := hSabs s1 hs1.1 hs1.2.1
      have hS2_abs := hSabs s2 hs2.1 hs2.2.1
      have hkZ2 : (k : ℤ) ≤ (K : ℤ) := by
        exact_mod_cast (show k ≤ K by omega)
      have hkmul : (k : ℤ) * (maxAbs : ℤ) ≤ (K : ℤ) * (maxAbs : ℤ) :=
        mul_le_mul_of_nonneg_right hkZ2 hmaxAbs0
      have hdiff_abs : |S1 - S2| ≤ 2 * (K : ℤ) * (maxAbs : ℤ) := by
        have htri : |S1 - S2| ≤ |S1| + |S2| := by
          calc
            |S1 - S2| = |S1 + (-S2)| := by rw [sub_eq_add_neg]
            _ ≤ |S1| + |-S2| := abs_add_le _ _
            _ = |S1| + |S2| := by rw [abs_neg]
        linarith
      have hpZpos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
      have hp_gt_2KZ : 2 * (K : ℤ) * (maxAbs : ℤ) < (p : ℤ) := by
        exact_mod_cast hp_gt_2K'
      have hdvd : (p : ℤ) ∣ S2 - S1 :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub S1 S2 p).mp hmod
      have hzero : S2 - S1 = 0 := by
        apply int_eq_zero_of_abs_lt_of_dvd hpZpos hdvd
        rw [abs_sub_comm]
        linarith
      have hSeq : S1 = S2 := by omega
      have hsV1 : ∀ x ∈ s1, x ∈ V_base := fun x hx => hX_R_subset_V (hs1.1 x hx)
      have hsV2 : ∀ x ∈ s2, x ∈ V_base := fun x hx => hX_R_subset_V (hs2.1 x hx)
      have hcard1 : s1.card ≤ K := by rw [hs1.2.1]; exact hk_le_K
      have hcard2 : s2.card ≤ K := by rw [hs2.2.1]; exact hk_le_K
      have hφeq : (s1.map φ).sum = (s2.map φ).sum := hSeq
      have hsum_eq := (hφiso s1 s2 hsV1 hsV2 hcard1 hcard2).mpr hφeq
      calc
        y1 = s1.sum := hs1.2.2.symm
        _ = s2.sum := hsum_eq
        _ = y2 := hs2.2.2
    have hiter_card_le_dual : ((iterSumset k X_R).card : ℝ) ≤ (dualSet.card : ℝ) := by
      have hmap : Set.MapsTo fMap (iterSumset k X_R : Set ℝ) (dualSet : Set (ZMod p)) := by
        intro y hy
        exact hfMap_mem y hy
      have hinj : Set.InjOn fMap (iterSumset k X_R : Set ℝ) := by
        intro y1 hy1 y2 hy2 heq
        exact hfMap_inj y1 hy1 y2 hy2 heq
      have hcardNat : (iterSumset k X_R).card ≤ dualSet.card :=
        Finset.card_le_card_of_injOn fMap hmap hinj
      exact_mod_cast hcardNat
    have hiter_exact : ((iterSumset k X_R).card : ℝ) ≤
        4 * Real.exp (-(m : ℝ) + 2) * ρ⁻¹ := by
      have hstep : 4 * (p : ℝ) / (Lm.card : ℝ) ≤
          4 * Real.exp (-(m : ℝ) + 2) * ρ⁻¹ := by
        have hcardRpos : (0 : ℝ) < (Lm.card : ℝ) := by exact_mod_cast hLm_card_pos
        have hratio : (p : ℝ) / (Lm.card : ℝ) ≤ Real.exp (-(m : ℝ) + 2) / ρ := by
          rw [div_le_div_iff₀ hcardRpos hρ_pos]
          have hw := hweight
          rw [mul_comm (Lm.card : ℝ) (Real.exp (-(m : ℝ) + 2))] at hw
          rw [mul_comm ρ (p : ℝ)] at hw
          exact hw
        calc
          4 * (p : ℝ) / (Lm.card : ℝ) = 4 * ((p : ℝ) / (Lm.card : ℝ)) := by ring
          _ ≤ 4 * (Real.exp (-(m : ℝ) + 2) / ρ) :=
                mul_le_mul_of_nonneg_left hratio (by norm_num)
          _ = 4 * Real.exp (-(m : ℝ) + 2) * ρ⁻¹ := by ring
      exact hiter_card_le_dual.trans (hdual_card.trans hstep)
    have hiter_gamma_bound : ((iterSumset k X_R).card : ℝ) ≤
        4 * Real.exp 1 * (n : ℝ) ^ ((5 : ℝ) / 2) := by
      have hρinv_le : ρ⁻¹ ≤ (n : ℝ) ^ ((5 : ℝ) / 2) := by
        have hbase_pos : 0 < (n : ℝ) ^ (-(5 : ℝ) / 2) :=
          Real.rpow_pos_of_pos hnRpos _
        have hinv : ρ⁻¹ ≤ ((n : ℝ) ^ (-(5 : ℝ) / 2))⁻¹ :=
          (inv_le_inv₀ hρ_pos hbase_pos).2 hρ_ge
        have heq : ((n : ℝ) ^ (-(5 : ℝ) / 2))⁻¹ =
            (n : ℝ) ^ ((5 : ℝ) / 2) := by
          have hneg_eq : -(5 : ℝ) / 2 = -((5 : ℝ) / 2) := by ring
          rw [hneg_eq, Real.rpow_neg hnRpos.le (5 / 2 : ℝ), inv_inv]
        exact hinv.trans_eq heq
      have hm_exp_le : Real.exp (-(m : ℝ) + 2) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        linarith [hmR1]
      have hprod : Real.exp (-(m : ℝ) + 2) * ρ⁻¹ ≤
          Real.exp 1 * (n : ℝ) ^ ((5 : ℝ) / 2) :=
        mul_le_mul hm_exp_le hρinv_le (inv_nonneg.mpr hρ_pos.le) (Real.exp_pos _).le
      calc
        ((iterSumset k X_R).card : ℝ) ≤ 4 * Real.exp (-(m : ℝ) + 2) * ρ⁻¹ := hiter_exact
        _ = 4 * (Real.exp (-(m : ℝ) + 2) * ρ⁻¹) := by ring
        _ ≤ 4 * (Real.exp 1 * (n : ℝ) ^ ((5 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = 4 * Real.exp 1 * (n : ℝ) ^ ((5 : ℝ) / 2) := by ring
    have hk_sq_ge : (ε / roosK15360 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (k : ℝ) ^ 2 := by
      have hk_sq_ge_x4 : (n' : ℝ) / (roosK640 * (m : ℝ)) ≤ (k : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀
          (by positivity : 0 ≤ Real.sqrt ((n' : ℝ) / (roosK160 * (m : ℝ))) / 2)
          hk_sqrt_lower 2
        have hL : (Real.sqrt ((n' : ℝ) / (roosK160 * (m : ℝ))) / 2) ^ 2 =
            (n' : ℝ) / (roosK640 * (m : ℝ)) := by
          rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n' : ℝ) / (roosK160 * (m : ℝ)))]
          dsimp [roosK640]
          field_simp [ne_of_gt hmRpos, ne_of_gt hK160pos]
          ring
        rwa [hL] at h
      have hratio : (ε / roosK15360 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) ≤
          (n' : ℝ) / (roosK640 * (m : ℝ)) := by
        have hdenpos : 0 < roosK640 * (m : ℝ) := by positivity
        rw [le_div_iff₀ hdenpos]
        have hm_bound : (ε / roosK15360 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) * (roosK640 * (m : ℝ)) ≤
            (ε / roosK15360 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) *
              (roosK640 * (12 * (n : ℝ) ^ ((1 : ℝ) / 4))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := mul_le_mul_of_nonneg_left hm_nquarter hK640pos.le
          linarith
        have hsimp : (ε / roosK15360 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) *
              (roosK640 * (12 * (n : ℝ) ^ ((1 : ℝ) / 4))) = (ε / 2) * (n : ℝ) := by
          have hrootmul : (n : ℝ) ^ ((3 : ℝ) / 4) *
              (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) := by
            rw [← Real.rpow_add hnRpos]
            norm_num
          calc
            (ε / roosK15360 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) *
                (roosK640 * (12 * (n : ℝ) ^ ((1 : ℝ) / 4))) =
              (ε / roosK15360 : ℝ) * (roosK640 * 12) *
                ((n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by ring
            _ = (ε / 2) * (n : ℝ) := by
                rw [hrootmul]
                dsimp [roosK15360, roosK640]
                field_simp [hK160pos.ne']
                ring
        calc
          (ε / roosK15360 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) * (roosK640 * (m : ℝ))
              ≤ (ε / roosK15360 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) *
                  (roosK640 * (12 * (n : ℝ) ^ ((1 : ℝ) / 4))) := hm_bound
          _ = (ε / 2) * (n : ℝ) := hsimp
          _ ≤ (n' : ℝ) := hn'_ge
      exact hratio.trans hk_sq_ge_x4
    have hrootpow : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 5 = (n : ℝ) ^ ((15 : ℝ) / 4) := by
      calc
        ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 5
            = ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ ((5 : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
        _ = (n : ℝ) ^ (((3 : ℝ) / 4) * ((5 : ℕ) : ℝ)) :=
              (Real.rpow_mul hnRpos.le ((3 : ℝ) / 4) ((5 : ℕ) : ℝ)).symm
        _ = (n : ℝ) ^ ((15 : ℝ) / 4) := by norm_num
    have hsplit : (n : ℝ) ^ ((15 : ℝ) / 4) =
        (n : ℝ) ^ ((5 : ℝ) / 4) * (n : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_add hnRpos]
      congr 1
      norm_num
    have hk10 : 4 * Real.exp 1 * (n : ℝ) ^ ((5 : ℝ) / 2) ≤ (k : ℝ) ^ ((10 : ℝ)) := by
      have hA5 : ((ε / roosK15360 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4)) ^ 5 =
          (ε / roosK15360 : ℝ) ^ 5 * (n : ℝ) ^ ((15 : ℝ) / 4) := by
        rw [mul_pow, hrootpow]
      have hpow_le : ((ε / roosK15360 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4)) ^ 5 ≤
          ((k : ℝ) ^ 2) ^ 5 := by
        apply pow_le_pow_left₀
        · positivity
        · exact hk_sq_ge
      have hcancel : (ε / roosK15360 : ℝ) ^ 5 * (roosK15360 / ε) ^ 5 = 1 := by
        rw [← mul_pow]
        have hprod : (ε / roosK15360 : ℝ) * (roosK15360 / ε) = 1 := by
          field_simp [ne_of_gt hε0, ne_of_gt hK15360pos]
        rw [hprod, one_pow]
      have hconst : (ε / roosK15360 : ℝ) ^ 5 *
          (4 * Real.exp 1 * (roosK15360 / ε) ^ 5) = 4 * Real.exp 1 := by
        calc
          (ε / roosK15360 : ℝ) ^ 5 * (4 * Real.exp 1 * (roosK15360 / ε) ^ 5)
              = 4 * Real.exp 1 * ((ε / roosK15360 : ℝ) ^ 5 * (roosK15360 / ε) ^ 5) := by ring
          _ = 4 * Real.exp 1 := by rw [hcancel, mul_one]
      have hcoeff_nonneg : 0 ≤ (ε / roosK15360 : ℝ) ^ 5 := by positivity
      calc
        4 * Real.exp 1 * (n : ℝ) ^ ((5 : ℝ) / 2)
            = (ε / roosK15360 : ℝ) ^ 5 * (4 * Real.exp 1 * (roosK15360 / ε) ^ 5) *
                (n : ℝ) ^ ((5 : ℝ) / 2) := by
              rw [hconst]
        _ ≤ (ε / roosK15360 : ℝ) ^ 5 * (n : ℝ) ^ ((5 : ℝ) / 4) *
              (n : ℝ) ^ ((5 : ℝ) / 2) := by
            have hmul1 := mul_le_mul_of_nonneg_left hpow2 hcoeff_nonneg
            have hmul2 := mul_le_mul_of_nonneg_right hmul1
              (Real.rpow_nonneg hnRpos.le ((5 : ℝ) / 2))
            simpa [mul_assoc] using hmul2
        _ = (ε / roosK15360 : ℝ) ^ 5 * (n : ℝ) ^ ((15 : ℝ) / 4) := by
            rw [hsplit]
            ring
        _ = ((ε / roosK15360 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4)) ^ 5 := hA5.symm
        _ ≤ ((k : ℝ) ^ 2) ^ 5 := hpow_le
        _ = (k : ℝ) ^ ((10 : ℝ)) := by
            rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
    have hX_R_card_ge1 : (1 : ℝ) ≤ (X_R.card : ℝ) := by exact_mod_cast hX_R_card_pos
    have hgamma : ((iterSumset k X_R).card : ℝ) ≤
        (k : ℝ) ^ ((10 : ℝ)) * (X_R.card : ℝ) := by
      calc
        ((iterSumset k X_R).card : ℝ) ≤ 4 * Real.exp 1 * (n : ℝ) ^ ((5 : ℝ) / 2) :=
          hiter_gamma_bound
        _ ≤ (k : ℝ) ^ ((10 : ℝ)) := hk10
        _ = (k : ℝ) ^ ((10 : ℝ)) * 1 := by rw [mul_one]
        _ ≤ (k : ℝ) ^ ((10 : ℝ)) * (X_R.card : ℝ) := by
            apply mul_le_mul_of_nonneg_left hX_R_card_ge1
            exact Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ)) _
    obtain ⟨r, Q, hrR, hX_sub, hQcard⟩ := hNV X_R k hX_R_zero hk_ge2 hgamma
    have hk_combined : (k : ℝ) ^ (-(r : ℝ)) * Real.exp (-(m : ℝ) + 2) ≤
        (2 : ℝ) ^ (R : ℝ) * roosK160 ^ ((R : ℝ) / 2) *
          Aeps ^ ((R : ℝ) / 2) * Real.exp (2 + (R : ℝ) ^ 2 / 4) *
          (n : ℝ) ^ (-(r : ℝ) / 2) := by
      have hkneg := k_rpow_neg_bound hn'Rpos hmRpos hk_sqrt_lower r
      have hrR' : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrR
      have hA_le : (2 : ℝ) ^ (r : ℝ) ≤ (2 : ℝ) ^ (R : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hrR'
      have hB_le : roosK160 ^ ((r : ℝ) / 2) ≤ roosK160 ^ ((R : ℝ) / 2) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith [hK160ge] : (1 : ℝ) ≤ roosK160)
        linarith
      have hCE_le : m ^ ((r : ℝ) / 2) * Real.exp (-(m : ℝ) + 2) ≤
          Real.exp (2 + (R : ℝ) ^ 2 / 4) := by
        have h := rpow_mul_exp_neg_le r hmR1
        have hexp_le : Real.exp (2 + (r : ℝ) ^ 2 / 4) ≤
            Real.exp (2 + (R : ℝ) ^ 2 / 4) := by
          apply Real.exp_le_exp.mpr
          have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
          nlinarith [hrR', hr0, hR0]
        exact h.trans hexp_le
      have hD_le : (n' : ℝ) ^ (-(r : ℝ) / 2) ≤
          Aeps ^ ((R : ℝ) / 2) * (n : ℝ) ^ (-(r : ℝ) / 2) := by
        have hbase_pos : 0 < (ε / 2) * (n : ℝ) := mul_pos (by linarith) hnRpos
        have hneg : -(r : ℝ) / 2 ≤ 0 := by
          have : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
          linarith
        have hstep1 : (n' : ℝ) ^ (-(r : ℝ) / 2) ≤
            ((ε / 2) * (n : ℝ)) ^ (-(r : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos hbase_pos hn'_ge hneg
        have hstep2 : ((ε / 2) * (n : ℝ)) ^ (-(r : ℝ) / 2) =
            (ε / 2) ^ (-(r : ℝ) / 2) * (n : ℝ) ^ (-(r : ℝ) / 2) := by
          rw [Real.mul_rpow (by linarith : (0 : ℝ) ≤ ε / 2) hnRpos.le]
        have hstep3 : (ε / 2) ^ (-(r : ℝ) / 2) ≤ Aeps ^ ((R : ℝ) / 2) := by
          have hbase_le : (ε / 2)⁻¹ ≤ Aeps := le_max_right 1 ((ε / 2)⁻¹)
          have hinv_le : (ε / 2) ^ (-(r : ℝ) / 2) =
              (ε / 2)⁻¹ ^ ((r : ℝ) / 2) := by
            have he : -(r : ℝ) / 2 = -((r : ℝ) / 2) := by ring
            rw [he, Real.rpow_neg_eq_inv_rpow]
          rw [hinv_le]
          calc
            (ε / 2)⁻¹ ^ ((r : ℝ) / 2) ≤ Aeps ^ ((r : ℝ) / 2) := by
              apply Real.rpow_le_rpow (inv_nonneg.mpr (by linarith)) hbase_le (by positivity)
            _ ≤ Aeps ^ ((R : ℝ) / 2) := by
              apply Real.rpow_le_rpow_of_exponent_le hAeps1
              linarith
        calc
          (n' : ℝ) ^ (-(r : ℝ) / 2) ≤
              ((ε / 2) * (n : ℝ)) ^ (-(r : ℝ) / 2) := hstep1
          _ = (ε / 2) ^ (-(r : ℝ) / 2) * (n : ℝ) ^ (-(r : ℝ) / 2) := hstep2
          _ ≤ Aeps ^ ((R : ℝ) / 2) * (n : ℝ) ^ (-(r : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hstep3
                (Real.rpow_nonneg hnRpos.le (-(r : ℝ) / 2))
      have hstep1 := mul_le_mul_of_nonneg_right hkneg
        (Real.exp_pos (-(m : ℝ) + 2)).le
      have hB0 : 0 ≤ roosK160 ^ ((r : ℝ) / 2) := Real.rpow_nonneg hK160pos.le _
      have hC0 : 0 ≤ (m : ℝ) ^ ((r : ℝ) / 2) :=
        Real.rpow_nonneg hmRpos.le ((r : ℝ) / 2)
      have hE0 : 0 ≤ Real.exp (-(m : ℝ) + 2) := (Real.exp_pos _).le
      have hD0 : 0 ≤ (n' : ℝ) ^ (-(r : ℝ) / 2) := Real.rpow_nonneg hn'Rpos.le _
      have hF_le : (2 : ℝ) ^ (r : ℝ) * roosK160 ^ ((r : ℝ) / 2) ≤
          (2 : ℝ) ^ (R : ℝ) * roosK160 ^ ((R : ℝ) / 2) :=
        mul_le_mul hA_le hB_le hB0 (Real.rpow_nonneg (by norm_num) _)
      have hF0 : 0 ≤ (2 : ℝ) ^ (R : ℝ) * roosK160 ^ ((R : ℝ) / 2) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hK160pos.le _)
      have hFG_le :
          ((2 : ℝ) ^ (r : ℝ) * roosK160 ^ ((r : ℝ) / 2)) *
              (m ^ ((r : ℝ) / 2) * Real.exp (-(m : ℝ) + 2)) ≤
          ((2 : ℝ) ^ (R : ℝ) * roosK160 ^ ((R : ℝ) / 2)) *
              Real.exp (2 + (R : ℝ) ^ 2 / 4) :=
        mul_le_mul hF_le hCE_le (mul_nonneg hC0 hE0) hF0
      have hER0 : 0 ≤ ((2 : ℝ) ^ (R : ℝ) * roosK160 ^ ((R : ℝ) / 2)) *
          Real.exp (2 + (R : ℝ) ^ 2 / 4) :=
        mul_nonneg hF0 (Real.exp_pos _).le
      have hprod1 := mul_le_mul hFG_le hD_le hD0 hER0
      calc
        (k : ℝ) ^ (-(r : ℝ)) * Real.exp (-(m : ℝ) + 2)
            ≤ ((2 : ℝ) ^ (r : ℝ) * roosK160 ^ ((r : ℝ) / 2) *
                m ^ ((r : ℝ) / 2) * (n' : ℝ) ^ (-(r : ℝ) / 2)) *
                Real.exp (-(m : ℝ) + 2) := hstep1
        _ = ((2 : ℝ) ^ (r : ℝ) * roosK160 ^ ((r : ℝ) / 2)) *
              (m ^ ((r : ℝ) / 2) * Real.exp (-(m : ℝ) + 2)) *
              (n' : ℝ) ^ (-(r : ℝ) / 2) := by ring
        _ ≤ (((2 : ℝ) ^ (R : ℝ) * roosK160 ^ ((R : ℝ) / 2)) *
              Real.exp (2 + (R : ℝ) ^ 2 / 4)) *
              (Aeps ^ ((R : ℝ) / 2) * (n : ℝ) ^ (-(r : ℝ) / 2)) := hprod1
        _ = (2 : ℝ) ^ (R : ℝ) * roosK160 ^ ((R : ℝ) / 2) *
              Aeps ^ ((R : ℝ) / 2) * Real.exp (2 + (R : ℝ) ^ 2 / 4) *
              (n : ℝ) ^ (-(r : ℝ) / 2) := by ring
    have hQ_card_final : (Q.toFinset.card : ℝ) ≤
        C1 * ρ⁻¹ * (n : ℝ) ^ (-(r : ℝ) / 2) := by
      have hkneg_nonneg : 0 ≤ (k : ℝ) ^ (-(r : ℝ)) :=
        Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ)) _
      have hstep1 : (Q.toFinset.card : ℝ) ≤ Cnv * (k : ℝ) ^ (-(r : ℝ)) *
          (4 * Real.exp (-(m : ℝ) + 2) * ρ⁻¹) := by
        have hmul := mul_le_mul_of_nonneg_left hiter_exact
          (mul_nonneg hCnvpos.le hkneg_nonneg)
        exact hQcard.trans hmul
      have hstep2 : Cnv * (k : ℝ) ^ (-(r : ℝ)) *
            (4 * Real.exp (-(m : ℝ) + 2) * ρ⁻¹) =
          (Cnv * 4 * ρ⁻¹) * ((k : ℝ) ^ (-(r : ℝ)) *
            Real.exp (-(m : ℝ) + 2)) := by ring
      have hstep3 := mul_le_mul_of_nonneg_left hk_combined
        (by positivity : 0 ≤ Cnv * 4 * ρ⁻¹)
      have hstep4 : (Cnv * 4 * ρ⁻¹) *
            ((2 : ℝ) ^ (R : ℝ) * roosK160 ^ ((R : ℝ) / 2) *
              Aeps ^ ((R : ℝ) / 2) * Real.exp (2 + (R : ℝ) ^ 2 / 4) *
              (n : ℝ) ^ (-(r : ℝ) / 2)) =
          C1 * ρ⁻¹ * (n : ℝ) ^ (-(r : ℝ) / 2) := by
        dsimp [C1]
        ring
      calc
        (Q.toFinset.card : ℝ) ≤ Cnv * (k : ℝ) ^ (-(r : ℝ)) *
            (4 * Real.exp (-(m : ℝ) + 2) * ρ⁻¹) := hstep1
        _ = (Cnv * 4 * ρ⁻¹) * ((k : ℝ) ^ (-(r : ℝ)) *
              Real.exp (-(m : ℝ) + 2)) := hstep2
        _ ≤ (Cnv * 4 * ρ⁻¹) *
            ((2 : ℝ) ^ (R : ℝ) * roosK160 ^ ((R : ℝ) / 2) *
              Aeps ^ ((R : ℝ) / 2) * Real.exp (2 + (R : ℝ) ^ 2 / 4) *
              (n : ℝ) ^ (-(r : ℝ) / 2)) := hstep3
        _ = C1 * ρ⁻¹ * (n : ℝ) ^ (-(r : ℝ) / 2) := hstep4
    have hquad_final : (1 - ε) * (n : ℝ) ^ 4 ≤
        (quadCount w v Q.toFinset : ℝ) := by
      have hB'_subset_Q : ∀ q ∈ B', quadProd w v q ∈ Q.toFinset := by
        intro q hq
        have hy : quadProd w v q ∈ B'.image (quadProd w v) :=
          Finset.mem_image.mpr ⟨q, hq, rfl⟩
        have hyX : quadProd w v q ∈ X_R := Finset.mem_insert_of_mem hy
        exact hX_sub hyX
      have hfilter_card : (B'.card : ℝ) ≤ (quadCount w v Q.toFinset : ℝ) := by
        have hsub : B' ⊆ Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
            quadProd w v q ∈ Q.toFinset := by
          intro q hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'_subset_Q q hq⟩
        have hcard := Finset.card_le_card hsub
        unfold quadCount
        exact_mod_cast hcard
      exact hB'_lower.trans hfilter_card
    exact ⟨r, Q, hrR, hQ_card_final, hquad_final⟩
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨R, C1, N1, hC1pos, ?_⟩
  intro n hn w v x hρ_ge
  exact hN1 n hn w v x hρ_ge

#print axioms cor_roos_array
#print axioms roos_char_bound_proved
#print axioms tao_vu_freiman_iso_Z
#print axioms dnptv_inverse_prod_eps_proved

end

end PermAnticoncentration
