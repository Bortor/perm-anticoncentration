module

public import PermAnticoncentration.ZeroLog_ConjectureA1

@[expose] public section

open scoped BigOperators
open scoped Classical

namespace PermAnticoncentration
noncomputable section

set_option maxHeartbeats 8000000


/-! ## Basic trigonometric and finite-field Fourier identities -/

lemma zlog_sin_sq_pi_add_int (t : ℝ) (m : ℤ) :
    (Real.sin (Real.pi * (t + (m : ℝ)))) ^ 2 =
      (Real.sin (Real.pi * t)) ^ 2 := by
  have harg : Real.pi * (t + (m : ℝ)) =
      Real.pi * t + (m : ℝ) * Real.pi := by ring
  rw [harg, Real.sin_add_int_mul_pi]
  have h1 : |((-1 : ℝ) ^ m)| = 1 := abs_neg_one_zpow m
  have h2 : (((-1 : ℝ) ^ m) * Real.sin (Real.pi * t)) ^ 2 =
      (((-1 : ℝ) ^ m) ^ 2) * (Real.sin (Real.pi * t)) ^ 2 := by ring
  rw [h2]
  have h3 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← sq_abs, h1]
    norm_num
  rw [h3, one_mul]

lemma zlog_norm_zExp_sub_sq (a b : ℝ) :
    ‖zExp a - zExp b‖ ^ 2 = 4 * (Real.sin (Real.pi * (a - b))) ^ 2 := by
  have hfac : zExp a - zExp b = zExp b * (zExp (a - b) - 1) := by
    have hsum : zExp b * zExp (a - b) = zExp a := by
      rw [← zExp_add]
      congr 1
      ring
    rw [← hsum]
    ring
  rw [hfac, norm_mul, zExp_norm, one_mul]
  exact zExp_sub_one_norm_sq_trig (a - b)

lemma distFp_sq_sin_sum {p n : ℕ} [NeZero p]
    (A : Fin n → ZMod p) (hn : 0 < n) (ξ : ZMod p) :
    (distFp A ξ) ^ 2 =
      (2 / (n : ℝ) ^ 2) *
        ∑ i : Fin n, ∑ j : Fin n,
          (Real.sin (Real.pi * (((ξ.val : ℝ) / (p : ℝ)) *
            (((A i).val : ℝ) - ((A j).val : ℝ))))) ^ 2 := by
  classical
  let θ : ℝ := (ξ.val : ℝ) / (p : ℝ)
  let w : Fin n → ℂ := fun i => zExp (θ * ((A i).val : ℝ))
  have hw : ∀ i, ‖w i‖ = 1 := fun i => zExp_norm _
  have hchar : charFp A ξ = (1 / (n : ℂ)) * ∑ i : Fin n, w i := by
    simpa [w, θ] using charFp_eq_zExp A ξ
  have hcard : 0 < Fintype.card (Fin n) := by simpa using hn
  have hident := one_sub_normSq_avg_eq hcard w hw
  rw [distFp_sq]
  have hchar' : ‖charFp A ξ‖ =
      ‖(1 / (Fintype.card (Fin n) : ℂ)) * ∑ i, w i‖ := by
    rw [Fintype.card_fin]
    rw [hchar]
  rw [hchar']
  have hident' : 1 - ‖(1 / (Fintype.card (Fin n) : ℂ)) * ∑ i, w i‖ ^ 2 =
      (1 / (2 * (Fintype.card (Fin n) : ℝ) ^ 2)) *
        ∑ i : Fin n, ∑ j : Fin n, ‖w i - w j‖ ^ 2 := hident
  rw [hident', Fintype.card_fin]
  have hterm : ∀ i j : Fin n,
      ‖w i - w j‖ ^ 2 =
        4 * (Real.sin (Real.pi * (θ * (((A i).val : ℝ) - ((A j).val : ℝ))))) ^ 2 := by
    intro i j
    have h := zlog_norm_zExp_sub_sq (θ * ((A i).val : ℝ))
      (θ * ((A j).val : ℝ))
    have harg : θ * ((A i).val : ℝ) - θ * ((A j).val : ℝ) =
        θ * (((A i).val : ℝ) - ((A j).val : ℝ)) := by ring
    rw [harg] at h
    exact h
  have hsum : (∑ i : Fin n, ∑ j : Fin n, ‖w i - w j‖ ^ 2) =
      4 * ∑ i : Fin n, ∑ j : Fin n,
        (Real.sin (Real.pi * (θ * (((A i).val : ℝ) - ((A j).val : ℝ))))) ^ 2 := by
    calc (∑ i : Fin n, ∑ j : Fin n, ‖w i - w j‖ ^ 2)
        = ∑ i : Fin n, ∑ j : Fin n,
            4 * (Real.sin (Real.pi * (θ *
              (((A i).val : ℝ) - ((A j).val : ℝ))))) ^ 2 := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          exact hterm i j
      _ = 4 * ∑ i : Fin n, ∑ j : Fin n,
            (Real.sin (Real.pi * (θ *
              (((A i).val : ℝ) - ((A j).val : ℝ))))) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
  rw [hsum]
  let S : ℝ := ∑ i : Fin n, ∑ j : Fin n,
        (Real.sin (Real.pi * (θ * (((A i).val : ℝ) - ((A j).val : ℝ))))) ^ 2
  change (1 / (2 * (n : ℝ) ^ 2)) * (4 * S) = (2 / (n : ℝ) ^ 2) * S
  ring

lemma zlog_sin_sq_zmod_mul_arg (p : ℕ) [NeZero p]
    (θ δ a b : ZMod p) :
    (Real.sin (Real.pi * (((θ * δ).val : ℝ) / (p : ℝ) *
      (((a).val : ℝ) - ((b).val : ℝ))))) ^ 2 =
    (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
      ((δ.val : ℝ)) * (((a).val : ℝ) - ((b).val : ℝ))))) ^ 2 := by
  classical
  have hp0 : p ≠ 0 := NeZero.ne p
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp0
  let u : ℕ := (θ * δ).val
  let v : ℕ := θ.val * δ.val
  let z : ℤ := ((a).val : ℤ) - ((b).val : ℤ)
  have huv_cast : ((u : ℕ) : ZMod p) = ((v : ℕ) : ZMod p) := by
    have h1 : ((u : ℕ) : ZMod p) = θ * δ := by
      dsimp only [u]
      exact ZMod.natCast_zmod_val (θ * δ)
    have h2 : ((v : ℕ) : ZMod p) = θ * δ := by
      dsimp only [v]
      push_cast
      rw [ZMod.natCast_zmod_val θ, ZMod.natCast_zmod_val δ]
    rw [h1, h2]
  have hzero : ((((u : ℤ) - (v : ℤ)) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [huv_cast, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (((u : ℤ) - (v : ℤ))) p).mp hzero
  have hq' : (u : ℤ) - (v : ℤ) = (p : ℤ) * q := hq
  have hqR : (u : ℝ) - (v : ℝ) = (p : ℝ) * (q : ℝ) := by
    exact_mod_cast hq'
  let m : ℤ := q * z
  have hdiff : ((u : ℝ) / (p : ℝ) * (((a).val : ℝ) - ((b).val : ℝ))) =
      (((θ.val : ℝ) / (p : ℝ)) * ((δ.val : ℝ)) *
        (((a).val : ℝ) - ((b).val : ℝ))) + (m : ℝ) := by
    have hzcast : (((a).val : ℝ) - ((b).val : ℝ)) = (z : ℝ) := by
      dsimp only [z]
      push_cast
      ring
    have hucastR : (u : ℝ) = (v : ℝ) + (p : ℝ) * (q : ℝ) := by linarith
    rw [hzcast]
    have hvR : (v : ℝ) = (θ.val : ℝ) * (δ.val : ℝ) := by
      dsimp only [v]
      push_cast
      rfl
    rw [hucastR, hvR]
    dsimp only [m]
    push_cast
    field_simp [hpR.ne']
  have harg : Real.pi * (((u : ℝ) / (p : ℝ) *
        (((a).val : ℝ) - ((b).val : ℝ)))) =
      Real.pi * ((((θ.val : ℝ) / (p : ℝ)) * ((δ.val : ℝ)) *
        (((a).val : ℝ) - ((b).val : ℝ))) + (m : ℝ)) := by
    rw [hdiff]
  dsimp only [u, v] at harg ⊢
  rw [harg]
  exact zlog_sin_sq_pi_add_int _ m

lemma sum_sin_sq_zmod_eq_distFp {p n : ℕ} [NeZero p]
    (A : Fin n → ZMod p) (hn : 0 < n) (θ δ : ZMod p) :
    (∑ i : Fin n, ∑ j : Fin n,
      (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        ((δ.val : ℝ)) * (((A i).val : ℝ) - ((A j).val : ℝ))))) ^ 2) =
      ((n : ℝ) ^ 2 / 2) * (distFp A (θ * δ)) ^ 2 := by
  classical
  have h := distFp_sq_sin_sum A hn (θ * δ)
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
      (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        ((δ.val : ℝ)) * (((A i).val : ℝ) - ((A j).val : ℝ))))) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        (Real.sin (Real.pi * (((θ * δ).val : ℝ) / (p : ℝ) *
          (((A i).val : ℝ) - ((A j).val : ℝ))))) ^ 2 := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    exact (zlog_sin_sq_zmod_mul_arg p θ δ (A i) (A j)).symm
  rw [hsum, h]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  field_simp [hnR.ne']

/-! ## Block quadratic exponent `zBlockF` -/

noncomputable def zBlockG {p n u : ℕ} [NeZero p] (c : ℝ)
    (A : Fin n → ZMod p) (B : Fin u → ZMod p) (θ : ZMod p)
    (x y : Fin n) : ℝ :=
  (c / (u : ℝ) ^ 3) *
    ∑ k : Fin u, ∑ l : Fin u,
      (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        (((A x).val : ℝ) - ((A y).val : ℝ)) *
        (((B k).val : ℝ) - ((B l).val : ℝ))))) ^ 2

noncomputable def zBlockF {p n u : ℕ} [NeZero p] (c : ℝ)
    (A : Fin n → ZMod p) (B : Fin u → ZMod p) (θ : ZMod p)
    (I : Finset (Fin n)) : ℝ :=
  ∑ x ∈ I, ∑ y ∈ I, zBlockG c A B θ x y

lemma zBlockG_nonneg {p n u : ℕ} [NeZero p] (c : ℝ) (hc : 0 ≤ c)
    (A : Fin n → ZMod p) (B : Fin u → ZMod p) (θ : ZMod p) (x y : Fin n) :
    0 ≤ zBlockG c A B θ x y := by
  classical
  dsimp only [zBlockG]
  apply mul_nonneg
  · exact div_nonneg hc (pow_nonneg (Nat.cast_nonneg u) 3)
  · apply Finset.sum_nonneg; intro k _
    apply Finset.sum_nonneg; intro l _
    positivity

lemma zBlockF_nonneg {p n u : ℕ} [NeZero p] (c : ℝ) (hc : 0 ≤ c)
    (A : Fin n → ZMod p) (B : Fin u → ZMod p) (θ : ZMod p)
    (I : Finset (Fin n)) :
    0 ≤ zBlockF c A B θ I := by
  classical
  dsimp only [zBlockF]
  apply Finset.sum_nonneg; intro x _
  apply Finset.sum_nonneg; intro y _
  exact zBlockG_nonneg c hc A B θ x y

lemma zBlockG_self {p n u : ℕ} [NeZero p] (c : ℝ)
    (A : Fin n → ZMod p) (B : Fin u → ZMod p) (θ : ZMod p) (x : Fin n) :
    zBlockG c A B θ x x = 0 := by
  classical
  dsimp only [zBlockG]
  have hterm : ∀ k l : Fin u,
      (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        (((A x).val : ℝ) - ((A x).val : ℝ)) *
        (((B k).val : ℝ) - ((B l).val : ℝ))))) ^ 2 = 0 := by
    intro k l
    have h0 : (((A x).val : ℝ) - ((A x).val : ℝ)) = 0 := by ring
    rw [h0]
    ring_nf
    simp
  have hsum : (∑ k : Fin u, ∑ l : Fin u,
      (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        (((A x).val : ℝ) - ((A x).val : ℝ)) *
        (((B k).val : ℝ) - ((B l).val : ℝ))))) ^ 2) = 0 := by
    apply Finset.sum_eq_zero; intro k _
    apply Finset.sum_eq_zero; intro l _
    exact hterm k l
  rw [hsum, mul_zero]

lemma zBlockG_symm {p n u : ℕ} [NeZero p] (c : ℝ)
    (A : Fin n → ZMod p) (B : Fin u → ZMod p) (θ : ZMod p) (x y : Fin n) :
    zBlockG c A B θ x y = zBlockG c A B θ y x := by
  classical
  dsimp only [zBlockG]
  apply congrArg ((c / (u : ℝ) ^ 3) * ·)
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  have harg : Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        (((A y).val : ℝ) - ((A x).val : ℝ)) *
        (((B k).val : ℝ) - ((B l).val : ℝ))) =
      -(Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        (((A x).val : ℝ) - ((A y).val : ℝ)) *
        (((B k).val : ℝ) - ((B l).val : ℝ)))) := by ring
  rw [harg, Real.sin_neg]
  ring

lemma zBlockG_le_coeff {p n u : ℕ} [NeZero p] (c : ℝ) (hc : 0 ≤ c)
    (A : Fin n → ZMod p) (B : Fin u → ZMod p) (θ : ZMod p)
    (hu : 0 < u) (x y : Fin n) :
    zBlockG c A B θ x y ≤ c / (u : ℝ) := by
  classical
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  dsimp only [zBlockG]
  have hterm : ∀ k l : Fin u,
      (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        (((A x).val : ℝ) - ((A y).val : ℝ)) *
        (((B k).val : ℝ) - ((B l).val : ℝ))))) ^ 2 ≤ 1 := by
    intro k l
    have hsin : |Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        (((A x).val : ℝ) - ((A y).val : ℝ)) *
        (((B k).val : ℝ) - ((B l).val : ℝ))))| ≤ 1 := by
      exact Real.abs_sin_le_one _
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsin 2
    simpa [sq_abs] using hsq
  have hsum_le : (∑ k : Fin u, ∑ l : Fin u,
      (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        (((A x).val : ℝ) - ((A y).val : ℝ)) *
        (((B k).val : ℝ) - ((B l).val : ℝ))))) ^ 2) ≤
      ∑ k : Fin u, ∑ _l : Fin u, (1 : ℝ) := by
    apply Finset.sum_le_sum; intro k _
    apply Finset.sum_le_sum; intro l _
    exact hterm k l
  have hsum_const : (∑ k : Fin u, ∑ _l : Fin u, (1 : ℝ)) =
      (u : ℝ) * (u : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcoef_nn : 0 ≤ c / (u : ℝ) ^ 3 := div_nonneg hc (pow_nonneg huR.le 3)
  calc zBlockG c A B θ x y
      = (c / (u : ℝ) ^ 3) *
          (∑ k : Fin u, ∑ l : Fin u,
            (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
              (((A x).val : ℝ) - ((A y).val : ℝ)) *
              (((B k).val : ℝ) - ((B l).val : ℝ))))) ^ 2) := rfl
    _ ≤ (c / (u : ℝ) ^ 3) * ((u : ℝ) * (u : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hcoef_nn
          simpa only [hsum_const] using hsum_le
    _ = c / (u : ℝ) := by
          field_simp [huR.ne']

lemma zBlockF_insert {p n u : ℕ} [NeZero p] (c : ℝ)
    (A : Fin n → ZMod p) (B : Fin u → ZMod p) (θ : ZMod p)
    (R : Finset (Fin n)) (x : Fin n) (hx : x ∉ R) :
    zBlockF c A B θ (insert x R) =
      zBlockF c A B θ R +
        2 * ∑ z ∈ R, zBlockG c A B θ x z := by
  classical
  have hdiag := zBlockG_self c A B θ x
  have hsymm : ∀ z : Fin n, zBlockG c A B θ z x = zBlockG c A B θ x z :=
    fun z => zBlockG_symm c A B θ z x
  dsimp only [zBlockF]
  rw [Finset.sum_insert hx]
  have hinner : ∀ z : Fin n,
      (∑ w ∈ insert x R, zBlockG c A B θ z w) =
        zBlockG c A B θ z x + ∑ w ∈ R, zBlockG c A B θ z w := by
    intro z
    exact Finset.sum_insert hx
  rw [hinner x]
  simp only [hdiag, zero_add]
  have hrest : (∑ z ∈ R, ∑ w ∈ insert x R, zBlockG c A B θ z w) =
      ∑ z ∈ R, (zBlockG c A B θ z x +
        ∑ w ∈ R, zBlockG c A B θ z w) := by
    apply Finset.sum_congr rfl; intro z _
    exact hinner z
  rw [hrest, Finset.sum_add_distrib]
  have hsymm_sum : (∑ z ∈ R, zBlockG c A B θ z x) =
      ∑ z ∈ R, zBlockG c A B θ x z := by
    apply Finset.sum_congr rfl; intro z _
    exact hsymm z
  rw [hsymm_sum]
  ring

lemma zBlockF_replace {p n u : ℕ} [NeZero p] (c : ℝ)
    (A : Fin n → ZMod p) (B : Fin u → ZMod p) (θ : ZMod p)
    (I : Finset (Fin n)) (x y : Fin n) (hx : x ∈ I) (hy : y ∉ I) :
    let R := I.erase x
    zBlockF c A B θ I -
        zBlockF c A B θ (insert y R) =
      2 * ∑ z ∈ R, (zBlockG c A B θ x z - zBlockG c A B θ y z) := by
  classical
  intro R
  have hI : I = insert x R := (Finset.insert_erase hx).symm
  have hyR : y ∉ R := by
    intro hy'
    exact hy (Finset.mem_erase.mp hy').2
  have h1 := zBlockF_insert c A B θ R x (by
    simp only [R, Finset.mem_erase]
    intro h
    exact h.1 rfl)
  have h2 := zBlockF_insert c A B θ R y hyR
  rw [hI, h1, h2]
  calc zBlockF c A B θ R + 2 * ∑ z ∈ R, zBlockG c A B θ x z -
        (zBlockF c A B θ R + 2 * ∑ z ∈ R, zBlockG c A B θ y z)
      = 2 * ((∑ z ∈ R, zBlockG c A B θ x z) -
          (∑ z ∈ R, zBlockG c A B θ y z)) := by ring
    _ = 2 * ∑ z ∈ R, (zBlockG c A B θ x z - zBlockG c A B θ y z) := by
          rw [Finset.sum_sub_distrib]

noncomputable def zFourierExp {p u : ℕ} [NeZero p] (c : ℝ)
    (x b : Fin u → ℝ) (θ : ZMod p) : ℝ :=
  (c / (u : ℝ) ^ 3) *
    ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
      (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        (x i - x j) * (b k - b l)))) ^ 2

lemma zBlockF_eq_subseqU_sin {p n u : ℕ} [NeZero p] (c : ℝ)
    (A : Fin n → ZMod p) (B : Fin u → ZMod p) (θ : ZMod p)
    (I : Finset (Fin n)) (hI : I.card = u) :
    zBlockF c A B θ I =
      zFourierExp c
        (subseqU (fun i : Fin n => ((A i).val : ℝ)) u I)
        (fun k : Fin u => ((B k).val : ℝ)) θ := by
  classical
  let Xf : Fin n → ℝ := fun i => ((A i).val : ℝ)
  let X : Fin u → ℝ := subseqU Xf u I
  let F : ℝ → ℝ → ℝ := fun x y =>
    ∑ k : Fin u, ∑ l : Fin u,
      (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        (x - y) *
        (((B k).val : ℝ) - ((B l).val : ℝ))))) ^ 2
  have hsum_inner : (∑ x ∈ I, ∑ y ∈ I, F (Xf x) (Xf y)) =
      ∑ i : Fin u, ∑ j : Fin u, F (X i) (X j) := by
    exact (zlog_sum_subseqU₂ Xf I hI F).symm
  have hblock : zBlockF c A B θ I =
      (c / (u : ℝ) ^ 3) * ∑ x ∈ I, ∑ y ∈ I, F (Xf x) (Xf y) := by
    dsimp only [zBlockF, zBlockG, F, Xf]
    simp only [Finset.mul_sum]
  rw [hblock, hsum_inner]
  rfl

lemma zBlockF_le_roos_exponent {p n u : ℕ} [NeZero p]
    (c_R : ℝ) (hcR : 0 < c_R)
    (A : Fin n → ZMod p) (B : Fin u → ZMod p) (θ : ZMod p)
    (I : Finset (Fin n)) (hI : I.card = u) :
    zBlockF (c_R / Real.pi ^ 2) A B θ I ≤
      (c_R / (u : ℝ) ^ 3) *
        ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
          (distToInt (((θ.val : ℝ) / (p : ℝ)) *
            (subseqU (fun i : Fin n => ((A i).val : ℝ)) u I i -
              subseqU (fun i : Fin n => ((A i).val : ℝ)) u I j) *
            (((B k).val : ℝ) - ((B l).val : ℝ)))) ^ 2 := by
  classical
  have hpi2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hc := zBlockF_eq_subseqU_sin (c_R / Real.pi ^ 2) A B θ I hI
  rw [hc]
  dsimp only [zFourierExp]
  let xR : Fin u → ℝ := subseqU (fun i : Fin n => ((A i).val : ℝ)) u I
  let bR : Fin u → ℝ := fun k => ((B k).val : ℝ)
  have hsinle : ∀ i j k l : Fin u,
      (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        (xR i - xR j) * (bR k - bR l)))) ^ 2 ≤
      Real.pi ^ 2 *
        (distToInt (((θ.val : ℝ) / (p : ℝ)) *
          (xR i - xR j) * (bR k - bR l))) ^ 2 := by
    intro i j k l
    have h := zlog_abs_sin_pi_le_pi_dist
      (((θ.val : ℝ) / (p : ℝ)) *
        (xR i - xR j) * (bR k - bR l))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow] at hsq
    exact hsq
  have hsum_le : (∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
      (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        (xR i - xR j) * (bR k - bR l)))) ^ 2) ≤
      Real.pi ^ 2 * ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
        (distToInt (((θ.val : ℝ) / (p : ℝ)) *
          (xR i - xR j) * (bR k - bR l))) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro l _
    exact hsinle i j k l
  calc (c_R / Real.pi ^ 2 / (u : ℝ) ^ 3) *
        (∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
          (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (xR i - xR j) * (bR k - bR l)))) ^ 2)
      ≤ (c_R / Real.pi ^ 2 / (u : ℝ) ^ 3) *
          (Real.pi ^ 2 * ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
            (distToInt (((θ.val : ℝ) / (p : ℝ)) *
              (xR i - xR j) * (bR k - bR l))) ^ 2) := by
        apply mul_le_mul_of_nonneg_left hsum_le
        positivity
    _ = (c_R / (u : ℝ) ^ 3) *
        ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
          (distToInt (((θ.val : ℝ) / (p : ℝ)) *
            (xR i - xR j) * (bR k - bR l))) ^ 2 := by
        field_simp [hpi2.ne']

noncomputable def zCharPerm {u p : ℕ} [NeZero p]
    (x b : Fin u → ℝ) (θ : ZMod p) : ℂ :=
  (1 / ((Nat.factorial u : ℝ) : ℂ)) *
    ∑ σ : Equiv.Perm (Fin u),
      zExp (((θ.val : ℝ) / (p : ℝ)) *
        ∑ k : Fin u, x k * b (σ k))

lemma zCharPerm_norm_le_exp {u p : ℕ} [Fact p.Prime]
    (c_R : ℝ) (hcR : 0 < c_R)
    (hroos : ∀ (u' : ℕ), 2 ≤ u' →
      ∀ (x b : Fin u' → ℝ) (θ : ℝ),
        ‖(∑ σ : Equiv.Perm (Fin u'),
            Complex.exp (2 * Real.pi * Complex.I *
              (θ * ∑ k : Fin u', x k * b (σ k)))) /
          (Fintype.card (Equiv.Perm (Fin u')) : ℂ)‖ ≤
          Real.exp (-c_R / ((u' : ℝ) ^ 3) *
            ∑ i : Fin u', ∑ j : Fin u', ∑ k : Fin u', ∑ l : Fin u',
              (distToInt (θ * (x i - x j) * (b k - b l))) ^ 2))
    (x b : Fin u → ℝ) (hu2 : 2 ≤ u) (θ : ZMod p) :
    ‖zCharPerm x b θ‖ ≤ Real.exp (- zFourierExp (c_R / Real.pi ^ 2) x b θ) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let θr : ℝ := (θ.val : ℝ) / (p : ℝ)
  let μR : ℝ := ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
    (distToInt (θr * (x i - x j) * (b k - b l))) ^ 2
  have hchar_eq : zCharPerm x b θ =
      (∑ σ : Equiv.Perm (Fin u),
          Complex.exp (2 * Real.pi * Complex.I *
            (θr * ∑ k : Fin u, x k * b (σ k)))) /
        (Fintype.card (Equiv.Perm (Fin u)) : ℂ) := by
    unfold zCharPerm
    have hfac : (Fintype.card (Equiv.Perm (Fin u)) : ℂ) =
        ((Nat.factorial u : ℝ) : ℂ) := by
      rw [Fintype.card_perm, Fintype.card_fin]
      push_cast
      rfl
    rw [hfac]
    have hfacne : ((Nat.factorial u : ℝ) : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < (Nat.factorial u : ℝ) := by
        exact_mod_cast Nat.factorial_pos u
      exact_mod_cast hpos.ne'
    have hsum_eq : (∑ σ : Equiv.Perm (Fin u),
          zExp (((θ.val : ℝ) / (p : ℝ)) *
            ∑ k : Fin u, x k * b (σ k))) =
        ∑ σ : Equiv.Perm (Fin u),
          Complex.exp (2 * Real.pi * Complex.I *
            (θr * ∑ k : Fin u, x k * b (σ k))) := by
      apply Finset.sum_congr rfl; intro σ _
      unfold zExp
      congr 1
      dsimp only [θr]
      push_cast
      ring
    rw [hsum_eq]
    field_simp [hfacne]
  have hroos_app := hroos u hu2 x b θr
  have hnorm : ‖zCharPerm x b θ‖ ≤
      Real.exp (-c_R / (u : ℝ) ^ 3 * μR) := by
    rw [hchar_eq]
    simpa [μR, θr] using hroos_app
  have hpi2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hsinle : ∀ i j k l : Fin u,
      (Real.sin (Real.pi * (θr * (x i - x j) * (b k - b l)))) ^ 2 ≤
        Real.pi ^ 2 * (distToInt (θr * (x i - x j) * (b k - b l))) ^ 2 := by
    intro i j k l
    have h := zlog_abs_sin_pi_le_pi_dist (θr * (x i - x j) * (b k - b l))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow] at hsq
    exact hsq
  have hsum_le : (∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
      (Real.sin (Real.pi * (θr * (x i - x j) * (b k - b l)))) ^ 2) ≤
      Real.pi ^ 2 * μR := by
    dsimp only [μR]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro l _
    exact hsinle i j k l
  have hzexp_le : zFourierExp (c_R / Real.pi ^ 2) x b θ ≤
      c_R / (u : ℝ) ^ 3 * μR := by
    dsimp only [zFourierExp, θr] at *
    calc (c_R / Real.pi ^ 2 / (u : ℝ) ^ 3) *
          (∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
            (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
              (x i - x j) * (b k - b l)))) ^ 2)
        ≤ (c_R / Real.pi ^ 2 / (u : ℝ) ^ 3) * (Real.pi ^ 2 * μR) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            simpa [θr] using hsum_le
      _ = c_R / (u : ℝ) ^ 3 * μR := by
            field_simp [hpi2.ne']
  have hneg : - c_R / (u : ℝ) ^ 3 * μR ≤
      - zFourierExp (c_R / Real.pi ^ 2) x b θ := by
    have h1 := neg_le_neg hzexp_le
    ring_nf at h1 ⊢
    exact h1
  exact le_trans hnorm (Real.exp_le_exp.mpr hneg)

lemma zFourierExp_comm {p u : ℕ} [NeZero p] (c : ℝ)
    (x b : Fin u → ℝ) (θ : ZMod p) :
    zFourierExp c x b θ = zFourierExp c b x θ := by
  classical
  dsimp only [zFourierExp]
  apply congrArg ((c / (u : ℝ) ^ 3) * ·)
  let F : Fin u → Fin u → Fin u → Fin u → ℝ := fun i j k l =>
    (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
      (x i - x j) * (b k - b l)))) ^ 2
  have hswap : (∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
      F i j k l) =
      ∑ k : Fin u, ∑ l : Fin u, ∑ i : Fin u, ∑ j : Fin u, F i j k l := by
    calc (∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u, F i j k l)
        = ∑ i : Fin u, ∑ k : Fin u, ∑ j : Fin u, ∑ l : Fin u, F i j k l := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
      _ = ∑ k : Fin u, ∑ i : Fin u, ∑ j : Fin u, ∑ l : Fin u, F i j k l := by
          rw [Finset.sum_comm]
      _ = ∑ k : Fin u, ∑ i : Fin u, ∑ l : Fin u, ∑ j : Fin u, F i j k l := by
          apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
      _ = ∑ k : Fin u, ∑ l : Fin u, ∑ i : Fin u, ∑ j : Fin u, F i j k l := by
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_comm]
  rw [hswap]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  dsimp only [F]
  congr 2
  ring

noncomputable def permAtomProbFp {u p : ℕ}
    (w x : Fin u → ZMod p) (xp : ZMod p) : ℝ :=
  (((Finset.univ : Finset (Equiv.Perm (Fin u))).filter
      fun σ : Equiv.Perm (Fin u) => ∑ k : Fin u, w k * x (σ k) = xp).card : ℝ) /
    (Nat.factorial u : ℝ)

lemma permAtomProbFp_le_fourier {u p : ℕ} [Fact p.Prime]
    (c_R : ℝ) (hcR : 0 < c_R)
    (hroos : ∀ (u' : ℕ), 2 ≤ u' →
      ∀ (x b : Fin u' → ℝ) (θ : ℝ),
        ‖(∑ σ : Equiv.Perm (Fin u'),
            Complex.exp (2 * Real.pi * Complex.I *
              (θ * ∑ k : Fin u', x k * b (σ k)))) /
          (Fintype.card (Equiv.Perm (Fin u')) : ℂ)‖ ≤
          Real.exp (-c_R / ((u' : ℝ) ^ 3) *
            ∑ i : Fin u', ∑ j : Fin u', ∑ k : Fin u', ∑ l : Fin u',
              (distToInt (θ * (x i - x j) * (b k - b l))) ^ 2))
    (w x : Fin u → ZMod p) (hu : 2 ≤ u) (xp : ZMod p) :
    permAtomProbFp w x xp ≤
      (1 / (p : ℝ)) * ∑ θ : ZMod p,
        Real.exp (- zFourierExp (c_R / Real.pi ^ 2)
          (fun k : Fin u => ((x k).val : ℝ))
          (fun k : Fin u => ((w k).val : ℝ)) θ) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hfacpos : (0 : ℝ) < (Nat.factorial u : ℝ) := by
    exact_mod_cast Nat.factorial_pos u
  have hfacC : (((Nat.factorial u : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast hfacpos.ne'
  have hfacne : (Nat.factorial u : ℝ) ≠ 0 := hfacpos.ne'
  let Smod : Equiv.Perm (Fin u) → ZMod p := fun σ =>
    ∑ k : Fin u, w k * x (σ k)
  let Sint : Equiv.Perm (Fin u) → ℤ := fun σ =>
    ∑ k : Fin u, ((w k).val : ℤ) * ((x (σ k)).val : ℤ)
  have hSint_cast : ∀ σ, ((Sint σ : ℤ) : ZMod p) = Smod σ := by
    intro σ
    dsimp only [Sint, Smod]
    push_cast
    apply Finset.sum_congr rfl; intro k _
    rw [ZMod.natCast_zmod_val (w k), ZMod.natCast_zmod_val (x (σ k))]
  let t : ℤ := (xp.val : ℤ)
  have ht_cast : ((t : ℤ) : ZMod p) = xp := by
    dsimp only [t]
    push_cast
    exact ZMod.natCast_zmod_val xp
  have hterm : ∀ σ : Equiv.Perm (Fin u),
      (if Smod σ = xp then (1 : ℂ) else 0) =
        (1 / (p : ℂ)) * ∑ θ : ZMod p,
          zExp (-(((θ.val : ℝ) / (p : ℝ)) * (t : ℝ))) *
            zExp (((θ.val : ℝ) / (p : ℝ)) * ((Sint σ : ℤ) : ℝ)) := by
    intro σ
    have hprod : ∀ θ : ZMod p,
        zExp (-(((θ.val : ℝ) / (p : ℝ)) * (t : ℝ))) *
          zExp (((θ.val : ℝ) / (p : ℝ)) * ((Sint σ : ℤ) : ℝ)) =
        zExp (((θ.val : ℝ) / (p : ℝ)) * (((Sint σ - t : ℤ)) : ℝ)) := by
      intro θ
      rw [← zExp_add]
      congr 1
      push_cast
      ring
    have hsum : (∑ θ : ZMod p,
        zExp (-(((θ.val : ℝ) / (p : ℝ)) * (t : ℝ))) *
          zExp (((θ.val : ℝ) / (p : ℝ)) * ((Sint σ : ℤ) : ℝ))) =
        if (p : ℤ) ∣ (Sint σ - t) then (p : ℂ) else 0 := by
      rw [Finset.sum_congr rfl (fun θ _ => hprod θ)]
      exact zlog_zmod_orthogonality p (Sint σ - t)
    rw [hsum]
    have hiff : ((p : ℤ) ∣ (Sint σ - t)) ↔ Smod σ = xp := by
      constructor
      · intro hdvd
        have hzero : (((Sint σ - t : ℤ) : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (Sint σ - t) p).mpr hdvd
        push_cast at hzero
        rw [hSint_cast σ, ht_cast] at hzero
        exact sub_eq_zero.mp hzero
      · intro heq
        have hzero : (((Sint σ - t : ℤ) : ℤ) : ZMod p) = 0 := by
          push_cast
          rw [hSint_cast σ, ht_cast, heq, sub_self]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (Sint σ - t) p).mp hzero
    rw [if_congr hiff rfl rfl]
    split_ifs with heq
    · have hPC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp [hpR.ne', hPC]
    · ring
  have hperm_eq : permAtomProbFp w x xp =
      (1 / (Nat.factorial u : ℝ)) *
        ∑ σ : Equiv.Perm (Fin u), (if Smod σ = xp then (1 : ℝ) else 0) := by
    unfold permAtomProbFp
    have hfilter : (Finset.univ.filter fun σ : Equiv.Perm (Fin u) =>
        ∑ k : Fin u, w k * x (σ k) = xp) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin u) => Smod σ = xp := by
      apply Finset.filter_congr
      intro σ _
      rfl
    rw [hfilter, ← Finset.sum_boole (R := ℝ)
      (p := fun σ : Equiv.Perm (Fin u) => Smod σ = xp) (Finset.univ),
      div_eq_mul_inv, one_div]
    ring
  have hcomplex : (((permAtomProbFp w x xp : ℝ)) : ℂ) =
      (1 / (p : ℂ)) * ∑ θ : ZMod p,
        zExp (-(((θ.val : ℝ) / (p : ℝ)) * (t : ℝ))) *
          zCharPerm (fun k : Fin u => ((w k).val : ℝ))
            (fun k : Fin u => ((x k).val : ℝ)) θ := by
    rw [hperm_eq]
    have hcast1 : (((1 / (Nat.factorial u : ℝ)) *
        ∑ σ : Equiv.Perm (Fin u), (if Smod σ = xp then (1 : ℝ) else 0) : ℝ) : ℂ) =
        (1 / ((Nat.factorial u : ℝ) : ℂ)) *
          ∑ σ : Equiv.Perm (Fin u), (if Smod σ = xp then (1 : ℂ) else 0) := by
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      split_ifs <;> simp
    rw [hcast1]
    have hstep2 : (∑ σ : Equiv.Perm (Fin u),
          (if Smod σ = xp then (1 : ℂ) else 0)) =
        (1 / (p : ℂ)) * ∑ σ : Equiv.Perm (Fin u), ∑ θ : ZMod p,
          zExp (-(((θ.val : ℝ) / (p : ℝ)) * (t : ℝ))) *
            zExp (((θ.val : ℝ) / (p : ℝ)) * ((Sint σ : ℤ) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      exact hterm σ
    rw [hstep2]
    rw [Finset.sum_comm]
    have hc : (∑ θ : ZMod p, ∑ σ : Equiv.Perm (Fin u),
        zExp (-(((θ.val : ℝ) / (p : ℝ)) * (t : ℝ))) *
          zExp (((θ.val : ℝ) / (p : ℝ)) * ((Sint σ : ℤ) : ℝ))) =
        ∑ θ : ZMod p, zExp (-(((θ.val : ℝ) / (p : ℝ)) * (t : ℝ))) *
          (∑ σ : Equiv.Perm (Fin u),
            zExp (((θ.val : ℝ) / (p : ℝ)) * ((Sint σ : ℤ) : ℝ))) := by
      apply Finset.sum_congr rfl
      intro θ _
      rw [Finset.mul_sum]
    rw [hc]
    have hchar_eq : ∀ θ : ZMod p,
        zCharPerm (fun k : Fin u => ((w k).val : ℝ))
          (fun k : Fin u => ((x k).val : ℝ)) θ =
        (1 / ((Nat.factorial u : ℝ) : ℂ)) *
          ∑ σ : Equiv.Perm (Fin u),
            zExp (((θ.val : ℝ) / (p : ℝ)) * ((Sint σ : ℤ) : ℝ)) := by
      intro θ
      unfold zCharPerm
      congr 1
      apply Finset.sum_congr rfl; intro σ _
      congr 1
      dsimp only [Sint]
      push_cast
      rfl
    let A : ℂ := ∑ θ : ZMod p,
      zExp (-(((θ.val : ℝ) / (p : ℝ)) * (t : ℝ))) *
        ∑ σ : Equiv.Perm (Fin u),
          zExp (((θ.val : ℝ) / (p : ℝ)) * ((Sint σ : ℤ) : ℝ))
    have hRHS : (1 / (p : ℂ)) * ∑ θ : ZMod p,
          zExp (-(((θ.val : ℝ) / (p : ℝ)) * (t : ℝ))) *
            zCharPerm (fun k : Fin u => ((w k).val : ℝ))
              (fun k : Fin u => ((x k).val : ℝ)) θ =
        (1 / (p : ℂ)) * ((1 / ((Nat.factorial u : ℝ) : ℂ)) * A) := by
      congr 1
      dsimp only [A]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro θ _
      rw [hchar_eq θ]
      ring
    rw [hRHS]
    ring
  have hnormL : ‖(((permAtomProbFp w x xp : ℝ)) : ℂ)‖ =
      permAtomProbFp w x xp := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg]
    · unfold permAtomProbFp
      positivity
  rw [← hnormL, hcomplex]
  have hpnorm : ‖(1 / (p : ℂ))‖ = 1 / (p : ℝ) := by
    rw [one_div, norm_inv, Complex.norm_natCast]
    norm_num
  rw [norm_mul, hpnorm]
  have hchar_bound : ∀ θ : ZMod p,
      ‖zCharPerm (fun k : Fin u => ((w k).val : ℝ))
        (fun k : Fin u => ((x k).val : ℝ)) θ‖ ≤
      Real.exp (- zFourierExp (c_R / Real.pi ^ 2)
        (fun k : Fin u => ((w k).val : ℝ))
        (fun k : Fin u => ((x k).val : ℝ)) θ) :=
    fun θ => zCharPerm_norm_le_exp c_R hcR hroos _ _ hu θ
  calc (1 / (p : ℝ)) *
        ‖∑ θ : ZMod p,
          zExp (-(((θ.val : ℝ) / (p : ℝ)) * (t : ℝ))) *
            zCharPerm (fun k : Fin u => ((w k).val : ℝ))
              (fun k : Fin u => ((x k).val : ℝ)) θ‖
      ≤ (1 / (p : ℝ)) * ∑ θ : ZMod p,
          ‖zExp (-(((θ.val : ℝ) / (p : ℝ)) * (t : ℝ))) *
            zCharPerm (fun k : Fin u => ((w k).val : ℝ))
              (fun k : Fin u => ((x k).val : ℝ)) θ‖ := by
        apply mul_le_mul_of_nonneg_left (norm_sum_le _ _)
        positivity
    _ = (1 / (p : ℝ)) * ∑ θ : ZMod p,
          ‖zCharPerm (fun k : Fin u => ((w k).val : ℝ))
            (fun k : Fin u => ((x k).val : ℝ)) θ‖ := by
        congr 1
        apply Finset.sum_congr rfl; intro θ _
        rw [norm_mul, zExp_norm, one_mul]
    _ ≤ (1 / (p : ℝ)) * ∑ θ : ZMod p,
          Real.exp (- zFourierExp (c_R / Real.pi ^ 2)
            (fun k : Fin u => ((w k).val : ℝ))
            (fun k : Fin u => ((x k).val : ℝ)) θ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun θ _ => hchar_bound θ)
    _ = (1 / (p : ℝ)) * ∑ θ : ZMod p,
          Real.exp (- zFourierExp (c_R / Real.pi ^ 2)
            (fun k : Fin u => ((x k).val : ℝ))
            (fun k : Fin u => ((w k).val : ℝ)) θ) := by
        apply congrArg ((1 / (p : ℝ)) * ·)
        apply Finset.sum_congr rfl; intro θ _
        rw [zFourierExp_comm]

lemma subring_permSum_mem {u : ℕ} (S : Finset ℝ)
    (w x : Fin u → ℝ) (hw : ∀ k, w k ∈ S) (hx : ∀ k, x k ∈ S)
    (σ : Equiv.Perm (Fin u)) :
    permSum w x σ ∈ Subring.closure (S : Set ℝ) := by
  classical
  unfold permSum
  apply Subring.sum_mem
  intro k _
  apply Subring.mul_mem
  · exact Subring.subset_closure (by simpa using hw k)
  · exact Subring.subset_closure (by simpa using hx (σ k))

lemma ringHom_permSum_eq {u p : ℕ} (S : Finset ℝ)
    (φ : Subring.closure (S : Set ℝ) →+* ZMod p)
    (w x : Fin u → ℝ) (hw : ∀ k, w k ∈ S) (hx : ∀ k, x k ∈ S)
    (σ : Equiv.Perm (Fin u)) :
    φ ⟨permSum w x σ, subring_permSum_mem S w x hw hx σ⟩ =
      ∑ k : Fin u,
        φ ⟨w k, Subring.subset_closure (by simpa using hw k)⟩ *
          φ ⟨x (σ k), Subring.subset_closure (by simpa using hx (σ k))⟩ := by
  classical
  have hsum : (∑ k : Fin u,
        ⟨w k, Subring.subset_closure (by simpa using hw k)⟩ *
          ⟨x (σ k), Subring.subset_closure (by simpa using hx (σ k))⟩ :
            Subring.closure (S : Set ℝ)) =
      ⟨permSum w x σ, subring_permSum_mem S w x hw hx σ⟩ := by
    apply Subtype.ext
    let s := Subring.closure (S : Set ℝ)
    change (Subring.subtype s) (∑ k : Fin u,
      (⟨w k, Subring.subset_closure (by simpa using hw k)⟩ : s) *
        ⟨x (σ k), Subring.subset_closure (by simpa using hx (σ k))⟩) =
      permSum w x σ
    rw [map_sum]
    unfold permSum
    apply Finset.sum_congr rfl; intro k _
    rw [map_mul]
    rfl
  rw [← hsum, map_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [map_mul]

lemma permAtomProb_le_mod_atom {u p : ℕ} (S : Finset ℝ)
    (φ : Subring.closure (S : Set ℝ) →+* ZMod p)
    (w x : Fin u → ℝ) (hw : ∀ k, w k ∈ S) (hx : ∀ k, x k ∈ S)
    (y : ℝ) (σ0 : Equiv.Perm (Fin u)) (hy : permSum w x σ0 = y) :
    let wP : Fin u → ZMod p := fun k =>
      φ ⟨w k, Subring.subset_closure (by simpa using hw k)⟩
    let xP : Fin u → ZMod p := fun k =>
      φ ⟨x k, Subring.subset_closure (by simpa using hx k)⟩
    permAtomProb w x y ≤
      permAtomProbFp wP xP (∑ k : Fin u, wP k * xP (σ0 k)) := by
  classical
  let wP : Fin u → ZMod p := fun k =>
    φ ⟨w k, Subring.subset_closure (by simpa using hw k)⟩
  let xP : Fin u → ZMod p := fun k =>
    φ ⟨x k, Subring.subset_closure (by simpa using hx k)⟩
  let F : Finset (Equiv.Perm (Fin u)) :=
    (Finset.univ : Finset (Equiv.Perm (Fin u))).filter
      fun σ => permSum w x σ = y
  let G : Finset (Equiv.Perm (Fin u)) :=
    (Finset.univ : Finset (Equiv.Perm (Fin u))).filter
      fun σ => ∑ k : Fin u, wP k * xP (σ k) =
        ∑ k : Fin u, wP k * xP (σ0 k)
  have hFG : F ⊆ G := by
    intro σ hσ
    simp only [F, G, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    have hsum_eq : permSum w x σ = permSum w x σ0 := by
      rw [hσ, hy]
    have hsub : (⟨permSum w x σ,
          subring_permSum_mem S w x hw hx σ⟩ :
          Subring.closure (S : Set ℝ)) =
        ⟨permSum w x σ0, subring_permSum_mem S w x hw hx σ0⟩ := by
      apply Subtype.ext
      exact hsum_eq
    have hmap := congrArg φ hsub
    have h1 := ringHom_permSum_eq S φ w x hw hx σ
    have h2 := ringHom_permSum_eq S φ w x hw hx σ0
    rw [h1, h2] at hmap
    simpa only [wP, xP] using hmap
  have hcard : F.card ≤ G.card := Finset.card_le_card hFG
  have hfacpos : (0 : ℝ) < (Nat.factorial u : ℝ) := by
    exact_mod_cast Nat.factorial_pos u
  unfold permAtomProb permAtomProbFp
  have hcardR : (F.card : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hcardR hfacpos.le

noncomputable def zMapVal {p : ℕ} (S : Finset ℝ)
    (φ : Subring.closure (S : Set ℝ) →+* ZMod p) (r : ℝ) (hr : r ∈ S) : ZMod p :=
  φ ⟨r, Subring.subset_closure (by simpa using hr)⟩

lemma permAtomProb_le_fourier_of_hom {u p : ℕ} [Fact p.Prime]
    (S : Finset ℝ) (φ : Subring.closure (S : Set ℝ) →+* ZMod p)
    (w x : Fin u → ℝ) (hw : ∀ k, w k ∈ S) (hx : ∀ k, x k ∈ S)
    (hu : 2 ≤ u)
    (c_R : ℝ) (hcR : 0 < c_R)
    (hroos : ∀ (u' : ℕ), 2 ≤ u' →
      ∀ (x b : Fin u' → ℝ) (θ : ℝ),
        ‖(∑ σ : Equiv.Perm (Fin u'),
            Complex.exp (2 * Real.pi * Complex.I *
              (θ * ∑ k : Fin u', x k * b (σ k)))) /
          (Fintype.card (Equiv.Perm (Fin u')) : ℂ)‖ ≤
          Real.exp (-c_R / ((u' : ℝ) ^ 3) *
            ∑ i : Fin u', ∑ j : Fin u', ∑ k : Fin u', ∑ l : Fin u',
              (distToInt (θ * (x i - x j) * (b k - b l))) ^ 2))
    (y : ℝ) (hpos : 0 < permAtomProb w x y) :
    permAtomProb w x y ≤
      (1 / (p : ℝ)) * ∑ θ : ZMod p,
        Real.exp (- zFourierExp (c_R / Real.pi ^ 2)
          (fun k : Fin u => ((zMapVal S φ (x k) (hx k)).val : ℝ))
          (fun k : Fin u => ((zMapVal S φ (w k) (hw k)).val : ℝ)) θ) := by
  classical
  let wP : Fin u → ZMod p := fun k => zMapVal S φ (w k) (hw k)
  let xP : Fin u → ZMod p := fun k => zMapVal S φ (x k) (hx k)
  have hFpos : 0 < ((Finset.univ : Finset (Equiv.Perm (Fin u))).filter
      fun σ : Equiv.Perm (Fin u) => permSum w x σ = y).card := by
    unfold permAtomProb at hpos
    have hfacpos : (0 : ℝ) < (Nat.factorial u : ℝ) := by
      exact_mod_cast Nat.factorial_pos u
    have hcpos : 0 < ((((Finset.univ : Finset (Equiv.Perm (Fin u))).filter
        fun σ : Equiv.Perm (Fin u) => permSum w x σ = y).card : ℕ) : ℝ) := by
      by_contra hnot
      have hle : ((((Finset.univ : Finset (Equiv.Perm (Fin u))).filter
          fun σ : Equiv.Perm (Fin u) => permSum w x σ = y).card : ℕ) : ℝ) ≤ 0 := by
        exact le_of_not_gt hnot
      have hnonneg : (0 : ℝ) ≤ ((((Finset.univ : Finset (Equiv.Perm (Fin u))).filter
          fun σ : Equiv.Perm (Fin u) => permSum w x σ = y).card : ℕ) : ℝ) := by
        positivity
      have hzero : ((((Finset.univ : Finset (Equiv.Perm (Fin u))).filter
          fun σ : Equiv.Perm (Fin u) => permSum w x σ = y).card : ℕ) : ℝ) = 0 :=
        le_antisymm hle hnonneg
      rw [hzero] at hpos
      simp at hpos
    exact_mod_cast hcpos
  obtain ⟨σ0, hσ0⟩ := Finset.card_pos.mp hFpos
  have hσ0eq : permSum w x σ0 = y := (Finset.mem_filter.mp hσ0).2
  have h1 := permAtomProb_le_mod_atom S φ w x hw hx y σ0 hσ0eq
  have h2 := permAtomProbFp_le_fourier c_R hcR hroos wP xP hu
    (∑ k : Fin u, wP k * xP (σ0 k))
  refine le_trans h1 ?_
  simpa only [wP, xP, zMapVal] using h2

lemma image_perm_mul_swap_eq_of_mem_iff {n : ℕ} (J : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) (hij : i ∈ J ↔ j ∈ J) :
    J.image (σ * Equiv.swap i j) = J.image σ := by
  classical
  apply Finset.ext
  intro y
  constructor
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    apply Finset.mem_image.mpr
    let k' : Fin n := Equiv.swap i j k
    have hk' : k' ∈ J := by
      dsimp only [k']
      by_cases hki : k = i
      · subst hki
        rw [Equiv.swap_apply_left]
        exact hij.mp hk
      · by_cases hkj : k = j
        · subst hkj
          rw [Equiv.swap_apply_right]
          exact hij.mpr hk
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          exact hk
    refine ⟨k', hk', ?_⟩
    dsimp only [k']
    rw [Equiv.Perm.mul_apply]
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    apply Finset.mem_image.mpr
    let l : Fin n := Equiv.swap i j k
    have hl : l ∈ J := by
      dsimp only [l]
      by_cases hki : k = i
      · subst hki
        rw [Equiv.swap_apply_left]
        exact hij.mp hk
      · by_cases hkj : k = j
        · subst hkj
          rw [Equiv.swap_apply_right]
          exact hij.mpr hk
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          exact hk
    refine ⟨l, hl, ?_⟩
    dsimp only [l]
    rw [Equiv.Perm.mul_apply]
    simp

lemma image_perm_mul_swap_eq_insert_erase {n : ℕ} (J : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (i j : Fin n)
    (hi : i ∈ J) (hj : j ∉ J) :
    J.image (σ * Equiv.swap i j) =
      insert (σ j) ((J.image σ).erase (σ i)) := by
  classical
  apply Finset.ext
  intro y
  constructor
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    by_cases hki : k = i
    · subst hki
      rw [Finset.mem_insert]
      left
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    · have hkj : k ≠ j := by
        intro h
        exact hj (h ▸ hk)
      rw [Finset.mem_insert]
      right
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_image.mpr ⟨k, hk, ?_⟩⟩
      · intro hEq
        have hswap : (σ * Equiv.swap i j) k = σ k := by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
        have hEk : σ k = σ i := by
          rw [← hswap]
          exact hEq
        apply hki
        exact σ.injective hEk
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
  · intro hy
    rw [Finset.mem_insert, Finset.mem_erase] at hy
    rcases hy with hEq | ⟨hne, himg⟩
    · apply Finset.mem_image.mpr
      refine ⟨i, hi, ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hEq]
    · rcases Finset.mem_image.mp himg with ⟨k, hk, rfl⟩
      have hki : k ≠ i := by
        intro h
        subst h
        exact hne rfl
      have hkj : k ≠ j := by
        intro h
        exact hj (h ▸ hk)
      apply Finset.mem_image.mpr
      refine ⟨k, hk, ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]

lemma zBlockF_avg_exp_le {p n u : ℕ} [NeZero p]
    (c : ℝ) (hc : 0 < c)
    (A : Fin n → ZMod p) (B : Fin u → ZMod p) (θ : ZMod p)
    (J : Finset (Fin n)) (hJ : J.card = u) (hn : 2 ≤ n) (hu : 2 ≤ u) :
    let κ : ℝ := Real.exp (-(4 * (Real.exp (2 * c) - 1)))
    (1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          Real.exp (- zBlockF c A B θ I)) ≤
      Real.exp (- κ * ((1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          zBlockF c A B θ I))) := by
  classical
  have hnpos : 0 < n := by omega
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hc_nn : 0 ≤ c := le_of_lt hc
  let κ : ℝ := Real.exp (-(4 * (Real.exp (2 * c) - 1)))
  have hκpos : 0 < κ := Real.exp_pos _
  let G : Fin n → Fin n → ℝ := fun x y => zBlockG c A B θ x y
  have hG_nonneg : ∀ x y, 0 ≤ G x y := fun x y => zBlockG_nonneg c hc_nn A B θ x y
  have hG_symm : ∀ x y, G x y = G y x := fun x y => zBlockG_symm c A B θ x y
  have hG_self : ∀ x, G x x = 0 := fun x => zBlockG_self c A B θ x
  have hG_le : ∀ x y, G x y ≤ c / (u : ℝ) :=
    fun x y => zBlockG_le_coeff c hc_nn A B θ (by omega : 0 < u) x y
  let I : Equiv.Perm (Fin n) → Finset (Fin n) := fun σ => J.image σ
  let f : Equiv.Perm (Fin n) → ℝ := fun σ => zBlockF c A B θ (I σ)
  let w : Equiv.Perm (Fin n) → Fin n → ℝ := fun σ t =>
    if t ∈ J then
      2 * ∑ z ∈ (I σ).erase (σ t), G (σ t) z
    else 0
  have hf_nonneg : ∀ σ, 0 ≤ f σ := fun σ =>
    zBlockF_nonneg c hc_nn A B θ (I σ)
  have hw_nonneg : ∀ σ t, 0 ≤ w σ t := by
    intro σ t
    dsimp only [w]
    split_ifs with ht
    · apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg; intro z _
      exact hG_nonneg _ _
    · rfl
  have hw_le : ∀ σ t, w σ t ≤ 2 * c := by
    intro σ t
    dsimp only [w]
    split_ifs with ht
    · have hmem : σ t ∈ I σ :=
        Finset.mem_image.mpr ⟨t, ht, rfl⟩
      have hsum_le1 : (∑ z ∈ (I σ).erase (σ t), G (σ t) z) ≤
          ∑ z ∈ I σ, G (σ t) z := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.erase_subset _ _
        · intro z hz hznot
          exact hG_nonneg _ _
      have hsum_le2 : (∑ z ∈ I σ, G (σ t) z) ≤
          ∑ _z ∈ I σ, (c / (u : ℝ)) := by
        apply Finset.sum_le_sum; intro z _
        exact hG_le _ _
      have hcardI : (I σ).card = u := by
        dsimp only [I]
        rw [Finset.card_image_of_injective _ σ.injective, hJ]
      have hsum_const : (∑ _z ∈ I σ, (c / (u : ℝ))) = c := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardI]
        field_simp [huR.ne']
      have hsum_le_c : (∑ z ∈ (I σ).erase (σ t), G (σ t) z) ≤ c := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le_c (by norm_num : (0 : ℝ) ≤ 2)
      simpa using hmul
    · linarith [hc]
  have hw_sum : ∀ σ, (∑ t : Fin n, w σ t) = 2 * f σ := by
    intro σ
    let Iσ : Finset (Fin n) := I σ
    have hIcard : Iσ.card = u := by
      dsimp only [Iσ, I]
      rw [Finset.card_image_of_injective _ σ.injective, hJ]
    have hsum_if : (∑ t : Fin n, w σ t) =
        ∑ t ∈ J, 2 * ∑ z ∈ Iσ.erase (σ t), G (σ t) z := by
      dsimp only [w, Iσ]
      rw [← Finset.sum_filter]
      congr 1
      ext t
      simp
    rw [hsum_if]
    have hinner_eq : ∀ t ∈ J,
        (∑ z ∈ Iσ.erase (σ t), G (σ t) z) =
          ∑ z ∈ Iσ, G (σ t) z := by
      intro t ht
      have hmem : σ t ∈ Iσ := by
        dsimp only [Iσ, I]
        exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
      calc (∑ z ∈ Iσ.erase (σ t), G (σ t) z)
          = G (σ t) (σ t) + ∑ z ∈ Iσ.erase (σ t), G (σ t) z := by
              rw [hG_self, zero_add]
        _ = ∑ z ∈ Iσ, G (σ t) z :=
              Finset.add_sum_erase Iσ (fun z => G (σ t) z) hmem
    calc (∑ t ∈ J, 2 * ∑ z ∈ Iσ.erase (σ t), G (σ t) z)
        = 2 * ∑ t ∈ J, ∑ z ∈ Iσ.erase (σ t), G (σ t) z := by
            rw [Finset.mul_sum]
      _ = 2 * ∑ t ∈ J, ∑ z ∈ Iσ, G (σ t) z := by
            apply congrArg ((2 : ℝ) * ·)
            apply Finset.sum_congr rfl
            intro t ht
            exact hinner_eq t ht
      _ = 2 * ∑ x ∈ Iσ, ∑ z ∈ Iσ, G x z := by
            apply congrArg ((2 : ℝ) * ·)
            rw [Finset.sum_image (fun a _ b _ h => σ.injective h)]
      _ = 2 * f σ := rfl
  -- jump estimate
  have hjump_w : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n),
      max 0 (f σ - f (σ * Equiv.swap i j)) ≤ w σ i + w σ j := by
    intro σ i j
    by_cases hij : (i ∈ J ↔ j ∈ J)
    · have himg : I (σ * Equiv.swap i j) = I σ :=
        image_perm_mul_swap_eq_of_mem_iff J σ i j hij
      have hdiff0 : f (σ * Equiv.swap i j) = f σ := by
        simpa only [f] using
          congrArg (fun S : Finset (Fin n) => zBlockF c A B θ S) himg
      rw [hdiff0, sub_self, max_self]
      exact add_nonneg (hw_nonneg σ i) (hw_nonneg σ j)
    · have hcases : (i ∈ J ∧ j ∉ J) ∨ (j ∈ J ∧ i ∉ J) := by
        by_cases hi : i ∈ J
        · have hj : j ∉ J := by
            intro hj
            exact hij ⟨fun _ => hj, fun _ => hi⟩
          exact Or.inl ⟨hi, hj⟩
        · have hj : j ∈ J := by
            by_contra hj
            exact hij ⟨fun hi' => (hi hi').elim, fun hj' => (hj hj').elim⟩
          exact Or.inr ⟨hj, hi⟩
      rcases hcases with ⟨hi, hj⟩ | ⟨hj, hi⟩
      · let x : Fin n := σ i
        let y : Fin n := σ j
        have hx : x ∈ I σ := by
          dsimp only [x, I]
          exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
        have hy : y ∉ I σ := by
          intro hy'
          rcases Finset.mem_image.mp hy' with ⟨k, hk, hEq⟩
          have hkj : k = j := σ.injective hEq
          exact hj (hkj ▸ hk)
        have himg : I (σ * Equiv.swap i j) =
            insert y ((I σ).erase x) := by
          dsimp only [I, x, y]
          exact image_perm_mul_swap_eq_insert_erase J σ i j hi hj
        have hf' : f (σ * Equiv.swap i j) =
            zBlockF c A B θ (insert y ((I σ).erase x)) := by
          simpa only [f] using
            congrArg (fun S : Finset (Fin n) => zBlockF c A B θ S) himg
        have hreplace := zBlockF_replace c A B θ (I σ) x y hx hy
        dsimp only at hreplace
        have hdiff_le : f σ - f (σ * Equiv.swap i j) ≤
            w σ i := by
          rw [hf']
          change zBlockF c A B θ (I σ) -
              zBlockF c A B θ (insert y ((I σ).erase x)) ≤ w σ i
          rw [hreplace]
          have hsum_le : (∑ z ∈ (I σ).erase x,
              (G x z - G y z)) ≤ ∑ z ∈ (I σ).erase x, G x z := by
            apply Finset.sum_le_sum; intro z _
            have hyz : 0 ≤ G y z := hG_nonneg y z
            linarith
          have hwEq : w σ i = 2 * ∑ z ∈ (I σ).erase x, G x z := by
            dsimp only [w]
            rw [if_pos hi]
          rw [hwEq]
          exact mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2)
        have hwj0 : w σ j = 0 := by
          dsimp only [w]
          rw [if_neg hj]
        have hdiff_le2 : f σ - f (σ * Equiv.swap i j) ≤
            w σ i + w σ j := by
          rw [hwj0, add_zero]
          exact hdiff_le
        have h0 : 0 ≤ w σ i + w σ j :=
          add_nonneg (hw_nonneg σ i) (hw_nonneg σ j)
        exact max_le h0 hdiff_le2
      · let x : Fin n := σ j
        let y : Fin n := σ i
        have hx : x ∈ I σ := by
          dsimp only [x, I]
          exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
        have hy : y ∉ I σ := by
          intro hy'
          rcases Finset.mem_image.mp hy' with ⟨k, hk, hEq⟩
          have hki : k = i := σ.injective hEq
          exact hi (hki ▸ hk)
        have himg : I (σ * Equiv.swap i j) =
            insert y ((I σ).erase x) := by
          have himg' : J.image (σ * Equiv.swap j i) =
              insert (σ i) ((J.image σ).erase (σ j)) :=
            image_perm_mul_swap_eq_insert_erase J σ j i hj hi
          have hswap_eq : Equiv.swap i j = Equiv.swap j i := by
            ext k
            by_cases hki : k = i
            · subst hki; simp
            · by_cases hkj : k = j
              · subst hkj; simp
              · simp [Equiv.swap_apply_of_ne_of_ne hki hkj,
                    Equiv.swap_apply_of_ne_of_ne hkj hki]
          dsimp only [I, x, y]
          rw [hswap_eq]
          exact himg'
        have hf' : f (σ * Equiv.swap i j) =
            zBlockF c A B θ (insert y ((I σ).erase x)) := by
          simpa only [f] using
            congrArg (fun S : Finset (Fin n) => zBlockF c A B θ S) himg
        have hreplace := zBlockF_replace c A B θ (I σ) x y hx hy
        dsimp only at hreplace
        have hdiff_le : f σ - f (σ * Equiv.swap i j) ≤
            w σ j := by
          rw [hf']
          change zBlockF c A B θ (I σ) -
              zBlockF c A B θ (insert y ((I σ).erase x)) ≤ w σ j
          rw [hreplace]
          have hsum_le : (∑ z ∈ (I σ).erase x,
              (G x z - G y z)) ≤ ∑ z ∈ (I σ).erase x, G x z := by
            apply Finset.sum_le_sum; intro z _
            have hyz : 0 ≤ G y z := hG_nonneg y z
            linarith
          have hwEq : w σ j = 2 * ∑ z ∈ (I σ).erase x, G x z := by
            dsimp only [w]
            rw [if_pos hj]
          rw [hwEq]
          exact mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2)
        have hwi0 : w σ i = 0 := by
          dsimp only [w]
          rw [if_neg hi]
        have hdiff_le2 : f σ - f (σ * Equiv.swap i j) ≤
            w σ i + w σ j := by
          rw [hwi0, zero_add]
          exact hdiff_le
        have h0 : 0 ≤ w σ i + w σ j :=
          add_nonneg (hw_nonneg σ i) (hw_nonneg σ j)
        exact max_le h0 hdiff_le2
  have hjump_c : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n),
      f σ - f (σ * Equiv.swap i j) ≤ 2 * c := by
    intro σ i j
    by_cases hij : (i ∈ J ↔ j ∈ J)
    · have himg : I (σ * Equiv.swap i j) = I σ :=
        image_perm_mul_swap_eq_of_mem_iff J σ i j hij
      have hdiff0 : f (σ * Equiv.swap i j) = f σ := by
        simpa only [f] using
          congrArg (fun S : Finset (Fin n) => zBlockF c A B θ S) himg
      rw [hdiff0, sub_self]
      exact mul_nonneg (by norm_num) hc_nn
    · have hmax := hjump_w σ i j
      have hle : f σ - f (σ * Equiv.swap i j) ≤ w σ i + w σ j := by
        exact le_trans (le_max_right _ _) hmax
      have hpairs : w σ i + w σ j ≤ 2 * c := by
        by_cases hi : i ∈ J
        · have hj : j ∉ J := by
            intro hj
            exact hij ⟨fun _ => hj, fun _ => hi⟩
          have hwi := hw_le σ i
          have hwj : w σ j = 0 := by dsimp only [w]; rw [if_neg hj]
          rw [hwj, add_zero]
          exact hwi
        · have hj : j ∈ J := by
            by_contra hj
            exact hij ⟨fun hi' => (hi hi').elim, fun hj' => (hj hj').elim⟩
          have hwj := hw_le σ j
          have hwi : w σ i = 0 := by dsimp only [w]; rw [if_neg hi]
          rw [hwi, zero_add]
          exact hwj
      exact le_trans hle hpairs
  have hmain := theorem_3_1_perm_self_bounded_mgf (N := n) hn f hf_nonneg
    2 (2 * c) (by norm_num) (by positivity) hjump_c w hw_nonneg
    (fun σ => by rw [hw_sum σ])
    (fun σ i j => hjump_w σ i j) 1 (by norm_num)
  -- rewrite both averaged quantities as subset averages
  have hfac : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (Nat.factorial n : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have havgExp : (1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          Real.exp (- zBlockF c A B θ I)) =
      (∑ σ : Equiv.Perm (Fin n), Real.exp (- f σ)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    have h := avg_perm_image_eq_avg_subset J hJ
      (fun I : Finset (Fin n) => Real.exp (- zBlockF c A B θ I))
    rw [← h]
    rw [hfac]
    dsimp only [f, I]
    ring
  have havgF : (1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          zBlockF c A B θ I) =
      (∑ σ : Equiv.Perm (Fin n), f σ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    have h := avg_perm_image_eq_avg_subset J hJ
      (fun I : Finset (Fin n) => zBlockF c A B θ I)
    rw [← h]
    rw [hfac]
    dsimp only [f, I]
    ring
  rw [havgExp, havgF]
  simpa [κ, show (2 : ℝ) * 2 = 4 by norm_num] using hmain

lemma sum_subset_eq_ite_sum {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (g : α → ℝ) :
    (∑ x ∈ s, g x) = ∑ x : α, if x ∈ s then g x else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

lemma card_powersetCard_pair {n u : ℕ} (x y : Fin n) (hxy : x ≠ y)
    (hu2 : 2 ≤ u) (hun : u ≤ n) :
    (((Finset.univ : Finset (Fin n)).powersetCard u).filter
      (fun I => x ∈ I ∧ y ∈ I)).card = Nat.choose (n - 2) (u - 2) := by
  classical
  have hn2 : 2 ≤ n := le_trans hu2 hun
  let T : Finset (Fin n) := ((Finset.univ : Finset (Fin n)).erase x).erase y
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard u
  let Q : Finset (Finset (Fin n)) := P.filter (fun I => x ∈ I ∧ y ∈ I)
  let R : Finset (Finset (Fin n)) := T.powersetCard (u - 2)
  have hTcard : T.card = n - 2 := by
    have hx : x ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ x
    have hy : y ∈ (Finset.univ : Finset (Fin n)).erase x := by
      rw [Finset.mem_erase]
      exact ⟨hxy.symm, Finset.mem_univ y⟩
    dsimp only [T]
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]
    simp
    omega
  have hcardQ : Q.card = R.card := by
    symm
    apply Finset.card_bij (fun S _ => insert x (insert y S))
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hSsub : S ⊆ T := hS.1
      have hScard : S.card = u - 2 := hS.2
      have hxT : x ∉ T := by
        dsimp only [T]
        simp
      have hyT : y ∉ T := by
        dsimp only [T]
        simp
      have hxS : x ∉ S := fun hx => hxT (hSsub hx)
      have hyS : y ∉ S := fun hy => hyT (hSsub hy)
      have hxyS : x ≠ y := hxy
      have hcardins : (insert x (insert y S)).card = u := by
        rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hxy, hxS⟩)]
        rw [Finset.card_insert_of_notMem hyS, hScard]
        omega
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, hcardins⟩, ?_, ?_⟩
      · simp
      · simp
    · intro S1 hS1 S2 hS2 hEq
      rw [Finset.mem_powersetCard] at hS1 hS2
      have hxS1 : x ∉ S1 := by
        intro hx
        have hxT : x ∉ T := by dsimp only [T]; simp
        exact hxT (hS1.1 hx)
      have hyS1 : y ∉ S1 := by
        intro hy
        have hyT : y ∉ T := by dsimp only [T]; simp
        exact hyT (hS1.1 hy)
      have hxS2 : x ∉ S2 := by
        intro hx
        have hxT : x ∉ T := by dsimp only [T]; simp
        exact hxT (hS2.1 hx)
      have hyS2 : y ∉ S2 := by
        intro hy
        have hyT : y ∉ T := by dsimp only [T]; simp
        exact hyT (hS2.1 hy)
      have hxins1 : x ∉ insert y S1 := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hxy, hxS1⟩
      have hxins2 : x ∉ insert y S2 := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hxy, hxS2⟩
      have e1 : (insert x (insert y S1)).erase x = insert y S1 := by
        exact Finset.erase_insert hxins1
      have e2 : (insert x (insert y S2)).erase x = insert y S2 := by
        exact Finset.erase_insert hxins2
      have h1 : insert y S1 = insert y S2 := by
        rw [← e1, ← e2, hEq]
      have f1 : (insert y S1).erase y = S1 := Finset.erase_insert hyS1
      have f2 : (insert y S2).erase y = S2 := Finset.erase_insert hyS2
      rw [← f1, ← f2, h1]
    · intro I hI
      rw [Finset.mem_filter] at hI
      rcases hI with ⟨hIP, hxI, hyI⟩
      rw [Finset.mem_powersetCard] at hIP
      refine ⟨(I.erase x).erase y, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        have hsub : (I.erase x).erase y ⊆ T := by
          intro z hz
          rw [Finset.mem_erase, Finset.mem_erase] at hz
          rw [Finset.mem_erase, Finset.mem_erase]
          exact ⟨hz.1, hz.2.1, Finset.mem_univ z⟩
        have hcard : ((I.erase x).erase y).card = u - 2 := by
          have hyErase : y ∈ I.erase x := by
            rw [Finset.mem_erase]
            exact ⟨hxy.symm, hyI⟩
          rw [Finset.card_erase_of_mem hyErase, Finset.card_erase_of_mem hxI]
          have hcardI : I.card = u := hIP.2
          omega
        exact ⟨hsub, hcard⟩
      · ext z
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨hzx, hzy, hzI⟩)
          · exact hxI
          · exact hyI
          · exact hzI
        · intro hz
          by_cases hzx : z = x
          · left; exact hzx
          · by_cases hzy : z = y
            · right; left; exact hzy
            · right; right
              exact ⟨hzy, hzx, hz⟩
  rw [show Nat.choose (n - 2) (u - 2) = R.card by
    dsimp only [R]
    rw [Finset.card_powersetCard, hTcard]]
  exact hcardQ

lemma avg_powerset_pair_sum {n u : ℕ} (hn : 2 ≤ n) (hu2 : 2 ≤ u) (hun : u ≤ n)
    (f : Fin n → Fin n → ℝ) (hdiag : ∀ x, f x x = 0) :
    (1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          ∑ x ∈ I, ∑ y ∈ I, f x y) =
      ((u : ℝ) * ((u : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x : Fin n, ∑ y : Fin n, f x y := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard u
  have hinner : ∀ I ∈ P,
      (∑ x ∈ I, ∑ y ∈ I, f x y) =
        ∑ x : Fin n, ∑ y : Fin n, if x ∈ I ∧ y ∈ I then f x y else 0 := by
    intro I _
    rw [sum_subset_eq_ite_sum I (fun x => ∑ y ∈ I, f x y)]
    apply Finset.sum_congr rfl; intro x _
    by_cases hx : x ∈ I
    · simp only [hx, true_and, ite_true]
      exact sum_subset_eq_ite_sum I (fun y => f x y)
    · simp [hx]
  have hswap : (∑ I ∈ P, ∑ x ∈ I, ∑ y ∈ I, f x y) =
      ∑ x : Fin n, ∑ y : Fin n,
        ∑ I ∈ P, if x ∈ I ∧ y ∈ I then f x y else 0 := by
    rw [Finset.sum_congr rfl hinner]
    calc (∑ I ∈ P, ∑ x : Fin n, ∑ y : Fin n,
          if x ∈ I ∧ y ∈ I then f x y else 0)
        = ∑ x : Fin n, ∑ I ∈ P, ∑ y : Fin n,
            if x ∈ I ∧ y ∈ I then f x y else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ x : Fin n, ∑ y : Fin n, ∑ I ∈ P,
            if x ∈ I ∧ y ∈ I then f x y else 0 := by
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.sum_comm]
  have hpair : ∀ x y : Fin n,
      (∑ I ∈ P, if x ∈ I ∧ y ∈ I then f x y else 0) =
        f x y * ((((Finset.univ : Finset (Fin n)).powersetCard u).filter
          (fun I => x ∈ I ∧ y ∈ I)).card : ℝ) := by
    intro x y
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hsum_pair : (∑ x : Fin n, ∑ y : Fin n,
      ∑ I ∈ P, if x ∈ I ∧ y ∈ I then f x y else 0) =
      (Nat.choose (n - 2) (u - 2) : ℝ) *
        ∑ x : Fin n, ∑ y : Fin n, f x y := by
    have hrewrite : (∑ x : Fin n, ∑ y : Fin n,
        ∑ I ∈ P, if x ∈ I ∧ y ∈ I then f x y else 0) =
        ∑ x : Fin n, ∑ y : Fin n,
          f x y * (Nat.choose (n - 2) (u - 2) : ℝ) := by
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      rw [hpair x y]
      by_cases hxy : x = y
      · subst hxy
        rw [hdiag x, zero_mul, zero_mul]
      · rw [card_powersetCard_pair x y hxy hu2 hun]
    rw [hrewrite]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    ring
  have hCpos : (0 : ℝ) < (Nat.choose n u : ℝ) := by
    exact_mod_cast Nat.choose_pos hun
  let S : ℝ := ∑ x : Fin n, ∑ y : Fin n, f x y
  have hstep1 : (1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          ∑ x ∈ I, ∑ y ∈ I, f x y) =
      (1 / (Nat.choose n u : ℝ)) *
          ((Nat.choose (n - 2) (u - 2) : ℝ) * S) := by
    rw [hswap, hsum_pair]
  have hstep2 : (1 / (Nat.choose n u : ℝ)) *
          ((Nat.choose (n - 2) (u - 2) : ℝ) * S) =
      ((Nat.choose (n - 2) (u - 2) : ℝ) /
          (Nat.choose n u : ℝ)) * S := by
    field_simp [hCpos.ne']
  have hchoose_id : ((Nat.choose (n - 2) (u - 2) : ℝ) /
        (Nat.choose n u : ℝ)) =
      ((u : ℝ) * ((u : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have hu2le : u - 2 ≤ n - 2 := by omega
    have hsub : (n - 2) - (u - 2) = n - u := by omega
    have h1nat := Nat.choose_mul_factorial_mul_factorial hun
    have h2nat := Nat.choose_mul_factorial_mul_factorial hu2le
    rw [hsub] at h2nat
    have h1R : (Nat.choose n u : ℝ) * (Nat.factorial u : ℝ) *
        (Nat.factorial (n - u) : ℝ) = (Nat.factorial n : ℝ) := by
      exact_mod_cast h1nat
    have h2R : (Nat.choose (n - 2) (u - 2) : ℝ) *
        (Nat.factorial (u - 2) : ℝ) *
        (Nat.factorial (n - u) : ℝ) = (Nat.factorial (n - 2) : ℝ) := by
      exact_mod_cast h2nat
    have hfu : (Nat.factorial u : ℝ) =
        (u : ℝ) * ((u : ℝ) - 1) * (Nat.factorial (u - 2) : ℝ) := by
      have hnat : Nat.factorial u = u * (u - 1) * Nat.factorial (u - 2) := by
        conv_lhs =>
          rw [show u = (u - 2) + 2 by omega]
          rw [show (u - 2) + 2 = (u - 2 + 1) + 1 by omega]
          rw [Nat.factorial_succ, Nat.factorial_succ]
        rw [show u - 2 + 1 + 1 = u by omega,
            show u - 2 + 1 = u - 1 by omega]
        ring
      calc (Nat.factorial u : ℝ)
          = ((u * (u - 1) * Nat.factorial (u - 2) : ℕ) : ℝ) := by rw [hnat]
        _ = (u : ℝ) * ((u : ℝ) - 1) * (Nat.factorial (u - 2) : ℝ) := by
              have hcast : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ u)]
                norm_num
              push_cast
              rw [hcast]
    have hfn : (Nat.factorial n : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * (Nat.factorial (n - 2) : ℝ) := by
      have hnat : Nat.factorial n = n * (n - 1) * Nat.factorial (n - 2) := by
        conv_lhs =>
          rw [show n = (n - 2) + 2 by omega]
          rw [show (n - 2) + 2 = (n - 2 + 1) + 1 by omega]
          rw [Nat.factorial_succ, Nat.factorial_succ]
        rw [show n - 2 + 1 + 1 = n by omega,
            show n - 2 + 1 = n - 1 by omega]
        ring
      calc (Nat.factorial n : ℝ)
          = ((n * (n - 1) * Nat.factorial (n - 2) : ℕ) : ℝ) := by rw [hnat]
        _ = (n : ℝ) * ((n : ℝ) - 1) * (Nat.factorial (n - 2) : ℝ) := by
              push_cast
              have hcastn : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ n)]
                norm_num
              rw [hcastn]
    let A : ℝ := (Nat.factorial (u - 2) : ℝ)
    let B : ℝ := (Nat.factorial (n - u) : ℝ)
    have hApos : 0 < A := by
      dsimp only [A]
      exact_mod_cast Nat.factorial_pos (u - 2)
    have hBpos : 0 < B := by
      dsimp only [B]
      exact_mod_cast Nat.factorial_pos (n - u)
    have hABpos : 0 < A * B := mul_pos hApos hBpos
    have h1eq : (Nat.choose n u : ℝ) *
          ((u : ℝ) * ((u : ℝ) - 1)) * (A * B) = (Nat.factorial n : ℝ) := by
      rw [← h1R, hfu]
      dsimp only [A, B]
      ring
    have h2eq : (Nat.choose (n - 2) (u - 2) : ℝ) * (A * B) =
        (Nat.factorial (n - 2) : ℝ) := by
      rw [← h2R]
      dsimp only [A, B]
      ring
    have h3eq : (Nat.choose (n - 2) (u - 2) : ℝ) *
          ((n : ℝ) * ((n : ℝ) - 1)) * (A * B) = (Nat.factorial n : ℝ) := by
      calc (Nat.choose (n - 2) (u - 2) : ℝ) *
            ((n : ℝ) * ((n : ℝ) - 1)) * (A * B)
          = ((n : ℝ) * ((n : ℝ) - 1)) *
              ((Nat.choose (n - 2) (u - 2) : ℝ) * (A * B)) := by ring
        _ = ((n : ℝ) * ((n : ℝ) - 1)) * (Nat.factorial (n - 2) : ℝ) := by
              rw [h2eq]
        _ = (Nat.factorial n : ℝ) := by rw [hfn]
    have hcancel : (Nat.choose (n - 2) (u - 2) : ℝ) *
          ((n : ℝ) * ((n : ℝ) - 1)) =
        (Nat.choose n u : ℝ) * ((u : ℝ) * ((u : ℝ) - 1)) := by
      apply mul_right_cancel₀ hABpos.ne'
      rw [h3eq, h1eq]
    have hCpos : (0 : ℝ) < (Nat.choose n u : ℝ) := by
      exact_mod_cast Nat.choose_pos hun
    have hNpos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      nlinarith
    rw [div_eq_div_iff hCpos.ne' hNpos.ne']
    simpa only [mul_comm] using hcancel
  have hstep3 : ((Nat.choose (n - 2) (u - 2) : ℝ) /
          (Nat.choose n u : ℝ)) * S =
      ((u : ℝ) * ((u : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) * S := by
    rw [hchoose_id]
  exact hstep1.trans (hstep2.trans hstep3)

lemma zlog_sin_sq_zmod_sub_arg (p : ℕ) [NeZero p]
    (θ a b x y : ZMod p) :
    (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
      (((a).val : ℝ) - ((b).val : ℝ)) *
      (((x).val : ℝ) - ((y).val : ℝ))))) ^ 2 =
    (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
      (((a - b).val : ℝ)) *
      (((x).val : ℝ) - ((y).val : ℝ))))) ^ 2 := by
  classical
  have hp0 : p ≠ 0 := NeZero.ne p
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp0
  let u : ℕ := (a).val
  let v : ℕ := (b).val
  let w : ℕ := (a - b).val
  let z : ℤ := ((x).val : ℤ) - ((y).val : ℤ)
  have hcast : ((w : ℕ) : ZMod p) =
      ((u : ℕ) : ZMod p) - ((v : ℕ) : ZMod p) := by
    have h1 : ((w : ℕ) : ZMod p) = a - b := by
      dsimp only [w]
      exact ZMod.natCast_zmod_val (a - b)
    have h2 : ((u : ℕ) : ZMod p) - ((v : ℕ) : ZMod p) = a - b := by
      dsimp only [u, v]
      rw [ZMod.natCast_zmod_val a, ZMod.natCast_zmod_val b]
    rw [h1, h2]
  have hzero : ((((w : ℤ) - ((u : ℤ) - (v : ℤ))) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hcast]
    ring
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (((w : ℤ) - ((u : ℤ) - (v : ℤ)))) p).mp hzero
  have hq' : (w : ℤ) - ((u : ℤ) - (v : ℤ)) = (p : ℤ) * q := hq
  have hqR : (w : ℝ) - ((u : ℝ) - (v : ℝ)) = (p : ℝ) * (q : ℝ) := by
    exact_mod_cast hq'
  let m : ℤ := (θ.val : ℤ) * q * z
  have hzcast : ((x).val : ℝ) - ((y).val : ℝ) = (z : ℝ) := by
    dsimp only [z]
    push_cast
    ring
  have hdiff : ((θ.val : ℝ) / (p : ℝ)) * (((a - b).val : ℝ)) *
        (((x).val : ℝ) - ((y).val : ℝ)) =
      ((θ.val : ℝ) / (p : ℝ)) * (((a).val : ℝ) - ((b).val : ℝ)) *
        (((x).val : ℝ) - ((y).val : ℝ)) + (m : ℝ) := by
    have hw_sub : ((a - b).val : ℝ) =
        (((a).val : ℝ) - ((b).val : ℝ)) + (p : ℝ) * (q : ℝ) := by
      have h := hqR
      dsimp only [u, v, w] at h
      linarith
    rw [hw_sub, hzcast]
    dsimp only [m]
    push_cast
    field_simp [hpR.ne']
  rw [hdiff]
  exact (zlog_sin_sq_pi_add_int
    (((θ.val : ℝ) / (p : ℝ)) * (((a).val : ℝ) - ((b).val : ℝ)) *
      (((x).val : ℝ) - ((y).val : ℝ))) m).symm

noncomputable def zHExp {p n r : ℕ} [NeZero p] (cH : ℝ)
    (A : Fin n → ZMod p) (B0 : Fin r → ZMod p) (m : ℕ) (θ : ZMod p) : ℝ :=
  cH * (m : ℝ) / (r : ℝ) *
    ∑ a : Fin r, ∑ b : Fin r,
      (distFp A (θ * (B0 a - B0 b))) ^ 2

lemma avg_zBlockF_ge {p n u r m : ℕ} [NeZero p]
    (c : ℝ) (hc : 0 ≤ c)
    (A : Fin n → ZMod p) (B0 : Fin r → ZMod p)
    (proj : Fin u → Fin r) (θ : ZMod p)
    (hn : 2 ≤ n) (hu2 : 2 ≤ u) (hun : u ≤ n)
    (hr : 1 ≤ r) (hur : u = m * r) (hm : 1 ≤ m)
    (hproj : ∀ b : Fin r,
      ((Finset.univ : Finset (Fin u)).filter (fun k => proj k = b)).card = m) :
    (c / 4) * (m : ℝ) / (r : ℝ) *
        ∑ a : Fin r, ∑ b : Fin r,
          (distFp A (θ * (B0 a - B0 b))) ^ 2 ≤
      (1 / (Nat.choose n u : ℝ)) *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          zBlockF c A (fun k : Fin u => B0 (proj k)) θ I := by
  classical
  let B : Fin u → ZMod p := fun k => B0 (proj k)
  have hnpos : 0 < n := by omega
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  let Sin : Fin n → Fin n → Fin r → Fin r → ℝ := fun x y a b =>
    (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
      (((A x).val : ℝ) - ((A y).val : ℝ)) *
      (((B0 a).val : ℝ) - ((B0 b).val : ℝ))))) ^ 2
  let F : Fin n → Fin n → ℝ := fun x y =>
    ∑ k : Fin u, ∑ l : Fin u,
      (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        (((A x).val : ℝ) - ((A y).val : ℝ)) *
        (((B k).val : ℝ) - ((B l).val : ℝ))))) ^ 2
  have hdiagF : ∀ x : Fin n, F x x = 0 := by
    intro x
    dsimp only [F]
    simp
  have hblock : ∀ I : Finset (Fin n),
      zBlockF c A B θ I =
        (c / (u : ℝ) ^ 3) * ∑ x ∈ I, ∑ y ∈ I, F x y := by
    intro I
    dsimp only [zBlockF, zBlockG, F, B]
    simp only [Finset.mul_sum]
  have hfiber : ∀ x y : Fin n,
      F x y = (m : ℝ) ^ 2 * ∑ a : Fin r, ∑ b : Fin r, Sin x y a b := by
    intro x y
    dsimp only [F, Sin, B]
    have h := zlog_fiber_sum₂ proj hproj
      (fun a b : Fin r =>
        (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
          (((A x).val : ℝ) - ((A y).val : ℝ)) *
          (((B0 a).val : ℝ) - ((B0 b).val : ℝ))))) ^ 2)
    exact h
  have hFsum : (∑ x : Fin n, ∑ y : Fin n, F x y) =
      (m : ℝ) ^ 2 * ∑ a : Fin r, ∑ b : Fin r,
        ∑ x : Fin n, ∑ y : Fin n, Sin x y a b := by
    have h1 : (∑ x : Fin n, ∑ y : Fin n, F x y) =
        ∑ x : Fin n, ∑ y : Fin n,
          (m : ℝ) ^ 2 * ∑ a : Fin r, ∑ b : Fin r, Sin x y a b := by
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      exact hfiber x y
    rw [h1]
    have h2 : (∑ x : Fin n, ∑ y : Fin n,
          (m : ℝ) ^ 2 * ∑ a : Fin r, ∑ b : Fin r, Sin x y a b) =
        (m : ℝ) ^ 2 * ∑ x : Fin n, ∑ y : Fin n,
          ∑ a : Fin r, ∑ b : Fin r, Sin x y a b := by
      simp only [Finset.mul_sum]
    rw [h2]
    congr 1
    calc (∑ x : Fin n, ∑ y : Fin n, ∑ a : Fin r, ∑ b : Fin r, Sin x y a b)
        = ∑ a : Fin r, ∑ x : Fin n, ∑ y : Fin n, ∑ b : Fin r, Sin x y a b := by
          calc (∑ x : Fin n, ∑ y : Fin n, ∑ a : Fin r, ∑ b : Fin r, Sin x y a b)
              = ∑ x : Fin n, ∑ a : Fin r, ∑ y : Fin n, ∑ b : Fin r, Sin x y a b := by
                apply Finset.sum_congr rfl; intro x _
                rw [Finset.sum_comm]
            _ = ∑ a : Fin r, ∑ x : Fin n, ∑ y : Fin n, ∑ b : Fin r, Sin x y a b := by
                rw [Finset.sum_comm]
      _ = ∑ a : Fin r, ∑ b : Fin r, ∑ x : Fin n, ∑ y : Fin n, Sin x y a b := by
          apply Finset.sum_congr rfl; intro a _
          calc (∑ x : Fin n, ∑ y : Fin n, ∑ b : Fin r, Sin x y a b)
              = ∑ x : Fin n, ∑ b : Fin r, ∑ y : Fin n, Sin x y a b := by
                apply Finset.sum_congr rfl; intro x _
                rw [Finset.sum_comm]
            _ = ∑ b : Fin r, ∑ x : Fin n, ∑ y : Fin n, Sin x y a b := by
                rw [Finset.sum_comm]
  have hSin_dist : ∀ a b : Fin r,
      (∑ x : Fin n, ∑ y : Fin n, Sin x y a b) =
        ((n : ℝ) ^ 2 / 2) * (distFp A (θ * (B0 a - B0 b))) ^ 2 := by
    intro a b
    have hstep : (∑ x : Fin n, ∑ y : Fin n, Sin x y a b) =
        ∑ x : Fin n, ∑ y : Fin n,
          (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((B0 a - B0 b).val : ℝ)) *
            (((A x).val : ℝ) - ((A y).val : ℝ))))) ^ 2 := by
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      dsimp only [Sin]
      have harg : Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((A x).val : ℝ) - ((A y).val : ℝ)) *
            (((B0 a).val : ℝ) - ((B0 b).val : ℝ))) =
          Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((B0 a).val : ℝ) - ((B0 b).val : ℝ)) *
            (((A x).val : ℝ) - ((A y).val : ℝ))) := by ring
      rw [harg]
      exact zlog_sin_sq_zmod_sub_arg p θ (B0 a) (B0 b) (A x) (A y)
    rw [hstep]
    have h := sum_sin_sq_zmod_eq_distFp A hnpos θ (B0 a - B0 b)
    -- h has δ.val multiplied by (A x - A y); match
    exact h
  -- main algebraic assembly
  have havg := avg_powerset_pair_sum hn hu2 hun F hdiagF
  have hsum_dist : (∑ x : Fin n, ∑ y : Fin n, F x y) =
      (m : ℝ) ^ 2 * ((n : ℝ) ^ 2 / 2) *
        ∑ a : Fin r, ∑ b : Fin r,
          (distFp A (θ * (B0 a - B0 b))) ^ 2 := by
    have hinner : (∑ a : Fin r, ∑ b : Fin r,
          ∑ x : Fin n, ∑ y : Fin n, Sin x y a b) =
        ((n : ℝ) ^ 2 / 2) *
          ∑ a : Fin r, ∑ b : Fin r,
            (distFp A (θ * (B0 a - B0 b))) ^ 2 := by
      calc (∑ a : Fin r, ∑ b : Fin r,
            ∑ x : Fin n, ∑ y : Fin n, Sin x y a b)
          = ∑ a : Fin r, ∑ b : Fin r,
              ((n : ℝ) ^ 2 / 2) *
                (distFp A (θ * (B0 a - B0 b))) ^ 2 := by
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            exact hSin_dist a b
        _ = ((n : ℝ) ^ 2 / 2) *
              ∑ a : Fin r, ∑ b : Fin r,
                (distFp A (θ * (B0 a - B0 b))) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.mul_sum]
    rw [hFsum, hinner]
    ring
  have hmain : (1 / (Nat.choose n u : ℝ)) *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          zBlockF c A B θ I =
      (c / (u : ℝ) ^ 3) *
        ((u : ℝ) * ((u : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) *
        (∑ x : Fin n, ∑ y : Fin n, F x y) := by
    have h1 : (1 / (Nat.choose n u : ℝ)) *
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
            zBlockF c A B θ I =
        (c / (u : ℝ) ^ 3) *
          ((1 / (Nat.choose n u : ℝ)) *
            ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
              ∑ x ∈ I, ∑ y ∈ I, F x y) := by
      have hleft : (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
            zBlockF c A B θ I) =
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
            (c / (u : ℝ) ^ 3) * ∑ x ∈ I, ∑ y ∈ I, F x y := by
        apply Finset.sum_congr rfl; intro I _
        exact hblock I
      rw [hleft, ← Finset.mul_sum]
      ring
    rw [h1, havg]
    ring
  have hu_eq : (u : ℝ) = (m : ℝ) * (r : ℝ) := by exact_mod_cast hur
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hcoef_eq :
      (c / (u : ℝ) ^ 3) *
          ((u : ℝ) * ((u : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) *
          ((m : ℝ) ^ 2 * ((n : ℝ) ^ 2 / 2)) =
        c * (n : ℝ) * ((u : ℝ) - 1) /
          (2 * (r : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
    rw [hu_eq]
    have hnRne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hmR.ne', hrR.ne', hnRne, hn1.ne']
  have htarget_eq : (c / 4) * (m : ℝ) / (r : ℝ) =
      c * (u : ℝ) / (4 * (r : ℝ) ^ 2) := by
    rw [hu_eq]
    field_simp [hrR.ne']
  have hcoef_le :
      (c / 4) * (m : ℝ) / (r : ℝ) ≤
        (c / (u : ℝ) ^ 3) *
          ((u : ℝ) * ((u : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) *
          ((m : ℝ) ^ 2 * ((n : ℝ) ^ 2 / 2)) := by
    rw [htarget_eq, hcoef_eq]
    have hden1 : (0 : ℝ) < 4 * (r : ℝ) ^ 2 := by positivity
    have hden2 : (0 : ℝ) < 2 * (r : ℝ) ^ 2 * ((n : ℝ) - 1) := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hu2R : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have key : (u : ℝ) * ((n : ℝ) - 1) ≤
        2 * (n : ℝ) * ((u : ℝ) - 1) := by nlinarith [hu2R, hn2R]
    have hfac_nonneg : 0 ≤ 2 * c * (r : ℝ) ^ 2 := by positivity
    calc c * (u : ℝ) * (2 * (r : ℝ) ^ 2 * ((n : ℝ) - 1))
        = (2 * c * (r : ℝ) ^ 2) * ((u : ℝ) * ((n : ℝ) - 1)) := by ring
      _ ≤ (2 * c * (r : ℝ) ^ 2) *
            (2 * (n : ℝ) * ((u : ℝ) - 1)) := by
          apply mul_le_mul_of_nonneg_left key hfac_nonneg
      _ = c * (n : ℝ) * ((u : ℝ) - 1) * (4 * (r : ℝ) ^ 2) := by ring
  have hsum_nonneg :
      0 ≤ ∑ a : Fin r, ∑ b : Fin r,
        (distFp A (θ * (B0 a - B0 b))) ^ 2 := by
    apply Finset.sum_nonneg; intro a _
    apply Finset.sum_nonneg; intro b _
    positivity
  have hgoal_avg :
      (1 / (Nat.choose n u : ℝ)) *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          zBlockF c A B θ I =
      ((c / (u : ℝ) ^ 3) *
          ((u : ℝ) * ((u : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) *
          ((m : ℝ) ^ 2 * ((n : ℝ) ^ 2 / 2))) *
        ∑ a : Fin r, ∑ b : Fin r,
          (distFp A (θ * (B0 a - B0 b))) ^ 2 := by
    rw [hmain, hsum_dist]
    ring
  calc (c / 4) * (m : ℝ) / (r : ℝ) *
        ∑ a : Fin r, ∑ b : Fin r,
          (distFp A (θ * (B0 a - B0 b))) ^ 2
      ≤ ((c / (u : ℝ) ^ 3) *
          ((u : ℝ) * ((u : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) *
          ((m : ℝ) ^ 2 * ((n : ℝ) ^ 2 / 2))) *
        ∑ a : Fin r, ∑ b : Fin r,
          (distFp A (θ * (B0 a - B0 b))) ^ 2 := by
        exact mul_le_mul_of_nonneg_right hcoef_le hsum_nonneg
    _ = (1 / (Nat.choose n u : ℝ)) *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          zBlockF c A B θ I := hgoal_avg.symm

noncomputable def zCH (c_R : ℝ) : ℝ :=
  Real.exp (-(4 * (Real.exp (2 * (c_R / Real.pi ^ 2)) - 1))) *
    (c_R / Real.pi ^ 2) / 4

lemma avg_exp_blockF_le_H {p n u r m : ℕ} [NeZero p]
    (c_R : ℝ) (hcR : 0 < c_R)
    (A : Fin n → ZMod p) (B0 : Fin r → ZMod p)
    (proj : Fin u → Fin r) (θ : ZMod p)
    (hn : 2 ≤ n) (hu2 : 2 ≤ u) (hun : u ≤ n)
    (hr : 1 ≤ r) (hur : u = m * r) (hm : 1 ≤ m)
    (hproj : ∀ b : Fin r,
      ((Finset.univ : Finset (Fin u)).filter (fun k => proj k = b)).card = m) :
    (1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          Real.exp (- zBlockF (c_R / Real.pi ^ 2) A
            (fun k : Fin u => B0 (proj k)) θ I)) ≤
      Real.exp (- zHExp (zCH c_R) A B0 m θ) := by
  classical
  let c : ℝ := c_R / Real.pi ^ 2
  have hcpos : 0 < c := by
    dsimp only [c]
    positivity
  let κ : ℝ := Real.exp (-(4 * (Real.exp (2 * c) - 1)))
  have hκpos : 0 < κ := Real.exp_pos _
  let B : Fin u → ZMod p := fun k => B0 (proj k)
  let J : Finset (Fin n) :=
    (Finset.univ : Finset (Fin n)).filter (fun i => i.val < u)
  have hJ : J.card = u := zlog_filter_lt_card hun
  have h1 := zBlockF_avg_exp_le c hcpos A B θ J hJ hn hu2
  have h2 := avg_zBlockF_ge c (le_of_lt hcpos) A B0 proj θ
    hn hu2 hun hr hur hm hproj
  have hbase_le : (c / 4) * (m : ℝ) / (r : ℝ) *
        ∑ a : Fin r, ∑ b : Fin r,
          (distFp A (θ * (B0 a - B0 b))) ^ 2 ≤
      (1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          zBlockF c A B θ I) := by
    simpa only [B] using h2
  have hneg : -κ * ((1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          zBlockF c A B θ I)) ≤
      -κ * ((c / 4) * (m : ℝ) / (r : ℝ) *
        ∑ a : Fin r, ∑ b : Fin r,
          (distFp A (θ * (B0 a - B0 b))) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hbase_le hκpos.le
    linarith
  calc (1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          Real.exp (- zBlockF c A B θ I))
      ≤ Real.exp (-κ * ((1 / (Nat.choose n u : ℝ)) *
          (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
            zBlockF c A B θ I))) := by
        simpa only [κ, c, B] using h1
    _ ≤ Real.exp (- zHExp (zCH c_R) A B0 m θ) := by
        apply Real.exp_le_exp.mpr
        refine le_trans hneg (le_of_eq ?_)
        dsimp only [zHExp, zCH, κ, c]
        ring

lemma zHExp_nonneg {p n r : ℕ} [NeZero p] (cH : ℝ) (hcH : 0 ≤ cH)
    (A : Fin n → ZMod p) (B0 : Fin r → ZMod p) (m : ℕ) (θ : ZMod p)
    (hr : 0 < r) :
    0 ≤ zHExp cH A B0 m θ := by
  classical
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  dsimp only [zHExp]
  apply mul_nonneg
  · exact div_nonneg (mul_nonneg hcH (Nat.cast_nonneg m)) hrR.le
  · apply Finset.sum_nonneg; intro a _
    apply Finset.sum_nonneg; intro b _
    positivity

lemma zHExp_zero {p n r : ℕ} [NeZero p] (cH : ℝ)
    (A : Fin n → ZMod p) (B0 : Fin r → ZMod p) (m : ℕ)
    (hn : 0 < n) :
    zHExp cH A B0 m 0 = 0 := by
  classical
  dsimp only [zHExp]
  have hterm : ∀ a b : Fin r,
      (distFp A ((0 : ZMod p) * (B0 a - B0 b))) ^ 2 = 0 := by
    intro a b
    rw [zero_mul, distFp_zero hn]
    norm_num
  have hsum : (∑ a : Fin r, ∑ b : Fin r,
      (distFp A ((0 : ZMod p) * (B0 a - B0 b))) ^ 2) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    exact hterm a b
  rw [hsum]
  ring

lemma sqrt_weighted_distFp_sum_subadd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p n : ℕ} [NeZero p]
    (A : Fin n → ZMod p) (V : ι → ZMod p) (β : ℝ) (hβ : 0 ≤ β)
    (ξ η : ZMod p) :
    Real.sqrt (β * ∑ j : ι, (distFp A (V j * (ξ + η))) ^ 2) ≤
      Real.sqrt (β * ∑ j : ι, (distFp A (V j * ξ)) ^ 2) +
        Real.sqrt (β * ∑ j : ι, (distFp A (V j * η)) ^ 2) := by
  classical
  let a : ι → ℝ := fun j => distFp A (V j * ξ)
  let b : ι → ℝ := fun j => distFp A (V j * η)
  let Sa : ℝ := ∑ j : ι, a j ^ 2
  let Sb : ℝ := ∑ j : ι, b j ^ 2
  let Sc : ℝ := ∑ j : ι, (distFp A (V j * (ξ + η))) ^ 2
  have hSa_nn : 0 ≤ Sa := by
    dsimp only [Sa]
    apply Finset.sum_nonneg; intro j _
    positivity
  have hSb_nn : 0 ≤ Sb := by
    dsimp only [Sb]
    apply Finset.sum_nonneg; intro j _
    positivity
  have hSc_nn : 0 ≤ Sc := by
    dsimp only [Sc]
    apply Finset.sum_nonneg; intro j _
    positivity
  have hpoint : ∀ j : ι,
      distFp A (V j * (ξ + η)) ≤ a j + b j := by
    intro j
    have harg : V j * (ξ + η) = V j * ξ + V j * η := by ring
    rw [harg]
    exact distFp_subadd A (V j * ξ) (V j * η)
  have hSc_le : Sc ≤ ∑ j : ι, (a j + b j) ^ 2 := by
    dsimp only [Sc]
    apply Finset.sum_le_sum; intro j _
    exact pow_le_pow_left₀ (distFp_nonneg A _) (hpoint j) 2
  have hexpand : (∑ j : ι, (a j + b j) ^ 2) =
      Sa + Sb + 2 * ∑ j : ι, a j * b j := by
    have h1 : ∀ j : ι, (a j + b j) ^ 2 = a j ^ 2 + b j ^ 2 + 2 * a j * b j :=
      fun j => by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h2 : (∑ x : ι, 2 * a x * b x) = 2 * ∑ x : ι, a x * b x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      ring
    rw [h2]
  have hCS_sq : (∑ j : ι, a j * b j) ^ 2 ≤ Sa * Sb := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) a b
    simpa [Sa, Sb] using h
  have hCS_nn : 0 ≤ ∑ j : ι, a j * b j := by
    apply Finset.sum_nonneg; intro j _
    exact mul_nonneg (distFp_nonneg A _) (distFp_nonneg A _)
  have hCS : (∑ j : ι, a j * b j) ≤ Real.sqrt Sa * Real.sqrt Sb := by
    have := Real.le_sqrt_of_sq_le (x := ∑ j : ι, a j * b j)
      (y := Sa * Sb) hCS_sq
    rwa [Real.sqrt_mul hSa_nn Sb] at this
  have hsum_sq_le : Sc ≤ (Real.sqrt Sa + Real.sqrt Sb) ^ 2 := by
    have hsq : (Real.sqrt Sa + Real.sqrt Sb) ^ 2 =
        Sa + Sb + 2 * (Real.sqrt Sa * Real.sqrt Sb) := by
      have ha := Real.sq_sqrt hSa_nn
      have hb := Real.sq_sqrt hSb_nn
      nlinarith
    rw [hsq]
    calc Sc ≤ ∑ j : ι, (a j + b j) ^ 2 := hSc_le
      _ = Sa + Sb + 2 * ∑ j : ι, a j * b j := hexpand
      _ ≤ Sa + Sb + 2 * (Real.sqrt Sa * Real.sqrt Sb) := by linarith
  have hsqrt : Real.sqrt Sc ≤ Real.sqrt Sa + Real.sqrt Sb := by
    have := Real.sqrt_le_sqrt hsum_sq_le
    rwa [Real.sqrt_sq (by positivity)] at this
  have hβS : ∀ S : ℝ, 0 ≤ S → Real.sqrt (β * S) = Real.sqrt β * Real.sqrt S := by
    intro S hS
    exact Real.sqrt_mul hβ S
  by_cases hβ0 : β = 0
  · subst hβ0
    simp
  · have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    have hsqrtβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβpos
    have h1 := hβS Sa hSa_nn
    have h2 := hβS Sb hSb_nn
    have h3 := hβS Sc hSc_nn
    rw [h3, h1, h2]
    have := mul_le_mul_of_nonneg_left hsqrt hsqrtβ.le
    linarith

lemma sqrt_zHExp_subadd {p n r : ℕ} [NeZero p]
    (cH : ℝ) (hcH : 0 ≤ cH)
    (A : Fin n → ZMod p) (B0 : Fin r → ZMod p) (m : ℕ)
    (hr : 0 < r) (ξ η : ZMod p) :
    Real.sqrt (zHExp cH A B0 m (ξ + η)) ≤
      Real.sqrt (zHExp cH A B0 m ξ) + Real.sqrt (zHExp cH A B0 m η) := by
  classical
  let V : Fin r × Fin r → ZMod p := fun q => B0 q.1 - B0 q.2
  let β : ℝ := cH * (m : ℝ) / (r : ℝ)
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hβ : 0 ≤ β := by
    dsimp only [β]
    positivity
  have hsum_eq : ∀ θ : ZMod p,
      (∑ q : Fin r × Fin r, (distFp A (V q * θ)) ^ 2) =
        ∑ a : Fin r, ∑ b : Fin r,
          (distFp A (θ * (B0 a - B0 b))) ^ 2 := by
    intro θ
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    have hcomm : V (a, b) * θ = θ * (B0 a - B0 b) := by
      dsimp only [V]; ring
    rw [hcomm]
  have hz : ∀ θ : ZMod p,
      zHExp cH A B0 m θ =
        β * ∑ q : Fin r × Fin r, (distFp A (V q * θ)) ^ 2 := by
    intro θ
    dsimp only [zHExp, β]
    rw [hsum_eq θ]
  rw [hz (ξ + η), hz ξ, hz η]
  exact sqrt_weighted_distFp_sum_subadd A V β hβ ξ η

lemma level_set_bound_zHExp {p n r : ℕ} [Fact p.Prime]
    (cH : ℝ) (hcH : 0 ≤ cH)
    (A : Fin n → ZMod p) (B0 : Fin r → ZMod p) (m : ℕ) (hr : 0 < r)
    (hn : 0 < n)
    (T t : ℝ) (ht0 : 0 < t) (htT : t ≤ T)
    (hET_lt : ((Finset.univ.filter fun θ : ZMod p => zHExp cH A B0 m θ ≤ T).card : ℕ) < p) :
    (((Finset.univ.filter fun θ : ZMod p => zHExp cH A B0 m θ ≤ t).card : ℕ) : ℝ) ≤
      1 + 2 * (((Finset.univ.filter fun θ : ZMod p => zHExp cH A B0 m θ ≤ T).card : ℕ) : ℝ) *
        Real.sqrt (t / T) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset (ZMod p) :=
    Finset.univ.filter (fun θ => zHExp cH A B0 m θ ≤ t)
  let R : Finset (ZMod p) :=
    Finset.univ.filter (fun θ => zHExp cH A B0 m θ ≤ T)
  have hSne : S.Nonempty := by
    refine ⟨0, ?_⟩
    dsimp only [S]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [zHExp_zero cH A B0 m hn]; exact ht0.le⟩
  let k : ℕ := Nat.floor (Real.sqrt (T / t))
  have hTt_pos : 0 < T / t := div_pos (lt_of_lt_of_le ht0 htT) ht0
  have hsqrt_ge_one : 1 ≤ Real.sqrt (T / t) := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt hTt_pos)]
    norm_num
    rw [one_le_div ht0]
    exact htT
  have hk1 : 1 ≤ k := by
    dsimp only [k]
    have h1x : ((1 : ℕ) : ℝ) ≤ Real.sqrt (T / t) := by simpa using hsqrt_ge_one
    exact Nat.le_floor h1x
  have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt (T / t) :=
    Nat.floor_le (Real.sqrt_nonneg (T / t))
  have hk_ge_half : (1 / 2) * Real.sqrt (T / t) ≤ (k : ℝ) := by
    have h := zlog_floor_ge_half_of_one_le (x := Real.sqrt (T / t)) hsqrt_ge_one
    dsimp only [k]
    have h' : Real.sqrt (T / t) / 2 = (1 / 2) * Real.sqrt (T / t) := by ring
    rwa [h'] at h
  have hsubset : zSumsetPow S k ⊆ R := by
    intro θ hθ
    have hpsi := zSumsetPow_psi_le (P := p)
      (Ψ := fun θ : ZMod p => zHExp cH A B0 m θ)
      (sqrt_zHExp_subadd cH hcH A B0 m hr)
      (fun θ => zHExp_nonneg cH hcH A B0 m θ hr) S t ht0.le
      (by intro x hx; exact (Finset.mem_filter.mp hx).2) k hk1 θ hθ
    dsimp only [R]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hk2 : (k : ℝ) ^ 2 ≤ T / t := by
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      have := pow_le_pow_left₀ hk0 hk_le_sqrt 2
      rwa [Real.sq_sqrt (le_of_lt hTt_pos)] at this
    have hmul : (k : ℝ) ^ 2 * t ≤ T := by
      have := mul_le_mul_of_nonneg_right hk2 ht0.le
      rwa [div_mul_cancel₀ T (ne_of_gt ht0)] at this
    exact le_trans hpsi hmul
  have hcd := zlog_card_sumsetPow_ge (P := p) hp S hSne k hk1
  have hR_lt : R.card < p := by simpa [R] using hET_lt
  have hmin_lt : min p (k * S.card - (k - 1)) < p := by
    have hle : min p (k * S.card - (k - 1)) ≤ (zSumsetPow S k).card := hcd
    have hle2 : (zSumsetPow S k).card ≤ R.card := Finset.card_le_card hsubset
    exact lt_of_le_of_lt (le_trans hle hle2) hR_lt
  have hmin_eq : min p (k * S.card - (k - 1)) = k * S.card - (k - 1) := by
    by_cases h : p ≤ k * S.card - (k - 1)
    · rw [Nat.min_eq_left h] at hmin_lt; omega
    · rw [Nat.min_eq_right (le_of_not_ge h)]
  have hSpos : 1 ≤ S.card := Nat.succ_le_of_lt (Finset.card_pos.mpr hSne)
  have harith : k * (S.card - 1) + 1 ≤ R.card := by
    have h1 : k * S.card - (k - 1) ≤ R.card := by
      calc k * S.card - (k - 1) = min p (k * S.card - (k - 1)) := hmin_eq.symm
        _ ≤ (zSumsetPow S k).card := hcd
        _ ≤ R.card := Finset.card_le_card hsubset
    have hmul : k * S.card = k * (S.card - 1) + k := by
      have hdist : k * (S.card - 1) = k * S.card - k := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hle : k ≤ k * S.card := by
        have := Nat.mul_le_mul_left k hSpos
        simpa using this
      omega
    have heq : k * S.card - (k - 1) = k * (S.card - 1) + 1 := by
      rw [hmul]; omega
    rwa [heq] at h1
  have hkRpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hreal : (k : ℝ) * ((S.card : ℝ) - 1) ≤ (R.card : ℝ) := by
    have hSposR : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSpos
    have hcast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub hSpos]; norm_num
    have harith' : k * (S.card - 1) ≤ R.card := by omega
    have h1 : ((k * (S.card - 1) : ℕ) : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast harith'
    push_cast at h1
    rwa [hcast] at h1
  have hdiv : (S.card : ℝ) - 1 ≤ (R.card : ℝ) / (k : ℝ) := by
    have hreal' : ((S.card : ℝ) - 1) * (k : ℝ) ≤ (R.card : ℝ) := by
      rw [mul_comm]; exact hreal
    exact (le_div_iff₀ hkRpos).mpr hreal'
  have hrecip : (1 : ℝ) / (k : ℝ) ≤ 2 * Real.sqrt (t / T) := by
    have h1 : (1 : ℝ) / (k : ℝ) ≤ 2 / Real.sqrt (T / t) := by
      rw [div_le_div_iff₀ hkRpos (by positivity : 0 < Real.sqrt (T / t))]
      nlinarith [hk_ge_half]
    have h2 : 2 / Real.sqrt (T / t) = 2 * Real.sqrt (t / T) := by
      have hprod : Real.sqrt (T / t) * Real.sqrt (t / T) = 1 := by
        rw [← Real.sqrt_mul (le_of_lt hTt_pos)]
        have : (T / t) * (t / T) = 1 := by
          field_simp [ne_of_gt ht0, ne_of_gt (lt_of_lt_of_le ht0 htT)]
        rw [this, Real.sqrt_one]
      have hne : Real.sqrt (T / t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hTt_pos)
      rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hprod]
    rw [h2] at h1
    exact h1
  calc (S.card : ℝ) ≤ ((S.card : ℝ) - 1) + 1 := by linarith
    _ ≤ (R.card : ℝ) / (k : ℝ) + 1 := by linarith [hdiv]
    _ = (R.card : ℝ) * (1 / (k : ℝ)) + 1 := by ring
    _ ≤ (R.card : ℝ) * (2 * Real.sqrt (t / T)) + 1 := by
        have := mul_le_mul_of_nonneg_left hrecip (Nat.cast_nonneg (R.card : ℕ))
        linarith
    _ = 1 + 2 * (R.card : ℝ) * Real.sqrt (t / T) := by ring

noncomputable def zDiffSet {p r : ℕ} (B0 : Fin r → ZMod p) (b : Fin r) :
    Finset (ZMod p) :=
  ((Finset.univ : Finset (Fin r)).erase b).image (fun a => B0 a - B0 b)

lemma zDiffSet_card {p r : ℕ} (B0 : Fin r → ZMod p)
    (hB0 : Function.Injective B0) (b : Fin r) :
    (zDiffSet B0 b).card = r - 1 := by
  classical
  dsimp only [zDiffSet]
  have hinj : Function.Injective (fun a : Fin r => B0 a - B0 b) := by
    intro a1 a2 h
    apply hB0
    have := congrArg (fun z : ZMod p => z + B0 b) h
    simpa using this
  rw [Finset.card_image_of_injective _ hinj]
  rw [Finset.card_erase_of_mem (Finset.mem_univ b)]
  simp

lemma zDiffSet_zero_notMem {p r : ℕ} (B0 : Fin r → ZMod p)
    (hB0 : Function.Injective B0) (b : Fin r) :
    (0 : ZMod p) ∉ zDiffSet B0 b := by
  classical
  intro h
  rcases Finset.mem_image.mp h with ⟨a, ha, hEq⟩
  have hab : a = b := by
    apply hB0
    have := congrArg (fun z : ZMod p => z + B0 b) hEq
    simpa using this
  exact (Finset.mem_erase.mp ha).1 hab

lemma zDiffSet_filter_card {p n r : ℕ} [NeZero p]
    (A : Fin n → ZMod p) (B0 : Fin r → ZMod p)
    (hB0 : Function.Injective B0) (b : Fin r) (θ : ZMod p) (δ : ℝ) :
    ((zDiffSet B0 b).filter (fun v => v * θ ∈ ballFp A δ)).card =
      (((Finset.univ : Finset (Fin r)).erase b).filter
        (fun a : Fin r => distFp A (θ * (B0 a - B0 b)) ≤ δ)).card := by
  classical
  have hinj : Function.Injective (fun a : Fin r => B0 a - B0 b) := by
    intro a1 a2 h
    apply hB0
    have := congrArg (fun z : ZMod p => z + B0 b) h
    simpa using this
  dsimp only [zDiffSet]
  rw [Finset.filter_image]
  rw [Finset.card_image_of_injective _ hinj]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro a _
  simp only [ballFp, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcomm : (B0 a - B0 b) * θ = θ * (B0 a - B0 b) := by ring
  rw [hcomm]

lemma zHExp_level_bound_caseA {p n r : ℕ} [Fact p.Prime]
    (cH : ℝ) (hcH : 0 < cH)
    (A : Fin n → ZMod p) (B0 : Fin r → ZMod p)
    (hB0 : Function.Injective B0)
    (m : ℕ) (hm : 1 ≤ m) (hr2 : 2 ≤ r) (hn : 0 < n)
    (δ : ℝ) (hδpos : 0 < δ)
    (Ω : ℝ) (hΩ : 0 ≤ Ω)
    (hhit : ∀ V : Finset (ZMod p), (0 : ZMod p) ∉ V → V.card = r - 1 →
      (((hitSetFp V (2 / 3) (ballFp A δ)).erase 0).card : ℝ) / (p : ℝ) ≤
        Ω * δ / ((n : ℝ) * ((r : ℝ) - 1)))
    (T : ℝ) (hTdef : T = cH * (m : ℝ) * (r : ℝ) * δ ^ 2 / 24) :
    let E_T : Finset (ZMod p) :=
      Finset.univ.filter fun θ : ZMod p => zHExp cH A B0 m θ ≤ T
    ((E_T.card : ℝ) / (p : ℝ) ≤
      4 * Ω * δ / ((n : ℝ) * (r : ℝ)) + 2 / (p : ℝ)) := by
  classical
  intro E_T
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hrm1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by linarith
  let badB : ZMod p → Fin r → ℝ := fun θ b =>
    ∑ a : Fin r,
      if a ≠ b ∧ δ < distFp A (θ * (B0 a - B0 b)) then (1 : ℝ) else 0
  let badTotal : ZMod p → ℝ := fun θ => ∑ b : Fin r, badB θ b
  have hbadB_eq_card : ∀ θ b,
      badB θ b = ((((Finset.univ : Finset (Fin r)).erase b).filter
        (fun a : Fin r => δ < distFp A (θ * (B0 a - B0 b)))).card : ℝ) := by
    intro θ b
    dsimp only [badB]
    have hboole := Finset.sum_boole (R := ℝ)
      (p := fun a : Fin r => a ≠ b ∧ δ < distFp A (θ * (B0 a - B0 b)))
      (s := Finset.univ)
    rw [hboole]
    have hfilt : ((Finset.univ : Finset (Fin r)).filter
          (fun a : Fin r => a ≠ b ∧ δ < distFp A (θ * (B0 a - B0 b)))) =
        ((Finset.univ : Finset (Fin r)).erase b).filter
          (fun a : Fin r => δ < distFp A (θ * (B0 a - B0 b))) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      tauto
    rw [hfilt]
  have hbad_ineq : ∀ θ ∈ E_T, badTotal θ ≤ (r : ℝ) ^ 2 / 24 := by
    intro θ hθ
    have hz_le : zHExp cH A B0 m θ ≤ T := (Finset.mem_filter.mp hθ).2
    have hpair_le : ∀ a b : Fin r,
        (if a ≠ b ∧ δ < distFp A (θ * (B0 a - B0 b)) then (1 : ℝ) else 0) *
            δ ^ 2 ≤ (distFp A (θ * (B0 a - B0 b))) ^ 2 := by
      intro a b
      by_cases h : a ≠ b ∧ δ < distFp A (θ * (B0 a - B0 b))
      · rw [if_pos h, one_mul]
        have hd_nonneg : 0 ≤ distFp A (θ * (B0 a - B0 b)) := distFp_nonneg A _
        nlinarith [h.2, hd_nonneg]
      · rw [if_neg h, zero_mul]
        positivity
    have hsum_le : badTotal θ * δ ^ 2 ≤
        ∑ b : Fin r, ∑ a : Fin r,
          (distFp A (θ * (B0 a - B0 b))) ^ 2 := by
      dsimp only [badTotal, badB]
      rw [Finset.sum_mul]
      calc (∑ b : Fin r, (∑ a : Fin r,
            if a ≠ b ∧ δ < distFp A (θ * (B0 a - B0 b)) then (1 : ℝ) else 0) * δ ^ 2)
          = ∑ b : Fin r, ∑ a : Fin r,
              (if a ≠ b ∧ δ < distFp A (θ * (B0 a - B0 b)) then (1 : ℝ) else 0) *
                δ ^ 2 := by
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.sum_mul]
        _ ≤ ∑ b : Fin r, ∑ a : Fin r,
              (distFp A (θ * (B0 a - B0 b))) ^ 2 := by
            apply Finset.sum_le_sum; intro b _
            apply Finset.sum_le_sum; intro a _
            exact hpair_le a b
    have hsum_comm : (∑ b : Fin r, ∑ a : Fin r,
          (distFp A (θ * (B0 a - B0 b))) ^ 2) =
        ∑ a : Fin r, ∑ b : Fin r,
          (distFp A (θ * (B0 a - B0 b))) ^ 2 := Finset.sum_comm
    have hz_def : zHExp cH A B0 m θ =
        cH * (m : ℝ) / (r : ℝ) *
          ∑ a : Fin r, ∑ b : Fin r,
            (distFp A (θ * (B0 a - B0 b))) ^ 2 := rfl
    have hfactor_pos : 0 < cH * (m : ℝ) / (r : ℝ) * δ ^ 2 := by positivity
    have hT_eq : T = (cH * (m : ℝ) / (r : ℝ) * δ ^ 2) *
        ((r : ℝ) ^ 2 / 24) := by
      rw [hTdef]
      field_simp [hrR.ne']
    have h1 : badTotal θ * (cH * (m : ℝ) / (r : ℝ) * δ ^ 2) ≤
        ((r : ℝ) ^ 2 / 24) * (cH * (m : ℝ) / (r : ℝ) * δ ^ 2) := by
      calc badTotal θ * (cH * (m : ℝ) / (r : ℝ) * δ ^ 2)
          = (cH * (m : ℝ) / (r : ℝ)) * (badTotal θ * δ ^ 2) := by ring
        _ ≤ (cH * (m : ℝ) / (r : ℝ)) *
              (∑ a : Fin r, ∑ b : Fin r,
                (distFp A (θ * (B0 a - B0 b))) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hsum_le' := hsum_le
            rw [hsum_comm] at hsum_le'
            exact hsum_le'
        _ ≤ T := by
            rw [hz_def] at hz_le
            exact hz_le
        _ = ((r : ℝ) ^ 2 / 24) * (cH * (m : ℝ) / (r : ℝ) * δ ^ 2) := by
            rw [hT_eq]; ring
    have h2' : badTotal θ ≤ (r : ℝ) ^ 2 / 24 := by
      have h3 : badTotal θ * (cH * (m : ℝ) / (r : ℝ) * δ ^ 2) ≤
          ((r : ℝ) ^ 2 / 24) * (cH * (m : ℝ) / (r : ℝ) * δ ^ 2) := h1
      exact (mul_le_mul_iff_left₀ hfactor_pos).mp h3
    exact h2'
  have hgood_ge : ∀ θ ∈ E_T,
      (r : ℝ) / 2 ≤ (((Finset.univ : Finset (Fin r)).filter
        (fun b : Fin r => badB θ b ≤ ((r : ℝ) - 1) / 3)).card : ℝ) := by
    intro θ hθ
    let Good : Finset (Fin r) :=
      (Finset.univ : Finset (Fin r)).filter
        (fun b : Fin r => badB θ b ≤ ((r : ℝ) - 1) / 3)
    by_contra hnot
    have hcard_lt : (Good.card : ℝ) < (r : ℝ) / 2 := lt_of_not_ge hnot
    let NG : Finset (Fin r) := (Finset.univ : Finset (Fin r)) \ Good
    have hGood_le : Good.card ≤ r := by
      calc Good.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
        _ = r := by simp
    have hNGnat : NG.card = r - Good.card := by
      dsimp only [NG]
      rw [Finset.card_sdiff]
      simp
    have hNGcard : (NG.card : ℝ) = (r : ℝ) - (Good.card : ℝ) := by
      rw [hNGnat, Nat.cast_sub hGood_le]
    have hNGgt : (r : ℝ) / 2 < (NG.card : ℝ) := by linarith
    have hgt : ∀ b ∈ NG, (((r : ℝ) - 1) / 3) < badB θ b := by
      intro b hb
      have hbNotGood : b ∉ Good := (Finset.mem_sdiff.mp hb).2
      have hnotLE : ¬ (badB θ b ≤ ((r : ℝ) - 1) / 3) := by
        intro hle
        apply hbNotGood
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ b, hle⟩
      linarith
    have hex : ∃ b ∈ NG, (((r : ℝ) - 1) / 3) < badB θ b := by
      have hNGposR : (0 : ℝ) < (NG.card : ℝ) := by linarith [hNGgt, hrR]
      have hNGpos : 0 < NG.card := by exact_mod_cast hNGposR
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hNGpos
      exact ⟨b, hb, hgt b hb⟩
    have hsum_gt : (NG.card : ℝ) * (((r : ℝ) - 1) / 3) <
        ∑ b ∈ NG, badB θ b := by
      have hconst : (NG.card : ℝ) * (((r : ℝ) - 1) / 3) =
          ∑ _b ∈ NG, (((r : ℝ) - 1) / 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      exact Finset.sum_lt_sum (fun b hb => le_of_lt (hgt b hb)) hex
    have hsum_le_total : (∑ b ∈ NG, badB θ b) ≤ badTotal θ := by
      dsimp only [badTotal]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.sdiff_subset
      · intro b hb hbnot
        dsimp only [badB]
        apply Finset.sum_nonneg; intro a _
        split_ifs <;> norm_num
    have hchain : (r : ℝ) / 2 * (((r : ℝ) - 1) / 3) < badTotal θ := by
      have hpos : 0 < ((r : ℝ) - 1) / 3 := by linarith
      have h1 := mul_lt_mul_of_pos_right hNGgt hpos
      linarith [h1, hsum_gt, hsum_le_total]
    have hbad := hbad_ineq θ hθ
    have hgap : (r : ℝ) ^ 2 / 24 < (r : ℝ) / 2 * (((r : ℝ) - 1) / 3) := by
      have : (r : ℝ) / 2 * (((r : ℝ) - 1) / 3) -
          (r : ℝ) ^ 2 / 24 = (r : ℝ) * (3 * (r : ℝ) - 4) / 24 := by ring
      have hpos : 0 < (r : ℝ) * (3 * (r : ℝ) - 4) / 24 := by
        apply div_pos
        · apply mul_pos hrR; nlinarith
        · norm_num
      linarith
    linarith
  -- double counting E_T and hit sets
  let hitB : Fin r → Finset (ZMod p) := fun b =>
    let V := zDiffSet B0 b
    hitSetFp V (2 / 3) (ballFp A δ)
  have hcoverage : ∀ θ ∈ E_T,
      (r : ℝ) / 2 ≤
        ∑ b : Fin r, (if θ ∈ hitB b then (1 : ℝ) else 0) := by
    intro θ hθ
    have hgg := hgood_ge θ hθ
    let Good : Finset (Fin r) :=
      (Finset.univ : Finset (Fin r)).filter
        (fun b : Fin r => badB θ b ≤ ((r : ℝ) - 1) / 3)
    have hsum_good : (∑ b : Fin r, (if θ ∈ hitB b then (1 : ℝ) else 0)) =
        ∑ b : Fin r, (if b ∈ Good then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl; intro b _
      have hiff : θ ∈ hitB b ↔ b ∈ Good := by
        dsimp only [hitB, Good]
        rw [Finset.mem_filter]
        constructor
        · intro hhit
          have hhit' : (2 / 3) * ((zDiffSet B0 b).card : ℝ) ≤
              (((zDiffSet B0 b).filter
                (fun v => v * θ ∈ ballFp A δ)).card : ℝ) := by
            dsimp only [hitSetFp] at hhit
            rw [Finset.mem_filter] at hhit
            exact hhit.2
          rw [zDiffSet_card B0 hB0 b] at hhit'
          rw [zDiffSet_filter_card A B0 hB0 b θ δ] at hhit'
          have hcardnear : (((Finset.univ : Finset (Fin r)).erase b).filter
                (fun a : Fin r => distFp A (θ * (B0 a - B0 b)) ≤ δ)).card +
              (((Finset.univ : Finset (Fin r)).erase b).filter
                (fun a : Fin r => δ < distFp A (θ * (B0 a - B0 b)))).card = r - 1 := by
            have h := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin r)).erase b)
              (p := fun a : Fin r => distFp A (θ * (B0 a - B0 b)) ≤ δ)
            rw [Finset.card_erase_of_mem (Finset.mem_univ b)] at h
            have hcard_univ : (Finset.univ : Finset (Fin r)).card = r := by simp
            rw [hcard_univ] at h
            have hnot : ((Finset.univ : Finset (Fin r)).erase b).filter
                (fun a : Fin r => ¬ distFp A (θ * (B0 a - B0 b)) ≤ δ) =
                ((Finset.univ : Finset (Fin r)).erase b).filter
                (fun a : Fin r => δ < distFp A (θ * (B0 a - B0 b))) := by
              apply Finset.filter_congr; intro a _
              exact not_le
            rw [hnot] at h
            exact h
          have hbadR : badB θ b =
              ((((Finset.univ : Finset (Fin r)).erase b).filter
                (fun a : Fin r => δ < distFp A (θ * (B0 a - B0 b)))).card : ℝ) :=
            hbadB_eq_card θ b
          have hrm1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ r)]
            norm_num
          have hcast_near : ((((Finset.univ : Finset (Fin r)).erase b).filter
                (fun a : Fin r => distFp A (θ * (B0 a - B0 b)) ≤ δ)).card : ℝ) =
              ((r : ℝ) - 1) - badB θ b := by
            have hcast : ((((Finset.univ : Finset (Fin r)).erase b).filter
                  (fun a : Fin r => distFp A (θ * (B0 a - B0 b)) ≤ δ)).card : ℝ) +
                ((((Finset.univ : Finset (Fin r)).erase b).filter
                  (fun a : Fin r => δ < distFp A (θ * (B0 a - B0 b)))).card : ℝ) =
                (r : ℝ) - 1 := by
              have hc := congrArg (fun k : ℕ => (k : ℝ)) hcardnear
              push_cast at hc
              rwa [hrm1] at hc
            linarith [hbadR, hcast]
          have hnear_ge : (2 / 3) * ((r : ℝ) - 1) ≤
              ((r : ℝ) - 1) - badB θ b := by
            rw [hcast_near] at hhit'
            rw [hrm1] at hhit'
            exact hhit'
          have hbad_le : badB θ b ≤ ((r : ℝ) - 1) / 3 := by linarith
          exact ⟨Finset.mem_univ b, hbad_le⟩
        · intro hbGood
          have hbad_le : badB θ b ≤ ((r : ℝ) - 1) / 3 := hbGood.2
          dsimp only [hitSetFp]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [zDiffSet_card B0 hB0 b, zDiffSet_filter_card A B0 hB0 b θ δ]
          have hcardnear : (((Finset.univ : Finset (Fin r)).erase b).filter
                (fun a : Fin r => distFp A (θ * (B0 a - B0 b)) ≤ δ)).card +
              (((Finset.univ : Finset (Fin r)).erase b).filter
                (fun a : Fin r => δ < distFp A (θ * (B0 a - B0 b)))).card = r - 1 := by
            have h := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin r)).erase b)
              (p := fun a : Fin r => distFp A (θ * (B0 a - B0 b)) ≤ δ)
            rw [Finset.card_erase_of_mem (Finset.mem_univ b)] at h
            have hcard_univ : (Finset.univ : Finset (Fin r)).card = r := by simp
            rw [hcard_univ] at h
            have hnot : ((Finset.univ : Finset (Fin r)).erase b).filter
                (fun a : Fin r => ¬ distFp A (θ * (B0 a - B0 b)) ≤ δ) =
                ((Finset.univ : Finset (Fin r)).erase b).filter
                (fun a : Fin r => δ < distFp A (θ * (B0 a - B0 b))) := by
              apply Finset.filter_congr; intro a _
              exact not_le
            rw [hnot] at h
            exact h
          have hbadR : badB θ b =
              ((((Finset.univ : Finset (Fin r)).erase b).filter
                (fun a : Fin r => δ < distFp A (θ * (B0 a - B0 b)))).card : ℝ) :=
            hbadB_eq_card θ b
          have hrm1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ r)]
            norm_num
          have hcast_near : ((((Finset.univ : Finset (Fin r)).erase b).filter
                (fun a : Fin r => distFp A (θ * (B0 a - B0 b)) ≤ δ)).card : ℝ) =
              ((r : ℝ) - 1) - badB θ b := by
            have hcast : ((((Finset.univ : Finset (Fin r)).erase b).filter
                  (fun a : Fin r => distFp A (θ * (B0 a - B0 b)) ≤ δ)).card : ℝ) +
                ((((Finset.univ : Finset (Fin r)).erase b).filter
                  (fun a : Fin r => δ < distFp A (θ * (B0 a - B0 b)))).card : ℝ) =
                (r : ℝ) - 1 := by
              have hc := congrArg (fun k : ℕ => (k : ℝ)) hcardnear
              push_cast at hc
              rwa [hrm1] at hc
            linarith [hbadR, hcast]
          rw [hcast_near]
          have hrm1' : (r : ℝ) - 1 = ((r - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ r)]
            norm_num
          rw [hrm1']
          have : (2 / 3 : ℝ) * ((r - 1 : ℕ) : ℝ) ≤
              ((r - 1 : ℕ) : ℝ) - badB θ b := by
            have hrb : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
          exact this
      by_cases h : θ ∈ hitB b
      · have hb : b ∈ Good := (hiff).mp h
        simp [h, hb]
      · have hb : b ∉ Good := fun hb => h ((hiff).mpr hb)
        simp [h, hb]
    rw [hsum_good]
    have hsum_good_card : (∑ b : Fin r, (if b ∈ Good then (1 : ℝ) else 0)) =
        (Good.card : ℝ) := by
      have hboole := Finset.sum_boole (R := ℝ)
        (p := fun b : Fin r => b ∈ Good) (s := Finset.univ)
      rw [hboole]
      have hfilt : ((Finset.univ : Finset (Fin r)).filter
          (fun b : Fin r => b ∈ Good)) = Good := by
        ext b
        simp
      rw [hfilt]
    rw [hsum_good_card]
    simpa only [Good] using hgg
  have hdouble : (E_T.card : ℝ) * ((r : ℝ) / 2) ≤
      ∑ b : Fin r, ((hitB b).card : ℝ) := by
    calc (E_T.card : ℝ) * ((r : ℝ) / 2)
        = ∑ _θ ∈ E_T, ((r : ℝ) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ θ ∈ E_T, ∑ b : Fin r, (if θ ∈ hitB b then (1 : ℝ) else 0) := by
            apply Finset.sum_le_sum; intro θ hθ
            exact hcoverage θ hθ
      _ = ∑ b : Fin r, ∑ θ ∈ E_T, (if θ ∈ hitB b then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm]
      _ ≤ ∑ b : Fin r, ((hitB b).card : ℝ) := by
            apply Finset.sum_le_sum; intro b _
            rw [Finset.sum_boole (R := ℝ) (p := fun θ : ZMod p => θ ∈ hitB b) (s := E_T)]
            have hsub : E_T.filter (fun θ : ZMod p => θ ∈ hitB b) ⊆ hitB b :=
              by
                intro x hx
                rw [Finset.mem_filter] at hx
                exact hx.2
            exact_mod_cast Finset.card_le_card hsub
  have hhit_bound : ∀ b : Fin r, ((hitB b).card : ℝ) ≤
      Ω * δ * (p : ℝ) / ((n : ℝ) * ((r : ℝ) - 1)) + 1 := by
    intro b
    have h0 : (0 : ZMod p) ∈ hitB b := by
      dsimp only [hitB]
      let V := zDiffSet B0 b
      have hcardV : V.card = r - 1 := zDiffSet_card B0 hB0 b
      have hball0 : (0 : ZMod p) ∈ ballFp A δ := by
        simp only [ballFp, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [distFp_zero hn]
        exact hδpos.le
      have hfilter : (V.filter (fun v => v * (0 : ZMod p) ∈ ballFp A δ)) = V := by
        apply Finset.filter_eq_self.mpr
        intro v _
        simpa using hball0
      have hmem : (0 : ZMod p) ∈ hitSetFp V (2 / 3) (ballFp A δ) := by
        dsimp only [hitSetFp]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hfilter, hcardV]
        have hr1nn : (0 : ℝ) ≤ ((r : ℝ) - 1) := by linarith
        nlinarith
      exact hmem
    have hcard_erase := Finset.card_erase_add_one h0
    have hcast := congrArg (fun k : ℕ => (k : ℝ)) hcard_erase
    push_cast at hcast
    have hbound := hhit (zDiffSet B0 b)
      (zDiffSet_zero_notMem B0 hB0 b) (zDiffSet_card B0 hB0 b)
    calc ((hitB b).card : ℝ)
        = (((hitB b).erase 0).card : ℝ) + 1 := by
            rw [← hcast]
        _ ≤ Ω * δ * (p : ℝ) / ((n : ℝ) * ((r : ℝ) - 1)) + 1 := by
            have hhitb : hitB b = hitSetFp (zDiffSet B0 b) (2 / 3) (ballFp A δ) := rfl
            rw [hhitb]
            have hmul := mul_le_mul_of_nonneg_right hbound hpR.le
            have hleft : (((hitSetFp (zDiffSet B0 b) (2 / 3)
                  (ballFp A δ)).erase 0).card : ℝ) / (p : ℝ) * (p : ℝ) =
                (((hitSetFp (zDiffSet B0 b) (2 / 3)
                  (ballFp A δ)).erase 0).card : ℝ) := by
              field_simp [hpR.ne']
            have hright : Ω * δ / ((n : ℝ) * ((r : ℝ) - 1)) * (p : ℝ) =
                Ω * δ * (p : ℝ) / ((n : ℝ) * ((r : ℝ) - 1)) := by ring
            rw [hleft, hright] at hmul
            linarith
  have hsum_hit : (∑ b : Fin r, ((hitB b).card : ℝ)) ≤
      (r : ℝ) * (Ω * δ * (p : ℝ) / ((n : ℝ) * ((r : ℝ) - 1)) + 1) := by
    calc (∑ b : Fin r, ((hitB b).card : ℝ))
        ≤ ∑ _b : Fin r, (Ω * δ * (p : ℝ) / ((n : ℝ) * ((r : ℝ) - 1)) + 1) :=
          Finset.sum_le_sum (fun b _ => hhit_bound b)
      _ = (r : ℝ) * (Ω * δ * (p : ℝ) / ((n : ℝ) * ((r : ℝ) - 1)) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hmain : (E_T.card : ℝ) * ((r : ℝ) / 2) ≤
      (r : ℝ) * (Ω * δ * (p : ℝ) / ((n : ℝ) * ((r : ℝ) - 1)) + 1) :=
    le_trans hdouble hsum_hit
  have hr_half_pos : (0 : ℝ) < (r : ℝ) / 2 := by positivity
  have hres : (E_T.card : ℝ) / (p : ℝ) ≤
      ((r : ℝ) * (Ω * δ * (p : ℝ) / ((n : ℝ) * ((r : ℝ) - 1)) + 1)) /
        (p : ℝ) / ((r : ℝ) / 2) := by
    have h1 : (E_T.card : ℝ) / (p : ℝ) * ((r : ℝ) / 2) ≤
        ((r : ℝ) * (Ω * δ * (p : ℝ) / ((n : ℝ) * ((r : ℝ) - 1)) + 1)) / (p : ℝ) := by
      calc (E_T.card : ℝ) / (p : ℝ) * ((r : ℝ) / 2)
          = (E_T.card : ℝ) * ((r : ℝ) / 2) / (p : ℝ) := by ring
        _ ≤ ((r : ℝ) * (Ω * δ * (p : ℝ) / ((n : ℝ) * ((r : ℝ) - 1)) + 1)) / (p : ℝ) :=
            div_le_div_of_nonneg_right hmain hpR.le
    exact (le_div_iff₀ hr_half_pos).mpr h1
  calc (E_T.card : ℝ) / (p : ℝ)
      ≤ ((r : ℝ) * (Ω * δ * (p : ℝ) / ((n : ℝ) * ((r : ℝ) - 1)) + 1)) /
          (p : ℝ) / ((r : ℝ) / 2) := hres
    _ = 2 * (Ω * δ / ((n : ℝ) * ((r : ℝ) - 1)) + 1 / (p : ℝ)) := by
        field_simp [hrR.ne', hpR.ne']
    _ ≤ 4 * Ω * δ / ((n : ℝ) * (r : ℝ)) + 2 / (p : ℝ) := by
        have hden1 : (0 : ℝ) < (n : ℝ) * ((r : ℝ) - 1) :=
          mul_pos hnR (by linarith)
        have hden2 : (0 : ℝ) < (n : ℝ) * (r : ℝ) := mul_pos hnR hrR
        have h1 : 2 * (Ω * δ / ((n : ℝ) * ((r : ℝ) - 1))) ≤
            4 * Ω * δ / ((n : ℝ) * (r : ℝ)) := by
          have hleft_eq : 2 * (Ω * δ / ((n : ℝ) * ((r : ℝ) - 1))) =
              (2 * (Ω * δ)) / ((n : ℝ) * ((r : ℝ) - 1)) := by
            field_simp [hden1.ne']
          rw [hleft_eq, div_le_div_iff₀ hden1 hden2]
          have hnonneg : 0 ≤ Ω * δ := mul_nonneg hΩ hδpos.le
          have hcoef_nonneg : 0 ≤ Ω * δ * (n : ℝ) := by positivity
          have hrle : 2 * (r : ℝ) ≤ 4 * ((r : ℝ) - 1) := by linarith [hr2R]
          have hmul := mul_le_mul_of_nonneg_left hrle hcoef_nonneg
          nlinarith [hmul]
        calc 2 * (Ω * δ / ((n : ℝ) * ((r : ℝ) - 1)) + 1 / (p : ℝ))
            = 2 * (Ω * δ / ((n : ℝ) * ((r : ℝ) - 1))) + 2 / (p : ℝ) := by ring
          _ ≤ 4 * Ω * δ / ((n : ℝ) * (r : ℝ)) + 2 / (p : ℝ) := by linarith

lemma zHExp_sum_bound_caseA {p n r : ℕ} [Fact p.Prime]
    (cH : ℝ) (hcH : 0 < cH)
    (A : Fin n → ZMod p) (B0 : Fin r → ZMod p)
    (hB0 : Function.Injective B0)
    (m : ℕ) (hm : 1 ≤ m) (hr2 : 2 ≤ r) (hn2 : 2 ≤ n)
    (hmr_le_n : m * r ≤ n)
    (δ : ℝ) (hδpos : 0 < δ) (hδle1 : δ ≤ 1)
    (Ω : ℝ) (hΩ : 0 ≤ Ω)
    (hhit : ∀ V : Finset (ZMod p), (0 : ZMod p) ∉ V → V.card = r - 1 →
      (((hitSetFp V (2 / 3) (ballFp A δ)).erase 0).card : ℝ) / (p : ℝ) ≤
        Ω * δ / ((n : ℝ) * ((r : ℝ) - 1)))
    (hTail : Real.exp (-((cH * (m : ℝ) * (r : ℝ) * δ ^ 2 / 24) - 1)) ≤
      1 / (n : ℝ) ^ 3)
    (hLevelLt : 4 * Ω * δ / ((n : ℝ) * (r : ℝ)) + 2 / (p : ℝ) < 1) :
    (1 / (p : ℝ)) * ∑ θ : ZMod p, Real.exp (- zHExp cH A B0 m θ) ≤
      (32 * Ω / Real.sqrt (cH / 24) + 1) /
          ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) +
        (cH * (n : ℝ) / 8 + 16) / (p : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  let T : ℝ := cH * (m : ℝ) * (r : ℝ) * δ ^ 2 / 24
  have hTpos : 0 < T := by
    dsimp only [T]
    positivity
  have hTge1 : 1 ≤ T := by
    have hRHS_lt_one : (1 : ℝ) / (n : ℝ) ^ 3 < 1 := by
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hn3 : (1 : ℝ) < (n : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn2R 3
        norm_num at h
        linarith
      rw [div_lt_one (pow_pos hnR 3)]
      exact hn3
    have htail_le : Real.exp (-(T - 1)) ≤ 1 / (n : ℝ) ^ 3 := by
      simpa only [T] using hTail
    by_contra hlt
    have hTle : T ≤ 1 := le_of_not_ge hlt
    have hexp_ge_one : 1 ≤ Real.exp (-(T - 1)) := by
      apply Real.one_le_exp
      linarith
    linarith
  let E_T : Finset (ZMod p) :=
    Finset.univ.filter fun θ : ZMod p => zHExp cH A B0 m θ ≤ T
  have hE_bound := zHExp_level_bound_caseA cH hcH A B0 hB0 m hm hr2 hnpos
    δ hδpos Ω hΩ hhit T rfl
  have hE_level : ((E_T.card : ℝ) / (p : ℝ)) ≤
      4 * Ω * δ / ((n : ℝ) * (r : ℝ)) + 2 / (p : ℝ) := by
    simpa only [E_T, T] using hE_bound
  have hElt : E_T.card < p := by
    have hltR : (E_T.card : ℝ) < (p : ℝ) := by
      have h1 : (E_T.card : ℝ) = ((E_T.card : ℝ) / (p : ℝ)) * (p : ℝ) := by
        field_simp [hpR.ne']
      have h2 : ((E_T.card : ℝ) / (p : ℝ)) * (p : ℝ) < 1 * (p : ℝ) :=
        mul_lt_mul_of_pos_right (lt_of_le_of_lt hE_level hLevelLt) hpR
      rw [h1]
      simpa using h2
    exact_mod_cast hltR
  have hnonneg : ∀ θ : ZMod p, 0 ≤ zHExp cH A B0 m θ :=
    fun θ => zHExp_nonneg cH hcH.le A B0 m θ (by omega : 0 < r)
  have hzero : zHExp cH A B0 m 0 = 0 := zHExp_zero cH A B0 m hnpos
  have hsub : ∀ ξ η : ZMod p,
      Real.sqrt (zHExp cH A B0 m (ξ + η)) ≤
        Real.sqrt (zHExp cH A B0 m ξ) + Real.sqrt (zHExp cH A B0 m η) :=
    fun ξ η => sqrt_zHExp_subadd cH hcH.le A B0 m (by omega : 0 < r) ξ η
  let L : ℝ := 4 * Ω * δ / ((n : ℝ) * (r : ℝ)) + 2 / (p : ℝ)
  have hshell := zlog_cd_shell_bound hp (Ψ := fun θ : ZMod p => zHExp cH A B0 m θ)
    hnonneg hzero hsub T hTpos L hLevelLt (by simpa only [L, E_T, T] using hE_level)
  -- bounds for the three terms
  have hdelta_sq_le : δ ^ 2 ≤ 1 := by
    nlinarith [hδpos, hδle1]
  have hT_le_n : T ≤ cH * (n : ℝ) / 8 := by
    have hmrR : ((m * r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmr_le_n
    dsimp only [T]
    have hmr_nonneg : (0 : ℝ) ≤ (m : ℝ) * (r : ℝ) := by positivity
    have h1 : cH * (m : ℝ) * (r : ℝ) * δ ^ 2 / 24 ≤
        cH * (m : ℝ) * (r : ℝ) / 24 := by
      have hcHmr : 0 ≤ cH * (m : ℝ) * (r : ℝ) := by positivity
      apply div_le_div_of_nonneg_right _ (by norm_num)
      have hle := mul_le_mul_of_nonneg_left hdelta_sq_le hcHmr
      simpa using hle
    have h2 : cH * (m : ℝ) * (r : ℝ) / 24 ≤ cH * (n : ℝ) / 8 := by
      have hmrR2 : (m : ℝ) * (r : ℝ) ≤ (n : ℝ) := by
        have h : ((m * r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmr_le_n
        push_cast at h
        exact h
      have hcHnn : 0 ≤ cH := hcH.le
      have hmul := mul_le_mul_of_nonneg_left hmrR2 hcHnn
      have hcHn : 0 ≤ cH * (n : ℝ) := mul_nonneg hcHnn hnR.le
      have hrew : cH * (m : ℝ) * (r : ℝ) = cH * ((m : ℝ) * (r : ℝ)) := by ring
      rw [hrew]
      nlinarith [hmul, hcHn]
    linarith
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hinv_sqrt_le : (1 : ℝ) / Real.sqrt T ≤ 1 := by
    rw [div_le_one hsqrtT_pos]
    exact Real.one_le_sqrt.mpr hTge1
  have hsqrtT_eq : Real.sqrt T =
      Real.sqrt (cH * (m : ℝ) * (r : ℝ) / 24) * δ := by
    have hTarg : T = (cH * (m : ℝ) * (r : ℝ) / 24) * δ ^ 2 := by
      dsimp only [T]; ring
    rw [hTarg, Real.sqrt_mul (by positivity), Real.sqrt_sq hδpos.le]
  have hsqrt_mr3 : Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3) =
      (r : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ)) :=
    zlog_sqrt_mr3 m r (by omega)
  have hsqrt_cH : Real.sqrt (cH * (m : ℝ) * (r : ℝ) / 24) =
      Real.sqrt (cH / 24) * Real.sqrt ((m : ℝ) * (r : ℝ)) := by
    have harg : cH * (m : ℝ) * (r : ℝ) / 24 = (cH / 24) * ((m : ℝ) * (r : ℝ)) := by ring
    rw [harg, Real.sqrt_mul (by positivity)]
  have hcoef_eq :
      32 * Ω * δ / ((n : ℝ) * (r : ℝ) * Real.sqrt T) =
        (32 * Ω / Real.sqrt (cH / 24)) /
          ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) := by
    rw [hsqrtT_eq, hsqrt_cH, hsqrt_mr3]
    have hs1 : Real.sqrt (cH / 24) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2 : Real.sqrt ((m : ℝ) * (r : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hδpos.ne', hnR.ne', hrR.ne', hs1, hs2]
  have hterm1 : 8 * L / Real.sqrt T ≤
      32 * Ω * δ / ((n : ℝ) * (r : ℝ) * Real.sqrt T) + 16 / (p : ℝ) := by
    have heq : 8 * L / Real.sqrt T =
        32 * Ω * δ / ((n : ℝ) * (r : ℝ) * Real.sqrt T) +
          16 / ((p : ℝ) * Real.sqrt T) := by
      dsimp only [L]
      field_simp [hsqrtT_pos.ne', hpR.ne']
      ring
    rw [heq]
    have hright : 16 / ((p : ℝ) * Real.sqrt T) ≤ 16 / (p : ℝ) := by
      have hinv := mul_le_mul_of_nonneg_left hinv_sqrt_le
        (by positivity : (0 : ℝ) ≤ 16 / (p : ℝ))
      have heq2 : 16 / ((p : ℝ) * Real.sqrt T) =
          (16 / (p : ℝ)) * (1 / Real.sqrt T) := by ring
      rw [heq2]
      simpa using hinv
    linarith
  have htail_bound : Real.exp (-(T - 1)) ≤
      1 / ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) := by
    have htail_le : Real.exp (-(T - 1)) ≤ 1 / (n : ℝ) ^ 3 := by
      simpa only [T] using hTail
    have hr_le_n : r ≤ n := by
      have : r ≤ m * r := Nat.le_mul_of_pos_left r (by omega : 0 < m)
      exact le_trans this hmr_le_n
    have hmr3_le_n4 : (m : ℝ) * (r : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
      have hmr_leq : ((m * r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmr_le_n
      have hmr_cast : ((m * r : ℕ) : ℝ) = (m : ℝ) * (r : ℝ) := by push_cast; ring
      have hr_le_nR : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr_le_n
      have h1 : (m : ℝ) * (r : ℝ) ^ 3 = ((m : ℝ) * (r : ℝ)) * (r : ℝ) ^ 2 := by ring
      rw [h1]
      have h2 : (m : ℝ) * (r : ℝ) * (r : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 := by
        apply mul_le_mul
        · simpa [hmr_cast] using hmr_leq
        · exact pow_le_pow_left₀ hrR.le hr_le_nR 2
        · positivity
        · exact hnR.le
      have h3 : (n : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith [pow_pos hnR 3]
      linarith
    have hsqrt_le_n2 : Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3) ≤ (n : ℝ) ^ 2 := by
      have hmr3_nn : 0 ≤ (m : ℝ) * (r : ℝ) ^ 3 := by positivity
      have h := Real.sqrt_le_sqrt hmr3_le_n4
      have hsq : Real.sqrt ((n : ℝ) ^ 4) = (n : ℝ) ^ 2 := by
        have : (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 := by ring
        rw [this, Real.sqrt_sq (sq_nonneg _)]
      linarith
    have hden_le : (n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3) ≤ (n : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hsqrt_le_n2 hnR.le
      have hEq : (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 := by ring
      linarith
    have hden_pos : 0 < (n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3) :=
      mul_pos hnR (Real.sqrt_pos.mpr (by positivity))
    refine le_trans htail_le ?_
    apply one_div_le_one_div_of_le hden_pos hden_le
  have hpterm_le : T / (p : ℝ) + 16 / (p : ℝ) ≤
      (cH * (n : ℝ) / 8 + 16) / (p : ℝ) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hpR.le
    linarith
  calc (1 / (p : ℝ)) * ∑ θ : ZMod p, Real.exp (- zHExp cH A B0 m θ)
      ≤ 8 * L / Real.sqrt T + T / (p : ℝ) + Real.exp (-(T - 1)) := hshell
    _ ≤ (32 * Ω * δ / ((n : ℝ) * (r : ℝ) * Real.sqrt T) + 16 / (p : ℝ)) +
          T / (p : ℝ) + Real.exp (-(T - 1)) := by
        linarith [hterm1]
    _ ≤ (32 * Ω / Real.sqrt (cH / 24)) /
          ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) +
          (cH * (n : ℝ) / 8 + 16) / (p : ℝ) +
          1 / ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) := by
        rw [hcoef_eq]
        linarith [hpterm_le, htail_bound]
    _ ≤ (32 * Ω / Real.sqrt (cH / 24) + 1) /
          ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) +
          (cH * (n : ℝ) / 8 + 16) / (p : ℝ) := by
        have hden_pos : 0 < (n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3) :=
          mul_pos hnR (Real.sqrt_pos.mpr (by positivity))
        have hcombine : (32 * Ω / Real.sqrt (cH / 24)) /
              ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) +
            1 / ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) =
            (32 * Ω / Real.sqrt (cH / 24) + 1) /
              ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) := by ring
        linarith

lemma distFp_neg {p n : ℕ} [NeZero p] (A : Fin n → ZMod p) (ξ : ZMod p) :
    distFp A (-ξ) = distFp A ξ := by
  classical
  have hp0 : p ≠ 0 := NeZero.ne p
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp0
  have hchar : charFp A (-ξ) = (starRingEnd ℂ) (charFp A ξ) := by
    by_cases hξ : ξ = 0
    · subst hξ
      by_cases hn : n = 0
      · subst n
        simp [charFp]
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        rw [neg_zero, charFp_zero hnpos]
        simp
    · have hval : ((-ξ).val : ℝ) / (p : ℝ) = 1 - (ξ.val : ℝ) / (p : ℝ) := by
        rw [ZMod.neg_val, if_neg hξ]
        have hlt : ξ.val < p := ZMod.val_lt ξ
        have hcast : ((p - ξ.val : ℕ) : ℝ) = (p : ℝ) - (ξ.val : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hlt)]
        rw [hcast]
        field_simp [hpR.ne']
      have hterm : ∀ i : Fin n,
          zExp ((((-ξ).val : ℝ) / (p : ℝ)) * ((A i).val : ℝ)) =
            (starRingEnd ℂ) (zExp (((ξ.val : ℝ) / (p : ℝ)) * ((A i).val : ℝ))) := by
        intro i
        rw [hval]
        have harg : (1 - (ξ.val : ℝ) / (p : ℝ)) * ((A i).val : ℝ) =
            -(((ξ.val : ℝ) / (p : ℝ)) * ((A i).val : ℝ)) +
              ((((A i).val : ℤ) : ℤ) : ℝ) := by
          push_cast
          ring
        rw [harg, zExp_add_int]
        exact (zExp_conj _).symm
      rw [charFp_eq_zExp, charFp_eq_zExp]
      rw [map_mul, map_sum]
      congr 1
      · have hreal : (1 / (n : ℂ)) = (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hreal]
        exact (Complex.conj_ofReal _).symm
      · apply Finset.sum_congr rfl; intro i _
        exact hterm i
  unfold distFp
  rw [hchar, Complex.norm_conj]

lemma ballFp_card_le_eighth {p n : ℕ} [Fact p.Prime]
    (A : Fin n → ZMod p) (hA : Function.Injective A) (hn : 0 < n) :
    (((ballFp A (1 / (2 * Real.sqrt 2))).card : ℝ) / (p : ℝ)) ≤
      8 / (7 * (n : ℝ)) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let δ : ℝ := 1 / (2 * Real.sqrt 2)
  have hδ2 : δ ^ 2 = 1 / 8 := by
    dsimp only [δ]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsqrt2]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  let B : Finset (ZMod p) := ballFp A δ
  have hB : ∀ θ ∈ B, (7 / 8 : ℝ) ≤ ‖charFp A θ‖ ^ 2 := by
    intro θ hθ
    dsimp only [B, ballFp] at hθ
    rw [Finset.mem_filter] at hθ
    have hd : distFp A θ ≤ δ := hθ.2
    have hd2 : (distFp A θ) ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (distFp_nonneg A θ) hd 2
    rw [distFp_sq] at hd2
    rw [hδ2] at hd2
    linarith
  have hsum_le : (B.card : ℝ) * (7 / 8) ≤
      ∑ θ : ZMod p, ‖charFp A θ‖ ^ 2 := by
    have h1 : (B.card : ℝ) * (7 / 8) =
        ∑ _θ ∈ B, (7 / 8 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    calc (∑ _θ ∈ B, (7 / 8 : ℝ))
        ≤ ∑ θ ∈ B, ‖charFp A θ‖ ^ 2 := Finset.sum_le_sum (fun θ hθ => hB θ hθ)
      _ ≤ ∑ θ : ZMod p, ‖charFp A θ‖ ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
          intro θ _ _
          positivity
  have hparseval := parseval_charFp A hA
  have hsum_eq : (∑ θ : ZMod p, ‖charFp A θ‖ ^ 2) = (p : ℝ) / (n : ℝ) := by
    let S : ℝ := ∑ θ : ZMod p, ‖charFp A θ‖ ^ 2
    have h1 : (1 / (p : ℝ)) * S = 1 / (n : ℝ) := by
      dsimp only [S]
      exact hparseval
    have h2 : S = (p : ℝ) * (1 / (n : ℝ)) := by
      calc S = (1 / (p : ℝ)) * S * (p : ℝ) := by
            field_simp [hpR.ne']
        _ = (1 / (n : ℝ)) * (p : ℝ) := by rw [h1]
        _ = (p : ℝ) * (1 / (n : ℝ)) := by ring
    calc S = (p : ℝ) * (1 / (n : ℝ)) := h2
      _ = (p : ℝ) / (n : ℝ) := by ring
  rw [hsum_eq] at hsum_le
  have h7 : (0 : ℝ) < 7 / 8 := by norm_num
  have hcard_le : (B.card : ℝ) ≤ (p : ℝ) * (8 / (7 * (n : ℝ))) := by
    have h1 : (B.card : ℝ) ≤ ((p : ℝ) / (n : ℝ)) / (7 / 8) :=
      (le_div_iff₀ h7).mpr hsum_le
    have h2 : ((p : ℝ) / (n : ℝ)) / (7 / 8) = (p : ℝ) * (8 / (7 * (n : ℝ))) := by
      field_simp [hnR.ne']
    linarith
  rw [div_le_iff₀ hpR]
  calc (B.card : ℝ) ≤ (p : ℝ) * (8 / (7 * (n : ℝ))) := hcard_le
    _ = 8 / (7 * (n : ℝ)) * (p : ℝ) := by ring

lemma preimage_mul_ballFp_card_eq {p n : ℕ} [Fact p.Prime]
    (A : Fin n → ZMod p) (v0 : ZMod p) (hv0 : v0 ≠ 0) (δ : ℝ) :
    ((Finset.univ.filter fun θ : ZMod p => θ * v0 ∈ ballFp A δ).card : ℝ) =
      ((ballFp A δ).card : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let B : Finset (ZMod p) := ballFp A δ
  let P : Finset (ZMod p) := Finset.univ.filter fun θ : ZMod p => θ * v0 ∈ B
  have hcard : P.card = B.card := by
    symm
    apply Finset.card_bij (fun y _ => y * v0⁻¹)
    · intro y hy
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [B] at hy ⊢
      have hcancel : y * v0⁻¹ * v0 = y := by
        rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one]
      rwa [hcancel]
    · intro y1 _ y2 _ hEq
      have h := congrArg (fun z : ZMod p => z * v0) hEq
      simpa [mul_assoc, inv_mul_cancel₀ hv0] using h
    · intro θ hθ
      rw [Finset.mem_filter] at hθ
      refine ⟨θ * v0, hθ.2, ?_⟩
      dsimp only [B] at hθ
      rw [mul_assoc, mul_inv_cancel₀ hv0, mul_one]
  simpa only [P, B] using congrArg (fun k : ℕ => (k : ℝ)) hcard

lemma zHExp_sum_bound_caseB {p n r : ℕ} [Fact p.Prime]
    (cH : ℝ) (hcH : 0 < cH)
    (A : Fin n → ZMod p) (B0 : Fin r → ZMod p)
    (hA : Function.Injective A) (hB0 : Function.Injective B0)
    (m : ℕ) (hm : 1 ≤ m) (hr2 : 2 ≤ r) (hn2 : 2 ≤ n)
    (hmr_le_n : m * r ≤ n)
    (L0 : ℝ) (hrL0 : (r : ℝ) ≤ L0)
    (hTail : Real.exp (-((cH * (m : ℝ) / (4 * (r : ℝ))) - 1)) ≤
      1 / (n : ℝ) ^ 3) :
    (1 / (p : ℝ)) * ∑ θ : ZMod p, Real.exp (- zHExp cH A B0 m θ) ≤
      (128 / (7 * Real.sqrt cH) * L0 ^ 2 + 1) /
          ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) +
        (cH * (n : ℝ) / 4 + 16) / (p : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hr1R : (1 : ℝ) ≤ (r : ℝ) := by linarith
  have hmrR : (m : ℝ) * (r : ℝ) ≤ (n : ℝ) := by
    have h : ((m * r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmr_le_n
    push_cast at h
    exact h
  let b0 : Fin r := ⟨0, by omega⟩
  let b1 : Fin r := ⟨1, by omega⟩
  have hb01 : b0 ≠ b1 := by
    intro h
    have := congrArg Fin.val h
    simp [b0, b1] at this
  let v0 : ZMod p := B0 b0 - B0 b1
  have hv0 : v0 ≠ 0 := by
    intro h
    have hEq : B0 b0 = B0 b1 := sub_eq_zero.mp h
    exact hb01 (hB0 hEq)
  let δ : ℝ := 1 / (2 * Real.sqrt 2)
  have hδpos : 0 < δ := by dsimp only [δ]; positivity
  have hδ2 : δ ^ 2 = 1 / 8 := by
    dsimp only [δ]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsqrt2]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  let T : ℝ := cH * (m : ℝ) / (4 * (r : ℝ))
  have hTpos : 0 < T := by dsimp only [T]; positivity
  have hTge1 : 1 ≤ T := by
    have hRHS_lt_one : (1 : ℝ) / (n : ℝ) ^ 3 < 1 := by
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hn3 : (1 : ℝ) < (n : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn2R 3
        norm_num at h
        linarith
      rw [div_lt_one (pow_pos hnR 3)]
      exact hn3
    have htail_le : Real.exp (-(T - 1)) ≤ 1 / (n : ℝ) ^ 3 := by
      simpa only [T] using hTail
    by_contra hlt
    have hTle : T ≤ 1 := le_of_not_ge hlt
    have hexp_ge_one : 1 ≤ Real.exp (-(T - 1)) := by
      apply Real.one_le_exp; linarith
    linarith
  let E_T : Finset (ZMod p) :=
    Finset.univ.filter fun θ : ZMod p => zHExp cH A B0 m θ ≤ T
  have hH_ge : ∀ θ : ZMod p,
      (2 * cH * (m : ℝ) / (r : ℝ)) * (distFp A (θ * v0)) ^ 2 ≤
        zHExp cH A B0 m θ := by
    intro θ
    let f : Fin r → Fin r → ℝ := fun a b =>
      (distFp A (θ * (B0 a - B0 b))) ^ 2
    have hf_nonneg : ∀ a b : Fin r, 0 ≤ f a b := by
      intro a b; dsimp only [f]; positivity
    have hrow0 : f b0 b1 ≤ ∑ b : Fin r, f b0 b :=
      Finset.single_le_sum (fun b _ => hf_nonneg b0 b) (Finset.mem_univ b1)
    have hrow1 : f b1 b0 ≤ ∑ b : Fin r, f b1 b :=
      Finset.single_le_sum (fun b _ => hf_nonneg b1 b) (Finset.mem_univ b0)
    have hf_symm : f b1 b0 = f b0 b1 := by
      dsimp only [f]
      have hneg : θ * (B0 b1 - B0 b0) = -(θ * (B0 b0 - B0 b1)) := by ring
      rw [hneg, distFp_neg]
    have hrows_le : (∑ b : Fin r, f b0 b) + (∑ b : Fin r, f b1 b) ≤
        ∑ a : Fin r, ∑ b : Fin r, f a b := by
      have hsub : ({b0, b1} : Finset (Fin r)) ⊆ (Finset.univ : Finset (Fin r)) :=
        by intro x _; exact Finset.mem_univ x
      calc (∑ b : Fin r, f b0 b) + (∑ b : Fin r, f b1 b)
          = ∑ a ∈ ({b0, b1} : Finset (Fin r)), ∑ b : Fin r, f a b := by
              rw [Finset.sum_pair hb01]
        _ ≤ ∑ a : Fin r, ∑ b : Fin r, f a b := by
              apply Finset.sum_le_sum_of_subset_of_nonneg hsub
              intro a _ _
              exact Finset.sum_nonneg (fun b _ => hf_nonneg a b)
    have htwo_le : 2 * f b0 b1 ≤ ∑ a : Fin r, ∑ b : Fin r, f a b := by
      have h1 : f b0 b1 + f b1 b0 = 2 * f b0 b1 := by
        rw [hf_symm]; ring
      linarith [hrow0, hrow1, hrows_le]
    have hv0_eq : θ * v0 = θ * (B0 b0 - B0 b1) := rfl
    rw [hv0_eq]
    dsimp only [zHExp]
    have hfactor_nonneg : 0 ≤ cH * (m : ℝ) / (r : ℝ) := by positivity
    calc (2 * cH * (m : ℝ) / (r : ℝ)) * (distFp A (θ * (B0 b0 - B0 b1))) ^ 2
        = cH * (m : ℝ) / (r : ℝ) * (2 * f b0 b1) := by
            dsimp only [f]; ring
      _ ≤ cH * (m : ℝ) / (r : ℝ) *
            (∑ a : Fin r, ∑ b : Fin r, f a b) := by
            apply mul_le_mul_of_nonneg_left htwo_le hfactor_nonneg
      _ = cH * (m : ℝ) / (r : ℝ) *
            (∑ a : Fin r, ∑ b : Fin r,
              (distFp A (θ * (B0 a - B0 b))) ^ 2) := rfl
  have hE_level : ((E_T.card : ℝ) / (p : ℝ)) ≤ 8 / (7 * (n : ℝ)) := by
    have hfactor_pos : 0 < 2 * cH * (m : ℝ) / (r : ℝ) := by positivity
    have hT_eq : T = (2 * cH * (m : ℝ) / (r : ℝ)) * δ ^ 2 := by
      dsimp only [T, δ]
      field_simp [hrR.ne']
      rw [Real.sq_sqrt (by norm_num)]
      ring
    have hsubset : E_T ⊆ Finset.univ.filter fun θ : ZMod p =>
        θ * v0 ∈ ballFp A δ := by
      intro θ hθ
      rw [Finset.mem_filter] at hθ
      have hHleT : zHExp cH A B0 m θ ≤ T := hθ.2
      have h1 := le_trans (hH_ge θ) hHleT
      rw [hT_eq] at h1
      have hd2_le : (distFp A (θ * v0)) ^ 2 ≤ δ ^ 2 := by
        have h1' : (distFp A (θ * v0)) ^ 2 * (2 * cH * (m : ℝ) / (r : ℝ)) ≤
            δ ^ 2 * (2 * cH * (m : ℝ) / (r : ℝ)) := by
          calc (distFp A (θ * v0)) ^ 2 * (2 * cH * (m : ℝ) / (r : ℝ))
              = (2 * cH * (m : ℝ) / (r : ℝ)) * (distFp A (θ * v0)) ^ 2 := by ring
            _ ≤ (2 * cH * (m : ℝ) / (r : ℝ)) * δ ^ 2 := h1
            _ = δ ^ 2 * (2 * cH * (m : ℝ) / (r : ℝ)) := by ring
        exact (mul_le_mul_iff_left₀ hfactor_pos).mp h1'
      have hd_le : distFp A (θ * v0) ≤ δ := by
        have hdnn := distFp_nonneg A (θ * v0)
        nlinarith [hd2_le, hdnn, hδpos]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [ballFp]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hd_le⟩
    have hcard_le : ((E_T.card : ℝ) / (p : ℝ)) ≤
        (((Finset.univ.filter fun θ : ZMod p =>
          θ * v0 ∈ ballFp A δ).card : ℝ) / (p : ℝ)) := by
      have hcard : (E_T.card : ℝ) ≤
          ((Finset.univ.filter fun θ : ZMod p =>
            θ * v0 ∈ ballFp A δ).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubset
      exact div_le_div_of_nonneg_right hcard hpR.le
    have hpre := preimage_mul_ballFp_card_eq A v0 hv0 δ
    have hball := ballFp_card_le_eighth A hA hnpos
    calc ((E_T.card : ℝ) / (p : ℝ))
        ≤ (((Finset.univ.filter fun θ : ZMod p =>
          θ * v0 ∈ ballFp A δ).card : ℝ) / (p : ℝ)) := hcard_le
      _ = (((ballFp A (1 / (2 * Real.sqrt 2))).card : ℝ) / (p : ℝ)) := by
            rw [hpre]
      _ ≤ 8 / (7 * (n : ℝ)) := hball
  have hElt : E_T.card < p := by
    have hltR : (E_T.card : ℝ) < (p : ℝ) := by
      have h1 : (E_T.card : ℝ) = ((E_T.card : ℝ) / (p : ℝ)) * (p : ℝ) := by
        field_simp [hpR.ne']
      have h2 : ((E_T.card : ℝ) / (p : ℝ)) * (p : ℝ) < 1 * (p : ℝ) := by
        apply mul_lt_mul_of_pos_right _ hpR
        refine lt_of_le_of_lt hE_level ?_
        have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        rw [div_lt_one (by positivity : (0 : ℝ) < 7 * (n : ℝ))]
        nlinarith
      rw [h1]
      simpa using h2
    exact_mod_cast hltR
  have hnonneg : ∀ θ : ZMod p, 0 ≤ zHExp cH A B0 m θ :=
    fun θ => zHExp_nonneg cH hcH.le A B0 m θ (by omega : 0 < r)
  have hzero : zHExp cH A B0 m 0 = 0 := zHExp_zero cH A B0 m hnpos
  have hsub : ∀ ξ η : ZMod p,
      Real.sqrt (zHExp cH A B0 m (ξ + η)) ≤
        Real.sqrt (zHExp cH A B0 m ξ) + Real.sqrt (zHExp cH A B0 m η) :=
    fun ξ η => sqrt_zHExp_subadd cH hcH.le A B0 m (by omega : 0 < r) ξ η
  let κ : ℝ := 8 / (7 * (n : ℝ))
  have hκ1 : κ < 1 := by
    dsimp only [κ]
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    rw [div_lt_one (by positivity : (0 : ℝ) < 7 * (n : ℝ))]
    nlinarith
  have hshell := zlog_cd_shell_bound hp (Ψ := fun θ : ZMod p => zHExp cH A B0 m θ)
    hnonneg hzero hsub T hTpos κ hκ1 (by simpa only [κ, E_T, T] using hE_level)
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hinv_sqrt_le : (1 : ℝ) / Real.sqrt T ≤ 1 := by
    rw [div_le_one hsqrtT_pos]
    exact Real.one_le_sqrt.mpr hTge1
  have hsqrtT_ge1 : (1 : ℝ) ≤ Real.sqrt T := Real.one_le_sqrt.mpr hTge1
  have hsqrtT_expr : Real.sqrt T =
      Real.sqrt cH * Real.sqrt (m : ℝ) / (2 * Real.sqrt (r : ℝ)) := by
    have harg : T = (cH * ((m : ℝ) / (r : ℝ))) / 4 := by
      dsimp only [T]
      field_simp [hrR.ne']
    rw [harg, Real.sqrt_div (by positivity : 0 ≤ cH * ((m : ℝ) / (r : ℝ)))]
    rw [Real.sqrt_mul (by positivity : 0 ≤ cH),
      Real.sqrt_div (by positivity : 0 ≤ (m : ℝ))]
    rw [show Real.sqrt (4 : ℝ) = 2 by norm_num]
    ring
  have hterm_eq : 8 * κ / Real.sqrt T =
      (128 / (7 * Real.sqrt cH) * (r : ℝ) ^ 2) /
        ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) := by
    dsimp only [κ]
    rw [hsqrtT_expr, zlog_sqrt_mr3 m r (by omega)]
    have hsqrt_mr : Real.sqrt ((m : ℝ) * (r : ℝ)) =
        Real.sqrt (m : ℝ) * Real.sqrt (r : ℝ) :=
      Real.sqrt_mul (by positivity : 0 ≤ (m : ℝ)) (r : ℝ)
    rw [hsqrt_mr]
    have hs1 : Real.sqrt cH ≠ 0 := (Real.sqrt_pos.mpr hcH).ne'
    have hs2 : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hmR).ne'
    have hs3 : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hrR).ne'
    field_simp [hnR.ne', hrR.ne', hs1, hs2, hs3]
    have hsqr : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt hrR.le
    nlinarith [hsqr]
  have hsqrt_mr3_le : Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3) ≤
      (r : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (r : ℝ) := by
    rw [zlog_sqrt_mr3 m r (by omega),
      Real.sqrt_mul (by positivity : 0 ≤ (m : ℝ)) (r : ℝ)]
    apply le_of_eq
    ring
  have hterm_le :
      8 * κ / Real.sqrt T ≤
        (128 / (7 * Real.sqrt cH) * L0 ^ 2) /
          ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) := by
    rw [hterm_eq]
    have hr2_le_L02 : (r : ℝ) ^ 2 ≤ L0 ^ 2 := by
      have hL0nn : 0 ≤ L0 := le_trans hrR.le hrL0
      exact pow_le_pow_left₀ hrR.le hrL0 2
    have hcoef_nonneg : 0 ≤ 128 / (7 * Real.sqrt cH) := by positivity
    have hnum_le : 128 / (7 * Real.sqrt cH) * (r : ℝ) ^ 2 ≤
        128 / (7 * Real.sqrt cH) * L0 ^ 2 :=
      mul_le_mul_of_nonneg_left hr2_le_L02 hcoef_nonneg
    have hden_pos : 0 < (n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3) :=
      mul_pos hnR (Real.sqrt_pos.mpr (by positivity))
    exact div_le_div_of_nonneg_right hnum_le hden_pos.le
  have hT_le_n : T ≤ cH * (n : ℝ) / 4 := by
    have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
      have : (m : ℝ) * 1 ≤ (m : ℝ) * (r : ℝ) :=
        mul_le_mul_of_nonneg_left hr1R hmR.le
      linarith [hmrR]
    have hm_div_le_n : (m : ℝ) / (r : ℝ) ≤ (n : ℝ) := by
      rw [div_le_iff₀ hrR]
      nlinarith [hm_le_n, hrR, hr2R]
    have h1 : cH * ((m : ℝ) / (r : ℝ)) ≤ cH * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hm_div_le_n hcH.le
    have h2 : cH * ((m : ℝ) / (r : ℝ)) / 4 ≤ cH * (n : ℝ) / 4 :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have hT_eq : T = cH * ((m : ℝ) / (r : ℝ)) / 4 := by
      dsimp only [T]
      field_simp [hrR.ne']
    rwa [hT_eq]
  have htail_bound : Real.exp (-(T - 1)) ≤
      1 / ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) := by
    have htail_le : Real.exp (-(T - 1)) ≤ 1 / (n : ℝ) ^ 3 := by
      simpa only [T] using hTail
    have hr_le_n : r ≤ n := by
      have : r ≤ m * r := Nat.le_mul_of_pos_left r (by omega : 0 < m)
      exact le_trans this hmr_le_n
    have hmr3_le_n4 : (m : ℝ) * (r : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
      have hmrR2 : (m : ℝ) * (r : ℝ) ≤ (n : ℝ) := hmrR
      have hr_le_nR : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr_le_n
      have h1 : (m : ℝ) * (r : ℝ) ^ 3 = ((m : ℝ) * (r : ℝ)) * (r : ℝ) ^ 2 := by ring
      rw [h1]
      have h2 : (m : ℝ) * (r : ℝ) * (r : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 := by
        apply mul_le_mul hmrR2 (pow_le_pow_left₀ hrR.le hr_le_nR 2)
        · positivity
        · exact hnR.le
      have h3 : (n : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith [pow_pos hnR 3]
      linarith
    have hsqrt_le_n2 : Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3) ≤ (n : ℝ) ^ 2 := by
      have hmr3_nn : 0 ≤ (m : ℝ) * (r : ℝ) ^ 3 := by positivity
      have h := Real.sqrt_le_sqrt hmr3_le_n4
      have hsq : Real.sqrt ((n : ℝ) ^ 4) = (n : ℝ) ^ 2 := by
        have : (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 := by ring
        rw [this, Real.sqrt_sq (sq_nonneg _)]
      linarith
    have hden_le : (n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3) ≤ (n : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hsqrt_le_n2 hnR.le
      have hEq : (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 := by ring
      linarith
    have hden_pos : 0 < (n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3) :=
      mul_pos hnR (Real.sqrt_pos.mpr (by positivity))
    refine le_trans htail_le ?_
    apply one_div_le_one_div_of_le hden_pos hden_le
  have hshell' : (1 / (p : ℝ)) * ∑ θ : ZMod p, Real.exp (- zHExp cH A B0 m θ) ≤
      8 * κ / Real.sqrt T + T / (p : ℝ) + Real.exp (-(T - 1)) := hshell
  have hTp_le : T / (p : ℝ) ≤ (cH * (n : ℝ) / 4 + 16) / (p : ℝ) := by
    apply div_le_div_of_nonneg_right _ hpR.le
    linarith
  have htail_main : Real.exp (-(T - 1)) ≤
      1 / ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) := htail_bound
  have hcombine : (128 / (7 * Real.sqrt cH) * L0 ^ 2) /
        ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) +
      1 / ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) =
      (128 / (7 * Real.sqrt cH) * L0 ^ 2 + 1) /
        ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) := by ring
  calc (1 / (p : ℝ)) * ∑ θ : ZMod p, Real.exp (- zHExp cH A B0 m θ)
      ≤ 8 * κ / Real.sqrt T + T / (p : ℝ) + Real.exp (-(T - 1)) := hshell'
    _ ≤ (128 / (7 * Real.sqrt cH) * L0 ^ 2) /
          ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) +
        T / (p : ℝ) + 1 / ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) := by
        linarith [hterm_le, htail_main]
    _ = (128 / (7 * Real.sqrt cH) * L0 ^ 2) /
          ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) +
        1 / ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) + T / (p : ℝ) := by ring
    _ ≤ (128 / (7 * Real.sqrt cH) * L0 ^ 2 + 1) /
          ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) +
        (cH * (n : ℝ) / 4 + 16) / (p : ℝ) := by
        rw [hcombine]
        linarith [hTp_le]

lemma block_ff_exp_bound {p n r : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2)
    (cH : ℝ) (hcH : 0 < cH)
    (A : Fin n → ZMod p) (hA : Function.Injective A)
    (B0 : Fin r → ZMod p) (hB0 : Function.Injective B0)
    (m : ℕ) (hm : 1 ≤ m) (hr2 : 2 ≤ r) (hn2 : 2 ≤ n)
    (hmr_le_n : m * r ≤ n)
    (N0 L0 : ℕ) (_hN03 : 3 ≤ N0) (hL0 : 10 ^ 6 ≤ L0)
    (Ω : ℝ) (hΩpos : 0 < Ω)
    (hGG : ∀ (n : ℕ), N0 < n → ∀ (ℓ : ℕ), L0 ≤ ℓ →
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → commonPmin n ℓ ≤ p →
      ∀ (A : Fin n → ZMod p), Function.Injective A →
        ∃ r_star : ℝ,
          1 / (2 * Real.sqrt 2 * Real.log (ℓ : ℝ)) < r_star ∧
          r_star ≤ 1 / (2 * Real.sqrt 2) ∧
          ∀ V : Finset (ZMod p), (0 : ZMod p) ∉ V → V.card = ℓ →
            (((hitSetFp V (2 / 3) (ballFp A r_star)).erase 0).card : ℝ) /
              (p : ℝ) ≤ Ω * r_star / ((n : ℝ) * (ℓ : ℝ)))
    (hN0n : N0 < n)
    (hpmin : commonPmin n (r - 1) ≤ p)
    (hLevelA : 4 * Ω / ((n : ℝ) * (r : ℝ)) + 2 / (p : ℝ) < 1)
    (hTailA : L0 ≤ r - 1 → ∀ δ : ℝ,
      1 / (2 * Real.sqrt 2 * Real.log ((r - 1 : ℕ) : ℝ)) < δ →
        δ ≤ 1 / (2 * Real.sqrt 2) →
        Real.exp (-((cH * (m : ℝ) * (r : ℝ) * δ ^ 2 / 24) - 1)) ≤
          1 / (n : ℝ) ^ 3)
    (hTailB : r ≤ L0 →
      Real.exp (-((cH * (m : ℝ) / (4 * (r : ℝ))) - 1)) ≤
        1 / (n : ℝ) ^ 3) :
    (1 / (p : ℝ)) * ∑ θ : ZMod p, Real.exp (- zHExp cH A B0 m θ) ≤
      max (32 * Ω / Real.sqrt (cH / 24) + 1)
          (128 / (7 * Real.sqrt cH) * (L0 : ℝ) ^ 2 + 1) /
        ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) +
      (cH * (n : ℝ) / 4 + 16) / (p : ℝ) := by
  classical
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  by_cases hcaseA : L0 ≤ r - 1
  · obtain ⟨δ, hδlo, hδhi, hhit⟩ :=
      hGG n hN0n (r - 1) hcaseA p hp2 hpmin A hA
    have hδpos : 0 < δ := lt_of_lt_of_le (by
      have hlogpos : 0 < Real.log (((r - 1 : ℕ) : ℝ)) := by
        apply Real.log_pos
        have hL0r_nat : 10 ^ 6 ≤ r - 1 := le_trans hL0 hcaseA
        have : (10 ^ 6 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hL0r_nat
        have h3 : (1 : ℝ) < (10 ^ 6 : ℝ) := by norm_num
        linarith
      positivity) hδlo.le
    have hδle1 : δ ≤ 1 := le_trans hδhi (by
      have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      rw [div_le_one (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)]
      nlinarith)
    have hLevelA' : 4 * Ω * δ / ((n : ℝ) * (r : ℝ)) + 2 / (p : ℝ) < 1 := by
      have hden : 0 < (n : ℝ) * (r : ℝ) := mul_pos hnR hrR
      have hcoef : 4 * Ω * δ / ((n : ℝ) * (r : ℝ)) ≤
          4 * Ω / ((n : ℝ) * (r : ℝ)) := by
        apply div_le_div_of_nonneg_right _ hden.le
        have h4 : 0 ≤ 4 * Ω := by positivity
        nlinarith [hδle1, hΩpos.le]
      linarith
    have hcast_rm1 : (((r - 1 : ℕ) : ℝ)) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]
      norm_num
    have hhit' : ∀ V : Finset (ZMod p), (0 : ZMod p) ∉ V → V.card = r - 1 →
        (((hitSetFp V (2 / 3) (ballFp A δ)).erase 0).card : ℝ) / (p : ℝ) ≤
          Ω * δ / ((n : ℝ) * ((r : ℝ) - 1)) := by
      intro V hV0 hVc
      have h := hhit V hV0 hVc
      rwa [hcast_rm1] at h
    have hA_bound := zHExp_sum_bound_caseA cH hcH A B0 hB0 m hm hr2 hn2
      hmr_le_n δ hδpos hδle1 Ω hΩpos.le hhit'
      (hTailA hcaseA δ hδlo hδhi) hLevelA'
    have hCale : 32 * Ω / Real.sqrt (cH / 24) + 1 ≤
        max (32 * Ω / Real.sqrt (cH / 24) + 1)
          (128 / (7 * Real.sqrt cH) * (L0 : ℝ) ^ 2 + 1) := le_max_left _ _
    have hEale : cH * (n : ℝ) / 8 + 16 ≤ cH * (n : ℝ) / 4 + 16 := by
      have hn4 : 0 ≤ cH * (n : ℝ) / 8 := by positivity
      linarith
    refine le_trans hA_bound ?_
    have hden_pos : 0 < (n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3) :=
      mul_pos hnR (Real.sqrt_pos.mpr (by positivity))
    have hterm1 : (32 * Ω / Real.sqrt (cH / 24) + 1) /
          ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) ≤
        max (32 * Ω / Real.sqrt (cH / 24) + 1)
            (128 / (7 * Real.sqrt cH) * (L0 : ℝ) ^ 2 + 1) /
          ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) :=
      div_le_div_of_nonneg_right hCale hden_pos.le
    have hterm2 : (cH * (n : ℝ) / 8 + 16) / (p : ℝ) ≤
        (cH * (n : ℝ) / 4 + 16) / (p : ℝ) :=
      div_le_div_of_nonneg_right hEale hpR.le
    linarith
  · have hrL0_nat : r ≤ L0 := by omega
    have hrL0 : (r : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hrL0_nat
    have hB_bound := zHExp_sum_bound_caseB cH hcH A B0 hA hB0 m hm hr2 hn2
      hmr_le_n (L0 : ℝ) hrL0 (hTailB hrL0_nat)
    have hCble : 128 / (7 * Real.sqrt cH) * (L0 : ℝ) ^ 2 + 1 ≤
        max (32 * Ω / Real.sqrt (cH / 24) + 1)
          (128 / (7 * Real.sqrt cH) * (L0 : ℝ) ^ 2 + 1) := le_max_right _ _
    have hEble : cH * (n : ℝ) / 4 + 16 ≤ cH * (n : ℝ) / 4 + 16 := le_rfl
    refine le_trans hB_bound ?_
    have hden_pos : 0 < (n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3) :=
      mul_pos hnR (Real.sqrt_pos.mpr (by positivity))
    have hterm1 : (128 / (7 * Real.sqrt cH) * (L0 : ℝ) ^ 2 + 1) /
          ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) ≤
        max (32 * Ω / Real.sqrt (cH / 24) + 1)
            (128 / (7 * Real.sqrt cH) * (L0 : ℝ) ^ 2 + 1) /
          ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) :=
      div_le_div_of_nonneg_right hCble hden_pos.le
    linarith

lemma exists_exp_tail_log_sq (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      Real.exp 1 *
        Real.exp (-(c * (n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2)) ≤
        1 / (n : ℝ) ^ 3 := by
  classical
  obtain ⟨N1, hN1, hlog1⟩ := exists_nat_rpow_ge_mul_log
    (δ := (1 / 40 : ℝ)) (by norm_num) (C := 1) (by norm_num)
  obtain ⟨N2, hN2, hlog2⟩ := exists_nat_rpow_ge_mul_log
    (δ := (1 / 20 : ℝ)) (by norm_num) (C := 6 / c) (by positivity)
  let N : ℕ := max 3 (max N1 N2)
  refine ⟨N, le_max_left _ _, ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left N1 N2) (le_max_right 3 _)) hn
  have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right N1 N2) (le_max_right 3 _)) hn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hlog3 : (1 : ℝ) < Real.log (3 : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
      rwa [Real.log_exp] at this
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hlog_le_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by
    simpa using hlog1 n hnN1
  have hsq_log : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
    have hpow_le : (Real.log (n : ℝ)) ^ 2 ≤
        ((n : ℝ) ^ (1 / 40 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg hn1) hlog_le_rpow 2
    have hsq_eq : ((n : ℝ) ^ (1 / 40 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_mul_natCast hnR.le (1 / 40 : ℝ) 2]
      norm_num
    rwa [hsq_eq] at hpow_le
  have hsq_pos : 0 < (Real.log (n : ℝ)) ^ 2 := pow_pos hlog_pos 2
  have hquot_ge : (n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2 ≥
      (n : ℝ) ^ (1 / 20 : ℝ) := by
    have hratio : (n : ℝ) ^ (1 / 10 : ℝ) / (n : ℝ) ^ (1 / 20 : ℝ) =
        (n : ℝ) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_sub hnR]
      norm_num
    have hrpow_pos : 0 < (n : ℝ) ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hnR _
    have h1 : (n : ℝ) ^ (1 / 10 : ℝ) =
        (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_add hnR]
      norm_num
    rw [ge_iff_le, le_div_iff₀ hsq_pos]
    rw [h1]
    have h2 : (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) ≥
        (n : ℝ) ^ (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_log hrpow_pos.le
    linarith
  have hlog2 := hlog2 n hnN2
  have htail_big : 3 * Real.log (n : ℝ) + 1 ≤
      c * ((n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hquot_ge hc.le
    have hlog2' : (6 / c) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
      simpa using hlog2
    have hcne : c ≠ 0 := hc.ne'
    have h1 : 6 * Real.log (n : ℝ) ≤ c * (n : ℝ) ^ (1 / 20 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog2' hc.le
      field_simp [hcne] at this
      linarith
    have h2 : c * (n : ℝ) ^ (1 / 20 : ℝ) ≤
        c * ((n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2) := hmul
    nlinarith [h1, h2, hlog_ge1]
  have hexp_le : Real.exp (-(c * (n : ℝ) ^ (1 / 10 : ℝ) /
        (Real.log (n : ℝ)) ^ 2)) ≤
      Real.exp (-(3 * Real.log (n : ℝ) + 1)) :=
    Real.exp_le_exp.mpr (by
      have h := htail_big
      have heq : c * ((n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2) =
          c * (n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
        ring_nf
      rw [heq] at h
      linarith)
  have h_exp_rhs : Real.exp (-(3 * Real.log (n : ℝ) + 1)) =
      Real.exp (-1) / (n : ℝ) ^ 3 := by
    have h1 : -(3 * Real.log (n : ℝ) + 1) =
        -(3 * Real.log (n : ℝ)) + (-1) := by ring
    rw [h1, Real.exp_add]
    have h3 : Real.exp (-(3 * Real.log (n : ℝ))) = ((n : ℝ) ^ 3)⁻¹ := by
      have hlog : Real.exp (-(Real.log (n : ℝ))) = (n : ℝ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hnR]
      calc Real.exp (-(3 * Real.log (n : ℝ)))
          = Real.exp ((3 : ℕ) * (-(Real.log (n : ℝ)))) := by
              congr 1; push_cast; ring
        _ = (Real.exp (-(Real.log (n : ℝ)))) ^ 3 := by rw [Real.exp_nat_mul]
        _ = ((n : ℝ) ^ 3)⁻¹ := by rw [hlog, inv_pow]
    rw [h3, div_eq_mul_inv]
    ring
  have h_exp1 : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]
    norm_num
  calc Real.exp 1 *
        Real.exp (-(c * (n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2))
      ≤ Real.exp 1 * (Real.exp (-1) / (n : ℝ) ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
          rw [h_exp_rhs] at hexp_le
          exact hexp_le
    _ = (Real.exp 1 * Real.exp (-1)) / (n : ℝ) ^ 3 := by ring
    _ = 1 / (n : ℝ) ^ 3 := by rw [h_exp1]

lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog3 : (1 : ℝ) < Real.log (3 : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    rwa [Real.log_exp] at this
  have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
  linarith

set_option maxHeartbeats 16000000 in
theorem dense_block_avg_Q_bound_real :
    ∃ C_blk : ℝ, 0 < C_blk ∧ ∃ N_blk : ℕ, 140000 ≤ N_blk ∧
      ∀ (n : ℕ), N_blk ≤ n →
        ∀ (a : Fin n → ℝ), Function.Injective a →
        ∀ (d : ℕ), 1 ≤ d →
        ∀ (m_d : ℕ), 1 ≤ m_d →
        ∀ (u : ℕ), Nat.floor ((n : ℝ) ^ (1 / 10 : ℝ)) ≤ u →
          u = m_d * 2 ^ d → u ≤ n →
        ∀ (B0 : Fin (2 ^ d) → ℝ), Function.Injective B0 →
        ∀ (proj : Fin u → Fin (2 ^ d)),
          (∀ b : Fin (2 ^ d),
            ((Finset.univ : Finset (Fin u)).filter (fun k => proj k = b)).card = m_d) →
          (1 / (Nat.choose n u : ℝ)) *
            (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
              (permSumDist u (fun k : Fin u => B0 (proj k)) (subseqU a u I)).Q) ≤
            C_blk / ((n : ℝ) * Real.sqrt ((m_d : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3))) := by
  classical
  obtain ⟨c_R, hcR, hroos⟩ := roos_weak_rank1_zero_axiom
  let cH : ℝ := zCH c_R
  have hcH : 0 < cH := by
    dsimp only [cH, zCH]
    have h1 : (0 : ℝ) < c_R / Real.pi ^ 2 := by positivity
    have h2 : 0 < Real.exp (-(4 * (Real.exp (2 * (c_R / Real.pi ^ 2)) - 1))) := Real.exp_pos _
    positivity
  obtain ⟨N0, L0, Ω, hN03, hL0, hΩpos, hGG⟩ := common_good_scale_fp
  have hL0Rpos : (0 : ℝ) < (L0 : ℝ) := by
    have : (0 : ℝ) < (10 ^ 6 : ℝ) := by norm_num
    have hle : (10 ^ 6 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hL0
    linarith
  let c_tail : ℝ := min (cH / 384) (cH / (8 * (L0 : ℝ) ^ 2))
  have hc_tail : 0 < c_tail := by
    apply lt_min
    · positivity
    · positivity
  obtain ⟨N_tail, hNtail3, hTailBound⟩ := exists_exp_tail_log_sq c_tail hc_tail
  let N_blk : ℕ := max (max 140000 (N0 + 1))
    (max (Nat.ceil (32 * Ω)) N_tail)
  have hNblk140 : 140000 ≤ N_blk := by
    dsimp only [N_blk]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  let C_ff : ℝ := max (32 * Ω / Real.sqrt (cH / 24) + 1)
    (128 / (7 * Real.sqrt cH) * (L0 : ℝ) ^ 2 + 1)
  have hCffpos : 0 < C_ff := by
    dsimp only [C_ff]
    apply lt_of_lt_of_le _ (le_max_left _ _)
    have hsqrtpos : 0 < Real.sqrt (cH / 24) := Real.sqrt_pos.mpr (by positivity)
    have hdivpos : 0 < 32 * Ω / Real.sqrt (cH / 24) := by
      apply div_pos
      · positivity
      · exact hsqrtpos
    linarith
  refine ⟨C_ff, hCffpos, N_blk, hNblk140, ?_⟩
  intro n hn a ha d hd m_d hm_d u hfloor hu_eq hu_le B0 hB0 proj hproj
  let r : ℕ := 2 ^ d
  have hrpos : 0 < r := Nat.two_pow_pos d
  have hr2 : 2 ≤ r := by
    have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) hd
    dsimp only [r]
    simpa using h
  have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
  have hmpos : 0 < m_d := by omega
  have hmR : (0 : ℝ) < (m_d : ℝ) := by exact_mod_cast hmpos
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by
    have h140 : 140000 ≤ n := le_trans hNblk140 hn
    omega
  have hn140 : 140000 ≤ n := le_trans hNblk140 hn
  have hu_eq' : u = m_d * r := by simpa only [r] using hu_eq
  have hur : u = m_d * r := hu_eq'
  have hmr_le_n : m_d * r ≤ n := by simpa only [hu_eq'] using hu_le
  have hu2 : 2 ≤ u := by
    rw [hu_eq']
    calc 2 ≤ 2 * m_d := by omega
      _ ≤ r * m_d := Nat.mul_le_mul_right m_d hr2
      _ = m_d * r := Nat.mul_comm _ _
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  -- basic tail ingredients
  have hN0n : N0 < n := by
    have hle : N0 + 1 ≤ N_blk := by
      dsimp only [N_blk]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  have hNtaille : N_tail ≤ n := by
    have hle : N_tail ≤ N_blk := by
      dsimp only [N_blk]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    exact le_trans hle hn
  have hceiln : (Nat.ceil (32 * Ω) : ℝ) ≤ (n : ℝ) := by
    have hle : Nat.ceil (32 * Ω) ≤ N_blk := by
      dsimp only [N_blk]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact_mod_cast le_trans hle hn
  have h32Ωle : 32 * Ω ≤ (n : ℝ) := le_trans (Nat.le_ceil _) hceiln
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hlog_sq_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
    nlinarith
  have hx0_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
    have hnat : 1024 ≤ n := by omega
    have hcast : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ 10 ≤ (n : ℝ) := by
      have h2 : ((2 : ℝ) ^ 10) = 1024 := by norm_num
      linarith
    have hrp := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 10)
      hpow (by norm_num : (0 : ℝ) ≤ (1 / 10 : ℝ))
    have hleft : ((2 : ℝ) ^ 10) ^ (1 / 10 : ℝ) = 2 :=
      pow_ten_rpow_one_tenth 2 (by norm_num)
    rwa [hleft] at hrp
  have hfloor_half : (n : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (Nat.floor ((n : ℝ) ^ (1 / 10 : ℝ)) : ℝ) :=
    floor_ge_half_of_two_le hx0_ge2
  have hfloor_le_u : (Nat.floor ((n : ℝ) ^ (1 / 10 : ℝ)) : ℝ) ≤ (u : ℝ) := by
    exact_mod_cast hfloor
  have hu_ge_half : (n : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (u : ℝ) := le_trans hfloor_half hfloor_le_u
  have hr_le_u : r ≤ u := by
    rw [hu_eq']
    exact Nat.le_mul_of_pos_left r hmpos
  have hr_le_n : r ≤ n := le_trans hr_le_u hu_le
  have hlog_r_le_n : Real.log ((r - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    have hr1 : 1 ≤ r := by omega
    have hrm1_cast : ((r - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have hnat : r - 1 ≤ n := by omega
      exact_mod_cast hnat
    have hrm1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    exact Real.log_le_log hrm1_pos hrm1_cast
  have hlog_r_sq_le : (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by
    have hrm1_ge1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
    have hlog_r_nonneg : 0 ≤ Real.log ((r - 1 : ℕ) : ℝ) := Real.log_nonneg hrm1_ge1
    exact pow_le_pow_left₀ hlog_r_nonneg hlog_r_le_n 2
  -- tail bounds in the two regimes
  have hTailA : L0 ≤ r - 1 → ∀ δ : ℝ,
      1 / (2 * Real.sqrt 2 * Real.log ((r - 1 : ℕ) : ℝ)) < δ →
        δ ≤ 1 / (2 * Real.sqrt 2) →
        Real.exp (-((cH * (m_d : ℝ) * (r : ℝ) * δ ^ 2 / 24) - 1)) ≤
          1 / (n : ℝ) ^ 3 := by
    intro hcaseA δ hδlo hδhi
    have hL0r_nat : 10 ^ 6 ≤ r - 1 := le_trans hL0 hcaseA
    have hrm1_cast : (10 ^ 6 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hL0r_nat
    have hlog_r_pos : 0 < Real.log ((r - 1 : ℕ) : ℝ) := by
      apply Real.log_pos
      have h3 : (1 : ℝ) < (10 ^ 6 : ℝ) := by norm_num
      linarith
    have hδpos : 0 < δ := lt_of_lt_of_le (by positivity) hδlo.le
    have hδ2_ge : 1 / (8 * (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2) ≤ δ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hδlo.le 2
      have hleft : (1 / (2 * Real.sqrt 2 * Real.log ((r - 1 : ℕ) : ℝ))) ^ 2 =
          1 / (8 * (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2) := by
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hl : Real.log ((r - 1 : ℕ) : ℝ) ≠ 0 := hlog_r_pos.ne'
        field_simp [hs2, hl]
        rw [Real.sq_sqrt (by norm_num)]
        ring
      rwa [hleft] at hsq
    have hT_lower1 : cH * (m_d : ℝ) * (r : ℝ) * δ ^ 2 / 24 ≥
        cH * (u : ℝ) / (192 * (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2) := by
      have hcHmr_nn : 0 ≤ cH * (m_d : ℝ) * (r : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hδ2_ge hcHmr_nn
      have h1 : cH * (m_d : ℝ) * (r : ℝ) * δ ^ 2 / 24 ≥
          cH * (m_d : ℝ) * (r : ℝ) * (1 / (8 * (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2)) / 24 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        simpa using hmul
      have hu_eqR : (u : ℝ) = (m_d : ℝ) * (r : ℝ) := by exact_mod_cast hu_eq'
      have hlne : Real.log ((r - 1 : ℕ) : ℝ) ≠ 0 := hlog_r_pos.ne'
      have hEq : cH * (m_d : ℝ) * (r : ℝ) *
            (1 / (8 * (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2)) / 24 =
          cH * (u : ℝ) / (192 * (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2) := by
        rw [hu_eqR]
        field_simp [hlne]
        ring
      linarith
    have hT_lower2 : c_tail * (n : ℝ) ^ (1 / 10 : ℝ) /
        (Real.log (n : ℝ)) ^ 2 ≤
        cH * (u : ℝ) / (192 * (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2) := by
      have hlog_sq_pos : 0 < (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2 := pow_pos hlog_r_pos 2
      have hu_ge := hu_ge_half
      have hcHnn : 0 ≤ cH := hcH.le
      have hcH_u_ge : cH * ((n : ℝ) ^ (1 / 10 : ℝ) / 2) ≤ cH * (u : ℝ) :=
        mul_le_mul_of_nonneg_left hu_ge hcHnn
      have hinv_log : 1 / (Real.log (n : ℝ)) ^ 2 ≤
          1 / (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2 := by
        apply one_div_le_one_div_of_le hlog_sq_pos hlog_r_sq_le
      have hmul2 : cH * (u : ℝ) * (1 / (Real.log (n : ℝ)) ^ 2) ≤
          cH * (u : ℝ) * (1 / (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hinv_log (by positivity)
      have hct := min_le_left (cH / 384) (cH / (8 * (L0 : ℝ) ^ 2))
      have hct_le : c_tail ≤ cH / 384 := hct
      have hlog_sq_pos_n : 0 < (Real.log (n : ℝ)) ^ 2 := pow_pos hlog_pos 2
      have h1 : c_tail * ((n : ℝ) ^ (1 / 10 : ℝ)) /
            (Real.log (n : ℝ)) ^ 2 ≤
          cH * (((n : ℝ) ^ (1 / 10 : ℝ)) / 2) /
            (Real.log (n : ℝ)) ^ 2 := by
        have hcoef_nn : 0 ≤ ((n : ℝ) ^ (1 / 10 : ℝ)) / (Real.log (n : ℝ)) ^ 2 := by positivity
        have hc_le : c_tail ≤ cH / 2 := by
          have : cH / 384 ≤ cH / 2 := by
            apply div_le_div_of_nonneg_left hcH.le (by norm_num) (by norm_num)
          linarith
        calc c_tail * ((n : ℝ) ^ (1 / 10 : ℝ)) / (Real.log (n : ℝ)) ^ 2
            = c_tail * (((n : ℝ) ^ (1 / 10 : ℝ)) / (Real.log (n : ℝ)) ^ 2) := by ring
          _ ≤ (cH / 2) * (((n : ℝ) ^ (1 / 10 : ℝ)) / (Real.log (n : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_right hc_le hcoef_nn
          _ = cH * (((n : ℝ) ^ (1 / 10 : ℝ)) / 2) / (Real.log (n : ℝ)) ^ 2 := by ring
      have h2 : cH * (((n : ℝ) ^ (1 / 10 : ℝ)) / 2) / (Real.log (n : ℝ)) ^ 2 ≤
          cH * (u : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right hcH_u_ge hlog_sq_pos_n.le
      have h3 : cH * (u : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤
          cH * (u : ℝ) / (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hinv_log (by positivity : 0 ≤ cH * (u : ℝ))
        have hrew : cH * (u : ℝ) * (1 / (Real.log (n : ℝ)) ^ 2) =
            cH * (u : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
        have hrew2 : cH * (u : ℝ) * (1 / (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2) =
            cH * (u : ℝ) / (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2 := by ring
        rwa [hrew, hrew2] at this
      have h4 : cH * (u : ℝ) / (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2 /
            192 = cH * (u : ℝ) /
              (192 * (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2) := by
        field_simp [hlog_r_pos.ne']
      have hctA : c_tail ≤ cH / 384 := min_le_left _ _
      have hcoef_nn : 0 ≤ (n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2 := by positivity
      have h1' : c_tail * (n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤
          (cH / 384) * (n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
        calc c_tail * (n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2
            = c_tail * ((n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2) := by ring
          _ ≤ (cH / 384) * ((n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_right hctA hcoef_nn
          _ = (cH / 384) * (n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
      have h2' : (cH / 384) * (n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤
          cH * (u : ℝ) / (192 * (Real.log (n : ℝ)) ^ 2) := by
        have h2u : (n : ℝ) ^ (1 / 10 : ℝ) ≤ 2 * (u : ℝ) := by linarith [hu_ge_half]
        have hlog_sq_pos_n : 0 < (Real.log (n : ℝ)) ^ 2 := pow_pos hlog_pos 2
        calc (cH / 384) * (n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2
            = (cH / 384) * ((n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2) := by ring
          _ ≤ (cH / 384) * ((2 * (u : ℝ)) / (Real.log (n : ℝ)) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact div_le_div_of_nonneg_right h2u hlog_sq_pos_n.le
          _ = cH * (u : ℝ) / (192 * (Real.log (n : ℝ)) ^ 2) := by ring
      have h3' : cH * (u : ℝ) / (192 * (Real.log (n : ℝ)) ^ 2) ≤
          cH * (u : ℝ) / (192 * (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2) := by
        have hlog_sq_pos_r : 0 < (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2 := pow_pos hlog_r_pos 2
        have hinv_log : 1 / (Real.log (n : ℝ)) ^ 2 ≤
            1 / (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2 :=
          one_div_le_one_div_of_le hlog_sq_pos_r hlog_r_sq_le
        have hmul := mul_le_mul_of_nonneg_left hinv_log
          (by positivity : 0 ≤ cH * (u : ℝ) / 192)
        calc cH * (u : ℝ) / (192 * (Real.log (n : ℝ)) ^ 2)
            = (cH * (u : ℝ) / 192) * (1 / (Real.log (n : ℝ)) ^ 2) := by ring
          _ ≤ (cH * (u : ℝ) / 192) * (1 / (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2) := hmul
          _ = cH * (u : ℝ) / (192 * (Real.log ((r - 1 : ℕ) : ℝ)) ^ 2) := by ring
      exact le_trans (le_trans h1' h2') h3'
    have hT_ge_ctail : c_tail * (n : ℝ) ^ (1 / 10 : ℝ) /
        (Real.log (n : ℝ)) ^ 2 ≤ cH * (m_d : ℝ) * (r : ℝ) * δ ^ 2 / 24 :=
      le_trans hT_lower2 (le_trans hT_lower1 (le_of_eq rfl))
    have hTailStep := hTailBound n hNtaille
    have hexp_mono : Real.exp (-((cH * (m_d : ℝ) * (r : ℝ) * δ ^ 2 / 24) - 1)) ≤
        Real.exp 1 * Real.exp (-(c_tail * (n : ℝ) ^ (1 / 10 : ℝ) /
          (Real.log (n : ℝ)) ^ 2)) := by
      have hneg := neg_le_neg hT_ge_ctail
      have h1 : -((cH * (m_d : ℝ) * (r : ℝ) * δ ^ 2 / 24) - 1) =
          -(cH * (m_d : ℝ) * (r : ℝ) * δ ^ 2 / 24) + 1 := by ring
      have h2 : 1 + (-(c_tail * (n : ℝ) ^ (1 / 10 : ℝ) /
          (Real.log (n : ℝ)) ^ 2)) = 1 - c_tail * (n : ℝ) ^ (1 / 10 : ℝ) /
            (Real.log (n : ℝ)) ^ 2 := by ring
      rw [h1, ← Real.exp_add]
      rw [show (1 : ℝ) + (-(c_tail * (n : ℝ) ^ (1 / 10 : ℝ) /
          (Real.log (n : ℝ)) ^ 2)) =
        1 - c_tail * (n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2 by ring]
      apply Real.exp_le_exp.mpr
      linarith
    exact le_trans hexp_mono hTailStep
  have hTailB : r ≤ L0 →
      Real.exp (-((cH * (m_d : ℝ) / (4 * (r : ℝ))) - 1)) ≤ 1 / (n : ℝ) ^ 3 := by
    intro hrL0_nat
    have hrL0R : (r : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hrL0_nat
    have hT_eq : cH * (m_d : ℝ) / (4 * (r : ℝ)) =
        cH * (u : ℝ) / (4 * (r : ℝ) ^ 2) := by
      have hu_eqR : (u : ℝ) = (m_d : ℝ) * (r : ℝ) := by exact_mod_cast hu_eq'
      rw [hu_eqR]
      field_simp [hrR.ne']
    have hT_ge_ctail : c_tail * (n : ℝ) ^ (1 / 10 : ℝ) /
        (Real.log (n : ℝ)) ^ 2 ≤ cH * (m_d : ℝ) / (4 * (r : ℝ)) := by
      have hctB : c_tail ≤ cH / (8 * (L0 : ℝ) ^ 2) :=
        min_le_right (cH / 384) (cH / (8 * (L0 : ℝ) ^ 2))
      have hu_ge := hu_ge_half
      have hlog_inv : 1 / (Real.log (n : ℝ)) ^ 2 ≤ 1 := by
        have hlog_sq_pos : 0 < (Real.log (n : ℝ)) ^ 2 := pow_pos hlog_pos 2
        rw [div_le_one hlog_sq_pos]
        exact hlog_sq_ge1
      have h1 : c_tail * (n : ℝ) ^ (1 / 10 : ℝ) /
            (Real.log (n : ℝ)) ^ 2 ≤ c_tail * (n : ℝ) ^ (1 / 10 : ℝ) := by
        have hnn : 0 ≤ c_tail * (n : ℝ) ^ (1 / 10 : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hlog_inv hnn
        have hrew : c_tail * (n : ℝ) ^ (1 / 10 : ℝ) *
            (1 / (Real.log (n : ℝ)) ^ 2) =
            c_tail * (n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
        have hrew2 : c_tail * (n : ℝ) ^ (1 / 10 : ℝ) * 1 =
            c_tail * (n : ℝ) ^ (1 / 10 : ℝ) := by ring
        rwa [hrew, hrew2] at this
      have h2 : c_tail * (n : ℝ) ^ (1 / 10 : ℝ) ≤
          cH / (8 * (L0 : ℝ) ^ 2) * (n : ℝ) ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hctB (by positivity)
      have h3 : cH / (8 * (L0 : ℝ) ^ 2) * (n : ℝ) ^ (1 / 10 : ℝ) ≤
          cH * (u : ℝ) / (4 * (r : ℝ) ^ 2) := by
        have hlog? := hrL0R
        have hr2_sq_le : (r : ℝ) ^ 2 ≤ (L0 : ℝ) ^ 2 :=
          pow_le_pow_left₀ hrR.le hrL0R 2
        have hr2sq_pos : 0 < (r : ℝ) ^ 2 := pow_pos hrR 2
        have hL0sq_pos : 0 < (L0 : ℝ) ^ 2 := pow_pos hL0Rpos 2
        have hu_ge' : cH * ((n : ℝ) ^ (1 / 10 : ℝ) / 2) ≤ cH * (u : ℝ) :=
          mul_le_mul_of_nonneg_left hu_ge hcH.le
        have hcoef : cH / (8 * (L0 : ℝ) ^ 2) ≤ cH / (4 * (r : ℝ) ^ 2) * (1 / 2) := by
          have h1 : cH / (8 * (L0 : ℝ) ^ 2) = (cH / 8) / (L0 : ℝ) ^ 2 := by ring
          have h2 : cH / (4 * (r : ℝ) ^ 2) * (1 / 2) = (cH / 8) / (r : ℝ) ^ 2 := by
            field_simp [hr2sq_pos.ne']
            ring
          rw [h1, h2]
          apply div_le_div_of_nonneg_left (by positivity) hr2sq_pos hr2_sq_le
        have hmul := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (n : ℝ) ^ (1 / 10 : ℝ))
        have heq : cH / (4 * (r : ℝ) ^ 2) * (1 / 2) * (n : ℝ) ^ (1 / 10 : ℝ) =
            cH * ((n : ℝ) ^ (1 / 10 : ℝ) / 2) / (4 * (r : ℝ) ^ 2) := by
          field_simp [hr2sq_pos.ne']
        have heq2 : cH / (4 * (r : ℝ) ^ 2) * (n : ℝ) ^ (1 / 10 : ℝ) / 2 =
            cH * ((n : ℝ) ^ (1 / 10 : ℝ) / 2) / (4 * (r : ℝ) ^ 2) := by
          field_simp [hr2sq_pos.ne']
        have h4 : cH * ((n : ℝ) ^ (1 / 10 : ℝ) / 2) / (4 * (r : ℝ) ^ 2) ≤
            cH * (u : ℝ) / (4 * (r : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hu_ge' (by positivity)
        linarith [hmul, heq, heq2, h4]
      rw [hT_eq]
      exact le_trans (le_trans h1 h2) h3
    have hTailStep := hTailBound n hNtaille
    have hexp_mono : Real.exp (-((cH * (m_d : ℝ) / (4 * (r : ℝ))) - 1)) ≤
        Real.exp 1 * Real.exp (-(c_tail * (n : ℝ) ^ (1 / 10 : ℝ) /
          (Real.log (n : ℝ)) ^ 2)) := by
      have hneg := neg_le_neg hT_ge_ctail
      have h1 : -((cH * (m_d : ℝ) / (4 * (r : ℝ))) - 1) =
          -(cH * (m_d : ℝ) / (4 * (r : ℝ))) + 1 := by ring
      rw [h1, ← Real.exp_add]
      rw [show (1 : ℝ) + (-(c_tail * (n : ℝ) ^ (1 / 10 : ℝ) /
          (Real.log (n : ℝ)) ^ 2)) =
        1 - c_tail * (n : ℝ) ^ (1 / 10 : ℝ) / (Real.log (n : ℝ)) ^ 2 by ring]
      apply Real.exp_le_exp.mpr
      linarith
    exact le_trans hexp_mono hTailStep
  -- Now eliminate the prime by taking it arbitrarily large.
  refine le_of_forall_pos_le_add ?_
  intro ε hεpos
  let S : Finset ℝ := (Finset.univ.image a) ∪ (Finset.univ.image B0)
  let Δa : Finset ℝ :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 ≠ q.2)).image
      (fun q => a q.1 - a q.2)
  let Δb : Finset ℝ :=
    ((Finset.univ : Finset (Fin r × Fin r)).filter (fun q => q.1 ≠ q.2)).image
      (fun q => B0 q.1 - B0 q.2)
  let Δ : Finset ℝ := Δa ∪ Δb
  have ha_mem : ∀ i : Fin n, a i ∈ Subring.closure (S : Set ℝ) := by
    intro i
    apply Subring.subset_closure
    simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact Or.inl ⟨i, rfl⟩
  have hB_mem : ∀ b : Fin r, B0 b ∈ Subring.closure (S : Set ℝ) := by
    intro b
    apply Subring.subset_closure
    simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact Or.inr ⟨b, rfl⟩
  have hΔ_sub : ∀ δ ∈ Δ, δ ∈ Subring.closure (S : Set ℝ) := by
    intro δ hδ
    simp only [Δ, Δa, Δb, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hδ
    rcases hδ with (⟨q, _hne, rfl⟩ | ⟨q, _hne, rfl⟩)
    · exact Subring.sub_mem _ (ha_mem q.1) (ha_mem q.2)
    · exact Subring.sub_mem _ (hB_mem q.1) (hB_mem q.2)
  have hΔ_ne : ∀ δ ∈ Δ, δ ≠ 0 := by
    intro δ hδ
    simp only [Δ, Δa, Δb, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hδ
    rcases hδ with (⟨q, hne, hq⟩ | ⟨q, hne, hq⟩)
    · rw [← hq]
      exact sub_ne_zero.mpr (fun h => hne (ha h))
    · rw [← hq]
      exact sub_ne_zero.mpr (fun h => hne (hB0 h))
  let C_err : ℝ := cH * (n : ℝ) / 4 + 16
  have hCerr_pos : 0 < C_err := by dsimp only [C_err]; positivity
  let P0 : ℕ := max 8 (max (commonPmin n (r - 1)) (Nat.ceil (C_err / ε)))
  have hP0_ge8 : 8 ≤ P0 := le_max_left _ _
  have hP0_ge_pmin : commonPmin n (r - 1) ≤ P0 :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hP0_ge_ceil : Nat.ceil (C_err / ε) ≤ P0 :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨p, hp, hpge, hp2, φ, hφ⟩ :=
    exists_splitting_prime_ringHom S Δ hΔ_sub hΔ_ne P0
  have hpP0 : P0 ≤ p := hpge
  have hp8 : 8 ≤ p := le_trans hP0_ge8 hpP0
  have hpmin : commonPmin n (r - 1) ≤ p := le_trans hP0_ge_pmin hpP0
  haveI : Fact p.Prime := ⟨hp⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp8R : (8 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp8
  have hCerr_div_le : C_err / (p : ℝ) ≤ ε := by
    have hceil_real : C_err / ε ≤ (Nat.ceil (C_err / ε) : ℝ) := Nat.le_ceil _
    have hP0_real : (Nat.ceil (C_err / ε) : ℝ) ≤ (P0 : ℝ) := by exact_mod_cast hP0_ge_ceil
    have hp0_le : (P0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP0
    have hdiv_le : C_err / ε ≤ (p : ℝ) := le_trans (le_trans hceil_real hP0_real) hp0_le
    have h1 : C_err ≤ (p : ℝ) * ε := (div_le_iff₀ hεpos).mp hdiv_le
    rw [mul_comm (p : ℝ) ε] at h1
    rw [div_le_iff₀ hpR]
    linarith
  let Ap : Fin n → ZMod p := fun i => φ ⟨a i, ha_mem i⟩
  let Bp : Fin r → ZMod p := fun b => φ ⟨B0 b, hB_mem b⟩
  have hAp_inj : Function.Injective Ap := by
    intro i j hij
    by_contra hne
    have hmemΔ : a i - a j ∈ Δ := by
      simp only [Δ, Δa, Δb, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact Or.inl ⟨(i, j), hne, rfl⟩
    have hval := hφ (a i - a j) hmemΔ
    apply hval
    have hxy : (⟨a i, ha_mem i⟩ : Subring.closure (S : Set ℝ)) - ⟨a j, ha_mem j⟩ =
        ⟨a i - a j, hΔ_sub (a i - a j) hmemΔ⟩ := by
      ext
      rfl
    rw [← hxy, map_sub]
    change Ap i - Ap j = 0
    rw [hij, sub_self]
  have hBp_inj : Function.Injective Bp := by
    intro i j hij
    by_contra hne
    have hmemΔ : B0 i - B0 j ∈ Δ := by
      simp only [Δ, Δa, Δb, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact Or.inr ⟨(i, j), hne, rfl⟩
    have hval := hφ (B0 i - B0 j) hmemΔ
    apply hval
    have hxy : (⟨B0 i, hB_mem i⟩ : Subring.closure (S : Set ℝ)) - ⟨B0 j, hB_mem j⟩ =
        ⟨B0 i - B0 j, hΔ_sub (B0 i - B0 j) hmemΔ⟩ := by
      ext
      rfl
    rw [← hxy, map_sub]
    change Bp i - Bp j = 0
    rw [hij, sub_self]
  let Bfun : Fin u → ZMod p := fun k => Bp (proj k)
  let chev : ℝ := c_R / Real.pi ^ 2
  have hchevpos : 0 < chev := by dsimp only [chev]; positivity
  have hQle : ∀ I : Finset (Fin n), I.card = u →
      (permSumDist u (fun k : Fin u => B0 (proj k)) (subseqU a u I)).Q ≤
        (1 / (p : ℝ)) * ∑ θ : ZMod p,
          Real.exp (- zBlockF chev Ap Bfun θ I) := by
    intro I hI
    apply permSumDist_Q_le
    intro x
    by_cases hxpos : 0 < permAtomProb (fun k : Fin u => B0 (proj k)) (subseqU a u I) x
    · have hwmem : ∀ k : Fin u, (fun k : Fin u => B0 (proj k)) k ∈ S := by
        intro k
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr ⟨proj k, rfl⟩
      have hxmem : ∀ k : Fin u, subseqU a u I k ∈ S := by
        intro k
        have hsub : subseqU a u I k = a (((Finset.equivFinOfCardEq hI).symm k).1) := by
          simp [subseqU, hI]
        rw [hsub]
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl ⟨_, rfl⟩
      have hbound := permAtomProb_le_fourier_of_hom S φ
        (fun k : Fin u => B0 (proj k)) (subseqU a u I) hwmem hxmem hu2
        c_R hcR hroos x hxpos
      refine le_trans hbound ?_
      have hx_array : (fun k : Fin u =>
            ((zMapVal S φ (subseqU a u I k) (hxmem k)).val : ℝ)) =
          subseqU (fun i : Fin n => ((Ap i).val : ℝ)) u I := by
        funext k
        let idx := ((Finset.equivFinOfCardEq hI).symm k).1
        have hsub : subseqU a u I k = a idx := by
          simp [subseqU, hI, idx]
        have hφeq : zMapVal S φ (subseqU a u I k) (hxmem k) = Ap idx := by
          dsimp only [zMapVal, Ap]
          congr 1
          exact Subtype.ext hsub
        rw [hφeq]
        simp only [subseqU, hI, dif_pos, idx]
      have hw_array : (fun k : Fin u =>
            ((zMapVal S φ ((fun k : Fin u => B0 (proj k)) k) (hwmem k)).val : ℝ)) =
          fun k : Fin u => ((Bp (proj k)).val : ℝ) := by
        funext k
        simp [zMapVal, Bp]
      have hexp_eq : ∀ θ : ZMod p,
          zFourierExp chev
            (fun k : Fin u => ((zMapVal S φ (subseqU a u I k) (hxmem k)).val : ℝ))
            (fun k : Fin u =>
              ((zMapVal S φ ((fun k : Fin u => B0 (proj k)) k) (hwmem k)).val : ℝ))
            θ = zBlockF chev Ap Bfun θ I := by
        intro θ
        rw [hx_array, hw_array]
        exact (zBlockF_eq_subseqU_sin chev Ap Bfun θ I hI).symm
      apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
      apply Finset.sum_le_sum; intro θ _
      apply Real.exp_le_exp.mpr
      rw [hexp_eq θ]
    · have hzero : permAtomProb (fun k : Fin u => B0 (proj k))
          (subseqU a u I) x = 0 :=
        le_antisymm (le_of_not_gt hxpos)
          (permAtomProb_nonneg _ _ _)
      rw [hzero]
      apply mul_nonneg
      · positivity
      · apply Finset.sum_nonneg; intro θ _
        exact (Real.exp_pos _).le
  let Pset : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powersetCard u
  have hCpos : (0 : ℝ) < (Nat.choose n u : ℝ) := by
    exact_mod_cast Nat.choose_pos hu_le
  have havgQ_le :
      (1 / (Nat.choose n u : ℝ)) *
        ∑ I ∈ Pset,
          (permSumDist u (fun k : Fin u => B0 (proj k)) (subseqU a u I)).Q ≤
      (1 / (p : ℝ)) * ∑ θ : ZMod p,
        ((1 / (Nat.choose n u : ℝ)) *
          ∑ I ∈ Pset, Real.exp (- zBlockF chev Ap Bfun θ I)) := by
    have hQsum : (∑ I ∈ Pset,
          (permSumDist u (fun k : Fin u => B0 (proj k)) (subseqU a u I)).Q) ≤
        ∑ I ∈ Pset, ((1 / (p : ℝ)) * ∑ θ : ZMod p,
          Real.exp (- zBlockF chev Ap Bfun θ I)) := by
      apply Finset.sum_le_sum
      intro I hI
      exact hQle I (Finset.mem_powersetCard.mp hI).2
    calc (1 / (Nat.choose n u : ℝ)) *
          ∑ I ∈ Pset,
            (permSumDist u (fun k : Fin u => B0 (proj k)) (subseqU a u I)).Q
        ≤ (1 / (Nat.choose n u : ℝ)) *
            ∑ I ∈ Pset, ((1 / (p : ℝ)) * ∑ θ : ZMod p,
              Real.exp (- zBlockF chev Ap Bfun θ I)) := by
            apply mul_le_mul_of_nonneg_left hQsum (by positivity)
      _ = (1 / (p : ℝ)) * ∑ θ : ZMod p,
            ((1 / (Nat.choose n u : ℝ)) *
              ∑ I ∈ Pset, Real.exp (- zBlockF chev Ap Bfun θ I)) := by
            let f : Finset (Fin n) → ZMod p → ℝ :=
              fun I θ => Real.exp (- zBlockF chev Ap Bfun θ I)
            have hswap : (∑ I ∈ Pset, ∑ θ : ZMod p, f I θ) =
                ∑ θ : ZMod p, ∑ I ∈ Pset, f I θ := Finset.sum_comm
            calc (1 / (Nat.choose n u : ℝ)) *
                  ∑ I ∈ Pset, ((1 / (p : ℝ)) * ∑ θ : ZMod p, f I θ)
                = (1 / (Nat.choose n u : ℝ)) *
                    ((1 / (p : ℝ)) * ∑ I ∈ Pset, ∑ θ : ZMod p, f I θ) := by
                    congr 1
                    rw [Finset.mul_sum]
              _ = (1 / (Nat.choose n u : ℝ)) *
                    ((1 / (p : ℝ)) * ∑ θ : ZMod p, ∑ I ∈ Pset, f I θ) := by
                    rw [hswap]
              _ = (1 / (p : ℝ)) *
                    ((1 / (Nat.choose n u : ℝ)) *
                      ∑ θ : ZMod p, ∑ I ∈ Pset, f I θ) := by ring
              _ = (1 / (p : ℝ)) * ∑ θ : ZMod p,
                    ((1 / (Nat.choose n u : ℝ)) * ∑ I ∈ Pset, f I θ) := by
                    congr 1
                    rw [Finset.mul_sum]
  have hsumH : (∑ θ : ZMod p,
        ((1 / (Nat.choose n u : ℝ)) *
          ∑ I ∈ Pset, Real.exp (- zBlockF chev Ap Bfun θ I))) ≤
      ∑ θ : ZMod p, Real.exp (- zHExp cH Ap Bp m_d θ) := by
    apply Finset.sum_le_sum
    intro θ _
    have h := avg_exp_blockF_le_H (p := p) (n := n) (u := u) (r := r) (m := m_d)
      c_R hcR Ap Bp proj θ hn2 hu2 hu_le hrpos hu_eq' hm_d hproj
    simpa only [chev, Bfun, cH] using h
  have hlevelA : 4 * Ω / ((n : ℝ) * (r : ℝ)) + 2 / (p : ℝ) < 1 := by
    have hden : 0 < (n : ℝ) * (r : ℝ) := mul_pos hnR hrR
    have h2r : (2 : ℝ) / (r : ℝ) ≤ 1 := by
      rw [div_le_one hrR]
      exact hr2R
    have h2n : 2 * Ω / (n : ℝ) ≤ 1 / 16 := by
      rw [div_le_iff₀ hnR]
      nlinarith [h32Ωle]
    have hEq : 4 * Ω / ((n : ℝ) * (r : ℝ)) =
        (2 * Ω / (n : ℝ)) * ((2 : ℝ) / (r : ℝ)) := by
      field_simp [hnR.ne', hrR.ne']
      ring
    have hnonneg : 0 ≤ 2 * Ω / (n : ℝ) := by positivity
    have h1 : 4 * Ω / ((n : ℝ) * (r : ℝ)) ≤ 1 / 16 := by
      rw [hEq]
      calc (2 * Ω / (n : ℝ)) * ((2 : ℝ) / (r : ℝ))
          ≤ (2 * Ω / (n : ℝ)) * 1 := mul_le_mul_of_nonneg_left h2r hnonneg
        _ = 2 * Ω / (n : ℝ) := by ring
        _ ≤ 1 / 16 := h2n
    have h2p : 2 / (p : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hpR]
      nlinarith [hp8R]
    linarith
  have hFF := block_ff_exp_bound (p := p) hp2 cH hcH Ap hAp_inj Bp hBp_inj
    m_d hm_d hr2 hn2 hmr_le_n N0 L0 hN03 hL0 Ω hΩpos hGG hN0n hpmin
    hlevelA hTailA hTailB
  have havg_le_ff :
      (1 / (Nat.choose n u : ℝ)) *
        ∑ I ∈ Pset,
          (permSumDist u (fun k : Fin u => B0 (proj k)) (subseqU a u I)).Q ≤
      C_ff / ((n : ℝ) * Real.sqrt ((m_d : ℝ) * ((r : ℝ) ^ 3))) +
        C_err / (p : ℝ) := by
    refine le_trans havgQ_le ?_
    have h1 : (1 / (p : ℝ)) * ∑ θ : ZMod p,
          ((1 / (Nat.choose n u : ℝ)) *
            ∑ I ∈ Pset, Real.exp (- zBlockF chev Ap Bfun θ I)) ≤
        (1 / (p : ℝ)) * ∑ θ : ZMod p, Real.exp (- zHExp cH Ap Bp m_d θ) :=
      mul_le_mul_of_nonneg_left hsumH (by positivity)
    refine le_trans h1 ?_
    have h2 := hFF
    dsimp only [C_ff, C_err] at h2 ⊢
    rw [show (m_d : ℝ) * ((2 ^ d : ℕ) : ℝ) ^ 3 = (m_d : ℝ) * (r : ℝ) ^ 3 by
      dsimp only [r]]
    exact h2
  have hden_eq : (m_d : ℝ) * ((r : ℝ) ^ 3) =
      (m_d : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3) := by
    dsimp only [r]
  rw [hden_eq]
  have htarget_le := havg_le_ff
  linarith [hCerr_div_le]

set_option maxHeartbeats 16000000 in
theorem theorem_zero_log_hpz12_all_real :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n →
        ∀ (a : Fin n → ℝ), Function.Injective a →
        ∀ (w : Fin n → ℝ), 0 < multisetM w →
        ∀ (x : ℝ),
          permAtomProb w a x ≤ C / ((n : ℝ) * Real.sqrt (multisetM w)) := by
  classical
  obtain ⟨C_blk, hCblkpos, N_blk, hNblk140, hdenseblk⟩ := dense_block_avg_Q_bound_real
  obtain ⟨Cs, hCspos, hsparse⟩ := theorem_zero_log_hpz12_sparse_real
  let C0 : ℝ := 2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2))
  have hC0pos : 0 < C0 := by
    dsimp only [C0]
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h32 : 0 ≤ Real.sqrt (3 / 2) := Real.sqrt_nonneg _
    positivity
  let Csmall : ℝ := (N_blk : ℝ) ^ 3
  let Cdense : ℝ := 2 * C0 * C_blk
  let C : ℝ := max Cs (max Csmall Cdense)
  have hCsmall_pos : 0 < Csmall := by
    dsimp only [Csmall]
    positivity
  have hCdense_pos : 0 < Cdense := by
    dsimp only [Cdense]
    positivity
  have hCpos : 0 < C := by
    dsimp only [C]
    apply lt_of_lt_of_le hCspos (le_max_left _ _)
  refine ⟨C, hCpos, ?_⟩
  intro n hn a ha w hM x
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hsqrtM_pos : 0 < Real.sqrt (multisetM w) := Real.sqrt_pos.mpr hM
  have hden_pos : 0 < (n : ℝ) * Real.sqrt (multisetM w) :=
    mul_pos hnR hsqrtM_pos
  by_cases hnN : n < N_blk
  · have hQ : permAtomProb w a x ≤ 1 := permAtomProb_le_one w a x
    have hMle : multisetM w ≤ (n : ℝ) ^ 3 := multisetM_le_cube w
    have hsqrt_le : Real.sqrt (multisetM w) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by
      have h0 := Real.sqrt_le_sqrt hMle
      have hsqrt_n3 : Real.sqrt ((n : ℝ) ^ 3) = (n : ℝ) * Real.sqrt (n : ℝ) := by
        have hpoweq : (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * (n : ℝ) := by ring
        rw [hpoweq, Real.sqrt_mul (sq_nonneg (n : ℝ)),
          Real.sqrt_sq (le_of_lt hnR)]
      rwa [hsqrt_n3] at h0
    have hden_le : (n : ℝ) * Real.sqrt (multisetM w) ≤
        (n : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hnR)
    have hnN_le : (n : ℝ) ≤ (N_blk : ℝ) := by exact_mod_cast (le_of_lt hnN)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have h0 := Real.sqrt_le_sqrt hn_le_sq
      rwa [Real.sqrt_sq (le_of_lt hnR)] at h0
    have hden_le_N3 : (n : ℝ) * Real.sqrt (multisetM w) ≤ (N_blk : ℝ) ^ 3 := by
      calc (n : ℝ) * Real.sqrt (multisetM w)
          ≤ (n : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) := hden_le
        _ = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by ring
        _ ≤ (N_blk : ℝ) ^ 2 * (N_blk : ℝ) := by
            have hsq_le : (n : ℝ) ^ 2 ≤ (N_blk : ℝ) ^ 2 :=
              pow_le_pow_left₀ (le_of_lt hnR) hnN_le 2
            have hNblk_nonneg : (0 : ℝ) ≤ (N_blk : ℝ) := by positivity
            exact mul_le_mul hsq_le (le_trans hsqrt_le_n hnN_le)
              (Real.sqrt_nonneg _) (by positivity)
        _ = (N_blk : ℝ) ^ 3 := by ring
    have hCsmall_le : Csmall ≤ C := by
      dsimp only [Csmall, C]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hbound : 1 ≤ C / ((n : ℝ) * Real.sqrt (multisetM w)) := by
      have hN3_div : 1 ≤ (N_blk : ℝ) ^ 3 /
          ((n : ℝ) * Real.sqrt (multisetM w)) := by
        rw [le_div_iff₀ hden_pos]
        rw [one_mul]
        exact hden_le_N3
      have hmono : (N_blk : ℝ) ^ 3 / ((n : ℝ) * Real.sqrt (multisetM w)) ≤
          C / ((n : ℝ) * Real.sqrt (multisetM w)) :=
        div_le_div_of_nonneg_right hCsmall_le hden_pos.le
      exact le_trans hN3_div hmono
    exact le_trans hQ hbound
  · have hNge : N_blk ≤ n := le_of_not_gt hnN
    have hn140 : 140000 ≤ n := le_trans hNblk140 hNge
    have hmaxlt : maxMult w < n := maxMult_lt_of_multisetM_pos w hM
    have hsubcast : ((n - maxMult w : ℕ) : ℝ) =
        (n : ℝ) - (maxMult w : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hmaxlt)]
    by_cases hsp : ((n - maxMult w : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ)
    · have hk1 : 1 ≤ n - maxMult w := by omega
      have h := hsparse n hn a ha w hk1 hsp x
      have hCs_le : Cs ≤ C := by
        dsimp only [C]
        exact le_max_left _ _
      exact le_trans h (div_le_div_of_nonneg_right hCs_le hden_pos.le)
    · have hk : Real.sqrt (n : ℝ) < (n : ℝ) - (maxMult w : ℝ) := by
        simpa [hsubcast] using lt_of_not_ge hsp
      -- Dyadic block decomposition
      let x0 : ℝ := (n : ℝ) ^ (1 / 10 : ℝ)
      let T0 : ℕ := Nat.floor x0
      let S : Finset ℕ := (dyadicD w).filter fun d => T0 ≤ (dyadicJ w d).card
      have htrim := dyadic_trimmed_weight_bound w hn140 hM hk
      dsimp only at htrim
      obtain ⟨hSne, hSweight⟩ := htrim
      have hx0_ge2 : (2 : ℝ) ≤ x0 := by
        have hnat : 1024 ≤ n := by omega
        have hcast : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
        have hpow : (2 : ℝ) ^ 10 ≤ (n : ℝ) := by
          have h2 : ((2 : ℝ) ^ 10) = 1024 := by norm_num
          linarith
        have hrp := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 10)
          hpow (by norm_num : (0 : ℝ) ≤ (1 / 10 : ℝ))
        have hleft : ((2 : ℝ) ^ 10) ^ (1 / 10 : ℝ) = 2 :=
          pow_ten_rpow_one_tenth 2 (by norm_num)
        rwa [hleft] at hrp
      have hT0_ge2 : 2 ≤ T0 := Nat.le_floor hx0_ge2
      have hT0_half : x0 / 2 ≤ (T0 : ℝ) := floor_ge_half_of_two_le hx0_ge2
      let m : ℕ := S.card
      have hmpos : 0 < m := by dsimp only [m]; exact Finset.card_pos.mpr hSne
      haveI : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
      let eS : Fin m ≃ {d : ℕ // d ∈ S} := (Finset.equivFin S).symm
      let dOf : Fin m → ℕ := fun i => (eS i).val
      have hdS : ∀ i, dOf i ∈ S := fun i => (eS i).property
      have hdD : ∀ i, dOf i ∈ dyadicD w := fun i => (Finset.mem_filter.mp (hdS i)).1
      have hT_le : ∀ i, T0 ≤ (dyadicJ w (dOf i)).card := fun i =>
        (Finset.mem_filter.mp (hdS i)).2
      let u : Fin m → ℕ := fun i => (dyadicJ w (dOf i)).card
      let J : Fin m → Finset (Fin n) := fun i => dyadicJ w (dOf i)
      have hJcard : ∀ i, (J i).card = u i := fun i => rfl
      have hu2 : ∀ i, 2 ≤ u i := by
        intro i
        have h := hT_le i
        dsimp only [u]
        omega
      have hJdisj : ∀ i j : Fin m, i ≠ j → Disjoint (J i) (J j) := by
        intro i j hij
        have hvalne : dOf i ≠ dOf j := by
          intro heq
          apply hij
          apply eS.injective
          exact Subtype.ext heq
        dsimp only [J]
        exact dyadicJ_disjoint w (hdD i) (hdD j) hvalne
      let Wi : Fin m → ℝ := fun i =>
        (dyadicM w (dOf i) : ℝ) * ((((2 ^ dOf i : ℕ) : ℝ) ^ 3))
      have hWi_pos : ∀ i, 0 < Wi i := by
        intro i
        dsimp only [Wi]
        have hm1 := ((mem_dyadicD w (dOf i)).mp (hdD i)).2.2
        have hmpos' : (0 : ℝ) < (dyadicM w (dOf i) : ℝ) := by
          exact_mod_cast (by omega : 0 < dyadicM w (dOf i))
        have h2pos : (0 : ℝ) < ((2 ^ dOf i : ℕ) : ℝ) := by
          apply Nat.cast_pos.mpr
          exact Nat.two_pow_pos _
        positivity
      -- average block bound from dense_block_avg_Q_bound_real
      have hQi_avg : ∀ i : Fin m,
          (1 / (Nat.choose n (u i) : ℝ)) *
            (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (u i),
              (permSumDist (u i) (subseqU w (u i) (J i))
                (subseqU a (u i) I)).Q) ≤
            C_blk / ((n : ℝ) * Real.sqrt (Wi i)) := by
        intro i
        let d := dOf i
        let mi := dyadicM w d
        let B0 := Classical.choose (exists_dyadic_proj w (hdD i) (hJcard i))
        obtain ⟨proj, hproj, hB, hB0inj⟩ :=
          Classical.choose_spec (exists_dyadic_proj w (hdD i) (hJcard i))
        have hd1 : 1 ≤ d := ((mem_dyadicD w d).mp (hdD i)).2.1
        have hm1 : 1 ≤ mi := ((mem_dyadicD w d).mp (hdD i)).2.2
        have hu_eq_d : u i = mi * 2 ^ d := by
          dsimp only [u, J, d, mi]
          exact dyadicJ_card w (hdD i)
        have hu_le_n : u i ≤ n := by
          rw [← hJcard i]
          calc (J i).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := by simp
        have hfloor_u : Nat.floor ((n : ℝ) ^ (1 / 10 : ℝ)) ≤ u i := by
          simpa only [T0, x0] using hT_le i
        have hdense_i := hdenseblk n hNge a ha d hd1 mi hm1 (u i)
          hfloor_u hu_eq_d hu_le_n B0 hB0inj proj hproj
        have hfeq : (fun k : Fin (u i) => B0 (proj k)) =
            subseqU w (u i) (J i) := by
          funext k
          exact (hB k).symm
        have hWi_eq : (mi : ℝ) * ((((2 ^ d : ℕ) : ℝ) ^ 3)) = Wi i := rfl
        calc (1 / (Nat.choose n (u i) : ℝ)) *
              (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (u i),
                (permSumDist (u i) (subseqU w (u i) (J i))
                  (subseqU a (u i) I)).Q)
            = (1 / (Nat.choose n (u i) : ℝ)) *
              (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (u i),
                (permSumDist (u i) (fun k : Fin (u i) => B0 (proj k))
                  (subseqU a (u i) I)).Q) := by
                congr 1
                apply Finset.sum_congr rfl; intro I _
                rw [hfeq]
          _ ≤ C_blk / ((n : ℝ) * Real.sqrt ((mi : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3))) := hdense_i
          _ = C_blk / ((n : ℝ) * Real.sqrt (Wi i)) := by rw [hWi_eq]
      -- Qenv and its average
      let Qenv : Equiv.Perm (Fin n) → Fin m → ℝ := fun π i =>
        (permSumDist (u i) (subseqU w (u i) (J i))
          (subseqU a (u i) ((J i).image π))).Q
      have hQpos : ∀ π i, 0 < Qenv π i := by
        intro π i
        dsimp only [Qenv]
        exact (permSumDist _ _ _).Q_pos
      have hQhalf : ∀ (π : Equiv.Perm (Fin n)) (i : Fin m),
          (permSumDist (u i) (subseqU w (u i) (J i))
            (subseqU a (u i) ((J i).image π))).Q ≤ 1 / 2 := by
        intro π i
        have hIcard : ((J i).image π).card = u i := by
          rw [Finset.card_image_of_injective _ π.injective, hJcard i]
        apply permSumDist_Q_le
        intro y
        have hYtwo : ∃ k l : Fin (u i),
            subseqU w (u i) (J i) k ≠ subseqU w (u i) (J i) l :=
          dyadic_subseqU_two_values w (hdD i) (hJcard i)
        have hXinj : Function.Injective (subseqU a (u i) ((J i).image π)) :=
          subseqU_injective_of_injective a ha ((J i).image π) hIcard
        exact permAtomProb_le_half_of_injective _ _ hXinj hYtwo y
      have hQavg_le : ∀ i : Fin m,
          (∑ π : Equiv.Perm (Fin n),
            (1 / (Nat.factorial n : ℝ)) * Qenv π i) ≤
            C_blk / ((n : ℝ) * Real.sqrt (Wi i)) := by
        intro i
        have h := avg_perm_image_eq_avg_subset (J i) (hJcard i)
          (fun I : Finset (Fin n) =>
            (permSumDist (u i) (subseqU w (u i) (J i)) (subseqU a (u i) I)).Q)
        have h' : (1 / (Nat.factorial n : ℝ)) *
              (∑ π : Equiv.Perm (Fin n), Qenv π i) =
            (1 / (Nat.choose n (u i) : ℝ)) *
              (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (u i),
                (permSumDist (u i) (subseqU w (u i) (J i))
                  (subseqU a (u i) I)).Q) := by
          simpa [Qenv] using h
        have hsum : (∑ π : Equiv.Perm (Fin n),
            (1 / (Nat.factorial n : ℝ)) * Qenv π i) =
            (1 / (Nat.factorial n : ℝ)) * (∑ π, Qenv π i) := by
          rw [Finset.mul_sum]
        rw [hsum, h']
        exact hQi_avg i
      -- qPi upper bound and Jensen
      let qPi : Equiv.Perm (Fin n) → ℝ := fun π =>
        (FinDist.sumDist (fun i : Fin m =>
          permSumDist (u i) (subseqU w (u i) (J i))
            (subseqU a (u i) ((J i).image π)))).Q
      have hcond := permAtomProb_le_avg_sumDistQ (n := n) (m := m) hmpos u J
        hJdisj hJcard w a x
      have hcond' : permAtomProb w a x ≤
          (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), qPi π := by
        simpa [qPi, J, u] using hcond
      have hQle_agg : ∀ π : Equiv.Perm (Fin n),
          qPi π ≤ C0 * aggFun (Finset.univ : Finset (Fin m)) (Qenv π) := by
        intro π
        let Yd : Fin m → FinDist := fun i =>
          permSumDist (u i) (subseqU w (u i) (J i))
            (subseqU a (u i) ((J i).image π))
        have hagg := sumDist_Q_le_C0_aggFun (m := m) (by omega : 1 ≤ m) Yd
          (fun i => hQhalf π i) (fun i => Qenv π i)
          (fun i => hQpos π i) (fun i => le_rfl)
        simpa [qPi, Yd, C0, Qenv] using hagg
      let pπ : Equiv.Perm (Fin n) → ℝ := fun _ => 1 / (Nat.factorial n : ℝ)
      have hp0 : ∀ π, 0 ≤ pπ π := by intro π; dsimp only [pπ]; positivity
      have hfacpos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
        exact_mod_cast Nat.factorial_pos n
      have hpsum : ∑ π : Equiv.Perm (Fin n), pπ π = 1 := by
        dsimp only [pπ]
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin]
        field_simp [hfacpos.ne']
      let L : ℝ := C_blk / (n : ℝ)
      have hLpos : 0 < L := by dsimp only [L]; exact div_pos hCblkpos hnR
      have hZi_le : ∀ i : Fin m,
          (∑ π : Equiv.Perm (Fin n), pπ π * Qenv π i) ≤
            L / Real.sqrt (Wi i) := by
        intro i
        have h1 := hQavg_le i
        have h2 : C_blk / ((n : ℝ) * Real.sqrt (Wi i)) =
            L / Real.sqrt (Wi i) := by
          dsimp only [L]
          field_simp [hnR.ne', (Real.sqrt_pos.mpr (hWi_pos i)).ne']
        rw [h2] at h1
        simpa only [pπ, Finset.mul_sum] using h1
      have hZi_pos : ∀ i : Fin m,
          0 < ∑ π : Equiv.Perm (Fin n), pπ π * Qenv π i := by
        intro i
        have hp_nonneg := hp0
        have hfacne : (Nat.factorial n : ℝ) ≠ 0 := hfacpos.ne'
        have hpi_pos : 0 < pπ (Classical.arbitrary (Equiv.Perm (Fin n))) := by
          dsimp only [pπ]
          positivity
        have hterm_nonneg : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
            0 ≤ pπ π * Qenv π i := fun π _ => mul_nonneg (hp0 π) (le_of_lt (hQpos π i))
        have hsingle : pπ (Classical.arbitrary (Equiv.Perm (Fin n))) *
              Qenv (Classical.arbitrary (Equiv.Perm (Fin n))) i ≤
            ∑ π : Equiv.Perm (Fin n), pπ π * Qenv π i :=
          Finset.single_le_sum hterm_nonneg (Finset.mem_univ _)
        have htermpos : 0 < pπ (Classical.arbitrary (Equiv.Perm (Fin n))) *
              Qenv (Classical.arbitrary (Equiv.Perm (Fin n))) i :=
          mul_pos hpi_pos (hQpos _ i)
        linarith
      have hmono := aggFun_mono (Finset.univ : Finset (Fin m))
        (fun i => ∑ π : Equiv.Perm (Fin n), pπ π * Qenv π i)
        (fun i => L / Real.sqrt (Wi i)) (Finset.univ_nonempty)
        (fun i _ => hZi_pos i) (fun i _ => hZi_le i)
      have hZi_pos_high : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          0 < L / Real.sqrt (Wi i) := by
        intro i _
        exact div_pos hLpos (Real.sqrt_pos.mpr (hWi_pos i))
      have hjensen := aggFun_jensen (S := (Finset.univ : Finset (Fin m)))
        (Finset.univ_nonempty) pπ hp0 hpsum
        (fun π i => Qenv π i)
        (fun π i _ => hQpos π i)
      have hLHS_j : (∑ π : Equiv.Perm (Fin n),
          pπ π * aggFun (Finset.univ : Finset (Fin m)) (Qenv π)) =
          (1 / (Nat.factorial n : ℝ)) *
            ∑ π : Equiv.Perm (Fin n),
              aggFun (Finset.univ : Finset (Fin m)) (Qenv π) := by
        dsimp only [pπ]
        rw [← Finset.mul_sum]
      have hjensen' : (1 / (Nat.factorial n : ℝ)) *
          ∑ π : Equiv.Perm (Fin n),
            aggFun (Finset.univ : Finset (Fin m)) (Qenv π) ≤
          aggFun (Finset.univ : Finset (Fin m))
            (fun i => ∑ π : Equiv.Perm (Fin n), pπ π * Qenv π i) := by
        rw [← hLHS_j]
        exact hjensen
      have haggEq := aggFun_const_div_sqrt_sum hmpos Wi hWi_pos L hLpos
      let fW : ℕ → ℝ := fun d =>
        (dyadicM w d : ℝ) * ((((2 ^ d : ℕ) : ℝ) ^ 3))
      have hsumWi : (∑ i : Fin m, Wi i) = ∑ d ∈ S, fW d := by
        have h1 : (∑ i : Fin m, Wi i) = ∑ i : Fin m, fW (eS i).val := by
          apply Finset.sum_congr rfl; intro i _; rfl
        rw [h1]
        have h2 := Equiv.sum_comp eS (fun d : {d : ℕ // d ∈ S} => fW d.val)
        rw [h2]
        exact Finset.sum_coe_sort S fW
      have hSweight' : (1 / 4 : ℝ) * multisetM w < ∑ i : Fin m, Wi i := by
        have h := hSweight
        rw [hsumWi]
        simpa [S, T0, x0, fW] using h
      have hsumWi_pos : 0 < ∑ i : Fin m, Wi i := by
        have h1 : (0 : ℝ) < (1 / 4 : ℝ) * multisetM w := by positivity
        linarith
      have hsqrt_sum_gt : (1 / 2 : ℝ) * Real.sqrt (multisetM w) <
          Real.sqrt (∑ i : Fin m, Wi i) := by
        have hquarter_nonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) * multisetM w := by positivity
        have hlt := Real.sqrt_lt_sqrt hquarter_nonneg hSweight'
        have hsqrt_quarter : Real.sqrt ((1 / 4 : ℝ) * multisetM w) =
            (1 / 2 : ℝ) * Real.sqrt (multisetM w) := by
          rw [show (1 / 4 : ℝ) * multisetM w = ((1 / 2 : ℝ) ^ 2) * multisetM w by ring]
          rw [Real.sqrt_mul (sq_nonneg (1 / 2 : ℝ)), Real.sqrt_sq (by norm_num)]
        rwa [hsqrt_quarter] at hlt
      have hsqrtWi_pos : 0 < Real.sqrt (∑ i : Fin m, Wi i) :=
        Real.sqrt_pos.mpr hsumWi_pos
      have hagg_bound : L / Real.sqrt (∑ i : Fin m, Wi i) ≤
          (2 * L) / Real.sqrt (multisetM w) := by
        have hinv_le : 1 / Real.sqrt (∑ i : Fin m, Wi i) ≤
            2 / Real.sqrt (multisetM w) := by
          have hhalfpos : (0 : ℝ) < (1 / 2 : ℝ) * Real.sqrt (multisetM w) := by positivity
          have h := one_div_le_one_div_of_le hhalfpos (le_of_lt hsqrt_sum_gt)
          have hright : 1 / ((1 / 2 : ℝ) * Real.sqrt (multisetM w)) =
              2 / Real.sqrt (multisetM w) := by
            field_simp [hsqrtM_pos.ne']
          rwa [hright] at h
        calc L / Real.sqrt (∑ i : Fin m, Wi i)
            = L * (1 / Real.sqrt (∑ i : Fin m, Wi i)) := by
              rw [div_eq_mul_inv, one_div]
          _ ≤ L * (2 / Real.sqrt (multisetM w)) :=
              mul_le_mul_of_nonneg_left hinv_le (le_of_lt hLpos)
          _ = (2 * L) / Real.sqrt (multisetM w) := by ring
      have hCdense_le : Cdense ≤ C := by
        dsimp only [C, Cdense]
        exact le_trans (le_max_right Csmall _) (le_max_right Cs _)
      calc permAtomProb w a x
          ≤ (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), qPi π := hcond'
        _ ≤ (1 / (Nat.factorial n : ℝ)) *
              ∑ π : Equiv.Perm (Fin n),
                (C0 * aggFun (Finset.univ : Finset (Fin m)) (Qenv π)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum (fun π _ => hQle_agg π)
        _ = C0 * ((1 / (Nat.factorial n : ℝ)) *
              ∑ π : Equiv.Perm (Fin n),
                aggFun (Finset.univ : Finset (Fin m)) (Qenv π)) := by
            rw [← Finset.mul_sum]
            ring
        _ ≤ C0 * aggFun (Finset.univ : Finset (Fin m))
              (fun i => ∑ π : Equiv.Perm (Fin n), pπ π * Qenv π i) :=
            mul_le_mul_of_nonneg_left hjensen' (le_of_lt hC0pos)
        _ ≤ C0 * aggFun (Finset.univ : Finset (Fin m))
              (fun i => L / Real.sqrt (Wi i)) :=
            mul_le_mul_of_nonneg_left hmono (le_of_lt hC0pos)
        _ = C0 * (L / Real.sqrt (∑ i : Fin m, Wi i)) := by
            rw [haggEq]
        _ ≤ C0 * ((2 * L) / Real.sqrt (multisetM w)) :=
            mul_le_mul_of_nonneg_left hagg_bound (le_of_lt hC0pos)
        _ = Cdense / ((n : ℝ) * Real.sqrt (multisetM w)) := by
            dsimp only [L, Cdense]
            field_simp [hnR.ne', hsqrtM_pos.ne']
        _ ≤ C / ((n : ℝ) * Real.sqrt (multisetM w)) :=
            div_le_div_of_nonneg_right hCdense_le hden_pos.le

end
end PermAnticoncentration
