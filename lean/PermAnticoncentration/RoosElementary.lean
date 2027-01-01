module

public import Mathlib

@[expose] public section

open scoped BigOperators
open scoped Classical
open scoped Topology

namespace PermAnticoncentration

noncomputable section

/-! ### Distance to nearest integer -/

/-- Distance to the nearest integer `‖x‖_ℤ = |x - round x| ∈ [0, 1/2]`. -/
def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

lemma distToInt_add_int (x : ℝ) (m : ℤ) : distToInt (x + m) = distToInt x := by
  unfold distToInt
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma abs_neg_one_zpow (n : ℤ) : |((-1 : ℝ) ^ n)| = 1 := by
  rw [← Int.cast_negOnePow ℝ n]
  have h : |((n.negOnePow : ℤ) : ℝ)| = 1 := by
    rw [← Int.cast_abs, Int.abs_negOnePow, Int.cast_one]
  exact h

lemma abs_cos_pi_le_exp_neg_two_sq (x : ℝ) :
    |Real.cos (Real.pi * x)| ≤ Real.exp (-2 * (distToInt x) ^ 2) := by
  set n : ℤ := round x
  set y : ℝ := x - (n : ℝ)
  have hy : y = x - (round x : ℝ) := rfl
  have hpi : Real.pi * x = Real.pi * y + (n : ℝ) * Real.pi := by
    have hx : y + (n : ℝ) = x := by simp [y]
    calc Real.pi * x = Real.pi * (y + (n : ℝ)) := by rw [hx]
      _ = Real.pi * y + (n : ℝ) * Real.pi := by ring
  have hcos : Real.cos (Real.pi * x) = (-1 : ℝ) ^ n * Real.cos (Real.pi * y) := by
    rw [hpi, Real.cos_add_int_mul_pi]
  have hdist : distToInt x = |y| := rfl
  have hyabs : |y| ≤ 1 / 2 := by
    rw [← hdist]
    exact distToInt_le_half x
  have hpiy : |Real.pi * y| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos, hyabs, abs_nonneg y]
  have hcosy_nonneg : 0 ≤ Real.cos (Real.pi * y) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · nlinarith [Real.pi_pos, hyabs, neg_abs_le y]
    · nlinarith [Real.pi_pos, hyabs, le_abs_self y]
  have hbound : Real.cos (Real.pi * y) ≤ 1 - 2 * y ^ 2 := by
    have h := Real.cos_le_one_sub_mul_cos_sq hpiy
    have hpi2 : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsq : (2 / Real.pi ^ 2) * (Real.pi * y) ^ 2 = 2 * y ^ 2 := by
      field_simp [hpi2]
    linarith
  have hexp : 1 - 2 * y ^ 2 ≤ Real.exp (-2 * y ^ 2) := by
    have h := Real.add_one_le_exp (-2 * y ^ 2)
    linarith
  have habs : |Real.cos (Real.pi * x)| = Real.cos (Real.pi * y) := by
    rw [hcos, abs_mul, abs_neg_one_zpow, one_mul, abs_of_nonneg hcosy_nonneg]
  rw [habs, hdist, sq_abs]
  exact hbound.trans hexp

lemma abs_cos_pi_mul_le_exp (x : ℝ) :
    |Real.cos (Real.pi * x)| ≤ Real.exp (-2 * (distToInt x) ^ 2) :=
  abs_cos_pi_le_exp_neg_two_sq x

/-! ### Elementary real inequalities -/

lemma mul_log_sub_self_add_one_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ t * Real.log t - t + 1 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h
  have h2 : t * (-Real.log t) ≤ t * (t⁻¹ - 1) := mul_le_mul_of_nonneg_left h ht.le
  have h3 : t * (t⁻¹ - 1) = 1 - t := by
    rw [mul_sub, mul_inv_cancel₀ ht.ne', mul_one]
  rw [h3] at h2
  nlinarith

lemma ratio_log_ineq {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    0 ≤ t * Real.log (t / s) - t + s := by
  have h := mul_log_sub_self_add_one_nonneg (div_pos ht hs)
  have h' : s * ((t / s) * Real.log (t / s) - t / s + 1) =
      t * Real.log (t / s) - t + s := by
    field_simp [hs.ne']
  rw [← h']
  exact mul_nonneg hs.le h

/-- The elementary perspective function `φ(u,v) = u log(u/v) - u + v`. -/
def phi (u v : ℝ) : ℝ := u * Real.log (u / v) - u + v

lemma phi_self (u : ℝ) : phi u u = 0 := by
  rw [phi]
  by_cases hu : u = 0
  · simp [hu]
  · rw [div_self hu, Real.log_one]
    ring

lemma phi_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 ≤ phi u v := by
  have ht : 0 < u / v := div_pos hu hv
  have h := mul_log_sub_self_add_one_nonneg ht
  have h' : v * ((u / v) * Real.log (u / v) - u / v + 1) =
      u * Real.log (u / v) - u + v := by
    field_simp [hv.ne']
  rw [phi, ← h']
  exact mul_nonneg hv.le h

lemma phi_tangent {u v u0 v0 : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hu0 : 0 < u0) (hv0 : 0 < v0) :
    phi u0 v0 + Real.log (u0 / v0) * (u - u0) + (1 - u0 / v0) * (v - v0) ≤ phi u v := by
  have hlog : Real.log (u / v) - Real.log (u0 / v0) =
      Real.log ((u / u0) / (v / v0)) := by
    rw [Real.log_div (div_pos hu hu0).ne' (div_pos hv hv0).ne',
      Real.log_div hu.ne' hv.ne', Real.log_div hu0.ne' hv0.ne',
      Real.log_div hu.ne' hu0.ne', Real.log_div hv.ne' hv0.ne']
    ring
  have hid : phi u v - phi u0 v0 - Real.log (u0 / v0) * (u - u0)
      - (1 - u0 / v0) * (v - v0) =
      u0 * ((u / u0) * Real.log ((u / u0) / (v / v0)) - u / u0 + v / v0) := by
    have hlog' : Real.log (u / v) = Real.log (u0 / v0) + Real.log ((u / u0) / (v / v0)) := by
      linarith
    rw [phi, phi, hlog']
    field_simp [hu0.ne', hv0.ne', hu.ne', hv.ne']
    ring
  have hrat : 0 ≤ (u / u0) * Real.log ((u / u0) / (v / v0)) - u / u0 + v / v0 := by
    have h := ratio_log_ineq (div_pos hu hu0) (div_pos hv hv0)
    simpa [div_div] using h
  have hnonneg : 0 ≤ phi u v - phi u0 v0 - Real.log (u0 / v0) * (u - u0)
      - (1 - u0 / v0) * (v - v0) := by
    rw [hid]
    exact mul_nonneg hu0.le hrat
  linarith

lemma phi_finset_avg_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (u v : ι → ℝ) (hu : ∀ i ∈ s, 0 < u i) (hv : ∀ i ∈ s, 0 < v i) :
    phi ((∑ i ∈ s, u i) / (s.card : ℝ)) ((∑ i ∈ s, v i) / (s.card : ℝ))
      ≤ (∑ i ∈ s, phi (u i) (v i)) / (s.card : ℝ) := by
  have hcard : (s.card : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs)
  have hpos : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  set u0 : ℝ := (∑ i ∈ s, u i) / (s.card : ℝ)
  set v0 : ℝ := (∑ i ∈ s, v i) / (s.card : ℝ)
  have hu0 : 0 < u0 := by
    have : 0 < ∑ i ∈ s, u i := Finset.sum_pos (fun i hi => hu i hi) hs
    exact div_pos this hpos
  have hv0 : 0 < v0 := by
    have : 0 < ∑ i ∈ s, v i := Finset.sum_pos (fun i hi => hv i hi) hs
    exact div_pos this hpos
  have hu_card : u0 * (s.card : ℝ) = ∑ i ∈ s, u i := by
    simp only [u0]
    rw [div_mul_cancel₀ _ hcard]
  have hv_card : v0 * (s.card : ℝ) = ∑ i ∈ s, v i := by
    simp only [v0]
    rw [div_mul_cancel₀ _ hcard]
  have hsumu : ∑ i ∈ s, (u i - u0) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hu_card]
    ring
  have hsumv : ∑ i ∈ s, (v i - v0) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hv_card]
    ring
  have hle : ∑ i ∈ s, (phi u0 v0 + Real.log (u0 / v0) * (u i - u0)
      + (1 - u0 / v0) * (v i - v0)) ≤ ∑ i ∈ s, phi (u i) (v i) := by
    apply Finset.sum_le_sum
    intro i hi
    exact phi_tangent (hu i hi) (hv i hi) hu0 hv0
  have hleft : ∑ i ∈ s, (phi u0 v0 + Real.log (u0 / v0) * (u i - u0)
      + (1 - u0 / v0) * (v i - v0)) = (s.card : ℝ) * phi u0 v0 := by
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      hsumu, hsumv]
    ring
  rw [hleft] at hle
  have hdiv := div_le_div_of_nonneg_right hle hpos.le
  rwa [mul_div_cancel_left₀ _ hcard] at hdiv

lemma entropy_scalar_finset {α : Type*} [DecidableEq α] (V : Finset α) (hV : V.Nonempty)
    (a : α → ℝ) (ha : ∀ v ∈ V, 0 < a v) :
    (∑ v ∈ V, a v * Real.log (a v / ((∑ w ∈ V, a w) / (V.card : ℝ)))) / (V.card : ℝ)
      ≤ (∑ v ∈ V, ∑ w ∈ V, phi (a v) (a w)) / (V.card : ℝ) ^ 2 := by
  have hpos : 0 < (V.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
  have hcard : (V.card : ℝ) ≠ 0 := hpos.ne'
  set mR : ℝ := (V.card : ℝ)
  set S : ℝ := ∑ v ∈ V, a v
  set ā : ℝ := S / mR
  have hāpos : 0 < ā := by
    have hSpos : 0 < S := Finset.sum_pos (fun v hv => ha v hv) hV
    exact div_pos hSpos hpos
  have hācard : ā * mR = S := div_mul_cancel₀ S hcard
  have hScard : S = ā * mR := hācard.symm
  -- log-sum bound
  have hlogsum : ∑ w ∈ V, Real.log (a w / ā) ≤ 0 := by
    have h1 : ∑ w ∈ V, Real.log (a w / ā) ≤ ∑ w ∈ V, (a w / ā - 1) := by
      apply Finset.sum_le_sum
      intro w hw
      exact Real.log_le_sub_one_of_pos (div_pos (ha w hw) hāpos)
    have h2 : ∑ w ∈ V, (a w / ā - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
      change S / ā - (V.card : ℝ) * 1 = 0
      rw [hScard, mul_div_cancel_left₀ (V.card : ℝ) hāpos.ne']
      ring
    linarith
  have hLsum : ∑ w ∈ V, Real.log (a w) ≤ mR * Real.log ā := by
    have heq : ∑ w ∈ V, Real.log (a w / ā) = (∑ w ∈ V, Real.log (a w)) - mR * Real.log ā := by
      calc ∑ w ∈ V, Real.log (a w / ā)
          = ∑ w ∈ V, (Real.log (a w) - Real.log ā) :=
            Finset.sum_congr rfl (fun w hw => by
              rw [Real.log_div (ha w hw).ne' hāpos.ne'])
        _ = (∑ w ∈ V, Real.log (a w)) - ∑ w ∈ V, Real.log ā := by
            rw [Finset.sum_sub_distrib]
        _ = (∑ w ∈ V, Real.log (a w)) - mR * Real.log ā := by
            rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  -- algebra
  have hS1 : ∑ v ∈ V, a v * Real.log (a v / ā) =
      (∑ v ∈ V, a v * Real.log (a v)) - S * Real.log ā := by
    have h : ∀ v ∈ V, a v * Real.log (a v / ā) = a v * Real.log (a v) - a v * Real.log ā := by
      intro v hv
      rw [Real.log_div (ha v hv).ne' hāpos.ne']
      ring
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hinner : ∀ v ∈ V, ∑ w ∈ V, phi (a v) (a w) =
      mR * (a v * Real.log (a v)) - a v * (∑ w ∈ V, Real.log (a w)) - mR * a v + S := by
    intro v hv
    have h : ∀ w ∈ V, phi (a v) (a w) =
        a v * Real.log (a v) - a v * Real.log (a w) - a v + a w := by
      intro w hw
      rw [phi, Real.log_div (ha v hv).ne' (ha w hw).ne']
      ring
    rw [Finset.sum_congr rfl h]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
    change (V.card : ℝ) * (a v * Real.log (a v)) - a v * (∑ w ∈ V, Real.log (a w))
      - (V.card : ℝ) * a v + S = _
    ring
  have hS2 : ∑ v ∈ V, ∑ w ∈ V, phi (a v) (a w) =
      mR * (∑ v ∈ V, a v * Real.log (a v)) - S * (∑ w ∈ V, Real.log (a w)) := by
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    change mR * (∑ x ∈ V, a x * Real.log (a x))
        - S * (∑ w ∈ V, Real.log (a w))
        - mR * S + (V.card : ℝ) * S = _
    rw [show (V.card : ℝ) = mR from rfl]
    ring
  have hkey : S * (∑ w ∈ V, Real.log (a w)) ≤ S * (mR * Real.log ā) :=
    mul_le_mul_of_nonneg_left hLsum (Finset.sum_nonneg (fun v hv => (ha v hv).le))
  have hmain : (∑ v ∈ V, a v * Real.log (a v / ā)) * mR ≤
      ∑ v ∈ V, ∑ w ∈ V, phi (a v) (a w) := by
    rw [hS1, hS2]
    nlinarith [hkey]
  -- divide
  have hmul : (∑ v ∈ V, a v * Real.log (a v / ā)) / mR ≤
      (∑ v ∈ V, ∑ w ∈ V, phi (a v) (a w)) / mR ^ 2 := by
    rw [div_le_div_iff₀ hpos (pow_pos hpos 2)]
    nlinarith [hmain, hpos]
  simpa [mR, S, ā] using hmul

/-! ### Permutation fibers and conditional averages -/

section Fibers

variable {N : ℕ}

/-- Prefix function recording the values of a permutation on the first `k` positions
of the reveal order `τ`. -/
def prefFun (τ : Equiv.Perm (Fin N)) (k : ℕ) (σ : Equiv.Perm (Fin N)) :
    Fin N → Option (Fin N) :=
  fun r => if (r : ℕ) < k then some (σ (τ r)) else none

/-- Fiber of the prefix map at level `k`. -/
def permFiber (τ : Equiv.Perm (Fin N)) (k : ℕ) (σ : Equiv.Perm (Fin N)) :
    Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter (fun ρ => prefFun τ k ρ = prefFun τ k σ)

/-- Conditional average of `z` over the level-`k` prefix fiber of `σ`. -/
def condAvg (τ : Equiv.Perm (Fin N)) (k : ℕ) (z : Equiv.Perm (Fin N) → ℝ)
    (σ : Equiv.Perm (Fin N)) : ℝ :=
  (∑ ρ ∈ permFiber τ k σ, z ρ) / ((permFiber τ k σ).card : ℝ)

lemma mem_permFiber_iff (τ : Equiv.Perm (Fin N)) (k : ℕ)
    (ρ σ : Equiv.Perm (Fin N)) :
    ρ ∈ permFiber τ k σ ↔ ∀ r : Fin N, (r : ℕ) < k → ρ (τ r) = σ (τ r) := by
  unfold permFiber prefFun
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h r hr
    have hr' := congr_fun h r
    simp only [hr, if_true, Option.some.injEq] at hr'
    exact hr'
  · intro h
    funext r
    by_cases hr : (r : ℕ) < k
    · simp only [hr, if_true, Option.some.injEq]
      exact h r hr
    · simp only [hr, if_false]

lemma mem_permFiber_self (τ : Equiv.Perm (Fin N)) (k : ℕ) (σ : Equiv.Perm (Fin N)) :
    σ ∈ permFiber τ k σ := by
  rw [mem_permFiber_iff]
  intro r _
  rfl

lemma permFiber_eq_of_prefFun_eq (τ : Equiv.Perm (Fin N)) (k : ℕ)
    {ρ σ : Equiv.Perm (Fin N)} (h : prefFun τ k ρ = prefFun τ k σ) :
    permFiber τ k ρ = permFiber τ k σ := by
  unfold permFiber
  rw [h]

lemma permFiber_eq_of_mem (τ : Equiv.Perm (Fin N)) (k : ℕ)
    {ρ σ : Equiv.Perm (Fin N)} (h : ρ ∈ permFiber τ k σ) :
    permFiber τ k ρ = permFiber τ k σ := by
  apply permFiber_eq_of_prefFun_eq
  exact (Finset.mem_filter.mp h).2

lemma permFiber_nonempty (τ : Equiv.Perm (Fin N)) (k : ℕ) (σ : Equiv.Perm (Fin N)) :
    (permFiber τ k σ).Nonempty :=
  ⟨σ, mem_permFiber_self τ k σ⟩

lemma permFiber_card_pos (τ : Equiv.Perm (Fin N)) (k : ℕ) (σ : Equiv.Perm (Fin N)) :
    0 < (permFiber τ k σ).card :=
  Finset.card_pos.mpr (permFiber_nonempty τ k σ)

lemma condAvg_pos (τ : Equiv.Perm (Fin N)) (k : ℕ) (z : Equiv.Perm (Fin N) → ℝ)
    (hz : ∀ σ, 0 < z σ) (σ : Equiv.Perm (Fin N)) :
    0 < condAvg τ k z σ := by
  unfold condAvg
  have hsum : 0 < ∑ ρ ∈ permFiber τ k σ, z ρ :=
    Finset.sum_pos (fun ρ _ => hz ρ) (permFiber_nonempty τ k σ)
  exact div_pos hsum (Nat.cast_pos.mpr (permFiber_card_pos τ k σ))

lemma condAvg_congr (τ : Equiv.Perm (Fin N)) (k : ℕ) (z : Equiv.Perm (Fin N) → ℝ)
    {ρ σ : Equiv.Perm (Fin N)} (h : prefFun τ k ρ = prefFun τ k σ) :
    condAvg τ k z ρ = condAvg τ k z σ := by
  unfold condAvg
  rw [permFiber_eq_of_prefFun_eq τ k h]

lemma permFiber_zero (τ : Equiv.Perm (Fin N)) (σ : Equiv.Perm (Fin N)) :
    permFiber τ 0 σ = Finset.univ := by
  ext ρ
  rw [mem_permFiber_iff]
  simp

lemma condAvg_zero (τ : Equiv.Perm (Fin N)) (z : Equiv.Perm (Fin N) → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    condAvg τ 0 z σ =
      (∑ ρ : Equiv.Perm (Fin N), z ρ) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
  unfold condAvg
  rw [permFiber_zero, Finset.card_univ]

lemma permFiber_top (τ : Equiv.Perm (Fin N)) (σ : Equiv.Perm (Fin N)) :
    permFiber τ N σ = {σ} := by
  ext ρ
  rw [mem_permFiber_iff, Finset.mem_singleton]
  constructor
  · intro h
    exact Equiv.ext fun x => by
      have hx := h (τ.symm x) (by simp)
      simpa only [Equiv.apply_symm_apply] using hx
  · intro h r _
    rw [h]

lemma condAvg_top (τ : Equiv.Perm (Fin N)) (z : Equiv.Perm (Fin N) → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    condAvg τ N z σ = z σ := by
  unfold condAvg
  rw [permFiber_top]
  simp

lemma prefFun_mono (τ : Equiv.Perm (Fin N)) {k l : ℕ} (hkl : k ≤ l)
    {ρ σ : Equiv.Perm (Fin N)} (h : prefFun τ l ρ = prefFun τ l σ) :
    prefFun τ k ρ = prefFun τ k σ := by
  funext r
  by_cases hr : (r : ℕ) < k
  · have hrl : (r : ℕ) < l := lt_of_lt_of_le hr hkl
    have := congr_fun h r
    simp only [prefFun, hr, hrl, if_true] at this ⊢
    exact this
  · simp only [prefFun, hr, if_false]

/-- Averaging over fibers of a map preserves the total sum against any function
constant on fibers. -/
lemma sum_fiber_cond_mul_eq {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (g : X → Y) (F h : X → ℝ) (hh : ∀ x x', g x = g x' → h x = h x') :
    (∑ x : X, ((∑ ρ ∈ Finset.univ.filter (fun ρ => g ρ = g x), F ρ) /
        ((Finset.univ.filter (fun ρ => g ρ = g x)).card : ℝ)) * h x) =
      ∑ x : X, F x * h x := by
  classical
  set fib : Y → Finset X := fun y => Finset.univ.filter (fun x => g x = y)
  have hgroup : (∑ x : X, ((∑ ρ ∈ Finset.univ.filter (fun ρ => g ρ = g x), F ρ) /
        ((Finset.univ.filter (fun ρ => g ρ = g x)).card : ℝ)) * h x) =
      ∑ y : Y, ∑ x ∈ fib y, ((∑ ρ ∈ fib y, F ρ) / ((fib y).card : ℝ)) * h x := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset X) g
      (fun x => ((∑ ρ ∈ Finset.univ.filter (fun ρ => g ρ = g x), F ρ) /
        ((Finset.univ.filter (fun ρ => g ρ = g x)).card : ℝ)) * h x)]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x hx
    have hgx : g x = y := (Finset.mem_filter.mp hx).2
    simp only [fib, hgx]
  rw [hgroup]
  simp only [fib]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset X) g (fun x => F x * h x)]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hne : (fib y).Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have hx0g : g x0 = y := (Finset.mem_filter.mp hx0).2
    have hconst : ∀ x ∈ fib y, h x = h x0 := by
      intro x hx
      have hxg : g x = y := (Finset.mem_filter.mp hx).2
      exact hh x x0 (hxg.trans hx0g.symm)
    have hcardne : ((fib y).card : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨x0, hx0⟩)
    have hcardpos : (0 : ℝ) < ((fib y).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x0, hx0⟩)
    have hsumconst : ∑ x ∈ fib y, h x = ((fib y).card : ℝ) * h x0 := by
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hleft : ∑ x ∈ fib y, ((∑ ρ ∈ fib y, F ρ) / ((fib y).card : ℝ)) * h x =
        (∑ ρ ∈ fib y, F ρ) * h x0 := by
      rw [← Finset.mul_sum, hsumconst]
      field_simp [hcardne]
    have hright : ∑ x ∈ fib y, F x * h x = (∑ ρ ∈ fib y, F ρ) * h x0 := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [hconst x hx]), ← Finset.sum_mul]
    rw [hleft, hright]
  · have hempty : fib y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hempty' : Finset.univ.filter (fun x : X => g x = y) = ∅ := by simpa [fib] using hempty
    simp [hempty']

end Fibers

section Entropy

variable {N : ℕ}

lemma sum_condAvg_mul_eq (τ : Equiv.Perm (Fin N)) (k : ℕ)
    (z : Equiv.Perm (Fin N) → ℝ) (h : Equiv.Perm (Fin N) → ℝ)
    (hh : ∀ ρ σ, prefFun τ k ρ = prefFun τ k σ → h ρ = h σ) :
    (∑ σ : Equiv.Perm (Fin N), condAvg τ k z σ * h σ) =
      ∑ σ : Equiv.Perm (Fin N), z σ * h σ := by
  simpa [condAvg, permFiber] using
    sum_fiber_cond_mul_eq (prefFun τ k) z h hh

lemma sum_condAvg_step_eq (τ : Equiv.Perm (Fin N)) (k : ℕ)
    (z : Equiv.Perm (Fin N) → ℝ) :
    (∑ σ : Equiv.Perm (Fin N),
        condAvg τ (k+1) z σ * Real.log (condAvg τ k z σ)) =
      ∑ σ : Equiv.Perm (Fin N),
        condAvg τ k z σ * Real.log (condAvg τ k z σ) := by
  have hmeas_k : ∀ ρ σ : Equiv.Perm (Fin N),
      prefFun τ (k+1) ρ = prefFun τ (k+1) σ →
        Real.log (condAvg τ k z ρ) = Real.log (condAvg τ k z σ) := by
    intro ρ σ h
    have hmono := prefFun_mono τ (Nat.le_succ k) h
    rw [condAvg_congr τ k z hmono]
  have hmeas_k' : ∀ ρ σ : Equiv.Perm (Fin N),
      prefFun τ k ρ = prefFun τ k σ →
        Real.log (condAvg τ k z ρ) = Real.log (condAvg τ k z σ) := by
    intro ρ σ h
    rw [condAvg_congr τ k z h]
  calc (∑ σ : Equiv.Perm (Fin N),
        condAvg τ (k+1) z σ * Real.log (condAvg τ k z σ))
      = ∑ σ : Equiv.Perm (Fin N), z σ * Real.log (condAvg τ k z σ) :=
        sum_condAvg_mul_eq τ (k+1) z (fun σ => Real.log (condAvg τ k z σ)) hmeas_k
    _ = ∑ σ : Equiv.Perm (Fin N),
        condAvg τ k z σ * Real.log (condAvg τ k z σ) :=
        (sum_condAvg_mul_eq τ k z (fun σ => Real.log (condAvg τ k z σ)) hmeas_k').symm

lemma entropy_chain_rule (τ : Equiv.Perm (Fin N))
    (z : Equiv.Perm (Fin N) → ℝ) :
    (∑ k ∈ Finset.range N,
        ∑ σ : Equiv.Perm (Fin N), condAvg τ (k+1) z σ *
          (Real.log (condAvg τ (k+1) z σ) - Real.log (condAvg τ k z σ))) =
      (∑ σ : Equiv.Perm (Fin N), z σ * Real.log (z σ)) -
        (∑ σ : Equiv.Perm (Fin N), z σ) *
          Real.log ((∑ σ : Equiv.Perm (Fin N), z σ) /
            (Fintype.card (Equiv.Perm (Fin N)) : ℝ)) := by
  classical
  let X := Equiv.Perm (Fin N)
  let B : ℕ → ℝ := fun k => ∑ σ : X, condAvg τ k z σ * Real.log (condAvg τ k z σ)
  have hstep : ∀ k : ℕ,
      (∑ σ : X, condAvg τ (k+1) z σ *
          (Real.log (condAvg τ (k+1) z σ) - Real.log (condAvg τ k z σ))) =
        B (k+1) - B k := by
    intro k
    have h1 : ∑ σ : X, condAvg τ (k+1) z σ *
          (Real.log (condAvg τ (k+1) z σ) - Real.log (condAvg τ k z σ)) =
        (∑ σ : X, condAvg τ (k+1) z σ * Real.log (condAvg τ (k+1) z σ)) -
          ∑ σ : X, condAvg τ (k+1) z σ * Real.log (condAvg τ k z σ) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro σ _
      ring
    rw [h1, sum_condAvg_step_eq τ k z]
  have hGpos : 0 < (Fintype.card X : ℝ) := by
    have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨1⟩
    exact Nat.cast_pos.mpr hpos
  have hGne : (Fintype.card X : ℝ) ≠ 0 := hGpos.ne'
  have hBN : B N = ∑ σ : X, z σ * Real.log (z σ) := by
    simp only [B]
    apply Finset.sum_congr rfl
    intro σ _
    rw [condAvg_top τ z σ]
  have hB0 : B 0 = (∑ σ : X, z σ) *
      Real.log ((∑ σ : X, z σ) / (Fintype.card X : ℝ)) := by
    simp only [B]
    have hconst : ∀ σ : X, condAvg τ 0 z σ =
        (∑ ρ : X, z ρ) / (Fintype.card X : ℝ) := fun σ => condAvg_zero τ z σ
    simp_rw [hconst]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hGE : (Fintype.card X : ℝ) * ((∑ ρ : X, z ρ) / (Fintype.card X : ℝ)) =
        ∑ ρ : X, z ρ := by
      rw [mul_div_cancel₀ _ hGne]
    calc (Fintype.card X : ℝ) *
          (((∑ ρ : X, z ρ) / (Fintype.card X : ℝ)) *
            Real.log ((∑ ρ : X, z ρ) / (Fintype.card X : ℝ)))
        = ((Fintype.card X : ℝ) * ((∑ ρ : X, z ρ) / (Fintype.card X : ℝ))) *
            Real.log ((∑ ρ : X, z ρ) / (Fintype.card X : ℝ)) := by ring
      _ = (∑ ρ : X, z ρ) *
            Real.log ((∑ ρ : X, z ρ) / (Fintype.card X : ℝ)) := by rw [hGE]
  calc (∑ k ∈ Finset.range N,
        ∑ σ : Equiv.Perm (Fin N), condAvg τ (k+1) z σ *
          (Real.log (condAvg τ (k+1) z σ) - Real.log (condAvg τ k z σ)))
      = ∑ k ∈ Finset.range N, (B (k+1) - B k) := by
        apply Finset.sum_congr rfl
        intro k _
        exact hstep k
    _ = ∑ k ∈ Finset.range N, (-(B k - B (k+1))) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = -(∑ k ∈ Finset.range N, (B k - B (k+1))) := by rw [Finset.sum_neg_distrib]
    _ = -(B 0 - B N) := by rw [Finset.sum_range_sub' B N]
    _ = B N - B 0 := by ring
    _ = (∑ σ : X, z σ * Real.log (z σ)) -
        (∑ σ : X, z σ) *
          Real.log ((∑ σ : X, z σ) / (Fintype.card X : ℝ)) := by
        rw [hBN, hB0]

end Entropy

section BlockIneq

variable {N : ℕ}

lemma permFiber_succ_eq (τ : Equiv.Perm (Fin N)) (k : Fin N)
    (σ : Equiv.Perm (Fin N)) :
    permFiber τ ((k : ℕ) + 1) σ =
      (permFiber τ (k : ℕ) σ).filter (fun ρ => ρ (τ k) = σ (τ k)) := by
  ext ρ
  rw [mem_permFiber_iff, Finset.mem_filter, mem_permFiber_iff]
  constructor
  · intro h
    refine ⟨fun r hr => h r (by omega), h k (by omega)⟩
  · intro h r hr
    by_cases hrk : (r : ℕ) < (k : ℕ)
    · exact h.1 r hrk
    · have hreq : r = k := Fin.ext (by omega)
      subst hreq
      exact h.2

lemma prefFun_eq_of_mem_filter (τ : Equiv.Perm (Fin N)) (k : ℕ)
    (y : Fin N → Option (Fin N)) {σ : Equiv.Perm (Fin N)}
    (hσ : σ ∈ Finset.univ.filter (fun ρ => prefFun τ k ρ = y)) :
    prefFun τ k σ = y := (Finset.mem_filter.mp hσ).2

lemma permFiber_eq_filter_of_eq_prefFun (τ : Equiv.Perm (Fin N)) (k : ℕ)
    {y : Fin N → Option (Fin N)} {σ : Equiv.Perm (Fin N)} (hσ : prefFun τ k σ = y) :
    permFiber τ k σ = Finset.univ.filter (fun ρ => prefFun τ k ρ = y) := by
  unfold permFiber
  rw [hσ]

lemma permFiber_eq_filter_of_mem (τ : Equiv.Perm (Fin N)) (k : ℕ)
    {y : Fin N → Option (Fin N)} {σ : Equiv.Perm (Fin N)}
    (hσ : σ ∈ Finset.univ.filter (fun ρ => prefFun τ k ρ = y)) :
    permFiber τ k σ = Finset.univ.filter (fun ρ => prefFun τ k ρ = y) :=
  permFiber_eq_filter_of_eq_prefFun τ k (prefFun_eq_of_mem_filter τ k y hσ)

lemma condAvg_eq_filter_avg (τ : Equiv.Perm (Fin N)) (k : ℕ)
    (z : Equiv.Perm (Fin N) → ℝ) {y : Fin N → Option (Fin N)}
    {σ : Equiv.Perm (Fin N)}
    (hσ : σ ∈ Finset.univ.filter (fun ρ => prefFun τ k ρ = y)) :
    condAvg τ k z σ =
      (∑ ρ ∈ Finset.univ.filter (fun ρ => prefFun τ k ρ = y), z ρ) /
        ((Finset.univ.filter (fun ρ => prefFun τ k ρ = y)).card : ℝ) := by
  unfold condAvg
  rw [permFiber_eq_filter_of_mem τ k hσ]

section BlockSetup

variable {N : ℕ}

lemma sum_swap_mul_filter_eq {M : Type*} [AddCommMonoid M]
    (B : Finset (Equiv.Perm (Fin N))) (p : Fin N) (v w : Fin N)
    (hB : ∀ σ ∈ B, Equiv.swap v w * σ ∈ B) (F : Equiv.Perm (Fin N) → M) :
    (∑ σ ∈ B.filter (fun σ => σ p = v), F (Equiv.swap v w * σ)) =
      ∑ σ ∈ B.filter (fun σ => σ p = w), F σ := by
  apply Finset.sum_bij (fun σ _ => Equiv.swap v w * σ)
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    refine ⟨hB σ hσ.1, ?_⟩
    rw [Equiv.Perm.mul_apply, hσ.2]
    exact Equiv.swap_apply_left v w
  · intro σ1 _ σ2 _ h
    exact mul_left_cancel h
  · intro ρ hρ
    rw [Finset.mem_filter] at hρ
    refine ⟨Equiv.swap v w * ρ, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨hB ρ hρ.1, ?_⟩
      rw [Equiv.Perm.mul_apply, hρ.2]
      exact Equiv.swap_apply_right v w
    · rw [Equiv.swap_mul_self_mul]
  · intro σ _
    rfl

variable (τ : Equiv.Perm (Fin N)) (k : Fin N) (σ0 : Equiv.Perm (Fin N))

/-- The set of positions revealed up to level `k`. -/
def posR : Finset (Fin N) := (Finset.Iio k).image τ

/-- The set of values already used by `σ0` on the first `k` reveal positions. -/
def valP : Finset (Fin N) := (posR τ k).image σ0

/-- The set of still available values at level `k`. -/
def blockV : Finset (Fin N) := Finset.univ \ valP τ k σ0

/-- The level-`k` fiber of `σ0`. -/
def blockB : Finset (Equiv.Perm (Fin N)) := permFiber τ (k : ℕ) σ0

/-- The subfiber of `blockB` with value `v` at position `τ k`. -/
def blockBv (v : Fin N) : Finset (Equiv.Perm (Fin N)) :=
  (blockB τ k σ0).filter (fun σ => σ (τ k) = v)

lemma posR_card : (posR τ k).card = (k : ℕ) := by
  unfold posR
  rw [Finset.card_image_of_injective _ τ.injective, Fin.card_Iio]

lemma valP_card : (valP τ k σ0).card = (k : ℕ) := by
  unfold valP
  rw [Finset.card_image_of_injective _ σ0.injective, posR_card]

lemma blockV_card : (blockV τ k σ0).card = N - (k : ℕ) := by
  unfold blockV
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    valP_card]

lemma mem_blockB_iff (σ : Equiv.Perm (Fin N)) :
    σ ∈ blockB τ k σ0 ↔ ∀ r : Fin N, (r : ℕ) < (k : ℕ) → σ (τ r) = σ0 (τ r) := by
  unfold blockB
  rw [mem_permFiber_iff]

lemma mem_posR_iff (x : Fin N) : x ∈ posR τ k ↔ τ.symm x ∈ Finset.Iio k := by
  unfold posR
  constructor
  · intro hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    simpa using hr
  · intro hx
    exact Finset.mem_image.mpr ⟨τ.symm x, hx, by simp⟩

lemma mem_valP_iff (v : Fin N) : v ∈ valP τ k σ0 ↔ σ0.symm v ∈ posR τ k := by
  unfold valP
  constructor
  · intro hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    simpa using hx
  · intro hv
    exact Finset.mem_image.mpr ⟨σ0.symm v, hv, by simp⟩

lemma blockB_agree (σ : Equiv.Perm (Fin N)) (hσ : σ ∈ blockB τ k σ0)
    {x : Fin N} (hx : x ∈ posR τ k) : σ x = σ0 x := by
  unfold posR at hx
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
  exact (mem_blockB_iff τ k σ0 σ).mp hσ r (by simpa using hr)

lemma blockB_swap_mul_mem {v w : Fin N} (hv : v ∈ blockV τ k σ0)
    (hw : w ∈ blockV τ k σ0) {σ : Equiv.Perm (Fin N)} (hσ : σ ∈ blockB τ k σ0) :
    Equiv.swap v w * σ ∈ blockB τ k σ0 := by
  rw [mem_blockB_iff] at hσ ⊢
  intro r hr
  rw [Equiv.Perm.mul_apply]
  have hx : σ (τ r) = σ0 (τ r) := hσ r hr
  have hxR : τ r ∈ posR τ k :=
    Finset.mem_image.mpr ⟨r, by simpa using hr, rfl⟩
  have hxmem : σ0 (τ r) ∈ valP τ k σ0 :=
    Finset.mem_image.mpr ⟨τ r, hxR, rfl⟩
  have hvnot : σ0 (τ r) ≠ v := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hxmem)
  have hwnot : σ0 (τ r) ≠ w := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hxmem)
  rw [hx, Equiv.swap_apply_of_ne_of_ne hvnot hwnot]

lemma blockB_image_eval_eq_blockV :
    (blockB τ k σ0).image (fun σ => σ (τ k)) = blockV τ k σ0 := by
  ext v
  constructor
  · intro hv
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hv
    simp only [blockV, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hvP
    obtain ⟨x, hxR, hxv⟩ := Finset.mem_image.mp hvP
    have hσx : σ x = σ0 x := blockB_agree τ k σ0 σ hσ hxR
    have hxeq : x = τ k := by
      have : σ x = σ (τ k) := by rw [hσx, hxv]
      exact σ.injective this
    have hpos : τ k ∈ posR τ k := hxeq ▸ hxR
    have hbad := (mem_posR_iff τ k (τ k)).mp hpos
    simp at hbad
  · intro hv
    have hvnotP : v ∉ valP τ k σ0 := (Finset.mem_sdiff.mp hv).2
    let j : Fin N := σ0.symm v
    have hjv : σ0 j = v := by simp [j]
    have hjnotR : j ∉ posR τ k := by
      intro hjR
      exact hvnotP ((mem_valP_iff τ k σ0 v).mpr (by simpa [j] using hjR))
    let σ : Equiv.Perm (Fin N) := σ0 * Equiv.swap (τ k) j
    refine Finset.mem_image.mpr ⟨σ, ?_, ?_⟩
    · rw [mem_blockB_iff]
      intro r hr
      dsimp only [σ]
      rw [Equiv.Perm.mul_apply]
      have hxR : τ r ∈ posR τ k :=
        Finset.mem_image.mpr ⟨r, by simpa using hr, rfl⟩
      have hne1 : τ r ≠ τ k := by
        intro h
        have hrk : r = k := τ.injective h
        subst hrk
        exact absurd hr (by simp)
      have hne2 : τ r ≠ j := fun h => hjnotR (h ▸ hxR)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · dsimp only [σ]
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hjv]

lemma blockBv_nonempty {v : Fin N} (hv : v ∈ blockV τ k σ0) :
    (blockBv τ k σ0 v).Nonempty := by
  obtain ⟨σ, hσ, hσv⟩ := Finset.mem_image.mp
    (by rw [blockB_image_eval_eq_blockV]; exact hv)
  exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hσv⟩⟩

lemma blockBv_card_eq {v w : Fin N} (hv : v ∈ blockV τ k σ0)
    (hw : w ∈ blockV τ k σ0) :
    (blockBv τ k σ0 v).card = (blockBv τ k σ0 w).card := by
  have h := sum_swap_mul_filter_eq (blockB τ k σ0) (τ k) v w
    (fun σ hσ => blockB_swap_mul_mem τ k σ0 hv hw hσ) (fun _ => (1 : ℕ))
  simpa [blockBv] using h

lemma blockB_card_eq {v : Fin N} (hv : v ∈ blockV τ k σ0) :
    (blockB τ k σ0).card = (N - (k : ℕ)) * (blockBv τ k σ0 v).card := by
  have hmap : Set.MapsTo (fun σ : Equiv.Perm (Fin N) => σ (τ k))
      (blockB τ k σ0 : Set (Equiv.Perm (Fin N))) (blockV τ k σ0 : Set (Fin N)) := by
    intro σ hσ
    have : σ (τ k) ∈ (blockB τ k σ0).image (fun σ => σ (τ k)) :=
      Finset.mem_image.mpr ⟨σ, hσ, rfl⟩
    simpa [blockB_image_eval_eq_blockV] using this
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  have hsum : ∑ w ∈ blockV τ k σ0, (blockBv τ k σ0 w).card =
      (blockV τ k σ0).card * (blockBv τ k σ0 v).card := by
    rw [Finset.sum_congr rfl (fun w hw => blockBv_card_eq τ k σ0 hw hv),
      Finset.sum_const]
    rfl
  have h' : (blockB τ k σ0).card = (blockV τ k σ0).card * (blockBv τ k σ0 v).card := by
    simpa [blockBv] using hcard.trans hsum
  rw [h', blockV_card]

def blockAv (τ : Equiv.Perm (Fin N)) (k : Fin N) (σ0 : Equiv.Perm (Fin N))
    (z : Equiv.Perm (Fin N) → ℝ) (v : Fin N) : ℝ :=
  (∑ σ ∈ blockBv τ k σ0 v, z σ) / ((blockBv τ k σ0 v).card : ℝ)

lemma blockV_nonempty : (blockV τ k σ0).Nonempty := by
  apply Finset.card_pos.mp
  rw [blockV_card]
  omega

lemma condAvg_blockB_eq (z : Equiv.Perm (Fin N) → ℝ) {σ : Equiv.Perm (Fin N)}
    (hσ : σ ∈ blockB τ k σ0) :
    condAvg τ (k : ℕ) z σ =
      (∑ ρ ∈ blockB τ k σ0, z ρ) / ((blockB τ k σ0).card : ℝ) := by
  unfold condAvg
  have hfib : permFiber τ (k : ℕ) σ = blockB τ k σ0 := by
    unfold blockB
    exact permFiber_eq_of_mem τ (k : ℕ) hσ
  rw [hfib]

lemma condAvg_succ_eq_blockAv (z : Equiv.Perm (Fin N) → ℝ) {v : Fin N}
    {σ : Equiv.Perm (Fin N)} (hσ : σ ∈ blockBv τ k σ0 v) :
    condAvg τ ((k : ℕ) + 1) z σ = blockAv τ k σ0 z v := by
  rw [blockBv, Finset.mem_filter] at hσ
  unfold condAvg blockAv
  have hfib : permFiber τ ((k : ℕ) + 1) σ = blockBv τ k σ0 v := by
    rw [permFiber_succ_eq τ k σ]
    have hfibk : permFiber τ (k : ℕ) σ = blockB τ k σ0 := by
      unfold blockB
      exact permFiber_eq_of_mem τ (k : ℕ) hσ.1
    rw [hfibk]
    unfold blockBv
    ext ρ
    rw [Finset.mem_filter, Finset.mem_filter]
    have hσv : σ (τ k) = v := hσ.2
    rw [hσv]
  rw [hfib]

lemma blockBv_card_NeZero {v : Fin N} (hv : v ∈ blockV τ k σ0) :
    ((blockBv τ k σ0 v).card : ℝ) ≠ 0 := by
  have hne := Finset.card_ne_zero.mpr (blockBv_nonempty τ k σ0 hv)
  exact Nat.cast_ne_zero.mpr hne

lemma block_mean_eq (z : Equiv.Perm (Fin N) → ℝ) :
    (∑ ρ ∈ blockB τ k σ0, z ρ) / ((blockB τ k σ0).card : ℝ) =
      (∑ v ∈ blockV τ k σ0, blockAv τ k σ0 z v) /
        ((N - (k : ℕ) : ℕ) : ℝ) := by
  classical
  obtain ⟨v0, hv0⟩ := blockV_nonempty τ k σ0
  have hmpos : 0 < N - (k : ℕ) := by have := k.2; omega
  have hcpos : (0 : ℝ) < ((blockBv τ k σ0 v0).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (blockBv_nonempty τ k σ0 hv0))
  have hcne : ((blockBv τ k σ0 v0).card : ℝ) ≠ 0 := hcpos.ne'
  have hmne : ((N - (k : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hmpos)
  have hmap : ∀ σ ∈ blockB τ k σ0, σ (τ k) ∈ blockV τ k σ0 := by
    intro σ hσ
    have : σ (τ k) ∈ (blockB τ k σ0).image (fun σ => σ (τ k)) :=
      Finset.mem_image.mpr ⟨σ, hσ, rfl⟩
    simpa [blockB_image_eval_eq_blockV] using this
  have hpartition : ∑ v ∈ blockV τ k σ0, ∑ σ ∈ blockBv τ k σ0 v, z σ =
      ∑ σ ∈ blockB τ k σ0, z σ := by
    simpa [blockBv] using Finset.sum_fiberwise_of_maps_to hmap (fun σ : Equiv.Perm (Fin N) => z σ)
  have hsumAv : ∑ v ∈ blockV τ k σ0, blockAv τ k σ0 z v =
      (∑ σ ∈ blockB τ k σ0, z σ) / ((blockBv τ k σ0 v0).card : ℝ) := by
    unfold blockAv
    have hcards : ∀ v ∈ blockV τ k σ0,
        (blockBv τ k σ0 v).card = (blockBv τ k σ0 v0).card :=
      fun v hv => blockBv_card_eq τ k σ0 hv hv0
    calc ∑ v ∈ blockV τ k σ0,
          (∑ σ ∈ blockBv τ k σ0 v, z σ) / ((blockBv τ k σ0 v).card : ℝ)
        = ∑ v ∈ blockV τ k σ0,
          (∑ σ ∈ blockBv τ k σ0 v, z σ) / ((blockBv τ k σ0 v0).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [hcards v hv]
      _ = (∑ v ∈ blockV τ k σ0, ∑ σ ∈ blockBv τ k σ0 v, z σ) /
            ((blockBv τ k σ0 v0).card : ℝ) := by
          rw [Finset.sum_div]
      _ = (∑ σ ∈ blockB τ k σ0, z σ) / ((blockBv τ k σ0 v0).card : ℝ) := by
          rw [hpartition]
  have hBcard : (blockB τ k σ0).card = (N - (k : ℕ)) * (blockBv τ k σ0 v0).card :=
    blockB_card_eq τ k σ0 hv0
  have hBcardR : ((blockB τ k σ0).card : ℝ) =
      ((N - (k : ℕ) : ℕ) : ℝ) * ((blockBv τ k σ0 v0).card : ℝ) := by
    rw [hBcard]
    push_cast
    ring
  rw [hsumAv, hBcardR]
  field_simp [hcne, hmne]

lemma sum_swap_mul_blockBv_eq (v w : Fin N) (hv : v ∈ blockV τ k σ0)
    (hw : w ∈ blockV τ k σ0) (z : Equiv.Perm (Fin N) → ℝ) :
    (∑ σ ∈ blockBv τ k σ0 v, z (Equiv.swap v w * σ)) =
      ∑ σ ∈ blockBv τ k σ0 w, z σ := by
  simpa [blockBv] using
    sum_swap_mul_filter_eq (blockB τ k σ0) (τ k) v w
      (fun σ hσ => blockB_swap_mul_mem τ k σ0 hv hw hσ) z

lemma blockAv_swap_eq (v w : Fin N) (hv : v ∈ blockV τ k σ0)
    (hw : w ∈ blockV τ k σ0) (z : Equiv.Perm (Fin N) → ℝ) :
    blockAv τ k σ0 z w =
      (∑ σ ∈ blockBv τ k σ0 v, z (Equiv.swap v w * σ)) /
        ((blockBv τ k σ0 v).card : ℝ) := by
  unfold blockAv
  rw [sum_swap_mul_blockBv_eq τ k σ0 v w hv hw z, blockBv_card_eq τ k σ0 hv hw]

lemma phi_blockAv_le (v w : Fin N) (hv : v ∈ blockV τ k σ0)
    (hw : w ∈ blockV τ k σ0) (z : Equiv.Perm (Fin N) → ℝ)
    (hz : ∀ σ, 0 < z σ) :
    phi (blockAv τ k σ0 z v) (blockAv τ k σ0 z w) ≤
      (∑ σ ∈ blockBv τ k σ0 v,
          phi (z σ) (z (Equiv.swap v w * σ))) /
        ((blockBv τ k σ0 v).card : ℝ) := by
  have hu : ∀ σ ∈ blockBv τ k σ0 v, 0 < z σ := fun σ _ => hz σ
  have hv' : ∀ σ ∈ blockBv τ k σ0 v, 0 < z (Equiv.swap v w * σ) := fun σ _ => hz _
  have h := phi_finset_avg_le (blockBv τ k σ0 v) (blockBv_nonempty τ k σ0 hv)
    z (fun σ => z (Equiv.swap v w * σ)) hu hv'
  have h1 : (∑ σ ∈ blockBv τ k σ0 v, z σ) /
      ((blockBv τ k σ0 v).card : ℝ) = blockAv τ k σ0 z v := rfl
  have h2 : (∑ σ ∈ blockBv τ k σ0 v, z (Equiv.swap v w * σ)) /
      ((blockBv τ k σ0 v).card : ℝ) = blockAv τ k σ0 z w :=
    (blockAv_swap_eq τ k σ0 v w hv hw z).symm
  rwa [h1, h2] at h

lemma block_lhs_eq (z : Equiv.Perm (Fin N) → ℝ) :
    (∑ σ ∈ blockB τ k σ0,
        condAvg τ ((k : ℕ) + 1) z σ *
          (Real.log (condAvg τ ((k : ℕ) + 1) z σ) -
            Real.log (condAvg τ (k : ℕ) z σ))) =
      ((blockB τ k σ0).card : ℝ) / ((N - (k : ℕ) : ℕ) : ℝ) *
        ∑ v ∈ blockV τ k σ0, blockAv τ k σ0 z v *
          (Real.log (blockAv τ k σ0 z v) -
            Real.log ((∑ ρ ∈ blockB τ k σ0, z ρ) /
              ((blockB τ k σ0).card : ℝ))) := by
  classical
  have hmpos : 0 < N - (k : ℕ) := by have := k.2; omega
  have hmne : ((N - (k : ℕ) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hmpos)
  have hmap : ∀ σ ∈ blockB τ k σ0, σ (τ k) ∈ blockV τ k σ0 := by
    intro σ hσ
    have : σ (τ k) ∈ (blockB τ k σ0).image (fun σ => σ (τ k)) :=
      Finset.mem_image.mpr ⟨σ, hσ, rfl⟩
    simpa [blockB_image_eval_eq_blockV] using this
  have hcardR : ∀ v ∈ blockV τ k σ0,
      ((blockBv τ k σ0 v).card : ℝ) =
        ((blockB τ k σ0).card : ℝ) / ((N - (k : ℕ) : ℕ) : ℝ) := by
    intro v hv
    have hnat := blockB_card_eq τ k σ0 hv
    have hcast : ((blockB τ k σ0).card : ℝ) =
        ((N - (k : ℕ) : ℕ) : ℝ) * ((blockBv τ k σ0 v).card : ℝ) := by
      rw [hnat]
      push_cast
      ring
    rw [hcast]
    field_simp [hmne]
  have hpart : (∑ σ ∈ blockB τ k σ0,
        condAvg τ ((k : ℕ) + 1) z σ *
          (Real.log (condAvg τ ((k : ℕ) + 1) z σ) -
            Real.log (condAvg τ (k : ℕ) z σ))) =
      ∑ v ∈ blockV τ k σ0, ∑ σ ∈ blockBv τ k σ0 v,
        condAvg τ ((k : ℕ) + 1) z σ *
          (Real.log (condAvg τ ((k : ℕ) + 1) z σ) -
            Real.log (condAvg τ (k : ℕ) z σ)) := by
    have := Finset.sum_fiberwise_of_maps_to hmap
      (fun σ : Equiv.Perm (Fin N) =>
        condAvg τ ((k : ℕ) + 1) z σ *
          (Real.log (condAvg τ ((k : ℕ) + 1) z σ) -
            Real.log (condAvg τ (k : ℕ) z σ)))
    simpa [blockBv] using this.symm
  rw [hpart]
  have hinner : ∀ v ∈ blockV τ k σ0,
      (∑ σ ∈ blockBv τ k σ0 v,
        condAvg τ ((k : ℕ) + 1) z σ *
          (Real.log (condAvg τ ((k : ℕ) + 1) z σ) -
            Real.log (condAvg τ (k : ℕ) z σ))) =
      ((blockB τ k σ0).card : ℝ) / ((N - (k : ℕ) : ℕ) : ℝ) *
        (blockAv τ k σ0 z v *
          (Real.log (blockAv τ k σ0 z v) -
            Real.log ((∑ ρ ∈ blockB τ k σ0, z ρ) /
              ((blockB τ k σ0).card : ℝ)))) := by
    intro v hv
    have hc : ∀ σ ∈ blockBv τ k σ0 v,
        condAvg τ ((k : ℕ) + 1) z σ = blockAv τ k σ0 z v ∧
        condAvg τ (k : ℕ) z σ =
          (∑ ρ ∈ blockB τ k σ0, z ρ) / ((blockB τ k σ0).card : ℝ) := by
      intro σ hσ
      refine ⟨condAvg_succ_eq_blockAv τ k σ0 z hσ, ?_⟩
      exact condAvg_blockB_eq τ k σ0 z (Finset.mem_filter.mp hσ).1
    rw [Finset.sum_congr rfl (fun σ hσ => by rw [(hc σ hσ).1, (hc σ hσ).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcardR v hv]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

lemma block_sum_swap_reindex (z : Equiv.Perm (Fin N) → ℝ) {σ : Equiv.Perm (Fin N)}
    (hσ : σ ∈ blockB τ k σ0) :
    (∑ w ∈ blockV τ k σ0, phi (z σ) (z (Equiv.swap (σ (τ k)) w * σ))) =
      ∑ j' ∈ Finset.Ioi k, phi (z σ) (z (σ * Equiv.swap (τ k) (τ j'))) := by
  classical
  have hσv : σ (τ k) ∈ blockV τ k σ0 := by
    have : σ (τ k) ∈ (blockB τ k σ0).image (fun σ => σ (τ k)) :=
      Finset.mem_image.mpr ⟨σ, hσ, rfl⟩
    simpa [blockB_image_eval_eq_blockV] using this
  have hswap : ∀ w : Fin N,
      Equiv.swap (σ (τ k)) w * σ = σ * Equiv.swap (τ k) (σ.symm w) := by
    intro w
    rw [Equiv.swap_mul_eq_mul_swap, Equiv.Perm.inv_def]
    simp only [Equiv.symm_apply_apply]
  have hsum_eq : (∑ w ∈ blockV τ k σ0,
        phi (z σ) (z (Equiv.swap (σ (τ k)) w * σ))) =
      ∑ w ∈ blockV τ k σ0,
        phi (z σ) (z (σ * Equiv.swap (τ k) (σ.symm w))) := by
    apply Finset.sum_congr rfl
    intro w _
    rw [hswap w]
  rw [hsum_eq]
  have hIci_sum : (∑ w ∈ blockV τ k σ0,
        phi (z σ) (z (σ * Equiv.swap (τ k) (σ.symm w)))) =
      ∑ r ∈ Finset.Ici k, phi (z σ) (z (σ * Equiv.swap (τ k) (τ r))) := by
    apply Finset.sum_bij (fun w _ => τ.symm (σ.symm w))
    · intro w hw
      have hwV : w ∈ blockV τ k σ0 := hw
      have hnotIio : ¬ (τ.symm (σ.symm w) ∈ Finset.Iio k) := by
        intro hr
        have hjR : σ.symm w ∈ posR τ k :=
          (mem_posR_iff τ k (σ.symm w)).mpr (by simpa using hr)
        have hwP : w ∈ valP τ k σ0 := by
          have hσj := blockB_agree τ k σ0 σ hσ hjR
          have hw_eq : w = σ (σ.symm w) := (Equiv.apply_symm_apply σ w).symm
          rw [hw_eq, hσj]
          exact Finset.mem_image.mpr ⟨σ.symm w, hjR, rfl⟩
        exact (Finset.mem_sdiff.mp hwV).2 hwP
      exact Finset.mem_Ici.mpr (le_of_not_gt (by simpa using hnotIio))
    · intro w1 _ w2 _ h
      have h1 : σ.symm w1 = σ.symm w2 := τ.symm.injective h
      simpa using congr_arg σ h1
    · intro r hr
      have hrIci : k ≤ r := Finset.mem_Ici.mp hr
      have hrnotIio : ¬ (r ∈ Finset.Iio k) := by
        intro hlt
        exact absurd hrIci (not_le_of_gt (by simpa using hlt))
      have hnotposR : τ r ∉ posR τ k := by
        intro hR
        have hmemIio : τ.symm (τ r) ∈ Finset.Iio k :=
          (mem_posR_iff τ k (τ r)).mp hR
        have hrIio : r ∈ Finset.Iio k := by simpa using hmemIio
        exact hrnotIio hrIio
      refine ⟨σ (τ r), ?_, ?_⟩
      · simp only [blockV, Finset.mem_sdiff, Finset.mem_univ, true_and]
        intro hP
        obtain ⟨x, hxR, hxeq⟩ := Finset.mem_image.mp hP
        have hσx : σ x = σ0 x := blockB_agree τ k σ0 σ hσ hxR
        have hτr_eq : τ r = x := σ.injective (by rw [← hxeq, hσx])
        exact hnotposR (hτr_eq ▸ hxR)
      · simp
    · intro w _
      simp

  have hIci : Finset.Ici k = insert k (Finset.Ioi k) := by
    ext r
    simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_Ioi]
    constructor
    · intro h
      rcases eq_or_lt_of_le h with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr h'
    · intro h
      rcases h with h | h
      · exact h ▸ le_rfl
      · exact le_of_lt h
  rw [hIci_sum, hIci, Finset.sum_insert (by simp)]
  have hkzero : phi (z σ) (z (σ * Equiv.swap (τ k) (τ k))) = 0 := by
    rw [show Equiv.swap (τ k) (τ k) = 1 from Equiv.swap_eq_one_iff.mpr rfl,
      mul_one, phi_self]
  rw [hkzero, zero_add]

lemma blockAv_pos (v : Fin N) (hv : v ∈ blockV τ k σ0)
    (z : Equiv.Perm (Fin N) → ℝ) (hz : ∀ σ, 0 < z σ) :
    0 < blockAv τ k σ0 z v := by
  unfold blockAv
  exact div_pos
    (Finset.sum_pos (fun σ _ => hz σ) (blockBv_nonempty τ k σ0 hv))
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (blockBv_nonempty τ k σ0 hv)))

lemma block_fiber_ineq (z : Equiv.Perm (Fin N) → ℝ) (hz : ∀ σ, 0 < z σ) :
    (∑ σ ∈ blockB τ k σ0,
        condAvg τ ((k : ℕ) + 1) z σ *
          (Real.log (condAvg τ ((k : ℕ) + 1) z σ) -
            Real.log (condAvg τ (k : ℕ) z σ))) ≤
      (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
        ∑ j' ∈ Finset.Ioi k,
          ∑ σ ∈ blockB τ k σ0,
            phi (z σ) (z (σ * Equiv.swap (τ k) (τ j'))) := by
  classical
  let mR : ℝ := ((N - (k : ℕ) : ℕ) : ℝ)
  have hmpos : 0 < N - (k : ℕ) := by have := k.2; omega
  have hmRpos : 0 < mR := Nat.cast_pos.mpr hmpos
  have hmRne : mR ≠ 0 := hmRpos.ne'
  have hBpos : 0 < (blockB τ k σ0).card := permFiber_card_pos τ (k : ℕ) σ0
  have hBne : ((blockB τ k σ0).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBpos.ne'
  have hσ0B : σ0 ∈ blockB τ k σ0 := mem_permFiber_self τ (k : ℕ) σ0
  have hā_eq : (∑ ρ ∈ blockB τ k σ0, z ρ) / ((blockB τ k σ0).card : ℝ) =
      condAvg τ (k : ℕ) z σ0 := (condAvg_blockB_eq τ k σ0 z hσ0B).symm
  have hāpos : 0 < (∑ ρ ∈ blockB τ k σ0, z ρ) / ((blockB τ k σ0).card : ℝ) := by
    rw [hā_eq]
    exact condAvg_pos τ (k : ℕ) z hz σ0
  have hmean : condAvg τ (k : ℕ) z σ0 =
      (∑ v ∈ blockV τ k σ0, blockAv τ k σ0 z v) / mR := by
    rw [condAvg_blockB_eq τ k σ0 z hσ0B]
    rw [block_mean_eq τ k σ0 z]
  have hVcardR : ((blockV τ k σ0).card : ℝ) = mR := by
    rw [blockV_card]
  have hāV : (∑ ρ ∈ blockB τ k σ0, z ρ) / ((blockB τ k σ0).card : ℝ) =
      (∑ v ∈ blockV τ k σ0, blockAv τ k σ0 z v) / mR :=
    hā_eq.trans hmean
  have hAvgEq : (∑ v ∈ blockV τ k σ0, blockAv τ k σ0 z v) / mR =
      (∑ ρ ∈ blockB τ k σ0, z ρ) / ((blockB τ k σ0).card : ℝ) := hāV.symm
  -- rewrite the LHS using block_lhs_eq and log_div
  have hlog_eq : ∀ v ∈ blockV τ k σ0,
      blockAv τ k σ0 z v * (Real.log (blockAv τ k σ0 z v) -
          Real.log ((∑ ρ ∈ blockB τ k σ0, z ρ) / ((blockB τ k σ0).card : ℝ))) =
        blockAv τ k σ0 z v *
          Real.log (blockAv τ k σ0 z v /
            ((∑ ρ ∈ blockB τ k σ0, z ρ) / ((blockB τ k σ0).card : ℝ))) := by
    intro v hv
    rw [Real.log_div (blockAv_pos τ k σ0 v hv z hz).ne' hāpos.ne']
  have hLHS : (∑ σ ∈ blockB τ k σ0,
        condAvg τ ((k : ℕ) + 1) z σ *
          (Real.log (condAvg τ ((k : ℕ) + 1) z σ) -
            Real.log (condAvg τ (k : ℕ) z σ))) =
      ((blockB τ k σ0).card : ℝ) *
        ((∑ v ∈ blockV τ k σ0, blockAv τ k σ0 z v *
          Real.log (blockAv τ k σ0 z v /
            ((∑ ρ ∈ blockB τ k σ0, z ρ) / ((blockB τ k σ0).card : ℝ)))) / mR) := by
    rw [block_lhs_eq τ k σ0 z]
    have hsum_eq : (∑ v ∈ blockV τ k σ0, blockAv τ k σ0 z v *
        (Real.log (blockAv τ k σ0 z v) -
          Real.log ((∑ ρ ∈ blockB τ k σ0, z ρ) / ((blockB τ k σ0).card : ℝ)))) =
        ∑ v ∈ blockV τ k σ0, blockAv τ k σ0 z v *
          Real.log (blockAv τ k σ0 z v /
            ((∑ ρ ∈ blockB τ k σ0, z ρ) / ((blockB τ k σ0).card : ℝ))) := by
      apply Finset.sum_congr rfl
      intro v hv
      exact hlog_eq v hv
    rw [hsum_eq]
    field_simp [hmRne]
    ring
  -- scalar inequality
  have hscalar := entropy_scalar_finset (blockV τ k σ0) (blockV_nonempty τ k σ0)
    (fun v => blockAv τ k σ0 z v)
    (fun v hv => blockAv_pos τ k σ0 v hv z hz)
  rw [hVcardR, hAvgEq] at hscalar
  -- Jensen inequality
  have hphi_sum : ∑ v ∈ blockV τ k σ0, ∑ w ∈ blockV τ k σ0,
        phi (blockAv τ k σ0 z v) (blockAv τ k σ0 z w) ≤
      ∑ v ∈ blockV τ k σ0, ∑ w ∈ blockV τ k σ0,
        (∑ σ ∈ blockBv τ k σ0 v,
          phi (z σ) (z (Equiv.swap v w * σ))) /
          ((blockBv τ k σ0 v).card : ℝ) := by
    apply Finset.sum_le_sum
    intro v hv
    apply Finset.sum_le_sum
    intro w hw
    exact phi_blockAv_le τ k σ0 v w hv hw z hz
  have hcardR : ∀ v ∈ blockV τ k σ0,
      ((blockBv τ k σ0 v).card : ℝ) = ((blockB τ k σ0).card : ℝ) / mR := by
    intro v hv
    have hnat := blockB_card_eq τ k σ0 hv
    have hcast : ((blockB τ k σ0).card : ℝ) =
        mR * ((blockBv τ k σ0 v).card : ℝ) := by
      rw [hnat]
      simp only [mR]
      push_cast
      ring
    rw [hcast]
    field_simp [hmRne]
  -- reindex the triple sum
  have hmap : ∀ σ ∈ blockB τ k σ0, σ (τ k) ∈ blockV τ k σ0 := by
    intro σ hσ
    have : σ (τ k) ∈ (blockB τ k σ0).image (fun σ => σ (τ k)) :=
      Finset.mem_image.mpr ⟨σ, hσ, rfl⟩
    simpa [blockB_image_eval_eq_blockV] using this
  have hT : (∑ v ∈ blockV τ k σ0, ∑ w ∈ blockV τ k σ0,
        ∑ σ ∈ blockBv τ k σ0 v, phi (z σ) (z (Equiv.swap v w * σ))) =
      ∑ j' ∈ Finset.Ioi k, ∑ σ ∈ blockB τ k σ0,
        phi (z σ) (z (σ * Equiv.swap (τ k) (τ j'))) := by
    have h1 : ∀ w ∈ blockV τ k σ0,
        (∑ v ∈ blockV τ k σ0, ∑ σ ∈ blockBv τ k σ0 v,
          phi (z σ) (z (Equiv.swap v w * σ))) =
        ∑ σ ∈ blockB τ k σ0, phi (z σ) (z (Equiv.swap (σ (τ k)) w * σ)) := by
      intro w hw
      have := Finset.sum_fiberwise_of_maps_to hmap
        (fun σ : Equiv.Perm (Fin N) => phi (z σ) (z (Equiv.swap (σ (τ k)) w * σ)))
      rw [← this]
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro σ hσ
      have hσv : σ (τ k) = v := (Finset.mem_filter.mp hσ).2
      rw [hσv]
    calc (∑ v ∈ blockV τ k σ0, ∑ w ∈ blockV τ k σ0,
          ∑ σ ∈ blockBv τ k σ0 v, phi (z σ) (z (Equiv.swap v w * σ)))
        = ∑ w ∈ blockV τ k σ0, ∑ v ∈ blockV τ k σ0,
            ∑ σ ∈ blockBv τ k σ0 v, phi (z σ) (z (Equiv.swap v w * σ)) := by
          rw [Finset.sum_comm]
      _ = ∑ w ∈ blockV τ k σ0,
            ∑ σ ∈ blockB τ k σ0, phi (z σ) (z (Equiv.swap (σ (τ k)) w * σ)) := by
          apply Finset.sum_congr rfl
          intro w hw
          exact h1 w hw
      _ = ∑ σ ∈ blockB τ k σ0,
            ∑ w ∈ blockV τ k σ0, phi (z σ) (z (Equiv.swap (σ (τ k)) w * σ)) := by
          rw [Finset.sum_comm]
      _ = ∑ σ ∈ blockB τ k σ0,
            ∑ j' ∈ Finset.Ioi k, phi (z σ) (z (σ * Equiv.swap (τ k) (τ j'))) := by
          apply Finset.sum_congr rfl
          intro σ hσ
          exact block_sum_swap_reindex τ k σ0 z hσ
      _ = ∑ j' ∈ Finset.Ioi k, ∑ σ ∈ blockB τ k σ0,
            phi (z σ) (z (σ * Equiv.swap (τ k) (τ j'))) := by
          rw [Finset.sum_comm]
  -- combine
  have hsum_rewrite : (∑ v ∈ blockV τ k σ0, ∑ w ∈ blockV τ k σ0,
      (∑ σ ∈ blockBv τ k σ0 v,
        phi (z σ) (z (Equiv.swap v w * σ))) /
        ((blockBv τ k σ0 v).card : ℝ)) =
      (mR / ((blockB τ k σ0).card : ℝ)) *
        ∑ j' ∈ Finset.Ioi k, ∑ σ ∈ blockB τ k σ0,
          phi (z σ) (z (σ * Equiv.swap (τ k) (τ j'))) := by
    have hfactor : ∀ v ∈ blockV τ k σ0,
        (∑ w ∈ blockV τ k σ0,
          (∑ σ ∈ blockBv τ k σ0 v,
            phi (z σ) (z (Equiv.swap v w * σ))) /
              ((blockBv τ k σ0 v).card : ℝ)) =
        (mR / ((blockB τ k σ0).card : ℝ)) *
          ∑ w ∈ blockV τ k σ0, ∑ σ ∈ blockBv τ k σ0 v,
            phi (z σ) (z (Equiv.swap v w * σ)) := by
      intro v hv
      rw [hcardR v hv, ← Finset.sum_div]
      field_simp [hmRne, hBne]
    calc (∑ v ∈ blockV τ k σ0, ∑ w ∈ blockV τ k σ0,
          (∑ σ ∈ blockBv τ k σ0 v,
            phi (z σ) (z (Equiv.swap v w * σ))) /
            ((blockBv τ k σ0 v).card : ℝ))
        = ∑ v ∈ blockV τ k σ0, (mR / ((blockB τ k σ0).card : ℝ)) *
            ∑ w ∈ blockV τ k σ0, ∑ σ ∈ blockBv τ k σ0 v,
              phi (z σ) (z (Equiv.swap v w * σ)) := by
          apply Finset.sum_congr rfl
          intro v hv
          exact hfactor v hv
      _ = (mR / ((blockB τ k σ0).card : ℝ)) *
            ∑ v ∈ blockV τ k σ0, ∑ w ∈ blockV τ k σ0,
              ∑ σ ∈ blockBv τ k σ0 v, phi (z σ) (z (Equiv.swap v w * σ)) := by
          rw [← Finset.mul_sum]
      _ = (mR / ((blockB τ k σ0).card : ℝ)) *
            ∑ j' ∈ Finset.Ioi k, ∑ σ ∈ blockB τ k σ0,
              phi (z σ) (z (σ * Equiv.swap (τ k) (τ j'))) := by
          rw [hT]
  -- main chain
  calc (∑ σ ∈ blockB τ k σ0,
        condAvg τ ((k : ℕ) + 1) z σ *
          (Real.log (condAvg τ ((k : ℕ) + 1) z σ) -
            Real.log (condAvg τ (k : ℕ) z σ)))
      = ((blockB τ k σ0).card : ℝ) *
        ((∑ v ∈ blockV τ k σ0, blockAv τ k σ0 z v *
          Real.log (blockAv τ k σ0 z v /
            ((∑ ρ ∈ blockB τ k σ0, z ρ) / ((blockB τ k σ0).card : ℝ)))) / mR) := hLHS
    _ ≤ ((blockB τ k σ0).card : ℝ) *
        ((∑ v ∈ blockV τ k σ0, ∑ w ∈ blockV τ k σ0,
          phi (blockAv τ k σ0 z v) (blockAv τ k σ0 z w)) / mR ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_pos.mpr hBpos).le
          -- hscalar gives exactly the bracket inequality
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hscalar
    _ ≤ ((blockB τ k σ0).card : ℝ) *
        ((∑ v ∈ blockV τ k σ0, ∑ w ∈ blockV τ k σ0,
          (∑ σ ∈ blockBv τ k σ0 v,
            phi (z σ) (z (Equiv.swap v w * σ))) /
            ((blockBv τ k σ0 v).card : ℝ)) / mR ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_pos.mpr hBpos).le
          exact div_le_div_of_nonneg_right hphi_sum (sq_nonneg mR)
    _ = (1 / mR) *
        ∑ j' ∈ Finset.Ioi k, ∑ σ ∈ blockB τ k σ0,
          phi (z σ) (z (σ * Equiv.swap (τ k) (τ j'))) := by
          rw [hsum_rewrite]
          field_simp [hmRne, hBne]

lemma level_step_ineq (τ : Equiv.Perm (Fin N)) (k : Fin N)
    (z : Equiv.Perm (Fin N) → ℝ) (hz : ∀ σ, 0 < z σ) :
    (∑ σ : Equiv.Perm (Fin N),
        condAvg τ ((k : ℕ) + 1) z σ *
          (Real.log (condAvg τ ((k : ℕ) + 1) z σ) -
            Real.log (condAvg τ (k : ℕ) z σ))) ≤
      (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
        ∑ j' ∈ Finset.Ioi k, ∑ σ : Equiv.Perm (Fin N),
          phi (z σ) (z (σ * Equiv.swap (τ k) (τ j'))) := by
  classical
  let X := Equiv.Perm (Fin N)
  let g : X → (Fin N → Option (Fin N)) := fun σ => prefFun τ (k : ℕ) σ
  let L : X → ℝ := fun σ =>
    condAvg τ ((k : ℕ) + 1) z σ *
      (Real.log (condAvg τ ((k : ℕ) + 1) z σ) -
        Real.log (condAvg τ (k : ℕ) z σ))
  let R : Fin N → X → ℝ := fun j' σ =>
    phi (z σ) (z (σ * Equiv.swap (τ k) (τ j')))
  have hblock : ∀ y : Fin N → Option (Fin N),
      (∑ σ ∈ Finset.univ.filter (fun σ => g σ = y), L σ) ≤
        (1 / ((N - (k : ℕ) : ℕ) : ℝ)) * ∑ j' ∈ Finset.Ioi k,
          ∑ σ ∈ Finset.univ.filter (fun σ => g σ = y), R j' σ := by
    intro y
    by_cases hy : (Finset.univ.filter (fun σ => g σ = y)).Nonempty
    · obtain ⟨σ0, hσ0⟩ := hy
      have hσ0eq : prefFun τ (k : ℕ) σ0 = y := (Finset.mem_filter.mp hσ0).2
      have hBeq : blockB τ k σ0 = Finset.univ.filter (fun σ => g σ = y) := by
        unfold blockB
        exact permFiber_eq_filter_of_eq_prefFun τ (k : ℕ) hσ0eq
      have h := block_fiber_ineq τ k σ0 z hz
      dsimp only [L, R]
      rw [← hBeq]
      exact h
    · have hempty : Finset.univ.filter (fun σ => g σ = y) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hy
      simp [hempty]
  have hsumL : (∑ σ : X, L σ) =
      ∑ y : Fin N → Option (Fin N),
        ∑ σ ∈ Finset.univ.filter (fun σ => g σ = y), L σ := by
    rw [Finset.sum_fiberwise (Finset.univ : Finset X) g L]
  have hsumR : ∀ j' : Fin N, (∑ σ : X, R j' σ) =
      ∑ y : Fin N → Option (Fin N),
        ∑ σ ∈ Finset.univ.filter (fun σ => g σ = y), R j' σ := by
    intro j'
    rw [Finset.sum_fiberwise (Finset.univ : Finset X) g (R j')]
  calc (∑ σ : Equiv.Perm (Fin N), L σ)
      = ∑ y : Fin N → Option (Fin N),
          ∑ σ ∈ Finset.univ.filter (fun σ => g σ = y), L σ := hsumL
    _ ≤ ∑ y : Fin N → Option (Fin N),
          (1 / ((N - (k : ℕ) : ℕ) : ℝ)) * ∑ j' ∈ Finset.Ioi k,
            ∑ σ ∈ Finset.univ.filter (fun σ => g σ = y), R j' σ :=
        Finset.sum_le_sum (fun y _ => hblock y)
    _ = (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
          ∑ y : Fin N → Option (Fin N), ∑ j' ∈ Finset.Ioi k,
            ∑ σ ∈ Finset.univ.filter (fun σ => g σ = y), R j' σ := by
        rw [Finset.mul_sum]
    _ = (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
          ∑ j' ∈ Finset.Ioi k, ∑ y : Fin N → Option (Fin N),
            ∑ σ ∈ Finset.univ.filter (fun σ => g σ = y), R j' σ := by
        congr 1
        rw [Finset.sum_comm]
    _ = (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
          ∑ j' ∈ Finset.Ioi k, ∑ σ : Equiv.Perm (Fin N),
            phi (z σ) (z (σ * Equiv.swap (τ k) (τ j'))) := by
        congr 1
        apply Finset.sum_congr rfl
        intro j' _
        exact (hsumR j').symm

lemma pair_exp_identity (z x : ℝ) :
    z * (x * (Real.exp x - 1)) + (z * Real.exp x) * ((-x) * (Real.exp (-x) - 1))
      = 2 * (z * (max 0 x * (Real.exp (max 0 x) - 1))
          + (z * Real.exp x) * (max 0 (-x) * (Real.exp (max 0 (-x)) - 1))) := by
  by_cases hx : 0 ≤ x
  · have hp : max 0 x = x := max_eq_right hx
    have hn : max 0 (-x) = 0 := max_eq_left (by linarith)
    rw [hp, hn, Real.exp_zero, Real.exp_neg]
    field_simp [ne_of_gt (Real.exp_pos x)]
    ring
  · have hxneg : x < 0 := lt_of_not_ge hx
    have hp : max 0 x = 0 := max_eq_left (le_of_lt hxneg)
    have hn : max 0 (-x) = -x := max_eq_right (by linarith)
    rw [hp, hn, Real.exp_zero, Real.exp_neg]
    field_simp [ne_of_gt (Real.exp_pos x)]
    ring

lemma phi_exp_mul (z x : ℝ) (hz : 0 < z) :
    phi z (z * Real.exp x) = z * (Real.exp x - 1 - x) := by
  unfold phi
  have hdiv : z / (z * Real.exp x) = Real.exp (-x) := by
    rw [Real.exp_neg]
    field_simp [hz.ne', ne_of_gt (Real.exp_pos x)]
  rw [hdiv, Real.log_exp]
  ring

lemma max_zero_mul_of_pos {lam y : ℝ} (hlam : 0 < lam) :
    max 0 (lam * y) = lam * max 0 y := by
  rcases le_total 0 y with hy | hy
  · rw [max_eq_right (mul_nonneg hlam.le hy), max_eq_right hy]
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hlam.le hy), max_eq_left hy, mul_zero]

lemma phi_exp_symm_le (τ : Equiv.Perm (Fin N)) (k j' : Fin N)
    (f : Equiv.Perm (Fin N) → ℝ)
    (c : ℝ) (hc : 0 < c)
    (hjump : ∀ (σ : Equiv.Perm (Fin N)) (i j : Fin N),
      f σ - f (σ * Equiv.swap i j) ≤ c)
    (w : Equiv.Perm (Fin N) → Fin N → ℝ)
    (hw_jump : ∀ (σ : Equiv.Perm (Fin N)) (i j : Fin N),
      max 0 (f σ - f (σ * Equiv.swap i j)) ≤ w σ i + w σ j)
    (lam : ℝ) (hlam : 0 < lam) :
    (∑ σ : Equiv.Perm (Fin N),
        phi (Real.exp (-lam * f σ))
          (Real.exp (-lam * f (σ * Equiv.swap (τ k) (τ j'))))) ≤
      lam * (Real.exp (lam * c) - 1) *
        ∑ σ : Equiv.Perm (Fin N),
          Real.exp (-lam * f σ) * (w σ (τ k) + w σ (τ j')) := by
  classical
  let X := Equiv.Perm (Fin N)
  let s : X := Equiv.swap (τ k) (τ j')
  let z : X → ℝ := fun σ => Real.exp (-lam * f σ)
  let Δ : X → ℝ := fun σ => f σ - f (σ * s)
  let Δp : X → ℝ := fun σ => max 0 (Δ σ)
  let T : X → ℝ := fun σ => z σ * (lam * Δ σ * (Real.exp (lam * Δ σ) - 1))
  let Tp : X → ℝ := fun σ => z σ * (lam * Δp σ * (Real.exp (lam * Δp σ) - 1))
  have hss : ∀ σ : X, σ * s * s = σ := fun σ => Equiv.mul_swap_mul_self (τ k) (τ j') σ
  have hΔs : ∀ σ : X, Δ (σ * s) = - Δ σ := by
    intro σ
    dsimp only [Δ]
    rw [hss σ]
    ring
  have hzs : ∀ σ : X, z (σ * s) = z σ * Real.exp (lam * Δ σ) := by
    intro σ
    dsimp only [z, Δ]
    rw [← Real.exp_add]
    congr 1
    ring
  have hphi1 : ∀ σ : X, phi (z σ) (z (σ * s)) =
      z σ * (Real.exp (lam * Δ σ) - 1 - lam * Δ σ) := by
    intro σ
    have h := phi_exp_mul (z σ) (lam * Δ σ) (Real.exp_pos _)
    rw [← hzs σ] at h
    exact h
  have hphi2 : ∀ σ : X, phi (z (σ * s)) (z σ) =
      z (σ * s) * (Real.exp (-(lam * Δ σ)) - 1 - (-(lam * Δ σ))) := by
    intro σ
    have h := phi_exp_mul (z (σ * s)) (lam * (-(Δ σ))) (Real.exp_pos _)
    have hz2 : z (σ * s) * Real.exp (lam * (-(Δ σ))) = z σ := by
      rw [show lam * (-(Δ σ)) = -(lam * Δ σ) by ring, Real.exp_neg]
      rw [hzs σ]
      field_simp [(Real.exp_pos (lam * Δ σ)).ne']
    rw [hz2] at h
    rw [show lam * (-(Δ σ)) = -(lam * Δ σ) by ring] at h
    exact h
  have hpoint1 : ∀ σ : X,
      phi (z σ) (z (σ * s)) + phi (z (σ * s)) (z σ) = T σ := by
    intro σ
    rw [hphi1 σ]
    rw [show phi (z (σ * s)) (z σ) =
        z σ * (Real.exp (lam * Δ σ) * (Real.exp (-(lam * Δ σ)) - 1 - (-(lam * Δ σ)))) from by
      rw [hphi2 σ, hzs σ]; ring]
    have hE : Real.exp (lam * Δ σ) * Real.exp (-(lam * Δ σ)) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    rw [show z σ * (Real.exp (lam * Δ σ) * (Real.exp (-(lam * Δ σ)) - 1 - (-(lam * Δ σ)))) =
        z σ * (Real.exp (lam * Δ σ) * Real.exp (-(lam * Δ σ)) - Real.exp (lam * Δ σ)
          - Real.exp (lam * Δ σ) * (-(lam * Δ σ))) by ring]
    rw [hE]
    dsimp only [T]
    ring
  have hsymm : (∑ σ : X, phi (z (σ * s)) (z σ)) =
      ∑ σ : X, phi (z σ) (z (σ * s)) := by
    have h := Equiv.sum_comp (Equiv.mulRight s) (fun ρ : X => phi (z ρ) (z (ρ * s)))
    simpa [hss] using h
  have hdouble : 2 * (∑ σ : X, phi (z σ) (z (σ * s))) = ∑ σ : X, T σ := by
    calc 2 * (∑ σ : X, phi (z σ) (z (σ * s)))
        = (∑ σ : X, phi (z σ) (z (σ * s))) +
            (∑ σ : X, phi (z σ) (z (σ * s))) := by ring
      _ = (∑ σ : X, phi (z σ) (z (σ * s))) +
            (∑ σ : X, phi (z (σ * s)) (z σ)) := by rw [← hsymm]
      _ = ∑ σ : X, (phi (z σ) (z (σ * s)) + phi (z (σ * s)) (z σ)) := by
            rw [Finset.sum_add_distrib]
      _ = ∑ σ : X, T σ := by
            apply Finset.sum_congr rfl
            intro σ _
            exact hpoint1 σ
  have hTp_eq : ∀ σ : X, Tp σ =
      z σ * (max 0 (lam * Δ σ) * (Real.exp (max 0 (lam * Δ σ)) - 1)) := by
    intro σ
    dsimp only [Tp, Δp]
    rw [← max_zero_mul_of_pos hlam]
  have hTp_eq' : ∀ σ : X, Tp (σ * s) =
      z (σ * s) * (max 0 (lam * (-Δ σ)) * (Real.exp (max 0 (lam * (-Δ σ))) - 1)) := by
    intro σ
    dsimp only [Tp, Δp]
    rw [hΔs σ, ← max_zero_mul_of_pos hlam]
  have hTs : ∀ σ : X, T (σ * s) =
      z (σ * s) * (lam * (-Δ σ) * (Real.exp (lam * (-Δ σ)) - 1)) := by
    intro σ
    dsimp only [T]
    rw [hΔs σ]
  have hpair : ∀ σ : X, T σ + T (σ * s) = 2 * (Tp σ + Tp (σ * s)) := by
    intro σ
    rw [hTp_eq σ, hTp_eq' σ, hTs σ, hzs σ]
    dsimp only [T]
    have h1 : lam * (-Δ σ) = -(lam * Δ σ) := by ring
    rw [h1]
    exact pair_exp_identity (z σ) (lam * Δ σ)
  have hTpsum : ∑ σ : X, T σ = 2 * ∑ σ : X, Tp σ := by
    have h1 : ∑ σ : X, (T σ + T (σ * s)) =
        2 * ∑ σ : X, (Tp σ + Tp (σ * s)) := by
      rw [Finset.sum_congr rfl (fun σ _ => hpair σ), Finset.mul_sum]
    have hTcomp : ∑ σ : X, T (σ * s) = ∑ σ : X, T σ := by
      have h := Equiv.sum_comp (Equiv.mulRight s) T
      simpa [hss] using h
    have hTpcomp : ∑ σ : X, Tp (σ * s) = ∑ σ : X, Tp σ := by
      have h := Equiv.sum_comp (Equiv.mulRight s) Tp
      simpa [hss] using h
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hTcomp, hTpcomp] at h1
    linarith
  have hsum_eq : ∑ σ : X, phi (z σ) (z (σ * s)) = ∑ σ : X, Tp σ := by
    linarith
  have hTp_le : ∀ σ : X, Tp σ ≤ lam * (Real.exp (lam * c) - 1) *
      (z σ * (w σ (τ k) + w σ (τ j'))) := by
    intro σ
    have hΔp_nonneg : 0 ≤ Δp σ := le_max_left _ _
    have hΔp_le_c : Δp σ ≤ c := by
      have hΔ := hjump σ (τ k) (τ j')
      calc Δp σ = max 0 (Δ σ) := rfl
        _ ≤ max 0 c := max_le_max le_rfl hΔ
        _ = c := max_eq_right hc.le
    have hΔp_le_w : Δp σ ≤ w σ (τ k) + w σ (τ j') := hw_jump σ (τ k) (τ j')
    have hExp_le : Real.exp (lam * Δp σ) ≤ Real.exp (lam * c) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hΔp_le_c hlam.le
    have hExp_nonneg : 0 ≤ Real.exp (lam * c) - 1 := by
      have h1 : 1 ≤ Real.exp (lam * c) :=
        Real.one_le_exp (mul_nonneg hlam.le hc.le)
      linarith
    have hcore : lam * Δp σ * (Real.exp (lam * Δp σ) - 1) ≤
        lam * (Real.exp (lam * c) - 1) * Δp σ := by
      have h1 : Real.exp (lam * Δp σ) - 1 ≤ Real.exp (lam * c) - 1 := by linarith
      have hlamΔp : 0 ≤ lam * Δp σ := mul_nonneg hlam.le hΔp_nonneg
      have h2 : lam * Δp σ * (Real.exp (lam * Δp σ) - 1) ≤
          lam * Δp σ * (Real.exp (lam * c) - 1) :=
        mul_le_mul_of_nonneg_left h1 hlamΔp
      calc lam * Δp σ * (Real.exp (lam * Δp σ) - 1)
          ≤ lam * Δp σ * (Real.exp (lam * c) - 1) := h2
        _ = lam * (Real.exp (lam * c) - 1) * Δp σ := by ring
    have hnonnegcoef : 0 ≤ lam * (Real.exp (lam * c) - 1) :=
      mul_nonneg hlam.le hExp_nonneg
    have hcore2 : lam * Δp σ * (Real.exp (lam * Δp σ) - 1) ≤
        lam * (Real.exp (lam * c) - 1) * (w σ (τ k) + w σ (τ j')) := by
      calc lam * Δp σ * (Real.exp (lam * Δp σ) - 1)
          ≤ lam * (Real.exp (lam * c) - 1) * Δp σ := hcore
        _ ≤ lam * (Real.exp (lam * c) - 1) * (w σ (τ k) + w σ (τ j')) :=
            mul_le_mul_of_nonneg_left hΔp_le_w hnonnegcoef
    dsimp only [Tp]
    calc z σ * (lam * Δp σ * (Real.exp (lam * Δp σ) - 1))
        ≤ z σ * (lam * (Real.exp (lam * c) - 1) * (w σ (τ k) + w σ (τ j'))) :=
          mul_le_mul_of_nonneg_left hcore2 (Real.exp_pos _).le
      _ = lam * (Real.exp (lam * c) - 1) *
          (z σ * (w σ (τ k) + w σ (τ j'))) := by ring
  rw [hsum_eq]
  calc ∑ σ : X, Tp σ
      ≤ ∑ σ : X, lam * (Real.exp (lam * c) - 1) *
          (z σ * (w σ (τ k) + w σ (τ j'))) :=
        Finset.sum_le_sum (fun σ _ => hTp_le σ)
    _ = lam * (Real.exp (lam * c) - 1) *
          ∑ σ : X, z σ * (w σ (τ k) + w σ (τ j')) := by
        rw [Finset.mul_sum]

section Averaging

variable {N : ℕ}

/-- The coefficient of `w σ t` after summing over reveal orders. -/
def coeffC (j : Fin N) : ℝ :=
  ((N - 1 - (j : ℕ) : ℕ) : ℝ) / ((N - (j : ℕ) : ℕ) : ℝ)
    + ∑ k : Fin N, if k < j then 1 / ((N - (k : ℕ) : ℕ) : ℝ) else 0

lemma denom_pos (k : Fin N) : (0 : ℝ) < ((N - (k : ℕ) : ℕ) : ℝ) := by
  have : 0 < N - (k : ℕ) := by have := k.2; omega
  exact Nat.cast_pos.mpr this

lemma sum_permFiber_coeff (τ : Equiv.Perm (Fin N)) (w : Fin N → ℝ) :
    (∑ k : Fin N, (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
      ∑ j' ∈ Finset.Ioi k, (w (τ k) + w (τ j'))) =
    ∑ t : Fin N, coeffC (τ.symm t) * w t := by
  classical
  set m : Fin N → ℝ := fun k => ((N - (k : ℕ) : ℕ) : ℝ)
  have hmpos : ∀ k : Fin N, 0 < m k := fun k => denom_pos k
  -- split into two terms
  have hsplit : (∑ k : Fin N, (1 / m k) *
        ∑ j' ∈ Finset.Ioi k, (w (τ k) + w (τ j'))) =
      (∑ k : Fin N, (1 / m k) * ∑ j' ∈ Finset.Ioi k, w (τ k)) +
        ∑ k : Fin N, (1 / m k) * ∑ j' ∈ Finset.Ioi k, w (τ j') := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_add_distrib, mul_add]
  -- term A
  have hA : (∑ k : Fin N, (1 / m k) * ∑ j' ∈ Finset.Ioi k, w (τ k)) =
      ∑ k : Fin N, ((N - 1 - (k : ℕ) : ℕ) : ℝ) / m k * w (τ k) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Ioi k).card : ℝ) = ((N - 1 - (k : ℕ) : ℕ) : ℝ) := by
      rw [Fin.card_Ioi]
    rw [hcard]
    ring
  -- term B
  have hB : (∑ k : Fin N, (1 / m k) * ∑ j' ∈ Finset.Ioi k, w (τ j')) =
      ∑ j' : Fin N,
        (∑ k : Fin N, if k < j' then 1 / m k else 0) * w (τ j') := by
    have hfilter : ∀ k : Fin N,
        (∑ j' ∈ Finset.Ioi k, w (τ j')) =
          ∑ j' : Fin N, if k < j' then w (τ j') else 0 := by
      intro k
      have hset : Finset.Ioi k = Finset.univ.filter (fun j' : Fin N => k < j') := by
        ext j'
        simp
      rw [hset, Finset.sum_filter]
    simp_rw [hfilter, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j' _
    calc ∑ k : Fin N, (1 / m k) * (if k < j' then w (τ j') else 0)
        = ∑ k : Fin N, (if k < j' then 1 / m k else 0) * w (τ j') := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases hkj : k < j' <;> simp [hkj]
      _ = (∑ k : Fin N, if k < j' then 1 / m k else 0) * w (τ j') := by
          rw [Finset.sum_mul]
  rw [hsplit, hA, hB]
  -- reindex by τ
  have hreindex : ∀ g : Fin N → ℝ,
      (∑ k : Fin N, g k * w (τ k)) = ∑ t : Fin N, g (τ.symm t) * w t := by
    intro g
    have h := Equiv.sum_comp τ (fun t : Fin N => g (τ.symm t) * w t)
    simpa using h
  rw [hreindex (fun k => ((N - 1 - (k : ℕ) : ℕ) : ℝ) / m k),
    hreindex (fun k => ∑ k' : Fin N, if k' < k then 1 / m k' else 0)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [coeffC, m]
  ring

lemma sum_coeffC_le :
    ∑ j : Fin N, coeffC j ≤ 2 * (N : ℝ) := by
  classical
  set m : Fin N → ℝ := fun k => ((N - (k : ℕ) : ℕ) : ℝ)
  have hsplit : ∑ j : Fin N, coeffC j =
      (∑ j : Fin N, ((N - 1 - (j : ℕ) : ℕ) : ℝ) / m j) +
        ∑ j : Fin N, ∑ k : Fin N, if k < j then 1 / m k else 0 := by
    unfold coeffC
    simp only [m]
    rw [Finset.sum_add_distrib]
  have hsecond : (∑ j : Fin N, ∑ k : Fin N, if k < j then 1 / m k else 0) =
      ∑ k : Fin N, ((N - 1 - (k : ℕ) : ℕ) : ℝ) / m k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    have hinner : (∑ j : Fin N, if k < j then 1 / m k else 0) =
        ((N - 1 - (k : ℕ) : ℕ) : ℝ) / m k := by
      have hset : Finset.Ioi k = Finset.univ.filter (fun j : Fin N => k < j) := by
        ext j
        simp
      calc (∑ j : Fin N, if k < j then 1 / m k else 0)
          = ∑ j ∈ Finset.univ.filter (fun j : Fin N => k < j), 1 / m k := by
              rw [Finset.sum_filter]
        _ = ∑ j ∈ Finset.Ioi k, 1 / m k := by rw [← hset]
        _ = ((Finset.Ioi k).card : ℝ) * (1 / m k) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((N - 1 - (k : ℕ) : ℕ) : ℝ) / m k := by
              have hcard : ((Finset.Ioi k).card : ℝ) = ((N - 1 - (k : ℕ) : ℕ) : ℝ) := by
                rw [Fin.card_Ioi]
              rw [hcard]
              ring
    exact hinner
  have hS_le : (∑ j : Fin N, ((N - 1 - (j : ℕ) : ℕ) : ℝ) / m j) ≤ (N : ℝ) := by
    calc (∑ j : Fin N, ((N - 1 - (j : ℕ) : ℕ) : ℝ) / m j)
        ≤ ∑ j : Fin N, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          have hmj : 0 < m j := by
            dsimp only [m]
            exact denom_pos j
          rw [div_le_one hmj]
          dsimp only [m]
          exact_mod_cast (show N - 1 - (j : ℕ) ≤ N - (j : ℕ) by omega)
      _ = (N : ℝ) := by simp
  rw [hsplit, hsecond]
  linarith

lemma sum_perm_symm_apply (t : Fin N) (G : Fin N → ℝ) :
    (∑ τ : Equiv.Perm (Fin N), G (τ.symm t)) =
      ((Fintype.card (Equiv.Perm (Fin N)) : ℝ) / (N : ℝ)) * ∑ j : Fin N, G j := by
  classical
  let X := Equiv.Perm (Fin N)
  let fib : Fin N → Finset X := fun j => Finset.univ.filter (fun τ : X => τ.symm t = j)
  have hfib_iff : ∀ (j : Fin N) (τ : X), τ ∈ fib j ↔ τ j = t := by
    intro j τ
    dsimp only [fib]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h1 : τ j = τ (τ.symm t) := by rw [h]
      rwa [Equiv.apply_symm_apply] at h1
    · intro h
      have h1 : τ.symm t = τ.symm (τ j) := by rw [h]
      rwa [Equiv.symm_apply_apply] at h1
  have hcard_eq : ∀ j : Fin N, (fib j).card = (fib t).card := by
    intro j
    apply Finset.card_bij (fun τ _ => τ * Equiv.swap j t)
    · intro τ hτ
      have hτ' : τ j = t := (hfib_iff j τ).mp hτ
      rw [hfib_iff]
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hτ']
    · intro τ1 _ τ2 _ h
      exact mul_right_cancel h
    · intro τ hτ
      have hτ' : τ t = t := (hfib_iff t τ).mp hτ
      refine ⟨τ * Equiv.swap j t, ?_, ?_⟩
      · rw [hfib_iff]
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hτ']
      · rw [Equiv.mul_swap_mul_self j t τ]
  have hpart : (∑ τ : X, G (τ.symm t)) =
      ∑ j : Fin N, ((fib j).card : ℝ) * G j := by
    have h := Finset.sum_fiberwise (Finset.univ : Finset X)
      (fun τ : X => τ.symm t) (fun τ : X => G (τ.symm t))
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    have hconst : ∀ τ ∈ fib j, G (τ.symm t) = G j := by
      intro τ hτ
      have hτ' : τ.symm t = j := by
        dsimp only [fib] at hτ
        exact (Finset.mem_filter.mp hτ).2
      rw [hτ']
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcardnat : Fintype.card X = N * (fib t).card := by
    have H : Set.MapsTo (fun τ : X => τ.symm t)
        (↑(Finset.univ : Finset X)) (↑(Finset.univ : Finset (Fin N))) := by
      intro τ _
      simp
    have hc := Finset.card_eq_sum_card_fiberwise H
    rw [Finset.card_univ] at hc
    have hsum : ∑ b ∈ (Finset.univ : Finset (Fin N)),
        (Finset.univ.filter (fun a : X => a.symm t = b)).card =
        N * (fib t).card := by
      have hcardfun : ∀ b : Fin N,
          (Finset.univ.filter (fun a : X => a.symm t = b)).card = (fib t).card := by
        intro b
        simpa [fib] using hcard_eq b
      rw [Finset.sum_congr rfl (fun b _ => hcardfun b)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rfl
    rw [hsum] at hc
    exact hc
  have hcardR : ((Fintype.card X : ℕ) : ℝ) = (N : ℝ) * ((fib t).card : ℝ) := by
    exact_mod_cast hcardnat
  have hNpos : 0 < N := by have := t.2; omega
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hNpos)
  rw [hpart]
  have hfiball : ∀ j : Fin N, ((fib j).card : ℝ) = (Fintype.card X : ℝ) / (N : ℝ) := by
    intro j
    rw [hcard_eq j, hcardR]
    field_simp [hNne]
  simp_rw [hfiball]
  rw [← Finset.mul_sum]

lemma average_F_eq (hNpos : 0 < N)
    (z : Equiv.Perm (Fin N) → ℝ) (w : Equiv.Perm (Fin N) → Fin N → ℝ) :
    (1 / (Fintype.card (Equiv.Perm (Fin N)) : ℝ)) *
      (∑ τ : Equiv.Perm (Fin N), ∑ k : Fin N,
        (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
          ∑ j' ∈ Finset.Ioi k, ∑ σ : Equiv.Perm (Fin N),
            z σ * (w σ (τ k) + w σ (τ j'))) =
      (1 / (N : ℝ)) * (∑ j : Fin N, coeffC j) *
        ∑ σ : Equiv.Perm (Fin N), z σ * (∑ t : Fin N, w σ t) := by
  classical
  let X := Equiv.Perm (Fin N)
  -- step 1: for each τ, swap k and σ sums
  have hstep1 : ∀ τ : X,
      (∑ k : Fin N, (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
          ∑ j' ∈ Finset.Ioi k, ∑ σ : X, z σ * (w σ (τ k) + w σ (τ j'))) =
      ∑ σ : X, z σ * (∑ k : Fin N, (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
          ∑ j' ∈ Finset.Ioi k, (w σ (τ k) + w σ (τ j'))) := by
    intro τ
    calc (∑ k : Fin N, (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
          ∑ j' ∈ Finset.Ioi k, ∑ σ : X, z σ * (w σ (τ k) + w σ (τ j')))
        = ∑ k : Fin N, ∑ j' ∈ Finset.Ioi k, ∑ σ : X,
            (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
              (z σ * (w σ (τ k) + w σ (τ j'))) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j' _
          rw [Finset.mul_sum]
      _ = ∑ k : Fin N, ∑ σ : X, ∑ j' ∈ Finset.Ioi k,
            (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
              (z σ * (w σ (τ k) + w σ (τ j'))) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_comm]
      _ = ∑ σ : X, ∑ k : Fin N, ∑ j' ∈ Finset.Ioi k,
            (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
              (z σ * (w σ (τ k) + w σ (τ j'))) := by
          rw [Finset.sum_comm]
      _ = ∑ σ : X, z σ * (∑ k : Fin N, (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
          ∑ j' ∈ Finset.Ioi k, (w σ (τ k) + w σ (τ j'))) := by
          apply Finset.sum_congr rfl
          intro σ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j' _
          ring
  have hstep2 : (∑ τ : X, ∑ σ : X, z σ *
        (∑ k : Fin N, (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
          ∑ j' ∈ Finset.Ioi k, (w σ (τ k) + w σ (τ j')))) =
      ∑ σ : X, z σ * (∑ τ : X, ∑ t : Fin N,
        coeffC (τ.symm t) * w σ t) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    congr 1
    exact sum_permFiber_coeff τ (fun t => w σ t)
  have hstep3 : ∀ σ : X,
      (∑ τ : X, ∑ t : Fin N, coeffC (τ.symm t) * w σ t) =
      ∑ t : Fin N, w σ t *
        (((Fintype.card X : ℝ) / (N : ℝ)) * ∑ j : Fin N, coeffC j) := by
    intro σ
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.sum_mul]
    rw [sum_perm_symm_apply t (fun j => coeffC j)]
    ring
  have hstep4 : (∑ σ : X, z σ * (∑ τ : X, ∑ t : Fin N,
        coeffC (τ.symm t) * w σ t)) =
      (∑ σ : X, z σ * (∑ t : Fin N, w σ t)) *
        (((Fintype.card X : ℝ) / (N : ℝ)) * ∑ j : Fin N, coeffC j) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [hstep3 σ, ← Finset.sum_mul]
    ring
  rw [Finset.sum_congr rfl (fun τ _ => hstep1 τ), hstep2, hstep4]
  have hcardne : (Fintype.card X : ℝ) ≠ 0 := by
    have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨1⟩
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hNpos)
  field_simp [hcardne, hNne]
  ring

end Averaging

section MLSI

variable {N : ℕ}

lemma mlsi_ineq (hN : 2 ≤ N)
    (f : Equiv.Perm (Fin N) → ℝ)
    (a c : ℝ) (hc : 0 < c)
    (hjump : ∀ (σ : Equiv.Perm (Fin N)) (i j : Fin N),
      f σ - f (σ * Equiv.swap i j) ≤ c)
    (w : Equiv.Perm (Fin N) → Fin N → ℝ)
    (hw_nonneg : ∀ (σ : Equiv.Perm (Fin N)) (t : Fin N), 0 ≤ w σ t)
    (hw_sum : ∀ σ : Equiv.Perm (Fin N), (∑ t : Fin N, w σ t) ≤ a * f σ)
    (hw_jump : ∀ (σ : Equiv.Perm (Fin N)) (i j : Fin N),
      max 0 (f σ - f (σ * Equiv.swap i j)) ≤ w σ i + w σ j)
    (lam : ℝ) (hlam : 0 < lam) :
    (∑ σ : Equiv.Perm (Fin N),
        Real.exp (-lam * f σ) * Real.log (Real.exp (-lam * f σ))) -
      (∑ σ : Equiv.Perm (Fin N), Real.exp (-lam * f σ)) *
        Real.log ((∑ σ : Equiv.Perm (Fin N), Real.exp (-lam * f σ)) /
          (Fintype.card (Equiv.Perm (Fin N)) : ℝ))
      ≤ 2 * a * lam * (Real.exp (lam * c) - 1) *
        ∑ σ : Equiv.Perm (Fin N), f σ * Real.exp (-lam * f σ) := by
  classical
  let X := Equiv.Perm (Fin N)
  let z : X → ℝ := fun σ => Real.exp (-lam * f σ)
  let C : ℝ := lam * (Real.exp (lam * c) - 1)
  let Ent : ℝ := (∑ σ : X, z σ * Real.log (z σ)) -
    (∑ σ : X, z σ) * Real.log ((∑ σ : X, z σ) / (Fintype.card X : ℝ))
  let F : X → ℝ := fun τ =>
    ∑ k : Fin N, (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
      ∑ j' ∈ Finset.Ioi k, ∑ σ : X, z σ * (w σ (τ k) + w σ (τ j'))
  have hzpos : ∀ σ : X, 0 < z σ := fun σ => Real.exp_pos _
  have hfixed : ∀ τ : X, Ent ≤ C * F τ := by
    intro τ
    let g : ℕ → ℝ := fun n => ∑ σ : X,
      condAvg τ (n + 1) z σ *
        (Real.log (condAvg τ (n + 1) z σ) - Real.log (condAvg τ n z σ))
    have hchainFin : (∑ k : Fin N, g (k : ℕ)) = Ent := by
      have h := entropy_chain_rule τ z
      have h' : (∑ n ∈ Finset.range N, g n) = Ent := by
        simpa [g, Ent] using h
      rw [Fin.sum_univ_eq_sum_range g N]
      exact h'
    have hstep : ∀ k : Fin N, g (k : ℕ) ≤
        C * ((1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
          ∑ j' ∈ Finset.Ioi k, ∑ σ : X,
            z σ * (w σ (τ k) + w σ (τ j'))) := by
      intro k
      have hlev := level_step_ineq τ k z hzpos
      have hsymm : (∑ j' ∈ Finset.Ioi k, ∑ σ : X,
          phi (z σ) (z (σ * Equiv.swap (τ k) (τ j')))) ≤
          ∑ j' ∈ Finset.Ioi k, lam * (Real.exp (lam * c) - 1) *
            ∑ σ : X, z σ * (w σ (τ k) + w σ (τ j')) := by
        apply Finset.sum_le_sum
        intro j' _
        exact phi_exp_symm_le τ k j' f c hc hjump w hw_jump lam hlam
      have hmnonneg : 0 ≤ 1 / ((N - (k : ℕ) : ℕ) : ℝ) :=
        div_nonneg zero_le_one (denom_pos k).le
      calc g (k : ℕ)
          = ∑ σ : X, condAvg τ ((k : ℕ) + 1) z σ *
              (Real.log (condAvg τ ((k : ℕ) + 1) z σ) -
                Real.log (condAvg τ (k : ℕ) z σ)) := rfl
        _ ≤ (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
            ∑ j' ∈ Finset.Ioi k, ∑ σ : X,
              phi (z σ) (z (σ * Equiv.swap (τ k) (τ j'))) := hlev
        _ ≤ (1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
            ∑ j' ∈ Finset.Ioi k, lam * (Real.exp (lam * c) - 1) *
              ∑ σ : X, z σ * (w σ (τ k) + w σ (τ j')) :=
            mul_le_mul_of_nonneg_left hsymm hmnonneg
        _ = C * ((1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
            ∑ j' ∈ Finset.Ioi k, ∑ σ : X,
              z σ * (w σ (τ k) + w σ (τ j'))) := by
            dsimp only [C]
            rw [← Finset.mul_sum]
            ring
    calc Ent = ∑ k : Fin N, g (k : ℕ) := hchainFin.symm
      _ ≤ ∑ k : Fin N, C * ((1 / ((N - (k : ℕ) : ℕ) : ℝ)) *
            ∑ j' ∈ Finset.Ioi k, ∑ σ : X,
              z σ * (w σ (τ k) + w σ (τ j'))) :=
          Finset.sum_le_sum (fun k _ => hstep k)
      _ = C * F τ := by
          rw [← Finset.mul_sum]
  have hfixed_sum : (Fintype.card X : ℝ) * Ent ≤ C * ∑ τ : X, F τ := by
    calc (Fintype.card X : ℝ) * Ent
        = ∑ τ : X, Ent := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ ∑ τ : X, C * F τ := Finset.sum_le_sum (fun τ _ => hfixed τ)
      _ = C * ∑ τ : X, F τ := by rw [← Finset.mul_sum]
  have hcardpos : 0 < (Fintype.card X : ℝ) := by
    have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨1⟩
    exact Nat.cast_pos.mpr hpos
  have hdiv : Ent ≤ C * ((∑ τ : X, F τ) / (Fintype.card X : ℝ)) := by
    have h := div_le_div_of_nonneg_right hfixed_sum hcardpos.le
    rwa [mul_div_cancel_left₀ _ hcardpos.ne', mul_div_assoc] at h
  have hNpos : 0 < N := by omega
  have havg_eq : (∑ τ : X, F τ) / (Fintype.card X : ℝ) =
      (1 / (N : ℝ)) * (∑ j : Fin N, coeffC j) *
        ∑ σ : X, z σ * (∑ t : Fin N, w σ t) := by
    have h := average_F_eq hNpos z w
    rw [div_eq_inv_mul]
    simpa [F] using h
  have hCavg_le : (1 / (N : ℝ)) * (∑ j : Fin N, coeffC j) ≤ 2 := by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hNpos)
    calc (1 / (N : ℝ)) * (∑ j : Fin N, coeffC j)
        ≤ (1 / (N : ℝ)) * (2 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left sum_coeffC_le (by positivity)
      _ = 2 := by field_simp [hNne]
  let S : ℝ := ∑ σ : X, z σ * (∑ t : Fin N, w σ t)
  have hS_nonneg : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro σ _
    apply mul_nonneg (Real.exp_pos _).le
    exact Finset.sum_nonneg (fun t _ => hw_nonneg σ t)
  have hS_le : S ≤ a * ∑ σ : X, z σ * f σ := by
    calc S = ∑ σ : X, z σ * (∑ t : Fin N, w σ t) := rfl
      _ ≤ ∑ σ : X, z σ * (a * f σ) := by
          apply Finset.sum_le_sum
          intro σ _
          exact mul_le_mul_of_nonneg_left (hw_sum σ) (Real.exp_pos _).le
      _ = a * ∑ σ : X, z σ * f σ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro σ _
          ring
  have hEnt_eq : Ent =
      (∑ σ : X, z σ * Real.log (z σ)) -
        (∑ σ : X, z σ) * Real.log
          ((∑ σ : X, z σ) / (Fintype.card X : ℝ)) := rfl
  have hFinal_step : Ent ≤ C * ((1 / (N : ℝ)) * (∑ j : Fin N, coeffC j) * S) := by
    calc Ent ≤ C * ((∑ τ : X, F τ) / (Fintype.card X : ℝ)) := hdiv
      _ = C * ((1 / (N : ℝ)) * (∑ j : Fin N, coeffC j) * S) := by
          rw [havg_eq]
  have hCnonneg : 0 ≤ C := by
    dsimp only [C]
    apply mul_nonneg hlam.le
    have h1 : 1 ≤ Real.exp (lam * c) := Real.one_le_exp (mul_nonneg hlam.le hc.le)
    linarith
  have hbound : (1 / (N : ℝ)) * (∑ j : Fin N, coeffC j) * S ≤
      2 * (a * ∑ σ : X, z σ * f σ) := by
    have h1 : (1 / (N : ℝ)) * (∑ j : Fin N, coeffC j) * S ≤ 2 * S :=
      mul_le_mul_of_nonneg_right hCavg_le hS_nonneg
    have h2 : 2 * S ≤ 2 * (a * ∑ σ : X, z σ * f σ) :=
      mul_le_mul_of_nonneg_left hS_le (by norm_num)
    linarith
  have hfinal_le : C * ((1 / (N : ℝ)) * (∑ j : Fin N, coeffC j) * S) ≤
      C * (2 * (a * ∑ σ : X, z σ * f σ)) :=
    mul_le_mul_of_nonneg_left hbound hCnonneg
  have hgoal : Ent ≤ 2 * a * lam * (Real.exp (lam * c) - 1) *
      ∑ σ : X, f σ * z σ := by
    have hsum : (∑ σ : X, f σ * z σ) = ∑ σ : X, z σ * f σ := by
      apply Finset.sum_congr rfl
      intro σ _
      ring
    rw [hsum]
    calc Ent ≤ C * ((1 / (N : ℝ)) * (∑ j : Fin N, coeffC j) * S) := hFinal_step
      _ ≤ C * (2 * (a * ∑ σ : X, z σ * f σ)) := hfinal_le
      _ = 2 * a * lam * (Real.exp (lam * c) - 1) *
            ∑ σ : X, z σ * f σ := by
          dsimp only [C]
          ring
  simpa [z, Ent] using hgoal

end MLSI

section MGFAnalysis

variable {N : ℕ}

/-- Unnormalized moment generating function sum `∑ σ, exp(-t f σ)`. -/
def mgfSum (f : Equiv.Perm (Fin N) → ℝ) (t : ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin N), Real.exp (-t * f σ)

/-- Weighted sum `∑ σ, f σ * exp(-t f σ)`. -/
def mgfWeighted (f : Equiv.Perm (Fin N) → ℝ) (t : ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin N), f σ * Real.exp (-t * f σ)

/-- Normalized MGF `S(t)/|S_N|`. -/
def mgfNorm (f : Equiv.Perm (Fin N) → ℝ) (t : ℝ) : ℝ :=
  mgfSum f t / (Fintype.card (Equiv.Perm (Fin N)) : ℝ)

/-- `G(t) = -log MGF(t)`. -/
def mgfG (f : Equiv.Perm (Fin N) → ℝ) (t : ℝ) : ℝ :=
  -Real.log (mgfNorm f t)

/-- Derivative of `G`. -/
def mgfGderiv (f : Equiv.Perm (Fin N) → ℝ) (t : ℝ) : ℝ :=
  mgfWeighted f t / mgfSum f t

private lemma card_perm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
  have hpos : 0 < Fintype.card (Equiv.Perm (Fin N)) :=
    Fintype.card_pos_iff.mpr ⟨1⟩
  exact Nat.cast_pos.mpr hpos

lemma card_perm_ne : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 :=
  card_perm_pos.ne'

lemma mgfSum_pos (f : Equiv.Perm (Fin N) → ℝ) (t : ℝ) : 0 < mgfSum f t := by
  classical
  unfold mgfSum
  haveI : Nonempty (Equiv.Perm (Fin N)) := ⟨1⟩
  exact Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty

lemma mgfNorm_pos (f : Equiv.Perm (Fin N) → ℝ) (t : ℝ) : 0 < mgfNorm f t :=
  div_pos (mgfSum_pos f t) card_perm_pos

lemma hasDerivAt_mgfSum (f : Equiv.Perm (Fin N) → ℝ) (t : ℝ) :
    HasDerivAt (mgfSum f) (-(mgfWeighted f t)) t := by
  classical
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      HasDerivAt (fun s : ℝ => Real.exp (-s * f σ))
        ((-f σ) * Real.exp (-t * f σ)) t := by
    intro σ
    have hlin : HasDerivAt (fun s : ℝ => -s * f σ) (-f σ) t := by
      have h := (hasDerivAt_id t).neg.mul_const (f σ)
      convert h using 1
      all_goals first | rfl | ring
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s * f σ))
        ((-f σ) * Real.exp (-t * f σ)) t := by
      have h := (Real.hasDerivAt_exp (-t * f σ)).comp t hlin
      convert h using 1
      all_goals first | rfl | ring
    exact hexp
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun σ s => Real.exp (-s * f σ))
    (A' := fun σ => (-f σ) * Real.exp (-t * f σ))
    (fun σ _ => hterm σ)
  have hsum' : (∑ σ : Equiv.Perm (Fin N),
      (-f σ) * Real.exp (-t * f σ)) = -(mgfWeighted f t) := by
    unfold mgfWeighted
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  rw [hsum'] at hsum
  exact hsum

lemma hasDerivAt_mgfG (f : Equiv.Perm (Fin N) → ℝ) (t : ℝ) :
    HasDerivAt (mgfG f) (mgfGderiv f t) t := by
  have hS := hasDerivAt_mgfSum f t
  have hF : HasDerivAt (mgfNorm f)
      (-(mgfWeighted f t) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ)) t := by
    have h := hS.div_const (Fintype.card (Equiv.Perm (Fin N)) : ℝ)
    exact h
  have hlog := hF.log (ne_of_gt (mgfNorm_pos f t))
  have hneg := hlog.neg
  have hderiv : - (-(mgfWeighted f t) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) / mgfNorm f t) = mgfGderiv f t := by
    unfold mgfGderiv mgfNorm
    field_simp [card_perm_ne, ne_of_gt (mgfSum_pos f t)]
  rw [hderiv] at hneg
  exact hneg

lemma mgfG_zero (f : Equiv.Perm (Fin N) → ℝ) : mgfG f 0 = 0 := by
  unfold mgfG mgfNorm mgfSum
  have hG : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 := card_perm_ne
  have hsum : (∑ σ : Equiv.Perm (Fin N), Real.exp (-(0 : ℝ) * f σ)) =
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    simp [Real.exp_zero, Finset.sum_const, Finset.card_univ]
  rw [hsum]
  have h : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) = 1 := div_self hG
  rw [h, Real.log_one, neg_zero]

lemma mgfGderiv_zero (f : Equiv.Perm (Fin N) → ℝ) :
    mgfGderiv f 0 = (∑ σ : Equiv.Perm (Fin N), f σ) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
  unfold mgfGderiv mgfWeighted mgfSum
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  have hsum : (∑ σ : Equiv.Perm (Fin N), (1 : ℝ)) =
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    simp [Finset.card_univ]
  rw [hsum]

lemma exp_sub_one_le_mul_exp {u : ℝ} :
    Real.exp u - 1 ≤ u * Real.exp u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u)
    linarith
  have h2 : Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
  have h3 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add]
    simp
  nlinarith

lemma mgfODE (hN : 2 ≤ N) (f : Equiv.Perm (Fin N) → ℝ)
    (a c : ℝ) (hc : 0 < c)
    (hjump : ∀ (σ : Equiv.Perm (Fin N)) (i j : Fin N),
      f σ - f (σ * Equiv.swap i j) ≤ c)
    (w : Equiv.Perm (Fin N) → Fin N → ℝ)
    (hw_nonneg : ∀ (σ : Equiv.Perm (Fin N)) (t : Fin N), 0 ≤ w σ t)
    (hw_sum : ∀ σ : Equiv.Perm (Fin N), (∑ t : Fin N, w σ t) ≤ a * f σ)
    (hw_jump : ∀ (σ : Equiv.Perm (Fin N)) (i j : Fin N),
      max 0 (f σ - f (σ * Equiv.swap i j)) ≤ w σ i + w σ j)
    (t : ℝ) (ht : 0 < t) :
    mgfG f t ≤ t * (1 + 2 * a * (Real.exp (t * c) - 1)) * mgfGderiv f t := by
  have hmlsi := mlsi_ineq hN f a c hc hjump w hw_nonneg hw_sum hw_jump t ht
  have hsum_pos : 0 < mgfSum f t := mgfSum_pos f t
  have hsum_ne : mgfSum f t ≠ 0 := hsum_pos.ne'
  -- rewrite LHS of mlsi in terms of mgfG and mgfGderiv
  have hlog_ent : (∑ σ : Equiv.Perm (Fin N),
      Real.exp (-t * f σ) * Real.log (Real.exp (-t * f σ))) =
      -t * mgfWeighted f t := by
    unfold mgfWeighted
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Real.log_exp]
    ring
  have hw_eq : mgfWeighted f t = mgfSum f t * mgfGderiv f t := by
    unfold mgfGderiv
    field_simp [hsum_ne]
  have hlog_norm : Real.log (mgfNorm f t) = -mgfG f t := by
    unfold mgfG
    ring
  have hLHS_eq : (∑ σ : Equiv.Perm (Fin N),
        Real.exp (-t * f σ) * Real.log (Real.exp (-t * f σ))) -
      (∑ σ : Equiv.Perm (Fin N), Real.exp (-t * f σ)) *
        Real.log ((∑ σ : Equiv.Perm (Fin N), Real.exp (-t * f σ)) /
          (Fintype.card (Equiv.Perm (Fin N)) : ℝ))
      = mgfSum f t * (mgfG f t - t * mgfGderiv f t) := by
    have hnorm : mgfNorm f t =
        (∑ σ : Equiv.Perm (Fin N), Real.exp (-t * f σ)) /
          (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := rfl
    rw [← hnorm, hlog_norm, hlog_ent, hw_eq]
    unfold mgfSum
    ring
  have hR : (∑ σ : Equiv.Perm (Fin N), f σ * Real.exp (-t * f σ)) =
      mgfSum f t * mgfGderiv f t := hw_eq
  rw [hLHS_eq, hR] at hmlsi
  have hRHS_eq : 2 * a * t * (Real.exp (t * c) - 1) *
      (mgfSum f t * mgfGderiv f t) =
      mgfSum f t * (2 * a * t * (Real.exp (t * c) - 1) * mgfGderiv f t) := by
    ring
  rw [hRHS_eq] at hmlsi
  have hle : mgfG f t - t * mgfGderiv f t ≤
      2 * a * t * (Real.exp (t * c) - 1) * mgfGderiv f t :=
    le_of_mul_le_mul_left hmlsi hsum_pos
  have hgoal_eq : t * (1 + 2 * a * (Real.exp (t * c) - 1)) * mgfGderiv f t =
      t * mgfGderiv f t +
        2 * a * t * (Real.exp (t * c) - 1) * mgfGderiv f t := by ring
  rw [hgoal_eq]
  linarith

/-- The integrating-factor potential `Φ(t) = log(G(t)/t) + 2a(e^{tc}-1)`. -/
def mgfPhi (f : Equiv.Perm (Fin N) → ℝ) (a c t : ℝ) : ℝ :=
  Real.log (mgfG f t / t) + 2 * a * (Real.exp (t * c) - 1)

lemma mgfG_pos (f : Equiv.Perm (Fin N) → ℝ)
    (hf_nonneg : ∀ σ, 0 ≤ f σ)
    (hμpos : 0 < (∑ σ : Equiv.Perm (Fin N), f σ) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ))
    {t : ℝ} (ht : 0 < t) : 0 < mgfG f t := by
  classical
  have hGne : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 := card_perm_ne
  have hsumpos : 0 < ∑ σ : Equiv.Perm (Fin N), f σ := by
    have h := mul_pos hμpos (card_perm_pos (N := N))
    have h' : ((∑ σ : Equiv.Perm (Fin N), f σ) /
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ)) *
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ) =
        ∑ σ : Equiv.Perm (Fin N), f σ := div_mul_cancel₀ _ hGne
    linarith
  have hex : ∃ σ : Equiv.Perm (Fin N), 0 < f σ := by
    by_contra hnex
    have hnex' : ∀ σ : Equiv.Perm (Fin N), ¬ 0 < f σ := fun σ h => hnex ⟨σ, h⟩
    have hzero : ∑ σ : Equiv.Perm (Fin N), f σ = 0 :=
      Finset.sum_eq_zero
        (fun σ _ => le_antisymm (not_lt.mp (hnex' σ)) (hf_nonneg σ))
    linarith
  obtain ⟨σ0, hσ0⟩ := hex
  have hterm_le : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
      Real.exp (-t * f σ) ≤ (1 : ℝ) := by
    intro σ _
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith [hf_nonneg σ, ht]
  have hterm_lt : Real.exp (-t * f σ0) < (1 : ℝ) := by
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    nlinarith [hσ0, ht]
  have hsum_lt : mgfSum f t < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    unfold mgfSum
    calc (∑ σ : Equiv.Perm (Fin N), Real.exp (-t * f σ))
        < ∑ σ : Equiv.Perm (Fin N), (1 : ℝ) := by
          apply Finset.sum_lt_sum
          · intro σ hσ
            exact hterm_le σ hσ
          · exact ⟨σ0, Finset.mem_univ _, hterm_lt⟩
      _ = (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
          simp [Finset.card_univ]
  have hnorm_lt : mgfNorm f t < 1 := by
    unfold mgfNorm
    rw [div_lt_one card_perm_pos]
    exact hsum_lt
  have hlog_neg : Real.log (mgfNorm f t) < 0 :=
    Real.log_neg (mgfNorm_pos f t) hnorm_lt
  unfold mgfG
  linarith

lemma hasDerivAt_mgfPhi (f : Equiv.Perm (Fin N) → ℝ)
    (hf_nonneg : ∀ σ, 0 ≤ f σ)
    (hμpos : 0 < (∑ σ : Equiv.Perm (Fin N), f σ) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ))
    (a c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (mgfPhi f a c)
      (mgfGderiv f t / mgfG f t - 1 / t + 2 * a * c * Real.exp (t * c)) t := by
  have hGpos : 0 < mgfG f t := mgfG_pos f hf_nonneg hμpos ht
  have hG := hasDerivAt_mgfG f t
  have hid : HasDerivAt (fun s : ℝ => s) (1 : ℝ) t := hasDerivAt_id t
  have hdiv : HasDerivAt (fun s : ℝ => mgfG f s / s)
      ((mgfGderiv f t * t - mgfG f t * 1) / t ^ 2) t := by
    have h := hG.div hid ht.ne'
    exact h
  have hlog := hdiv.log (ne_of_gt (div_pos hGpos ht))
  have hterm : HasDerivAt (fun s : ℝ => 2 * a * (Real.exp (s * c) - 1))
      (2 * a * (c * Real.exp (t * c))) t := by
    have hlin : HasDerivAt (fun s : ℝ => s * c) c t := by
      have h := (hasDerivAt_id t).mul_const c
      convert h using 1
      all_goals first | rfl | ring
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (s * c))
        (Real.exp (t * c) * c) t := by
      have h := (Real.hasDerivAt_exp (t * c)).comp t hlin
      convert h using 1
      all_goals rfl
    have hsub := hexp.sub_const (1 : ℝ)
    have hmul := hsub.const_mul (2 * a)
    convert hmul using 1
    all_goals first | rfl | ring
  have hsum := hlog.add hterm
  have hderiv : ((mgfGderiv f t * t - mgfG f t * 1) / t ^ 2) /
        (mgfG f t / t) + 2 * a * (c * Real.exp (t * c)) =
      mgfGderiv f t / mgfG f t - 1 / t + 2 * a * c * Real.exp (t * c) := by
    field_simp [ht.ne', hGpos.ne']
  rw [hderiv] at hsum
  exact hsum

lemma mgfPhi_deriv_nonneg (hN : 2 ≤ N)
    (f : Equiv.Perm (Fin N) → ℝ)
    (hf_nonneg : ∀ σ, 0 ≤ f σ)
    (hμpos : 0 < (∑ σ : Equiv.Perm (Fin N), f σ) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ))
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hjump : ∀ (σ : Equiv.Perm (Fin N)) (i j : Fin N),
      f σ - f (σ * Equiv.swap i j) ≤ c)
    (w : Equiv.Perm (Fin N) → Fin N → ℝ)
    (hw_nonneg : ∀ (σ : Equiv.Perm (Fin N)) (t : Fin N), 0 ≤ w σ t)
    (hw_sum : ∀ σ : Equiv.Perm (Fin N), (∑ t : Fin N, w σ t) ≤ a * f σ)
    (hw_jump : ∀ (σ : Equiv.Perm (Fin N)) (i j : Fin N),
      max 0 (f σ - f (σ * Equiv.swap i j)) ≤ w σ i + w σ j)
    {t : ℝ} (ht : 0 < t) :
    0 ≤ deriv (mgfPhi f a c) t := by
  rw [(hasDerivAt_mgfPhi f hf_nonneg hμpos a c ht).deriv]
  let X : ℝ := 2 * a * (Real.exp (t * c) - 1)
  have hGpos : 0 < mgfG f t := mgfG_pos f hf_nonneg hμpos ht
  have hODE := mgfODE hN f a c hc hjump w hw_nonneg hw_sum hw_jump t ht
  have hXnonneg : 0 ≤ X := by
    dsimp only [X]
    apply mul_nonneg (by positivity)
    have h1 : 1 ≤ Real.exp (t * c) := Real.one_le_exp (mul_nonneg ht.le hc.le)
    linarith
  have h1Xpos : 0 < 1 + X := by linarith
  have hden : 0 < t * (1 + X) := mul_pos ht h1Xpos
  have hDG : 1 / (t * (1 + X)) ≤ mgfGderiv f t / mgfG f t := by
    have hODE' : mgfG f t ≤ mgfGderiv f t * (t * (1 + X)) := by
      rw [mul_comm]
      exact hODE
    rw [div_le_div_iff₀ hden hGpos]
    linarith
  have hsub : 1 / (t * (1 + X)) - 1 / t = -X / (t * (1 + X)) := by
    field_simp [ht.ne', h1Xpos.ne']
    ring
  have hterm_ge : -X / (t * (1 + X)) ≥ -X / t := by
    have h : X / (t * (1 + X)) ≤ X / t := by
      rw [div_le_div_iff₀ hden ht]
      have hXt : 0 ≤ X * t := mul_nonneg hXnonneg ht.le
      nlinarith [hXt, h1Xpos]
    have hneg : -(X / t) ≤ -(X / (t * (1 + X))) := neg_le_neg h
    have hneg' : -X / t ≤ -X / (t * (1 + X)) := by
      simpa [neg_div] using hneg
    linarith
  have hbase : 0 ≤ t * c * Real.exp (t * c) - (Real.exp (t * c) - 1) := by
    have h := exp_sub_one_le_mul_exp (u := t * c)
    linarith
  have hlast : 0 ≤ -X / t + 2 * a * c * Real.exp (t * c) := by
    have heq : -X / t + 2 * a * c * Real.exp (t * c) =
        (2 * a / t) * (t * c * Real.exp (t * c) - (Real.exp (t * c) - 1)) := by
      dsimp only [X]
      field_simp [ht.ne']
      ring
    rw [heq]
    apply mul_nonneg (div_nonneg (by positivity) ht.le) hbase
  have hX_t : 0 ≤ X / t := div_nonneg hXnonneg ht.le
  have hcombine : mgfGderiv f t / mgfG f t - 1 / t + 2 * a * c * Real.exp (t * c) ≥ 0 := by
    calc mgfGderiv f t / mgfG f t - 1 / t + 2 * a * c * Real.exp (t * c)
        = (mgfGderiv f t / mgfG f t) + (-1 / t + 2 * a * c * Real.exp (t * c)) := by ring
      _ ≥ 1 / (t * (1 + X)) + (-1 / t + 2 * a * c * Real.exp (t * c)) := by linarith
      _ = (1 / (t * (1 + X)) - 1 / t) + 2 * a * c * Real.exp (t * c) := by ring
      _ = -X / (t * (1 + X)) + 2 * a * c * Real.exp (t * c) := by rw [hsub]
      _ ≥ -X / t + 2 * a * c * Real.exp (t * c) := by linarith
      _ ≥ 0 := hlast
  linarith

lemma tendsto_mgfG_div (f : Equiv.Perm (Fin N) → ℝ) :
    Filter.Tendsto (fun t : ℝ => mgfG f t / t) (𝓝[>] (0 : ℝ))
      (𝓝 ((∑ σ : Equiv.Perm (Fin N), f σ) /
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ))) := by
  have h := (hasDerivAt_mgfG f 0).tendsto_slope_zero
  rw [mgfGderiv_zero f] at h
  have hfun : (fun t : ℝ => t⁻¹ • (mgfG f (0 + t) - mgfG f 0)) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun t : ℝ => mgfG f t / t) := by
    filter_upwards with t
    rw [mgfG_zero, sub_zero, zero_add, smul_eq_mul, div_eq_inv_mul]
  have h2 : Filter.Tendsto (fun t : ℝ => mgfG f t / t) (𝓝[≠] (0 : ℝ))
      (𝓝 ((∑ σ : Equiv.Perm (Fin N), f σ) /
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ))) :=
    Filter.Tendsto.congr' hfun h
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := by
    apply nhdsWithin_mono
    intro x hx
    exact ne_of_gt hx
  exact h2.mono_left hle

lemma tendsto_mgfPhi_zero (f : Equiv.Perm (Fin N) → ℝ)
    (hμpos : 0 < (∑ σ : Equiv.Perm (Fin N), f σ) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ))
    (a c : ℝ) :
    Filter.Tendsto (mgfPhi f a c) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log ((∑ σ : Equiv.Perm (Fin N), f σ) /
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ)))) := by
  have hGdiv := tendsto_mgfG_div f
  have hlog : Filter.Tendsto (fun t : ℝ => Real.log (mgfG f t / t)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log ((∑ σ : Equiv.Perm (Fin N), f σ) /
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ)))) :=
    (Real.continuousAt_log hμpos.ne').tendsto.comp hGdiv
  have hcont : ContinuousAt (fun t : ℝ => 2 * a * (Real.exp (t * c) - 1)) 0 := by
    have hlin : ContinuousAt (fun t : ℝ => t * c) 0 := continuousAt_id.mul continuousAt_const
    have hexp : ContinuousAt (fun t : ℝ => Real.exp (t * c)) 0 :=
      Real.continuous_exp.continuousAt.comp hlin
    have hsub : ContinuousAt (fun t : ℝ => Real.exp (t * c) - 1) 0 :=
      hexp.sub continuousAt_const
    exact continuousAt_const.mul hsub
  have hterm : Filter.Tendsto (fun t : ℝ => 2 * a * (Real.exp (t * c) - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ)))
    simpa using h
  have hsum := hlog.add hterm
  have hsum' : Filter.Tendsto
      (fun x : ℝ => Real.log (mgfG f x / x) + 2 * a * (Real.exp (x * c) - 1))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log ((∑ σ : Equiv.Perm (Fin N), f σ) /
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ)))) := by
    simpa using hsum
  have hfun_eq : mgfPhi f a c =
      fun x : ℝ => Real.log (mgfG f x / x) + 2 * a * (Real.exp (x * c) - 1) := by
    funext x
    rfl
  rw [hfun_eq]
  exact hsum'

lemma mgfPhi_monotoneOn (hN : 2 ≤ N)
    (f : Equiv.Perm (Fin N) → ℝ)
    (hf_nonneg : ∀ σ, 0 ≤ f σ)
    (hμpos : 0 < (∑ σ : Equiv.Perm (Fin N), f σ) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ))
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hjump : ∀ (σ : Equiv.Perm (Fin N)) (i j : Fin N),
      f σ - f (σ * Equiv.swap i j) ≤ c)
    (w : Equiv.Perm (Fin N) → Fin N → ℝ)
    (hw_nonneg : ∀ (σ : Equiv.Perm (Fin N)) (t : Fin N), 0 ≤ w σ t)
    (hw_sum : ∀ σ : Equiv.Perm (Fin N), (∑ t : Fin N, w σ t) ≤ a * f σ)
    (hw_jump : ∀ (σ : Equiv.Perm (Fin N)) (i j : Fin N),
      max 0 (f σ - f (σ * Equiv.swap i j)) ≤ w σ i + w σ j) :
    MonotoneOn (mgfPhi f a c) (Set.Ioi (0 : ℝ)) := by
  have hdiff : DifferentiableOn ℝ (mgfPhi f a c) (Set.Ioi (0 : ℝ)) := by
    intro t ht
    exact (hasDerivAt_mgfPhi f hf_nonneg hμpos a c ht).differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) hdiff.continuousOn
  · rw [interior_Ioi]
    exact hdiff
  · intro t ht
    rw [interior_Ioi] at ht
    exact mgfPhi_deriv_nonneg hN f hf_nonneg hμpos a c ha hc hjump w hw_nonneg hw_sum hw_jump ht

end MGFAnalysis

end BlockSetup

end BlockIneq

section MainTheorem

theorem theorem_3_1_perm_self_bounded_mgf
    {N : ℕ} (hN : 2 ≤ N)
    (f : Equiv.Perm (Fin N) → ℝ) (hf_nonneg : ∀ σ, 0 ≤ f σ)
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hjump : ∀ (σ : Equiv.Perm (Fin N)) (i j : Fin N),
      f σ - f (σ * Equiv.swap i j) ≤ c)
    (w : Equiv.Perm (Fin N) → Fin N → ℝ)
    (hw_nonneg : ∀ (σ : Equiv.Perm (Fin N)) (t : Fin N), 0 ≤ w σ t)
    (hw_sum : ∀ σ : Equiv.Perm (Fin N), (∑ t : Fin N, w σ t) ≤ a * f σ)
    (hw_jump : ∀ (σ : Equiv.Perm (Fin N)) (i j : Fin N),
      max 0 (f σ - f (σ * Equiv.swap i j)) ≤ w σ i + w σ j)
    (lam : ℝ) (hlam : 0 < lam) :
    ((∑ σ : Equiv.Perm (Fin N), Real.exp (-lam * f σ)) /
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ)) ≤
      Real.exp (-(lam * Real.exp (-(2 * a * (Real.exp (lam * c) - 1))) *
        ((∑ σ : Equiv.Perm (Fin N), f σ) /
          (Fintype.card (Equiv.Perm (Fin N)) : ℝ)))) := by
  classical
  let μ : ℝ := (∑ σ : Equiv.Perm (Fin N), f σ) /
    (Fintype.card (Equiv.Perm (Fin N)) : ℝ)
  change mgfNorm f lam ≤
    Real.exp (-(lam * Real.exp (-(2 * a * (Real.exp (lam * c) - 1))) * μ))
  have hμ_nonneg : 0 ≤ μ := by
    dsimp only [μ]
    exact div_nonneg (Finset.sum_nonneg (fun σ _ => hf_nonneg σ)) card_perm_pos.le
  by_cases hμpos : 0 < μ
  · have hmono := mgfPhi_monotoneOn hN f hf_nonneg hμpos a c ha hc hjump w
      hw_nonneg hw_sum hw_jump
    have hlim : Filter.Tendsto (mgfPhi f a c) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log μ)) :=
      tendsto_mgfPhi_zero f hμpos a c
    have hPhi_le : Real.log μ ≤ mgfPhi f a c lam := by
      apply le_of_tendsto hlim
      filter_upwards [Ioo_mem_nhdsGT hlam] with t ht
      exact hmono ht.1 hlam ht.2.le
    have hGlamp : 0 < mgfG f lam := mgfG_pos f hf_nonneg hμpos hlam
    have hΦexp : Real.exp (mgfPhi f a c lam) =
        (mgfG f lam / lam) * Real.exp (2 * a * (Real.exp (lam * c) - 1)) := by
      unfold mgfPhi
      rw [Real.exp_add, Real.exp_log (div_pos hGlamp hlam)]
    have hexp_le : μ ≤
        (mgfG f lam / lam) * Real.exp (2 * a * (Real.exp (lam * c) - 1)) := by
      have h := Real.exp_le_exp.mpr hPhi_le
      rwa [Real.exp_log hμpos, hΦexp] at h
    set E : ℝ := Real.exp (2 * a * (Real.exp (lam * c) - 1)) with hE
    have hEpos : 0 < E := Real.exp_pos _
    have hG_ge : lam * Real.exp (-(2 * a * (Real.exp (lam * c) - 1))) * μ ≤
        mgfG f lam := by
      have h1 : μ * lam ≤ mgfG f lam * E := by
        have h2 := mul_le_mul_of_nonneg_right hexp_le hlam.le
        have h3 : ((mgfG f lam / lam) * E) * lam = mgfG f lam * E := by
          field_simp [hlam.ne']
        rwa [h3] at h2
      have hnegE : Real.exp (-(2 * a * (Real.exp (lam * c) - 1))) = E⁻¹ := by
        rw [Real.exp_neg, ← hE]
      rw [hnegE]
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hEpos.le)
      have h3 : (mgfG f lam * E) * E⁻¹ = mgfG f lam := by
        field_simp [hEpos.ne']
      have h4 : (μ * lam) * E⁻¹ = lam * E⁻¹ * μ := by ring
      linarith
    have hnorm_eq : mgfNorm f lam = Real.exp (-mgfG f lam) := by
      unfold mgfG
      rw [neg_neg, Real.exp_log (mgfNorm_pos f lam)]
    rw [hnorm_eq]
    apply Real.exp_le_exp.mpr
    linarith
  · have hμzero : μ = 0 := le_antisymm (le_of_not_gt hμpos) hμ_nonneg
    have hnorm_le1 : mgfNorm f lam ≤ 1 := by
      unfold mgfNorm mgfSum
      rw [div_le_one card_perm_pos]
      calc (∑ σ : Equiv.Perm (Fin N), Real.exp (-lam * f σ))
          ≤ ∑ σ : Equiv.Perm (Fin N), (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro σ _
            rw [← Real.exp_zero]
            apply Real.exp_le_exp.mpr
            nlinarith [hf_nonneg σ, hlam]
        _ = (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
            simp [Finset.card_univ]
    rw [hμzero]
    have hexp0 : -(lam * Real.exp (-(2 * a * (Real.exp (lam * c) - 1))) * 0) = 0 := by
      ring
    rw [hexp0, Real.exp_zero]
    exact hnorm_le1

end MainTheorem

section RoosCorollary

lemma distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  unfold distToInt
  rw [abs_sub_round_eq_min, abs_sub_round_eq_min]
  by_cases hx : Int.fract x = 0
  · rw [hx, Int.fract_neg_eq_zero.mpr hx]
  · rw [Int.fract_neg hx]
    rw [show (1 : ℝ) - (1 - Int.fract x) = Int.fract x by ring]
    rw [min_comm]

lemma norm_avg_two_exp_le (A B θ : ℝ) :
    ‖(Complex.exp ((2 * Real.pi * (θ * A) : ℝ) * Complex.I) +
        Complex.exp ((2 * Real.pi * (θ * B) : ℝ) * Complex.I)) / 2‖ ≤
      Real.exp (-2 * (distToInt (θ * (A - B))) ^ 2) := by
  set m : ℝ := Real.pi * θ * (A + B)
  set p : ℝ := Real.pi * θ * (A - B)
  have hu : 2 * Real.pi * (θ * A) = m + p := by dsimp only [m, p]; ring
  have hv : 2 * Real.pi * (θ * B) = m - p := by dsimp only [m, p]; ring
  have hp : p = Real.pi * (θ * (A - B)) := by dsimp only [p]; ring
  rw [hu, hv]
  have hnum : Complex.exp (((m + p : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((m - p : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((m : ℂ) * Complex.I) *
        (Complex.exp ((p : ℂ) * Complex.I) + Complex.exp (-((p : ℂ) * Complex.I))) := by
    have hplus : ((m + p : ℝ) : ℂ) * Complex.I =
        (m : ℂ) * Complex.I + (p : ℂ) * Complex.I := by push_cast; ring
    have hminus : ((m - p : ℝ) : ℂ) * Complex.I =
        (m : ℂ) * Complex.I + (-((p : ℂ) * Complex.I)) := by push_cast; ring
    rw [hplus, hminus, Complex.exp_add, Complex.exp_add]
    ring
  have hmnorm : ‖Complex.exp ((m : ℂ) * Complex.I)‖ = 1 := by
    rw [show (m : ℂ) * Complex.I = ((m : ℝ) : ℂ) * Complex.I by rfl]
    exact Complex.norm_exp_ofReal_mul_I m
  have hcos : Complex.exp ((p : ℂ) * Complex.I) + Complex.exp (-((p : ℂ) * Complex.I)) =
      2 * (Real.cos p : ℂ) := by
    have hneg : -((p : ℂ) * Complex.I) = ((-p : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg]
    rw [show (p : ℂ) * Complex.I = ((p : ℝ) : ℂ) * Complex.I by rfl]
    rw [Complex.exp_ofReal_mul_I p, Complex.exp_ofReal_mul_I (-p)]
    simp only [Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  calc ‖(Complex.exp (((m + p : ℝ) : ℂ) * Complex.I) +
        Complex.exp (((m - p : ℝ) : ℂ) * Complex.I)) / 2‖
      = ‖Complex.exp ((m : ℂ) * Complex.I) *
          (Complex.exp ((p : ℂ) * Complex.I) + Complex.exp (-((p : ℂ) * Complex.I))) / 2‖ := by
          rw [hnum]
    _ = ‖Complex.exp ((m : ℂ) * Complex.I)‖ *
          ‖(Complex.exp ((p : ℂ) * Complex.I) + Complex.exp (-((p : ℂ) * Complex.I))) / 2‖ := by
          rw [norm_div, norm_mul]
          norm_num
    _ = ‖(2 * (Real.cos p : ℂ)) / 2‖ := by
          rw [hmnorm, hcos]
          norm_num
    _ = |Real.cos p| := by
          rw [show (2 * (Real.cos p : ℂ)) / 2 = (Real.cos p : ℂ) by field_simp]
          exact Complex.norm_real (Real.cos p)
    _ ≤ Real.exp (-2 * (distToInt (θ * (A - B))) ^ 2) := by
          rw [hp]
          exact abs_cos_pi_le_exp_neg_two_sq (θ * (A - B))

end RoosCorollary

section RoosPairs

variable {m : ℕ}

/-- Fiberwise toggle of the Boolean coordinate at positions `r` with `ε r = true`. -/
def boolToggle (ε : Fin m → Bool) : Equiv.Perm (Fin m × Bool) where
  toFun p := (p.1, if ε p.1 then !p.2 else p.2)
  invFun p := (p.1, if ε p.1 then !p.2 else p.2)
  left_inv p := by
    rcases p with ⟨r, b⟩
    by_cases h : ε r <;> simp [h]
  right_inv p := by
    rcases p with ⟨r, b⟩
    by_cases h : ε r <;> simp [h]

variable {u : ℕ} (e : ((Fin m × Bool) ⊕ Fin (u - 2 * m)) ≃ Fin u)

def pairPos (r : Fin m) (b : Bool) : Fin u := e (Sum.inl (r, b))

def remPos (c : Fin (u - 2 * m)) : Fin u := e (Sum.inr c)

def pairSwapPerm (ε : Fin m → Bool) : Equiv.Perm (Fin u) :=
  (e.symm.trans ((Equiv.sumCongr (boolToggle ε) (Equiv.refl (Fin (u - 2 * m)))))).trans e

lemma pairSwapPerm_pairPos (ε : Fin m → Bool) (r : Fin m) (b : Bool) :
    pairSwapPerm e ε (pairPos e r b) =
      pairPos e r (if ε r then !b else b) := by
  simp [pairSwapPerm, pairPos, Equiv.sumCongr, boolToggle]

lemma pairSwapPerm_remPos (ε : Fin m → Bool) (c : Fin (u - 2 * m)) :
    pairSwapPerm e ε (remPos e c) = remPos e c := by
  simp [pairSwapPerm, remPos]

/-- Canonical decomposition of `Fin u` into `u / 2` pairs plus at most one leftover. -/
noncomputable def roosEquiv (u : ℕ) :
    ((Fin (u / 2) × Bool) ⊕ Fin (u - 2 * (u / 2))) ≃ Fin u := by
  classical
  let m := u / 2
  have hm2 : 2 * m ≤ u := by
    have h1 := Nat.div_add_mod u 2
    have h2 := Nat.mod_lt u (by norm_num : 0 < 2)
    omega
  have heq : 2 * m + (u - 2 * m) = u := by omega
  let e0 : Fin m × Bool ≃ Fin (2 * m) :=
    (Equiv.prodCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans
      (finProdFinEquiv.trans (finCongr (mul_comm m 2)))
  exact ((Equiv.sumCongr e0 (Equiv.refl (Fin (u - 2 * m)))).trans
    (finSumFinEquiv.trans (finCongr heq)))

section RoosSelfBounding

variable {u : ℕ} (g : Fin u → Fin u → Fin u → Fin u → ℝ)

def pairZ (π2 π : Equiv.Perm (Fin u)) : ℝ :=
  ∑ r : Fin (u / 2),
    g (π (pairPos (roosEquiv u) r false))
      (π (pairPos (roosEquiv u) r true))
      (π2 (pairPos (roosEquiv u) r false))
      (π2 (pairPos (roosEquiv u) r true))

def pairW (π2 π : Equiv.Perm (Fin u)) (t : Fin u) : ℝ :=
  match (roosEquiv u).symm t with
  | Sum.inl (r, _) =>
      g (π (pairPos (roosEquiv u) r false))
        (π (pairPos (roosEquiv u) r true))
        (π2 (pairPos (roosEquiv u) r false))
        (π2 (pairPos (roosEquiv u) r true))
  | Sum.inr _ => 0

lemma pairW_pairPos (π2 π : Equiv.Perm (Fin u)) (r : Fin (u / 2)) (b : Bool) :
    pairW g π2 π (pairPos (roosEquiv u) r b) =
      g (π (pairPos (roosEquiv u) r false))
        (π (pairPos (roosEquiv u) r true))
        (π2 (pairPos (roosEquiv u) r false))
        (π2 (pairPos (roosEquiv u) r true)) := by
  unfold pairW
  simp [pairPos]

lemma pairW_remPos (π2 π : Equiv.Perm (Fin u)) (c : Fin (u - 2 * (u / 2))) :
    pairW g π2 π (remPos (roosEquiv u) c) = 0 := by
  unfold pairW
  simp [remPos]

lemma pairW_sum (π2 π : Equiv.Perm (Fin u)) :
    (∑ t : Fin u, pairW g π2 π t) = 2 * pairZ g π2 π := by
  rw [← Equiv.sum_comp (roosEquiv u) (pairW g π2 π)]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hrem : (∑ c : Fin (u - 2 * (u / 2)),
      pairW g π2 π ((roosEquiv u) (Sum.inr c))) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    simpa [remPos] using pairW_remPos g π2 π c
  rw [hrem, add_zero]
  unfold pairZ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have h1 : pairW g π2 π ((roosEquiv u) (Sum.inl (r, true))) =
      g (π (pairPos (roosEquiv u) r false))
        (π (pairPos (roosEquiv u) r true))
        (π2 (pairPos (roosEquiv u) r false))
        (π2 (pairPos (roosEquiv u) r true)) := by
    simpa [pairPos] using pairW_pairPos g π2 π r true
  have h2 : pairW g π2 π ((roosEquiv u) (Sum.inl (r, false))) =
      g (π (pairPos (roosEquiv u) r false))
        (π (pairPos (roosEquiv u) r true))
        (π2 (pairPos (roosEquiv u) r false))
        (π2 (pairPos (roosEquiv u) r true)) := by
    simpa [pairPos] using pairW_pairPos g π2 π r false
  rw [h1, h2]
  ring

/-- One summand of `pairZ`. -/
def pairTerm (g : Fin u → Fin u → Fin u → Fin u → ℝ)
    (π2 π : Equiv.Perm (Fin u)) (r : Fin (u / 2)) : ℝ :=
  g (π (pairPos (roosEquiv u) r false))
    (π (pairPos (roosEquiv u) r true))
    (π2 (pairPos (roosEquiv u) r false))
    (π2 (pairPos (roosEquiv u) r true))

lemma pairZ_eq_sum_term (π2 π : Equiv.Perm (Fin u)) :
    pairZ g π2 π = ∑ r : Fin (u / 2), pairTerm g π2 π r := rfl

lemma pairW_pairPos_eq_term (π2 π : Equiv.Perm (Fin u))
    (r : Fin (u / 2)) (b : Bool) :
    pairW g π2 π (pairPos (roosEquiv u) r b) = pairTerm g π2 π r := by
  unfold pairW pairTerm
  simp [pairPos]

lemma pairPos_injective {r1 r2 : Fin (u / 2)} {b1 b2 : Bool}
    (h : pairPos (roosEquiv u) r1 b1 = pairPos (roosEquiv u) r2 b2) :
    r1 = r2 ∧ b1 = b2 := by
  unfold pairPos at h
  have h' := (roosEquiv u).injective h
  rw [Sum.inl.injEq] at h'
  exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

lemma pairPos_ne_remPos (r : Fin (u / 2)) (b : Bool)
    (c : Fin (u - 2 * (u / 2))) :
    pairPos (roosEquiv u) r b ≠ remPos (roosEquiv u) c := by
  intro h
  unfold pairPos remPos at h
  have h' := (roosEquiv u).injective h
  exact Sum.inl_ne_inr h'

lemma pairZ_nonneg (hg_nonneg : ∀ i j k l, 0 ≤ g i j k l)
    (π2 π : Equiv.Perm (Fin u)) : 0 ≤ pairZ g π2 π := by
  unfold pairZ
  exact Finset.sum_nonneg (fun r _ => hg_nonneg _ _ _ _)

lemma pairW_nonneg (hg_nonneg : ∀ i j k l, 0 ≤ g i j k l)
    (π2 π : Equiv.Perm (Fin u)) (t : Fin u) : 0 ≤ pairW g π2 π t := by
  unfold pairW
  split
  · exact hg_nonneg _ _ _ _
  · exact le_rfl

lemma pairW_le (M : ℝ) (hg_le : ∀ i j k l, g i j k l ≤ M) (hM : 0 ≤ M)
    (π2 π : Equiv.Perm (Fin u)) (t : Fin u) : pairW g π2 π t ≤ M := by
  unfold pairW
  split
  · exact hg_le _ _ _ _
  · exact hM

lemma pairTerm_mul_swap_eq_of_ne (π2 π : Equiv.Perm (Fin u)) (i j : Fin u)
    (r : Fin (u / 2))
    (hfi : pairPos (roosEquiv u) r false ≠ i ∧ pairPos (roosEquiv u) r false ≠ j)
    (hti : pairPos (roosEquiv u) r true ≠ i ∧ pairPos (roosEquiv u) r true ≠ j) :
    pairTerm g π2 (π * Equiv.swap i j) r = pairTerm g π2 π r := by
  unfold pairTerm
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne hfi.1 hfi.2,
    Equiv.swap_apply_of_ne_of_ne hti.1 hti.2]

end RoosSelfBounding

lemma sum_ite_single {m : ℕ} (f : Fin m → ℝ) (r : Fin m) :
    (∑ x : Fin m, if x = r then f x else 0) = f r := by
  have h := Finset.sum_eq_single (s := Finset.univ)
    (f := fun x : Fin m => if x = r then f x else 0) r
    (fun x _ hx => by rw [if_neg hx])
    (fun h => absurd (Finset.mem_univ r) h)
  rw [if_pos rfl] at h
  exact h

lemma sum_diff_le_two {m : ℕ} (term term' : Fin m → ℝ) (r s : Fin m) (hrs : r ≠ s)
    (hunch : ∀ x, x ≠ r → x ≠ s → term' x = term x)
    (hnonneg : ∀ x, 0 ≤ term' x) :
    (∑ x, term x) - (∑ x, term' x) ≤ term r + term s := by
  rw [← Finset.sum_sub_distrib]
  have hb : (∑ x, (term x - term' x)) ≤
      ∑ x, ((if x = r then term x else 0) + (if x = s then term x else 0)) := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hxr : x = r
    · have hxs : x ≠ s := fun h => hrs (hxr.symm.trans h)
      rw [if_pos hxr, if_neg hxs, add_zero]
      linarith [hnonneg x]
    · by_cases hxs : x = s
      · rw [if_neg hxr, if_pos hxs, zero_add]
        linarith [hnonneg x]
      · have h := hunch x hxr hxs
        rw [if_neg hxr, if_neg hxs, add_zero, h]
        linarith
  refine le_trans hb ?_
  rw [Finset.sum_add_distrib, sum_ite_single term r, sum_ite_single term s]

lemma sum_diff_le_one {m : ℕ} (term term' : Fin m → ℝ) (r : Fin m)
    (hunch : ∀ x, x ≠ r → term' x = term x)
    (hnonneg : ∀ x, 0 ≤ term' x) :
    (∑ x, term x) - (∑ x, term' x) ≤ term r := by
  rw [← Finset.sum_sub_distrib]
  have hb : (∑ x, (term x - term' x)) ≤
      ∑ x, (if x = r then term x else 0) := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hxr : x = r
    · rw [if_pos hxr]
      linarith [hnonneg x]
    · have h := hunch x hxr
      rw [if_neg hxr, h]
      linarith
  refine le_trans hb ?_
  rw [sum_ite_single term r]

end RoosPairs

section RoosJumps

variable {u : ℕ} (g : Fin u → Fin u → Fin u → Fin u → ℝ)

lemma pairZ_W_jump
    (hg_symm : ∀ i j k l, g i j k l = g j i k l)
    (hg_nonneg : ∀ i j k l, 0 ≤ g i j k l)
    (π2 π : Equiv.Perm (Fin u)) (i j : Fin u) :
    max 0 (pairZ g π2 π - pairZ g π2 (π * Equiv.swap i j)) ≤
      pairW g π2 π i + pairW g π2 π j := by
  classical
  have hR_nonneg : 0 ≤ pairW g π2 π i + pairW g π2 π j :=
    add_nonneg (pairW_nonneg g hg_nonneg π2 π i) (pairW_nonneg g hg_nonneg π2 π j)
  by_cases hij : i = j
  · subst hij
    have hswap : π * Equiv.swap i i = π := by
      rw [show Equiv.swap i i = 1 from Equiv.swap_eq_one_iff.mpr rfl, mul_one]
    rw [hswap, sub_self]
    exact le_trans (le_of_eq (max_eq_left le_rfl)) hR_nonneg
  · have hpos : ∀ r : Fin (u / 2),
        0 ≤ pairTerm g π2 (π * Equiv.swap i j) r := fun r => hg_nonneg _ _ _ _
    rcases hsi : (roosEquiv u).symm i with ⟨r, bi⟩ | ci
    · -- i is in the first slot
      have hi : i = pairPos (roosEquiv u) r bi := by
        rw [← (roosEquiv u).apply_symm_apply i]
        simp only [hsi, pairPos]
      rcases hsj : (roosEquiv u).symm j with ⟨s, bj⟩ | cj
      · -- j is also in the first slot
        have hj : j = pairPos (roosEquiv u) s bj := by
          rw [← (roosEquiv u).apply_symm_apply j]
          simp only [hsj, pairPos]
        rw [hi, hj]
        by_cases hrs : r = s
        · -- same pair
          subst hrs
          have hbb : bi ≠ bj := by
            intro hb
            apply hij
            rw [hi, hj, hb]
          -- pairZ is unchanged
          have hZeq : pairZ g π2 (π * Equiv.swap (pairPos (roosEquiv u) r bi)
              (pairPos (roosEquiv u) r bj)) = pairZ g π2 π := by
            rw [pairZ_eq_sum_term, pairZ_eq_sum_term]
            apply Finset.sum_congr rfl
            intro t _
            by_cases htr : t = r
            · subst htr
              -- swap the two positions of pair t; use symmetry of g
              cases bi <;> cases bj
              · exact absurd rfl hbb
              · unfold pairTerm
                simp only [Equiv.Perm.mul_apply]
                rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
                exact hg_symm _ _ _ _
              · unfold pairTerm
                simp only [Equiv.Perm.mul_apply]
                rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
                exact hg_symm _ _ _ _
              · exact absurd rfl hbb
            · have hfix : ∀ b : Bool,
                  Equiv.swap (pairPos (roosEquiv u) r bi)
                    (pairPos (roosEquiv u) r bj) (pairPos (roosEquiv u) t b) =
                    pairPos (roosEquiv u) t b := by
                intro b
                apply Equiv.swap_apply_of_ne_of_ne
                · intro h
                  exact htr (pairPos_injective h).1
                · intro h
                  exact htr (pairPos_injective h).1
              unfold pairTerm
              simp only [Equiv.Perm.mul_apply, hfix]
          rw [hZeq]
          have h0 : pairZ g π2 π - pairZ g π2 π = 0 := sub_self _
          rw [h0]
          have hR : 0 ≤ pairW g π2 π (pairPos (roosEquiv u) r bi) +
              pairW g π2 π (pairPos (roosEquiv u) r bj) := by
            rw [pairW_pairPos_eq_term, pairW_pairPos_eq_term]
            exact add_nonneg (hg_nonneg _ _ _ _) (hg_nonneg _ _ _ _)
          exact le_trans (le_of_eq (max_eq_left le_rfl)) hR
        · -- distinct pairs
          have hdiff : pairZ g π2 π - pairZ g π2
              (π * Equiv.swap (pairPos (roosEquiv u) r bi)
                (pairPos (roosEquiv u) s bj)) ≤
              pairTerm g π2 π r + pairTerm g π2 π s := by
            have hchg : (∑ x, pairTerm g π2 π x) - (∑ x, pairTerm g π2
                (π * Equiv.swap (pairPos (roosEquiv u) r bi)
                  (pairPos (roosEquiv u) s bj)) x) ≤
                pairTerm g π2 π r + pairTerm g π2 π s := by
              apply sum_diff_le_two
              · exact hrs
              · intro x hxr hxs
                apply pairTerm_mul_swap_eq_of_ne g π2 π
                · constructor
                  · intro h; exact hxr (pairPos_injective h).1
                  · intro h; exact hxs (pairPos_injective h).1
                · constructor
                  · intro h; exact hxr (pairPos_injective h).1
                  · intro h; exact hxs (pairPos_injective h).1
              · intro x
                exact hg_nonneg _ _ _ _
            simpa only [pairZ_eq_sum_term] using hchg
          rw [pairW_pairPos_eq_term, pairW_pairPos_eq_term]
          exact max_le (add_nonneg (hg_nonneg _ _ _ _) (hg_nonneg _ _ _ _)) hdiff
      · -- j is a leftover position
        have hj : j = remPos (roosEquiv u) cj := by
          rw [← (roosEquiv u).apply_symm_apply j]
          simp only [hsj, remPos]
        rw [hi, hj]
        have hdiff : pairZ g π2 π - pairZ g π2
            (π * Equiv.swap (pairPos (roosEquiv u) r bi)
              (remPos (roosEquiv u) cj)) ≤ pairTerm g π2 π r := by
          have hchg : (∑ x, pairTerm g π2 π x) - (∑ x, pairTerm g π2
              (π * Equiv.swap (pairPos (roosEquiv u) r bi)
                (remPos (roosEquiv u) cj)) x) ≤ pairTerm g π2 π r := by
            apply sum_diff_le_one
            · intro x hxr
              apply pairTerm_mul_swap_eq_of_ne g π2 π
              · constructor
                · intro h; exact hxr (pairPos_injective h).1
                · exact pairPos_ne_remPos x _ cj
              · constructor
                · intro h; exact hxr (pairPos_injective h).1
                · exact pairPos_ne_remPos x _ cj
            · intro x
              exact hg_nonneg _ _ _ _
          simpa only [pairZ_eq_sum_term] using hchg
        rw [pairW_pairPos_eq_term, pairW_remPos, add_zero]
        exact max_le (hg_nonneg _ _ _ _) hdiff
    · -- i is a leftover position
      have hi : i = remPos (roosEquiv u) ci := by
        rw [← (roosEquiv u).apply_symm_apply i]
        simp only [hsi, remPos]
      rcases hsj : (roosEquiv u).symm j with ⟨s, bj⟩ | cj
      · -- j is in the first slot
        have hj : j = pairPos (roosEquiv u) s bj := by
          rw [← (roosEquiv u).apply_symm_apply j]
          simp only [hsj, pairPos]
        rw [hi, hj]
        have hdiff : pairZ g π2 π - pairZ g π2
            (π * Equiv.swap (remPos (roosEquiv u) ci)
              (pairPos (roosEquiv u) s bj)) ≤ pairTerm g π2 π s := by
          have hchg : (∑ x, pairTerm g π2 π x) - (∑ x, pairTerm g π2
              (π * Equiv.swap (remPos (roosEquiv u) ci)
                (pairPos (roosEquiv u) s bj)) x) ≤ pairTerm g π2 π s := by
            apply sum_diff_le_one (r := s)
            · intro x hxs
              apply pairTerm_mul_swap_eq_of_ne g π2 π
              · constructor
                · intro h; exact (pairPos_ne_remPos x _ ci) h
                · intro h; exact hxs (pairPos_injective h).1
              · constructor
                · intro h; exact (pairPos_ne_remPos x _ ci) h
                · intro h; exact hxs (pairPos_injective h).1
            · intro x
              exact hg_nonneg _ _ _ _
          simpa only [pairZ_eq_sum_term] using hchg
        rw [pairW_remPos, pairW_pairPos_eq_term, zero_add]
        exact max_le (hg_nonneg _ _ _ _) hdiff
      · -- both leftover
        have hj : j = remPos (roosEquiv u) cj := by
          rw [← (roosEquiv u).apply_symm_apply j]
          simp only [hsj, remPos]
        rw [hi, hj]
        have hZeq : pairZ g π2 (π * Equiv.swap (remPos (roosEquiv u) ci)
            (remPos (roosEquiv u) cj)) = pairZ g π2 π := by
          rw [pairZ_eq_sum_term, pairZ_eq_sum_term]
          apply Finset.sum_congr rfl
          intro t _
          have hfix : ∀ b : Bool,
              Equiv.swap (remPos (roosEquiv u) ci) (remPos (roosEquiv u) cj)
                (pairPos (roosEquiv u) t b) = pairPos (roosEquiv u) t b := by
            intro b
            apply Equiv.swap_apply_of_ne_of_ne
            · exact pairPos_ne_remPos t b ci
            · exact pairPos_ne_remPos t b cj
          unfold pairTerm
          simp only [Equiv.Perm.mul_apply, hfix]
        rw [hZeq, sub_self]
        rw [pairW_remPos, pairW_remPos, add_zero]
        exact le_trans (le_of_eq (max_eq_left le_rfl)) (le_refl (0 : ℝ))

lemma pairZ_jump_le (M c : ℝ)
    (hg_symm : ∀ i j k l, g i j k l = g j i k l)
    (hg_nonneg : ∀ i j k l, 0 ≤ g i j k l)
    (hg_le : ∀ i j k l, g i j k l ≤ M) (hM : 0 ≤ M) (h2M : 2 * M ≤ c)
    (π2 π : Equiv.Perm (Fin u)) (i j : Fin u) :
    pairZ g π2 π - pairZ g π2 (π * Equiv.swap i j) ≤ c := by
  have h1 := pairZ_W_jump g hg_symm hg_nonneg π2 π i j
  have h2 : pairZ g π2 π - pairZ g π2 (π * Equiv.swap i j) ≤
      max 0 (pairZ g π2 π - pairZ g π2 (π * Equiv.swap i j)) :=
    le_max_right _ _
  have hi := pairW_le g M hg_le hM π2 π i
  have hj := pairW_le g M hg_le hM π2 π j
  linarith

end RoosJumps

section RoosAverage

lemma card_perm_pair_fiber_eq {u : ℕ} {p1 p2 : Fin u}
    {i j i' j' : Fin u} (hij : i ≠ j) (hij' : i' ≠ j') :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin u) => π p1 = i ∧ π p2 = j)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin u) =>
        π p1 = i' ∧ π p2 = j')).card := by
  classical
  let f : Fin 2 → Fin u := fun k => if k = 0 then i else j
  let g' : Fin 2 → Fin u := fun k => if k = 0 then i' else j'
  have hf : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hg' : Function.Injective g' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [g']
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g' hf hg'
  have hσi : σ i = i' := by
    have := hσ ⟨0, by norm_num⟩
    simpa [f, g'] using this
  have hσj : σ j = j' := by
    have := hσ ⟨1, by norm_num⟩
    simpa [f, g'] using this
  have hσinv_i : σ⁻¹ i' = i := by
    rw [Equiv.Perm.inv_def, ← hσi]
    simp
  have hσinv_j : σ⁻¹ j' = j := by
    rw [Equiv.Perm.inv_def, ← hσj]
    simp
  apply Finset.card_bij (fun π _ => σ * π)
  · intro π hπ
    rw [Finset.mem_filter] at hπ ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, hπ.2.1, hσi]
    · rw [Equiv.Perm.mul_apply, hπ.2.2, hσj]
  · intro π1 _ π2 _ h
    exact mul_left_cancel h
  · intro τ hτ
    rw [Finset.mem_filter] at hτ
    refine ⟨σ⁻¹ * τ, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, hτ.2.1, hσinv_i]
      · rw [Equiv.Perm.mul_apply, hτ.2.2, hσinv_j]
    · group

lemma sum_offdiag_fin (u : ℕ) (c : ℝ) :
    (∑ i : Fin u, ∑ j : Fin u, if i ≠ j then c else 0) =
      (u : ℝ) * ((u : ℝ) - 1) * c := by
  have hinner : ∀ i : Fin u,
      (∑ j : Fin u, if i ≠ j then c else 0) = ((u : ℝ) - 1) * c := by
    intro i
    have heq : ∀ j : Fin u,
        (if i ≠ j then c else 0) = c - (if j = i then c else 0) := by
      intro j
      by_cases h : j = i
      · subst h; simp
      · have h' : i ≠ j := fun hh => h hh.symm
        simp [h, h']
    calc (∑ j : Fin u, if i ≠ j then c else 0)
        = ∑ j : Fin u, (c - (if j = i then c else 0)) :=
          Finset.sum_congr rfl (fun j _ => heq j)
      _ = (∑ j : Fin u, c) - ∑ j : Fin u, (if j = i then c else 0) := by
          rw [Finset.sum_sub_distrib]
      _ = (u : ℝ) * c - c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            sum_ite_single (fun _ => c) i]
      _ = ((u : ℝ) - 1) * c := by ring
  calc (∑ i : Fin u, ∑ j : Fin u, if i ≠ j then c else 0)
      = ∑ i : Fin u, (((u : ℝ) - 1) * c) :=
        Finset.sum_congr rfl (fun i _ => hinner i)
    _ = (u : ℝ) * (((u : ℝ) - 1) * c) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (u : ℝ) * ((u : ℝ) - 1) * c := by ring

lemma avg_perm_pair_eq {u : ℕ} (hN : 2 ≤ u) {p1 p2 : Fin u} (hp : p1 ≠ p2)
    (q : Fin u → Fin u → ℝ) :
    (1 / (Fintype.card (Equiv.Perm (Fin u)) : ℝ)) *
      (∑ π : Equiv.Perm (Fin u), q (π p1) (π p2))
    = (1 / ((u : ℝ) * ((u : ℝ) - 1))) *
      (∑ i : Fin u, ∑ j : Fin u, if i ≠ j then q i j else 0) := by
  classical
  let fib : Fin u × Fin u → Finset (Equiv.Perm (Fin u)) := fun x =>
    Finset.univ.filter (fun π : Equiv.Perm (Fin u) => π p1 = x.1 ∧ π p2 = x.2)
  have hfib_eq : ∀ x : Fin u × Fin u,
      Finset.univ.filter (fun π : Equiv.Perm (Fin u) => (π p1, π p2) = x) = fib x := by
    intro x
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fib, Prod.ext_iff]
  have hsum_fib : (∑ π : Equiv.Perm (Fin u), q (π p1) (π p2)) =
      ∑ x : Fin u × Fin u, ((fib x).card : ℝ) * q x.1 x.2 := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin u)))
      (fun π : Equiv.Perm (Fin u) => (π p1, π p2)) (fun π => q (π p1) (π p2))]
    apply Finset.sum_congr rfl
    intro x _
    rw [hfib_eq x]
    have hconst : ∀ π ∈ fib x, q (π p1) (π p2) = q x.1 x.2 := by
      intro π hπ
      rw [Finset.mem_filter] at hπ
      rw [← hπ.2.1, ← hπ.2.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hdiag_zero : ∀ x : Fin u × Fin u, x.1 = x.2 → (fib x).card = 0 := by
    intro x hx
    have hempty : fib x = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro π hπ
      rw [Finset.mem_filter] at hπ
      have hpeq : π p1 = π p2 := by rw [hπ.2.1, hπ.2.2, hx]
      exact hp (π.injective hpeq)
    simp [hempty]
  have hNpos : 0 < u := by omega
  let i0 : Fin u := ⟨0, hNpos⟩
  let j0 : Fin u := ⟨1, by omega⟩
  have hij0 : i0 ≠ j0 := by
    intro h
    have := congr_arg Fin.val h
    simp [i0, j0] at this
  have hoff : ∀ x : Fin u × Fin u, x.1 ≠ x.2 →
      ((fib x).card : ℝ) = ((fib (i0, j0)).card : ℝ) := by
    intro x hx
    have hc := card_perm_pair_fiber_eq (p1 := p1) (p2 := p2)
      (i := x.1) (j := x.2) (i' := i0) (j' := j0) hx hij0
    dsimp only [fib]
    exact_mod_cast hc
  have hdiag_off : (∑ x : Fin u × Fin u, ((fib x).card : ℝ)) =
      ((fib (i0, j0)).card : ℝ) * ((u : ℝ) * ((u : ℝ) - 1)) := by
    have h1 : (∑ x : Fin u × Fin u, ((fib x).card : ℝ)) =
        ∑ x : Fin u × Fin u,
          if x.1 ≠ x.2 then ((fib (i0, j0)).card : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x.1 = x.2
      · have hz := hdiag_zero x hx
        simp [hx, hz]
      · simp [hx, hoff x hx]
    rw [h1, Fintype.sum_prod_type, sum_offdiag_fin]
    ring
  have hcardR : (Fintype.card (Equiv.Perm (Fin u)) : ℝ) =
      ((fib (i0, j0)).card : ℝ) * ((u : ℝ) * ((u : ℝ) - 1)) := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun π : Equiv.Perm (Fin u) => (π p1, π p2))
      (s := Finset.univ) (t := Finset.univ)
      (by intro π _; simp)
    rw [Finset.card_univ] at hsum
    have hcardNat : Fintype.card (Equiv.Perm (Fin u)) =
        ∑ x : Fin u × Fin u, (fib x).card := by
      rw [hsum]
      apply Finset.sum_congr rfl
      intro x _
      rw [hfib_eq x]
    have hcast : ((Fintype.card (Equiv.Perm (Fin u)) : ℕ) : ℝ) =
        ∑ x : Fin u × Fin u, ((fib x).card : ℝ) := by
      rw [hcardNat]
      push_cast
      rfl
    rw [hcast, hdiag_off]
  have hpair_sum : (∑ x : Fin u × Fin u, ((fib x).card : ℝ) * q x.1 x.2) =
      ((fib (i0, j0)).card : ℝ) *
        (∑ i : Fin u, ∑ j : Fin u, if i ≠ j then q i j else 0) := by
    have h1 : (∑ x : Fin u × Fin u, ((fib x).card : ℝ) * q x.1 x.2) =
        ∑ x : Fin u × Fin u,
          if x.1 ≠ x.2 then ((fib (i0, j0)).card : ℝ) * q x.1 x.2 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x.1 = x.2
      · have hz := hdiag_zero x hx
        simp [hx, hz]
      · rw [if_pos hx, hoff x hx]
    rw [h1, Fintype.sum_prod_type]
    calc (∑ i : Fin u, ∑ j : Fin u,
          if i ≠ j then ((fib (i0, j0)).card : ℝ) * q i j else 0)
        = ∑ i : Fin u, ∑ j : Fin u,
            ((fib (i0, j0)).card : ℝ) * (if i ≠ j then q i j else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : i ≠ j <;> simp [h]
      _ = ((fib (i0, j0)).card : ℝ) *
            ∑ i : Fin u, ∑ j : Fin u, if i ≠ j then q i j else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
  have hcard_pos : 0 < (Fintype.card (Equiv.Perm (Fin u)) : ℝ) :=
    card_perm_pos (N := u)
  have hu2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hN
  have hden_pos : 0 < (u : ℝ) * ((u : ℝ) - 1) := by nlinarith
  have hcpos : 0 < ((fib (i0, j0)).card : ℝ) := by
    have h := hcardR
    nlinarith [hcard_pos, hden_pos, h]
  rw [hsum_fib, hpair_sum, hcardR]
  field_simp [hcard_pos.ne', hden_pos.ne']

section RoosComplex

variable {u : ℕ}

/-- The rank-two difference square used in Corollary 3.2. -/
def roosH (a : Fin u → Fin u → ℝ) (θ : ℝ) (i j k l : Fin u) : ℝ :=
  (distToInt (θ * (a i k - a j k - a i l + a j l))) ^ 2

def roosS (a : Fin u → Fin u → ℝ) (σ : Equiv.Perm (Fin u)) : ℝ :=
  ∑ k : Fin u, a k (σ k)

def roosPairC (a : Fin u → Fin u → ℝ) (π1 π2 : Equiv.Perm (Fin u))
    (r : Fin (u / 2)) (b : Bool) : ℝ :=
  if b then
    a (π1 (pairPos (roosEquiv u) r false)) (π2 (pairPos (roosEquiv u) r true)) +
      a (π1 (pairPos (roosEquiv u) r true)) (π2 (pairPos (roosEquiv u) r false))
  else
    a (π1 (pairPos (roosEquiv u) r false)) (π2 (pairPos (roosEquiv u) r false)) +
      a (π1 (pairPos (roosEquiv u) r true)) (π2 (pairPos (roosEquiv u) r true))

def roosPairL (a : Fin u → Fin u → ℝ) (π1 π2 : Equiv.Perm (Fin u)) : ℝ :=
  ∑ c : Fin (u - 2 * (u / 2)),
    a (π1 (remPos (roosEquiv u) c)) (π2 (remPos (roosEquiv u) c))

lemma roosS_mul_inv (a : Fin u → Fin u → ℝ) (σ π1 : Equiv.Perm (Fin u)) :
    roosS a (σ * π1⁻¹) = ∑ s : Fin u, a (π1 s) (σ s) := by
  rw [← Equiv.sum_comp π1.symm (fun s : Fin u => a (π1 s) (σ s))]
  unfold roosS
  apply Finset.sum_congr rfl
  intro k _
  simp [Equiv.Perm.inv_def]

lemma roosS_pairSwap_decomp (a : Fin u → Fin u → ℝ)
    (π1 π2 : Equiv.Perm (Fin u)) (ε : Fin (u / 2) → Bool) :
    roosS a (π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹) =
      roosPairL a π1 π2 + ∑ r : Fin (u / 2), roosPairC a π1 π2 r (ε r) := by
  have h1 : roosS a (π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹) =
      ∑ s : Fin u, a (π1 s) (π2 (pairSwapPerm (roosEquiv u) ε s)) := by
    have h := roosS_mul_inv a (π2 * pairSwapPerm (roosEquiv u) ε) π1
    rw [h]
    apply Finset.sum_congr rfl
    intro s _
    rw [Equiv.Perm.mul_apply]
  rw [h1]
  rw [← Equiv.sum_comp (roosEquiv u)
    (fun s : Fin u => a (π1 s) (π2 (pairSwapPerm (roosEquiv u) ε s)))]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hrem : (∑ c : Fin (u - 2 * (u / 2)),
      a (π1 ((roosEquiv u) (Sum.inr c)))
        (π2 (pairSwapPerm (roosEquiv u) ε ((roosEquiv u) (Sum.inr c))))) =
      roosPairL a π1 π2 := by
    unfold roosPairL
    apply Finset.sum_congr rfl
    intro c _
    have hfix : pairSwapPerm (roosEquiv u) ε ((roosEquiv u) (Sum.inr c)) =
        (roosEquiv u) (Sum.inr c) := by
      simpa [remPos] using pairSwapPerm_remPos (roosEquiv u) ε c
    rw [hfix]
    rfl
  rw [hrem]
  conv_lhs => rw [add_comm]
  congr 1
  unfold roosPairC
  apply Finset.sum_congr rfl
  intro r _
  have hp1 : pairPos (roosEquiv u) r false = (roosEquiv u) (Sum.inl (r, false)) := rfl
  have hp2 : pairPos (roosEquiv u) r true = (roosEquiv u) (Sum.inl (r, true)) := rfl
  have htrue : a (π1 ((roosEquiv u) (Sum.inl (r, true))))
      (π2 (pairSwapPerm (roosEquiv u) ε ((roosEquiv u) (Sum.inl (r, true))))) =
      if ε r then
        a (π1 (pairPos (roosEquiv u) r true)) (π2 (pairPos (roosEquiv u) r false))
      else
        a (π1 (pairPos (roosEquiv u) r true)) (π2 (pairPos (roosEquiv u) r true)) := by
    have hb : (if ε r then !true else true) = (if ε r then false else true) := by
      by_cases h : ε r <;> simp [h]
    rw [show pairSwapPerm (roosEquiv u) ε ((roosEquiv u) (Sum.inl (r, true))) =
        pairPos (roosEquiv u) r (if ε r then !true else true) by
      simpa [pairPos] using pairSwapPerm_pairPos (roosEquiv u) ε r true]
    rw [hb]
    by_cases h : ε r <;> simp [h, pairPos]
  have hfalse : a (π1 ((roosEquiv u) (Sum.inl (r, false))))
      (π2 (pairSwapPerm (roosEquiv u) ε ((roosEquiv u) (Sum.inl (r, false))))) =
      if ε r then
        a (π1 (pairPos (roosEquiv u) r false)) (π2 (pairPos (roosEquiv u) r true))
      else
        a (π1 (pairPos (roosEquiv u) r false)) (π2 (pairPos (roosEquiv u) r false)) := by
    have hb : (if ε r then !false else false) = (if ε r then true else false) := by
      by_cases h : ε r <;> simp [h]
    rw [show pairSwapPerm (roosEquiv u) ε ((roosEquiv u) (Sum.inl (r, false))) =
        pairPos (roosEquiv u) r (if ε r then !false else false) by
      simpa [pairPos] using pairSwapPerm_pairPos (roosEquiv u) ε r false]
    rw [hb]
    by_cases h : ε r <;> simp [h, pairPos]
  rw [htrue, hfalse]
  by_cases h : ε r
  · simp [h]
    ring
  · simp [h]
    ring

def roosExpC (θ : ℝ) (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * (θ * x) : ℝ) * Complex.I)

lemma roosExpC_add (θ x y : ℝ) :
    roosExpC θ (x + y) = roosExpC θ x * roosExpC θ y := by
  unfold roosExpC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma roosExpC_sum (θ : ℝ) {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    roosExpC θ (∑ r ∈ s, f r) = ∏ r ∈ s, roosExpC θ (f r) := by
  unfold roosExpC
  rw [← Complex.exp_sum s (fun r => ((2 * Real.pi * (θ * f r) : ℝ) : ℂ) * Complex.I)]
  congr 1
  rw [← Finset.sum_mul]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  have h2 : (2 * (Real.pi : ℂ) * ∑ r ∈ s, (θ : ℂ) * (f r : ℂ)) =
      ∑ r ∈ s, 2 * (Real.pi : ℂ) * ((θ : ℂ) * (f r : ℂ)) := by
    rw [Finset.mul_sum]
  rw [h2]

lemma sum_eps_exp_factor (a : Fin u → Fin u → ℝ) (θ : ℝ)
    (π1 π2 : Equiv.Perm (Fin u)) :
    (∑ ε : Fin (u / 2) → Bool,
      roosExpC θ (roosS a (π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹)))
    = roosExpC θ (roosPairL a π1 π2) *
      ∏ r : Fin (u / 2),
        (Complex.exp ((2 * Real.pi * (θ * roosPairC a π1 π2 r false) : ℝ) * Complex.I) +
         Complex.exp ((2 * Real.pi * (θ * roosPairC a π1 π2 r true) : ℝ) * Complex.I)) := by
  have hterm : ∀ ε : Fin (u / 2) → Bool,
      roosExpC θ (roosS a (π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹)) =
        roosExpC θ (roosPairL a π1 π2) *
          ∏ r : Fin (u / 2),
            roosExpC θ (roosPairC a π1 π2 r (ε r)) := by
    intro ε
    rw [roosS_pairSwap_decomp a π1 π2 ε, roosExpC_add, roosExpC_sum]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hfac : ∀ r : Fin (u / 2),
      (Complex.exp ((2 * Real.pi * (θ * roosPairC a π1 π2 r false) : ℝ) * Complex.I) +
       Complex.exp ((2 * Real.pi * (θ * roosPairC a π1 π2 r true) : ℝ) * Complex.I)) =
      ∑ b : Bool, roosExpC θ (roosPairC a π1 π2 r b) := by
    intro r
    rw [Fintype.sum_bool, add_comm]
    rfl
  simp_rw [hfac]
  rw [← Fintype.prod_sum (κ := fun _ : Fin (u / 2) => Bool)
    (f := fun r b => roosExpC θ (roosPairC a π1 π2 r b))]

lemma norm_eps_sum_le (a : Fin u → Fin u → ℝ) (θ : ℝ)
    (π1 π2 : Equiv.Perm (Fin u)) :
    ‖(∑ ε : Fin (u / 2) → Bool,
      roosExpC θ (roosS a (π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹)))‖ ≤
      (2 : ℝ) ^ (u / 2) * Real.exp (-2 * pairZ (roosH a θ) π2 π1) := by
  rw [sum_eps_exp_factor a θ π1 π2]
  have hLnorm : ‖roosExpC θ (roosPairL a π1 π2)‖ = 1 := by
    unfold roosExpC
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hLnorm, one_mul, norm_prod]
  have hfac_le : ∀ r : Fin (u / 2),
      ‖Complex.exp ((2 * Real.pi * (θ * roosPairC a π1 π2 r false) : ℝ) * Complex.I) +
        Complex.exp ((2 * Real.pi * (θ * roosPairC a π1 π2 r true) : ℝ) * Complex.I)‖ ≤
        2 * Real.exp (-2 * roosH a θ (π1 (pairPos (roosEquiv u) r false))
          (π1 (pairPos (roosEquiv u) r true))
          (π2 (pairPos (roosEquiv u) r false))
          (π2 (pairPos (roosEquiv u) r true))) := by
    intro r
    have h := norm_avg_two_exp_le (roosPairC a π1 π2 r false)
      (roosPairC a π1 π2 r true) θ
    have hdiff : roosPairC a π1 π2 r false - roosPairC a π1 π2 r true =
        a (π1 (pairPos (roosEquiv u) r false)) (π2 (pairPos (roosEquiv u) r false)) -
          a (π1 (pairPos (roosEquiv u) r true)) (π2 (pairPos (roosEquiv u) r false)) -
          a (π1 (pairPos (roosEquiv u) r false)) (π2 (pairPos (roosEquiv u) r true)) +
          a (π1 (pairPos (roosEquiv u) r true)) (π2 (pairPos (roosEquiv u) r true)) := by
      unfold roosPairC
      simp only [if_true, if_false, Bool.false_eq_true]
      ring
    rw [hdiff] at h
    have h2 : ‖Complex.exp ((2 * Real.pi * (θ * roosPairC a π1 π2 r false) : ℝ) * Complex.I) +
        Complex.exp ((2 * Real.pi * (θ * roosPairC a π1 π2 r true) : ℝ) * Complex.I)‖ ≤
        2 * Real.exp (-2 * (distToInt (θ * (roosPairC a π1 π2 r false -
          roosPairC a π1 π2 r true))) ^ 2) := by
      have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
      have hnorm : 2 * ‖(Complex.exp ((2 * Real.pi * (θ * roosPairC a π1 π2 r false) : ℝ) * Complex.I) +
          Complex.exp ((2 * Real.pi * (θ * roosPairC a π1 π2 r true) : ℝ) * Complex.I)) / 2‖ =
          ‖Complex.exp ((2 * Real.pi * (θ * roosPairC a π1 π2 r false) : ℝ) * Complex.I) +
            Complex.exp ((2 * Real.pi * (θ * roosPairC a π1 π2 r true) : ℝ) * Complex.I)‖ := by
        rw [norm_div]
        norm_num
        ring
      rw [hnorm] at hh
      rw [hdiff]
      exact hh
    rw [hdiff] at h2
    simpa [roosH] using h2
  calc (∏ r : Fin (u / 2),
        ‖Complex.exp ((2 * Real.pi * (θ * roosPairC a π1 π2 r false) : ℝ) * Complex.I) +
          Complex.exp ((2 * Real.pi * (θ * roosPairC a π1 π2 r true) : ℝ) * Complex.I)‖)
      ≤ ∏ r : Fin (u / 2),
          2 * Real.exp (-2 * roosH a θ (π1 (pairPos (roosEquiv u) r false))
            (π1 (pairPos (roosEquiv u) r true))
            (π2 (pairPos (roosEquiv u) r false))
            (π2 (pairPos (roosEquiv u) r true))) := by
          apply Finset.prod_le_prod₀
          · intro r _; exact norm_nonneg _
          · intro r _; exact hfac_le r
    _ = (∏ _r : Fin (u / 2), (2 : ℝ)) * ∏ r : Fin (u / 2),
          Real.exp (-2 * roosH a θ (π1 (pairPos (roosEquiv u) r false))
            (π1 (pairPos (roosEquiv u) r true))
            (π2 (pairPos (roosEquiv u) r false))
            (π2 (pairPos (roosEquiv u) r true))) := by
          rw [Finset.prod_mul_distrib]
    _ = (2 : ℝ) ^ (u / 2) * Real.exp (-2 * pairZ (roosH a θ) π2 π1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          rw [← Real.exp_sum]
          congr 1
          have hZ : pairZ (roosH a θ) π2 π1 =
              ∑ r : Fin (u / 2), roosH a θ (π1 (pairPos (roosEquiv u) r false))
                (π1 (pairPos (roosEquiv u) r true))
                (π2 (pairPos (roosEquiv u) r false))
                (π2 (pairPos (roosEquiv u) r true)) := rfl
          rw [hZ, Finset.mul_sum]

lemma roosExpC_eq (θ x : ℝ) :
    roosExpC θ x = Complex.exp (2 * Real.pi * Complex.I * (θ * x)) := by
  unfold roosExpC
  congr 1
  push_cast
  ring

lemma sum_triple_eq (a : Fin u → Fin u → ℝ) (θ : ℝ) :
    (∑ π1 : Equiv.Perm (Fin u), ∑ π2 : Equiv.Perm (Fin u),
      ∑ ε : Fin (u / 2) → Bool,
        Complex.exp (2 * Real.pi * Complex.I *
          (θ * roosS a (π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹))))
    = (Fintype.card (Equiv.Perm (Fin u)) : ℂ) * (2 : ℂ) ^ (u / 2) *
      ∑ σ : Equiv.Perm (Fin u),
        Complex.exp (2 * Real.pi * Complex.I * (θ * roosS a σ)) := by
  classical
  let F : Equiv.Perm (Fin u) → ℂ := fun σ =>
    Complex.exp (2 * Real.pi * Complex.I * (θ * roosS a σ))
  have hinner : ∀ (π1 : Equiv.Perm (Fin u)) (ε : Fin (u / 2) → Bool),
      (∑ π2 : Equiv.Perm (Fin u),
        F (π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹)) =
      ∑ σ : Equiv.Perm (Fin u), F σ := by
    intro π1 ε
    let equ : Equiv.Perm (Equiv.Perm (Fin u)) :=
      Equiv.mulRight (pairSwapPerm (roosEquiv u) ε * π1⁻¹)
    have h := Equiv.sum_comp equ F
    have harg : ∀ π2 : Equiv.Perm (Fin u),
        equ π2 = π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹ := by
      intro π2
      simp [equ, mul_assoc]
    calc (∑ π2 : Equiv.Perm (Fin u),
          F (π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹))
        = ∑ π2 : Equiv.Perm (Fin u), F (equ π2) := by
          apply Finset.sum_congr rfl
          intro π2 _
          rw [harg π2]
      _ = ∑ σ : Equiv.Perm (Fin u), F σ := h
  calc (∑ π1 : Equiv.Perm (Fin u), ∑ π2 : Equiv.Perm (Fin u),
        ∑ ε : Fin (u / 2) → Bool,
          Complex.exp (2 * Real.pi * Complex.I *
            (θ * roosS a (π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹))))
      = ∑ π1 : Equiv.Perm (Fin u), ∑ ε : Fin (u / 2) → Bool,
          ∑ π2 : Equiv.Perm (Fin u),
            F (π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹) := by
          apply Finset.sum_congr rfl
          intro π1 _
          rw [Finset.sum_comm]
    _ = ∑ π1 : Equiv.Perm (Fin u), ∑ ε : Fin (u / 2) → Bool,
          ∑ σ : Equiv.Perm (Fin u), F σ := by
          apply Finset.sum_congr rfl
          intro π1 _
          apply Finset.sum_congr rfl
          intro ε _
          exact hinner π1 ε
    _ = (Fintype.card (Equiv.Perm (Fin u)) : ℂ) * (2 : ℂ) ^ (u / 2) *
          ∑ σ : Equiv.Perm (Fin u), F σ := by
          have hcard : (Fintype.card (Fin (u / 2) → Bool) : ℂ) = (2 : ℂ) ^ (u / 2) := by
            rw [Fintype.card_fun]
            simp
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          rw [hcard]
          ring

lemma norm_sum_sigma_le (a : Fin u → Fin u → ℝ) (θ : ℝ) :
    ‖(∑ σ : Equiv.Perm (Fin u),
        Complex.exp (2 * Real.pi * Complex.I * (θ * roosS a σ)))‖ ≤
      (1 / (Fintype.card (Equiv.Perm (Fin u)) : ℝ)) *
        ∑ π1 : Equiv.Perm (Fin u), ∑ π2 : Equiv.Perm (Fin u),
          Real.exp (-2 * pairZ (roosH a θ) π2 π1) := by
  classical
  let Cnat : ℕ := Fintype.card (Equiv.Perm (Fin u))
  let C : ℝ := (Cnat : ℝ)
  let Cc : ℂ := (Cnat : ℂ)
  let S : ℂ := ∑ σ : Equiv.Perm (Fin u),
    Complex.exp (2 * Real.pi * Complex.I * (θ * roosS a σ))
  let T : ℂ := ∑ π1 : Equiv.Perm (Fin u), ∑ π2 : Equiv.Perm (Fin u),
    ∑ ε : Fin (u / 2) → Bool,
      Complex.exp (2 * Real.pi * Complex.I *
        (θ * roosS a (π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹)))
  have hT_eq : T = Cc * (2 : ℂ) ^ (u / 2) * S := by
    dsimp only [T, S, Cc, Cnat]
    exact sum_triple_eq a θ
  have hCpos : 0 < C := by
    dsimp only [C, Cnat]
    exact card_perm_pos (N := u)
  have h2pos : 0 < (2 : ℝ) ^ (u / 2) := by positivity
  have hCnorm : ‖Cc‖ = C := by
    dsimp only [Cc, C]
    exact Complex.norm_natCast Cnat
  have h2norm : ‖((2 : ℂ) ^ (u / 2))‖ = (2 : ℝ) ^ (u / 2) := by
    rw [norm_pow]
    norm_num
  have hnormT : ‖T‖ = C * (2 : ℝ) ^ (u / 2) * ‖S‖ := by
    rw [hT_eq, norm_mul, norm_mul, hCnorm, h2norm]
  have hstep : ‖T‖ ≤ ∑ π1 : Equiv.Perm (Fin u), ∑ π2 : Equiv.Perm (Fin u),
      ‖∑ ε : Fin (u / 2) → Bool,
        Complex.exp (2 * Real.pi * Complex.I *
          (θ * roosS a (π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹)))‖ := by
    dsimp only [T]
    calc ‖∑ π1 : Equiv.Perm (Fin u), ∑ π2 : Equiv.Perm (Fin u),
          ∑ ε : Fin (u / 2) → Bool,
            Complex.exp (2 * Real.pi * Complex.I *
              (θ * roosS a (π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹)))‖
        ≤ ∑ π1 : Equiv.Perm (Fin u),
            ‖∑ π2 : Equiv.Perm (Fin u), ∑ ε : Fin (u / 2) → Bool,
              Complex.exp (2 * Real.pi * Complex.I *
                (θ * roosS a (π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ π1 : Equiv.Perm (Fin u), ∑ π2 : Equiv.Perm (Fin u),
            ‖∑ ε : Fin (u / 2) → Bool,
              Complex.exp (2 * Real.pi * Complex.I *
                (θ * roosS a (π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹)))‖ := by
          apply Finset.sum_le_sum
          intro π1 _
          exact norm_sum_le _ _
  have hbound : ‖T‖ ≤ (2 : ℝ) ^ (u / 2) *
      ∑ π1 : Equiv.Perm (Fin u), ∑ π2 : Equiv.Perm (Fin u),
        Real.exp (-2 * pairZ (roosH a θ) π2 π1) := by
    calc ‖T‖
        ≤ ∑ π1 : Equiv.Perm (Fin u), ∑ π2 : Equiv.Perm (Fin u),
            ‖∑ ε : Fin (u / 2) → Bool,
              Complex.exp (2 * Real.pi * Complex.I *
                (θ * roosS a (π2 * pairSwapPerm (roosEquiv u) ε * π1⁻¹)))‖ := hstep
        _ ≤ ∑ π1 : Equiv.Perm (Fin u), ∑ π2 : Equiv.Perm (Fin u),
            (2 : ℝ) ^ (u / 2) * Real.exp (-2 * pairZ (roosH a θ) π2 π1) := by
          apply Finset.sum_le_sum
          intro π1 _
          apply Finset.sum_le_sum
          intro π2 _
          have h := norm_eps_sum_le a θ π1 π2
          simpa only [roosExpC_eq] using h
        _ = (2 : ℝ) ^ (u / 2) *
            ∑ π1 : Equiv.Perm (Fin u), ∑ π2 : Equiv.Perm (Fin u),
              Real.exp (-2 * pairZ (roosH a θ) π2 π1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro π1 _
          rw [Finset.mul_sum]
  have hmain : C * (2 : ℝ) ^ (u / 2) * ‖S‖ ≤ (2 : ℝ) ^ (u / 2) *
      ∑ π1 : Equiv.Perm (Fin u), ∑ π2 : Equiv.Perm (Fin u),
        Real.exp (-2 * pairZ (roosH a θ) π2 π1) := by
    rw [← hnormT]
    exact hbound
  have hrewrite : (2 : ℝ) ^ (u / 2) *
      ∑ π1 : Equiv.Perm (Fin u), ∑ π2 : Equiv.Perm (Fin u),
        Real.exp (-2 * pairZ (roosH a θ) π2 π1) =
      C * (2 : ℝ) ^ (u / 2) *
        ((1 / C) * ∑ π1 : Equiv.Perm (Fin u), ∑ π2 : Equiv.Perm (Fin u),
          Real.exp (-2 * pairZ (roosH a θ) π2 π1)) := by
    field_simp [hCpos.ne']
  rw [hrewrite] at hmain
  have hfinal := le_of_mul_le_mul_left hmain (mul_pos hCpos h2pos)
  simpa only [S] using hfinal

lemma roosH_nonneg (a : Fin u → Fin u → ℝ) (θ : ℝ) (i j k l : Fin u) :
    0 ≤ roosH a θ i j k l := by
  unfold roosH
  exact sq_nonneg _

lemma roosH_le (a : Fin u → Fin u → ℝ) (θ : ℝ) (i j k l : Fin u) :
    roosH a θ i j k l ≤ 1 / 4 := by
  unfold roosH
  have h0 : 0 ≤ distToInt (θ * (a i k - a j k - a i l + a j l)) := distToInt_nonneg _
  have h1 : distToInt (θ * (a i k - a j k - a i l + a j l)) ≤ 1 / 2 := distToInt_le_half _
  nlinarith [sq_nonneg (distToInt (θ * (a i k - a j k - a i l + a j l)))]

lemma roosH_symm_row (a : Fin u → Fin u → ℝ) (θ : ℝ) (i j k l : Fin u) :
    roosH a θ i j k l = roosH a θ j i k l := by
  unfold roosH
  have h : a j k - a i k - a j l + a i l =
      -(a i k - a j k - a i l + a j l) := by ring
  rw [h, mul_neg, distToInt_neg]

lemma roosH_symm_col (a : Fin u → Fin u → ℝ) (θ : ℝ) (i j k l : Fin u) :
    roosH a θ i j k l = roosH a θ i j l k := by
  unfold roosH
  have h : a i l - a j l - a i k + a j k =
      -(a i k - a j k - a i l + a j l) := by ring
  rw [h, mul_neg, distToInt_neg]

lemma roosH_row_eq_zero (a : Fin u → Fin u → ℝ) (θ : ℝ) (i k l : Fin u) :
    roosH a θ i i k l = 0 := by
  unfold roosH
  simp [distToInt]

lemma roosH_col_eq_zero (a : Fin u → Fin u → ℝ) (θ : ℝ) (i j k : Fin u) :
    roosH a θ i j k k = 0 := by
  unfold roosH
  simp [distToInt]

/-- The averaged kernel used for the second application of Theorem 3.1. -/
def roosG2 (a : Fin u → Fin u → ℝ) (θ : ℝ) (i j _k _l : Fin u) : ℝ :=
  (1 / ((u : ℝ) * ((u : ℝ) - 1))) *
    ∑ x : Fin u, ∑ y : Fin u, if x ≠ y then roosH a θ x y i j else 0

lemma roosG2_nonneg (hN : 2 ≤ u) (a : Fin u → Fin u → ℝ) (θ : ℝ)
    (i j k l : Fin u) : 0 ≤ roosG2 a θ i j k l := by
  unfold roosG2
  have hu2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hN
  have hden : 0 < (u : ℝ) * ((u : ℝ) - 1) := by nlinarith
  apply mul_nonneg (div_nonneg zero_le_one hden.le)
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  by_cases hxy : x ≠ y
  · simp only [if_pos hxy]
    exact roosH_nonneg a θ x y i j
  · simp [hxy]

lemma roosG2_le (hN : 2 ≤ u) (a : Fin u → Fin u → ℝ) (θ : ℝ)
    (i j k l : Fin u) : roosG2 a θ i j k l ≤ 1 / 4 := by
  unfold roosG2
  have hu2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hN
  have hden : 0 < (u : ℝ) * ((u : ℝ) - 1) := by nlinarith
  have hsumle : (∑ x : Fin u, ∑ y : Fin u,
        if x ≠ y then roosH a θ x y i j else 0) ≤
      ∑ x : Fin u, ∑ y : Fin u, if x ≠ y then (1 / 4 : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    by_cases hxy : x ≠ y
    · simp only [if_pos hxy]
      exact roosH_le a θ x y i j
    · simp [hxy]
  have hsumval : (∑ x : Fin u, ∑ y : Fin u, if x ≠ y then (1 / 4 : ℝ) else 0) =
      (u : ℝ) * ((u : ℝ) - 1) * (1 / 4) := sum_offdiag_fin u (1 / 4)
  have h1 := mul_le_mul_of_nonneg_left hsumle (one_div_pos.mpr hden).le
  calc (1 / ((u : ℝ) * ((u : ℝ) - 1))) *
        (∑ x : Fin u, ∑ y : Fin u, if x ≠ y then roosH a θ x y i j else 0)
      ≤ (1 / ((u : ℝ) * ((u : ℝ) - 1))) *
          ((u : ℝ) * ((u : ℝ) - 1) * (1 / 4)) := by
        simpa only [hsumval] using h1
    _ = 1 / 4 := by
        have hu1 : (u : ℝ) - 1 ≠ 0 := by nlinarith
        field_simp [hden.ne', hu1]

lemma roosG2_symm_row (a : Fin u → Fin u → ℝ) (θ : ℝ) (i j k l : Fin u) :
    roosG2 a θ i j k l = roosG2 a θ j i k l := by
  unfold roosG2
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : x ≠ y
  · simp only [if_pos hxy]
    exact roosH_symm_col a θ x y i j
  · simp [hxy]

lemma sum_offdiag_col_eq_total (a : Fin u → Fin u → ℝ) (θ : ℝ) (i j : Fin u) :
    (∑ k : Fin u, ∑ l : Fin u, if k ≠ l then roosH a θ i j k l else 0) =
      ∑ k : Fin u, ∑ l : Fin u, roosH a θ i j k l := by
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  by_cases hkl : k = l
  · subst hkl
    rw [if_neg (by simp)]
    symm
    exact roosH_col_eq_zero a θ i j k
  · rw [if_pos hkl]

lemma sum_offdiag_roosH_eq_total (a : Fin u → Fin u → ℝ) (θ : ℝ) :
    (∑ i : Fin u, ∑ j : Fin u,
        if i ≠ j then ∑ k : Fin u, ∑ l : Fin u, roosH a θ i j k l else 0) =
      ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u, roosH a θ i j k l := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst hij
    rw [if_neg (by simp)]
    symm
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro l _
    exact roosH_row_eq_zero a θ i k l
  · rw [if_pos hij]

lemma sum_offdiag_row_eq_total (a : Fin u → Fin u → ℝ) (θ : ℝ) (k l : Fin u) :
    (∑ i : Fin u, ∑ j : Fin u, if i ≠ j then roosH a θ i j k l else 0) =
      ∑ i : Fin u, ∑ j : Fin u, roosH a θ i j k l := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst hij
    rw [if_neg (by simp)]
    symm
    exact roosH_row_eq_zero a θ i k l
  · rw [if_pos hij]

lemma sum_offdiag_roosH_eq_total_swap (a : Fin u → Fin u → ℝ) (θ : ℝ) :
    (∑ k : Fin u, ∑ l : Fin u,
        if k ≠ l then ∑ i : Fin u, ∑ j : Fin u,
          if i ≠ j then roosH a θ i j k l else 0 else 0) =
      ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u, roosH a θ i j k l := by
  have h1 : (∑ k : Fin u, ∑ l : Fin u,
      if k ≠ l then ∑ i : Fin u, ∑ j : Fin u,
        if i ≠ j then roosH a θ i j k l else 0 else 0) =
      ∑ k : Fin u, ∑ l : Fin u,
        ∑ i : Fin u, ∑ j : Fin u, roosH a θ i j k l := by
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    by_cases hkl : k = l
    · subst hkl
      rw [if_neg (by simp)]
      symm
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      exact roosH_col_eq_zero a θ i j k
    · rw [if_pos hkl, sum_offdiag_row_eq_total a θ k l]
  rw [h1]
  calc (∑ k : Fin u, ∑ l : Fin u, ∑ i : Fin u, ∑ j : Fin u, roosH a θ i j k l)
      = ∑ k : Fin u, ∑ i : Fin u, ∑ l : Fin u, ∑ j : Fin u,
          roosH a θ i j k l := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
    _ = ∑ i : Fin u, ∑ k : Fin u, ∑ l : Fin u, ∑ j : Fin u,
          roosH a θ i j k l := by rw [Finset.sum_comm]
    _ = ∑ i : Fin u, ∑ k : Fin u, ∑ j : Fin u, ∑ l : Fin u,
          roosH a θ i j k l := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
    _ = ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
          roosH a θ i j k l := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]

lemma avg_row_pairZ_eq_g2 (hN : 2 ≤ u) (a : Fin u → Fin u → ℝ) (θ : ℝ)
    (π2 dummy : Equiv.Perm (Fin u)) :
    (1 / (Fintype.card (Equiv.Perm (Fin u)) : ℝ)) *
      (∑ π1 : Equiv.Perm (Fin u), pairZ (roosH a θ) π2 π1)
    = pairZ (roosG2 a θ) dummy π2 := by
  classical
  unfold pairZ
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hp : pairPos (roosEquiv u) r false ≠ pairPos (roosEquiv u) r true := by
    intro h
    exact Bool.false_ne_true (pairPos_injective h).2
  have h := avg_perm_pair_eq (u := u) hN hp
    (fun x y => roosH a θ x y
      (π2 (pairPos (roosEquiv u) r false))
      (π2 (pairPos (roosEquiv u) r true)))
  simpa only [roosG2] using h

lemma avg_pi2_g2_eq (hN : 2 ≤ u) (a : Fin u → Fin u → ℝ) (θ : ℝ)
    (dummy : Equiv.Perm (Fin u)) :
    (1 / (Fintype.card (Equiv.Perm (Fin u)) : ℝ)) *
      (∑ π2 : Equiv.Perm (Fin u), pairZ (roosG2 a θ) dummy π2) =
      (((u / 2 : ℕ) : ℝ) / (((u : ℝ) * ((u : ℝ) - 1)) ^ 2)) *
        (∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u, roosH a θ i j k l) := by
  classical
  let den : ℝ := (u : ℝ) * ((u : ℝ) - 1)
  have hu2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hN
  have hden : 0 < den := by dsimp only [den]; nlinarith
  have hCpos : 0 < (Fintype.card (Equiv.Perm (Fin u)) : ℝ) := card_perm_pos (N := u)
  unfold pairZ roosG2
  rw [Finset.sum_comm]
  have hterm : ∀ r : Fin (u / 2),
      (1 / (Fintype.card (Equiv.Perm (Fin u)) : ℝ)) *
        (∑ π2 : Equiv.Perm (Fin u),
          (1 / den) * ∑ x : Fin u, ∑ y : Fin u,
            if x ≠ y then roosH a θ x y
              (π2 (pairPos (roosEquiv u) r false))
              (π2 (pairPos (roosEquiv u) r true)) else 0)
      = (1 / den) * ((1 / den) * ∑ k : Fin u, ∑ l : Fin u,
          if k ≠ l then ∑ i : Fin u, ∑ j : Fin u,
            if i ≠ j then roosH a θ i j k l else 0 else 0) := by
    intro r
    have hp : pairPos (roosEquiv u) r false ≠ pairPos (roosEquiv u) r true := by
      intro h
      exact Bool.false_ne_true (pairPos_injective h).2
    have h := avg_perm_pair_eq (u := u) hN hp
      (fun k l => ∑ x : Fin u, ∑ y : Fin u,
        if x ≠ y then roosH a θ x y k l else 0)
    calc (1 / (Fintype.card (Equiv.Perm (Fin u)) : ℝ)) *
          (∑ π2 : Equiv.Perm (Fin u),
            (1 / den) * ∑ x : Fin u, ∑ y : Fin u,
              if x ≠ y then roosH a θ x y
                (π2 (pairPos (roosEquiv u) r false))
                (π2 (pairPos (roosEquiv u) r true)) else 0)
        = (1 / (Fintype.card (Equiv.Perm (Fin u)) : ℝ)) *
            ((1 / den) * ∑ π2 : Equiv.Perm (Fin u),
              ∑ x : Fin u, ∑ y : Fin u,
                if x ≠ y then roosH a θ x y
                  (π2 (pairPos (roosEquiv u) r false))
                  (π2 (pairPos (roosEquiv u) r true)) else 0) := by
          congr 1
          rw [Finset.mul_sum]
      _ = (1 / den) * ((1 / (Fintype.card (Equiv.Perm (Fin u)) : ℝ)) *
            ∑ π2 : Equiv.Perm (Fin u),
              ∑ x : Fin u, ∑ y : Fin u,
                if x ≠ y then roosH a θ x y
                  (π2 (pairPos (roosEquiv u) r false))
                  (π2 (pairPos (roosEquiv u) r true)) else 0) := by ring
      _ = (1 / den) * ((1 / den) * ∑ k : Fin u, ∑ l : Fin u,
            if k ≠ l then ∑ i : Fin u, ∑ j : Fin u,
              if i ≠ j then roosH a θ i j k l else 0 else 0) := by
          rw [h]
  nth_rw 1 [Finset.mul_sum]
  have hsum : (∑ r : Fin (u / 2),
      (1 / (Fintype.card (Equiv.Perm (Fin u)) : ℝ)) *
        (∑ π2 : Equiv.Perm (Fin u),
          (1 / den) * ∑ x : Fin u, ∑ y : Fin u,
            if x ≠ y then roosH a θ x y
              (π2 (pairPos (roosEquiv u) r false))
              (π2 (pairPos (roosEquiv u) r true)) else 0)) =
      ∑ r : Fin (u / 2),
        (1 / den) * ((1 / den) * ∑ k : Fin u, ∑ l : Fin u,
          if k ≠ l then ∑ i : Fin u, ∑ j : Fin u,
            if i ≠ j then roosH a θ i j k l else 0 else 0) := by
    apply Finset.sum_congr rfl
    intro r _
    exact hterm r
  rw [hsum]
  rw [sum_offdiag_roosH_eq_total_swap a θ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [den]
  field_simp [hden.ne']

lemma pair_mgf_bound (hN : 2 ≤ u)
    (g : Fin u → Fin u → Fin u → Fin u → ℝ)
    (hg_symm : ∀ i j k l, g i j k l = g j i k l)
    (hg_nonneg : ∀ i j k l, 0 ≤ g i j k l)
    (hg_le : ∀ i j k l, g i j k l ≤ 1 / 4)
    (fixed : Equiv.Perm (Fin u)) (lam : ℝ) (hlam : 0 < lam) :
    (∑ π : Equiv.Perm (Fin u), Real.exp (-lam * pairZ g fixed π)) /
        (Fintype.card (Equiv.Perm (Fin u)) : ℝ) ≤
      Real.exp (-(lam * Real.exp (-(2 * 2 * (Real.exp (lam * (1 / 2)) - 1))) *
        ((∑ π : Equiv.Perm (Fin u), pairZ g fixed π) /
          (Fintype.card (Equiv.Perm (Fin u)) : ℝ)))) := by
  have hjump : ∀ (σ : Equiv.Perm (Fin u)) (i j : Fin u),
      pairZ g fixed σ - pairZ g fixed (σ * Equiv.swap i j) ≤ 1 / 2 :=
    fun σ i j => pairZ_jump_le g (1 / 4) (1 / 2) hg_symm hg_nonneg hg_le
      (by norm_num) (by norm_num) fixed σ i j
  have hw_nonneg : ∀ (σ : Equiv.Perm (Fin u)) (t : Fin u),
      0 ≤ pairW g fixed σ t :=
    fun σ t => pairW_nonneg g hg_nonneg fixed σ t
  have hw_sum : ∀ σ : Equiv.Perm (Fin u),
      (∑ t : Fin u, pairW g fixed σ t) ≤ 2 * pairZ g fixed σ :=
    fun σ => le_of_eq (pairW_sum g fixed σ)
  have hw_jump : ∀ (σ : Equiv.Perm (Fin u)) (i j : Fin u),
      max 0 (pairZ g fixed σ - pairZ g fixed (σ * Equiv.swap i j)) ≤
        pairW g fixed σ i + pairW g fixed σ j :=
    fun σ i j => pairZ_W_jump g hg_symm hg_nonneg fixed σ i j
  have h := theorem_3_1_perm_self_bounded_mgf
    (N := u) hN (fun π : Equiv.Perm (Fin u) => pairZ g fixed π)
    (fun σ => pairZ_nonneg g hg_nonneg fixed σ)
    2 (1 / 2) (by norm_num) (by norm_num) hjump
    (fun σ t => pairW g fixed σ t) hw_nonneg hw_sum hw_jump lam hlam
  simpa using h

lemma two_mul_div_ge_pred (u : ℕ) : u - 1 ≤ 2 * (u / 2) := by
  have h1 := Nat.div_add_mod u 2
  have h2 := Nat.mod_lt u (by norm_num : 0 < 2)
  omega

end RoosComplex

end RoosAverage

section RoosFinal

lemma roos_factor_le {u : ℕ} (hN : 2 ≤ u) :
    (1 / (4 * (u : ℝ) ^ 3)) ≤
      (((u / 2 : ℕ) : ℝ) / (((u : ℝ) * ((u : ℝ) - 1)) ^ 2)) := by
  have hu2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hN
  have hdenr : 0 < (u : ℝ) * ((u : ℝ) - 1) := by nlinarith
  have hnat := two_mul_div_ge_pred u
  have hcast : ((u - 1 : ℕ) : ℝ) ≤ ((2 * (u / 2) : ℕ) : ℝ) := by exact_mod_cast hnat
  have h1u : 1 ≤ u := by omega
  have hcast' : (u : ℝ) - 1 ≤ 2 * ((u / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub h1u] at hcast
    push_cast at hcast
    linarith
  have hmain : ((u : ℝ) * ((u : ℝ) - 1)) ^ 2 ≤
      4 * (u : ℝ) ^ 3 * ((u / 2 : ℕ) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hcast'
      (show 0 ≤ 2 * (u : ℝ) ^ 3 by positivity)
    have hu1nonneg : 0 ≤ (u : ℝ) - 1 := by linarith
    have hsq : ((u : ℝ) - 1) ^ 2 ≤ 2 * (u : ℝ) * ((u : ℝ) - 1) := by
      nlinarith [hu1nonneg, hu2]
    have hsq2 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (u : ℝ) ^ 2 by positivity)
    have hleft : ((u : ℝ) * ((u : ℝ) - 1)) ^ 2 =
        (u : ℝ) ^ 2 * ((u : ℝ) - 1) ^ 2 := by ring
    have hright : 2 * (u : ℝ) ^ 3 * ((u : ℝ) - 1) =
        (u : ℝ) ^ 2 * (2 * (u : ℝ) * ((u : ℝ) - 1)) := by ring
    rw [hleft]
    have hmul' : 2 * (u : ℝ) ^ 3 * ((u : ℝ) - 1) ≤
        4 * (u : ℝ) ^ 3 * ((u / 2 : ℕ) : ℝ) := by
      calc 2 * (u : ℝ) ^ 3 * ((u : ℝ) - 1)
          ≤ 2 * (u : ℝ) ^ 3 * (2 * ((u / 2 : ℕ) : ℝ)) := hmul
        _ = 4 * (u : ℝ) ^ 3 * ((u / 2 : ℕ) : ℝ) := by ring
    have hstep : (u : ℝ) ^ 2 * ((u : ℝ) - 1) ^ 2 ≤
        2 * (u : ℝ) ^ 3 * ((u : ℝ) - 1) := by
      rw [hright]
      exact hsq2
    exact le_trans hstep hmul'
  rw [div_le_div_iff₀ (by positivity : 0 < 4 * (u : ℝ) ^ 3)
    (by positivity : 0 < ((u : ℝ) * ((u : ℝ) - 1)) ^ 2)]
  nlinarith [hmain]

theorem corollary_3_2_roos_weak_zero_axiom :
    ∃ c_R : ℝ, 0 < c_R ∧
      ∀ (u : ℕ), 2 ≤ u →
        ∀ (a : Fin u → Fin u → ℝ) (θ : ℝ),
          ‖(∑ σ : Equiv.Perm (Fin u),
              Complex.exp (2 * Real.pi * Complex.I *
                (θ * ∑ k : Fin u, a k (σ k)))) /
            (Fintype.card (Equiv.Perm (Fin u)) : ℂ)‖ ≤
            Real.exp (-c_R / ((u : ℝ) ^ 3) *
              ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
                (distToInt (θ * (a i k - a j k - a i l + a j l))) ^ 2) := by
  classical
  let κ1 : ℝ := (1 / 2) * Real.exp (-(2 * 2 * (Real.exp ((1 / 2) * (1 / 2)) - 1)))
  let κ2 : ℝ := κ1 * Real.exp (-(2 * 2 * (Real.exp (κ1 * (1 / 2)) - 1)))
  have hκ1pos : 0 < κ1 := by dsimp only [κ1]; positivity
  have hκ2pos : 0 < κ2 := mul_pos hκ1pos (Real.exp_pos _)
  refine ⟨κ2 / 4, by linarith, ?_⟩
  intro u hN a θ
  let C : ℝ := (Fintype.card (Equiv.Perm (Fin u)) : ℝ)
  have hCpos : 0 < C := by
    dsimp only [C]
    exact card_perm_pos (N := u)
  let Hsum : ℝ := ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
    roosH a θ i j k l
  have hHnonneg : 0 ≤ Hsum := by
    dsimp only [Hsum]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    apply Finset.sum_nonneg
    intro k _
    apply Finset.sum_nonneg
    intro l _
    exact roosH_nonneg a θ i j k l
  let dummy : Equiv.Perm (Fin u) := 1
  have hfirst : ∀ π2 : Equiv.Perm (Fin u),
      (∑ π1 : Equiv.Perm (Fin u),
          Real.exp (-2 * pairZ (roosH a θ) π2 π1)) / C ≤
        Real.exp (-(κ1 * pairZ (roosG2 a θ) dummy π2)) := by
    intro π2
    have hm := pair_mgf_bound hN (roosH a θ) (roosH_symm_row a θ)
      (roosH_nonneg a θ) (roosH_le a θ) π2 (1 / 2) (by norm_num)
    have hm1 : (∑ π1 : Equiv.Perm (Fin u),
        Real.exp (-(1 / 2) * pairZ (roosH a θ) π2 π1)) / C ≤
        Real.exp (-(κ1 * ((∑ π1 : Equiv.Perm (Fin u),
          pairZ (roosH a θ) π2 π1) / C))) := by
      simpa only [κ1] using hm
    have hpoint : ∀ π1 : Equiv.Perm (Fin u),
        Real.exp (-2 * pairZ (roosH a θ) π2 π1) ≤
          Real.exp (-(1 / 2) * pairZ (roosH a θ) π2 π1) := by
      intro π1
      apply Real.exp_le_exp.mpr
      have := pairZ_nonneg (roosH a θ) (roosH_nonneg a θ) π2 π1
      linarith
    have hsumle : (∑ π1 : Equiv.Perm (Fin u),
        Real.exp (-2 * pairZ (roosH a θ) π2 π1)) / C ≤
        (∑ π1 : Equiv.Perm (Fin u),
          Real.exp (-(1 / 2) * pairZ (roosH a θ) π2 π1)) / C := by
      apply div_le_div_of_nonneg_right _ hCpos.le
      exact Finset.sum_le_sum (fun π1 _ => hpoint π1)
    have hmu := avg_row_pairZ_eq_g2 hN a θ π2 dummy
    have hmu' : ((∑ π1 : Equiv.Perm (Fin u),
        pairZ (roosH a θ) π2 π1) / C) =
        pairZ (roosG2 a θ) dummy π2 := by
      simpa [div_eq_inv_mul] using hmu
    exact le_trans hsumle (by rwa [hmu'] at hm1)
  have hsecond : (∑ π2 : Equiv.Perm (Fin u),
        Real.exp (-(κ1 * pairZ (roosG2 a θ) dummy π2))) / C ≤
      Real.exp (-(κ2 * ((∑ π2 : Equiv.Perm (Fin u),
        pairZ (roosG2 a θ) dummy π2) / C))) := by
    have hm := pair_mgf_bound hN (roosG2 a θ) (roosG2_symm_row a θ)
      (roosG2_nonneg hN a θ) (roosG2_le hN a θ) dummy κ1 hκ1pos
    simpa only [κ2, C, neg_mul] using hm
  have hcomb : (1 / C) * ((∑ π1 : Equiv.Perm (Fin u),
        ∑ π2 : Equiv.Perm (Fin u),
          Real.exp (-2 * pairZ (roosH a θ) π2 π1)) / C) ≤
      Real.exp (-(κ2 * ((∑ π2 : Equiv.Perm (Fin u),
        pairZ (roosG2 a θ) dummy π2) / C))) := by
    have hswap : (∑ π1 : Equiv.Perm (Fin u), ∑ π2 : Equiv.Perm (Fin u),
        Real.exp (-2 * pairZ (roosH a θ) π2 π1)) =
        ∑ π2 : Equiv.Perm (Fin u), ∑ π1 : Equiv.Perm (Fin u),
          Real.exp (-2 * pairZ (roosH a θ) π2 π1) := Finset.sum_comm
    rw [hswap]
    calc (1 / C) * ((∑ π2 : Equiv.Perm (Fin u),
          ∑ π1 : Equiv.Perm (Fin u),
            Real.exp (-2 * pairZ (roosH a θ) π2 π1)) / C)
        = (1 / C) * ∑ π2 : Equiv.Perm (Fin u),
            ((∑ π1 : Equiv.Perm (Fin u),
              Real.exp (-2 * pairZ (roosH a θ) π2 π1)) / C) := by
          congr 1
          rw [Finset.sum_div]
      _ ≤ (1 / C) * ∑ π2 : Equiv.Perm (Fin u),
            Real.exp (-(κ1 * pairZ (roosG2 a θ) dummy π2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro π2 _
          exact hfirst π2
      _ = (∑ π2 : Equiv.Perm (Fin u),
            Real.exp (-(κ1 * pairZ (roosG2 a θ) dummy π2))) / C := by
          rw [div_eq_inv_mul]
          ring
      _ ≤ Real.exp (-(κ2 * ((∑ π2 : Equiv.Perm (Fin u),
            pairZ (roosG2 a θ) dummy π2) / C))) := hsecond
  have hE : ((∑ π2 : Equiv.Perm (Fin u),
        pairZ (roosG2 a θ) dummy π2) / C) =
      (((u / 2 : ℕ) : ℝ) / (((u : ℝ) * ((u : ℝ) - 1)) ^ 2)) * Hsum := by
    have h := avg_pi2_g2_eq hN a θ dummy
    simpa [C, Hsum, div_eq_inv_mul] using h
  have hlower : (1 / (4 * (u : ℝ) ^ 3)) * Hsum ≤
      ((∑ π2 : Equiv.Perm (Fin u),
        pairZ (roosG2 a θ) dummy π2) / C) := by
    rw [hE]
    exact mul_le_mul_of_nonneg_right (roos_factor_le hN) hHnonneg
  have hExp_le : Real.exp (-(κ2 * ((∑ π2 : Equiv.Perm (Fin u),
        pairZ (roosG2 a θ) dummy π2) / C))) ≤
      Real.exp (-(κ2 / 4) / ((u : ℝ) ^ 3) * Hsum) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hlower hκ2pos.le
    have hrew : κ2 * ((1 / (4 * (u : ℝ) ^ 3)) * Hsum) =
        ((κ2 / 4) / ((u : ℝ) ^ 3)) * Hsum := by ring
    rw [hrew] at hmul
    have hneg : -((κ2 / 4) / ((u : ℝ) ^ 3) * Hsum) =
        -(κ2 / 4) / ((u : ℝ) ^ 3) * Hsum := by ring
    rw [← hneg]
    exact neg_le_neg hmul
  have hnormS := norm_sum_sigma_le a θ
  have hCnorm : ‖(Fintype.card (Equiv.Perm (Fin u)) : ℂ)‖ = C := by
    dsimp only [C]
    exact Complex.norm_natCast _
  have htarget : ‖(∑ σ : Equiv.Perm (Fin u),
        Complex.exp (2 * Real.pi * Complex.I * (θ * roosS a σ))) /
        (Fintype.card (Equiv.Perm (Fin u)) : ℂ)‖ ≤
      Real.exp (-(κ2 / 4) / ((u : ℝ) ^ 3) * Hsum) := by
    calc ‖(∑ σ : Equiv.Perm (Fin u),
          Complex.exp (2 * Real.pi * Complex.I * (θ * roosS a σ))) /
          (Fintype.card (Equiv.Perm (Fin u)) : ℂ)‖
        = ‖(∑ σ : Equiv.Perm (Fin u),
            Complex.exp (2 * Real.pi * Complex.I * (θ * roosS a σ)))‖ / C := by
          rw [norm_div, hCnorm]
      _ ≤ ((1 / C) * (∑ π1 : Equiv.Perm (Fin u),
            ∑ π2 : Equiv.Perm (Fin u),
              Real.exp (-2 * pairZ (roosH a θ) π2 π1))) / C := by
          exact div_le_div_of_nonneg_right hnormS hCpos.le
      _ = (1 / C) * ((∑ π1 : Equiv.Perm (Fin u),
            ∑ π2 : Equiv.Perm (Fin u),
              Real.exp (-2 * pairZ (roosH a θ) π2 π1)) / C) := by
          ring
      _ ≤ Real.exp (-(κ2 / 4) / ((u : ℝ) ^ 3) * Hsum) :=
          le_trans hcomb hExp_le
  -- rewrite the statement's sum into Hsum and roosS
  simpa [Hsum, roosS, roosH] using htarget

theorem roos_weak_rank1_zero_axiom :
    ∃ c_R : ℝ, 0 < c_R ∧
      ∀ (u : ℕ), 2 ≤ u →
        ∀ (x b : Fin u → ℝ) (θ : ℝ),
          ‖(∑ σ : Equiv.Perm (Fin u),
              Complex.exp (2 * Real.pi * Complex.I *
                (θ * ∑ k : Fin u, x k * b (σ k)))) /
            (Fintype.card (Equiv.Perm (Fin u)) : ℂ)‖ ≤
            Real.exp (-c_R / ((u : ℝ) ^ 3) *
              ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
                (distToInt (θ * (x i - x j) * (b k - b l))) ^ 2) := by
  obtain ⟨c_R, hc, h⟩ := corollary_3_2_roos_weak_zero_axiom
  refine ⟨c_R, hc, ?_⟩
  intro u hN x b θ
  have h1 := h u hN (fun k l => x k * b l) θ
  have hrewrite : ∀ i j k l : Fin u,
      distToInt (θ * ((x i * b k) - (x j * b k) - (x i * b l) + (x j * b l))) =
        distToInt (θ * (x i - x j) * (b k - b l)) := by
    intro i j k l
    have harg : θ * ((x i * b k) - (x j * b k) - (x i * b l) + (x j * b l)) =
        θ * (x i - x j) * (b k - b l) := by ring
    rw [harg]
  simpa [hrewrite] using h1

end RoosFinal

end

end PermAnticoncentration
