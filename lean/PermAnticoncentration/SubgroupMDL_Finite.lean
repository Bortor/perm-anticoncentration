module

public import PermAnticoncentration.RoosElementary

@[expose] public section

open scoped BigOperators
open scoped Classical

namespace PermAnticoncentration

noncomputable section

/-! ### Auxiliary lemmas on `distToInt` -/

lemma distToInt_neg' (x : ℝ) : distToInt (-x) = distToInt x := by
  apply le_antisymm
  · have h := round_le (-x) (-round x)
    have hcast : (((-round x : ℤ)) : ℝ) = -(round x : ℝ) := by push_cast; ring
    rw [hcast] at h
    have h' : -x - (-(round x : ℝ)) = -(x - (round x : ℝ)) := by ring
    rw [h'] at h
    rw [abs_neg] at h
    exact h
  · have h := round_le x (-round (-x))
    have hcast : (((-round (-x) : ℤ)) : ℝ) = -(round (-x) : ℝ) := by push_cast; ring
    rw [hcast] at h
    have h' : x - (-(round (-x) : ℝ)) = -((-x) - (round (-x) : ℝ)) := by ring
    rw [h'] at h
    rw [abs_neg] at h
    exact h

lemma distToInt_le_abs_sub_int (x : ℝ) (m : ℤ) :
    distToInt x ≤ |x - (m : ℝ)| := by
  unfold distToInt
  exact round_le x m

lemma distToInt_le_abs (x : ℝ) : distToInt x ≤ |x| := by
  simpa using distToInt_le_abs_sub_int x 0

lemma distToInt_sub_int (x : ℝ) (m : ℤ) : distToInt (x - (m : ℝ)) = distToInt x := by
  have h := distToInt_add_int x (-m)
  have hcast : (((-m : ℤ)) : ℝ) = -(m : ℝ) := by push_cast; ring
  rw [hcast] at h
  simpa [sub_eq_add_neg] using h

lemma distToInt_sub_le (x y : ℝ) : distToInt (x - y) ≤ distToInt x + distToInt y := by
  have h := distToInt_le_abs_sub_int (x - y) (round x - round y)
  have hcast : (((round x - round y : ℤ)) : ℝ) = (round x : ℝ) - (round y : ℝ) := by
    push_cast; ring
  rw [hcast] at h
  have h' : x - y - ((round x : ℝ) - (round y : ℝ)) =
      (x - (round x : ℝ)) - (y - (round y : ℝ)) := by ring
  rw [h'] at h
  have h2 := abs_sub (x - (round x : ℝ)) (y - (round y : ℝ))
  exact h.trans h2

lemma distToInt_mul_nat_le (k : ℕ) (x : ℝ) :
    distToInt ((k : ℝ) * x) ≤ (k : ℝ) * distToInt x := by
  have h := distToInt_le_abs_sub_int ((k : ℝ) * x) ((k : ℤ) * round x)
  have hcast : (((k : ℤ) * round x : ℤ) : ℝ) = (k : ℝ) * (round x : ℝ) := by
    push_cast; ring
  rw [hcast] at h
  have h' : (k : ℝ) * x - (k : ℝ) * (round x : ℝ) = (k : ℝ) * (x - (round x : ℝ)) := by ring
  rw [h', abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at h
  exact h

lemma distToInt_cos_lower {t δ : ℝ} (hδ0 : 0 ≤ δ) (hδh : δ ≤ 1 / 4)
    (ht : distToInt t ≤ δ) :
    Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * t) := by
  set n : ℤ := round t
  have hcos1 : Real.cos (2 * Real.pi * t) =
      Real.cos (2 * Real.pi * (t - (n : ℝ))) := by
    have : 2 * Real.pi * t =
        2 * Real.pi * (t - (n : ℝ)) + (n : ℝ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have he : |t - (n : ℝ)| = distToInt t := rfl
  have hcos2 : Real.cos (2 * Real.pi * (t - (n : ℝ))) =
      Real.cos (2 * Real.pi * |t - (n : ℝ)|) := by
    rw [← Real.cos_abs]
    congr 1
    have : |2 * Real.pi * (t - (n : ℝ))| = 2 * Real.pi * |t - (n : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    exact this
  rw [hcos1, hcos2]
  have hx0 : 0 ≤ 2 * Real.pi * |t - (n : ℝ)| := by positivity
  have hxy : 2 * Real.pi * |t - (n : ℝ)| ≤ 2 * Real.pi * δ := by
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2 * Real.pi)
    rw [he]; exact ht
  have hy_pi : 2 * Real.pi * δ ≤ Real.pi := by nlinarith [Real.pi_pos]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hx0 hy_pi hxy

lemma cos_pi_div_eight_ge_923 : (923 : ℝ) / 1000 ≤ Real.cos (Real.pi / 8) := by
  have hsqrt2 : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hcos4 : (707 : ℝ) / 1000 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    linarith
  have hcos8sq : Real.cos (Real.pi / 8) ^ 2 = (1 + Real.cos (Real.pi / 4)) / 2 := by
    have h := Real.cos_two_mul (Real.pi / 8)
    have harg : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rw [harg] at h
    linarith
  have hnonneg : 0 ≤ Real.cos (Real.pi / 8) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos]
  have hsq : ((923 : ℝ) / 1000) ^ 2 < Real.cos (Real.pi / 8) ^ 2 := by
    rw [hcos8sq]
    norm_num at hcos4 ⊢
    linarith
  nlinarith

lemma cos_two_pi_ge_923 {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 16) :
    (923 : ℝ) / 1000 ≤ Real.cos (2 * Real.pi * δ) := by
  have hx0 : 0 ≤ 2 * Real.pi * δ := by positivity
  have hxy : 2 * Real.pi * δ ≤ Real.pi / 8 := by nlinarith [Real.pi_pos]
  have hy_pi : Real.pi / 8 ≤ Real.pi := by nlinarith [Real.pi_pos]
  exact cos_pi_div_eight_ge_923.trans
    (Real.cos_le_cos_of_nonneg_of_le_pi hx0 hy_pi hxy)

lemma cos_pi_div_four_ge_7_10 : (7 : ℝ) / 10 ≤ Real.cos (Real.pi / 4) := by
  rw [Real.cos_pi_div_four]
  have hsqrt2 : (14 : ℝ) / 10 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith

/-! ### Finite orthogonality -/

lemma sum_complex_exp_int_mul (M : ℕ) (hM : 0 < M) (m : ℤ) :
    (∑ y : Fin M, Complex.exp (((2 * Real.pi * (m : ℝ) * (y.val : ℝ) / (M : ℝ) : ℝ)) * Complex.I))
      = if (M : ℤ) ∣ m then (M : ℂ) else 0 := by
  set z : ℂ := Complex.exp (((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ)) * Complex.I) with hz
  have hpow : ∀ y : Fin M, Complex.exp (((2 * Real.pi * (m : ℝ) * (y.val : ℝ) / (M : ℝ) : ℝ)) * Complex.I)
      = z ^ y.val := by
    intro y
    have hcast : (((2 * Real.pi * (m : ℝ) * (y.val : ℝ) / (M : ℝ) : ℝ)) : ℂ) * Complex.I
        = (y.val : ℂ) * (((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ)) * Complex.I) := by
      push_cast
      ring
    rw [hcast, ← Complex.exp_nat_mul]
  have hsum : (∑ y : Fin M, Complex.exp (((2 * Real.pi * (m : ℝ) * (y.val : ℝ) / (M : ℝ) : ℝ)) * Complex.I))
      = ∑ y ∈ Finset.range M, z ^ y := by
    rw [← Fin.sum_univ_eq_sum_range (fun y => z ^ y) M]
    refine Finset.sum_congr rfl ?_
    intro y hy
    exact hpow y
  rw [hsum]
  have hzM : z ^ M = 1 := by
    rw [hz, ← Complex.exp_nat_mul]
    have harg : (M : ℂ) * (((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ)) * Complex.I)
        = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      push_cast
      field_simp [hMne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  by_cases hdvd : (M : ℤ) ∣ m
  · rw [if_pos hdvd]
    have hz1 : z = 1 := by
      obtain ⟨k, rfl⟩ := hdvd
      rw [hz]
      have harg : (((2 * Real.pi * ((M : ℤ) * k : ℤ) / (M : ℝ) : ℝ)) : ℂ) * Complex.I
          = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
        push_cast
        field_simp [hMne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hz1, Finset.sum_const, nsmul_eq_mul]
  · rw [if_neg hdvd]
    have hzne : z ≠ 1 := by
      intro hz1
      have hre : (z.re) = 1 := by rw [hz1]; simp
      rw [hz] at hre
      have hre' : Real.cos (2 * Real.pi * (m : ℝ) / (M : ℝ)) = 1 := by
        have hre2 : (Complex.exp (((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ)) * Complex.I)).re = 1 := by
          simpa using hre
        rwa [Complex.exp_ofReal_mul_I_re] at hre2
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hre'
      have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      have hn' : (n : ℝ) * (2 * Real.pi) = 2 * Real.pi * (m : ℝ) / (M : ℝ) := hn
      have hmeq : (m : ℝ) = (n : ℝ) * (M : ℝ) := by
        field_simp [hMne] at hn'
        nlinarith [hn']
      have hint : m = n * (M : ℤ) := by exact_mod_cast hmeq
      exact hdvd ⟨n, by rw [hint, mul_comm]⟩
    have hgeom := geom_sum_eq hzne M
    rw [show (∑ y ∈ Finset.range M, z ^ y) = 0 by
      rw [hgeom, hzM]
      simp]

lemma sum_cos_int_mul (M : ℕ) (hM : 0 < M) (m : ℤ) :
    (∑ y : Fin M, Real.cos (2 * Real.pi * (m : ℝ) * (y.val : ℝ) / (M : ℝ)))
      = if (M : ℤ) ∣ m then (M : ℝ) else 0 := by
  have h := congrArg Complex.re (sum_complex_exp_int_mul M hM m)
  rw [Complex.re_sum] at h
  have hfun : ∀ y : Fin M,
      (Complex.exp (((2 * Real.pi * (m : ℝ) * (y.val : ℝ) / (M : ℝ) : ℝ)) * Complex.I)).re
        = Real.cos (2 * Real.pi * (m : ℝ) * (y.val : ℝ) / (M : ℝ)) := by
    intro y
    exact Complex.exp_ofReal_mul_I_re _
  simp_rw [hfun] at h
  rw [h]
  by_cases hdvd : (M : ℤ) ∣ m <;> simp [hdvd]

lemma int_eq_zero_of_dvd_natAbs_lt {M : ℕ} {z : ℤ}
    (h : (M : ℤ) ∣ z) (hlt : z.natAbs < M) : z = 0 := by
  have hdvd : M ∣ z.natAbs := Int.ofNat_dvd_left.mp h
  rcases eq_or_ne z 0 with h0 | h0
  · exact h0
  · exfalso
    have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr h0
    have := Nat.le_of_dvd hpos hdvd
    omega

lemma card_filter_cast_eq (U : Finset ℤ) (P : ℝ → Prop) [DecidablePred P] :
    ((U.filter (fun u : ℝ => P u)).card : ℝ)
      = ((U.filter (fun u : ℤ => P (u : ℝ))).card : ℝ) := by
  classical
  have hnat : (U.filter (fun u : ℤ => P (u : ℝ))).card =
      (U.filter (fun u : ℝ => P u)).card := by
    refine Finset.card_bij (s := U.filter (fun u : ℤ => P (u : ℝ)))
      (t := U.filter (fun u : ℝ => P u)) (fun a _ => ((a : ℤ) : ℝ)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨?_, ha.2⟩
      simpa using ha.1
    · intro a1 _ a2 _ h
      exact Int.cast_injective h
    · intro b hb
      rw [Finset.mem_filter] at hb
      have hb1 := hb.1
      simp at hb1
      obtain ⟨a, haU, rfl⟩ := hb1
      exact ⟨a, by rw [Finset.mem_filter]; exact ⟨haU, hb.2⟩, rfl⟩
  exact congrArg (fun n : ℕ => (n : ℝ)) hnat.symm

set_option maxHeartbeats 800000 in
theorem finite_parseval_cos_set_bound
    (M : ℕ) (hM : 0 < M)
    (U : Finset ℤ) (hU_ne : U.Nonempty) (hU_nz : ∀ u ∈ U, u ≠ 0)
    (hM_large : ∀ u ∈ U, 2 * u.natAbs < M)
    (α δ : ℝ) (hα : 0 < α) (hδ : 0 ≤ δ) (hδ_le : δ ≤ 1 / 4)
    (hgap : 0 < α * Real.cos (2 * Real.pi * δ) - (1 - α)) :
    ((Finset.univ.filter fun y : Fin M =>
        α * (U.card : ℝ) ≤
          ((U.filter fun u => distToInt ((u : ℝ) * (y.val : ℝ) / (M : ℝ)) ≤ δ).card : ℝ)).card : ℝ) /
      (M : ℝ)
      ≤ 1 / ((α * Real.cos (2 * Real.pi * δ) - (1 - α)) ^ 2 * (U.card : ℝ)) := by
  classical
  have _ := hU_nz
  have _ := hα
  let A : ℤ → Fin M → ℝ := fun u y => 2 * Real.pi * (u : ℝ) * (y.val : ℝ) / (M : ℝ)
  let f : Fin M → ℝ := fun y => ∑ u ∈ U, Real.cos (A u y)
  have hterm : ∀ (u1 u2 : ℤ) (y : Fin M),
      2 * (Real.cos (A u1 y) * Real.cos (A u2 y))
        = Real.cos (2 * Real.pi * ((u1 - u2 : ℤ) : ℝ) * (y.val : ℝ) / (M : ℝ))
          + Real.cos (2 * Real.pi * ((u1 + u2 : ℤ) : ℝ) * (y.val : ℝ) / (M : ℝ)) := by
    intro u1 u2 y
    have h := Real.cos_sub (A u1 y) (A u2 y)
    have h2 := Real.cos_add (A u1 y) (A u2 y)
    have h3 : 2 * (Real.cos (A u1 y) * Real.cos (A u2 y))
        = Real.cos (A u1 y - A u2 y) + Real.cos (A u1 y + A u2 y) := by
      rw [h, h2]; ring
    rw [h3]
    exact congrArg₂ (· + ·)
      (congrArg Real.cos (by dsimp [A]; push_cast; ring))
      (congrArg Real.cos (by dsimp [A]; push_cast; ring))
  have hsq : ∀ y : Fin M, (f y)^2 = ∑ u1 ∈ U, ∑ u2 ∈ U,
      Real.cos (A u1 y) * Real.cos (A u2 y) := by
    intro y
    dsimp [f]
    rw [sq, Finset.sum_mul_sum]
  have hparseval : (∑ y : Fin M, (f y)^2) ≤ (M : ℝ) * (U.card : ℝ) := by
    have h2 : 2 * ∑ y : Fin M, (f y)^2 =
        ∑ u1 ∈ U, ∑ u2 ∈ U, ((if (M : ℤ) ∣ (u1 - u2) then (M : ℝ) else 0) +
          (if (M : ℤ) ∣ (u1 + u2) then (M : ℝ) else 0)) := by
      calc
        2 * ∑ y : Fin M, (f y)^2
            = ∑ y : Fin M, 2 * (f y)^2 := by rw [Finset.mul_sum]
        _ = ∑ y : Fin M, ∑ u1 ∈ U, ∑ u2 ∈ U,
              2 * (Real.cos (A u1 y) * Real.cos (A u2 y)) := by
              apply Finset.sum_congr rfl
              intro y hy
              rw [hsq y]
              simp_rw [Finset.mul_sum]
        _ = ∑ y : Fin M, ∑ u1 ∈ U, ∑ u2 ∈ U,
              (Real.cos (2 * Real.pi * ((u1 - u2 : ℤ) : ℝ) * (y.val : ℝ) / (M : ℝ))
                + Real.cos (2 * Real.pi * ((u1 + u2 : ℤ) : ℝ) * (y.val : ℝ) / (M : ℝ))) := by
              apply Finset.sum_congr rfl; intro y hy
              apply Finset.sum_congr rfl; intro u1 hu1
              apply Finset.sum_congr rfl; intro u2 hu2
              exact hterm u1 u2 y
        _ = ∑ u1 ∈ U, ∑ u2 ∈ U, ∑ y : Fin M,
              (Real.cos (2 * Real.pi * ((u1 - u2 : ℤ) : ℝ) * (y.val : ℝ) / (M : ℝ))
                + Real.cos (2 * Real.pi * ((u1 + u2 : ℤ) : ℝ) * (y.val : ℝ) / (M : ℝ))) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro u1 hu1
              rw [Finset.sum_comm]
        _ = ∑ u1 ∈ U, ∑ u2 ∈ U,
              ((∑ y : Fin M, Real.cos (2 * Real.pi * ((u1 - u2 : ℤ) : ℝ) * (y.val : ℝ) / (M : ℝ)))
                + (∑ y : Fin M, Real.cos (2 * Real.pi * ((u1 + u2 : ℤ) : ℝ) * (y.val : ℝ) / (M : ℝ)))) := by
              apply Finset.sum_congr rfl; intro u1 hu1
              apply Finset.sum_congr rfl; intro u2 hu2
              rw [Finset.sum_add_distrib]
        _ = _ := by
              apply Finset.sum_congr rfl; intro u1 hu1
              apply Finset.sum_congr rfl; intro u2 hu2
              rw [sum_cos_int_mul M hM (u1 - u2), sum_cos_int_mul M hM (u1 + u2)]
    have hinner_lt : ∀ (u1 : ℤ), u1 ∈ U →
        (∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 - u2) then (M : ℝ) else 0)) ≤ (M : ℝ) := by
      intro u1 hu1
      set S : Finset ℤ := U.filter (fun u2 : ℤ => (M : ℤ) ∣ (u1 - u2)) with hS
      have hSle : S.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        have hlt_a : (u1 - a).natAbs < M := by
          have ha1 := Int.natAbs_sub_le u1 a
          have h1 := hM_large u1 hu1
          have h2 := hM_large a ha.1
          omega
        have hlt_b : (u1 - b).natAbs < M := by
          have hb1 := Int.natAbs_sub_le u1 b
          have h1 := hM_large u1 hu1
          have h2 := hM_large b hb.1
          omega
        have ha0 : u1 - a = 0 := int_eq_zero_of_dvd_natAbs_lt ha.2 hlt_a
        have hb0 : u1 - b = 0 := int_eq_zero_of_dvd_natAbs_lt hb.2 hlt_b
        omega
      have hsum_eq : (∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 - u2) then (M : ℝ) else 0))
          = (S.card : ℝ) * (M : ℝ) := by
        calc
          ∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 - u2) then (M : ℝ) else 0)
              = ∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 - u2) then (1 : ℝ) else 0) * (M : ℝ) := by
                apply Finset.sum_congr rfl; intro u2 hu2
                split_ifs <;> simp
          _ = (∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 - u2) then (1 : ℝ) else 0)) * (M : ℝ) := by
                rw [Finset.sum_mul]
          _ = (S.card : ℝ) * (M : ℝ) := by
                have hb : (∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 - u2) then (1 : ℝ) else 0))
                    = ((U.filter (fun u2 : ℤ => (M : ℤ) ∣ (u1 - u2))).card : ℝ) :=
                  Finset.sum_boole (fun u2 : ℤ => (M : ℤ) ∣ (u1 - u2)) U
                have hb' : (∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 - u2) then (1 : ℝ) else 0))
                    = (S.card : ℝ) := by
                  rw [hb]
                rw [hb']
      rw [hsum_eq]
      have hSleR : (S.card : ℝ) ≤ 1 := by exact_mod_cast hSle
      have hMnonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith
    have hinner_plus : ∀ (u1 : ℤ), u1 ∈ U →
        (∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 + u2) then (M : ℝ) else 0)) ≤ (M : ℝ) := by
      intro u1 hu1
      set S : Finset ℤ := U.filter (fun u2 : ℤ => (M : ℤ) ∣ (u1 + u2)) with hS
      have hSle : S.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        have hlt_a : (u1 + a).natAbs < M := by
          have ha1 := Int.natAbs_add_le u1 a
          have h1 := hM_large u1 hu1
          have h2 := hM_large a ha.1
          omega
        have hlt_b : (u1 + b).natAbs < M := by
          have hb1 := Int.natAbs_add_le u1 b
          have h1 := hM_large u1 hu1
          have h2 := hM_large b hb.1
          omega
        have ha0 : u1 + a = 0 := int_eq_zero_of_dvd_natAbs_lt ha.2 hlt_a
        have hb0 : u1 + b = 0 := int_eq_zero_of_dvd_natAbs_lt hb.2 hlt_b
        omega
      have hsum_eq : (∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 + u2) then (M : ℝ) else 0))
          = (S.card : ℝ) * (M : ℝ) := by
        calc
          ∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 + u2) then (M : ℝ) else 0)
              = ∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 + u2) then (1 : ℝ) else 0) * (M : ℝ) := by
                apply Finset.sum_congr rfl; intro u2 hu2
                split_ifs <;> simp
          _ = (∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 + u2) then (1 : ℝ) else 0)) * (M : ℝ) := by
                rw [Finset.sum_mul]
          _ = (S.card : ℝ) * (M : ℝ) := by
                have hb : (∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 + u2) then (1 : ℝ) else 0))
                    = ((U.filter (fun u2 : ℤ => (M : ℤ) ∣ (u1 + u2))).card : ℝ) :=
                  Finset.sum_boole (fun u2 : ℤ => (M : ℤ) ∣ (u1 + u2)) U
                have hb' : (∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 + u2) then (1 : ℝ) else 0))
                    = (S.card : ℝ) := by
                  rw [hb]
                rw [hb']
      rw [hsum_eq]
      have hSleR : (S.card : ℝ) ≤ 1 := by exact_mod_cast hSle
      have hMnonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith
    have hsplit : (∑ u1 ∈ U, ∑ u2 ∈ U, ((if (M : ℤ) ∣ (u1 - u2) then (M : ℝ) else 0) +
          (if (M : ℤ) ∣ (u1 + u2) then (M : ℝ) else 0))) =
        (∑ u1 ∈ U, ∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 - u2) then (M : ℝ) else 0)) +
        (∑ u1 ∈ U, ∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 + u2) then (M : ℝ) else 0)) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit] at h2
    have hb1 : (∑ u1 ∈ U, ∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 - u2) then (M : ℝ) else 0))
        ≤ (M : ℝ) * (U.card : ℝ) := by
      calc ∑ u1 ∈ U, ∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 - u2) then (M : ℝ) else 0)
          ≤ ∑ _u1 ∈ U, (M : ℝ) := Finset.sum_le_sum hinner_lt
        _ = (U.card : ℝ) * (M : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (M : ℝ) * (U.card : ℝ) := by ring
    have hb2 : (∑ u1 ∈ U, ∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 + u2) then (M : ℝ) else 0))
        ≤ (M : ℝ) * (U.card : ℝ) := by
      calc ∑ u1 ∈ U, ∑ u2 ∈ U, (if (M : ℤ) ∣ (u1 + u2) then (M : ℝ) else 0)
          ≤ ∑ _u1 ∈ U, (M : ℝ) := Finset.sum_le_sum hinner_plus
        _ = (U.card : ℝ) * (M : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (M : ℝ) * (U.card : ℝ) := by ring
    nlinarith [h2, hb1, hb2]
  set g : ℝ := α * Real.cos (2 * Real.pi * δ) - (1 - α) with hgdef
  have hgpos : 0 < g := hgap
  have hUpos : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hU_ne
  set E : Finset (Fin M) := Finset.univ.filter (fun y : Fin M =>
      α * (U.card : ℝ) ≤
        ((U.filter fun u : ℤ => distToInt ((u : ℝ) * (y.val : ℝ) / (M : ℝ)) ≤ δ).card : ℝ)) with hEdef
  have hlower : ∀ y ∈ E, g * (U.card : ℝ) ≤ f y := by
    intro y hy
    rw [hEdef, Finset.mem_filter] at hy
    have hyE := hy.2
    set S : Finset ℤ := U.filter (fun u : ℤ => distToInt ((u : ℝ) * (y.val : ℝ) / (M : ℝ)) ≤ δ) with hS
    have hScard : α * (U.card : ℝ) ≤ (S.card : ℝ) := by simpa [hS] using hyE
    have hSp : S ⊆ U := Finset.filter_subset _ _
    have hsplitU : ∑ u ∈ U, Real.cos (A u y) =
        (∑ u ∈ S, Real.cos (A u y)) + (∑ u ∈ U \ S, Real.cos (A u y)) := by
      rw [← Finset.sum_sdiff hSp]
      rw [add_comm]
    have hS_lower : (S.card : ℝ) * Real.cos (2 * Real.pi * δ) ≤ ∑ u ∈ S, Real.cos (A u y) := by
      calc (S.card : ℝ) * Real.cos (2 * Real.pi * δ)
          = ∑ _u ∈ S, Real.cos (2 * Real.pi * δ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ S, Real.cos (A u y) := by
              apply Finset.sum_le_sum
              intro u hu
              rw [hS, Finset.mem_filter] at hu
              have hdist : distToInt ((u : ℝ) * (y.val : ℝ) / (M : ℝ)) ≤ δ := hu.2
              have hc := distToInt_cos_lower hδ hδ_le hdist
              have harg : A u y = 2 * Real.pi * ((u : ℝ) * (y.val : ℝ) / (M : ℝ)) := by
                dsimp [A]; ring
              rw [harg]
              exact hc
    have hT_lower : -((U.card : ℝ) - (S.card : ℝ)) ≤ ∑ u ∈ U \ S, Real.cos (A u y) := by
      calc -((U.card : ℝ) - (S.card : ℝ))
          = ∑ _u ∈ U \ S, (-1 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard : ((U \ S).card : ℝ) = (U.card : ℝ) - (S.card : ℝ) := by
                rw [Finset.card_sdiff_of_subset hSp]
                exact Nat.cast_sub (Finset.card_le_card hSp)
              rw [hcard]; ring
          _ ≤ ∑ u ∈ U \ S, Real.cos (A u y) := by
              apply Finset.sum_le_sum
              intro u hu
              exact Real.neg_one_le_cos _
    have hfy : f y ≥ (S.card : ℝ) * Real.cos (2 * Real.pi * δ) -
        ((U.card : ℝ) - (S.card : ℝ)) := by
      dsimp [f]
      rw [hsplitU]
      linarith [hS_lower, hT_lower]
    have hc1 : 0 ≤ Real.cos (2 * Real.pi * δ) + 1 := by
      linarith [Real.neg_one_le_cos (2 * Real.pi * δ)]
    have h1 : (S.card : ℝ) * Real.cos (2 * Real.pi * δ) - ((U.card : ℝ) - (S.card : ℝ))
        = (S.card : ℝ) * (Real.cos (2 * Real.pi * δ) + 1) - (U.card : ℝ) := by ring
    have h2 : α * (U.card : ℝ) * (Real.cos (2 * Real.pi * δ) + 1) ≤
        (S.card : ℝ) * (Real.cos (2 * Real.pi * δ) + 1) := by
      exact mul_le_mul_of_nonneg_right hScard hc1
    have h3 : g * (U.card : ℝ) =
        α * (U.card : ℝ) * (Real.cos (2 * Real.pi * δ) + 1) - (U.card : ℝ) := by
      dsimp [g]; ring
    linarith
  have hsumE : (E.card : ℝ) * (g * (U.card : ℝ))^2 ≤ (M : ℝ) * (U.card : ℝ) := by
    calc (E.card : ℝ) * (g * (U.card : ℝ))^2
        = ∑ _y ∈ E, (g * (U.card : ℝ))^2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ E, (f y)^2 := by
            apply Finset.sum_le_sum
            intro y hy
            have hfy := hlower y hy
            have hnonneg : 0 ≤ g * (U.card : ℝ) := mul_nonneg hgpos.le (Nat.cast_nonneg _)
            nlinarith [sq_nonneg (f y - g * (U.card : ℝ)), hfy, hnonneg]
      _ ≤ ∑ y : Fin M, (f y)^2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro y hy; rw [hEdef, Finset.mem_filter] at hy; exact hy.1
            · intro y _ hy; exact sq_nonneg (f y)
      _ ≤ (M : ℝ) * (U.card : ℝ) := hparseval
  have hineq2 : (E.card : ℝ) * (g^2 * (U.card : ℝ)) ≤ (M : ℝ) := by
    have hmul : ((E.card : ℝ) * (g^2 * (U.card : ℝ))) * (U.card : ℝ) ≤
        (M : ℝ) * (U.card : ℝ) := by
      nlinarith [hsumE]
    exact le_of_mul_le_mul_right hmul hUpos
  have hg2pos : 0 < g^2 * (U.card : ℝ) := mul_pos (sq_pos_of_pos hgpos) hUpos
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast hM
  have hE_div : (E.card : ℝ) / (M : ℝ) ≤ 1 / (g^2 * (U.card : ℝ)) := by
    rw [div_le_iff₀ hMpos]
    have hgoal : 1 / (g^2 * (U.card : ℝ)) * (M : ℝ) = (M : ℝ) / (g^2 * (U.card : ℝ)) := by
      field_simp
    rw [hgoal]
    exact (le_div_iff₀ hg2pos).mpr hineq2
  have houter : (Finset.univ.filter fun y : Fin M =>
        α * (U.card : ℝ) ≤
          ((U.filter fun u => distToInt ((u : ℝ) * (y.val : ℝ) / (M : ℝ)) ≤ δ).card : ℝ)) = E := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hEdef]
    rw [card_filter_cast_eq U (fun r : ℝ => distToInt (r * (y.val : ℝ) / (M : ℝ)) ≤ δ)]
  rw [houter]
  exact hE_div

/-! ### Part B: `p`-adic decomposition on `Fin (p ^ K)` -/

private def Vk (p : ℕ) (k : ℕ) (V : Finset ℤ) : Finset ℤ :=
  V.filter (fun v => padicValNat p v.natAbs = k)

private def mk (p : ℕ) (k : ℕ) (V : Finset ℤ) : ℕ := (Vk p k V).card

private def Uk (p : ℕ) (k : ℕ) (V : Finset ℤ) : Finset ℤ :=
  (Vk p k V).image (fun v => v / (p : ℤ) ^ k)

private lemma mem_Vk {p k : ℕ} {V : Finset ℤ} {v : ℤ} :
    v ∈ Vk p k V ↔ v ∈ V ∧ padicValNat p v.natAbs = k := by
  simp [Vk]

private lemma Vk_subset_V (p k : ℕ) (V : Finset ℤ) : Vk p k V ⊆ V := by
  intro v hv
  exact (mem_Vk.mp hv).1

private lemma mk_pos_iff (p k : ℕ) (V : Finset ℤ) :
    0 < mk p k V ↔ ∃ v ∈ V, padicValNat p v.natAbs = k := by
  rw [mk, Finset.card_pos]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, (mem_Vk.mp hv).1, (mem_Vk.mp hv).2⟩
  · rintro ⟨v, hvV, hvk⟩
    exact ⟨v, mem_Vk.mpr ⟨hvV, hvk⟩⟩

private lemma pow_dvd_of_mem_Vk {p k : ℕ} (hp : Nat.Prime p) {V : Finset ℤ}
    (hV_nz : ∀ v ∈ V, v ≠ 0) {v : ℤ} (hv : v ∈ Vk p k V) :
    ((p : ℤ) ^ k) ∣ v := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hvV : v ∈ V := (mem_Vk.mp hv).1
  have hvk : padicValNat p v.natAbs = k := (mem_Vk.mp hv).2
  have hv0 : v ≠ 0 := hV_nz v hvV
  have hvk' : multiplicity p v.natAbs = k := by
    simpa [padicValNat, hp.ne_one, Int.natAbs_ne_zero.mpr hv0] using hvk
  have hnat : p ^ k ∣ v.natAbs := by
    rw [multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hv0), hvk']
  have hpoweq : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := by push_cast; rfl
  rw [← hpoweq]
  exact Int.ofNat_dvd_left.mpr hnat

private lemma Uk_card (p k : ℕ) (V : Finset ℤ) (hp : Nat.Prime p)
    (hV_nz : ∀ v ∈ V, v ≠ 0) :
    (Uk p k V).card = mk p k V := by
  rw [Uk, mk]
  apply Finset.card_image_of_injOn
  intro v1 hv1 v2 hv2 h
  have hd1 := pow_dvd_of_mem_Vk hp hV_nz hv1
  have hd2 := pow_dvd_of_mem_Vk hp hV_nz hv2
  have hmul := congrArg (fun z : ℤ => z * (p : ℤ) ^ k) h
  rw [Int.ediv_mul_cancel hd1, Int.ediv_mul_cancel hd2] at hmul
  exact hmul

private lemma Uk_ne_zero (p k : ℕ) (V : Finset ℤ) (hp : Nat.Prime p)
    (hV_nz : ∀ v ∈ V, v ≠ 0) {u : ℤ} (hu : u ∈ Uk p k V) : u ≠ 0 := by
  rw [Uk, Finset.mem_image] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  intro hzero
  have hd := pow_dvd_of_mem_Vk hp hV_nz hv
  have hvV : v ∈ V := (mem_Vk.mp hv).1
  have hveq : v = (v / (p : ℤ) ^ k) * (p : ℤ) ^ k := (Int.ediv_mul_cancel hd).symm
  rw [hzero] at hveq
  simp at hveq
  exact hV_nz v hvV hveq

private lemma Uk_not_dvd (p k : ℕ) (V : Finset ℤ) (hp : Nat.Prime p)
    (hV_nz : ∀ v ∈ V, v ≠ 0) {u : ℤ} (hu : u ∈ Uk p k V) :
    ¬ ((p : ℤ) ∣ u) := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Uk, Finset.mem_image] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  have hvV : v ∈ V := (mem_Vk.mp hv).1
  have hvk : padicValNat p v.natAbs = k := (mem_Vk.mp hv).2
  have hv0 : v ≠ 0 := hV_nz v hvV
  have hd := pow_dvd_of_mem_Vk hp hV_nz hv
  have hveq : v = (v / (p : ℤ) ^ k) * (p : ℤ) ^ k := (Int.ediv_mul_cancel hd).symm
  intro hdiv
  obtain ⟨w, hw⟩ := hdiv
  have hdvd_v : ((p : ℤ) ^ (k + 1)) ∣ v := by
    refine ⟨w, ?_⟩
    rw [hveq, hw]
    ring
  have hdvd_nat : p ^ (k + 1) ∣ v.natAbs := by
    have hpoweq : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) ^ (k + 1) := by push_cast; rfl
    rw [← hpoweq] at hdvd_v
    exact Int.ofNat_dvd_left.mp hdvd_v
  have hnot := pow_succ_multiplicity_not_dvd (p := p) (n := v.natAbs)
    (Int.natAbs_ne_zero.mpr hv0)
  have hvk' : multiplicity p v.natAbs = k := by
    simpa [padicValNat, hp.ne_one, Int.natAbs_ne_zero.mpr hv0] using hvk
  rw [hvk'] at hnot
  exact hnot hdvd_nat

private lemma Uk_natAbs_bound (p k K : ℕ) (V : Finset ℤ) (hp : Nat.Prime p)
    (hV_nz : ∀ v ∈ V, v ≠ 0)
    (hK_parseval : ∀ v ∈ V, 2 * v.natAbs < p ^ (K - padicValNat p v.natAbs - 1))
    {u : ℤ} (hu : u ∈ Uk p k V) :
    2 * u.natAbs < p ^ (K - k - 1) := by
  rw [Uk, Finset.mem_image] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  have hvV : v ∈ V := (mem_Vk.mp hv).1
  have hvk : padicValNat p v.natAbs = k := (mem_Vk.mp hv).2
  have hd := pow_dvd_of_mem_Vk hp hV_nz hv
  have hveq : v = (v / (p : ℤ) ^ k) * (p : ℤ) ^ k := (Int.ediv_mul_cancel hd).symm
  have hnat : v.natAbs = (v / (p : ℤ) ^ k).natAbs * p ^ k := by
    conv_lhs => rw [hveq]
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hle : (v / (p : ℤ) ^ k).natAbs ≤ v.natAbs := by
    rw [hnat]
    calc (v / (p : ℤ) ^ k).natAbs = (v / (p : ℤ) ^ k).natAbs * 1 := (Nat.mul_one _).symm
      _ ≤ (v / (p : ℤ) ^ k).natAbs * p ^ k := by
          apply Nat.mul_le_mul_left
          exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k hp.ne_zero)
  have hpar := hK_parseval v hvV
  rw [hvk] at hpar
  omega

private lemma sum_mk_eq_card (p K : ℕ) (V : Finset ℤ)
    (hK_val : ∀ v ∈ V, padicValNat p v.natAbs + 2 ≤ K) :
    ∑ k ∈ Finset.range (K - 1), mk p k V = V.card := by
  let f : ℤ → ℕ := fun v => padicValNat p v.natAbs
  have hmap : Set.MapsTo f (↑V : Set ℤ) (↑(Finset.range (K - 1)) : Set ℕ) := by
    intro v hv
    simp only [Finset.mem_coe, Finset.mem_range] at hv ⊢
    change padicValNat p v.natAbs < K - 1
    have := hK_val v hv
    omega
  have h := Finset.card_eq_sum_card_fiberwise hmap
  have h' : (∑ k ∈ Finset.range (K - 1), mk p k V) =
      ∑ b ∈ Finset.range (K - 1), {a ∈ V | f a = b}.card := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [mk, Vk, f]
  rw [h', h]

private def goodA (p K : ℕ) (V : Finset ℤ) (δ' : ℝ) (k : ℕ) (x : Fin (p ^ K)) : Prop :=
  (3 : ℝ) * (mk p k V : ℝ) ≤
    5 * (((Uk p k V).filter fun u =>
      distToInt ((u : ℝ) * (((p ^ k * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) ≤ δ').card : ℝ)

private def goodY (p K : ℕ) (V : Finset ℤ) (δ' : ℝ) (k : ℕ) (x : Fin (p ^ K)) : Prop :=
  (3 : ℝ) * (mk p k V : ℝ) ≤
    5 * (((Uk p k V).filter fun u =>
      distToInt ((u : ℝ) * (((p ^ (k + 1) * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) ≤
        p * δ').card : ℝ)

private lemma pow_split_mul (p k K : ℕ) (hk : k + 1 ≤ K) :
    (p ^ k * p) * p ^ (K - k - 1) = p ^ K := by
  have h1 : p ^ k * p = p ^ (k + 1) := (pow_succ p k).symm
  rw [h1, ← pow_add]
  congr 1
  omega

private lemma real_pow_split (p k K : ℕ) (hk : k + 1 ≤ K) :
    ((p ^ K : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) * (p : ℝ) * ((p ^ (K - k - 1) : ℕ) : ℝ) := by
  have h := pow_split_mul p k K hk
  have hc : ((p ^ K : ℕ) : ℝ) = (((p ^ k * p) * p ^ (K - k - 1) : ℕ) : ℝ) := by
    rw [h]
  rw [hc]
  push_cast
  ring

private noncomputable def tripleEquiv (p k K : ℕ) (hk : k + 1 ≤ K) :
    ((Fin (p ^ k) × Fin p) × Fin (p ^ (K - k - 1))) ≃ Fin (p ^ K) :=
  (Equiv.prodCongr (finProdFinEquiv (m := p ^ k) (n := p)) (Equiv.refl _)).trans
    ((finProdFinEquiv (m := p ^ k * p) (n := p ^ (K - k - 1))).trans
      (finCongr (pow_split_mul p k K hk)))

private lemma tripleEquiv_apply (p k K : ℕ) (hk : k + 1 ≤ K)
    (q : Fin (p ^ k)) (d : Fin p) (r : Fin (p ^ (K - k - 1))) :
    (tripleEquiv p k K hk ((q, d), r)).val =
      r.val + p ^ (K - k - 1) * (d.val + p * q.val) := by
  simp [tripleEquiv, finProdFinEquiv, Fin.cast]

private lemma dist_pow_j_triple (p k K j : ℕ) (hk : k + 1 ≤ K)
    (hj1 : k + 1 ≤ j) (hjK : j < K) (hp : 0 < p)
    (q : Fin (p ^ k)) (d : Fin p) (r : Fin (p ^ (K - k - 1))) (u : ℤ) :
    distToInt ((u : ℝ) * (((p ^ j * (tripleEquiv p k K hk ((q, d), r)).val : ℕ) : ℝ)) /
        ((p ^ K : ℕ) : ℝ))
      = distToInt ((u : ℝ) * ((r.val : ℝ) / ((p ^ (K - j) : ℕ) : ℝ))) := by
  let x : Fin (p ^ K) := tripleEquiv p k K hk ((q, d), r)
  let P1 : ℕ := p ^ (K - k - 1)
  let Pj : ℕ := p ^ (K - j)
  let m : ℕ := p ^ (j - k - 1) * (d.val + p * q.val)
  have hxval : x.val = r.val + P1 * (d.val + p * q.val) := by
    dsimp [x, P1]
    rw [tripleEquiv_apply]
  have hP1eq : P1 = Pj * p ^ (j - k - 1) := by
    dsimp [P1, Pj]
    rw [← pow_add]
    congr 1
    omega
  have hxsplit : x.val = m * Pj + r.val := by
    dsimp [m]
    rw [hxval, hP1eq]
    ring
  have hpowK : p ^ K = p ^ j * Pj := by
    dsimp [Pj]
    rw [← pow_add]
    congr 1
    omega
  have hfrac : (((p ^ j * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ) =
      ((m : ℝ) + (r.val : ℝ) / (Pj : ℝ)) := by
    have hxcast : (x.val : ℝ) = (m : ℝ) * (Pj : ℝ) + (r.val : ℝ) := by
      exact_mod_cast hxsplit
    have hcastK : ((p ^ K : ℕ) : ℝ) = ((p ^ j : ℕ) : ℝ) * (Pj : ℝ) := by
      rw [hpowK]; push_cast; rfl
    have hcastL : ((p ^ j * x.val : ℕ) : ℝ) = ((p ^ j : ℕ) : ℝ) * (x.val : ℝ) := by
      push_cast; rfl
    have hpjRne : ((p ^ j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos hp j).ne'
    have hPjRne : (Pj : ℝ) ≠ 0 := by exact_mod_cast (pow_pos hp (K - j)).ne'
    rw [hcastK, hcastL, hxcast]
    field_simp [hpjRne]
  have harg : (u : ℝ) * (((p ^ j * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ) =
      ((u : ℝ) * ((r.val : ℝ) / (Pj : ℝ))) + ((u * (m : ℤ) : ℤ) : ℝ) := by
    rw [show (u : ℝ) * (((p ^ j * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ) =
        (u : ℝ) * ((((p ^ j * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) by ring]
    rw [hfrac]
    push_cast
    ring
  change distToInt ((u : ℝ) * (((p ^ j * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) =
    distToInt ((u : ℝ) * ((r.val : ℝ) / (Pj : ℝ)))
  rw [harg, distToInt_add_int]

private lemma dist_pow_k_triple (p k K : ℕ) (hk : k + 1 ≤ K) (hp : 0 < p)
    (q : Fin (p ^ k)) (d : Fin p) (r : Fin (p ^ (K - k - 1))) (u : ℤ) :
    distToInt ((u : ℝ) * (((p ^ k * (tripleEquiv p k K hk ((q, d), r)).val : ℕ) : ℝ)) /
        ((p ^ K : ℕ) : ℝ))
      = distToInt ((u : ℝ) * ((((d.val : ℝ) * ((p ^ (K - k - 1) : ℕ) : ℝ) +
          (r.val : ℝ)) / (((p * p ^ (K - k - 1) : ℕ) : ℝ))))) := by
  let x : Fin (p ^ K) := tripleEquiv p k K hk ((q, d), r)
  let P1 : ℕ := p ^ (K - k - 1)
  have hxval : x.val = r.val + P1 * (d.val + p * q.val) := by
    dsimp [x, P1]
    rw [tripleEquiv_apply]
  have hpowK : p ^ K = p ^ k * (p * P1) := by
    dsimp [P1]
    rw [← pow_split_mul p k K hk]
    ring
  have hxsplit : x.val = q.val * (p * P1) + (d.val * P1 + r.val) := by
    rw [hxval]
    ring
  have hfrac : (((p ^ k * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ) =
      (q.val : ℝ) + (((d.val : ℝ) * (P1 : ℝ) + (r.val : ℝ)) / ((p * P1 : ℕ) : ℝ)) := by
    have hxcast : (x.val : ℝ) = (q.val : ℝ) * ((p * P1 : ℕ) : ℝ) +
        ((d.val : ℝ) * (P1 : ℝ) + (r.val : ℝ)) := by
      rw [hxsplit]; push_cast; ring
    have hcastK : ((p ^ K : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) * ((p * P1 : ℕ) : ℝ) := by
      rw [hpowK]; push_cast; ring
    have hcastL : ((p ^ k * x.val : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) * (x.val : ℝ) := by
      push_cast; rfl
    have hpkRne : ((p ^ k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos hp k).ne'
    have hpP1Rne : ((p * P1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < p * P1 := Nat.mul_pos hp (pow_pos hp (K - k - 1))
      exact_mod_cast this.ne'
    rw [hcastK, hcastL, hxcast]
    field_simp [hpkRne, hpP1Rne]
  have harg : (u : ℝ) * (((p ^ k * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ) =
      ((u : ℝ) * (((d.val : ℝ) * (P1 : ℝ) + (r.val : ℝ)) / ((p * P1 : ℕ) : ℝ))) +
        ((u * (q.val : ℤ) : ℤ) : ℝ) := by
    rw [show (u : ℝ) * (((p ^ k * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ) =
        (u : ℝ) * ((((p ^ k * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) by ring]
    rw [hfrac]
    push_cast
    ring
  change distToInt ((u : ℝ) * (((p ^ k * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) =
    distToInt ((u : ℝ) * ((((d.val : ℝ) * (P1 : ℝ) + (r.val : ℝ)) /
      ((p * P1 : ℕ) : ℝ))))
  rw [harg, distToInt_add_int]

private lemma goodA_imp_goodY (p K : ℕ) (hp : 0 < p) (V : Finset ℤ) (δ' : ℝ)
    (k : ℕ) (x : Fin (p ^ K)) :
    goodA p K V δ' k x → goodY p K V δ' k x := by
  have _ := hp
  intro hA
  unfold goodA at hA
  unfold goodY
  have hsub : ((Uk p k V).filter fun u =>
        distToInt ((u : ℝ) * (((p ^ k * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) ≤ δ')
      ⊆ ((Uk p k V).filter fun u =>
        distToInt ((u : ℝ) * (((p ^ (k + 1) * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) ≤
          p * δ') := by
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨hu.1, ?_⟩
    have harg : (u : ℝ) * (((p ^ (k + 1) * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)
        = (p : ℝ) * ((u : ℝ) * (((p ^ k * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) := by
      rw [show p ^ (k + 1) = p ^ k * p from pow_succ p k]
      push_cast
      ring
    have hle1 : distToInt ((p : ℝ) * ((u : ℝ) * (((p ^ k * x.val : ℕ) : ℝ)) /
        ((p ^ K : ℕ) : ℝ)))
        ≤ (p : ℝ) * distToInt ((u : ℝ) * (((p ^ k * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) :=
      distToInt_mul_nat_le p _
    have hle2 : (p : ℝ) * distToInt ((u : ℝ) * (((p ^ k * x.val : ℕ) : ℝ)) /
        ((p ^ K : ℕ) : ℝ)) ≤ p * δ' :=
      mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg p)
    rw [harg]
    exact hle1.trans hle2
  have hcard : (((Uk p k V).filter fun u =>
      distToInt ((u : ℝ) * (((p ^ k * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) ≤ δ').card : ℝ)
      ≤ (((Uk p k V).filter fun u =>
      distToInt ((u : ℝ) * (((p ^ (k + 1) * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) ≤
        p * δ').card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

private lemma int_dvd_of_distToInt_div_lt {p : ℕ} (hp : 0 < p) {m : ℤ}
    (h : distToInt ((m : ℝ) / (p : ℝ)) < 1 / (p : ℝ)) : (p : ℤ) ∣ m := by
  set r : ℤ := round ((m : ℝ) / (p : ℝ)) with hr
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hd : |(m : ℝ) / (p : ℝ) - (r : ℝ)| < 1 / (p : ℝ) := h
  have hmul := mul_lt_mul_of_pos_left hd hpR
  have hleft : (p : ℝ) * |(m : ℝ) / (p : ℝ) - (r : ℝ)| =
      |(m : ℝ) - (p : ℝ) * (r : ℝ)| := by
    calc (p : ℝ) * |(m : ℝ) / (p : ℝ) - (r : ℝ)|
        = |(p : ℝ)| * |(m : ℝ) / (p : ℝ) - (r : ℝ)| := by rw [abs_of_pos hpR]
      _ = |(p : ℝ) * ((m : ℝ) / (p : ℝ) - (r : ℝ))| := by rw [abs_mul]
      _ = |(m : ℝ) - (p : ℝ) * (r : ℝ)| := by
          congr 1
          field_simp [hpR.ne']
  have hright : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp [hpR.ne']
  rw [hleft, hright] at hmul
  have hint : |(m : ℤ) - (p : ℤ) * r| < 1 := by
    have hcast : (((m - (p : ℤ) * r : ℤ)) : ℝ) = (m : ℝ) - (p : ℝ) * (r : ℝ) := by
      push_cast; ring
    have h1 : |((m - (p : ℤ) * r : ℤ) : ℝ)| < 1 := by rwa [hcast]
    rw [← Int.cast_abs] at h1
    exact_mod_cast h1
  have hzero : (m : ℤ) - (p : ℤ) * r = 0 := by
    exact Int.abs_lt_one_iff.mp hint
  exact ⟨r, by omega⟩

private lemma triple_A_expr_diff (p k K : ℕ) (hp : 0 < p)
    (d1 d2 : Fin p) (r : Fin (p ^ (K - k - 1))) (u : ℤ) :
    (u : ℝ) * (((d1.val : ℝ) * ((p ^ (K - k - 1) : ℕ) : ℝ) + (r.val : ℝ)) /
        (((p * p ^ (K - k - 1) : ℕ) : ℝ)))
      - (u : ℝ) * (((d2.val : ℝ) * ((p ^ (K - k - 1) : ℕ) : ℝ) + (r.val : ℝ)) /
        (((p * p ^ (K - k - 1) : ℕ) : ℝ)))
      = (u : ℝ) * (((d1.val : ℝ) - (d2.val : ℝ))) / (p : ℝ) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hP1 : ((p ^ (K - k - 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (pow_pos hp (K - k - 1)).ne'
  have hden : (((p * p ^ (K - k - 1) : ℕ) : ℝ)) ≠ 0 := by
    have hpos : 0 < p * p ^ (K - k - 1) := Nat.mul_pos hp (pow_pos hp (K - k - 1))
    exact_mod_cast hpos.ne'
  have hcast : (((p * p ^ (K - k - 1) : ℕ) : ℝ)) =
      (p : ℝ) * ((p ^ (K - k - 1) : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast]
  field_simp [hpR, hP1]
  ring

private lemma goodA_fiber_unique (p k K : ℕ) (hp : Nat.Prime p)
    (δ' : ℝ) (hδ_hi : (p : ℝ) * δ' ≤ 1 / 16)
    (V : Finset ℤ) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (hk : k + 1 ≤ K) (hm : 0 < mk p k V)
    (q : Fin (p ^ k)) (r : Fin (p ^ (K - k - 1))) {d1 d2 : Fin p}
    (h1 : goodA p K V δ' k (tripleEquiv p k K hk ((q, d1), r)))
    (h2 : goodA p K V δ' k (tripleEquiv p k K hk ((q, d2), r))) :
    d1 = d2 := by
  let x1 : Fin (p ^ K) := tripleEquiv p k K hk ((q, d1), r)
  let x2 : Fin (p ^ K) := tripleEquiv p k K hk ((q, d2), r)
  let U : Finset ℤ := Uk p k V
  let F1 : Finset ℤ := U.filter (fun u =>
    distToInt ((u : ℝ) * (((p ^ k * x1.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) ≤ δ')
  let F2 : Finset ℤ := U.filter (fun u =>
    distToInt ((u : ℝ) * (((p ^ k * x2.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) ≤ δ')
  have h1F : (3 : ℝ) * (mk p k V : ℝ) ≤ 5 * (F1.card : ℝ) := by
    have hh := h1
    unfold goodA at hh
    have hc := card_filter_cast_eq (Uk p k V)
      (fun r : ℝ => distToInt ((r : ℝ) * (((p ^ k * x1.val : ℕ) : ℝ)) /
        ((p ^ K : ℕ) : ℝ)) ≤ δ')
    rw [hc] at hh
    simpa [x1, U, F1] using hh
  have h2F : (3 : ℝ) * (mk p k V : ℝ) ≤ 5 * (F2.card : ℝ) := by
    have hh := h2
    unfold goodA at hh
    have hc := card_filter_cast_eq (Uk p k V)
      (fun r : ℝ => distToInt ((r : ℝ) * (((p ^ k * x2.val : ℕ) : ℝ)) /
        ((p ^ K : ℕ) : ℝ)) ≤ δ')
    rw [hc] at hh
    simpa [x2, U, F2] using hh
  have hmR : (0 : ℝ) < (mk p k V : ℝ) := by exact_mod_cast hm
  have hUcard : U.card = mk p k V := Uk_card p k V hp hV_nz
  have hinter_pos : 0 < (F1 ∩ F2).card := by
    have hunion := Finset.card_union_add_card_inter F1 F2
    have hle_union : (F1 ∪ F2).card ≤ mk p k V := by
      have hleU : (F1 ∪ F2).card ≤ U.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      rwa [hUcard] at hleU
    have hunionR : ((F1 ∪ F2).card : ℝ) + ((F1 ∩ F2).card : ℝ) =
        (F1.card : ℝ) + (F2.card : ℝ) := by exact_mod_cast hunion
    have hleR : ((F1 ∪ F2).card : ℝ) ≤ (mk p k V : ℝ) := by exact_mod_cast hle_union
    have : (0 : ℝ) < ((F1 ∩ F2).card : ℝ) := by nlinarith
    exact_mod_cast this
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hinter_pos
  rw [Finset.mem_inter] at hu
  have hu1 := Finset.mem_filter.mp hu.1
  have hu2 := Finset.mem_filter.mp hu.2
  have huU : u ∈ Uk p k V := by simpa [U] using hu1.1
  have hdu1 := hu1.2
  have hdu2 := hu2.2
  dsimp [x1] at hdu1
  dsimp [x2] at hdu2
  have hZ1 : distToInt ((u : ℝ) * (((d1.val : ℝ) * ((p ^ (K - k - 1) : ℕ) : ℝ) +
      (r.val : ℝ)) / (((p * p ^ (K - k - 1) : ℕ) : ℝ)))) ≤ δ' := by
    rw [← dist_pow_k_triple p k K hk hp.pos q d1 r u]
    exact hdu1
  have hZ2 : distToInt ((u : ℝ) * (((d2.val : ℝ) * ((p ^ (K - k - 1) : ℕ) : ℝ) +
      (r.val : ℝ)) / (((p * p ^ (K - k - 1) : ℕ) : ℝ)))) ≤ δ' := by
    rw [← dist_pow_k_triple p k K hk hp.pos q d2 r u]
    exact hdu2
  have hdiff := triple_A_expr_diff p k K hp.pos d1 d2 r u
  have hdist2 : distToInt ((u : ℝ) * (((d1.val : ℝ) - (d2.val : ℝ))) / (p : ℝ)) ≤ 2 * δ' := by
    have htri := distToInt_sub_le
      ((u : ℝ) * (((d1.val : ℝ) * ((p ^ (K - k - 1) : ℕ) : ℝ) + (r.val : ℝ)) /
        (((p * p ^ (K - k - 1) : ℕ) : ℝ))))
      ((u : ℝ) * (((d2.val : ℝ) * ((p ^ (K - k - 1) : ℕ) : ℝ) + (r.val : ℝ)) /
        (((p * p ^ (K - k - 1) : ℕ) : ℝ))))
    rw [hdiff] at htri
    linarith
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have h2δ : 2 * δ' < 1 / (p : ℝ) := by
    have hδ16 : δ' ≤ 1 / (16 * (p : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (p : ℝ))]
      nlinarith [hδ_hi]
    have hle : 2 * δ' ≤ 1 / (8 * (p : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hδ16 (by norm_num : (0 : ℝ) ≤ 2)
      have heq : 2 * (1 / (16 * (p : ℝ))) = 1 / (8 * (p : ℝ)) := by
        field_simp; ring
      linarith
    have hlt : (1 : ℝ) / (8 * (p : ℝ)) < 1 / (p : ℝ) := by
      rw [one_div, one_div,
        inv_lt_inv₀ (by positivity : (0 : ℝ) < 8 * (p : ℝ)) hpR]
      linarith
    linarith
  have hdvd_m : (p : ℤ) ∣ u * ((d1.val : ℤ) - (d2.val : ℤ)) := by
    apply int_dvd_of_distToInt_div_lt hp.pos
    have harg : ((u : ℝ) * (((d1.val : ℝ) - (d2.val : ℝ))) / (p : ℝ))
        = (((u * ((d1.val : ℤ) - (d2.val : ℤ)) : ℤ) : ℝ) / (p : ℝ)) := by
      push_cast; ring
    rw [← harg]
    exact lt_of_le_of_lt hdist2 h2δ
  have hnotdvd_u : ¬ ((p : ℤ) ∣ u) := Uk_not_dvd p k V hp hV_nz huU
  have hprime_dvd : p ∣ ((d1.val : ℤ) - (d2.val : ℤ)).natAbs := by
    have hnatdvd : p ∣ (u * ((d1.val : ℤ) - (d2.val : ℤ))).natAbs :=
      Int.ofNat_dvd_left.mp hdvd_m
    rw [Int.natAbs_mul] at hnatdvd
    rcases (Nat.Prime.dvd_mul hp).mp hnatdvd with hpu | hpd
    · exfalso
      apply hnotdvd_u
      exact Int.ofNat_dvd_left.mpr hpu
    · exact hpd
  by_contra hne
  have hneval : d1.val ≠ d2.val := fun h => hne (Fin.ext h)
  have hΔne : ((d1.val : ℤ) - (d2.val : ℤ)) ≠ 0 := by omega
  have hpos : 0 < ((d1.val : ℤ) - (d2.val : ℤ)).natAbs := Int.natAbs_pos.mpr hΔne
  have hle := Nat.le_of_dvd hpos hprime_dvd
  have h1l := d1.isLt
  have h2l := d2.isLt
  have hΔa : |((d1.val : ℤ) - (d2.val : ℤ))| < (p : ℤ) := by
    rw [abs_lt]
    constructor
    · have h1 : (d1.val : ℤ) < (p : ℤ) := by exact_mod_cast h1l
      have h2 : (0 : ℤ) ≤ (d2.val : ℤ) := by exact_mod_cast Nat.zero_le d2.val
      linarith
    · have h1 : (0 : ℤ) ≤ (d1.val : ℤ) := by exact_mod_cast Nat.zero_le d1.val
      have h2 : (d2.val : ℤ) < (p : ℤ) := by exact_mod_cast h2l
      linarith
  have hltz : ((((d1.val : ℤ) - (d2.val : ℤ)).natAbs : ℕ) : ℤ) < (p : ℤ) := by
    rw [Int.natCast_natAbs]
    exact hΔa
  have hlt : ((d1.val : ℤ) - (d2.val : ℤ)).natAbs < p := Int.ofNat_lt.mp hltz
  omega

private lemma parseval_five_special
    (M : ℕ) (hM : 0 < M)
    (U : Finset ℤ) (hU_ne : U.Nonempty) (hU_nz : ∀ u ∈ U, u ≠ 0)
    (hM_large : ∀ u ∈ U, 2 * u.natAbs < M)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ16 : δ ≤ 1 / 16) :
    ((Finset.univ.filter fun y : Fin M =>
        (3 : ℝ) / 5 * (U.card : ℝ) ≤
          ((U.filter fun u => distToInt ((u : ℝ) * (y.val : ℝ) / (M : ℝ)) ≤ δ).card : ℝ)).card : ℝ) /
      (M : ℝ)
      ≤ 45 / (U.card : ℝ) := by
  have hUpos : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hU_ne
  have hcos := cos_two_pi_ge_923 hδ0 hδ16
  have hgap : 0 < (3 : ℝ) / 5 * Real.cos (2 * Real.pi * δ) - (1 - (3 : ℝ) / 5) := by
    nlinarith
  have hres := finite_parseval_cos_set_bound M hM U hU_ne hU_nz hM_large
    ((3 : ℝ) / 5) δ (by norm_num) hδ0 (by linarith) hgap
  refine hres.trans ?_
  set g : ℝ := (3 : ℝ) / 5 * Real.cos (2 * Real.pi * δ) - (1 - (3 : ℝ) / 5) with hg
  have hgpos : 0 < g := hgap
  have hgsq : (1 : ℝ) / 45 ≤ g ^ 2 := by
    have hgval : g = (3 : ℝ) / 5 * Real.cos (2 * Real.pi * δ) - (1 - (3 : ℝ) / 5) := rfl
    nlinarith
  rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hgpos) hUpos) hUpos]
  nlinarith

private lemma card_filter_image_congr (U : Finset ℤ) {P Q : ℝ → Prop}
    [DecidablePred P] [DecidablePred Q]
    (h : ∀ u : ℤ, P (u : ℝ) ↔ Q (u : ℝ)) :
    (U.filter (fun z : ℝ => P z)).card = (U.filter (fun z : ℝ => Q z)).card := by
  classical
  apply Finset.card_bij (fun z _ => z)
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    have hz1 := hz.1
    simp at hz1
    obtain ⟨u, huU, rfl⟩ := hz1
    refine ⟨?_, (h u).mp hz.2⟩
    simpa using huU
  · intro z1 _ z2 _ hz
    exact hz
  · intro z hz
    rw [Finset.mem_filter] at hz
    have hz1 := hz.1
    simp at hz1
    obtain ⟨u, huU, rfl⟩ := hz1
    refine ⟨(u : ℝ), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨by simpa using huU, (h u).mpr hz.2⟩

private lemma goodY_card_bound
    (p K : ℕ) (hp : Nat.Prime p)
    (δ' : ℝ) (hδ_pos : 0 < δ') (hδ_hi : (p : ℝ) * δ' ≤ 1 / 16)
    (V : Finset ℤ) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (hK_parseval : ∀ v ∈ V, 2 * v.natAbs < p ^ (K - padicValNat p v.natAbs - 1))
    (k : ℕ) (hk2 : k < K - 1) (hm : 0 < mk p k V) :
    ((Finset.univ.filter fun x : Fin (p ^ K) => goodY p K V δ' k x).card : ℝ) /
      ((p ^ K : ℕ) : ℝ)
      ≤ 45 / (mk p k V : ℝ) := by
  classical
  have hk : k + 1 ≤ K := by omega
  let P1 : ℕ := p ^ (K - k - 1)
  let U : Finset ℤ := Uk p k V
  let condY : Fin P1 → Prop := fun r =>
    (3 : ℝ) * (mk p k V : ℝ) ≤
      5 * (((U.filter fun u =>
        distToInt ((u : ℝ) * (r.val : ℝ) / (P1 : ℝ)) ≤ p * δ')).card : ℝ)
  let Rfilter : Finset (Fin P1) := Finset.univ.filter fun r => condY r
  have hgoodY_iff : ∀ (q : Fin (p ^ k)) (d : Fin p) (r : Fin P1),
      goodY p K V δ' k (tripleEquiv p k K hk ((q, d), r)) ↔ condY r := by
    intro q d r
    let x : Fin (p ^ K) := tripleEquiv p k K hk ((q, d), r)
    let Px : ℝ → Prop := fun z =>
      distToInt (z * (((p ^ (k + 1) * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) ≤ p * δ'
    let Pr : ℝ → Prop := fun z =>
      distToInt (z * (r.val : ℝ) / (P1 : ℝ)) ≤ p * δ'
    have hpred : ∀ u : ℤ, Px (u : ℝ) ↔ Pr (u : ℝ) := by
      intro u
      have hdist := dist_pow_j_triple p k K (k + 1) hk (le_refl (k + 1))
        (by omega) hp.pos q d r u
      have hP1eq : p ^ (K - (k + 1)) = P1 := by
        dsimp [P1]
        rw [show K - (k + 1) = K - k - 1 by omega]
      have harg : (u : ℝ) * ((r.val : ℝ) / (P1 : ℝ)) =
          (u : ℝ) * (r.val : ℝ) / (P1 : ℝ) := by ring
      dsimp [Px, Pr, x]
      rw [hdist, hP1eq, harg]
    have hcard_eq : (((Uk p k V).filter Px).card : ℝ) =
        (((Uk p k V).filter Pr).card : ℝ) := by
      exact_mod_cast card_filter_image_congr (Uk p k V) hpred
    unfold goodY
    dsimp only [condY, U, Px, Pr]
    rw [show (((Uk p k V).filter fun u =>
        distToInt ((u : ℝ) * (((p ^ (k + 1) * (tripleEquiv p k K hk ((q, d), r)).val : ℕ) : ℝ)) /
          ((p ^ K : ℕ) : ℝ)) ≤ p * δ').card : ℝ)
        = (((Uk p k V).filter Px).card : ℝ) from rfl]
    rw [hcard_eq]
  let Gset : Finset (Fin (p ^ K)) :=
    Finset.univ.filter fun x => goodY p K V δ' k x
  have hcount : Gset.card = p ^ (k + 1) * Rfilter.card := by
    have hcard_filter : Gset.card =
        ∑ x : Fin (p ^ K), if goodY p K V δ' k x then (1 : ℕ) else 0 := by
      dsimp [Gset]
      rw [Finset.card_filter]
    rw [hcard_filter]
    have h1 : (∑ x : Fin (p ^ K),
          (if goodY p K V δ' k x then (1 : ℕ) else 0))
        = ∑ t : ((Fin (p ^ k) × Fin p) × Fin P1),
            (if goodY p K V δ' k (tripleEquiv p k K hk t) then (1 : ℕ) else 0) := by
      apply Fintype.sum_equiv (tripleEquiv p k K hk).symm
      intro x
      simp
    rw [h1, Fintype.sum_prod_type]
    have hinner : ∀ a : Fin (p ^ k) × Fin p,
        (∑ r : Fin P1, (if goodY p K V δ' k (tripleEquiv p k K hk (a, r))
          then (1 : ℕ) else 0)) = Rfilter.card := by
      intro a
      have hfun : (fun r : Fin P1 =>
            (if goodY p K V δ' k (tripleEquiv p k K hk (a, r)) then (1 : ℕ) else 0))
          = (fun r : Fin P1 => if condY r then (1 : ℕ) else 0) := by
        funext r
        rw [hgoodY_iff a.1 a.2 r]
      rw [hfun]
      dsimp [Rfilter]
      rw [Finset.card_filter]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    rw [nsmul_eq_mul]
    have hpkp : p ^ k * p = p ^ (k + 1) := (pow_succ p k).symm
    simp [hpkp]
  have hNsplit : p ^ K = p ^ (k + 1) * P1 := by
    dsimp [P1]
    rw [← pow_add]
    congr 1
    omega
  have hG_ratio : (Gset.card : ℝ) / ((p ^ K : ℕ) : ℝ) =
      (Rfilter.card : ℝ) / (P1 : ℝ) := by
    rw [hcount, hNsplit]
    have hpR0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast
    have hpR : (p : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hpR0
    have hP1R : (P1 : ℝ) ≠ 0 := by
      dsimp [P1]; exact_mod_cast (pow_pos hp.pos (K - k - 1)).ne'
    field_simp [hpR, hP1R]
  have hUcard : U.card = mk p k V := by
    dsimp [U]; exact Uk_card p k V hp hV_nz
  have hUposN : 0 < U.card := by rw [hUcard]; exact hm
  have hUne : U.Nonempty := Finset.card_pos.mp hUposN
  have hUnz : ∀ u ∈ U, u ≠ 0 := fun u hu =>
    Uk_ne_zero p k V hp hV_nz (by simpa [U] using hu)
  have hMlarge : ∀ u ∈ U, 2 * u.natAbs < P1 := by
    intro u hu
    have h := Uk_natAbs_bound p k K V hp hV_nz hK_parseval (by simpa [U] using hu)
    simpa [P1] using h
  have hδ0 : 0 ≤ p * δ' := mul_nonneg (Nat.cast_nonneg p) hδ_pos.le
  have hP1pos : 0 < P1 := by dsimp [P1]; exact pow_pos hp.pos _
  let Eparse : Finset (Fin P1) :=
    Finset.univ.filter fun y : Fin P1 =>
      (3 : ℝ) / 5 * (U.card : ℝ) ≤
        ((U.filter fun u => distToInt ((u : ℝ) * (y.val : ℝ) / (P1 : ℝ)) ≤
          p * δ').card : ℝ)
  have hEparse := parseval_five_special P1 hP1pos U hUne hUnz hMlarge (p * δ') hδ0 hδ_hi
  have hRE : Rfilter = Eparse := by
    ext r
    simp only [Rfilter, Eparse, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [condY]
    rw [hUcard]
    constructor <;> intro h <;> nlinarith
  have hR_le : (Rfilter.card : ℝ) / (P1 : ℝ) ≤ 45 / (mk p k V : ℝ) := by
    have hE := hEparse
    rw [hUcard] at hE
    rw [hRE]
    dsimp only [Eparse]
    rw [hUcard]
    exact hE
  change (Gset.card : ℝ) / ((p ^ K : ℕ) : ℝ) ≤ 45 / (mk p k V : ℝ)
  rw [hG_ratio]
  exact hR_le

private noncomputable def Sfun (p K : ℕ) (V : Finset ℤ) (δ' : ℝ) (I : Finset ℕ)
    (k : ℕ) (x : Fin (p ^ K)) : ℝ :=
  ∑ j ∈ I.filter (fun j => k ≤ j),
    if goodA p K V δ' j x then (mk p j V : ℝ) else 0

private noncomputable def Ffun (p K : ℕ) (V : Finset ℤ) (δ' : ℝ) (I : Finset ℕ)
    (lam : ℝ) (k : ℕ) : ℝ :=
  (((p ^ K : ℕ) : ℝ))⁻¹ *
    ∑ x : Fin (p ^ K), (Real.exp (lam * Sfun p K V δ' I k x) - 1)

private noncomputable def Gfun (p K : ℕ) (V : Finset ℤ) (δ' : ℝ) (I : Finset ℕ)
    (lam : ℝ) (k : ℕ) : ℝ :=
  (((p ^ K : ℕ) : ℝ))⁻¹ *
    ∑ x : Fin (p ^ K), Real.exp (lam * Sfun p K V δ' I k x)

private lemma S_succ (p K : ℕ) (V : Finset ℤ) (δ' : ℝ) (I : Finset ℕ) (k : ℕ)
    (hkI : k ∈ I) (x : Fin (p ^ K)) :
    Sfun p K V δ' I k x =
      (if goodA p K V δ' k x then (mk p k V : ℝ) else 0) +
        Sfun p K V δ' I (k + 1) x := by
  classical
  unfold Sfun
  have hfilter : I.filter (fun j => k ≤ j) = insert k (I.filter (fun j => k + 1 ≤ j)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hjI, hkj⟩
      rcases eq_or_lt_of_le hkj with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨hjI, by omega⟩
    · rintro (rfl | ⟨hjI, hk1⟩)
      · exact ⟨hkI, le_rfl⟩
      · exact ⟨hjI, by omega⟩
  rw [hfilter]
  have hknot : k ∉ I.filter (fun j => k + 1 ≤ j) := by simp
  rw [Finset.sum_insert hknot]

private lemma goodA_indep_ge (p k K j : ℕ) (hp : 0 < p)
    (δ' : ℝ) (V : Finset ℤ) (hk : k + 1 ≤ K) (hj1 : k + 1 ≤ j) (hjK : j < K)
    (q q' : Fin (p ^ k)) (d d' : Fin p) (r : Fin (p ^ (K - k - 1))) :
    goodA p K V δ' j (tripleEquiv p k K hk ((q, d), r)) ↔
      goodA p K V δ' j (tripleEquiv p k K hk ((q', d'), r)) := by
  classical
  let P1 : ℝ → Prop := fun z =>
    distToInt (z * (((p ^ j * (tripleEquiv p k K hk ((q, d), r)).val : ℕ) : ℝ)) /
      ((p ^ K : ℕ) : ℝ)) ≤ δ'
  let P2 : ℝ → Prop := fun z =>
    distToInt (z * (((p ^ j * (tripleEquiv p k K hk ((q', d'), r)).val : ℕ) : ℝ)) /
      ((p ^ K : ℕ) : ℝ)) ≤ δ'
  have hcard : ((Uk p j V).filter (fun z : ℝ => P1 z)).card =
      ((Uk p j V).filter (fun z : ℝ => P2 z)).card := by
    apply card_filter_image_congr
    intro u
    have h1 := dist_pow_j_triple p k K j hk hj1 hjK hp q d r u
    have h2 := dist_pow_j_triple p k K j hk hj1 hjK hp q' d' r u
    dsimp [P1, P2]
    rw [h1, h2]
  have hcardR : ((Finset.filter P1 (Uk p j V)).card : ℝ) =
      ((Finset.filter P2 (Uk p j V)).card : ℝ) := by
    exact_mod_cast hcard
  unfold goodA
  dsimp only [P1, P2] at hcardR ⊢
  rw [hcardR]

private lemma goodY_indep (p k K : ℕ) (hp : 0 < p) (δ' : ℝ) (V : Finset ℤ)
    (hk : k + 1 ≤ K) (hjK : k + 1 < K)
    (q q' : Fin (p ^ k)) (d d' : Fin p) (r : Fin (p ^ (K - k - 1))) :
    goodY p K V δ' k (tripleEquiv p k K hk ((q, d), r)) ↔
      goodY p K V δ' k (tripleEquiv p k K hk ((q', d'), r)) := by
  classical
  let P1 : ℝ → Prop := fun z =>
    distToInt (z * (((p ^ (k + 1) * (tripleEquiv p k K hk ((q, d), r)).val : ℕ) : ℝ)) /
      ((p ^ K : ℕ) : ℝ)) ≤ p * δ'
  let P2 : ℝ → Prop := fun z =>
    distToInt (z * (((p ^ (k + 1) * (tripleEquiv p k K hk ((q', d'), r)).val : ℕ) : ℝ)) /
      ((p ^ K : ℕ) : ℝ)) ≤ p * δ'
  have hcard : ((Uk p k V).filter (fun z : ℝ => P1 z)).card =
      ((Uk p k V).filter (fun z : ℝ => P2 z)).card := by
    apply card_filter_image_congr
    intro u
    have h1 := dist_pow_j_triple p k K (k + 1) hk (le_refl (k + 1)) hjK hp q d r u
    have h2 := dist_pow_j_triple p k K (k + 1) hk (le_refl (k + 1)) hjK hp q' d' r u
    dsimp [P1, P2]
    rw [h1, h2]
  have hcardR : ((Finset.filter P1 (Uk p k V)).card : ℝ) =
      ((Finset.filter P2 (Uk p k V)).card : ℝ) := by
    exact_mod_cast hcard
  unfold goodY
  dsimp only [P1, P2] at hcardR ⊢
  rw [hcardR]

private lemma Sfun_indep (p K : ℕ) (V : Finset ℤ) (δ' : ℝ) (I : Finset ℕ)
    (k : ℕ) (hk : k + 1 ≤ K) (hp : 0 < p)
    (hI : ∀ j ∈ I, j < K - 1)
    (q q' : Fin (p ^ k)) (d d' : Fin p) (r : Fin (p ^ (K - k - 1))) :
    Sfun p K V δ' I (k + 1) (tripleEquiv p k K hk ((q, d), r)) =
      Sfun p K V δ' I (k + 1) (tripleEquiv p k K hk ((q', d'), r)) := by
  classical
  unfold Sfun
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_filter] at hj
  have hjJ := goodA_indep_ge p k K j hp δ' V hk hj.2
    (by have := hI j hj.1; omega) q q' d d' r
  by_cases h : goodA p K V δ' j (tripleEquiv p k K hk ((q, d), r))
  · rw [if_pos h, if_pos (hjJ.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hjJ.mpr h'))]

private lemma fiber_goodA_le (p K : ℕ) (hp : Nat.Prime p)
    (δ' : ℝ) (hδ_hi : (p : ℝ) * δ' ≤ 1 / 16)
    (V : Finset ℤ) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (k : ℕ) (hk : k + 1 ≤ K) (hk2 : k < K - 1) (hm : 0 < mk p k V)
    (q : Fin (p ^ k)) (r : Fin (p ^ (K - k - 1))) :
    (∑ d : Fin p,
        if goodA p K V δ' k (tripleEquiv p k K hk ((q, d), r)) then (1 : ℝ) else 0)
      ≤ if goodY p K V δ' k (tripleEquiv p k K hk ((q, ⟨0, hp.pos⟩), r)) then 1 else 0 := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  by_cases hY : goodY p K V δ' k (tripleEquiv p k K hk ((q, ⟨0, hp.pos⟩), r))
  · rw [if_pos hY]
    have hsum_eq : (∑ d : Fin p,
          if goodA p K V δ' k (tripleEquiv p k K hk ((q, d), r)) then (1 : ℝ) else 0)
        = ((Finset.univ.filter fun d : Fin p =>
            goodA p K V δ' k (tripleEquiv p k K hk ((q, d), r))).card : ℝ) := by
      have hb : (∑ d : Fin p,
            (if goodA p K V δ' k (tripleEquiv p k K hk ((q, d), r)) then (1 : ℝ) else 0))
          = ((Finset.univ.filter fun d : Fin p =>
              goodA p K V δ' k (tripleEquiv p k K hk ((q, d), r))).card : ℝ) :=
        Finset.sum_boole (fun d : Fin p =>
          goodA p K V δ' k (tripleEquiv p k K hk ((q, d), r))) Finset.univ
      exact hb
    rw [hsum_eq]
    have hcard_le : (Finset.univ.filter fun d : Fin p =>
        goodA p K V δ' k (tripleEquiv p k K hk ((q, d), r))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact goodA_fiber_unique p k K hp δ' hδ_hi V hV_nz hk hm q r ha.2 hb.2
    exact_mod_cast hcard_le
  · rw [if_neg hY]
    have hzero : ∀ d : Fin p,
        ¬ goodA p K V δ' k (tripleEquiv p k K hk ((q, d), r)) := by
      intro d hA
      have hYd := goodA_imp_goodY p K hp.pos V δ' k
        (tripleEquiv p k K hk ((q, d), r)) hA
      have hY0 := (goodY_indep p k K hp.pos δ' V hk (by omega) q q d ⟨0, hp.pos⟩ r).mp hYd
      exact hY hY0
    have hsum0 : (∑ d : Fin p,
          if goodA p K V δ' k (tripleEquiv p k K hk ((q, d), r)) then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      rw [if_neg (hzero d)]
    rw [hsum0]

private lemma T_sum_bound (p K : ℕ) (hpp : Nat.Prime p)
    (δ' : ℝ) (hδ_hi : (p : ℝ) * δ' ≤ 1 / 16)
    (V : Finset ℤ) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (k : ℕ) (hk2 : k < K - 1) (hm : 0 < mk p k V)
    (I : Finset ℕ) (hIrange : ∀ j ∈ I, j < K - 1)
    (lam : ℝ) :
    (∑ x : Fin (p ^ K),
        if goodA p K V δ' k x then Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0)
      ≤ (1 / (p : ℝ)) *
        (∑ x : Fin (p ^ K),
          if goodY p K V δ' k x then Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0) := by
  classical
  have hk : k + 1 ≤ K := by omega
  have hkj : k + 1 < K := by omega
  have hp0 : 0 < p := hpp.pos
  haveI hp_ne : NeZero p := ⟨hpp.ne_zero⟩
  haveI hpk_ne : NeZero (p ^ k) := ⟨pow_ne_zero k hpp.ne_zero⟩
  let e := tripleEquiv p k K hk
  let d0 : Fin p := ⟨0, hp0⟩
  let Sr : Fin (p ^ (K - k - 1)) → ℝ := fun r =>
    Sfun p K V δ' I (k + 1) (e ((0, d0), r))
  let Yr : Fin (p ^ (K - k - 1)) → Prop := fun r =>
    goodY p K V δ' k (e ((0, d0), r))
  have hS_eq : ∀ (q : Fin (p ^ k)) (d : Fin p) (r : Fin (p ^ (K - k - 1))),
      Sfun p K V δ' I (k + 1) (e ((q, d), r)) = Sr r := by
    intro q d r
    dsimp [e, Sr]
    exact Sfun_indep p K V δ' I k hk hp0 hIrange q 0 d d0 r
  have hY_eq : ∀ (q : Fin (p ^ k)) (d : Fin p) (r : Fin (p ^ (K - k - 1))),
      goodY p K V δ' k (e ((q, d), r)) ↔ Yr r := by
    intro q d r
    dsimp [e, Yr]
    exact goodY_indep p k K hp0 δ' V hk hkj q 0 d d0 r
  have hsum_equiv : ∀ (F : Fin (p ^ K) → ℝ),
      (∑ x : Fin (p ^ K), F x)
        = ∑ q : Fin (p ^ k), ∑ d : Fin p, ∑ r : Fin (p ^ (K - k - 1)),
            F (e ((q, d), r)) := by
    intro F
    calc (∑ x : Fin (p ^ K), F x)
        = ∑ t : ((Fin (p ^ k) × Fin p) × Fin (p ^ (K - k - 1))), F (e t) := by
            apply Fintype.sum_equiv e.symm
            intro x
            simp [e]
      _ = ∑ a : Fin (p ^ k) × Fin p,
            ∑ r : Fin (p ^ (K - k - 1)), F (e (a, r)) := by
            rw [Fintype.sum_prod_type]
      _ = ∑ q : Fin (p ^ k), ∑ d : Fin p,
            ∑ r : Fin (p ^ (K - k - 1)), F (e ((q, d), r)) := by
            rw [Fintype.sum_prod_type]
  let F_L : Fin (p ^ K) → ℝ := fun x =>
    if goodA p K V δ' k x then Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0
  let F_R : Fin (p ^ K) → ℝ := fun x =>
    if goodY p K V δ' k x then Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0
  change (∑ x : Fin (p ^ K), F_L x) ≤
    (1 / (p : ℝ)) * (∑ x : Fin (p ^ K), F_R x)
  rw [hsum_equiv F_L, hsum_equiv F_R]
  have hL2 : (∑ q : Fin (p ^ k), ∑ d : Fin p, ∑ r : Fin (p ^ (K - k - 1)),
        F_L (e ((q, d), r)))
      = ∑ q : Fin (p ^ k), ∑ d : Fin p, ∑ r : Fin (p ^ (K - k - 1)),
          (if goodA p K V δ' k (e ((q, d), r)) then (1 : ℝ) else 0) *
            Real.exp (lam * Sr r) := by
    apply Finset.sum_congr rfl; intro q hq
    apply Finset.sum_congr rfl; intro d hd
    apply Finset.sum_congr rfl; intro r hr
    have hseq := hS_eq q d r
    dsimp [F_L]
    by_cases hA : goodA p K V δ' k (e ((q, d), r))
    · rw [if_pos hA]
      have hexp : Real.exp (lam * Sfun p K V δ' I (k + 1) (e ((q, d), r))) =
          Real.exp (lam * Sr r) := by rw [hseq]
      rw [hexp]
      simp [hA]
    · rw [if_neg hA]
      simp [hA]
  have hL3 : (∑ q : Fin (p ^ k), ∑ d : Fin p, ∑ r : Fin (p ^ (K - k - 1)),
          (if goodA p K V δ' k (e ((q, d), r)) then (1 : ℝ) else 0) *
            Real.exp (lam * Sr r))
      = ∑ q : Fin (p ^ k), ∑ r : Fin (p ^ (K - k - 1)), ∑ d : Fin p,
          (if goodA p K V δ' k (e ((q, d), r)) then (1 : ℝ) else 0) *
            Real.exp (lam * Sr r) := by
    apply Finset.sum_congr rfl; intro q hq
    rw [Finset.sum_comm]
  rw [hL2, hL3]
  have hinner : ∀ (q : Fin (p ^ k)) (r : Fin (p ^ (K - k - 1))),
      (∑ d : Fin p, (if goodA p K V δ' k (e ((q, d), r)) then (1 : ℝ) else 0) *
          Real.exp (lam * Sr r))
        ≤ (if Yr r then (1 : ℝ) else 0) * Real.exp (lam * Sr r) := by
    intro q r
    have hfb := fiber_goodA_le p K hpp δ' hδ_hi V hV_nz k hk hk2 hm q r
    have hRif : (if goodY p K V δ' k (e ((q, d0), r)) then (1 : ℝ) else 0) =
        (if Yr r then (1 : ℝ) else 0) := by
      by_cases hY : Yr r
      · rw [if_pos ((hY_eq q d0 r).mpr hY), if_pos hY]
      · rw [if_neg (fun h' => hY ((hY_eq q d0 r).mp h')), if_neg hY]
    rw [hRif] at hfb
    calc (∑ d : Fin p, (if goodA p K V δ' k (e ((q, d), r)) then (1 : ℝ) else 0) *
          Real.exp (lam * Sr r))
        = (∑ d : Fin p, (if goodA p K V δ' k (e ((q, d), r)) then (1 : ℝ) else 0)) *
            Real.exp (lam * Sr r) := by rw [Finset.sum_mul]
      _ ≤ (if Yr r then (1 : ℝ) else 0) * Real.exp (lam * Sr r) :=
            mul_le_mul_of_nonneg_right hfb (Real.exp_pos _).le
  let C : Fin (p ^ (K - k - 1)) → ℝ := fun r =>
    (if Yr r then (1 : ℝ) else 0) * Real.exp (lam * Sr r)
  have hLbound : (∑ q : Fin (p ^ k), ∑ r : Fin (p ^ (K - k - 1)), ∑ d : Fin p,
        (if goodA p K V δ' k (e ((q, d), r)) then (1 : ℝ) else 0) *
          Real.exp (lam * Sr r))
      ≤ (p ^ k : ℝ) * ∑ r : Fin (p ^ (K - k - 1)), C r := by
    calc (∑ q : Fin (p ^ k), ∑ r : Fin (p ^ (K - k - 1)), ∑ d : Fin p,
          (if goodA p K V δ' k (e ((q, d), r)) then (1 : ℝ) else 0) *
            Real.exp (lam * Sr r))
        ≤ ∑ q : Fin (p ^ k), ∑ r : Fin (p ^ (K - k - 1)), C r := by
            apply Finset.sum_le_sum; intro q hq
            apply Finset.sum_le_sum; intro r hr
            exact hinner q r
      _ = ∑ q : Fin (p ^ k), (∑ r : Fin (p ^ (K - k - 1)), C r) := rfl
      _ = (p ^ k : ℝ) * ∑ r : Fin (p ^ (K - k - 1)), C r := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp
  have hR2 : (∑ q : Fin (p ^ k), ∑ d : Fin p, ∑ r : Fin (p ^ (K - k - 1)),
        F_R (e ((q, d), r)))
      = ∑ q : Fin (p ^ k), ∑ d : Fin p, ∑ r : Fin (p ^ (K - k - 1)), C r := by
    apply Finset.sum_congr rfl; intro q hq
    apply Finset.sum_congr rfl; intro d hd
    apply Finset.sum_congr rfl; intro r hr
    have hseq := hS_eq q d r
    have hYiff := hY_eq q d r
    dsimp [F_R, C]
    by_cases hY : Yr r
    · rw [if_pos (hYiff.mpr hY), if_pos hY, one_mul]
      rw [hseq]
    · rw [if_neg (fun h' => hY (hYiff.mp h')), if_neg hY, zero_mul]
  have hRfac : (∑ q : Fin (p ^ k), ∑ d : Fin p, ∑ r : Fin (p ^ (K - k - 1)), C r)
      = (p ^ k : ℝ) * (p : ℝ) * ∑ r : Fin (p ^ (K - k - 1)), C r := by
    calc (∑ q : Fin (p ^ k), ∑ d : Fin p, ∑ r : Fin (p ^ (K - k - 1)), C r)
        = ∑ q : Fin (p ^ k), (p : ℝ) * ∑ r : Fin (p ^ (K - k - 1)), C r := by
            apply Finset.sum_congr rfl; intro q hq
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (p ^ k : ℝ) * ((p : ℝ) * ∑ r : Fin (p ^ (K - k - 1)), C r) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp
      _ = (p ^ k : ℝ) * (p : ℝ) * ∑ r : Fin (p ^ (K - k - 1)), C r := by ring
  rw [hR2, hRfac]
  have hres : (1 / (p : ℝ)) * ((p ^ k : ℝ) * (p : ℝ) *
      ∑ r : Fin (p ^ (K - k - 1)), C r) =
      (p ^ k : ℝ) * ∑ r : Fin (p ^ (K - k - 1)), C r := by
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    field_simp [hpR]
  rw [hres]
  exact hLbound

private lemma Sfun_nonneg (p K : ℕ) (V : Finset ℤ) (δ' : ℝ) (I : Finset ℕ)
    (k : ℕ) (x : Fin (p ^ K)) : 0 ≤ Sfun p K V δ' I k x := by
  unfold Sfun
  apply Finset.sum_nonneg
  intro j hj
  split_ifs <;> positivity

private lemma Ffun_nonneg (p K : ℕ) (V : Finset ℤ) (δ' : ℝ) (I : Finset ℕ)
    (lam : ℝ) (hlam : 0 ≤ lam) (k : ℕ) :
    0 ≤ Ffun p K V δ' I lam k := by
  unfold Ffun
  have hsum : 0 ≤ ∑ x : Fin (p ^ K), (Real.exp (lam * Sfun p K V δ' I k x) - 1) := by
    apply Finset.sum_nonneg
    intro x hx
    have h1 : 1 ≤ Real.exp (lam * Sfun p K V δ' I k x) :=
      Real.one_le_exp (mul_nonneg hlam (Sfun_nonneg p K V δ' I k x))
    linarith
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hsum

private lemma Gfun_nonneg (p K : ℕ) (V : Finset ℤ) (δ' : ℝ) (I : Finset ℕ)
    (lam : ℝ) (k : ℕ) :
    0 ≤ Gfun p K V δ' I lam k := by
  unfold Gfun
  have hsum : 0 ≤ ∑ x : Fin (p ^ K), Real.exp (lam * Sfun p K V δ' I k x) :=
    Finset.sum_nonneg (fun x hx => (Real.exp_pos _).le)
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hsum

private lemma exp_S_succ (p K : ℕ) (V : Finset ℤ) (δ' : ℝ) (I : Finset ℕ) (k : ℕ)
    (hkI : k ∈ I) (lam : ℝ) (x : Fin (p ^ K)) :
    Real.exp (lam * Sfun p K V δ' I k x)
      = Real.exp (lam * Sfun p K V δ' I (k + 1) x) +
        (if goodA p K V δ' k x then (Real.exp (lam * (mk p k V : ℝ)) - 1) *
          Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0) := by
  rw [S_succ p K V δ' I k hkI x]
  by_cases hA : goodA p K V δ' k x
  · rw [if_pos hA]
    have harg : lam * ((mk p k V : ℝ) + Sfun p K V δ' I (k + 1) x) =
        lam * (mk p k V : ℝ) + lam * Sfun p K V δ' I (k + 1) x := by ring
    rw [harg, Real.exp_add]
    have hexp : Real.exp (lam * (mk p k V : ℝ)) =
        1 + (Real.exp (lam * (mk p k V : ℝ)) - 1) := by ring
    rw [hexp]
    rw [if_pos hA]
    ring
  · rw [if_neg hA]
    simp [hA]

private lemma F_rec (p K : ℕ) (hpp : Nat.Prime p)
    (δ' : ℝ) (hδ_pos : 0 < δ') (hδ_hi : (p : ℝ) * δ' ≤ 1 / 16)
    (V : Finset ℤ) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (hK_parseval : ∀ v ∈ V, 2 * v.natAbs < p ^ (K - padicValNat p v.natAbs - 1))
    (I : Finset ℕ) (hIrange : ∀ j ∈ I, j < K - 1)
    (hIpos : ∀ j ∈ I, 0 < mk p j V)
    (k : ℕ) (hkI : k ∈ I) (lam : ℝ) (hlam : 0 ≤ lam) :
    Ffun p K V δ' I lam k ≤
      Real.exp ((Real.exp (lam * (mk p k V : ℝ)) - 1) / (p : ℝ)) *
          Ffun p K V δ' I lam (k + 1) +
        (45 / (p : ℝ)) * ((Real.exp (lam * (mk p k V : ℝ)) - 1) / (mk p k V : ℝ)) := by
  classical
  have hk2 := hIrange k hkI
  have hm := hIpos k hkI
  have hE_nonneg : 0 ≤ Real.exp (lam * (mk p k V : ℝ)) - 1 := by
    have h1 : 1 ≤ Real.exp (lam * (mk p k V : ℝ)) :=
      Real.one_le_exp (mul_nonneg hlam (Nat.cast_nonneg _))
    linarith
  have h_expand : (∑ x : Fin (p ^ K), (Real.exp (lam * Sfun p K V δ' I k x) - 1))
      = (∑ x : Fin (p ^ K), (Real.exp (lam * Sfun p K V δ' I (k + 1) x) - 1))
        + (Real.exp (lam * (mk p k V : ℝ)) - 1) *
          (∑ x : Fin (p ^ K), if goodA p K V δ' k x then
            Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [exp_S_succ p K V δ' I k hkI lam x]
    by_cases hA : goodA p K V δ' k x
    · simp only [if_pos hA]; ring
    · simp only [if_neg hA]; ring
  have hFexpand : Ffun p K V δ' I lam k =
      Ffun p K V δ' I lam (k + 1) +
        (((p ^ K : ℕ) : ℝ))⁻¹ * ((Real.exp (lam * (mk p k V : ℝ)) - 1) *
          (∑ x : Fin (p ^ K), if goodA p K V δ' k x then
            Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0)) := by
    unfold Ffun
    rw [h_expand]
    ring
  have hTle := T_sum_bound p K hpp δ' hδ_hi V hV_nz k hk2 hm I hIrange lam
  have hexp_ge_one : ∀ x : Fin (p ^ K),
      1 ≤ Real.exp (lam * Sfun p K V δ' I (k + 1) x) := by
    intro x
    exact Real.one_le_exp (mul_nonneg hlam (Sfun_nonneg p K V δ' I (k + 1) x))
  have hpoint : ∀ x : Fin (p ^ K),
      (if goodY p K V δ' k x then Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0)
        ≤ (Real.exp (lam * Sfun p K V δ' I (k + 1) x) - 1) +
            (if goodY p K V δ' k x then (1 : ℝ) else 0) := by
    intro x
    by_cases hY : goodY p K V δ' k x
    · rw [if_pos hY, if_pos hY]
      have := hexp_ge_one x
      linarith
    · rw [if_neg hY, if_neg hY]
      have := hexp_ge_one x
      linarith
  have hRsum_le : (∑ x : Fin (p ^ K),
        if goodY p K V δ' k x then Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0)
      ≤ (∑ x : Fin (p ^ K), (Real.exp (lam * Sfun p K V δ' I (k + 1) x) - 1)) +
        ((Finset.univ.filter fun x : Fin (p ^ K) => goodY p K V δ' k x).card : ℝ) := by
    calc (∑ x : Fin (p ^ K),
          if goodY p K V δ' k x then Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0)
        ≤ ∑ x : Fin (p ^ K), ((Real.exp (lam * Sfun p K V δ' I (k + 1) x) - 1) +
            (if goodY p K V δ' k x then (1 : ℝ) else 0)) :=
              Finset.sum_le_sum (fun x hx => hpoint x)
      _ = (∑ x : Fin (p ^ K), (Real.exp (lam * Sfun p K V δ' I (k + 1) x) - 1)) +
            ∑ x : Fin (p ^ K), (if goodY p K V δ' k x then (1 : ℝ) else 0) := by
              rw [Finset.sum_add_distrib]
      _ = (∑ x : Fin (p ^ K), (Real.exp (lam * Sfun p K V δ' I (k + 1) x) - 1)) +
            ((Finset.univ.filter fun x : Fin (p ^ K) => goodY p K V δ' k x).card : ℝ) := by
              congr 1
              exact Finset.sum_boole (fun x : Fin (p ^ K) =>
                goodY p K V δ' k x) Finset.univ
  have hYcard := goodY_card_bound p K hpp δ' hδ_pos hδ_hi V hV_nz hK_parseval k hk2 hm
  have hC_le : (((p ^ K : ℕ) : ℝ))⁻¹ *
        ((Finset.univ.filter fun x : Fin (p ^ K) => goodY p K V δ' k x).card : ℝ)
      ≤ 45 / (mk p k V : ℝ) := by
    have h := hYcard
    rw [div_eq_mul_inv] at h
    simpa [mul_comm] using h
  have h1p : 0 ≤ 1 / (p : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg p)
  have hNinv : 0 ≤ (((p ^ K : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hTle' : (∑ x : Fin (p ^ K),
        if goodA p K V δ' k x then Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0)
      ≤ (1 / (p : ℝ)) *
        ((∑ x : Fin (p ^ K), (Real.exp (lam * Sfun p K V δ' I (k + 1) x) - 1)) +
          ((Finset.univ.filter fun x : Fin (p ^ K) => goodY p K V δ' k x).card : ℝ)) :=
    hTle.trans (mul_le_mul_of_nonneg_left hRsum_le h1p)
  have hNinvT : (((p ^ K : ℕ) : ℝ))⁻¹ *
        (∑ x : Fin (p ^ K),
          if goodA p K V δ' k x then Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0)
      ≤ (1 / (p : ℝ)) * (Ffun p K V δ' I lam (k + 1) + 45 / (mk p k V : ℝ)) := by
    calc (((p ^ K : ℕ) : ℝ))⁻¹ *
          (∑ x : Fin (p ^ K),
            if goodA p K V δ' k x then Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0)
        ≤ (((p ^ K : ℕ) : ℝ))⁻¹ * ((1 / (p : ℝ)) *
            ((∑ x : Fin (p ^ K), (Real.exp (lam * Sfun p K V δ' I (k + 1) x) - 1)) +
              ((Finset.univ.filter fun x : Fin (p ^ K) => goodY p K V δ' k x).card : ℝ))) :=
              mul_le_mul_of_nonneg_left hTle' hNinv
      _ = (1 / (p : ℝ)) * (Ffun p K V δ' I lam (k + 1) +
            (((p ^ K : ℕ) : ℝ))⁻¹ *
              ((Finset.univ.filter fun x : Fin (p ^ K) => goodY p K V δ' k x).card : ℝ)) := by
              unfold Ffun
              ring
      _ ≤ (1 / (p : ℝ)) * (Ffun p K V δ' I lam (k + 1) + 45 / (mk p k V : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ h1p
              exact add_le_add le_rfl hC_le
  have hFle : Ffun p K V δ' I lam k ≤
      Ffun p K V δ' I lam (k + 1) +
        (Real.exp (lam * (mk p k V : ℝ)) - 1) *
          ((1 / (p : ℝ)) * (Ffun p K V δ' I lam (k + 1) + 45 / (mk p k V : ℝ))) := by
    rw [hFexpand]
    refine add_le_add le_rfl ?_
    have hEq : (((p ^ K : ℕ) : ℝ))⁻¹ *
          ((Real.exp (lam * (mk p k V : ℝ)) - 1) *
            (∑ x : Fin (p ^ K), if goodA p K V δ' k x then
              Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0))
        = (Real.exp (lam * (mk p k V : ℝ)) - 1) *
          ((((p ^ K : ℕ) : ℝ))⁻¹ *
            (∑ x : Fin (p ^ K), if goodA p K V δ' k x then
              Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0)) := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hNinvT hE_nonneg
  have hstep : Ffun p K V δ' I lam k ≤
      (1 + (Real.exp (lam * (mk p k V : ℝ)) - 1) / (p : ℝ)) *
          Ffun p K V δ' I lam (k + 1) +
        (45 / (p : ℝ)) * ((Real.exp (lam * (mk p k V : ℝ)) - 1) / (mk p k V : ℝ)) := by
    refine hFle.trans (le_of_eq ?_)
    ring
  have hcoef : 1 + (Real.exp (lam * (mk p k V : ℝ)) - 1) / (p : ℝ) ≤
      Real.exp ((Real.exp (lam * (mk p k V : ℝ)) - 1) / (p : ℝ)) := by
    have h := Real.add_one_le_exp ((Real.exp (lam * (mk p k V : ℝ)) - 1) / (p : ℝ))
    linarith
  have hFnext_nonneg : 0 ≤ Ffun p K V δ' I lam (k + 1) :=
    Ffun_nonneg p K V δ' I lam hlam (k + 1)
  have hbound1 : (1 + (Real.exp (lam * (mk p k V : ℝ)) - 1) / (p : ℝ)) *
      Ffun p K V δ' I lam (k + 1)
      ≤ Real.exp ((Real.exp (lam * (mk p k V : ℝ)) - 1) / (p : ℝ)) *
          Ffun p K V δ' I lam (k + 1) :=
    mul_le_mul_of_nonneg_right hcoef hFnext_nonneg
  linarith [hstep, hbound1]

private lemma G_rec (p K : ℕ) (hpp : Nat.Prime p)
    (δ' : ℝ) (hδ_hi : (p : ℝ) * δ' ≤ 1 / 16)
    (V : Finset ℤ) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (I : Finset ℕ) (hIrange : ∀ j ∈ I, j < K - 1)
    (hIpos : ∀ j ∈ I, 0 < mk p j V)
    (k : ℕ) (hkI : k ∈ I) (lam : ℝ) (hlam : 0 ≤ lam) :
    Gfun p K V δ' I lam k ≤
      Real.exp ((Real.exp (lam * (mk p k V : ℝ)) - 1) / (p : ℝ)) *
        Gfun p K V δ' I lam (k + 1) := by
  classical
  have hk2 := hIrange k hkI
  have hm := hIpos k hkI
  have hE_nonneg : 0 ≤ Real.exp (lam * (mk p k V : ℝ)) - 1 := by
    have h1 : 1 ≤ Real.exp (lam * (mk p k V : ℝ)) :=
      Real.one_le_exp (mul_nonneg hlam (Nat.cast_nonneg _))
    linarith
  have h_expand : (∑ x : Fin (p ^ K), Real.exp (lam * Sfun p K V δ' I k x))
      = (∑ x : Fin (p ^ K), Real.exp (lam * Sfun p K V δ' I (k + 1) x))
        + (Real.exp (lam * (mk p k V : ℝ)) - 1) *
          (∑ x : Fin (p ^ K), if goodA p K V δ' k x then
            Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [exp_S_succ p K V δ' I k hkI lam x]
    by_cases hA : goodA p K V δ' k x
    · simp only [if_pos hA]
    · simp only [if_neg hA]; ring
  have hGexpand : Gfun p K V δ' I lam k =
      Gfun p K V δ' I lam (k + 1) +
        (((p ^ K : ℕ) : ℝ))⁻¹ * ((Real.exp (lam * (mk p k V : ℝ)) - 1) *
          (∑ x : Fin (p ^ K), if goodA p K V δ' k x then
            Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0)) := by
    unfold Gfun
    rw [h_expand]
    ring
  have hTle := T_sum_bound p K hpp δ' hδ_hi V hV_nz k hk2 hm I hIrange lam
  have hRsum_le : (∑ x : Fin (p ^ K),
        if goodY p K V δ' k x then Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0)
      ≤ ∑ x : Fin (p ^ K), Real.exp (lam * Sfun p K V δ' I (k + 1) x) := by
    apply Finset.sum_le_sum
    intro x hx
    by_cases hY : goodY p K V δ' k x
    · rw [if_pos hY]
    · rw [if_neg hY]
      exact (Real.exp_pos _).le
  have h1p : 0 ≤ 1 / (p : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg p)
  have hNinv : 0 ≤ (((p ^ K : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hTle' : (∑ x : Fin (p ^ K),
        if goodA p K V δ' k x then Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0)
      ≤ (1 / (p : ℝ)) *
        ∑ x : Fin (p ^ K), Real.exp (lam * Sfun p K V δ' I (k + 1) x) :=
    hTle.trans (mul_le_mul_of_nonneg_left hRsum_le h1p)
  have hNinvT : (((p ^ K : ℕ) : ℝ))⁻¹ *
        (∑ x : Fin (p ^ K),
          if goodA p K V δ' k x then Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0)
      ≤ (1 / (p : ℝ)) * Gfun p K V δ' I lam (k + 1) := by
    calc (((p ^ K : ℕ) : ℝ))⁻¹ *
          (∑ x : Fin (p ^ K),
            if goodA p K V δ' k x then Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0)
        ≤ (((p ^ K : ℕ) : ℝ))⁻¹ * ((1 / (p : ℝ)) *
            ∑ x : Fin (p ^ K), Real.exp (lam * Sfun p K V δ' I (k + 1) x)) :=
              mul_le_mul_of_nonneg_left hTle' hNinv
      _ = (1 / (p : ℝ)) * (((p ^ K : ℕ) : ℝ))⁻¹ *
            ∑ x : Fin (p ^ K), Real.exp (lam * Sfun p K V δ' I (k + 1) x) := by ring
      _ = (1 / (p : ℝ)) * Gfun p K V δ' I lam (k + 1) := by
            unfold Gfun
            ring
  have hGle : Gfun p K V δ' I lam k ≤
      Gfun p K V δ' I lam (k + 1) +
        (Real.exp (lam * (mk p k V : ℝ)) - 1) *
          ((1 / (p : ℝ)) * Gfun p K V δ' I lam (k + 1)) := by
    rw [hGexpand]
    refine add_le_add le_rfl ?_
    have hEq : (((p ^ K : ℕ) : ℝ))⁻¹ *
          ((Real.exp (lam * (mk p k V : ℝ)) - 1) *
            (∑ x : Fin (p ^ K), if goodA p K V δ' k x then
              Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0))
        = (Real.exp (lam * (mk p k V : ℝ)) - 1) *
          ((((p ^ K : ℕ) : ℝ))⁻¹ *
            (∑ x : Fin (p ^ K), if goodA p K V δ' k x then
              Real.exp (lam * Sfun p K V δ' I (k + 1) x) else 0)) := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hNinvT hE_nonneg
  have hstep : Gfun p K V δ' I lam k ≤
      (1 + (Real.exp (lam * (mk p k V : ℝ)) - 1) / (p : ℝ)) *
        Gfun p K V δ' I lam (k + 1) := by
    refine hGle.trans (le_of_eq ?_)
    ring
  have hcoef : 1 + (Real.exp (lam * (mk p k V : ℝ)) - 1) / (p : ℝ) ≤
      Real.exp ((Real.exp (lam * (mk p k V : ℝ)) - 1) / (p : ℝ)) := by
    have h := Real.add_one_le_exp ((Real.exp (lam * (mk p k V : ℝ)) - 1) / (p : ℝ))
    linarith
  have hGnext_nonneg : 0 ≤ Gfun p K V δ' I lam (k + 1) :=
    Gfun_nonneg p K V δ' I lam (k + 1)
  exact hstep.trans (mul_le_mul_of_nonneg_right hcoef hGnext_nonneg)

private noncomputable def aRate (p : ℕ) (V : Finset ℤ) (lam : ℝ) (j : ℕ) : ℝ :=
  (Real.exp (lam * (mk p j V : ℝ)) - 1) / (p : ℝ)

private noncomputable def bRate (p : ℕ) (V : Finset ℤ) (lam : ℝ) (j : ℕ) : ℝ :=
  (45 / (p : ℝ)) * ((Real.exp (lam * (mk p j V : ℝ)) - 1) / (mk p j V : ℝ))

private lemma aRate_nonneg (p : ℕ) (V : Finset ℤ) (lam : ℝ) (hlam : 0 ≤ lam) (j : ℕ) :
    0 ≤ aRate p V lam j := by
  unfold aRate
  apply div_nonneg _ (Nat.cast_nonneg p)
  have h1 : 1 ≤ Real.exp (lam * (mk p j V : ℝ)) :=
    Real.one_le_exp (mul_nonneg hlam (Nat.cast_nonneg _))
  linarith

private lemma bRate_nonneg (p : ℕ) (V : Finset ℤ) (lam : ℝ) (hlam : 0 ≤ lam) (j : ℕ) :
    0 ≤ bRate p V lam j := by
  unfold bRate
  apply mul_nonneg
  · apply div_nonneg (by norm_num) (Nat.cast_nonneg p)
  · apply div_nonneg _ (Nat.cast_nonneg _)
    have h1 : 1 ≤ Real.exp (lam * (mk p j V : ℝ)) :=
      Real.one_le_exp (mul_nonneg hlam (Nat.cast_nonneg _))
    linarith

private lemma F_closed (p K : ℕ) (hpp : Nat.Prime p)
    (δ' : ℝ) (hδ_pos : 0 < δ') (hδ_hi : (p : ℝ) * δ' ≤ 1 / 16)
    (V : Finset ℤ) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (hK_parseval : ∀ v ∈ V, 2 * v.natAbs < p ^ (K - padicValNat p v.natAbs - 1))
    (I : Finset ℕ) (hIrange : ∀ j ∈ I, j < K - 1)
    (hIpos : ∀ j ∈ I, 0 < mk p j V)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    Ffun p K V δ' I lam 0 ≤
      Real.exp (∑ j ∈ I, aRate p V lam j) * (∑ j ∈ I, bRate p V lam j) := by
  classical
  have hAnonneg : ∀ j ∈ I, 0 ≤ aRate p V lam j := fun j hj =>
    aRate_nonneg p V lam hlam j
  have hBnonneg : ∀ j ∈ I, 0 ≤ bRate p V lam j := fun j hj =>
    bRate_nonneg p V lam hlam j
  let P : ℕ → Prop := fun k =>
    Ffun p K V δ' I lam k ≤
      Real.exp (∑ j ∈ I.filter (fun j => k ≤ j), aRate p V lam j) *
        (∑ j ∈ I.filter (fun j => k ≤ j), bRate p V lam j)
  have hmain : ∀ m : ℕ, ∀ k : ℕ, k + m = K - 1 → P k := by
    intro m
    induction m with
    | zero =>
        intro k hk
        have hkeq : k = K - 1 := by omega
        subst hkeq
        have hfilt : I.filter (fun j => K - 1 ≤ j) = ∅ := by
          ext j
          constructor
          · intro hj
            rw [Finset.mem_filter] at hj
            have := hIrange j hj.1
            omega
          · intro hj
            simp at hj
        have hS0 : ∀ x : Fin (p ^ K), Sfun p K V δ' I (K - 1) x = 0 := by
          intro x
          unfold Sfun
          rw [hfilt]
          simp
        have hF0 : Ffun p K V δ' I lam (K - 1) = 0 := by
          unfold Ffun
          simp_rw [hS0]
          simp
        dsimp only [P]
        rw [hF0, hfilt]
        simp
    | succ m ih =>
        intro k hk
        have hPnext : P (k + 1) := ih (k + 1) (by omega)
        dsimp only [P] at hPnext ⊢
        by_cases hkI : k ∈ I
        · have hfilt : I.filter (fun j => k ≤ j) =
              insert k (I.filter (fun j => k + 1 ≤ j)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hjI, hkj⟩
              rcases eq_or_lt_of_le hkj with h | h
              · exact Or.inl h.symm
              · exact Or.inr ⟨hjI, by omega⟩
            · rintro (rfl | ⟨hjI, hk1⟩)
              · exact ⟨hkI, le_rfl⟩
              · exact ⟨hjI, by omega⟩
          have hknot : k ∉ I.filter (fun j => k + 1 ≤ j) := by simp
          have hsumA : (∑ j ∈ I.filter (fun j => k ≤ j), aRate p V lam j)
              = aRate p V lam k +
                ∑ j ∈ I.filter (fun j => k + 1 ≤ j), aRate p V lam j := by
            rw [hfilt, Finset.sum_insert hknot]
          have hsumB : (∑ j ∈ I.filter (fun j => k ≤ j), bRate p V lam j)
              = bRate p V lam k +
                ∑ j ∈ I.filter (fun j => k + 1 ≤ j), bRate p V lam j := by
            rw [hfilt, Finset.sum_insert hknot]
          have hrec := F_rec p K hpp δ' hδ_pos hδ_hi V hV_nz hK_parseval
            I hIrange hIpos k hkI lam hlam
          have hrec' : Ffun p K V δ' I lam k ≤
              Real.exp (aRate p V lam k) * Ffun p K V δ' I lam (k + 1) +
                bRate p V lam k := by
            simpa [aRate, bRate] using hrec
          have hstep1 : Real.exp (aRate p V lam k) * Ffun p K V δ' I lam (k + 1)
              ≤ Real.exp (aRate p V lam k) *
                (Real.exp (∑ j ∈ I.filter (fun j => k + 1 ≤ j), aRate p V lam j) *
                  (∑ j ∈ I.filter (fun j => k + 1 ≤ j), bRate p V lam j)) :=
            mul_le_mul_of_nonneg_left hPnext (Real.exp_pos _).le
          have hAall_nonneg : 0 ≤ ∑ j ∈ I.filter (fun j => k ≤ j), aRate p V lam j :=
            Finset.sum_nonneg (fun j hj => hAnonneg j (Finset.mem_filter.mp hj).1)
          have hexpAall_ge1 : 1 ≤
              Real.exp (∑ j ∈ I.filter (fun j => k ≤ j), aRate p V lam j) :=
            Real.one_le_exp hAall_nonneg
          have hbk_nonneg : 0 ≤ bRate p V lam k := hBnonneg k hkI
          have hexp_eq : Real.exp (aRate p V lam k) *
                Real.exp (∑ j ∈ I.filter (fun j => k + 1 ≤ j), aRate p V lam j)
              = Real.exp (∑ j ∈ I.filter (fun j => k ≤ j), aRate p V lam j) := by
            rw [← Real.exp_add, hsumA]
          calc Ffun p K V δ' I lam k
              ≤ Real.exp (aRate p V lam k) * Ffun p K V δ' I lam (k + 1) +
                  bRate p V lam k := hrec'
            _ ≤ Real.exp (aRate p V lam k) *
                  (Real.exp (∑ j ∈ I.filter (fun j => k + 1 ≤ j), aRate p V lam j) *
                    (∑ j ∈ I.filter (fun j => k + 1 ≤ j), bRate p V lam j)) +
                  bRate p V lam k := by linarith [hstep1]
            _ = Real.exp (∑ j ∈ I.filter (fun j => k ≤ j), aRate p V lam j) *
                  (∑ j ∈ I.filter (fun j => k + 1 ≤ j), bRate p V lam j) +
                  bRate p V lam k := by rw [← mul_assoc, hexp_eq]
            _ ≤ Real.exp (∑ j ∈ I.filter (fun j => k ≤ j), aRate p V lam j) *
                  (∑ j ∈ I.filter (fun j => k + 1 ≤ j), bRate p V lam j) +
                  Real.exp (∑ j ∈ I.filter (fun j => k ≤ j), aRate p V lam j) *
                    bRate p V lam k := by
                refine add_le_add le_rfl ?_
                calc bRate p V lam k = 1 * bRate p V lam k := by ring
                  _ ≤ Real.exp (∑ j ∈ I.filter (fun j => k ≤ j), aRate p V lam j) *
                        bRate p V lam k :=
                        mul_le_mul_of_nonneg_right hexpAall_ge1 hbk_nonneg
            _ = Real.exp (∑ j ∈ I.filter (fun j => k ≤ j), aRate p V lam j) *
                  (bRate p V lam k +
                    ∑ j ∈ I.filter (fun j => k + 1 ≤ j), bRate p V lam j) := by ring
            _ = Real.exp (∑ j ∈ I.filter (fun j => k ≤ j), aRate p V lam j) *
                  (∑ j ∈ I.filter (fun j => k ≤ j), bRate p V lam j) := by rw [hsumB]
        · have hfilt : I.filter (fun j => k ≤ j) =
              I.filter (fun j => k + 1 ≤ j) := by
            ext j
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hjI, hkj⟩
              refine ⟨hjI, ?_⟩
              rcases eq_or_lt_of_le hkj with h | h
              · exact absurd (h.symm ▸ hjI) hkI
              · omega
            · rintro ⟨hjI, hkj⟩
              exact ⟨hjI, by omega⟩
          have hFeq : Ffun p K V δ' I lam k = Ffun p K V δ' I lam (k + 1) := by
            unfold Ffun
            have hS : Sfun p K V δ' I k = Sfun p K V δ' I (k + 1) := by
              funext x
              unfold Sfun
              rw [hfilt]
            rw [hS]
          rw [hFeq, hfilt]
          exact hPnext
  have h0 := hmain (K - 1) 0 (by omega)
  simpa [P] using h0

private lemma G_closed (p K : ℕ) (hpp : Nat.Prime p)
    (δ' : ℝ) (hδ_hi : (p : ℝ) * δ' ≤ 1 / 16)
    (V : Finset ℤ) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (I : Finset ℕ) (hIrange : ∀ j ∈ I, j < K - 1)
    (hIpos : ∀ j ∈ I, 0 < mk p j V)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    Gfun p K V δ' I lam 0 ≤ Real.exp (∑ j ∈ I, aRate p V lam j) := by
  classical
  let P : ℕ → Prop := fun k =>
    Gfun p K V δ' I lam k ≤
      Real.exp (∑ j ∈ I.filter (fun j => k ≤ j), aRate p V lam j)
  have hmain : ∀ m : ℕ, ∀ k : ℕ, k + m = K - 1 → P k := by
    intro m
    induction m with
    | zero =>
        intro k hk
        have hkeq : k = K - 1 := by omega
        subst hkeq
        have hfilt : I.filter (fun j => K - 1 ≤ j) = ∅ := by
          ext j
          constructor
          · intro hj
            rw [Finset.mem_filter] at hj
            have := hIrange j hj.1
            omega
          · intro hj
            simp at hj
        have hS0 : ∀ x : Fin (p ^ K), Sfun p K V δ' I (K - 1) x = 0 := by
          intro x
          unfold Sfun
          rw [hfilt]
          simp
        have hG0 : Gfun p K V δ' I lam (K - 1) = 1 := by
          unfold Gfun
          simp_rw [hS0]
          simp only [mul_zero, Real.exp_zero]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul, mul_one]
          have hN : ((p ^ K : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (pow_ne_zero K hpp.ne_zero)
          field_simp [hN]
        dsimp only [P]
        rw [hG0, hfilt]
        simp
    | succ m ih =>
        intro k hk
        have hPnext : P (k + 1) := ih (k + 1) (by omega)
        dsimp only [P] at hPnext ⊢
        by_cases hkI : k ∈ I
        · have hfilt : I.filter (fun j => k ≤ j) =
              insert k (I.filter (fun j => k + 1 ≤ j)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hjI, hkj⟩
              rcases eq_or_lt_of_le hkj with h | h
              · exact Or.inl h.symm
              · exact Or.inr ⟨hjI, by omega⟩
            · rintro (rfl | ⟨hjI, hk1⟩)
              · exact ⟨hkI, le_rfl⟩
              · exact ⟨hjI, by omega⟩
          have hknot : k ∉ I.filter (fun j => k + 1 ≤ j) := by simp
          have hsumA : (∑ j ∈ I.filter (fun j => k ≤ j), aRate p V lam j)
              = aRate p V lam k +
                ∑ j ∈ I.filter (fun j => k + 1 ≤ j), aRate p V lam j := by
            rw [hfilt, Finset.sum_insert hknot]
          have hrec := G_rec p K hpp δ' hδ_hi V hV_nz I hIrange hIpos k hkI lam hlam
          have hrec' : Gfun p K V δ' I lam k ≤
              Real.exp (aRate p V lam k) * Gfun p K V δ' I lam (k + 1) := by
            simpa [aRate] using hrec
          have hstep1 : Real.exp (aRate p V lam k) * Gfun p K V δ' I lam (k + 1)
              ≤ Real.exp (aRate p V lam k) *
                Real.exp (∑ j ∈ I.filter (fun j => k + 1 ≤ j), aRate p V lam j) :=
            mul_le_mul_of_nonneg_left hPnext (Real.exp_pos _).le
          calc Gfun p K V δ' I lam k
              ≤ Real.exp (aRate p V lam k) * Gfun p K V δ' I lam (k + 1) := hrec'
            _ ≤ Real.exp (aRate p V lam k) *
                  Real.exp (∑ j ∈ I.filter (fun j => k + 1 ≤ j), aRate p V lam j) := hstep1
            _ = Real.exp (∑ j ∈ I.filter (fun j => k ≤ j), aRate p V lam j) := by
                rw [← Real.exp_add, hsumA]
        · have hfilt : I.filter (fun j => k ≤ j) =
              I.filter (fun j => k + 1 ≤ j) := by
            ext j
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hjI, hkj⟩
              refine ⟨hjI, ?_⟩
              rcases eq_or_lt_of_le hkj with h | h
              · exact absurd (h.symm ▸ hjI) hkI
              · omega
            · rintro ⟨hjI, hkj⟩
              exact ⟨hjI, by omega⟩
          have hGeq : Gfun p K V δ' I lam k = Gfun p K V δ' I lam (k + 1) := by
            unfold Gfun
            have hS : Sfun p K V δ' I k = Sfun p K V δ' I (k + 1) := by
              funext x
              unfold Sfun
              rw [hfilt]
            rw [hS]
          rw [hGeq, hfilt]
          exact hPnext
  have h0 := hmain (K - 1) 0 (by omega)
  simpa [P] using h0

private lemma F_markov (p K : ℕ) (hpp : Nat.Prime p)
    (δ' : ℝ) (hδ_pos : 0 < δ') (hδ_hi : (p : ℝ) * δ' ≤ 1 / 16)
    (V : Finset ℤ) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (hK_parseval : ∀ v ∈ V, 2 * v.natAbs < p ^ (K - padicValNat p v.natAbs - 1))
    (I : Finset ℕ) (hIrange : ∀ j ∈ I, j < K - 1)
    (hIpos : ∀ j ∈ I, 0 < mk p j V)
    (lam : ℝ) (hlam : 0 ≤ lam) (t : ℝ)
    (hlt : Real.log 2 ≤ lam * t) :
    ((Finset.univ.filter fun x : Fin (p ^ K) =>
        t ≤ Sfun p K V δ' I 0 x).card : ℝ) /
      ((p ^ K : ℕ) : ℝ)
      ≤ 2 * Real.exp (-(lam * t)) *
        (Real.exp (∑ j ∈ I, aRate p V lam j) * (∑ j ∈ I, bRate p V lam j)) := by
  classical
  let Eset : Finset (Fin (p ^ K)) :=
    Finset.univ.filter fun x => t ≤ Sfun p K V δ' I 0 x
  have h2t : 2 ≤ Real.exp (lam * t) := by
    have h := Real.exp_le_exp.mpr hlt
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  have hpoint : ∀ x : Fin (p ^ K), x ∈ Eset →
      1 ≤ 2 * Real.exp (-(lam * t)) * (Real.exp (lam * Sfun p K V δ' I 0 x) - 1) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hSx : t ≤ Sfun p K V δ' I 0 x := hx.2
    have harg : lam * t ≤ lam * Sfun p K V δ' I 0 x :=
      mul_le_mul_of_nonneg_left hSx hlam
    have hexp_ge : Real.exp (lam * t) ≤ Real.exp (lam * Sfun p K V δ' I 0 x) :=
      Real.exp_le_exp.mpr harg
    have hexp_ge2 : 2 ≤ Real.exp (lam * Sfun p K V δ' I 0 x) := le_trans h2t hexp_ge
    have hhalf : (1 / 2 : ℝ) * Real.exp (lam * Sfun p K V δ' I 0 x) ≤
        Real.exp (lam * Sfun p K V δ' I 0 x) - 1 := by linarith
    have hprod : 2 * Real.exp (-(lam * t)) *
          ((1 / 2 : ℝ) * Real.exp (lam * Sfun p K V δ' I 0 x))
        = Real.exp (lam * (Sfun p K V δ' I 0 x - t)) := by
      have h1 : Real.exp (-(lam * t)) * Real.exp (lam * Sfun p K V δ' I 0 x)
          = Real.exp (lam * (Sfun p K V δ' I 0 x - t)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← h1]; ring
    have hone : 1 ≤ Real.exp (lam * (Sfun p K V δ' I 0 x - t)) := by
      apply Real.one_le_exp
      exact mul_nonneg hlam (by linarith)
    have hnonneg : 0 ≤ 2 * Real.exp (-(lam * t)) := by positivity
    have := mul_le_mul_of_nonneg_left hhalf hnonneg
    linarith [this, hprod, hone]
  have hcard_eq : (Eset.card : ℝ) = ∑ x ∈ Eset, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hEv_le : (Eset.card : ℝ) ≤
      2 * Real.exp (-(lam * t)) *
        ∑ x : Fin (p ^ K), (Real.exp (lam * Sfun p K V δ' I 0 x) - 1) := by
    rw [hcard_eq]
    calc ∑ x ∈ Eset, (1 : ℝ)
        ≤ ∑ x ∈ Eset, 2 * Real.exp (-(lam * t)) *
            (Real.exp (lam * Sfun p K V δ' I 0 x) - 1) :=
              Finset.sum_le_sum (fun x hx => hpoint x hx)
      _ = 2 * Real.exp (-(lam * t)) *
            ∑ x ∈ Eset, (Real.exp (lam * Sfun p K V δ' I 0 x) - 1) := by
              rw [Finset.mul_sum]
      _ ≤ 2 * Real.exp (-(lam * t)) *
            ∑ x : Fin (p ^ K), (Real.exp (lam * Sfun p K V δ' I 0 x) - 1) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Eset)
              intro x hx hxnot
              have h1 : 1 ≤ Real.exp (lam * Sfun p K V δ' I 0 x) :=
                Real.one_le_exp (mul_nonneg hlam (Sfun_nonneg p K V δ' I 0 x))
              linarith
  have hratio : (Eset.card : ℝ) / ((p ^ K : ℕ) : ℝ) ≤
      2 * Real.exp (-(lam * t)) * Ffun p K V δ' I lam 0 := by
    unfold Ffun
    calc (Eset.card : ℝ) / ((p ^ K : ℕ) : ℝ)
        ≤ (2 * Real.exp (-(lam * t)) *
            ∑ x : Fin (p ^ K), (Real.exp (lam * Sfun p K V δ' I 0 x) - 1)) /
            ((p ^ K : ℕ) : ℝ) := by
              apply div_le_div_of_nonneg_right hEv_le (Nat.cast_nonneg _)
      _ = 2 * Real.exp (-(lam * t)) *
            ((((p ^ K : ℕ) : ℝ))⁻¹ *
              ∑ x : Fin (p ^ K), (Real.exp (lam * Sfun p K V δ' I 0 x) - 1)) := by
              rw [div_eq_mul_inv]; ring
  refine hratio.trans ?_
  have hFc := F_closed p K hpp δ' hδ_pos hδ_hi V hV_nz hK_parseval I hIrange hIpos lam hlam
  exact mul_le_mul_of_nonneg_left hFc (by positivity)

private lemma G_markov (p K : ℕ) (hpp : Nat.Prime p)
    (δ' : ℝ) (hδ_hi : (p : ℝ) * δ' ≤ 1 / 16)
    (V : Finset ℤ) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (I : Finset ℕ) (hIrange : ∀ j ∈ I, j < K - 1)
    (hIpos : ∀ j ∈ I, 0 < mk p j V)
    (lam : ℝ) (hlam : 0 ≤ lam) (t : ℝ) :
    ((Finset.univ.filter fun x : Fin (p ^ K) =>
        t ≤ Sfun p K V δ' I 0 x).card : ℝ) /
      ((p ^ K : ℕ) : ℝ)
      ≤ Real.exp (∑ j ∈ I, aRate p V lam j - lam * t) := by
  classical
  let Eset : Finset (Fin (p ^ K)) :=
    Finset.univ.filter fun x => t ≤ Sfun p K V δ' I 0 x
  have hpoint : ∀ x : Fin (p ^ K), x ∈ Eset →
      1 ≤ Real.exp (-(lam * t)) * Real.exp (lam * Sfun p K V δ' I 0 x) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have harg : lam * t ≤ lam * Sfun p K V δ' I 0 x :=
      mul_le_mul_of_nonneg_left hx.2 hlam
    have h1 : Real.exp (-(lam * t)) * Real.exp (lam * Sfun p K V δ' I 0 x)
        = Real.exp (lam * (Sfun p K V δ' I 0 x - t)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    apply Real.one_le_exp
    exact mul_nonneg hlam (by linarith)
  have hcard_eq : (Eset.card : ℝ) = ∑ x ∈ Eset, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hEv_le : (Eset.card : ℝ) ≤
      Real.exp (-(lam * t)) *
        ∑ x : Fin (p ^ K), Real.exp (lam * Sfun p K V δ' I 0 x) := by
    rw [hcard_eq]
    calc ∑ x ∈ Eset, (1 : ℝ)
        ≤ ∑ x ∈ Eset, Real.exp (-(lam * t)) *
            Real.exp (lam * Sfun p K V δ' I 0 x) :=
              Finset.sum_le_sum (fun x hx => hpoint x hx)
      _ = Real.exp (-(lam * t)) *
            ∑ x ∈ Eset, Real.exp (lam * Sfun p K V δ' I 0 x) := by
              rw [Finset.mul_sum]
      _ ≤ Real.exp (-(lam * t)) *
            ∑ x : Fin (p ^ K), Real.exp (lam * Sfun p K V δ' I 0 x) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Eset)
                (fun x hx hxnot => (Real.exp_pos _).le)
  have hratio : (Eset.card : ℝ) / ((p ^ K : ℕ) : ℝ) ≤
      Real.exp (-(lam * t)) * Gfun p K V δ' I lam 0 := by
    unfold Gfun
    calc (Eset.card : ℝ) / ((p ^ K : ℕ) : ℝ)
        ≤ (Real.exp (-(lam * t)) *
            ∑ x : Fin (p ^ K), Real.exp (lam * Sfun p K V δ' I 0 x)) /
            ((p ^ K : ℕ) : ℝ) := by
              apply div_le_div_of_nonneg_right hEv_le (Nat.cast_nonneg _)
      _ = Real.exp (-(lam * t)) *
            ((((p ^ K : ℕ) : ℝ))⁻¹ *
              ∑ x : Fin (p ^ K), Real.exp (lam * Sfun p K V δ' I 0 x)) := by
              rw [div_eq_mul_inv]; ring
  refine hratio.trans ?_
  have hGc := G_closed p K hpp δ' hδ_hi V hV_nz I hIrange hIpos lam hlam
  calc Real.exp (-(lam * t)) * Gfun p K V δ' I lam 0
      ≤ Real.exp (-(lam * t)) * Real.exp (∑ j ∈ I, aRate p V lam j) :=
          mul_le_mul_of_nonneg_left hGc (by positivity)
    _ = Real.exp (∑ j ∈ I, aRate p V lam j - lam * t) := by
          rw [← Real.exp_add]; congr 1; ring

private lemma goodA_iff (p K : ℕ) (V : Finset ℤ) (δ' : ℝ) (k : ℕ) (x : Fin (p ^ K)) :
    goodA p K V δ' k x ↔
      (3 : ℝ) * (mk p k V : ℝ) ≤
        5 * (((Uk p k V).filter fun u : ℤ =>
          distToInt ((u : ℝ) * (((p ^ k * x.val : ℕ) : ℝ)) /
            ((p ^ K : ℕ) : ℝ)) ≤ δ').card : ℝ) := by
  classical
  unfold goodA
  have hc := card_filter_cast_eq (Uk p k V) (fun z : ℝ =>
    distToInt (z * (((p ^ k * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) ≤ δ')
  rw [← hc]

private lemma real_Vk_factor (p k : ℕ) (V : Finset ℤ) (hp : Nat.Prime p)
    (hV_nz : ∀ v ∈ V, v ≠ 0) {v : ℤ} (hv : v ∈ Vk p k V) (z : ℝ) :
    (v : ℝ) * z = ((v / (p : ℤ) ^ k : ℤ) : ℝ) * (((p ^ k : ℕ) : ℝ) * z) := by
  have hd := pow_dvd_of_mem_Vk hp hV_nz hv
  have hveq : v = (v / (p : ℤ) ^ k) * (p : ℤ) ^ k := (Int.ediv_mul_cancel hd).symm
  have hcast : (v : ℝ) = ((v / (p : ℤ) ^ k : ℤ) : ℝ) * ((p ^ k : ℕ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hveq
    push_cast at this
    simpa using this
  rw [hcast]; ring

private lemma hitsV_eq_hitsU (p k K : ℕ) (V : Finset ℤ) (hp : Nat.Prime p)
    (hV_nz : ∀ v ∈ V, v ≠ 0) (δ' : ℝ) (x : Fin (p ^ K)) :
    ((Vk p k V).filter (fun v : ℤ =>
        distToInt ((v : ℝ) * (x.val : ℝ) / ((p ^ K : ℕ) : ℝ)) ≤ δ')).card
      = ((Uk p k V).filter (fun u : ℤ =>
        distToInt ((u : ℝ) * (((p ^ k * x.val : ℕ) : ℝ)) /
          ((p ^ K : ℕ) : ℝ)) ≤ δ')).card := by
  classical
  let Pv : ℤ → Prop := fun v =>
    distToInt ((v : ℝ) * (x.val : ℝ) / ((p ^ K : ℕ) : ℝ)) ≤ δ'
  let Pu : ℤ → Prop := fun u =>
    distToInt ((u : ℝ) * (((p ^ k * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ)) ≤ δ'
  have hreal : ∀ v ∈ Vk p k V, Pv v ↔ Pu (v / (p : ℤ) ^ k) := by
    intro v hv
    dsimp [Pv, Pu]
    have h := real_Vk_factor p k V hp hV_nz hv ((x.val : ℝ) / ((p ^ K : ℕ) : ℝ))
    have harg1 : (v : ℝ) * (x.val : ℝ) / ((p ^ K : ℕ) : ℝ) =
        (v : ℝ) * ((x.val : ℝ) / ((p ^ K : ℕ) : ℝ)) := by ring
    have harg2 : ((v / (p : ℤ) ^ k : ℤ) : ℝ) *
          (((p ^ k * x.val : ℕ) : ℝ)) / ((p ^ K : ℕ) : ℝ) =
        ((v / (p : ℤ) ^ k : ℤ) : ℝ) *
          (((p ^ k : ℕ) : ℝ) * ((x.val : ℝ) / ((p ^ K : ℕ) : ℝ))) := by
      push_cast; ring
    rw [harg1, harg2, h]
  refine Finset.card_bij (s := (Vk p k V).filter Pv)
    (t := (Uk p k V).filter Pu) (fun v _ => v / (p : ℤ) ^ k) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨?_, ?_⟩
    · rw [Uk, Finset.mem_image]; exact ⟨v, hv.1, rfl⟩
    · exact (hreal v hv.1).mp hv.2
  · intro v1 hv1 v2 hv2 h
    rw [Finset.mem_filter] at hv1 hv2
    have hd1 := pow_dvd_of_mem_Vk hp hV_nz hv1.1
    have hd2 := pow_dvd_of_mem_Vk hp hV_nz hv2.1
    have hmul := congrArg (fun z : ℤ => z * (p : ℤ) ^ k) h
    rw [Int.ediv_mul_cancel hd1, Int.ediv_mul_cancel hd2] at hmul
    exact hmul
  · intro u hu
    rw [Finset.mem_filter, Uk, Finset.mem_image] at hu
    obtain ⟨v, hvVk, hvuv⟩ := hu.1
    refine ⟨v, ?_, hvuv⟩
    rw [Finset.mem_filter]
    refine ⟨hvVk, ?_⟩
    exact (hreal v hvVk).mpr (by rw [hvuv]; exact hu.2)

private lemma sum_hitsV_eq (p K : ℕ) (V : Finset ℤ) (δ' : ℝ)
    (hK_val : ∀ v ∈ V, padicValNat p v.natAbs + 2 ≤ K)
    (x : Fin (p ^ K)) :
    ((V.filter fun v : ℤ =>
        distToInt ((v : ℝ) * (x.val : ℝ) / ((p ^ K : ℕ) : ℝ)) ≤ δ').card)
      = ∑ k ∈ Finset.range (K - 1),
          ((Vk p k V).filter fun v : ℤ =>
            distToInt ((v : ℝ) * (x.val : ℝ) / ((p ^ K : ℕ) : ℝ)) ≤ δ').card := by
  classical
  let P : ℤ → Prop := fun v =>
    distToInt ((v : ℝ) * (x.val : ℝ) / ((p ^ K : ℕ) : ℝ)) ≤ δ'
  let f : ℤ → ℕ := fun v => padicValNat p v.natAbs
  have hmap : Set.MapsTo f ↑(V.filter P) ↑(Finset.range (K - 1)) := by
    intro v hv
    rw [Finset.mem_coe, Finset.mem_filter] at hv
    rw [Finset.mem_coe, Finset.mem_range]
    change padicValNat p v.natAbs < K - 1
    have := hK_val v hv.1
    omega
  have h := Finset.card_eq_sum_card_fiberwise hmap
  rw [h]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  ext v
  simp only [Finset.mem_filter, Vk, f]
  tauto

private lemma exp_ratio_le {lam x a : ℝ} (hlam : 0 < lam) (hx : 0 < x) (hxa : x ≤ a) :
    (Real.exp (lam * x) - 1) / x ≤ (Real.exp (lam * a) - 1) / a := by
  have ha : 0 < a := lt_of_lt_of_le hx hxa
  set s : ℝ := x / a with hs
  have hs0 : 0 ≤ s := div_nonneg hx.le ha.le
  have hs1 : s ≤ 1 := by
    rw [hs]
    exact (div_le_one ha).mpr hxa
  have hconv := @convexOn_exp.right (lam * a) (Set.mem_univ _) (0 : ℝ) (Set.mem_univ _)
    s (1 - s) hs0 (by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, Real.exp_zero, mul_one, add_zero] at hconv
  have harg : s * (lam * a) = lam * x := by
    rw [hs]
    field_simp [ha.ne']
  rw [harg] at hconv
  have hstep : Real.exp (lam * x) - 1 ≤ s * (Real.exp (lam * a) - 1) := by
    nlinarith
  have hdiv : s * (Real.exp (lam * a) - 1) / x = (Real.exp (lam * a) - 1) / a := by
    rw [hs]
    field_simp [hx.ne', ha.ne']
  rw [← hdiv]
  exact (div_le_div_iff_of_pos_right hx).mpr hstep

private lemma exp_11_le_3pow11 : Real.exp 11 ≤ (3 : ℝ) ^ 11 := by
  have h1 : Real.exp 11 = (Real.exp 1) ^ 11 := by
    rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  rw [h1]
  apply pow_le_pow_left₀ (Real.exp_pos 1).le
  have := Real.exp_one_lt_d9
  linarith

private lemma exp_neg_log_p24_le {p : ℝ} (hp : 0 < p) (hp24 : 24 < p) :
    Real.exp (-(64 / 3 : ℝ) * Real.log (p / 24)) ≤ (24 / p) ^ 21 := by
  have hx : 0 < Real.log (p / 24) := Real.log_pos (by linarith : (1 : ℝ) < p / 24)
  have hle : -(64 / 3 : ℝ) * Real.log (p / 24) ≤ -((21 : ℕ) : ℝ) * Real.log (p / 24) := by
    nlinarith
  refine (Real.exp_le_exp.mpr hle).trans (le_of_eq ?_)
  have harg : -((21 : ℕ) : ℝ) * Real.log (p / 24) =
      ((21 : ℕ) : ℝ) * (-Real.log (p / 24)) := by ring
  rw [harg, Real.exp_nat_mul]
  have h1 : Real.exp (-Real.log (p / 24)) = 24 / p := by
    rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < p / 24)]
    field_simp [hp.ne']
  rw [h1]

private lemma mid_event_bound
    (p K : ℕ) (hpp : Nat.Prime p) (hp_large : 1000 ≤ p)
    (δ' : ℝ) (hδ_pos : 0 < δ') (hδ_hi : (p : ℝ) * δ' ≤ 1 / 16)
    (V : Finset ℤ) (hV_ne : V.Nonempty) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (hK_parseval : ∀ v ∈ V, 2 * v.natAbs < p ^ (K - padicValNat p v.natAbs - 1))
    (hV_card : V.card ≤ p ^ 2)
    (Mid : Finset ℕ)
    (hMid_range : ∀ j ∈ Mid, j < K - 1)
    (hMid_pos : ∀ j ∈ Mid, 0 < mk p j V)
    (hMid_le : ∀ j ∈ Mid, (mk p j V : ℝ) ≤ (V.card : ℝ) / 256)
    (hMid_sum : ∑ j ∈ Mid, (mk p j V : ℝ) ≤ (V.card : ℝ))
    (hMid_card : (Mid.card : ℝ) < 24 * Real.log ((p : ℝ) * (V.card : ℝ))) :
    ((Finset.univ.filter fun x : Fin (p ^ K) =>
        (V.card : ℝ) / 12 ≤ Sfun p K V δ' Mid 0 x).card : ℝ) /
      ((p ^ K : ℕ) : ℝ)
      ≤ 1 / ((p : ℝ) * (V.card : ℝ)) := by
  classical
  let lR : ℝ := (V.card : ℝ)
  have hLpos : 0 < lR := by
    dsimp [lR]
    exact_mod_cast Finset.card_pos.mpr hV_ne
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
  have h1000 : (1000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_large
  have hp24 : (1 : ℝ) < (p : ℝ) / 24 := by nlinarith
  have hlog24pos : 0 < Real.log ((p : ℝ) / 24) := Real.log_pos hp24
  have hlog24ge1 : 1 ≤ Real.log ((p : ℝ) / 24) := by
    have hexp1 : Real.exp 1 ≤ (p : ℝ) / 24 := by
      have := Real.exp_one_lt_d9
      nlinarith
    have h := Real.log_le_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at h
  have hlog2le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this
    linarith
  let lam : ℝ := (256 / lR) * Real.log ((p : ℝ) / 24)
  let t : ℝ := lR / 12
  have hlam_pos : 0 < lam := by
    dsimp [lam]
    exact mul_pos (div_pos (by norm_num) hLpos) hlog24pos
  have hlam_nonneg : 0 ≤ lam := hlam_pos.le
  have hlamt_eq : lam * t = (64 / 3 : ℝ) * Real.log ((p : ℝ) / 24) := by
    dsimp [lam, t]
    field_simp [hLpos.ne']
    ring
  have hlt : Real.log 2 ≤ lam * t := by
    rw [hlamt_eq]
    nlinarith
  have hmarkov := F_markov p K hpp δ' hδ_pos hδ_hi V hV_nz hK_parseval
    Mid hMid_range hMid_pos lam hlam_nonneg t hlt
  have hmarkov' : ((Finset.univ.filter fun x : Fin (p ^ K) =>
        (V.card : ℝ) / 12 ≤ Sfun p K V δ' Mid 0 x).card : ℝ) /
        ((p ^ K : ℕ) : ℝ)
      ≤ 2 * Real.exp (-(lam * t)) *
        (Real.exp (∑ j ∈ Mid, aRate p V lam j) * (∑ j ∈ Mid, bRate p V lam j)) := by
    simpa [t, lR] using hmarkov
  have hRatio : ∀ j ∈ Mid,
      (Real.exp (lam * (mk p j V : ℝ)) - 1) / (mk p j V : ℝ) ≤
        (32 * (p : ℝ)) / (3 * lR) := by
    intro j hj
    have hmkj : 0 < (mk p j V : ℝ) := by exact_mod_cast hMid_pos j hj
    have hmkle : (mk p j V : ℝ) ≤ lR / 256 := by
      have h := hMid_le j hj
      dsimp [lR]
      exact h
    have hexp := exp_ratio_le hlam_pos hmkj hmkle
    have harg : lam * (lR / 256) = Real.log ((p : ℝ) / 24) := by
      dsimp [lam]
      field_simp [hLpos.ne']
    have hRHS : (Real.exp (lam * (lR / 256)) - 1) / (lR / 256) =
        ((p : ℝ) / 24 - 1) * (256 / lR) := by
      rw [harg, Real.exp_log (by positivity : (0 : ℝ) < (p : ℝ) / 24)]
      field_simp [hLpos.ne']
    have hle : ((p : ℝ) / 24 - 1) * (256 / lR) ≤ (32 * (p : ℝ)) / (3 * lR) := by
      have h1 : ((p : ℝ) / 24 - 1) ≤ (p : ℝ) / 24 := by linarith
      have h256 : 0 ≤ (256 : ℝ) / lR := div_nonneg (by norm_num) hLpos.le
      have h2 : ((p : ℝ) / 24 - 1) * (256 / lR) ≤ ((p : ℝ) / 24) * (256 / lR) :=
        mul_le_mul_of_nonneg_right h1 h256
      have h3 : ((p : ℝ) / 24) * (256 / lR) = (32 * (p : ℝ)) / (3 * lR) := by
        field_simp [hLpos.ne']
        ring
      linarith
    linarith
  let A : ℝ := ∑ j ∈ Mid, aRate p V lam j
  let B : ℝ := ∑ j ∈ Mid, bRate p V lam j
  have hcoef32 : 0 ≤ (32 * (p : ℝ)) / (3 * lR) :=
    div_nonneg (mul_nonneg (by norm_num) hpR.le) (mul_pos (by norm_num) hLpos).le
  have hA_le : A ≤ 32 / 3 := by
    have hsum_le : A ≤ ∑ j ∈ Mid, (32 / (3 * lR)) * (mk p j V : ℝ) := by
      dsimp [A]
      apply Finset.sum_le_sum
      intro j hj
      have hmkj : 0 < (mk p j V : ℝ) := by exact_mod_cast hMid_pos j hj
      have hEq : aRate p V lam j =
          ((mk p j V : ℝ) / (p : ℝ)) *
            ((Real.exp (lam * (mk p j V : ℝ)) - 1) / (mk p j V : ℝ)) := by
        unfold aRate
        field_simp [hmkj.ne', hpR.ne']
      rw [hEq]
      have hstep := mul_le_mul_of_nonneg_left (hRatio j hj)
        (div_nonneg hmkj.le hpR.le)
      have hEq2 : ((mk p j V : ℝ) / (p : ℝ)) * ((32 * (p : ℝ)) / (3 * lR)) =
          (32 / (3 * lR)) * (mk p j V : ℝ) := by
        field_simp [hpR.ne']
      linarith
    have hsum_eq : ∑ j ∈ Mid, (32 / (3 * lR)) * (mk p j V : ℝ) =
        (32 / (3 * lR)) * ∑ j ∈ Mid, (mk p j V : ℝ) := by
      rw [Finset.mul_sum]
    have hsum2 : (32 / (3 * lR)) * ∑ j ∈ Mid, (mk p j V : ℝ) ≤
        (32 / (3 * lR)) * lR := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num)
        (mul_pos (by norm_num) hLpos).le)
      dsimp [lR]
      exact hMid_sum
    have hsum3 : (32 / (3 * lR)) * lR = 32 / 3 := by
      field_simp [hLpos.ne']
    linarith
  have hA_le11 : A ≤ 11 := by linarith
  have hsum_ratio_le : ∑ j ∈ Mid,
        ((Real.exp (lam * (mk p j V : ℝ)) - 1) / (mk p j V : ℝ)) ≤
      (Mid.card : ℝ) * ((32 * (p : ℝ)) / (3 * lR)) := by
    calc ∑ j ∈ Mid, ((Real.exp (lam * (mk p j V : ℝ)) - 1) / (mk p j V : ℝ))
        ≤ ∑ _j ∈ Mid, (32 * (p : ℝ)) / (3 * lR) := Finset.sum_le_sum hRatio
      _ = (Mid.card : ℝ) * ((32 * (p : ℝ)) / (3 * lR)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hB_eq : B = (45 / (p : ℝ)) *
      ∑ j ∈ Mid, ((Real.exp (lam * (mk p j V : ℝ)) - 1) / (mk p j V : ℝ)) := by
    dsimp [B]
    unfold bRate
    rw [← Finset.mul_sum]
  have hcard_le : (Mid.card : ℝ) ≤ 24 * Real.log ((p : ℝ) * lR) := by
    have h := le_of_lt hMid_card
    dsimp [lR] at h ⊢
    exact h
  have hB_le1 : B ≤ (45 / (p : ℝ)) *
      ((Mid.card : ℝ) * ((32 * (p : ℝ)) / (3 * lR))) := by
    rw [hB_eq]
    exact mul_le_mul_of_nonneg_left hsum_ratio_le (div_nonneg (by norm_num) hpR.le)
  have hB_le2 : (45 / (p : ℝ)) * ((Mid.card : ℝ) * ((32 * (p : ℝ)) / (3 * lR)))
      ≤ 11520 * Real.log ((p : ℝ) * lR) / lR := by
    have hEq : (45 / (p : ℝ)) * ((Mid.card : ℝ) * ((32 * (p : ℝ)) / (3 * lR))) =
        480 * (Mid.card : ℝ) / lR := by
      field_simp [hpR.ne']
      ring
    rw [hEq]
    have hnum : 480 * (Mid.card : ℝ) ≤ 480 * (24 * Real.log ((p : ℝ) * lR)) := by
      nlinarith [hcard_le]
    have hstep := div_le_div_of_nonneg_right hnum hLpos.le
    have hren : 480 * (24 * Real.log ((p : ℝ) * lR)) / lR =
        11520 * Real.log ((p : ℝ) * lR) / lR := by ring
    linarith
  have hlog_le : Real.log ((p : ℝ) * lR) ≤ 3 * (p : ℝ) := by
    have hlRle : lR ≤ (p : ℝ) ^ 2 := by
      dsimp [lR]
      exact_mod_cast hV_card
    have hple : (p : ℝ) * lR ≤ (p : ℝ) ^ 3 := by
      calc (p : ℝ) * lR ≤ (p : ℝ) * (p : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hlRle hpR.le
        _ = (p : ℝ) ^ 3 := by ring
    have hlogp : Real.log (p : ℝ) ≤ (p : ℝ) := by
      have := Real.log_le_sub_one_of_pos hpR
      linarith
    have h := Real.log_le_log (mul_pos hpR hLpos) hple
    rw [Real.log_pow] at h
    norm_num at h
    nlinarith
  have hB_le3 : 11520 * Real.log ((p : ℝ) * lR) / lR ≤ 34560 * (p : ℝ) / lR := by
    have hnum : 11520 * Real.log ((p : ℝ) * lR) ≤ 11520 * (3 * (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le (by norm_num)
    calc 11520 * Real.log ((p : ℝ) * lR) / lR
        ≤ 11520 * (3 * (p : ℝ)) / lR := div_le_div_of_nonneg_right hnum hLpos.le
      _ = 34560 * (p : ℝ) / lR := by ring
  have hB_le : B ≤ 34560 * (p : ℝ) / lR := le_trans hB_le1 (le_trans hB_le2 hB_le3)
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    exact Finset.sum_nonneg (fun j hj => bRate_nonneg p V lam hlam_nonneg j)
  have hE_bound : Real.exp (-(lam * t)) * Real.exp A ≤
      (3 : ℝ) ^ 11 * (24 / (p : ℝ)) ^ 21 := by
    have h1 : Real.exp (-(lam * t)) * Real.exp A ≤
        Real.exp (-(lam * t)) * Real.exp 11 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA_le11) (Real.exp_pos _).le
    have h2 : Real.exp (-(lam * t)) * Real.exp 11 = Real.exp (11 - lam * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (11 - lam * t) = Real.exp 11 * Real.exp (-(lam * t)) := by
      rw [show 11 - lam * t = 11 + (-(lam * t)) by ring, Real.exp_add]
    have h4 : Real.exp (-(lam * t)) ≤ (24 / (p : ℝ)) ^ 21 := by
      have hneg : -(lam * t) = -(64 / 3 : ℝ) * Real.log ((p : ℝ) / 24) := by
        rw [hlamt_eq]; ring
      rw [hneg]
      exact exp_neg_log_p24_le hpR (by linarith : (24 : ℝ) < p)
    calc Real.exp (-(lam * t)) * Real.exp A
        ≤ Real.exp (-(lam * t)) * Real.exp 11 := h1
      _ = Real.exp 11 * Real.exp (-(lam * t)) := by rw [h2, h3]
      _ ≤ (3 : ℝ) ^ 11 * (24 / (p : ℝ)) ^ 21 := by
          apply mul_le_mul exp_11_le_3pow11 h4 (Real.exp_pos _).le
          positivity
  have hmarkov_bound : 2 * Real.exp (-(lam * t)) * (Real.exp A * B) ≤
      2 * ((3 : ℝ) ^ 11 * (24 / (p : ℝ)) ^ 21) * (34560 * (p : ℝ) / lR) := by
    calc 2 * Real.exp (-(lam * t)) * (Real.exp A * B)
        = 2 * ((Real.exp (-(lam * t)) * Real.exp A) * B) := by ring
      _ ≤ 2 * (((3 : ℝ) ^ 11 * (24 / (p : ℝ)) ^ 21) * B) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul_of_nonneg_right hE_bound hB_nonneg
      _ ≤ 2 * (((3 : ℝ) ^ 11 * (24 / (p : ℝ)) ^ 21) *
            (34560 * (p : ℝ) / lR)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = 2 * ((3 : ℝ) ^ 11 * (24 / (p : ℝ)) ^ 21) * (34560 * (p : ℝ) / lR) := by ring
  have htarget : 2 * ((3 : ℝ) ^ 11 * (24 / (p : ℝ)) ^ 21) * (34560 * (p : ℝ) / lR)
      ≤ 1 / ((p : ℝ) * lR) := by
    have hnumbig : (2 * (3 : ℝ) ^ 11 * (24 : ℝ) ^ 21 * 34560 : ℝ) ≤ (p : ℝ) ^ 19 := by
      have hnum : (2 * (3 : ℝ) ^ 11 * (24 : ℝ) ^ 21 * 34560 : ℝ) ≤ (1000 : ℝ) ^ 19 := by
        norm_num
      have hp19 : (1000 : ℝ) ^ 19 ≤ (p : ℝ) ^ 19 :=
        pow_le_pow_left₀ (by norm_num) h1000 19
      linarith
    rw [le_div_iff₀ (mul_pos hpR hLpos)]
    have hEq : (2 * ((3 : ℝ) ^ 11 * (24 / (p : ℝ)) ^ 21) *
          (34560 * (p : ℝ) / lR)) * ((p : ℝ) * lR) =
        2 * (3 : ℝ) ^ 11 * (24 : ℝ) ^ 21 * 34560 / (p : ℝ) ^ 19 := by
      field_simp [hpR.ne', hLpos.ne']
    rw [hEq, div_le_iff₀ (pow_pos hpR 19)]
    nlinarith [hnumbig]
  have hbound_A : 2 * Real.exp (-(lam * t)) * (Real.exp A * B) ≤
      1 / ((p : ℝ) * lR) := hmarkov_bound.trans htarget
  have hfinal := hmarkov'.trans hbound_A
  simpa [lR] using hfinal

private lemma tiny_event_bound
    (p K : ℕ) (hpp : Nat.Prime p) (hp_large : 1000 ≤ p)
    (δ' : ℝ) (hδ_hi : (p : ℝ) * δ' ≤ 1 / 16)
    (V : Finset ℤ) (hV_ne : V.Nonempty) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (hV_card : V.card ≤ p ^ 2)
    (Tiny : Finset ℕ)
    (hTiny_range : ∀ j ∈ Tiny, j < K - 1)
    (hTiny_pos : ∀ j ∈ Tiny, 0 < mk p j V)
    (hTiny_le : ∀ j ∈ Tiny, (mk p j V : ℝ) ≤
      (V.card : ℝ) / (24 * Real.log ((p : ℝ) * (V.card : ℝ))))
    (hTiny_sum : ∑ j ∈ Tiny, (mk p j V : ℝ) ≤ (V.card : ℝ)) :
    ((Finset.univ.filter fun x : Fin (p ^ K) =>
        (V.card : ℝ) / 12 ≤ Sfun p K V δ' Tiny 0 x).card : ℝ) /
        ((p ^ K : ℕ) : ℝ)
      ≤ 1 / ((p : ℝ) * (V.card : ℝ)) := by
  classical
  let lR : ℝ := (V.card : ℝ)
  have hLpos : 0 < lR := by
    dsimp [lR]; exact_mod_cast Finset.card_pos.mpr hV_ne
  have hLge1 : 1 ≤ lR := by
    have hpos : 0 < V.card := Finset.card_pos.mpr hV_ne
    dsimp [lR]
    have h1 : (1 : ℕ) ≤ V.card := by omega
    exact_mod_cast h1
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
  have h1000 : (1000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_large
  have hlogple_pos : 0 < Real.log ((p : ℝ) * lR) := by
    apply Real.log_pos
    have hpL_ge : (1000 : ℝ) ≤ (p : ℝ) * lR := by nlinarith
    linarith
  have hlogple_le : Real.log ((p : ℝ) * lR) ≤ 3 * (p : ℝ) := by
    have hlRle : lR ≤ (p : ℝ) ^ 2 := by
      dsimp [lR]; exact_mod_cast hV_card
    have hple : (p : ℝ) * lR ≤ (p : ℝ) ^ 3 := by
      calc (p : ℝ) * lR ≤ (p : ℝ) * (p : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hlRle hpR.le
        _ = (p : ℝ) ^ 3 := by ring
    have hlogp : Real.log (p : ℝ) ≤ (p : ℝ) := by
      have := Real.log_le_sub_one_of_pos hpR
      linarith
    have h := Real.log_le_log (mul_pos hpR hLpos) hple
    rw [Real.log_pow] at h
    norm_num at h
    nlinarith
  have hexp2_le : Real.exp 2 ≤ (p : ℝ) / 12 := by
    have h2eq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h1 := Real.exp_one_lt_d9
    have hpos1 : 0 < Real.exp 1 := Real.exp_pos 1
    have hsq : (Real.exp 1) ^ 2 < 8 := by nlinarith
    rw [h2eq]
    nlinarith
  have hp12 : 0 < Real.log ((p : ℝ) / 12) := by
    apply Real.log_pos
    nlinarith
  have hlogp12_ge2 : 2 ≤ Real.log ((p : ℝ) / 12) := by
    have h := Real.log_le_log (Real.exp_pos 2) hexp2_le
    rwa [Real.log_exp] at h
  let lam : ℝ := 24 * Real.log ((p : ℝ) * lR) * Real.log ((p : ℝ) / 12) / lR
  let t : ℝ := lR / 12
  have hlam_pos : 0 < lam := by
    dsimp [lam]
    apply div_pos
    · apply mul_pos
      · exact mul_pos (by norm_num) hlogple_pos
      · exact hp12
    · exact hLpos
  have hlam_nonneg : 0 ≤ lam := hlam_pos.le
  have hmarkov := G_markov p K hpp δ' hδ_hi V hV_nz Tiny hTiny_range hTiny_pos
    lam hlam_nonneg t
  have hmarkov' : ((Finset.univ.filter fun x : Fin (p ^ K) =>
        (V.card : ℝ) / 12 ≤ Sfun p K V δ' Tiny 0 x).card : ℝ) /
        ((p ^ K : ℕ) : ℝ)
      ≤ Real.exp (∑ j ∈ Tiny, aRate p V lam j - lam * t) := by
    simpa [t, lR] using hmarkov
  let a : ℝ := lR / (24 * Real.log ((p : ℝ) * lR))
  have ha_pos : 0 < a := by
    dsimp [a]
    exact div_pos hLpos (mul_pos (by norm_num) hlogple_pos)
  have hRatio : ∀ j ∈ Tiny,
      (Real.exp (lam * (mk p j V : ℝ)) - 1) / (mk p j V : ℝ) ≤
        2 * (p : ℝ) * Real.log ((p : ℝ) * lR) / lR := by
    intro j hj
    have hmkj : 0 < (mk p j V : ℝ) := by exact_mod_cast hTiny_pos j hj
    have hmkle : (mk p j V : ℝ) ≤ a := by
      have h := hTiny_le j hj
      dsimp [a, lR]
      exact h
    have hexp := exp_ratio_le hlam_pos hmkj hmkle
    have harg : lam * a = Real.log ((p : ℝ) / 12) := by
      dsimp [lam, a]
      field_simp [hLpos.ne', hlogple_pos.ne']
    have hRHS : (Real.exp (lam * a) - 1) / a =
        ((p : ℝ) / 12 - 1) * (24 * Real.log ((p : ℝ) * lR) / lR) := by
      rw [harg, Real.exp_log (by positivity : (0 : ℝ) < (p : ℝ) / 12)]
      dsimp [a]
      field_simp [hLpos.ne', hlogple_pos.ne']
    have hle : ((p : ℝ) / 12 - 1) * (24 * Real.log ((p : ℝ) * lR) / lR) ≤
        2 * (p : ℝ) * Real.log ((p : ℝ) * lR) / lR := by
      have h1 : ((p : ℝ) / 12 - 1) ≤ (p : ℝ) / 12 := by linarith
      have hcoef : 0 ≤ 24 * Real.log ((p : ℝ) * lR) / lR :=
        div_nonneg (mul_nonneg (by norm_num) hlogple_pos.le) hLpos.le
      have h2 := mul_le_mul_of_nonneg_right h1 hcoef
      have h3 : ((p : ℝ) / 12) * (24 * Real.log ((p : ℝ) * lR) / lR) =
          2 * (p : ℝ) * Real.log ((p : ℝ) * lR) / lR := by
        field_simp [hLpos.ne']
        ring
      linarith
    linarith
  have hsum_ratio_le : ∑ j ∈ Tiny,
        ((Real.exp (lam * (mk p j V : ℝ)) - 1) / (mk p j V : ℝ)) ≤
      (Tiny.card : ℝ) * (2 * (p : ℝ) * Real.log ((p : ℝ) * lR) / lR) := by
    calc ∑ j ∈ Tiny, ((Real.exp (lam * (mk p j V : ℝ)) - 1) / (mk p j V : ℝ))
        ≤ ∑ _j ∈ Tiny, 2 * (p : ℝ) * Real.log ((p : ℝ) * lR) / lR :=
            Finset.sum_le_sum hRatio
      _ = (Tiny.card : ℝ) * (2 * (p : ℝ) * Real.log ((p : ℝ) * lR) / lR) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hA_le : ∑ j ∈ Tiny, aRate p V lam j ≤ 2 * Real.log ((p : ℝ) * lR) := by
    have hstep : ∑ j ∈ Tiny, aRate p V lam j ≤
        ∑ j ∈ Tiny, (2 * Real.log ((p : ℝ) * lR) / lR) * (mk p j V : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hmkj : 0 < (mk p j V : ℝ) := by exact_mod_cast hTiny_pos j hj
      have hEq : aRate p V lam j =
          ((mk p j V : ℝ) / (p : ℝ)) *
            ((Real.exp (lam * (mk p j V : ℝ)) - 1) / (mk p j V : ℝ)) := by
        unfold aRate
        field_simp [hmkj.ne', hpR.ne']
      rw [hEq]
      have hstep2 := mul_le_mul_of_nonneg_left (hRatio j hj)
        (div_nonneg hmkj.le hpR.le)
      have hEq2 : ((mk p j V : ℝ) / (p : ℝ)) *
            (2 * (p : ℝ) * Real.log ((p : ℝ) * lR) / lR) =
          (2 * Real.log ((p : ℝ) * lR) / lR) * (mk p j V : ℝ) := by
        field_simp [hpR.ne']
      linarith
    have hsum_eq : ∑ j ∈ Tiny, (2 * Real.log ((p : ℝ) * lR) / lR) * (mk p j V : ℝ)
        = (2 * Real.log ((p : ℝ) * lR) / lR) * ∑ j ∈ Tiny, (mk p j V : ℝ) := by
      rw [Finset.mul_sum]
    have hsum2 : (2 * Real.log ((p : ℝ) * lR) / lR) * ∑ j ∈ Tiny, (mk p j V : ℝ)
        ≤ (2 * Real.log ((p : ℝ) * lR) / lR) * lR := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg
        (mul_nonneg (by norm_num) hlogple_pos.le) hLpos.le)
      dsimp [lR]
      exact hTiny_sum
    have hsum3 : (2 * Real.log ((p : ℝ) * lR) / lR) * lR =
        2 * Real.log ((p : ℝ) * lR) := by
      field_simp [hLpos.ne']
    linarith
  have hlamt_eq : lam * t = 2 * Real.log ((p : ℝ) * lR) * Real.log ((p : ℝ) / 12) := by
    dsimp [lam, t]
    field_simp [hLpos.ne']
    ring
  have hexp_le : Real.exp (∑ j ∈ Tiny, aRate p V lam j - lam * t) ≤
      1 / ((p : ℝ) * (V.card : ℝ)) := by
    have harg_le : ∑ j ∈ Tiny, aRate p V lam j - lam * t ≤
        -Real.log ((p : ℝ) * lR) := by
      rw [hlamt_eq]
      have h1 : 2 * Real.log ((p : ℝ) * lR) * Real.log ((p : ℝ) / 12) ≥
          4 * Real.log ((p : ℝ) * lR) := by
        nlinarith
      have h2 : 2 * Real.log ((p : ℝ) * lR) - 4 * Real.log ((p : ℝ) * lR) =
          -2 * Real.log ((p : ℝ) * lR) := by ring
      have h3 : -2 * Real.log ((p : ℝ) * lR) ≤ -Real.log ((p : ℝ) * lR) := by
        linarith
      linarith
    have hexp := Real.exp_le_exp.mpr harg_le
    refine hexp.trans (le_of_eq ?_)
    rw [show -Real.log ((p : ℝ) * lR) = -(Real.log ((p : ℝ) * lR)) by rfl, Real.exp_neg,
      Real.exp_log (mul_pos hpR hLpos)]
    dsimp [lR]
    field_simp [hpR.ne']
  exact hmarkov'.trans hexp_le

private lemma goodA_card_bound (p K : ℕ) (hpp : Nat.Prime p)
    (δ' : ℝ) (hδ_pos : 0 < δ') (hδ_hi : (p : ℝ) * δ' ≤ 1 / 16)
    (V : Finset ℤ) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (hK_parseval : ∀ v ∈ V, 2 * v.natAbs < p ^ (K - padicValNat p v.natAbs - 1))
    (k : ℕ) (hk2 : k < K - 1) (hm : 0 < mk p k V) :
    ((Finset.univ.filter fun x : Fin (p ^ K) => goodA p K V δ' k x).card : ℝ) /
      ((p ^ K : ℕ) : ℝ)
      ≤ 45 / ((p : ℝ) * (mk p k V : ℝ)) := by
  classical
  let I : Finset ℕ := {k}
  have hIrange : ∀ j ∈ I, j < K - 1 := by
    intro j hj
    dsimp [I] at hj
    rw [Finset.mem_singleton] at hj
    subst hj
    exact hk2
  have hIpos : ∀ j ∈ I, 0 < mk p j V := by
    intro j hj
    dsimp [I] at hj
    rw [Finset.mem_singleton] at hj
    subst hj
    exact hm
  have hT := T_sum_bound p K hpp δ' hδ_hi V hV_nz k hk2 hm I hIrange 0
  have hLsum : (∑ x : Fin (p ^ K),
        if goodA p K V δ' k x then Real.exp (0 * Sfun p K V δ' I (k + 1) x) else 0)
      = ((Finset.univ.filter fun x : Fin (p ^ K) => goodA p K V δ' k x).card : ℝ) := by
    have h1 : (∑ x : Fin (p ^ K),
          if goodA p K V δ' k x then Real.exp (0 * Sfun p K V δ' I (k + 1) x) else 0)
        = ∑ x : Fin (p ^ K),
            (if goodA p K V δ' k x then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hA : goodA p K V δ' k x
      · rw [if_pos hA, if_pos hA]; simp
      · rw [if_neg hA, if_neg hA]
    rw [h1]
    exact Finset.sum_boole (fun x : Fin (p ^ K) => goodA p K V δ' k x) Finset.univ
  have hRsum : (∑ x : Fin (p ^ K),
        if goodY p K V δ' k x then Real.exp (0 * Sfun p K V δ' I (k + 1) x) else 0)
      = ((Finset.univ.filter fun x : Fin (p ^ K) => goodY p K V δ' k x).card : ℝ) := by
    have h1 : (∑ x : Fin (p ^ K),
          if goodY p K V δ' k x then Real.exp (0 * Sfun p K V δ' I (k + 1) x) else 0)
        = ∑ x : Fin (p ^ K),
            (if goodY p K V δ' k x then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hY : goodY p K V δ' k x
      · rw [if_pos hY, if_pos hY]; simp
      · rw [if_neg hY, if_neg hY]
    rw [h1]
    exact Finset.sum_boole (fun x : Fin (p ^ K) => goodY p K V δ' k x) Finset.univ
  have hT' : ((Finset.univ.filter fun x : Fin (p ^ K) => goodA p K V δ' k x).card : ℝ)
      ≤ (1 / (p : ℝ)) *
        ((Finset.univ.filter fun x : Fin (p ^ K) => goodY p K V δ' k x).card : ℝ) := by
    simpa [hLsum, hRsum] using hT
  have hNpos : 0 < ((p ^ K : ℕ) : ℝ) := by
    exact_mod_cast pow_pos hpp.pos K
  have hY := goodY_card_bound p K hpp δ' hδ_pos hδ_hi V hV_nz hK_parseval k hk2 hm
  have h1 := div_le_div_of_nonneg_right hT' hNpos.le
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hmR : (mk p k V : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  calc ((Finset.univ.filter fun x : Fin (p ^ K) => goodA p K V δ' k x).card : ℝ) /
        ((p ^ K : ℕ) : ℝ)
      ≤ ((1 / (p : ℝ)) *
          ((Finset.univ.filter fun x : Fin (p ^ K) => goodY p K V δ' k x).card : ℝ)) /
          ((p ^ K : ℕ) : ℝ) := h1
    _ = (1 / (p : ℝ)) *
          (((Finset.univ.filter fun x : Fin (p ^ K) => goodY p K V δ' k x).card : ℝ) /
            ((p ^ K : ℕ) : ℝ)) := by field_simp
    _ ≤ (1 / (p : ℝ)) * (45 / (mk p k V : ℝ)) :=
          mul_le_mul_of_nonneg_left hY (one_div_nonneg.mpr (Nat.cast_nonneg p))
    _ = 45 / ((p : ℝ) * (mk p k V : ℝ)) := by
          field_simp [hpR, hmR]

private lemma heavy_event_bound
    (p K : ℕ) (hpp : Nat.Prime p)
    (δ' : ℝ) (hδ_pos : 0 < δ') (hδ_hi : (p : ℝ) * δ' ≤ 1 / 16)
    (V : Finset ℤ) (hV_ne : V.Nonempty) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (hK_parseval : ∀ v ∈ V, 2 * v.natAbs < p ^ (K - padicValNat p v.natAbs - 1))
    (Heavy : Finset ℕ)
    (hHeavy_range : ∀ j ∈ Heavy, j < K - 1)
    (hHeavy_pos : ∀ j ∈ Heavy, 0 < mk p j V)
    (hHeavy_gt : ∀ j ∈ Heavy, (V.card : ℝ) / 256 < (mk p j V : ℝ))
    (hHeavy_card : Heavy.card ≤ 255) :
    ((Finset.univ.filter fun x : Fin (p ^ K) =>
        ∃ k ∈ Heavy, goodA p K V δ' k x).card : ℝ) /
      ((p ^ K : ℕ) : ℝ)
      ≤ 2937600 / ((p : ℝ) * (V.card : ℝ)) := by
  classical
  let L : ℝ := (V.card : ℝ)
  have hLpos : 0 < L := by
    dsimp [L]; exact_mod_cast Finset.card_pos.mpr hV_ne
  let Hset : Finset (Fin (p ^ K)) :=
    Finset.univ.filter fun x => ∃ k ∈ Heavy, goodA p K V δ' k x
  have hcard_le_sum : (Hset.card : ℝ) ≤
      ∑ x : Fin (p ^ K), ∑ k ∈ Heavy,
        (if goodA p K V δ' k x then (1 : ℝ) else 0) := by
    have hcard_eq : (Hset.card : ℝ) = ∑ x ∈ Hset, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_eq]
    calc ∑ x ∈ Hset, (1 : ℝ)
        ≤ ∑ x ∈ Hset, ∑ k ∈ Heavy,
            (if goodA p K V δ' k x then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro x hx
          rw [Finset.mem_filter] at hx
          obtain ⟨k, hkH, hkA⟩ := hx.2
          have hnonneg : ∀ i ∈ Heavy,
              0 ≤ (if goodA p K V δ' i x then (1 : ℝ) else 0) := by
            intro i hi; split_ifs <;> positivity
          have hle := Finset.single_le_sum
            (f := fun i => if goodA p K V δ' i x then (1 : ℝ) else 0)
            hnonneg hkH
          have hk1 : (if goodA p K V δ' k x then (1 : ℝ) else 0) = 1 := by
            rw [if_pos hkA]
          linarith
      _ ≤ ∑ x : Fin (p ^ K), ∑ k ∈ Heavy,
            (if goodA p K V δ' k x then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Hset)
          intro x hx hxnot
          apply Finset.sum_nonneg
          intro k hk
          split_ifs <;> positivity
  have hNpos : 0 < ((p ^ K : ℕ) : ℝ) := by
    exact_mod_cast pow_pos hpp.pos K
  have hswap : (∑ x : Fin (p ^ K), ∑ k ∈ Heavy,
        (if goodA p K V δ' k x then (1 : ℝ) else 0))
      = ∑ k ∈ Heavy, ∑ x : Fin (p ^ K),
          (if goodA p K V δ' k x then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
  have hterm : ∀ k ∈ Heavy,
      (∑ x : Fin (p ^ K), (if goodA p K V δ' k x then (1 : ℝ) else 0)) ≤
        ((p ^ K : ℕ) : ℝ) * (45 / ((p : ℝ) * (mk p k V : ℝ))) := by
    intro k hk
    have hk2 := hHeavy_range k hk
    have hm := hHeavy_pos k hk
    have hcard : (∑ x : Fin (p ^ K),
          (if goodA p K V δ' k x then (1 : ℝ) else 0))
        = ((Finset.univ.filter fun x : Fin (p ^ K) =>
            goodA p K V δ' k x).card : ℝ) :=
      Finset.sum_boole (fun x : Fin (p ^ K) => goodA p K V δ' k x) Finset.univ
    rw [hcard]
    have hb := goodA_card_bound p K hpp δ' hδ_pos hδ_hi V hV_nz hK_parseval k hk2 hm
    have h := (div_le_iff₀ hNpos).mp hb
    simpa [mul_comm] using h
  have hsum_bound : (Hset.card : ℝ) ≤
      ((p ^ K : ℕ) : ℝ) * ∑ k ∈ Heavy, (45 / ((p : ℝ) * (mk p k V : ℝ))) := by
    have h2 : (∑ x : Fin (p ^ K), ∑ k ∈ Heavy,
          (if goodA p K V δ' k x then (1 : ℝ) else 0))
        ≤ ∑ k ∈ Heavy, ((p ^ K : ℕ) : ℝ) * (45 / ((p : ℝ) * (mk p k V : ℝ))) := by
      rw [hswap]
      exact Finset.sum_le_sum hterm
    have h3 : (∑ k ∈ Heavy, ((p ^ K : ℕ) : ℝ) * (45 / ((p : ℝ) * (mk p k V : ℝ))))
        = ((p ^ K : ℕ) : ℝ) * ∑ k ∈ Heavy, (45 / ((p : ℝ) * (mk p k V : ℝ))) := by
      rw [Finset.mul_sum]
    linarith
  have hratio1 : (Hset.card : ℝ) / ((p ^ K : ℕ) : ℝ) ≤
      ∑ k ∈ Heavy, (45 / ((p : ℝ) * (mk p k V : ℝ))) := by
    calc (Hset.card : ℝ) / ((p ^ K : ℕ) : ℝ)
        ≤ (((p ^ K : ℕ) : ℝ) *
            ∑ k ∈ Heavy, (45 / ((p : ℝ) * (mk p k V : ℝ)))) / ((p ^ K : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hsum_bound hNpos.le
      _ = ∑ k ∈ Heavy, (45 / ((p : ℝ) * (mk p k V : ℝ))) := by
          exact mul_div_cancel_left₀ _ hNpos.ne'
  have hsum_le : ∑ k ∈ Heavy, (45 / ((p : ℝ) * (mk p k V : ℝ)))
      ≤ (Heavy.card : ℝ) * ((45 * 256) / ((p : ℝ) * L)) := by
    calc ∑ k ∈ Heavy, (45 / ((p : ℝ) * (mk p k V : ℝ)))
        ≤ ∑ _k ∈ Heavy, ((45 * 256) / ((p : ℝ) * L)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hm := hHeavy_pos k hk
          have hgt := hHeavy_gt k hk
          have hmR : 0 < (mk p k V : ℝ) := by exact_mod_cast hm
          have hpR : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
          have h256L : 0 < 256 / L := div_pos (by norm_num) hLpos
          have hproduct : (256 / L) * (L / 256) = 1 := by
            field_simp [hLpos.ne']
          have h1 : 1 < (256 / L) * (mk p k V : ℝ) := by
            have hmul := mul_lt_mul_of_pos_left hgt h256L
            rwa [hproduct] at hmul
          have h2 : (1 : ℝ) / (mk p k V : ℝ) ≤ 256 / L := by
            rw [div_le_iff₀ hmR]
            linarith
          have h3 : (45 : ℝ) / (mk p k V : ℝ) ≤ (45 * 256) / L := by
            have hmm := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 45)
            have heq : (45 : ℝ) * (1 / (mk p k V : ℝ)) =
                45 / (mk p k V : ℝ) := by ring
            have heq2 : (45 : ℝ) * (256 / L) = (45 * 256) / L := by ring
            linarith
          calc 45 / ((p : ℝ) * (mk p k V : ℝ))
              = (1 / (p : ℝ)) * ((45 : ℝ) / (mk p k V : ℝ)) := by
                field_simp [hpR.ne']
              _ ≤ (1 / (p : ℝ)) * ((45 * 256) / L) :=
                    mul_le_mul_of_nonneg_left h3 (one_div_nonneg.mpr hpR.le)
              _ = (45 * 256) / ((p : ℝ) * L) := by
                    field_simp [hpR.ne', hLpos.ne']
      _ = (Heavy.card : ℝ) * ((45 * 256) / ((p : ℝ) * L)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hHeavy_cardR : (Heavy.card : ℝ) ≤ 255 := by exact_mod_cast hHeavy_card
  have hfinal : (Heavy.card : ℝ) * ((45 * 256) / ((p : ℝ) * L)) ≤
      2937600 / ((p : ℝ) * (V.card : ℝ)) := by
    have hpR : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
    have hcoef : 0 ≤ (45 * 256) / ((p : ℝ) * L) :=
      div_nonneg (by norm_num) (mul_pos hpR hLpos).le
    have h1 := mul_le_mul_of_nonneg_right hHeavy_cardR hcoef
    have h2 : (255 : ℝ) * ((45 * 256) / ((p : ℝ) * L)) =
        2937600 / ((p : ℝ) * (V.card : ℝ)) := by
      dsimp [L]
      field_simp [hpR.ne']
      ring
    linarith
  refine (hratio1.trans hsum_le).trans hfinal

set_option maxHeartbeats 2000000 in
theorem subgroup_mdl_finite_padic
    (p : ℕ) (hp : Nat.Prime p) (hp_large : 1000 ≤ p)
    (δ' : ℝ) (hδ_pos : 0 < δ') (hδ_hi : (p : ℝ) * δ' ≤ 1 / 16)
    (V : Finset ℤ) (hV_ne : V.Nonempty) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (hV_card : V.card ≤ p ^ 2)
    (K : ℕ)
    (hK_val : ∀ v ∈ V, padicValNat p v.natAbs + 2 ≤ K)
    (hK_parseval : ∀ v ∈ V, 2 * v.natAbs < p ^ (K - padicValNat p v.natAbs - 1)) :
    ((Finset.univ.filter fun x : Fin (p ^ K) =>
        (2 : ℝ) * (V.card : ℝ) ≤
          (3 : ℝ) * ((V.filter fun v =>
            distToInt ((v : ℝ) * (x.val : ℝ) / ((p ^ K : ℕ) : ℝ)) ≤ δ').card : ℝ)).card : ℝ) /
      ((p ^ K : ℕ) : ℝ)
      ≤ (3000000 : ℝ) / ((p : ℝ) * (V.card : ℝ)) := by
  classical
  let lR : ℝ := (V.card : ℝ)
  have hLpos : 0 < lR := by
    dsimp [lR]; exact_mod_cast Finset.card_pos.mpr hV_ne
  have hLge1 : (1 : ℝ) ≤ lR := by
    have hpos : 0 < V.card := Finset.card_pos.mpr hV_ne
    have h1 : (1 : ℕ) ≤ V.card := by omega
    dsimp [lR]
    exact_mod_cast h1
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have h1000 : (1000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_large
  have hNpos : 0 < ((p ^ K : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos K
  have hlogple_pos : 0 < Real.log ((p : ℝ) * lR) := by
    apply Real.log_pos
    have hpL_ge : (1000 : ℝ) ≤ (p : ℝ) * lR := by
      have h := mul_le_mul_of_nonneg_left hLge1 hpR.le
      linarith [h, h1000]
    linarith
  have hsumk : ∑ k ∈ Finset.range (K - 1), (mk p k V : ℝ) = lR := by
    have hnat := sum_mk_eq_card p K V hK_val
    have hcast : ((∑ k ∈ Finset.range (K - 1), mk p k V : ℕ) : ℝ) = (V.card : ℝ) := by
      exact_mod_cast hnat
    simpa [lR, Nat.cast_sum] using hcast
  have hsum_subset_range : ∀ S : Finset ℕ, (∀ j ∈ S, j < K - 1) →
      ∑ j ∈ S, (mk p j V : ℝ) ≤ lR := by
    intro S hS
    calc ∑ j ∈ S, (mk p j V : ℝ)
        ≤ ∑ j ∈ Finset.range (K - 1), (mk p j V : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj; exact Finset.mem_range.mpr (hS j hj)
          · intro j hj hjnot; exact Nat.cast_nonneg _
      _ = lR := hsumk
  let logple : ℝ := Real.log ((p : ℝ) * lR)
  let c : ℝ := 1 / (24 * logple)
  let Active : Finset ℕ := (Finset.range (K - 1)).filter (fun k => 0 < mk p k V)
  let Heavy : Finset ℕ := Active.filter (fun k => lR / 256 < (mk p k V : ℝ))
  let Mid : Finset ℕ := Active.filter (fun k =>
    c * lR < (mk p k V : ℝ) ∧ (mk p k V : ℝ) ≤ lR / 256)
  let Tiny : Finset ℕ := Active \ (Heavy ∪ Mid)
  have hActive_range : ∀ j ∈ Active, j < K - 1 := by
    intro j hj
    exact Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hActive_pos : ∀ j ∈ Active, 0 < mk p j V := by
    intro j hj
    exact (Finset.mem_filter.mp hj).2
  have hHeavy_range : ∀ j ∈ Heavy, j < K - 1 := fun j hj =>
    hActive_range j (Finset.mem_filter.mp hj).1
  have hHeavy_pos : ∀ j ∈ Heavy, 0 < mk p j V := fun j hj =>
    hActive_pos j (Finset.mem_filter.mp hj).1
  have hHeavy_gt : ∀ j ∈ Heavy, (V.card : ℝ) / 256 < (mk p j V : ℝ) := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    simpa [lR] using h
  have hMid_range : ∀ j ∈ Mid, j < K - 1 := fun j hj =>
    hActive_range j (Finset.mem_filter.mp hj).1
  have hMid_pos : ∀ j ∈ Mid, 0 < mk p j V := fun j hj =>
    hActive_pos j (Finset.mem_filter.mp hj).1
  have hMid_le : ∀ j ∈ Mid, (mk p j V : ℝ) ≤ (V.card : ℝ) / 256 := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2.2
    simpa [lR] using h
  have hTiny_range : ∀ j ∈ Tiny, j < K - 1 := by
    intro j hj
    exact hActive_range j (Finset.mem_sdiff.mp hj).1
  have hTiny_pos : ∀ j ∈ Tiny, 0 < mk p j V := by
    intro j hj
    exact hActive_pos j (Finset.mem_sdiff.mp hj).1
  have hTiny_le : ∀ j ∈ Tiny, (mk p j V : ℝ) ≤
      (V.card : ℝ) / (24 * Real.log ((p : ℝ) * (V.card : ℝ))) := by
    intro j hj
    have hsdiff := Finset.mem_sdiff.mp hj
    have hjA : j ∈ Active := hsdiff.1
    have hnotU : j ∉ Heavy ∪ Mid := hsdiff.2
    have hnotH : j ∉ Heavy := fun h => hnotU (Finset.mem_union_left _ h)
    have hnotM : j ∉ Mid := fun h => hnotU (Finset.mem_union_right _ h)
    have hnotgtH : ¬ (lR / 256 < (mk p j V : ℝ)) := by
      intro hg
      exact hnotH (Finset.mem_filter.mpr ⟨hjA, hg⟩)
    have hle256 : (mk p j V : ℝ) ≤ lR / 256 := le_of_not_gt hnotgtH
    have hnotgtM : ¬ (c * lR < (mk p j V : ℝ) ∧ (mk p j V : ℝ) ≤ lR / 256) := by
      intro hc
      exact hnotM (Finset.mem_filter.mpr ⟨hjA, hc⟩)
    have hle_c : (mk p j V : ℝ) ≤ c * lR := by
      by_contra hlt
      exact hnotgtM ⟨lt_of_not_ge hlt, hle256⟩
    have hEq : c * lR = lR / (24 * logple) := by
      dsimp [c]
      field_simp [hlogple_pos.ne']
    have hRHS : lR / (24 * logple) =
        lR / (24 * Real.log ((p : ℝ) * lR)) := by rfl
    linarith [hle_c, hEq, hRHS]
  have hHeavy_card : Heavy.card ≤ 255 := by
    by_cases hne : Heavy.Nonempty
    · have hcard_lt : (Heavy.card : ℝ) * (lR / 256) <
          ∑ j ∈ Heavy, (mk p j V : ℝ) := by
        calc (Heavy.card : ℝ) * (lR / 256)
            = ∑ _j ∈ Heavy, (lR / 256) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ j ∈ Heavy, (mk p j V : ℝ) := by
              apply Finset.sum_lt_sum
              · intro j hj
                have h := hHeavy_gt j hj
                dsimp [lR] at h ⊢
                linarith
              · rcases hne with ⟨j0, hj0⟩
                exact ⟨j0, hj0, by
                  have h := hHeavy_gt j0 hj0
                  dsimp [lR] at h ⊢
                  linarith⟩
      have hle_sum : ∑ j ∈ Heavy, (mk p j V : ℝ) ≤ lR :=
        hsum_subset_range Heavy hHeavy_range
      have hlt : (Heavy.card : ℝ) * (lR / 256) < lR :=
        lt_of_lt_of_le hcard_lt hle_sum
      have hpos256 : 0 < lR / 256 := div_pos hLpos (by norm_num)
      have hcardltR : (Heavy.card : ℝ) < 256 := by
        by_contra hge
        have hge' : (256 : ℝ) ≤ (Heavy.card : ℝ) := le_of_not_gt hge
        have hle := mul_le_mul_of_nonneg_right hge' hpos256.le
        have hEq256 : (256 : ℝ) * (lR / 256) = lR := by field_simp [hLpos.ne']
        rw [hEq256] at hle
        linarith
      have hcardltN : Heavy.card < 256 := by exact_mod_cast hcardltR
      omega
    · have hempty : Heavy = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hempty]; simp
  have hMid_card_lt : (Mid.card : ℝ) < 24 * logple := by
    by_cases hne : Mid.Nonempty
    · have hcard_lt : (Mid.card : ℝ) * (c * lR) <
          ∑ j ∈ Mid, (mk p j V : ℝ) := by
        calc (Mid.card : ℝ) * (c * lR)
            = ∑ _j ∈ Mid, (c * lR) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ j ∈ Mid, (mk p j V : ℝ) := by
              apply Finset.sum_lt_sum
              · intro j hj
                exact le_of_lt (Finset.mem_filter.mp hj).2.1
              · rcases hne with ⟨j0, hj0⟩
                exact ⟨j0, hj0, (Finset.mem_filter.mp hj0).2.1⟩
      have hle_sum : ∑ j ∈ Mid, (mk p j V : ℝ) ≤ lR :=
        hsum_subset_range Mid hMid_range
      have hlt : (Mid.card : ℝ) * (c * lR) < lR :=
        lt_of_lt_of_le hcard_lt hle_sum
      have hc_pos : 0 < c := by
        dsimp [c]
        exact div_pos (by norm_num) (mul_pos (by norm_num) hlogple_pos)
      have hcl_pos : 0 < c * lR := mul_pos hc_pos hLpos
      have hEq : (24 * logple) * (c * lR) = lR := by
        dsimp [c]
        have hlogple_ne : logple ≠ 0 := by
          dsimp [logple]; exact hlogple_pos.ne'
        field_simp [hlogple_ne, hLpos.ne']
      have hcardltR : (Mid.card : ℝ) < 24 * logple := by
        by_contra hge
        have hge' : (24 * logple) ≤ (Mid.card : ℝ) := le_of_not_gt hge
        have hle := mul_le_mul_of_nonneg_right hge' hcl_pos.le
        rw [hEq] at hle
        linarith
      exact hcardltR
    · have hempty : Mid = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hempty]
      have hpos24 : (0 : ℝ) < 24 * logple := mul_pos (by norm_num) hlogple_pos
      simpa using hpos24
  have hMid_sum_le : ∑ j ∈ Mid, (mk p j V : ℝ) ≤ (V.card : ℝ) := by
    have h := hsum_subset_range Mid hMid_range
    simpa [lR] using h
  have hTiny_sum_le : ∑ j ∈ Tiny, (mk p j V : ℝ) ≤ (V.card : ℝ) := by
    have h := hsum_subset_range Tiny hTiny_range
    simpa [lR] using h
  let hitsU : ℕ → Fin (p ^ K) → ℕ := fun k x =>
    ((Uk p k V).filter (fun u : ℤ =>
      distToInt ((u : ℝ) * (((p ^ k * x.val : ℕ) : ℝ)) /
        ((p ^ K : ℕ) : ℝ)) ≤ δ')).card
  have htotal_eq : ∀ x : Fin (p ^ K),
      ((V.filter fun v : ℤ =>
          distToInt ((v : ℝ) * (x.val : ℝ) / ((p ^ K : ℕ) : ℝ)) ≤ δ').card : ℝ)
        = ∑ k ∈ Finset.range (K - 1), (hitsU k x : ℝ) := by
    intro x
    have hnat := sum_hitsV_eq p K V δ' hK_val x
    have hnat' : (V.filter fun v : ℤ =>
          distToInt ((v : ℝ) * (x.val : ℝ) / ((p ^ K : ℕ) : ℝ)) ≤ δ').card
        = ∑ k ∈ Finset.range (K - 1), hitsU k x := by
      rw [hnat]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp [hitsU]
      exact hitsV_eq_hitsU p k K V hp hV_nz δ' x
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat'
    simpa [Nat.cast_sum] using hcast
  have hgoodA_iff : ∀ k x, goodA p K V δ' k x ↔
      (3 : ℝ) * (mk p k V : ℝ) ≤ 5 * (hitsU k x : ℝ) := by
    intro k x
    have h := goodA_iff p K V δ' k x
    simpa [hitsU] using h
  let Wfn : Fin (p ^ K) → ℝ := fun x =>
    ∑ k ∈ Finset.range (K - 1),
      if goodA p K V δ' k x then (mk p k V : ℝ) else 0
  let WHfn : Fin (p ^ K) → ℝ := fun x =>
    ∑ k ∈ Heavy, if goodA p K V δ' k x then (mk p k V : ℝ) else 0
  let WMfn : Fin (p ^ K) → ℝ := fun x =>
    ∑ k ∈ Mid, if goodA p K V δ' k x then (mk p k V : ℝ) else 0
  let WTfn : Fin (p ^ K) → ℝ := fun x =>
    ∑ k ∈ Tiny, if goodA p K V δ' k x then (mk p k V : ℝ) else 0
  have hW_active : ∀ x : Fin (p ^ K),
      Wfn x = ∑ k ∈ Active, if goodA p K V δ' k x then (mk p k V : ℝ) else 0 := by
    intro x
    dsimp [Wfn, Active]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hmk : 0 < mk p k V
    · simp [hmk]
    · have hmk0 : mk p k V = 0 := by omega
      by_cases hA : goodA p K V δ' k x <;> simp [hA, hmk0]
  have hhits_le : ∀ x : Fin (p ^ K),
      (∑ k ∈ Finset.range (K - 1), (hitsU k x : ℝ)) ≤
        (3 / 5 : ℝ) * lR + (2 / 5 : ℝ) * Wfn x := by
    intro x
    have hterm : ∀ k ∈ Finset.range (K - 1),
        (hitsU k x : ℝ) ≤
          if goodA p K V δ' k x then (mk p k V : ℝ) else (3 / 5) * (mk p k V : ℝ) := by
      intro k hk
      by_cases hA : goodA p K V δ' k x
      · rw [if_pos hA]
        have hle_nat : hitsU k x ≤ mk p k V := by
          dsimp [hitsU]
          have hle := Finset.card_le_card (Finset.filter_subset
            (fun u : ℤ => distToInt ((u : ℝ) * (((p ^ k * x.val : ℕ) : ℝ)) /
              ((p ^ K : ℕ) : ℝ)) ≤ δ') (Uk p k V))
          rw [Uk_card p k V hp hV_nz] at hle
          exact hle
        exact_mod_cast hle_nat
      · rw [if_neg hA]
        have hnot : ¬ ((3 : ℝ) * (mk p k V : ℝ) ≤ 5 * (hitsU k x : ℝ)) := by
          intro hge; exact hA ((hgoodA_iff k x).mpr hge)
        have hlt : 5 * (hitsU k x : ℝ) < 3 * (mk p k V : ℝ) := lt_of_not_ge hnot
        nlinarith
    have hsum_bound : (∑ k ∈ Finset.range (K - 1), (hitsU k x : ℝ)) ≤
        ∑ k ∈ Finset.range (K - 1),
          (if goodA p K V δ' k x then (mk p k V : ℝ) else (3 / 5) * (mk p k V : ℝ)) :=
      Finset.sum_le_sum hterm
    have hpoint : ∀ k ∈ Finset.range (K - 1),
        (if goodA p K V δ' k x then (mk p k V : ℝ) else (3 / 5) * (mk p k V : ℝ))
          = (3 / 5) * (mk p k V : ℝ) +
            (2 / 5) * (if goodA p K V δ' k x then (mk p k V : ℝ) else 0) := by
      intro k hk
      by_cases hA : goodA p K V δ' k x
      · simp only [if_pos hA]; ring
      · simp only [if_neg hA]; ring
    have hsum_eq : (∑ k ∈ Finset.range (K - 1),
        (if goodA p K V δ' k x then (mk p k V : ℝ) else (3 / 5) * (mk p k V : ℝ)))
        = (3 / 5) * (∑ k ∈ Finset.range (K - 1), (mk p k V : ℝ)) +
          (2 / 5) * (∑ k ∈ Finset.range (K - 1),
            if goodA p K V δ' k x then (mk p k V : ℝ) else 0) := by
      rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_eq' : (∑ k ∈ Finset.range (K - 1),
        (if goodA p K V δ' k x then (mk p k V : ℝ) else (3 / 5) * (mk p k V : ℝ)))
        = (3 / 5) * lR + (2 / 5) * Wfn x := by
      rw [hsum_eq, hsumk]
    linarith [hsum_bound, hsum_eq']
  have hActive_eq_union : Active = (Heavy ∪ Mid) ∪ Tiny := by
    ext k
    constructor
    · intro hk
      by_cases hU : k ∈ Heavy ∪ Mid
      · exact Finset.mem_union_left _ hU
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk, hU⟩)
    · intro hk
      rcases Finset.mem_union.mp hk with hU | hT
      · rcases Finset.mem_union.mp hU with hH | hM
        · exact (Finset.mem_filter.mp hH).1
        · exact (Finset.mem_filter.mp hM).1
      · exact (Finset.mem_sdiff.mp hT).1
  have hdisj_HM : Disjoint Heavy Mid := by
    apply Finset.disjoint_left.mpr
    intro k hkH hkM
    have hH := (Finset.mem_filter.mp hkH).2
    have hM := (Finset.mem_filter.mp hkM).2
    linarith [hH, hM.2]
  have hdisj_union_tiny : Disjoint (Heavy ∪ Mid) Tiny := by
    apply Finset.disjoint_left.mpr
    intro k hkU hkT
    have hsdiff := Finset.mem_sdiff.mp hkT
    exact hsdiff.2 hkU
  have hW_split : ∀ x : Fin (p ^ K),
      Wfn x = WHfn x + WMfn x + WTfn x := by
    intro x
    rw [hW_active x, hActive_eq_union]
    rw [Finset.sum_union hdisj_union_tiny, Finset.sum_union hdisj_HM]
  let Eℤ : Finset (Fin (p ^ K)) := Finset.univ.filter fun x =>
    (2 : ℝ) * (V.card : ℝ) ≤
      (3 : ℝ) * ((V.filter fun v : ℤ =>
        distToInt ((v : ℝ) * (x.val : ℝ) / ((p ^ K : ℕ) : ℝ)) ≤ δ').card : ℝ)
  let Hset : Finset (Fin (p ^ K)) :=
    Finset.univ.filter fun x => ∃ k ∈ Heavy, goodA p K V δ' k x
  let Mset : Finset (Fin (p ^ K)) :=
    Finset.univ.filter fun x =>
      (V.card : ℝ) / 12 ≤ Sfun p K V δ' Mid 0 x
  let Tset : Finset (Fin (p ^ K)) :=
    Finset.univ.filter fun x =>
      (V.card : ℝ) / 12 ≤ Sfun p K V δ' Tiny 0 x
  have hS_M : ∀ x : Fin (p ^ K), Sfun p K V δ' Mid 0 x = WMfn x := by
    intro x
    have hf0 : Mid.filter (fun j : ℕ => 0 ≤ j) = Mid := by
      ext j; simp
    dsimp [Sfun, WMfn]
    rw [hf0]
  have hS_T : ∀ x : Fin (p ^ K), Sfun p K V δ' Tiny 0 x = WTfn x := by
    intro x
    have hf0 : Tiny.filter (fun j : ℕ => 0 ≤ j) = Tiny := by
      ext j; simp
    dsimp [Sfun, WTfn]
    rw [hf0]
  have hE_subset : ∀ x ∈ Eℤ, x ∈ (Hset ∪ Mset) ∪ Tset := by
    intro x hx
    dsimp only [Eℤ] at hx
    rw [Finset.mem_filter] at hx
    have hxE : (2 : ℝ) * lR ≤
        (3 : ℝ) * ((V.filter fun v : ℤ =>
          distToInt ((v : ℝ) * (x.val : ℝ) / ((p ^ K : ℕ) : ℝ)) ≤ δ').card : ℝ) := by
      simpa [lR] using hx.2
    rw [htotal_eq x] at hxE
    have hWge : lR / 6 ≤ Wfn x := by
      have h2 := mul_le_mul_of_nonneg_left (hhits_le x) (by norm_num : (0 : ℝ) ≤ 3)
      nlinarith [hxE, h2]
    by_cases hH : x ∈ Hset
    · simp [Finset.mem_union, hH]
    · by_cases hM : x ∈ Mset
      · simp [Finset.mem_union, hM]
      · have hT : x ∈ Tset := by
          dsimp only [Tset]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ x, ?_⟩
          by_contra hnot
          have hnotT : Sfun p K V δ' Tiny 0 x < lR / 12 := by
            have h' : ¬ ((V.card : ℝ) / 12 ≤ Sfun p K V δ' Tiny 0 x) := hnot
            dsimp [lR]
            exact lt_of_not_ge h'
          have hnotM : Sfun p K V δ' Mid 0 x < lR / 12 := by
            have h' : ¬ ((V.card : ℝ) / 12 ≤ Sfun p K V δ' Mid 0 x) := by
              intro hle
              exact hM (by
                dsimp only [Mset]
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ x, hle⟩)
            dsimp [lR]
            exact lt_of_not_ge h'
          have hWH0 : WHfn x = 0 := by
            dsimp [WHfn]
            apply Finset.sum_eq_zero
            intro k hk
            have hnotA : ¬ goodA p K V δ' k x := by
              intro hA
              apply hH
              dsimp only [Hset]
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ x, ⟨k, hk, hA⟩⟩
            rw [if_neg hnotA]
          have hWM_lt : WMfn x < lR / 12 := by
            have := hS_M x
            linarith [hnotM, this]
          have hWT_lt : WTfn x < lR / 12 := by
            have := hS_T x
            linarith [hnotT, this]
          have hws := hW_split x
          linarith [hws, hWH0, hWM_lt, hWT_lt, hWge]
        simp [Finset.mem_union, hT]
  have hE_card_le : Eℤ.card ≤ Hset.card + Mset.card + Tset.card := by
    have hsub : Eℤ ⊆ (Hset ∪ Mset) ∪ Tset := fun x hx => hE_subset x hx
    calc Eℤ.card ≤ ((Hset ∪ Mset) ∪ Tset).card := Finset.card_le_card hsub
      _ ≤ (Hset ∪ Mset).card + Tset.card := Finset.card_union_le _ _
      _ ≤ (Hset.card + Mset.card) + Tset.card := by
          linarith [Finset.card_union_le Hset Mset]
      _ = Hset.card + Mset.card + Tset.card := by omega
  have hratio_le : (Eℤ.card : ℝ) / ((p ^ K : ℕ) : ℝ) ≤
      (Hset.card : ℝ) / ((p ^ K : ℕ) : ℝ) +
      (Mset.card : ℝ) / ((p ^ K : ℕ) : ℝ) +
      (Tset.card : ℝ) / ((p ^ K : ℕ) : ℝ) := by
    have hcast : (Eℤ.card : ℝ) ≤
        (Hset.card : ℝ) + (Mset.card : ℝ) + (Tset.card : ℝ) := by
      exact_mod_cast hE_card_le
    have hstep := div_le_div_of_nonneg_right hcast hNpos.le
    calc (Eℤ.card : ℝ) / ((p ^ K : ℕ) : ℝ)
        ≤ ((Hset.card : ℝ) + (Mset.card : ℝ) + (Tset.card : ℝ)) /
            ((p ^ K : ℕ) : ℝ) := hstep
      _ = (Hset.card : ℝ) / ((p ^ K : ℕ) : ℝ) +
            (Mset.card : ℝ) / ((p ^ K : ℕ) : ℝ) +
            (Tset.card : ℝ) / ((p ^ K : ℕ) : ℝ) := by
          rw [add_div, add_div]
  have hH := heavy_event_bound p K hp δ' hδ_pos hδ_hi V hV_ne hV_nz hK_parseval
    Heavy hHeavy_range hHeavy_pos hHeavy_gt hHeavy_card
  have hM := mid_event_bound p K hp hp_large δ' hδ_pos hδ_hi V hV_ne hV_nz hK_parseval
    hV_card Mid hMid_range hMid_pos hMid_le hMid_sum_le hMid_card_lt
  have hT := tiny_event_bound p K hp hp_large δ' hδ_hi V hV_ne hV_nz hV_card
    Tiny hTiny_range hTiny_pos hTiny_le hTiny_sum_le
  have hden : (0 : ℝ) < (p : ℝ) * (V.card : ℝ) := by
    have hLpos' : (0 : ℝ) < (V.card : ℝ) := by simpa [lR] using hLpos
    exact mul_pos hpR hLpos'
  have hfinal_bound : (Eℤ.card : ℝ) / ((p ^ K : ℕ) : ℝ) ≤
      3000000 / ((p : ℝ) * (V.card : ℝ)) := by
    have hsum_bounds : (Hset.card : ℝ) / ((p ^ K : ℕ) : ℝ) +
          (Mset.card : ℝ) / ((p ^ K : ℕ) : ℝ) +
          (Tset.card : ℝ) / ((p ^ K : ℕ) : ℝ) ≤
        (2937600 + 1 + 1 : ℝ) / ((p : ℝ) * (V.card : ℝ)) := by
      have hcombine : (2937600 : ℝ) / ((p : ℝ) * (V.card : ℝ)) +
          1 / ((p : ℝ) * (V.card : ℝ)) + 1 / ((p : ℝ) * (V.card : ℝ)) =
          (2937600 + 1 + 1 : ℝ) / ((p : ℝ) * (V.card : ℝ)) := by
        rw [← add_div, ← add_div]
      linarith [hratio_le, hH, hM, hT, hcombine]
    have hconst : ((2937600 : ℝ) + 1 + 1) / ((p : ℝ) * (V.card : ℝ)) ≤
        3000000 / ((p : ℝ) * (V.card : ℝ)) :=
      div_le_div_of_nonneg_right (by norm_num) hden.le
    exact hratio_le.trans (hsum_bounds.trans hconst)
  have houter : (Finset.univ.filter fun x : Fin (p ^ K) =>
        (2 : ℝ) * (V.card : ℝ) ≤
          (3 : ℝ) * ((V.filter fun v =>
            distToInt ((v : ℝ) * (x.val : ℝ) / ((p ^ K : ℕ) : ℝ)) ≤ δ').card : ℝ)) = Eℤ := by
    ext x
    dsimp only [Eℤ]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [card_filter_cast_eq V (fun z : ℝ =>
      distToInt (z * (x.val : ℝ) / ((p ^ K : ℕ) : ℝ)) ≤ δ')]
  rw [houter]
  exact hfinal_bound

private lemma parseval_two_thirds_special
    (M : ℕ) (hM : 0 < M)
    (U : Finset ℤ) (hU_ne : U.Nonempty) (hU_nz : ∀ u ∈ U, u ≠ 0)
    (hM_large : ∀ u ∈ U, 2 * u.natAbs < M) :
    ((Finset.univ.filter fun y : Fin M =>
        (2 : ℝ) / 3 * (U.card : ℝ) ≤
          ((U.filter (fun u : ℤ =>
            distToInt ((u : ℝ) * (y.val : ℝ) / (M : ℝ)) ≤ 1 / 8)).card : ℝ)).card : ℝ) /
      (M : ℝ)
      ≤ 60 / (U.card : ℝ) := by
  classical
  have hUpos : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hU_ne
  have hcos := cos_pi_div_four_ge_7_10
  have harg0 : 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 := by ring
  have hgap : 0 < (2 : ℝ) / 3 * Real.cos (2 * Real.pi * (1 / 8)) - (1 - (2 : ℝ) / 3) := by
    rw [harg0]
    nlinarith [hcos]
  have hres := finite_parseval_cos_set_bound M hM U hU_ne hU_nz hM_large
    ((2 : ℝ) / 3) (1 / 8) (by norm_num) (by norm_num) (by norm_num) hgap
  have houter : (Finset.univ.filter fun y : Fin M =>
        (2 : ℝ) / 3 * (U.card : ℝ) ≤
          ((U.filter fun u =>
            distToInt ((u : ℝ) * (y.val : ℝ) / (M : ℝ)) ≤ 1 / 8).card : ℝ))
      = (Finset.univ.filter fun y : Fin M =>
        (2 : ℝ) / 3 * (U.card : ℝ) ≤
          ((U.filter (fun u : ℤ =>
            distToInt ((u : ℝ) * (y.val : ℝ) / (M : ℝ)) ≤ 1 / 8)).card : ℝ)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [card_filter_cast_eq U (fun z : ℝ =>
      distToInt (z * (y.val : ℝ) / (M : ℝ)) ≤ 1 / 8)]
  have hres'' : ((Finset.univ.filter fun y : Fin M =>
        (2 : ℝ) / 3 * (U.card : ℝ) ≤
          ((U.filter (fun u : ℤ =>
            distToInt ((u : ℝ) * (y.val : ℝ) / (M : ℝ)) ≤ 1 / 8)).card : ℝ)).card : ℝ) /
      (M : ℝ) ≤ 1 / (((2 : ℝ) / 3 * Real.cos (2 * Real.pi * (1 / 8)) - (1 - 2 / 3)) ^ 2 *
        (U.card : ℝ)) := by
    rw [← houter]
    exact hres
  refine hres''.trans ?_
  set g : ℝ := (2 : ℝ) / 3 * Real.cos (2 * Real.pi * (1 / 8)) - (1 - (2 : ℝ) / 3) with hg
  have hgpos : 0 < g := hgap
  have hg_ge : (2 : ℝ) / 15 ≤ g := by
    dsimp [g]
    rw [harg0]
    nlinarith [hcos]
  have hgsq : (4 : ℝ) / 225 ≤ g ^ 2 := by nlinarith [hg_ge, hgpos]
  have h60 : (1 : ℝ) ≤ 60 * g ^ 2 := by nlinarith [hgsq]
  rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hgpos) hUpos) hUpos]
  nlinarith [h60, hUpos]

private lemma distToInt_add_le (x y : ℝ) :
    distToInt (x + y) ≤ distToInt x + distToInt y := by
  have h := distToInt_sub_le x (-y)
  have hy : distToInt (-y) = distToInt y := distToInt_neg' y
  simpa [sub_eq_add_neg, hy] using h

set_option maxHeartbeats 2000000 in
theorem subgroup_mdl_zmod_prime_bridge
    (n : ℕ) (hn : 2 ≤ n)
    (V : Finset ℤ) (hV_ne : V.Nonempty) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (hV_card : V.card ≤ n)
    (P : ℕ) (hP_pos : 0 < P)
    (hP_large : ∀ v ∈ V, 24 * n * v.natAbs < P) :
    ((Finset.univ.filter fun ξ : Fin P =>
        (2 : ℝ) * (V.card : ℝ) ≤
          (3 : ℝ) * ((V.filter fun v =>
            distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤ 5 / (8 * (n : ℝ))).card : ℝ)).card : ℝ) /
      (P : ℝ)
      ≤ (200000000 : ℝ) / ((n : ℝ) * (V.card : ℝ)) := by
  classical
  let Eℤ : Finset (Fin P) := Finset.univ.filter fun ξ : Fin P =>
    (2 : ℝ) * (V.card : ℝ) ≤
      (3 : ℝ) * ((V.filter fun v : ℤ =>
        distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤ 5 / (8 * (n : ℝ))).card : ℝ)
  have hLpos : 0 < (V.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hV_ne
  have hnRpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hPposR : 0 < (P : ℝ) := by exact_mod_cast hP_pos
  have hdenE : (0 : ℝ) < (n : ℝ) * (V.card : ℝ) := mul_pos hnRpos hLpos
  have houter : (Finset.univ.filter fun ξ : Fin P =>
        (2 : ℝ) * (V.card : ℝ) ≤
          (3 : ℝ) * ((V.filter fun v =>
            distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤ 5 / (8 * (n : ℝ))).card : ℝ)) = Eℤ := by
    ext ξ
    dsimp only [Eℤ]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [card_filter_cast_eq V (fun z : ℝ =>
      distToInt (z * (ξ.val : ℝ) / (P : ℝ)) ≤ 5 / (8 * (n : ℝ)))]
  have hmain : (Eℤ.card : ℝ) / (P : ℝ) ≤
      200000000 / ((n : ℝ) * (V.card : ℝ)) := by
    by_cases hle4 : n ≤ 4
    · -- Case 1: 2 ≤ n ≤ 4
      have hnle4 : (n : ℝ) ≤ 4 := by exact_mod_cast hle4
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hLle : (V.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hV_card
      have hdenle16 : (n : ℝ) * (V.card : ℝ) ≤ 16 := by
        nlinarith [hn2R, hnle4, hLle, hLpos]
      have hcard : Eℤ.card ≤ P := by
        have h := Finset.card_le_card (Finset.subset_univ Eℤ :
          Eℤ ⊆ (Finset.univ : Finset (Fin P)))
        simpa [Finset.card_univ, Fintype.card_fin] using h
      have hratio1 : (Eℤ.card : ℝ) / (P : ℝ) ≤ 1 := by
        rw [div_le_iff₀ hPposR]
        simpa using (show (Eℤ.card : ℝ) ≤ (P : ℝ) by exact_mod_cast hcard)
      have hconst : (1 : ℝ) ≤ 200000000 / ((n : ℝ) * (V.card : ℝ)) := by
        rw [le_div_iff₀ hdenE]
        nlinarith [hdenle16]
      exact hratio1.trans hconst
    · by_cases hlt100000 : n < 100000
      · -- Case 2: 5 ≤ n < 100000
        have hn5 : 5 ≤ n := by omega
        have hnR5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
        have hnltR : (n : ℝ) < 100000 := by exact_mod_cast hlt100000
        have hδle : 5 / (8 * (n : ℝ)) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (n : ℝ))
            (by norm_num : (0 : ℝ) < 8)]
          nlinarith [hnR5]
        have hMlarge : ∀ v ∈ V, 2 * v.natAbs < P := by
          intro v hv
          have hp := hP_large v hv
          have h2le : 2 ≤ 24 * n := by omega
          have hle : 2 * v.natAbs ≤ 24 * n * v.natAbs :=
            Nat.mul_le_mul_right v.natAbs h2le
          exact lt_of_le_of_lt hle hp
        have hparse := parseval_two_thirds_special P hP_pos V hV_ne hV_nz hMlarge
        let Eparse : Finset (Fin P) := Finset.univ.filter fun ξ : Fin P =>
          (2 : ℝ) / 3 * (V.card : ℝ) ≤
            ((V.filter fun v : ℤ =>
              distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤ 1 / 8).card : ℝ)
        have hsub : Eℤ ⊆ Eparse := by
          intro ξ hξ
          dsimp only [Eℤ] at hξ
          rw [Finset.mem_filter] at hξ
          have hSle : (((V.filter fun v : ℤ =>
                distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤ 5 / (8 * (n : ℝ))).card : ℕ) : ℝ)
              ≤ (((V.filter fun v : ℤ =>
                distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤ 1 / 8).card : ℕ) : ℝ) := by
            have hfilt : (V.filter fun v : ℤ =>
                  distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤ 5 / (8 * (n : ℝ)))
                ⊆ (V.filter fun v : ℤ =>
                  distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤ 1 / 8) := by
              intro v hv
              rw [Finset.mem_filter] at hv ⊢
              exact ⟨hv.1, le_trans hv.2 hδle⟩
            exact_mod_cast Finset.card_le_card hfilt
          dsimp only [Eparse]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ ξ, ?_⟩
          nlinarith [hξ.2, hSle]
        have hcard_le : Eℤ.card ≤ Eparse.card := Finset.card_le_card hsub
        have hcardR : (Eℤ.card : ℝ) ≤ (Eparse.card : ℝ) := by exact_mod_cast hcard_le
        have hratio2 : (Eℤ.card : ℝ) / (P : ℝ) ≤ 60 / (V.card : ℝ) := by
          calc (Eℤ.card : ℝ) / (P : ℝ)
              ≤ (Eparse.card : ℝ) / (P : ℝ) :=
                div_le_div_of_nonneg_right hcardR hPposR.le
            _ ≤ 60 / (V.card : ℝ) := by simpa [Eparse] using hparse
        have htarget2 : 60 / (V.card : ℝ) ≤ 200000000 / ((n : ℝ) * (V.card : ℝ)) := by
          rw [div_le_div_iff₀ hLpos hdenE]
          have hcoef : (60 : ℝ) * (n : ℝ) ≤ 200000000 := by nlinarith [hnltR]
          have := mul_le_mul_of_nonneg_right hcoef hLpos.le
          nlinarith [this]
        exact hratio2.trans htarget2
      · -- Case 3: n ≥ 100000
        have hge100000 : 100000 ≤ n := by omega
        have hnposN : 0 < n := by omega
        let m : ℕ := (3 * n) / 64
        have hmge : 4687 ≤ m := by
          dsimp [m]
          rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 64)]
          omega
        have hmne : m ≠ 0 := by omega
        obtain ⟨p, hpprime, hpgtm, hple2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hmne
        have hp_large : 1000 ≤ p := by omega
        have hpRpos : 0 < (p : ℝ) := by exact_mod_cast hpprime.pos
        have hp2 : 2 ≤ p := by omega
        have h3n_lt_64p : 3 * n < 64 * p := by
          have hlt := Nat.lt_mul_div_succ (3 * n) (by norm_num : 0 < 64)
          have hlt' : 3 * n < 64 * (m + 1) := by simpa [m] using hlt
          have hsucc : m + 1 ≤ p := by omega
          exact lt_of_lt_of_le hlt' (Nat.mul_le_mul_left 64 hsucc)
        have hn_lt_p2 : n < p ^ 2 := by
          have h64le : 64 ≤ 3 * p := by omega
          have hle1 : 64 * p ≤ 3 * p ^ 2 := by
            have h := Nat.mul_le_mul_right p h64le
            have hR : (3 * p) * p = 3 * p ^ 2 := by ring
            rwa [hR] at h
          have h3n_lt_3p2 : 3 * n < 3 * p ^ 2 :=
            lt_of_lt_of_le h3n_lt_64p hle1
          exact (Nat.mul_lt_mul_left (by norm_num : 0 < 3)).mp h3n_lt_3p2
        have hV_card_p : V.card ≤ p ^ 2 := le_trans hV_card (le_of_lt hn_lt_p2)
        let a : ℕ := V.sup (fun v => padicValNat p v.natAbs)
        let b : ℕ := V.sup (fun v => 2 * v.natAbs)
        let K : ℕ := a + 2 + P + b + 2
        have hb_ge2 : 2 ≤ b := by
          obtain ⟨v0, hv0⟩ := hV_ne
          have hle : 2 * v0.natAbs ≤ b :=
            Finset.le_sup (f := fun v : ℤ => 2 * v.natAbs) hv0
          have hv0nz : v0.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hV_nz v0 hv0)
          have hge : 2 ≤ 2 * v0.natAbs := by omega
          omega
        have hK_val : ∀ v ∈ V, padicValNat p v.natAbs + 2 ≤ K := by
          intro v hv
          have hle : padicValNat p v.natAbs ≤ a :=
            Finset.le_sup (f := fun v : ℤ => padicValNat p v.natAbs) hv
          dsimp [K]
          omega
        have hK_parseval : ∀ v ∈ V,
            2 * v.natAbs < p ^ (K - padicValNat p v.natAbs - 1) := by
          intro v hv
          have hle_a : padicValNat p v.natAbs ≤ a :=
            Finset.le_sup (f := fun v : ℤ => padicValNat p v.natAbs) hv
          have hle_b : 2 * v.natAbs ≤ b :=
            Finset.le_sup (f := fun v : ℤ => 2 * v.natAbs) hv
          have hb_lt_pow : b < p ^ b := by
            have h1 : b < 2 ^ b := Nat.lt_two_pow_self
            have h2 : 2 ^ b ≤ p ^ b := Nat.pow_le_pow_left hp2 b
            exact lt_of_lt_of_le h1 h2
          have hexp_ge_b : b ≤ K - padicValNat p v.natAbs - 1 := by
            dsimp [K]
            omega
          have hpow_le : p ^ b ≤ p ^ (K - padicValNat p v.natAbs - 1) :=
            Nat.pow_le_pow_right (by omega : 0 < p) hexp_ge_b
          exact lt_of_lt_of_le (lt_of_le_of_lt hle_b hb_lt_pow) hpow_le
        have h2P_le_pK : 2 * P ≤ p ^ K := by
          have hKge : P + 2 ≤ K := by
            dsimp [K]
            omega
          have hpow2_le : 2 ^ (P + 2) ≤ 2 ^ K :=
            Nat.pow_le_pow_right (by norm_num : 0 < 2) hKge
          have hpow_le_p : 2 ^ K ≤ p ^ K := Nat.pow_le_pow_left hp2 K
          have hPpow : P ≤ 2 ^ P := (Nat.lt_two_pow_self (n := P)).le
          have h2P : 2 * P ≤ 2 ^ (P + 2) := by
            calc 2 * P ≤ 4 * P := by omega
              _ ≤ 4 * (2 ^ P) := Nat.mul_le_mul_left 4 hPpow
              _ = 2 ^ (P + 2) := by rw [pow_add]; ring
          exact le_trans h2P (le_trans hpow2_le hpow_le_p)
        let W : ℕ := (p ^ K) / P
        have hP_le_pK : P ≤ p ^ K := by omega
        have hWpos : 0 < W := Nat.div_pos hP_le_pK hP_pos
        have hpK_le_2PW : p ^ K ≤ 2 * P * W := by
          have hdm := Nat.div_add_mod (p ^ K) P
          have hmodlt := Nat.mod_lt (p ^ K) hP_pos
          have hlePW : P ≤ P * W := by
            calc P = P * 1 := (Nat.mul_one P).symm
              _ ≤ P * W := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hWpos)
          have hrle : (p ^ K) % P ≤ P * W := le_trans (le_of_lt hmodlt) hlePW
          have hEq : P * W + (p ^ K) % P = p ^ K := by
            dsimp [W]
            exact hdm
          rw [← hEq]
          calc P * W + (p ^ K) % P ≤ P * W + P * W :=
                Nat.add_le_add_left hrle (P * W)
            _ = 2 * P * W := by ring
        let delta : ℝ := 2 / (3 * (n : ℝ))
        have hdelta_pos : 0 < delta := by
          dsimp [delta]
          exact div_pos (by norm_num) (mul_pos (by norm_num) hnRpos)
        have hmR_le : (m : ℝ) ≤ (3 * (n : ℝ)) / 64 := by
          have hnat : 64 * m ≤ 3 * n := by
            dsimp [m]
            have h := Nat.div_mul_le_self (3 * n) 64
            simpa [Nat.mul_comm] using h
          have hR : ((64 * m : ℕ) : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at hR
          linarith
        have hp_ub : (p : ℝ) ≤ (3 * (n : ℝ)) / 32 := by
          have hpleR : (p : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hple2m
          linarith
        have hdelta_hi : (p : ℝ) * delta ≤ 1 / 16 := by
          dsimp [delta]
          calc (p : ℝ) * (2 / (3 * (n : ℝ)))
              ≤ ((3 * (n : ℝ)) / 32) * (2 / (3 * (n : ℝ))) :=
                mul_le_mul_of_nonneg_right hp_ub (by positivity)
            _ = 1 / 16 := by
                field_simp [hnRpos.ne']
                ring
        have hpad := subgroup_mdl_finite_padic p hpprime hp_large delta hdelta_pos hdelta_hi
          V hV_ne hV_nz hV_card_p K hK_val hK_parseval
        let Epadℤ : Finset (Fin (p ^ K)) := Finset.univ.filter fun x : Fin (p ^ K) =>
          (2 : ℝ) * (V.card : ℝ) ≤
            (3 : ℝ) * ((V.filter fun v : ℤ =>
              distToInt ((v : ℝ) * (x.val : ℝ) / ((p ^ K : ℕ) : ℝ)) ≤ delta).card : ℝ)
        have hEpad_eq : (Finset.univ.filter fun x : Fin (p ^ K) =>
              (2 : ℝ) * (V.card : ℝ) ≤
                (3 : ℝ) * ((V.filter fun v =>
                  distToInt ((v : ℝ) * (x.val : ℝ) / ((p ^ K : ℕ) : ℝ)) ≤ delta).card : ℝ))
            = Epadℤ := by
          ext x
          dsimp only [Epadℤ]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [card_filter_cast_eq V (fun z : ℝ =>
            distToInt (z * (x.val : ℝ) / ((p ^ K : ℕ) : ℝ)) ≤ delta)]
        have hpad' : (Epadℤ.card : ℝ) / ((p ^ K : ℕ) : ℝ) ≤
            3000000 / ((p : ℝ) * (V.card : ℝ)) := by
          have h := hpad
          rw [hEpad_eq] at h
          exact h
        let s : Fin P → ℕ := fun ξ => (p ^ K * ξ.val) / P
        have hdiv_add_le : ∀ x y : ℕ, x / P + y / P ≤ (x + y) / P := by
          intro x y
          have hx := Nat.div_add_mod x P
          have hy := Nat.div_add_mod y P
          have hxy : x + y = P * (x / P + y / P) + (x % P + y % P) := by
            calc x + y = (P * (x / P) + x % P) + (P * (y / P) + y % P) := by
                  rw [hx, hy]
              _ = P * (x / P + y / P) + (x % P + y % P) := by ring
          have h := Nat.mul_add_div hP_pos (x / P + y / P) (x % P + y % P)
          rw [← hxy] at h
          rw [h]
          exact Nat.le_add_right _ _
        have hstart_add_W_le : ∀ ξ : Fin P, s ξ + W ≤ (p ^ K * (ξ.val + 1)) / P := by
          intro ξ
          have h := hdiv_add_le (p ^ K * ξ.val) (p ^ K)
          have heq : p ^ K * ξ.val + p ^ K = p ^ K * (ξ.val + 1) := by ring
          dsimp [s, W]
          rw [heq] at h
          exact h
        have hφ_lt : ∀ (ξ : Fin P) (t : Fin W), s ξ + t.val < p ^ K := by
          intro ξ t
          have hlt1 : s ξ + t.val < s ξ + W := Nat.add_lt_add_left t.isLt (s ξ)
          have hle2 : s ξ + W ≤ p ^ K := by
            have h1 := hstart_add_W_le ξ
            have hxi : ξ.val + 1 ≤ P := Nat.succ_le_of_lt ξ.isLt
            have hmul : p ^ K * (ξ.val + 1) ≤ p ^ K * P :=
              Nat.mul_le_mul_left (p ^ K) hxi
            have hdivle : (p ^ K * (ξ.val + 1)) / P ≤ (p ^ K * P) / P :=
              Nat.div_le_div_right hmul
            have hpp : (p ^ K * P) / P = p ^ K := by
              exact Nat.mul_div_cancel (p ^ K) hP_pos
            omega
          exact lt_of_lt_of_le hlt1 hle2
        let φ : Fin P × Fin W → Fin (p ^ K) := fun z =>
          ⟨s z.1 + z.2.val, hφ_lt z.1 z.2⟩
        have hφ_inj : Function.Injective φ := by
          intro z1 z2 hφeq
          rcases z1 with ⟨ξ1, t1⟩
          rcases z2 with ⟨ξ2, t2⟩
          have hval : s ξ1 + t1.val = s ξ2 + t2.val := by
            have := congrArg Fin.val hφeq
            simpa [φ] using this
          have hξval : ξ1.val = ξ2.val := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hle : ξ1.val + 1 ≤ ξ2.val := hlt
              have hmono : (p ^ K * (ξ1.val + 1)) / P ≤ (p ^ K * ξ2.val) / P :=
                Nat.div_le_div_right (Nat.mul_le_mul_left (p ^ K) hle)
              have hsle : s ξ1 + W ≤ s ξ2 :=
                le_trans (hstart_add_W_le ξ1) (by simpa [s] using hmono)
              have hlt1 : s ξ1 + t1.val < s ξ1 + W := Nat.add_lt_add_left t1.isLt (s ξ1)
              have hle2 : s ξ2 ≤ s ξ2 + t2.val := Nat.le_add_right _ _
              omega
            · have hle : ξ2.val + 1 ≤ ξ1.val := hgt
              have hmono : (p ^ K * (ξ2.val + 1)) / P ≤ (p ^ K * ξ1.val) / P :=
                Nat.div_le_div_right (Nat.mul_le_mul_left (p ^ K) hle)
              have hsle : s ξ2 + W ≤ s ξ1 :=
                le_trans (hstart_add_W_le ξ2) (by simpa [s] using hmono)
              have hlt1 : s ξ2 + t2.val < s ξ2 + W := Nat.add_lt_add_left t2.isLt (s ξ2)
              have hle2 : s ξ1 ≤ s ξ1 + t1.val := Nat.le_add_right _ _
              omega
          have hξ : ξ1 = ξ2 := Fin.ext hξval
          subst hξ
          have htval : t1.val = t2.val := Nat.add_left_cancel hval
          exact Prod.ext rfl (Fin.ext htval)
        have hφ_dist : ∀ (ξ : Fin P) (t : Fin W),
            |((φ (ξ, t)).val : ℝ) / ((p ^ K : ℕ) : ℝ) - (ξ.val : ℝ) / (P : ℝ)|
              < 1 / (P : ℝ) := by
          intro ξ t
          let PK : ℝ := ((p ^ K : ℕ) : ℝ)
          let PR : ℝ := (P : ℝ)
          have hPKpos : 0 < PK := by
            dsimp [PK]; exact_mod_cast pow_pos hpprime.pos K
          have hPRpos : 0 < PR := hPposR
          let x : Fin (p ^ K) := φ (ξ, t)
          have hxval : x.val = s ξ + t.val := rfl
          set rem : ℕ := (p ^ K * ξ.val) % P with hrem
          have hdm := Nat.div_add_mod (p ^ K * ξ.val) P
          have hdm' : P * s ξ + rem = p ^ K * ξ.val := by
            dsimp [s, rem]
            exact hdm
          have hmodlt : rem < P := by
            dsimp [rem]; exact Nat.mod_lt (p ^ K * ξ.val) hP_pos
          have hdmR : PR * (s ξ : ℝ) + (rem : ℝ) = PK * (ξ.val : ℝ) := by
            have hR : ((P * s ξ + rem : ℕ) : ℝ) = ((p ^ K * ξ.val : ℕ) : ℝ) := by
              exact_mod_cast hdm'
            push_cast at hR
            simp only [PK, PR, Nat.cast_pow] at hR ⊢
            linarith
          have hremR : (rem : ℝ) < PR := by
            have hR : (rem : ℝ) < (P : ℝ) := by exact_mod_cast hmodlt
            simpa [PR] using hR
          have hlo : PR * (s ξ : ℝ) ≤ PK * (ξ.val : ℝ) := by linarith
          have hhi : PK * (ξ.val : ℝ) < PR * ((s ξ : ℝ) + 1) := by
            have : PR * ((s ξ : ℝ) + 1) = PR * (s ξ : ℝ) + PR := by ring
            linarith
          have hxr_eq : (x.val : ℝ) = (s ξ : ℝ) + (t.val : ℝ) := by
            rw [hxval]; push_cast; ring
          have htR_lt_W : (t.val : ℝ) < (W : ℝ) := by exact_mod_cast t.isLt
          have hWP : W * P ≤ p ^ K := Nat.div_mul_le_self (p ^ K) P
          have hWP' : (W : ℝ) * PR ≤ PK := by
            have hR : (((W * P : ℕ)) : ℝ) ≤ ((p ^ K : ℕ) : ℝ) := by exact_mod_cast hWP
            push_cast at hR
            simpa [PK, PR] using hR
          have hPKge2 : 2 * PR ≤ PK := by
            have hR : ((2 * P : ℕ) : ℝ) ≤ ((p ^ K : ℕ) : ℝ) := by exact_mod_cast h2P_le_pK
            push_cast at hR
            simpa [PK, PR] using hR
          have hlo_div : (s ξ : ℝ) / PK ≤ (ξ.val : ℝ) / PR := by
            rw [div_le_div_iff₀ hPKpos hPRpos]
            nlinarith [hlo]
          have hhi_div : (ξ.val : ℝ) / PR < ((s ξ : ℝ) + 1) / PK := by
            rw [div_lt_div_iff₀ hPRpos hPKpos]
            nlinarith [hhi]
          have hstep_lo : (s ξ : ℝ) / PK > (ξ.val : ℝ) / PR - 1 / PK := by
            have hEq : ((s ξ : ℝ) + 1) / PK = (s ξ : ℝ) / PK + 1 / PK := by
              field_simp [hPKpos.ne']
            linarith
          have hstep_xlo : (x.val : ℝ) / PK ≥ (s ξ : ℝ) / PK := by
            have hge : (s ξ : ℝ) ≤ (x.val : ℝ) := by
              rw [hxr_eq]
              have ht0 : (0 : ℝ) ≤ (t.val : ℝ) := by exact_mod_cast Nat.zero_le t.val
              linarith
            exact div_le_div_of_nonneg_right hge hPKpos.le
          have hinv_lt : 1 / PK < 1 / PR := by
            rw [one_div, one_div, inv_lt_inv₀ hPKpos hPRpos]
            linarith
          have ht_div_lt : (t.val : ℝ) / PK < 1 / PR := by
            rw [div_lt_div_iff₀ hPKpos hPRpos]
            have h1 : (t.val : ℝ) * PR < (W : ℝ) * PR :=
              mul_lt_mul_of_pos_right htR_lt_W hPRpos
            nlinarith [h1, hWP']
          have hxdiv : (x.val : ℝ) / PK = (s ξ : ℝ) / PK + (t.val : ℝ) / PK := by
            rw [hxr_eq]
            field_simp [hPKpos.ne']
          rw [abs_lt]
          constructor
          · rw [hxdiv]; linarith
          · rw [hxdiv]; linarith
        have hφ_mem : ∀ (ξ : Fin P), ξ ∈ Eℤ → ∀ t : Fin W,
            φ (ξ, t) ∈ Epadℤ := by
          intro ξ hξ t
          dsimp only [Eℤ] at hξ
          rw [Finset.mem_filter] at hξ
          have hdist_le_delta : ∀ v ∈ V,
              distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤ 5 / (8 * (n : ℝ)) →
                distToInt ((v : ℝ) * ((φ (ξ, t)).val : ℝ) /
                  ((p ^ K : ℕ) : ℝ)) ≤ delta := by
            intro v hv hsmall
            have hdiff := hφ_dist ξ t
            have hvabs : |(v : ℝ)| = (v.natAbs : ℝ) := by
              have hcast_int : ((v.natAbs : ℕ) : ℤ) = |v| := Int.natCast_natAbs v
              have h1 : ((v.natAbs : ℕ) : ℝ) = ((|v| : ℤ) : ℝ) := by
                rw [← Int.cast_natCast (R := ℝ) (n := v.natAbs), hcast_int]
              have h2 : ((|v| : ℤ) : ℝ) = |(v : ℝ)| := Int.cast_abs
              exact (h1.trans h2).symm
            have hvpos : 0 < (v.natAbs : ℝ) := by
              have : 0 < v.natAbs := Int.natAbs_pos.mpr (hV_nz v hv)
              exact_mod_cast this
            have hscale : |(v : ℝ) * ((φ (ξ, t)).val : ℝ) / ((p ^ K : ℕ) : ℝ) -
                  (v : ℝ) * (ξ.val : ℝ) / (P : ℝ)|
                < (v.natAbs : ℝ) / (P : ℝ) := by
              have hEq : (v : ℝ) * ((φ (ξ, t)).val : ℝ) / ((p ^ K : ℕ) : ℝ) -
                    (v : ℝ) * (ξ.val : ℝ) / (P : ℝ)
                  = (v : ℝ) * (((φ (ξ, t)).val : ℝ) / ((p ^ K : ℕ) : ℝ) -
                    (ξ.val : ℝ) / (P : ℝ)) := by ring
              rw [hEq, abs_mul, hvabs]
              calc (v.natAbs : ℝ) *
                    |((φ (ξ, t)).val : ℝ) / ((p ^ K : ℕ) : ℝ) -
                      (ξ.val : ℝ) / (P : ℝ)|
                  < (v.natAbs : ℝ) * (1 / (P : ℝ)) :=
                    mul_lt_mul_of_pos_left hdiff hvpos
                _ = (v.natAbs : ℝ) / (P : ℝ) := by ring
            have hPvR : (24 : ℝ) * (n : ℝ) * (v.natAbs : ℝ) < (P : ℝ) := by
              have h := hP_large v hv
              have hR : ((24 * n * v.natAbs : ℕ) : ℝ) < (P : ℝ) := by exact_mod_cast h
              push_cast at hR
              exact hR
            have hvdiv : (v.natAbs : ℝ) / (P : ℝ) < 1 / (24 * (n : ℝ)) := by
              rw [div_lt_div_iff₀ hPposR (by positivity : (0 : ℝ) < 24 * (n : ℝ))]
              nlinarith [hPvR]
            have htri : distToInt ((v : ℝ) * ((φ (ξ, t)).val : ℝ) /
                  ((p ^ K : ℕ) : ℝ)) ≤
                distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) +
                  |(v : ℝ) * ((φ (ξ, t)).val : ℝ) / ((p ^ K : ℕ) : ℝ) -
                    (v : ℝ) * (ξ.val : ℝ) / (P : ℝ)| := by
              let A0 : ℝ := (v : ℝ) * (ξ.val : ℝ) / (P : ℝ)
              let B0 : ℝ := (v : ℝ) * ((φ (ξ, t)).val : ℝ) / ((p ^ K : ℕ) : ℝ)
              have hsplit : B0 = A0 + (B0 - A0) := by ring
              calc distToInt B0
                  = distToInt (A0 + (B0 - A0)) := congrArg distToInt hsplit
                _ ≤ distToInt A0 + distToInt (B0 - A0) := distToInt_add_le _ _
                _ ≤ distToInt A0 + |B0 - A0| :=
                      add_le_add le_rfl (distToInt_le_abs _)
            have hlt : distToInt ((v : ℝ) * ((φ (ξ, t)).val : ℝ) /
                  ((p ^ K : ℕ) : ℝ)) < 5 / (8 * (n : ℝ)) + 1 / (24 * (n : ℝ)) := by
              linarith [htri, hscale, hvdiv, hsmall]
            have hsum : (5 : ℝ) / (8 * (n : ℝ)) + 1 / (24 * (n : ℝ)) =
                2 / (3 * (n : ℝ)) := by
              field_simp [hnRpos.ne']
              ring
            rw [hsum] at hlt
            exact le_of_lt hlt
          have hfilt_sub : (V.filter fun v : ℤ =>
                distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤ 5 / (8 * (n : ℝ)))
              ⊆ (V.filter fun v : ℤ =>
                distToInt ((v : ℝ) * ((φ (ξ, t)).val : ℝ) /
                  ((p ^ K : ℕ) : ℝ)) ≤ delta) := by
            intro v hv
            rw [Finset.mem_filter] at hv ⊢
            exact ⟨hv.1, hdist_le_delta v hv.1 hv.2⟩
          have hcardR : (((V.filter fun v : ℤ =>
                distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤ 5 / (8 * (n : ℝ))).card : ℕ) : ℝ)
              ≤ (((V.filter fun v : ℤ =>
                distToInt ((v : ℝ) * ((φ (ξ, t)).val : ℝ) /
                  ((p ^ K : ℕ) : ℝ)) ≤ delta).card : ℕ) : ℝ) := by
            exact_mod_cast Finset.card_le_card hfilt_sub
          dsimp only [Epadℤ]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          nlinarith [hξ.2, hcardR]
        have hcount : Eℤ.card * W ≤ Epadℤ.card := by
          let domain : Finset (Fin P × Fin W) := Eℤ ×ˢ Finset.univ
          have hsub_img : Finset.image φ domain ⊆ Epadℤ := by
            intro x hx
            rw [Finset.mem_image] at hx
            obtain ⟨z, hz, rfl⟩ := hx
            rw [Finset.mem_product] at hz
            exact hφ_mem z.1 hz.1 z.2
          have hcard_img : (Finset.image φ domain).card ≤ Epadℤ.card :=
            Finset.card_le_card hsub_img
          have hcard_eq : (Finset.image φ domain).card = domain.card :=
            Finset.card_image_of_injective domain hφ_inj
          have hdomain_card : domain.card = Eℤ.card * W := by
            dsimp [domain]
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
          rw [hcard_eq, hdomain_card] at hcard_img
          exact hcard_img
        have hWposR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWpos
        have hPKposR : 0 < ((p ^ K : ℕ) : ℝ) := by
          exact_mod_cast pow_pos hpprime.pos K
        have hEratio : (Eℤ.card : ℝ) / (P : ℝ) ≤
            2 * (3000000 / ((p : ℝ) * (V.card : ℝ))) := by
          have hcountR : (Eℤ.card : ℝ) * (W : ℝ) ≤ (Epadℤ.card : ℝ) := by
            exact_mod_cast hcount
          have hPWpos : 0 < (P : ℝ) * (W : ℝ) := mul_pos hPposR hWposR
          have hstep1 : (Eℤ.card : ℝ) / (P : ℝ) =
              ((Eℤ.card : ℝ) * (W : ℝ)) / ((P : ℝ) * (W : ℝ)) := by
            field_simp [hPposR.ne', hWposR.ne']
          rw [hstep1]
          have hstep2 : ((Eℤ.card : ℝ) * (W : ℝ)) / ((P : ℝ) * (W : ℝ)) ≤
              (Epadℤ.card : ℝ) / ((P : ℝ) * (W : ℝ)) :=
            div_le_div_of_nonneg_right hcountR hPWpos.le
          have hlePK : ((p ^ K : ℕ) : ℝ) ≤ 2 * ((P : ℝ) * (W : ℝ)) := by
            have hR : ((p ^ K : ℕ) : ℝ) ≤ ((2 * P * W : ℕ) : ℝ) := by
              exact_mod_cast hpK_le_2PW
            push_cast at hR
            simp only [Nat.cast_pow] at hR ⊢
            nlinarith [hR]
          have hcard_nonneg : 0 ≤ (Epadℤ.card : ℝ) := Nat.cast_nonneg _
          have hinv : (1 : ℝ) / ((P : ℝ) * (W : ℝ)) ≤ 2 / ((p ^ K : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ hPWpos hPKposR]
            nlinarith [hlePK]
          have hstep3 : (Epadℤ.card : ℝ) / ((P : ℝ) * (W : ℝ)) ≤
              2 * ((Epadℤ.card : ℝ) / ((p ^ K : ℕ) : ℝ)) := by
            calc (Epadℤ.card : ℝ) / ((P : ℝ) * (W : ℝ))
                = (Epadℤ.card : ℝ) * ((1 : ℝ) / ((P : ℝ) * (W : ℝ))) := by ring
              _ ≤ (Epadℤ.card : ℝ) * (2 / ((p ^ K : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_left hinv hcard_nonneg
              _ = 2 * ((Epadℤ.card : ℝ) / ((p ^ K : ℕ) : ℝ)) := by ring
          have hstep4 : 2 * ((Epadℤ.card : ℝ) / ((p ^ K : ℕ) : ℝ)) ≤
              2 * (3000000 / ((p : ℝ) * (V.card : ℝ))) :=
            mul_le_mul_of_nonneg_left hpad' (by norm_num : (0 : ℝ) ≤ 2)
          linarith [hstep2, hstep3, hstep4]
        have hp_gt_3n64 : (3 * (n : ℝ)) / 64 < (p : ℝ) := by
          have hR : ((3 * n : ℕ) : ℝ) < ((64 * p : ℕ) : ℝ) := by exact_mod_cast h3n_lt_64p
          push_cast at hR
          linarith
        have htarget : 2 * (3000000 / ((p : ℝ) * (V.card : ℝ))) ≤
            200000000 / ((n : ℝ) * (V.card : ℝ)) := by
          have hLHS : 2 * (3000000 / ((p : ℝ) * (V.card : ℝ))) =
              6000000 / ((p : ℝ) * (V.card : ℝ)) := by ring
          rw [hLHS]
          rw [div_le_div_iff₀ (mul_pos hpRpos hLpos) hdenE]
          have hcoef : (6000000 : ℝ) * (n : ℝ) ≤ 200000000 * (p : ℝ) := by
            nlinarith [hp_gt_3n64]
          have := mul_le_mul_of_nonneg_right hcoef hLpos.le
          nlinarith [this]
        exact hEratio.trans htarget
  rw [houter]
  exact hmain

end

end PermAnticoncentration
