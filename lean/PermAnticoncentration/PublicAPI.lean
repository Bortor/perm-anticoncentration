module

public import PermAnticoncentration

/-!
# Public API for the permutation-sum anticoncentration papers

This module exposes the main publication-facing theorems of Paper A and Paper B
under clean, descriptive names.
-/

@[expose] public section

open Filter
open scoped Topology BigOperators

namespace PermAnticoncentration

noncomputable section

/-! ## Paper A: sharp permutation-sum anticoncentration -/

/-- The sharp constant in Hunter–Pohoata–Zhu Conjecture 3. -/
theorem sharp_constant_conjecture3 :
    Filter.Tendsto qNorm Filter.atTop
      (nhds (12 / Real.sqrt (2 * Real.pi))) := theorem_targetC_conjecture3

/-- Near-extremal configurations have large arithmetic structure (Paper A, Theorem 1.2). -/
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
  obtain ⟨C1, N0, hC1pos, hrank⟩ := rank1_from_dnptv_rnr δ0 hδ0_pos hδ0_lt
  let C : ℝ := max 1 (5 * C1)
  refine ⟨C, le_max_left _ _, max N0 100, ?_⟩
  intro n hn w v hw hv hx
  have hn100 : 100 ≤ n := le_trans (le_max_right _ _) hn
  have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨x, hx'⟩ := hx
  obtain ⟨g, L, Q, hg, hL, hLupper, hQ, hdense⟩ :=
    hrank n hnN0 w v x hw hv hx'
  obtain ⟨J, K, αW, αV, βW, βV, a, b, hαW, hαV, hJ, hK, hwaff, hvaff⟩ :=
    lemma_C1_double_embedding hn100 δ0 hδ0_pos hδ0_lt w v hw hv
      g hg L hL C1 hC1pos hLupper Q hQ hdense
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hC1le : 5 * C1 ≤ C := le_max_right _ _
  refine ⟨J, K, αW, αV, βW, βV, a, b, hJ, hK, hαW, hαV, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨haff, hnonneg, hle⟩ := hwaff j hj
    refine ⟨haff, hnonneg, ?_⟩
    apply Int.le_floor.mpr
    exact le_trans hle (mul_le_mul_of_nonneg_right hC1le hn_nonneg)
  · intro k hk
    obtain ⟨haff, hnonneg, hle⟩ := hvaff k hk
    refine ⟨haff, hnonneg, ?_⟩
    apply Int.le_floor.mpr
    exact le_trans hle (mul_le_mul_of_nonneg_right hC1le hn_nonneg)
  · intro j hj k hk hjk
    have h1 := (hwaff j hj).1
    have h2 := (hwaff k hk).1
    apply hw
    have h3 : αW * (w j - βW) = αW * (w k - βW) := by rw [h1, h2, hjk]
    have h4 : w j - βW = w k - βW := mul_left_cancel₀ (ne_of_gt hαW) h3
    linarith
  · intro j hj k hk hjk
    have h1 := (hvaff j hj).1
    have h2 := (hvaff k hk).1
    apply hv
    have h3 : αV * (v j - βV) = αV * (v k - βV) := by rw [h1, h2, hjk]
    have h4 : v j - βV = v k - βV := mul_left_cancel₀ (ne_of_gt hαV) h3
    linarith

/-- Self-bounded permutation MGF inequality (Roos / Paper A). -/
theorem perm_self_bounded_mgf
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
          (Fintype.card (Equiv.Perm (Fin N)) : ℝ)))) :=
  theorem_3_1_perm_self_bounded_mgf hN f hf_nonneg a c ha hc hjump w
    hw_nonneg hw_sum hw_jump lam hlam

/-- Weak Roos array bound with an explicit constant in `(0, 1/2]`. -/
theorem weak_roos_bound :
    ∃ c_R : ℝ, 0 < c_R ∧ c_R ≤ 1 / 2 ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ (a : Fin n → Fin n → ℝ) (θ : ℝ),
        ‖((Nat.factorial n : ℝ) : ℂ)⁻¹ *
          ∑ π : Equiv.Perm (Fin n),
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
              ((∑ i : Fin n, a i (π i) : ℝ) : ℂ))‖ ≤
          Real.exp (-(c_R / (n : ℝ) ^ 3) *
            ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (|θ * (a i k - a j k - a i l + a j l) -
                (round (θ * (a i k - a j k - a i l + a j l)) : ℝ)|) ^ 2) :=
  cor_roos_array_exists

/-- Inverse theorem for permutation sums with product error. -/
theorem dnptv_inverse_theorem :
    ∀ (ε : ℝ), 0 < ε → ε < 1 →
      ∃ (R : ℕ) (C1 : ℝ) (N1 : ℕ), 0 < C1 ∧
        ∀ (n : ℕ), N1 ≤ n →
          ∀ (w v : Fin n → ℝ) (x : ℝ),
            (n : ℝ) ^ (-(5 : ℝ) / 2) ≤ permAtomProb w v x →
            ∃ (r : ℕ) (Q : ProperSymGAP r),
              r ≤ R ∧
              (Q.toFinset.card : ℝ) ≤
                C1 * (permAtomProb w v x)⁻¹ * (n : ℝ) ^ (-(r : ℝ) / 2) ∧
              (1 - ε) * (n : ℝ) ^ 4 ≤ (quadCount w v Q.toFinset : ℝ) :=
  dnptv_inverse_prod_eps_proved

/-- Szemerédi–Trotter lower bound for the rank of a dense product set. -/
theorem gap_rank_lower_bound
    {r n : ℕ} (Q : ProperSymGAP r) (w v : Fin n → ℝ)
    (hw : Function.Injective w) (hv : Function.Injective v)
    {c : ℝ} (hc : 0 < c)
    (hdense : c * (n : ℝ) ^ 4 ≤ (quadCount w v Q.toFinset : ℝ))
    (hn_large : 2 * (4 * (2 : ℝ) ^ r + 1) / c ≤ (n : ℝ)) :
    (c ^ 3 / (512 * (4 : ℝ) ^ r)) * (n : ℝ) ^ 2 ≤
      (Q.toFinset.card : ℝ) :=
  gap_card_lower_bound_szemeredi_trotter Q w v hw hv hc hdense hn_large

/-- Rank-one double embedding into an arithmetic progression. -/
theorem rank_one_double_embedding
    {n : ℕ} (hn : 100 ≤ n)
    (δ0 : ℝ) (hδ0_pos : 0 < δ0) (hδ0_lt : δ0 < 1 / 100)
    (w v : Fin n → ℝ) (hw : Function.Injective w) (hv : Function.Injective v)
    (g : ℝ) (hg : g ≠ 0) (L : ℕ) (hL : 1 ≤ L) (C1 : ℝ) (hC1 : 0 < C1)
    (hL_upper : (L : ℝ) ≤ C1 * (n : ℝ) ^ 2)
    (Q : Finset ℝ)
    (hQ : ∀ y : ℝ, y ∈ Q ↔ ∃ m : ℤ, |m| ≤ (L : ℤ) ∧ y = (m : ℝ) * g)
    (hdense : (1 - (δ0 / 4) ^ 2) * (n : ℝ) ^ 4 ≤
      (quadCount w v Q : ℝ)) :
    ∃ (J K : Finset (Fin n)) (αW αV βW βV : ℝ) (wInt vInt : Fin n → ℤ),
      0 < αW ∧ 0 < αV ∧
      (1 - δ0) * (n : ℝ) ≤ (J.card : ℝ) ∧
      (1 - δ0) * (n : ℝ) ≤ (K.card : ℝ) ∧
      (∀ j ∈ J, αW * (w j - βW) = (wInt j : ℝ) ∧ 0 ≤ wInt j ∧
        (wInt j : ℝ) ≤ 5 * C1 * (n : ℝ)) ∧
      (∀ l ∈ K, αV * (v l - βV) = (vInt l : ℝ) ∧ 0 ≤ vInt l ∧
        (vInt l : ℝ) ≤ 5 * C1 * (n : ℝ)) :=
  lemma_C1_double_embedding hn δ0 hδ0_pos hδ0_lt w v hw hv g hg L hL C1
    hC1 hL_upper Q hQ hdense

/-- Prime congruence stripping for injective integer sequences. -/
theorem prime_congruence_stripping
    {n : ℕ} (hn : 100 ≤ n)
    (δ0 : ℝ) (hδ0_pos : 0 < δ0) (hδ0_lt : δ0 < 1 / 100)
    (C2 : ℝ) (hC2 : 1 ≤ C2)
    (J : Finset (Fin n)) (hJ : (1 - δ0) * (n : ℝ) ≤ (J.card : ℝ))
    (f : Fin n → ℤ) (hf_inj : Set.InjOn f J)
    (hf_range : ∀ j ∈ J, 0 ≤ f j ∧ (f j : ℝ) ≤ C2 * (n : ℝ)) :
    let R0 : ℕ := Nat.ceil (Real.logb 2 (2 * C2 + 2))
    let η0 : ℝ := δ0 / (10 * (max 1 R0 : ℝ))
    ∃ (Jcl : Finset (Fin n)) (fcl : Fin n → ℤ) (P : ℕ) (shift : ℤ),
      Jcl ⊆ J ∧
      0 < P ∧
      (1 - 2 * δ0) * (n : ℝ) ≤ (Jcl.card : ℝ) ∧
      (∀ j ∈ Jcl, f j = (P : ℤ) * fcl j + shift) ∧
      (∀ j ∈ Jcl, 0 ≤ fcl j ∧ (fcl j : ℝ) ≤ C2 * (n : ℝ)) ∧
      Set.InjOn fcl Jcl ∧
      PrimeNonConcentrated Jcl fcl η0 :=
  lemma_C2_prime_stripping hn δ0 hδ0_pos hδ0_lt C2 hC2 J hJ f hf_inj hf_range

/-- Hypergeometric conditioning core bound. -/
theorem hypergeometric_core_conditioning
    {n : ℕ} (hn : 100 ≤ n)
    (δ0 : ℝ) (hδ0_pos : 0 < δ0) (hδ0_lt : δ0 < 1 / 100)
    (C2 : ℝ) (hC2 : 1 ≤ C2)
    (η0 : ℝ) (hη0_pos : 0 < η0) (hη0_lt : η0 < 1)
    (Jcl Kcl : Finset (Fin n))
    (hJcl : (1 - 2 * δ0) * (n : ℝ) ≤ (Jcl.card : ℝ))
    (hKcl : (1 - 2 * δ0) * (n : ℝ) ≤ (Kcl.card : ℝ))
    (w v : Fin n → ℝ) (a b : Fin n → ℤ)
    (αW αV βW βV : ℝ) (hαW : αW ≠ 0) (hαV : αV ≠ 0)
    (hw_aff : ∀ j ∈ Jcl, αW * (w j - βW) = (a j : ℝ))
    (hv_aff : ∀ l ∈ Kcl, αV * (v l - βV) = (b l : ℝ))
    (ha_range : ∀ j ∈ Jcl, 0 ≤ a j ∧ (a j : ℝ) ≤ C2 * (n : ℝ))
    (hb_range : ∀ l ∈ Kcl, 0 ≤ b l ∧ (b l : ℝ) ≤ C2 * (n : ℝ))
    (ha_inj : Set.InjOn a Jcl) (hb_inj : Set.InjOn b Kcl)
    (ha_pnc : PrimeNonConcentrated Jcl a η0)
    (hb_pnc : PrimeNonConcentrated Kcl b η0)
    (M : ℝ) (hM_nonneg : 0 ≤ M)
    (hcore : ∀ (I I' : Finset (Fin n)),
      GoodCore δ0 η0 Jcl Kcl a b I I' →
      ∀ (x' : ℝ), coreIntAtomProb I I' a b x' ≤ M)
    (x : ℝ) :
    permAtomProb w v x ≤
      ((n : ℝ) + 1) * Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2) +
      2 * (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
        Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8) +
      M :=
  lemma_C3_hypergeometric_conditioning hn δ0 hδ0_pos hδ0_lt C2 hC2 η0
    hη0_pos hη0_lt Jcl Kcl hJcl hKcl w v a b αW αV βW βV hαW hαV hw_aff
    hv_aff ha_range hb_range ha_inj hb_inj ha_pnc hb_pnc M hM_nonneg hcore x

/-- Minor-arc exponential-sum energy lower bound. -/
theorem minor_arc_energy_bound
    (C3 η1 K : ℝ) (hC3 : 1 ≤ C3) (hη1_pos : 0 < η1) (hη1_lt : η1 < 1 / 2)
    (hK : 0 < K) :
    ∃ M0 : ℕ, ∀ (m : ℕ), M0 ≤ m →
      ∀ (a b : Fin m → ℤ),
        Function.Injective a → Function.Injective b →
        (∀ i, 0 ≤ a i ∧ (a i : ℝ) ≤ C3 * (m : ℝ)) →
        (∀ k, 0 ≤ b k ∧ (b k : ℝ) ≤ C3 * (m : ℝ)) →
        (∀ (p : ℕ), Nat.Prime p → ∀ (r : ℤ),
          ((Finset.univ.filter fun i => a i % (p : ℤ) = r).card : ℝ) ≤
            (1 - η1) * (m : ℝ)) →
        (∀ (p : ℕ), Nat.Prime p → ∀ (r : ℤ),
          ((Finset.univ.filter fun k => b k % (p : ℤ) = r).card : ℝ) ≤
            (1 - η1) * (m : ℝ)) →
        ∀ θ : ℝ, 1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2) ≤ |θ| → |θ| ≤ 1 / 2 →
          K * Real.log (m : ℝ) < roosPhi a b θ :=
  lemma_C4_minor_arc_gen C3 η1 K hC3 hη1_pos hη1_lt hK

/-- Uniform local central limit theorem for permutation sums. -/
theorem uniform_perm_local_clt
    (C3 : ℝ) (hC3 : 1 ≤ C3) (η1 : ℝ) (hη1_pos : 0 < η1) (hη1_lt : η1 < 1 / 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M0 : ℕ, 100 ≤ M0 ∧
      ∀ (m : ℕ), M0 ≤ m →
        ∀ (a b : Fin m → ℤ),
          Function.Injective a → Function.Injective b →
          (∀ i, 0 ≤ a i ∧ (a i : ℝ) ≤ C3 * (m : ℝ)) →
          (∀ k, 0 ≤ b k ∧ (b k : ℝ) ≤ C3 * (m : ℝ)) →
          (∀ (p : ℕ), Nat.Prime p → ∀ (r : ℤ),
            ((Finset.univ.filter fun i => a i % (p : ℤ) = r).card : ℝ) ≤
              (1 - η1) * (m : ℝ)) →
          (∀ (p : ℕ), Nat.Prime p → ∀ (r : ℤ),
            ((Finset.univ.filter fun k => b k % (p : ℤ) = r).card : ℝ) ≤
              (1 - η1) * (m : ℝ)) →
          ∀ x : ℤ,
            permIntAtomProb a b x ≤
              (12 / Real.sqrt (2 * Real.pi) + ε) * (m : ℝ) ^ (-(5 : ℝ) / 2) :=
  lemma_C4_full C3 hC3 η1 hη1_pos hη1_lt ε hε

/-! ## Paper B: log-free anticoncentration -/

/-- One-sided log-free multiset anticoncentration. -/
theorem log_free_one_sided_multiset :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n →
        ∀ (a : Fin n → ℝ), Function.Injective a →
        ∀ (w : Fin n → ℝ), 0 < multisetM w →
        ∀ (x : ℝ),
          permAtomProb w a x ≤ C / ((n : ℝ) * Real.sqrt (multisetM w)) :=
  theorem_zero_log_hpz12_all_real

/-- Sharp `n^{-5/2}` distinct-weight anticoncentration. -/
theorem sharp_distinct_anticoncentration :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (w v : Fin n → ℝ), Function.Injective w → Function.Injective v →
          ∀ x : ℝ, permAtomProb w v x ≤ C * (n : ℝ) ^ (-(5 : ℝ) / 2) :=
  theorem_targetB_sharp_n52

/-- Two-sided log-free multiset anticoncentration at polylogarithmic threshold. -/
theorem log_free_two_sided_multiset :
    ∃ (C_star C_abs : ℝ), 0 < C_star ∧ 0 < C_abs ∧
      ∀ (n : ℕ), 2 ≤ n →
        ∀ (a b : Fin n → ℝ),
          C_star * (n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 9 ≤
            multisetM a * multisetM b →
          ∀ (x : ℝ),
            permAtomProb a b x ≤
              C_abs * Real.sqrt (n : ℝ) / Real.sqrt (multisetM a * multisetM b) :=
  theorem_zero_log_hpz13_polylog_threshold_real

/-- Two-sided log-free multiset anticoncentration at power threshold `n^{3+ε}`. -/
theorem log_free_two_sided_power_threshold :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ a b : Fin n → ℝ,
        (n : ℝ) ^ (3 + ε) ≤ multisetM a * multisetM b →
        ∀ x : ℝ,
          permAtomProb a b x ≤
            C2 * Real.sqrt (n : ℝ) / Real.sqrt (multisetM a * multisetM b) := by
  obtain ⟨C_star, C_abs, hCstar, hCabs, hthm⟩ :=
    theorem_zero_log_hpz13_polylog_threshold_real
  refine ⟨C_abs, hCabs, ?_⟩
  intro ε hε
  have hlittle : (fun t : ℝ => Real.log t ^ (9 : ℝ)) =o[atTop]
      fun t : ℝ => t ^ ε :=
    isLittleO_log_rpow_rpow_atTop 9 hε
  have hev_rpow : ∀ᶠ t : ℝ in atTop,
      C_star * (Real.log t ^ (9 : ℝ)) ≤ t ^ ε := by
    have hbound := hlittle.def (show 0 < (1 / C_star) by positivity)
    filter_upwards [hbound, eventually_ge_atTop (2 : ℝ)] with t ht ht2
    have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    have hpow_nonneg : 0 ≤ Real.log t ^ (9 : ℝ) := Real.rpow_nonneg hlog_nonneg _
    have htpos : 0 < t := by linarith
    have hnorm : ‖Real.log t ^ (9 : ℝ)‖ = Real.log t ^ (9 : ℝ) :=
      Real.norm_of_nonneg hpow_nonneg
    have hnorm2 : ‖t ^ ε‖ = t ^ ε := Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _)
    rw [hnorm, hnorm2] at ht
    calc C_star * Real.log t ^ (9 : ℝ)
        ≤ C_star * ((1 / C_star) * t ^ ε) :=
          mul_le_mul_of_nonneg_left ht (le_of_lt hCstar)
      _ = t ^ ε := by field_simp [ne_of_gt hCstar]
  have hev_nat : ∀ᶠ n : ℕ in atTop,
      C_star * (Real.log (n : ℝ)) ^ 9 ≤ (n : ℝ) ^ ε := by
    have h := tendsto_natCast_atTop_atTop.eventually hev_rpow
    filter_upwards [h] with n hn
    simpa [Real.rpow_natCast] using hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_nat
  refine ⟨max N 2, ?_⟩
  intro n hn a b hM x
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : C_star * (Real.log (n : ℝ)) ^ 9 ≤ (n : ℝ) ^ ε := hN n hnN
  have hn3_nonneg : 0 ≤ (n : ℝ) ^ 3 := by positivity
  have hcond : C_star * (n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 9 ≤
      multisetM a * multisetM b := by
    have h1 : C_star * (Real.log (n : ℝ)) ^ 9 * (n : ℝ) ^ 3 ≤
        (n : ℝ) ^ ε * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hlog hn3_nonneg
    calc C_star * (n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 9
        = (C_star * (Real.log (n : ℝ)) ^ 9) * (n : ℝ) ^ 3 := by ring
      _ ≤ (n : ℝ) ^ ε * (n : ℝ) ^ 3 := h1
      _ = (n : ℝ) ^ (3 + ε) := by
          have hEq : (n : ℝ) ^ (3 + ε) = (n : ℝ) ^ 3 * (n : ℝ) ^ ε := by
            rw [show (3 + ε : ℝ) = ((3 : ℕ) : ℝ) + ε by norm_num]
            rw [Real.rpow_add hnR, Real.rpow_natCast]
          rw [hEq]
          ring
      _ ≤ multisetM a * multisetM b := hM
  exact hthm n hn2 a b hcond x

/-- Log-free i.i.d. distinct-weight anticoncentration. -/
theorem log_free_iid_distinct_weights :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n ℓ : ℕ), 2 ≤ n → 1 ≤ ℓ →
        ∀ (a : Fin n → ℝ), Function.Injective a →
        ∀ (v : Fin ℓ → ℝ), Function.Injective v → (∀ j, v j ≠ 0) →
        ∀ (x : ℝ),
          iidAtomProb a v x ≤ C / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) :=
  theorem_zero_log_conjectureA1_real

/-- Splitting prime homomorphism avoiding a finite set of nonzero elements. -/
theorem splitting_prime_homomorphism (S Δ : Finset ℝ)
    (hΔ_sub : ∀ δ ∈ Δ, δ ∈ Subring.closure (S : Set ℝ))
    (hΔ_ne : ∀ δ ∈ Δ, δ ≠ 0) (P₀ : ℕ) :
    ∃ (p : ℕ), p.Prime ∧ P₀ ≤ p ∧ p ≠ 2 ∧
      ∃ φ : Subring.closure (S : Set ℝ) →+* ZMod p,
        ∀ δ (hδ : δ ∈ Δ), φ ⟨δ, hΔ_sub δ hδ⟩ ≠ 0 :=
  exists_splitting_prime_ringHom S Δ hΔ_sub hΔ_ne P₀

/-- Rudnev-type level-set incidence bound over prime fields. -/
theorem rudnev_level_set_incidence
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (V E H G' : Finset (ZMod p))
    (hV0 : (0 : ZMod p) ∉ V) (hE0 : (0 : ZMod p) ∉ E)
    (hVpos : 0 < V.card) (hHpos : 0 < H.card)
    (hHG : H ⊆ G')
    (hsum : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 + h2 ∈ G')
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hI : α * (V.card : ℝ) * (E.card : ℝ) ≤
        (((V ×ˢ E).filter (fun ve => ve.1 * ve.2 ∈ H)).card : ℝ))
    (hG : (G'.card : ℝ) < c_2 α * (p : ℝ)) :
    (E.card : ℝ) ≤ (2 * rudnevCR' / (α ^ 5 * (V.card : ℝ))) *
      (((G'.card : ℝ) ^ 2) / (H.card : ℝ)) :=
  lemma1_shift_rudnev_fp hp2 V E H G' hV0 hE0 hVpos hHpos hHG hsum
    α hα0 hα1 hI hG

/-- Sharp level-set measure bound over prime fields. -/
theorem level_set_measure_bound {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n)
    (A : Fin n → ZMod p) (hA : Function.Injective A)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / Real.sqrt 2) :
    (((ballFp A r).card : ℕ) : ℝ) ≤
      4 * Real.sqrt 2 * r * (p : ℝ) / (n : ℝ) + 1 :=
  lemma2_sharp_cd_fp hn A hA r hr0 hr1

/-- Existence of a common good scale for the prime-field argument. -/
theorem common_good_scale :
    ∃ (N₀ L₀ : ℕ) (Ω_abs : ℝ),
      3 ≤ N₀ ∧ 10 ^ 6 ≤ L₀ ∧ 0 < Ω_abs ∧
      ∀ (n : ℕ), N₀ < n → ∀ (ℓ : ℕ), L₀ ≤ ℓ →
        ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → commonPmin n ℓ ≤ p →
        ∀ (A : Fin n → ZMod p), Function.Injective A →
          ∃ r_star : ℝ,
            1 / (2 * Real.sqrt 2 * Real.log (ℓ : ℝ)) < r_star ∧
            r_star ≤ 1 / (2 * Real.sqrt 2) ∧
            ∀ V : Finset (ZMod p), (0 : ZMod p) ∉ V → V.card = ℓ →
              (((hitSetFp V (2 / 3) (ballFp A r_star)).erase 0).card : ℝ) /
                  (p : ℝ) ≤
                Ω_abs * r_star / ((n : ℝ) * (ℓ : ℝ)) :=
  common_good_scale_fp

/-- Weighted Kesten-type bound for i.i.d. sums. -/
theorem weighted_kesten_bound {k : ℕ} (hk : 1 ≤ k) (q : ℝ)
    (hq0 : 0 < q) (hq : q ≤ 1 / 2) (Y : Fin k → FinDist)
    (hY : ∀ j, (Y j).Q ≤ q) :
    (FinDist.sumDist Y).Q ≤
      2 * (1 + 3 * Real.sqrt (3 / 2)) * q / Real.sqrt (k : ℝ) :=
  theorem_target1_iid_kesten_zero_axiom hk q hq0 hq Y hY

/-- Discrete Rényi superadditivity. -/
theorem discrete_renyi_superadditivity {m : ℕ} (hm : 1 ≤ m)
    (Y : Fin m → FinDist) (hY : ∀ r, (Y r).Q ≤ 1 / 2) :
    (FinDist.sumDist Y).Q ≤
      (2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2))) /
        Real.sqrt (∑ r : Fin m, ((Y r).Q) ^ (-2 : ℤ)) :=
  theorem_target1_discrete_renyi_epi hm Y hY

/-- Dyadic block decomposition bound for multiset weights. -/
theorem dyadic_block_decomposition {n : ℕ} (w : Fin n → ℝ)
    (hM : 0 < multisetM w) :
    (3 / 8 : ℝ) * multisetM w <
      ∑ d ∈ dyadicD w, (dyadicM w d : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3) :=
  dyadic_weight_bound w hM

end

end PermAnticoncentration
