module

public import Mathlib

@[expose] public section

open scoped BigOperators
open scoped Classical

namespace PermAnticoncentration

noncomputable section

/-- General weighted subset-sum identity:
`∑_{S ⊆ U} a^{|S|} b^{|U|-|S|} = (a + b)^{|U|}`. -/
private lemma sum_powerset_weight {α : Type*} [DecidableEq α]
    (U : Finset α) (a b : ℝ) :
    ∑ S ∈ U.powerset, a ^ S.card * b ^ (U.card - S.card) = (a + b) ^ U.card := by
  classical
  rw [Finset.sum_powerset_apply_card (fun m : ℕ => a ^ m * b ^ (U.card - m)) (x := U)]
  rw [add_pow]
  refine Finset.sum_congr rfl ?_
  intro m _
  simp only [nsmul_eq_mul]
  ring

/-- Bernoulli normalization over the powerset of `U`. -/
private lemma sum_powerset_bernW {α : Type*} [DecidableEq α]
    (U : Finset α) (p : ℝ) :
    ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) = 1 := by
  rw [sum_powerset_weight]
  have h : p + (1 - p) = 1 := by ring
  rw [h, one_pow]

/-- Binomial sum of the Bernoulli weights at a fixed total size `N`. -/
private lemma sum_choose_bern_eq_one (N : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (N + 1),
      (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) = 1 := by
  calc
    ∑ j ∈ Finset.range (N + 1),
        (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j)
        = ∑ j ∈ Finset.range (N + 1),
            p ^ j * (1 - p) ^ (N - j) * (Nat.choose N j : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
    _ = (p + (1 - p)) ^ N := (add_pow p (1 - p) N).symm
    _ = 1 := by
          have h : p + (1 - p) = 1 := by ring
          rw [h, one_pow]

/-- The binomial Bernoulli weight is maximized at `j = k` when `p = k/N`. -/
private lemma bern_choose_le_peak {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    ∀ j ∈ Finset.range (N + 1),
      (Nat.choose N j : ℝ) * ((k : ℝ) / (N : ℝ)) ^ j *
          (1 - (k : ℝ) / (N : ℝ)) ^ (N - j) ≤
      (Nat.choose N k : ℝ) * ((k : ℝ) / (N : ℝ)) ^ k *
          (1 - (k : ℝ) / (N : ℝ)) ^ (N - k) := by
  classical
  let p : ℝ := (k : ℝ) / (N : ℝ)
  let P : ℕ → ℝ := fun j =>
    (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j)
  have hN0 : 0 < N := lt_trans hk0 hkN
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hk0r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hkNr : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hkN
  have hp0 : 0 < p := by
    dsimp [p]
    exact div_pos hk0r hNr
  have hp1 : p < 1 := by
    dsimp [p]
    exact (div_lt_one hNr).mpr hkNr
  have hq0 : 0 < 1 - p := by linarith
  have hq_eq : 1 - p = ((N - k : ℕ) : ℝ) / (N : ℝ) := by
    dsimp [p]
    rw [Nat.cast_sub hkN.le]
    field_simp [hNr.ne']
  have hchooseR : ∀ j : ℕ, j < N →
      (Nat.choose N (j + 1) : ℝ) * ((j : ℝ) + 1) =
        (Nat.choose N j : ℝ) * ((N : ℝ) - (j : ℝ)) := by
    intro j hjN
    have hnat := Nat.choose_succ_right_eq N j
    have hcast : ((Nat.choose N (j + 1) * (j + 1) : ℕ) : ℝ) =
        ((Nat.choose N j * (N - j) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (le_of_lt hjN)] using hcast
  have hup : ∀ j : ℕ, j < k → P j ≤ P (j + 1) := by
    intro j hjk
    have hjN : j < N := lt_trans hjk hkN
    have hjk_le : j + 1 ≤ k := Nat.succ_le_of_lt hjk
    have hNatIneq : (j + 1) * (N - k) ≤ k * (N - j) := by
      have h1 : (j + 1) * (N - k) ≤ k * (N - k) :=
        Nat.mul_le_mul_right (N - k) hjk_le
      have h2 : k * (N - k) ≤ k * (N - j) :=
        Nat.mul_le_mul_left k (by omega)
      exact le_trans h1 h2
    have hreal : ((j : ℝ) + 1) * ((N - k : ℕ) : ℝ) ≤
        (k : ℝ) * ((N : ℝ) - (j : ℝ)) := by
      have hcast : (((j + 1) * (N - k) : ℕ) : ℝ) ≤
          ((k * (N - j) : ℕ) : ℝ) := by
        exact_mod_cast hNatIneq
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (le_of_lt hjN), Nat.cast_sub hkN.le] using hcast
    have hchoose_ineq : (Nat.choose N j : ℝ) * (1 - p) ≤
        (Nat.choose N (j + 1) : ℝ) * p := by
      have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hnum : 0 ≤ (Nat.choose N (j + 1) : ℝ) * (k : ℝ) -
          (Nat.choose N j : ℝ) * ((N - k : ℕ) : ℝ) := by
        refine nonneg_of_mul_nonneg_left ?_ hjpos
        have hchoose := hchooseR j hjN
        calc
          (0 : ℝ) ≤ (Nat.choose N j : ℝ) *
                ((k : ℝ) * ((N : ℝ) - (j : ℝ)) -
                  ((j : ℝ) + 1) * ((N - k : ℕ) : ℝ)) :=
                mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hreal)
          _ = (Nat.choose N j : ℝ) * ((N : ℝ) - (j : ℝ)) * (k : ℝ) -
                  (Nat.choose N j : ℝ) * ((j : ℝ) + 1) *
                    ((N - k : ℕ) : ℝ) := by ring
          _ = (Nat.choose N (j + 1) : ℝ) * ((j : ℝ) + 1) * (k : ℝ) -
                  (Nat.choose N j : ℝ) * ((j : ℝ) + 1) *
                    ((N - k : ℕ) : ℝ) := by rw [← hchoose]
          _ = ((Nat.choose N (j + 1) : ℝ) * (k : ℝ) -
                  (Nat.choose N j : ℝ) * ((N - k : ℕ) : ℝ)) * ((j : ℝ) + 1) := by ring
      rw [show 1 - p = ((N - k : ℕ) : ℝ) / (N : ℝ) from hq_eq]
      rw [show p = (k : ℝ) / (N : ℝ) from rfl]
      have hdiff :
          (Nat.choose N (j + 1) : ℝ) * ((k : ℝ) / (N : ℝ)) -
              (Nat.choose N j : ℝ) * (((N - k : ℕ) : ℝ) / (N : ℝ)) =
            ((Nat.choose N (j + 1) : ℝ) * (k : ℝ) -
                (Nat.choose N j : ℝ) * ((N - k : ℕ) : ℝ)) / (N : ℝ) := by
        field_simp [hNr.ne']
      have hnonneg : 0 ≤ (Nat.choose N (j + 1) : ℝ) * ((k : ℝ) / (N : ℝ)) -
          (Nat.choose N j : ℝ) * (((N - k : ℕ) : ℝ) / (N : ℝ)) := by
        rw [hdiff]
        exact div_nonneg hnum hNr.le
      linarith
    have hfactor_nonneg : 0 ≤ p ^ j * (1 - p) ^ (N - j - 1) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_right hchoose_ineq hfactor_nonneg
    have hsub : N - j = (N - j - 1) + 1 := by omega
    have hsub' : N - (j + 1) = N - j - 1 := by omega
    have hpowq : (1 - p) ^ (N - j) = (1 - p) ^ (N - j - 1) * (1 - p) := by
      conv_lhs => rw [hsub]
      rw [pow_succ]
    calc
      P j = (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) := rfl
      _ = ((Nat.choose N j : ℝ) * (1 - p)) *
            (p ^ j * (1 - p) ^ (N - j - 1)) := by
            rw [hpowq]
            ring
      _ ≤ ((Nat.choose N (j + 1) : ℝ) * p) *
            (p ^ j * (1 - p) ^ (N - j - 1)) := hmul
      _ = (Nat.choose N (j + 1) : ℝ) * p ^ (j + 1) *
            (1 - p) ^ (N - (j + 1)) := by
            rw [hsub', pow_succ p j]
            ring
  have hdown : ∀ j : ℕ, k ≤ j → j < N → P (j + 1) ≤ P j := by
    intro j hkj hjN
    have hNatIneq : k * (N - j) ≤ (j + 1) * (N - k) := by
      have h1 : k * (N - j) ≤ (j + 1) * (N - j) :=
        Nat.mul_le_mul_right (N - j) (by omega)
      have h2 : (j + 1) * (N - j) ≤ (j + 1) * (N - k) :=
        Nat.mul_le_mul_left (j + 1) (by omega)
      exact le_trans h1 h2
    have hreal : (k : ℝ) * ((N : ℝ) - (j : ℝ)) ≤
        ((j : ℝ) + 1) * ((N - k : ℕ) : ℝ) := by
      have hcast : ((k * (N - j) : ℕ) : ℝ) ≤
          (((j + 1) * (N - k) : ℕ) : ℝ) := by
        exact_mod_cast hNatIneq
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (le_of_lt hjN), Nat.cast_sub hkN.le] using hcast
    have hchoose_ineq : (Nat.choose N (j + 1) : ℝ) * p ≤
        (Nat.choose N j : ℝ) * (1 - p) := by
      have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hnum : 0 ≤ (Nat.choose N j : ℝ) * ((N - k : ℕ) : ℝ) -
          (Nat.choose N (j + 1) : ℝ) * (k : ℝ) := by
        refine nonneg_of_mul_nonneg_left ?_ hjpos
        have hchoose := hchooseR j hjN
        calc
          (0 : ℝ) ≤ (Nat.choose N j : ℝ) *
                (((j : ℝ) + 1) * ((N - k : ℕ) : ℝ) -
                  (k : ℝ) * ((N : ℝ) - (j : ℝ))) :=
                mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hreal)
          _ = (Nat.choose N j : ℝ) * ((j : ℝ) + 1) *
                    ((N - k : ℕ) : ℝ) -
                  (Nat.choose N j : ℝ) * ((N : ℝ) - (j : ℝ)) * (k : ℝ) := by ring
          _ = (Nat.choose N j : ℝ) * ((j : ℝ) + 1) *
                    ((N - k : ℕ) : ℝ) -
                  (Nat.choose N (j + 1) : ℝ) * ((j : ℝ) + 1) * (k : ℝ) := by
                rw [← hchoose]
          _ = ((Nat.choose N j : ℝ) * ((N - k : ℕ) : ℝ) -
                  (Nat.choose N (j + 1) : ℝ) * (k : ℝ)) * ((j : ℝ) + 1) := by ring
      rw [show 1 - p = ((N - k : ℕ) : ℝ) / (N : ℝ) from hq_eq]
      rw [show p = (k : ℝ) / (N : ℝ) from rfl]
      have hdiff :
          (Nat.choose N j : ℝ) * (((N - k : ℕ) : ℝ) / (N : ℝ)) -
              (Nat.choose N (j + 1) : ℝ) * ((k : ℝ) / (N : ℝ)) =
            ((Nat.choose N j : ℝ) * ((N - k : ℕ) : ℝ) -
                (Nat.choose N (j + 1) : ℝ) * (k : ℝ)) / (N : ℝ) := by
        field_simp [hNr.ne']
      have hnonneg : 0 ≤ (Nat.choose N j : ℝ) * (((N - k : ℕ) : ℝ) / (N : ℝ)) -
          (Nat.choose N (j + 1) : ℝ) * ((k : ℝ) / (N : ℝ)) := by
        rw [hdiff]
        exact div_nonneg hnum hNr.le
      linarith
    have hfactor_nonneg : 0 ≤ p ^ j * (1 - p) ^ (N - j - 1) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_right hchoose_ineq hfactor_nonneg
    have hsub : N - j = (N - j - 1) + 1 := by omega
    have hsub' : N - (j + 1) = N - j - 1 := by omega
    have hpowq : (1 - p) ^ (N - j) = (1 - p) ^ (N - j - 1) * (1 - p) := by
      conv_lhs => rw [hsub]
      rw [pow_succ]
    calc
      P (j + 1) = (Nat.choose N (j + 1) : ℝ) * p ^ (j + 1) *
            (1 - p) ^ (N - (j + 1)) := rfl
      _ = ((Nat.choose N (j + 1) : ℝ) * p) *
            (p ^ j * (1 - p) ^ (N - j - 1)) := by
            rw [hsub', pow_succ p j]
            ring
      _ ≤ ((Nat.choose N j : ℝ) * (1 - p)) *
            (p ^ j * (1 - p) ^ (N - j - 1)) := hmul
      _ = (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) := by
            rw [hpowq]
            ring
  have hpeak_le : ∀ j : ℕ, j ≤ k → P j ≤ P k := by
    have haux : ∀ d j : ℕ, j + d = k → P j ≤ P k := by
      intro d
      induction d with
      | zero =>
          intro j hj
          have hjk : j = k := by omega
          subst hjk
          exact le_rfl
      | succ d ih =>
          intro j hj
          have hjk : j < k := by omega
          have hnext : j + 1 + d = k := by omega
          exact le_trans (hup j hjk) (ih (j + 1) hnext)
    intro j hjk
    exact haux (k - j) j (by omega)
  have hpeak_ge : ∀ j : ℕ, k ≤ j → j ≤ N → P j ≤ P k := by
    intro j hkj
    induction j, hkj using Nat.le_induction with
    | base =>
        intro _
        exact le_rfl
    | succ j hkj ih =>
        intro hjN
        have hjN' : j ≤ N := le_of_lt (Nat.lt_of_succ_le hjN)
        have hjltN : j < N := Nat.lt_of_succ_le hjN
        exact le_trans (hdown j hkj hjltN) (ih hjN')
  intro j hj
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases le_total j k with hjk | hkj
  · exact hpeak_le j hjk
  · exact hpeak_ge j hkj hjN

/-- Elementary one-dimensional Chernoff log inequality. -/
private lemma log_chernoff_scalar {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    -(1 - δ) * Real.log (1 - δ) - δ ≤ -(δ ^ 2) / 2 := by
  let f : ℝ → ℝ := fun x => ((1 - x) * Real.log (1 - x) + x) - x ^ 2 / 2
  have hf0 : f 0 = 0 := by simp [f]
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) δ) := by
    have hlin : ContinuousOn (fun x : ℝ => 1 - x) (Set.Icc (0 : ℝ) δ) := by fun_prop
    have hlog : ContinuousOn (fun x : ℝ => Real.log (1 - x)) (Set.Icc (0 : ℝ) δ) := by
      refine hlin.log ?_
      intro x hx
      have hxle : x ≤ δ := hx.2
      linarith
    have hpoly : ContinuousOn (fun x : ℝ => x - x ^ 2 / 2) (Set.Icc (0 : ℝ) δ) := by
      fun_prop
    have hsum : ContinuousOn (fun x : ℝ => (1 - x) * Real.log (1 - x) + (x - x ^ 2 / 2))
        (Set.Icc (0 : ℝ) δ) := hlin.mul hlog |>.add hpoly
    have hfun : (fun x : ℝ => (1 - x) * Real.log (1 - x) + (x - x ^ 2 / 2)) = f := by
      ext x
      simp [f]
      ring
    rw [← hfun]
    exact hsum
  have hderiv : ∀ x ∈ interior (Set.Icc (0 : ℝ) δ),
      HasDerivWithinAt f (-Real.log (1 - x) - x)
        (interior (Set.Icc (0 : ℝ) δ)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hxlt : x < 1 := by linarith [hx.2]
    have h1pos : 0 < 1 - x := by linarith
    have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x :=
      hlin.log (ne_of_gt h1pos)
    have hprod := hlin.mul hlog
    have hder_eq : (-1) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x)) =
        -Real.log (1 - x) - 1 := by
      field_simp [ne_of_gt h1pos]
      ring
    have hprod' : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y))
        (-Real.log (1 - x) - 1) x := by
      exact hprod.congr_deriv hder_eq
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      have hsq0 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        have h := hasDerivAt_pow (𝕜 := ℝ) 2 x
        exact h.congr_deriv (by norm_num)
      have h := hsq0.div_const 2
      exact h.congr_deriv (by ring)
    have htotal := (hprod'.add (hasDerivAt_id x)).sub hsq
    have hderiv_eq : (-Real.log (1 - x) - 1 + 1) - x =
        -Real.log (1 - x) - x := by ring
    have hfun_eq : ((fun y : ℝ => (1 - y) * Real.log (1 - y)) + id -
        fun y : ℝ => y ^ 2 / 2) = f := by
      ext y
      simp [f, Pi.add_apply, Pi.sub_apply]
    have htotal' : HasDerivAt f (-Real.log (1 - x) - x) x := by
      rw [← hfun_eq]
      exact htotal.congr_deriv hderiv_eq
    exact htotal'.hasDerivWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Icc (0 : ℝ) δ),
      0 ≤ -Real.log (1 - x) - x := by
    intro x hx
    rw [interior_Icc] at hx
    have hxlt : x < 1 := by linarith [hx.2]
    have hle := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)
    linarith
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) δ) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) δ) hcont hderiv hnonneg
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) δ := ⟨le_rfl, hδ0.le⟩
  have hδmem : δ ∈ Set.Icc (0 : ℝ) δ := ⟨hδ0.le, le_rfl⟩
  have hfδ : 0 ≤ f δ := by
    have h := hmono h0mem hδmem hδ0.le
    simpa [hf0] using h
  dsimp [f] at hfδ
  linarith

/-- Proved from scratch (zero external axioms):
    Hypergeometric lower-tail Chernoff bound (HPZ `arXiv:2601.06019`, `prop:fixsumchernoff`). -/
theorem hpz_fixsum_chernoff_proved :
    ∀ {N : ℕ} (T : Finset (Fin N)) (k : ℕ) (δ : ℝ),
      0 < k → k < N → 0 < T.card → 0 < δ → δ < 1 →
      ((((Finset.univ : Finset (Fin N)).powersetCard k).filter fun S =>
        ((S ∩ T).card : ℝ) ≤ (1 - δ) * ((k : ℝ) / (N : ℝ)) * (T.card : ℝ)).card : ℝ) /
        ((Nat.choose N k : ℕ) : ℝ) ≤
        ((N : ℝ) + 1) * Real.exp (-(δ ^ 2 * ((k : ℝ) / (N : ℝ)) * (T.card : ℝ)) / 2) := by
  classical
  intro N T k δ hk0 hkN hTpos hδ0 hδ1
  let p : ℝ := (k : ℝ) / (N : ℝ)
  let q : ℝ := 1 - p
  let P : ℕ → ℝ := fun j => (Nat.choose N j : ℝ) * p ^ j * q ^ (N - j)
  let A : Finset (Finset (Fin N)) :=
    ((Finset.univ : Finset (Fin N)).powersetCard k).filter fun S =>
      ((S ∩ T).card : ℝ) ≤ (1 - δ) * p * (T.card : ℝ)
  let C : Finset (Fin N) := Tᶜ
  let E : Finset (Finset (Fin N)) :=
    (Finset.univ : Finset (Fin N)).powerset.filter fun S =>
      ((S ∩ T).card : ℝ) ≤ (1 - δ) * p * (T.card : ℝ)
  let TV : Finset (Finset (Fin N)) :=
    T.powerset.filter fun V =>
      (V.card : ℝ) ≤ (1 - δ) * p * (T.card : ℝ)
  let Rprod : Finset (Finset (Fin N) × Finset (Fin N)) := TV ×ˢ C.powerset
  change (A.card : ℝ) / ((Nat.choose N k : ℕ) : ℝ) ≤
    ((N : ℝ) + 1) * Real.exp (-(δ ^ 2 * p * (T.card : ℝ)) / 2)
  have hN0 : 0 < N := lt_trans hk0 hkN
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hk0r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hkNr : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hkN
  have hp0 : 0 < p := by
    dsimp [p]
    exact div_pos hk0r hNr
  have hp1 : p < 1 := by
    dsimp [p]
    exact (div_lt_one hNr).mpr hkNr
  have hq0 : 0 < q := by
    dsimp [q]
    linarith
  have hCpos : 0 < (Nat.choose N k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hkN.le)
  have hpw_pos : 0 < p ^ k * q ^ (N - k) :=
    mul_pos (pow_pos hp0 k) (pow_pos hq0 (N - k))
  have hPk_pos : 0 < P k := by
    dsimp [P]
    exact mul_pos (mul_pos hCpos (pow_pos hp0 k)) (pow_pos hq0 (N - k))
  have hPk_eq : P k = (Nat.choose N k : ℝ) * (p ^ k * q ^ (N - k)) := by
    dsimp [P]
    ring
  -- Binomial peak and normalization.
  have hsumP : ∑ j ∈ Finset.range (N + 1), P j = 1 := by
    dsimp [P]
    have h := sum_choose_bern_eq_one N p
    simpa [q] using h
  have hpeak : ∀ j ∈ Finset.range (N + 1), P j ≤ P k := by
    intro j hj
    have h := bern_choose_le_peak hk0 hkN j hj
    simpa [P, p, q] using h
  have hPk_bound : (1 : ℝ) ≤ ((N : ℝ) + 1) * P k := by
    calc
      (1 : ℝ) = ∑ j ∈ Finset.range (N + 1), P j := hsumP.symm
      _ ≤ ∑ j ∈ Finset.range (N + 1), P k :=
            Finset.sum_le_sum fun j hj => hpeak j hj
      _ = ((N : ℝ) + 1) * P k := by
            simp [Finset.sum_const, nsmul_eq_mul]
  -- Step 3: fixed-size conditioning.
  have hAterm : ∀ S ∈ A, p ^ S.card * q ^ (N - S.card) =
      p ^ k * q ^ (N - k) := by
    intro S hS
    have hS' := Finset.mem_filter.mp hS
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS'.1).2
    rw [hcard]
  have hStep3 :
      (A.card : ℝ) * (p ^ k * q ^ (N - k)) ≤
        ∑ S ∈ E, p ^ S.card * q ^ (N - S.card) := by
    have hA_sum_eq :
        ∑ S ∈ A, p ^ S.card * q ^ (N - S.card) =
          (A.card : ℝ) * (p ^ k * q ^ (N - k)) := by
      rw [Finset.sum_congr rfl hAterm]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hAsub : A ⊆ E := by
      intro S hS
      have hS' := Finset.mem_filter.mp hS
      have hSpow := Finset.mem_powersetCard.mp hS'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSpow.1, hS'.2⟩
    have hle :
        ∑ S ∈ A, p ^ S.card * q ^ (N - S.card) ≤
          ∑ S ∈ E, p ^ S.card * q ^ (N - S.card) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hAsub ?_
      intro S _ _
      exact mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg hq0.le _)
    calc
      (A.card : ℝ) * (p ^ k * q ^ (N - k))
          = ∑ S ∈ A, p ^ S.card * q ^ (N - S.card) := hA_sum_eq.symm
      _ ≤ ∑ S ∈ E, p ^ S.card * q ^ (N - S.card) := hle
  -- Step 4: marginalize out `Tᶜ`.
  have hStep4_eq :
      ∑ S ∈ E, p ^ S.card * q ^ (N - S.card) =
        ∑ V ∈ TV, p ^ V.card * q ^ (T.card - V.card) := by
    have hsum_nbij :
        ∑ S ∈ E, p ^ S.card * q ^ (N - S.card) =
          ∑ pair ∈ Rprod,
            (p ^ pair.1.card * q ^ (T.card - pair.1.card)) *
              (p ^ pair.2.card * q ^ (C.card - pair.2.card)) := by
      refine Finset.sum_nbij'
        (fun S : Finset (Fin N) => (S ∩ T, S \ T))
        (fun pair : Finset (Fin N) × Finset (Fin N) => pair.1 ∪ pair.2)
        ?_ ?_ ?_ ?_ ?_
      · intro S hS
        have hSf := Finset.mem_filter.mp hS
        have hSpred : ((S ∩ T).card : ℝ) ≤ (1 - δ) * p * (T.card : ℝ) := hSf.2
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hSpred⟩
        · refine Finset.mem_powerset.mpr ?_
          intro x hx
          rw [Finset.mem_sdiff] at hx
          simp [C, hx.2]
      · intro pair hp
        rcases Finset.mem_product.mp hp with ⟨hV, hW⟩
        have hVf := Finset.mem_filter.mp hV
        have hVT : pair.1 ⊆ T := Finset.mem_powerset.mp hVf.1
        have hVpred : (pair.1.card : ℝ) ≤ (1 - δ) * p * (T.card : ℝ) := hVf.2
        have hWsub : pair.2 ⊆ Tᶜ := by
          simpa [C] using Finset.mem_powerset.mp hW
        have hinter : (pair.1 ∪ pair.2) ∩ T = pair.1 := by
          ext x
          constructor
          · intro hx
            rcases Finset.mem_inter.mp hx with ⟨hxU, hxT⟩
            rcases Finset.mem_union.mp hxU with hxV | hxW
            · exact hxV
            · exact absurd hxT (Finset.mem_compl.mp (hWsub hxW))
          · intro hxV
            exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hxV, hVT hxV⟩
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        simpa [hinter] using hVpred
      · intro S _
        simpa [Finset.union_comm] using Finset.sdiff_union_inter S T
      · rintro ⟨V, W⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hV, hW⟩
        have hVf := Finset.mem_filter.mp hV
        have hVT : V ⊆ T := Finset.mem_powerset.mp hVf.1
        have hWsub : W ⊆ Tᶜ := by
          simpa [C] using Finset.mem_powerset.mp hW
        have hinter : (V ∪ W) ∩ T = V := by
          ext x
          constructor
          · intro hx
            rcases Finset.mem_inter.mp hx with ⟨hxU, hxT⟩
            rcases Finset.mem_union.mp hxU with hxV | hxW
            · exact hxV
            · exact absurd hxT (Finset.mem_compl.mp (hWsub hxW))
          · intro hxV
            exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hxV, hVT hxV⟩
        have hsdiff : (V ∪ W) \ T = W := by
          ext x
          constructor
          · intro hx
            rw [Finset.mem_sdiff] at hx
            rcases Finset.mem_union.mp hx.1 with hxV | hxW
            · exact absurd (hVT hxV) hx.2
            · exact hxW
          · intro hxW
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hxW, ?_⟩
            intro hxT
            exact (Finset.mem_compl.mp (hWsub hxW)) hxT
        exact Prod.ext hinter hsdiff
      · intro S _
        have hVT : S ∩ T ⊆ T := Finset.inter_subset_right
        have hWsub : S \ T ⊆ Tᶜ := by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          exact Finset.mem_compl.mpr hx.2
        have hVle : (S ∩ T).card ≤ T.card := Finset.card_le_card hVT
        have hWle : (S \ T).card ≤ C.card := by
          have h : (S \ T).card ≤ (Tᶜ).card := Finset.card_le_card hWsub
          simpa [C] using h
        have hVW : (S ∩ T) ∪ (S \ T) = S := by
          simpa [Finset.union_comm] using Finset.sdiff_union_inter S T
        have hdisj : Disjoint (S ∩ T) (S \ T) := by
          rw [Finset.disjoint_left]
          intro x hxV hxW
          exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_inter.mp hxV).2
        have hcardVW : (S ∩ T).card + (S \ T).card = S.card := by
          have h := Finset.card_union_of_disjoint hdisj
          rw [hVW] at h
          exact h.symm
        have hNcard : T.card + C.card = N := by
          simp [C, Fintype.card_fin]
        have hexp : (T.card - (S ∩ T).card) + (C.card - (S \ T).card) = N - S.card := by
          omega
        have hp_eq : p ^ S.card = p ^ (S ∩ T).card * p ^ (S \ T).card := by
          rw [← hcardVW, pow_add]
        have hq_eq : q ^ (N - S.card) =
            q ^ (T.card - (S ∩ T).card) * q ^ (C.card - (S \ T).card) := by
          rw [← hexp, pow_add]
        rw [hp_eq, hq_eq]
        ring
    have hfactor :
        ∑ pair ∈ Rprod,
          (p ^ pair.1.card * q ^ (T.card - pair.1.card)) *
            (p ^ pair.2.card * q ^ (C.card - pair.2.card)) =
        ∑ V ∈ TV, p ^ V.card * q ^ (T.card - V.card) := by
      rw [show Rprod = TV ×ˢ C.powerset from rfl]
      rw [Finset.sum_product]
      have hWsum : ∀ V : Finset (Fin N),
          ∑ W ∈ C.powerset,
            (p ^ V.card * q ^ (T.card - V.card)) *
              (p ^ W.card * q ^ (C.card - W.card)) =
            p ^ V.card * q ^ (T.card - V.card) := by
        intro V
        rw [← Finset.mul_sum]
        have hCnorm := sum_powerset_bernW C p
        have hCnorm' : ∑ W ∈ C.powerset,
            p ^ W.card * q ^ (C.card - W.card) = 1 := by
          simpa [q] using hCnorm
        rw [hCnorm']
        ring
      simp_rw [hWsum]
    exact hsum_nbij.trans hfactor
  -- Step 5: multiplicative Chernoff bound.
  let lam : ℝ := -Real.log (1 - δ)
  let B : ℝ := (1 - δ) * p * (T.card : ℝ)
  have hone_sub_pos : 0 < 1 - δ := by linarith
  have hone_sub_lt_one : 1 - δ < 1 := by linarith
  have hlam_pos : 0 < lam := by
    dsimp [lam]
    exact neg_pos.mpr (Real.log_neg hone_sub_pos hone_sub_lt_one)
  have hexp_lam : Real.exp (-lam) = 1 - δ := by
    dsimp [lam]
    rw [neg_neg, Real.exp_log hone_sub_pos]
  have hStep5 :
      (∑ V ∈ TV, p ^ V.card * q ^ (T.card - V.card)) ≤
        Real.exp (p * (T.card : ℝ) * (lam * (1 - δ) - δ)) := by
    have hpoint : ∀ V ∈ TV,
        p ^ V.card * q ^ (T.card - V.card) ≤
          Real.exp (lam * B) *
            ((p * Real.exp (-lam)) ^ V.card * q ^ (T.card - V.card)) := by
      intro V hV
      have hVpred : (V.card : ℝ) ≤ B := by
        simpa [B] using (Finset.mem_filter.mp hV).2
      have harg : 0 ≤ lam * B - lam * (V.card : ℝ) := by
        nlinarith [hlam_pos, hVpred]
      have hexp_le : 1 ≤ Real.exp (lam * B) * (Real.exp (-lam)) ^ V.card := by
        have hprod : Real.exp (lam * B) * (Real.exp (-lam)) ^ V.card =
            Real.exp (lam * B - lam * (V.card : ℝ)) := by
          rw [← Real.exp_nat_mul]
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hprod]
        exact Real.one_le_exp harg
      have hw_nonneg : 0 ≤ p ^ V.card * q ^ (T.card - V.card) := by positivity
      calc
        p ^ V.card * q ^ (T.card - V.card)
            = (p ^ V.card * q ^ (T.card - V.card)) * 1 := by ring
        _ ≤ (p ^ V.card * q ^ (T.card - V.card)) *
              (Real.exp (lam * B) * (Real.exp (-lam)) ^ V.card) :=
              mul_le_mul_of_nonneg_left hexp_le hw_nonneg
        _ = Real.exp (lam * B) *
              ((p * Real.exp (-lam)) ^ V.card * q ^ (T.card - V.card)) := by
              rw [mul_pow]
              ring
    have hsum_point :
        (∑ V ∈ TV, p ^ V.card * q ^ (T.card - V.card)) ≤
          ∑ V ∈ TV,
            Real.exp (lam * B) *
              ((p * Real.exp (-lam)) ^ V.card * q ^ (T.card - V.card)) :=
      Finset.sum_le_sum fun V hV => hpoint V hV
    have hterm_nonneg : ∀ V ∈ T.powerset, V ∉ TV →
        0 ≤ Real.exp (lam * B) *
              ((p * Real.exp (-lam)) ^ V.card * q ^ (T.card - V.card)) := by
      intro V _ _
      have hpE : 0 ≤ p * Real.exp (-lam) := by positivity
      have hpowq : 0 ≤ q ^ (T.card - V.card) := pow_nonneg hq0.le _
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (pow_nonneg hpE _) hpowq)
    have hsum_all :
        (∑ V ∈ TV,
            Real.exp (lam * B) *
              ((p * Real.exp (-lam)) ^ V.card * q ^ (T.card - V.card))) ≤
          ∑ V ∈ T.powerset,
            Real.exp (lam * B) *
              ((p * Real.exp (-lam)) ^ V.card * q ^ (T.card - V.card)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) hterm_nonneg
    have hmgf :
        ∑ V ∈ T.powerset,
          (p * Real.exp (-lam)) ^ V.card * q ^ (T.card - V.card) =
          (1 - p * δ) ^ T.card := by
      have h := sum_powerset_weight T (p * Real.exp (-lam)) q
      rw [h]
      have hbase : p * Real.exp (-lam) + q = 1 - p * δ := by
        rw [hexp_lam]
        dsimp [q]
        ring
      rw [hbase]
    have hexp_bound_base :
        Real.exp (lam * B) * (1 - p * δ) ^ T.card ≤
          Real.exp (lam * B) * Real.exp (-(p * δ) * (T.card : ℝ)) := by
      have hbase_nonneg : 0 ≤ 1 - p * δ := by
        nlinarith [hp1, hδ1, hp0, hδ0]
      have hbase_le : 1 - p * δ ≤ Real.exp (-(p * δ)) := by
        have h := Real.add_one_le_exp (-(p * δ))
        linarith
      have hpow_le : (1 - p * δ) ^ T.card ≤
          (Real.exp (-(p * δ))) ^ T.card :=
        pow_le_pow_left₀ hbase_nonneg hbase_le T.card
      have hexp_pow : (Real.exp (-(p * δ))) ^ T.card =
          Real.exp (-(p * δ) * (T.card : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      calc
        Real.exp (lam * B) * (1 - p * δ) ^ T.card
            ≤ Real.exp (lam * B) * (Real.exp (-(p * δ))) ^ T.card :=
              mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
        _ = Real.exp (lam * B) * Real.exp (-(p * δ) * (T.card : ℝ)) := by
              rw [hexp_pow]
    have hexp_simplify :
        Real.exp (lam * B) * Real.exp (-(p * δ) * (T.card : ℝ)) =
          Real.exp (p * (T.card : ℝ) * (lam * (1 - δ) - δ)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [B]
      ring
    calc
      (∑ V ∈ TV, p ^ V.card * q ^ (T.card - V.card))
          ≤ ∑ V ∈ TV,
              Real.exp (lam * B) *
                ((p * Real.exp (-lam)) ^ V.card * q ^ (T.card - V.card)) := hsum_point
      _ ≤ ∑ V ∈ T.powerset,
              Real.exp (lam * B) *
                ((p * Real.exp (-lam)) ^ V.card * q ^ (T.card - V.card)) := hsum_all
      _ = Real.exp (lam * B) *
            ∑ V ∈ T.powerset,
              (p * Real.exp (-lam)) ^ V.card * q ^ (T.card - V.card) := by
            rw [Finset.mul_sum]
      _ = Real.exp (lam * B) * (1 - p * δ) ^ T.card := by rw [hmgf]
      _ ≤ Real.exp (lam * B) * Real.exp (-(p * δ) * (T.card : ℝ)) := hexp_bound_base
      _ = Real.exp (p * (T.card : ℝ) * (lam * (1 - δ) - δ)) := hexp_simplify
  -- Final assembly.
  have hA_ratio :
      (A.card : ℝ) / ((Nat.choose N k : ℕ) : ℝ) =
        ((A.card : ℝ) * (p ^ k * q ^ (N - k))) / P k := by
    rw [hPk_eq]
    have hCne : ((Nat.choose N k : ℕ) : ℝ) ≠ 0 := hCpos.ne'
    have hpwne : p ^ k * q ^ (N - k) ≠ 0 := hpw_pos.ne'
    field_simp [hCne, hpwne]
  have hsumE_nonneg :
      0 ≤ ∑ S ∈ E, p ^ S.card * q ^ (N - S.card) := by
    refine Finset.sum_nonneg ?_
    intro S _
    positivity
  have hinv : 1 / P k ≤ (N : ℝ) + 1 := by
    rw [div_le_iff₀ hPk_pos]
    simpa [mul_comm] using hPk_bound
  have hbound_frac :
      (A.card : ℝ) / ((Nat.choose N k : ℕ) : ℝ) ≤
        ((N : ℝ) + 1) * ∑ S ∈ E, p ^ S.card * q ^ (N - S.card) := by
    rw [hA_ratio]
    calc
      ((A.card : ℝ) * (p ^ k * q ^ (N - k))) / P k
          ≤ (∑ S ∈ E, p ^ S.card * q ^ (N - S.card)) / P k :=
            div_le_div_of_nonneg_right hStep3 hPk_pos.le
      _ = (∑ S ∈ E, p ^ S.card * q ^ (N - S.card)) * (1 / P k) := by ring
      _ ≤ (∑ S ∈ E, p ^ S.card * q ^ (N - S.card)) * ((N : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hinv hsumE_nonneg
      _ = ((N : ℝ) + 1) * ∑ S ∈ E, p ^ S.card * q ^ (N - S.card) := by ring
  calc
    (A.card : ℝ) / ((Nat.choose N k : ℕ) : ℝ)
        ≤ ((N : ℝ) + 1) * ∑ S ∈ E, p ^ S.card * q ^ (N - S.card) := hbound_frac
    _ = ((N : ℝ) + 1) * ∑ V ∈ TV, p ^ V.card * q ^ (T.card - V.card) := by
          rw [hStep4_eq]
    _ ≤ ((N : ℝ) + 1) *
          Real.exp (p * (T.card : ℝ) * (lam * (1 - δ) - δ)) :=
          mul_le_mul_of_nonneg_left hStep5 (by positivity)
    _ ≤ ((N : ℝ) + 1) * Real.exp (-(δ ^ 2 * p * (T.card : ℝ)) / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hscalar := log_chernoff_scalar hδ0 hδ1
          have hscalar_lam : lam * (1 - δ) - δ ≤ -(δ ^ 2) / 2 := by
            have hleft : lam * (1 - δ) - δ =
                -(1 - δ) * Real.log (1 - δ) - δ := by
              dsimp [lam]
              ring
            rw [hleft]
            exact hscalar
          have hcoef_nonneg : 0 ≤ p * (T.card : ℝ) := by positivity
          have hmm := mul_le_mul_of_nonneg_left hscalar_lam hcoef_nonneg
          have harg_le :
              p * (T.card : ℝ) * (lam * (1 - δ) - δ) ≤
                -(δ ^ 2 * p * (T.card : ℝ)) / 2 := by
            calc
              p * (T.card : ℝ) * (lam * (1 - δ) - δ)
                  = (p * (T.card : ℝ)) * (lam * (1 - δ) - δ) := by ring
              _ ≤ (p * (T.card : ℝ)) * (-(δ ^ 2) / 2) := hmm
              _ = -(δ ^ 2 * p * (T.card : ℝ)) / 2 := by ring
          exact Real.exp_le_exp.mpr harg_le

#print axioms hpz_fixsum_chernoff_proved
