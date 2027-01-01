module

public import PermAnticoncentration.ZeroLog_HPZ12

@[expose] public section

open scoped BigOperators
open scoped Classical

namespace PermAnticoncentration
noncomputable section

set_option maxHeartbeats 2000000

/-! ## Auxiliary pure-3-axiom helpers copied from the Target 1 development -/

lemma sum_multOf_image {n : ℕ} (w : Fin n → ℝ) :
    (∑ v ∈ Finset.univ.image w, multOf w v) = n := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ.image w)
    (f := w) (fun a _ => Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  rw [Finset.card_univ, Fintype.card_fin] at h
  simpa [multOf] using h.symm

lemma gs_sum_powerset_weight {α : Type*} [DecidableEq α]
    (U : Finset α) (a b : ℝ) :
    ∑ S ∈ U.powerset, a ^ S.card * b ^ (U.card - S.card) = (a + b) ^ U.card := by
  classical
  rw [Finset.sum_powerset_apply_card (fun m : ℕ => a ^ m * b ^ (U.card - m)) (x := U)]
  rw [add_pow]
  refine Finset.sum_congr rfl ?_
  intro m _
  simp only [nsmul_eq_mul]
  ring

lemma gs_sum_powerset_bernW {α : Type*} [DecidableEq α]
    (U : Finset α) (p : ℝ) :
    ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) = 1 := by
  rw [gs_sum_powerset_weight]
  have h : p + (1 - p) = 1 := by ring
  rw [h, one_pow]

lemma gs_sum_choose_bern_eq_one (N : ℕ) (p : ℝ) :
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

lemma gs_bern_choose_le_peak {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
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
    have hfactor_nonneg : 0 ≤ p ^ j * (1 - p) ^ (N - j - 1) := by positivity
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
    have hfactor_nonneg : 0 ≤ p ^ j * (1 - p) ^ (N - j - 1) := by positivity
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

lemma gs_binomial_peak {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    1 ≤ ((N : ℝ) + 1) *
      ((Nat.choose N k : ℝ) * ((k : ℝ) / (N : ℝ)) ^ k *
        (1 - (k : ℝ) / (N : ℝ)) ^ (N - k)) := by
  classical
  let p : ℝ := (k : ℝ) / (N : ℝ)
  let P : ℕ → ℝ := fun j =>
    (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j)
  have hsumP : ∑ j ∈ Finset.range (N + 1), P j = 1 := by
    dsimp [P, p]
    exact gs_sum_choose_bern_eq_one N p
  have hpeak : ∀ j ∈ Finset.range (N + 1), P j ≤ P k := by
    intro j hj
    have h := gs_bern_choose_le_peak hk0 hkN j hj
    simpa [P, p] using h
  calc (1 : ℝ) = ∑ j ∈ Finset.range (N + 1), P j := hsumP.symm
    _ ≤ ∑ j ∈ Finset.range (N + 1), P k :=
          Finset.sum_le_sum fun j hj => hpeak j hj
    _ = ((N : ℝ) + 1) * P k := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((N : ℝ) + 1) *
        ((Nat.choose N k : ℝ) * ((k : ℝ) / (N : ℝ)) ^ k *
          (1 - (k : ℝ) / (N : ℝ)) ^ (N - k)) := rfl

lemma gs_log_chernoff_scalar {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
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
    have hsum : ContinuousOn
        (fun x : ℝ => (1 - x) * Real.log (1 - x) + (x - x ^ 2 / 2))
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
        (-Real.log (1 - x) - 1) x := hprod.congr_deriv hder_eq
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

def fin2ArrowEquiv (C : Type*) : (Fin 2 → C) ≃ C × C where
  toFun f := (f 0, f 1)
  invFun z := fun i => if i = 0 then z.1 else z.2
  left_inv f := by
    funext i
    fin_cases i <;> simp
  right_inv z := by
    ext <;> simp

def bitPairWeight (p q : ℝ) (z : Bool × Bool) : ℝ :=
  (if z.1 then p else 1 - p) * (if z.2 then q else 1 - q)

def pairBitWeight (p q : ℝ) (v : Fin 2 → Bool × Bool) : ℝ :=
  ∏ k : Fin 2, bitPairWeight p q (v k)

def pairActive (v : Fin 2 → Bool × Bool) : Prop :=
  (v 0).1 ≠ (v 1).1 ∧ (v 0).2 ≠ (v 1).2

lemma sum_bitPairWeight (p q : ℝ) :
    (∑ z : Bool × Bool, bitPairWeight p q z) = 1 := by
  rw [Fintype.sum_prod_type]
  simp [bitPairWeight]
  ring

lemma pairBitWeight_sum (p q : ℝ) :
    (∑ v : Fin 2 → Bool × Bool, pairBitWeight p q v) = 1 := by
  unfold pairBitWeight
  rw [← Fintype.prod_sum (f := fun (_ : Fin 2) (z : Bool × Bool) => bitPairWeight p q z)]
  simp only [Fin.prod_univ_two]
  rw [sum_bitPairWeight, one_mul]

lemma pair_active_sum (p q : ℝ) :
    (∑ v : Fin 2 → Bool × Bool, if pairActive v then pairBitWeight p q v else 0) =
      4 * p * (1 - p) * q * (1 - q) := by
  let F : (Bool × Bool) × (Bool × Bool) → ℝ := fun z =>
    if z.1.1 ≠ z.2.1 ∧ z.1.2 ≠ z.2.2 then
      bitPairWeight p q z.1 * bitPairWeight p q z.2 else 0
  rw [Fintype.sum_equiv (fin2ArrowEquiv (Bool × Bool)) _ F ?_]
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, F]
    simp [bitPairWeight]
    ring
  · intro v
    simp [F, fin2ArrowEquiv, pairActive, pairBitWeight, Fin.prod_univ_two, bitPairWeight]

lemma div2_arith (N : ℕ) : (N / 2) * 2 + N % 2 = N := by
  omega

noncomputable def blockEquiv (N : ℕ) :
    Fin N ≃ (Fin (N / 2) × Fin 2) ⊕ Fin (N % 2) := by
  have h : (N / 2) * 2 + N % 2 = N := div2_arith N
  refine (Fin.castOrderIso h.symm).toEquiv.trans ?_
  refine (finSumFinEquiv (m := (N / 2) * 2) (n := N % 2)).symm.trans ?_
  exact Equiv.sumCongr (finProdFinEquiv (m := N / 2) (n := 2)).symm (Equiv.refl _)

lemma blockEquiv_inl_apply (N : ℕ) (i : Fin (N / 2)) (k : Fin 2) :
    blockEquiv N (⟨2 * i.val + k.val, by
      have hi : i.val < N / 2 := i.isLt
      have hk : k.val < 2 := k.isLt
      omega⟩ : Fin N) = Sum.inl (i, k) := by
  have hi : i.val < N / 2 := i.isLt
  have hk : k.val < 2 := k.isLt
  have hcast : ((Fin.castOrderIso (div2_arith N).symm).toEquiv
        (⟨2 * i.val + k.val, by omega⟩ : Fin N)) =
      Fin.castAdd (N % 2) (finProdFinEquiv (i, k)) := by
    apply Fin.ext
    simp [finProdFinEquiv]
    ring
  rw [blockEquiv]
  simp only [Equiv.trans_apply, hcast, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl]
  simp

def blockActCount {N : ℕ} (f : Fin N → Bool × Bool) : ℕ :=
  ((Finset.univ : Finset (Fin (N / 2))).filter fun i : Fin (N / 2) =>
    pairActive (fun k : Fin 2 => f ((blockEquiv N).symm (Sum.inl (i, k))))).card

lemma blockActCount_eq (N : ℕ) (f : Fin N → Bool × Bool) :
    blockActCount f =
      ((Finset.univ : Finset (Fin (N / 2))).filter fun i : Fin (N / 2) =>
        (f ⟨2 * i.val, by have hi := i.isLt; omega⟩).1 ≠
          (f ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩).1 ∧
        (f ⟨2 * i.val, by have hi := i.isLt; omega⟩).2 ≠
          (f ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩).2).card := by
  unfold blockActCount
  congr 1
  apply Finset.filter_congr
  intro i _
  simp only [pairActive]
  have h0 := blockEquiv_inl_apply N i ⟨0, by norm_num⟩
  have h1 := blockEquiv_inl_apply N i ⟨1, by norm_num⟩
  have h0' : (blockEquiv N).symm (Sum.inl (i, (0 : Fin 2))) = ⟨2*i.val + (0:Fin 2).val, by
      have hi := i.isLt; omega⟩ := by
    rw [Equiv.symm_apply_eq]; simpa using h0.symm
  have h1' : (blockEquiv N).symm (Sum.inl (i, (1 : Fin 2))) = ⟨2*i.val + (1:Fin 2).val, by
      have hi := i.isLt; omega⟩ := by
    rw [Equiv.symm_apply_eq]; simpa using h1.symm
  rw [h0', h1']
  norm_num



def actOn {N : ℕ} (gfun : Fin (N / 2) → Fin 2 → Bool × Bool) : ℕ :=
  ((Finset.univ : Finset (Fin (N / 2))).filter fun i => pairActive (gfun i)).card

lemma pair_prod_decomp (N : ℕ) (p q : ℝ) (f : Fin N → Bool × Bool) :
    (∏ j : Fin N, bitPairWeight p q (f j)) =
      (∏ i : Fin (N / 2), pairBitWeight p q (fun k : Fin 2 => f ((blockEquiv N).symm (Sum.inl (i, k))))) *
      (∏ t : Fin (N % 2), bitPairWeight p q (f ((blockEquiv N).symm (Sum.inr t)))) := by
  rw [← Equiv.prod_comp (blockEquiv N).symm (fun j : Fin N => bitPairWeight p q (f j))]
  rw [Fintype.prod_sum_type (fun b : (Fin (N / 2) × Fin 2) ⊕ Fin (N % 2) =>
    bitPairWeight p q (f ((blockEquiv N).symm b)))]
  congr 1
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rfl

lemma pair_act_decomp (N : ℕ) (f : Fin N → Bool × Bool) :
    blockActCount f =
      (Finset.univ.filter fun i : Fin (N / 2) =>
        pairActive (fun k : Fin 2 => f ((blockEquiv N).symm (Sum.inl (i, k))))).card := rfl

lemma pair_mgf_identity (N : ℕ) (p q lam : ℝ) :
    (∑ f : Fin N → Bool × Bool,
       (∏ j : Fin N, bitPairWeight p q (f j)) *
       Real.exp (-(lam * blockActCount f)))
      = (1 - 4 * p * (1 - p) * q * (1 - q) +
          4 * p * (1 - p) * q * (1 - q) * Real.exp (-lam)) ^ (N / 2) := by
  classical
  let C := Bool × Bool
  let m := N / 2
  let r := N % 2
  let e1 : (Fin N → C) ≃ (((Fin m × Fin 2) ⊕ Fin r) → C) :=
    Equiv.arrowCongr (blockEquiv N) (Equiv.refl C)
  let e2 : (((Fin m × Fin 2) ⊕ Fin r) → C) ≃ ((Fin m × Fin 2) → C) × (Fin r → C) :=
    Equiv.sumArrowEquivProdArrow (Fin m × Fin 2) (Fin r) C
  let e3 : ((Fin m × Fin 2) → C) ≃ (Fin m → Fin 2 → C) :=
    Equiv.curry (Fin m) (Fin 2) C
  let E : (Fin N → C) ≃ (Fin m → Fin 2 → C) × (Fin r → C) :=
    e1.trans (e2.trans (Equiv.prodCongr e3 (Equiv.refl (Fin r → C))))
  have hcoord1 : ∀ (f : Fin N → C) (i : Fin m) (k : Fin 2),
      (E f).1 i k = f ((blockEquiv N).symm (Sum.inl (i, k))) := by
    intro f i k
    simp [E, e1, e2, e3]
  have hcoord2 : ∀ (f : Fin N → C) (t : Fin r),
      (E f).2 t = f ((blockEquiv N).symm (Sum.inr t)) := by
    intro f t
    simp [E, e1, e2, e3]
  have hsumC : (∑ z : C, bitPairWeight p q z) = 1 := by
    simpa [C] using sum_bitPairWeight p q
  have hleftover : (∑ hfun : Fin r → C, ∏ t : Fin r, bitPairWeight p q (hfun t)) = 1 := by
    rw [← Fintype.prod_sum (f := fun (_ : Fin r) (z : C) => bitPairWeight p q z)]
    rw [hsumC]
    simp
  have hexp_act : ∀ gfun : Fin m → Fin 2 → C,
      Real.exp (-(lam * actOn gfun)) =
        ∏ i : Fin m, (if pairActive (gfun i) then Real.exp (-lam) else (1 : ℝ)) := by
    intro gfun
    unfold actOn
    have hprod := Finset.prod_filter (s := (Finset.univ : Finset (Fin m)))
      (p := fun i : Fin m => pairActive (gfun i))
      (f := fun _ : Fin m => Real.exp (-lam))
    rw [Finset.prod_const] at hprod
    have hprod' : (∏ i : Fin m, if pairActive (gfun i) then Real.exp (-lam) else (1 : ℝ)) =
        (Real.exp (-lam)) ^ ((Finset.univ.filter fun i : Fin m => pairActive (gfun i)).card) := by
      rw [← hprod]
    rw [hprod']
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hlocal : ∀ _i : Fin m,
      (∑ v : Fin 2 → C, pairBitWeight p q v *
        (if pairActive v then Real.exp (-lam) else (1 : ℝ))) =
      (1 - 4 * p * (1 - p) * q * (1 - q)) +
        4 * p * (1 - p) * q * (1 - q) * Real.exp (-lam) := by
    intro _
    let ρ : ℝ := 4 * p * (1 - p) * q * (1 - q)
    have hact : (∑ v : Fin 2 → C, if pairActive v then pairBitWeight p q v else 0) = ρ :=
      pair_active_sum p q
    have htot : (∑ v : Fin 2 → C, pairBitWeight p q v) = 1 := pairBitWeight_sum p q
    have hsplit : (∑ v : Fin 2 → C, pairBitWeight p q v *
          (if pairActive v then Real.exp (-lam) else (1 : ℝ))) =
        (∑ v : Fin 2 → C, if pairActive v then pairBitWeight p q v * Real.exp (-lam) else 0) +
          (∑ v : Fin 2 → C, if pairActive v then 0 else pairBitWeight p q v) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : pairActive v <;> simp [h]
    have hacte : (∑ v : Fin 2 → C, if pairActive v then pairBitWeight p q v * Real.exp (-lam) else 0) =
        ρ * Real.exp (-lam) := by
      rw [← hact, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : pairActive v <;> simp [h]
    have hinact : (∑ v : Fin 2 → C, if pairActive v then 0 else pairBitWeight p q v) =
        1 - ρ := by
      have hsum : (∑ v : Fin 2 → C, if pairActive v then pairBitWeight p q v else 0) +
          (∑ v : Fin 2 → C, if pairActive v then 0 else pairBitWeight p q v) =
          ∑ v : Fin 2 → C, pairBitWeight p q v := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : pairActive v <;> simp [h]
      rw [hact, htot] at hsum
      linarith
    rw [hsplit, hacte, hinact]
    ring
  have hactE : ∀ f : Fin N → C, actOn (E f).1 = blockActCount f := by
    intro f
    rfl
  rw [Fintype.sum_equiv E _ (fun y : (Fin m → Fin 2 → C) × (Fin r → C) =>
      (∏ i : Fin m, pairBitWeight p q (y.1 i)) *
        (∏ t : Fin r, bitPairWeight p q (y.2 t)) *
        Real.exp (-(lam * actOn y.1))) ?_]
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ gfun : Fin m → Fin 2 → C,
        (∑ hfun : Fin r → C,
          (∏ i : Fin m, pairBitWeight p q (gfun i)) *
            (∏ t : Fin r, bitPairWeight p q (hfun t)) *
            Real.exp (-(lam * actOn gfun))) =
        (∏ i : Fin m, pairBitWeight p q (gfun i)) *
            Real.exp (-(lam * actOn gfun)) := by
      intro gfun
      have hfactor :
          (∑ hfun : Fin r → C,
            (∏ i : Fin m, pairBitWeight p q (gfun i)) *
              (∏ t : Fin r, bitPairWeight p q (hfun t)) *
              Real.exp (-(lam * actOn gfun))) =
          ((∏ i : Fin m, pairBitWeight p q (gfun i)) * Real.exp (-(lam * actOn gfun))) *
            (∑ hfun : Fin r → C, ∏ t : Fin r, bitPairWeight p q (hfun t)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro hfun _
        ring
      rw [hfactor, hleftover, mul_one]
    simp_rw [hinner]
    have hstep : ∀ gfun : Fin m → Fin 2 → C,
        (∏ i : Fin m, pairBitWeight p q (gfun i)) *
            Real.exp (-(lam * actOn gfun)) =
        ∏ i : Fin m, (pairBitWeight p q (gfun i) *
          (if pairActive (gfun i) then Real.exp (-lam) else (1 : ℝ))) := by
      intro gfun
      rw [hexp_act gfun, Finset.prod_mul_distrib]
    simp_rw [hstep]
    rw [← Fintype.prod_sum (f := fun (i : Fin m) (v : Fin 2 → C) =>
      pairBitWeight p q v * (if pairActive v then Real.exp (-lam) else (1 : ℝ)))]
    have hloc' : ∀ i : Fin m,
        (∑ v : Fin 2 → C, pairBitWeight p q v *
          (if pairActive v then Real.exp (-lam) else (1 : ℝ))) =
        1 - 4 * p * (1 - p) * q * (1 - q) +
          4 * p * (1 - p) * q * (1 - q) * Real.exp (-lam) := hlocal
    have hprod_eq : (∏ i : Fin m, (∑ v : Fin 2 → C, pairBitWeight p q v *
        (if pairActive v then Real.exp (-lam) else (1 : ℝ)))) =
        ∏ _i : Fin m, (1 - 4 * p * (1 - p) * q * (1 - q) +
          4 * p * (1 - p) * q * (1 - q) * Real.exp (-lam)) := by
      apply Finset.prod_congr rfl
      intro i _
      exact hlocal i
    rw [hprod_eq]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro f
    have h1 : (E f).1 = fun i k => f ((blockEquiv N).symm (Sum.inl (i, k))) := by
      funext i k; exact hcoord1 f i k
    have h2 : (E f).2 = fun t => f ((blockEquiv N).symm (Sum.inr t)) := by
      funext t; exact hcoord2 f t
    rw [hactE f, h1, h2]
    rw [pair_prod_decomp N p q f]


lemma prod_bool_part (N : ℕ) (p : ℝ) (g : Fin N → Bool) :
    (∏ j : Fin N, (if g j then p else 1 - p)) =
      p ^ ((Finset.univ.filter fun j : Fin N => g j = true).card) *
        (1 - p) ^ (N - (Finset.univ.filter fun j : Fin N => g j = true).card) := by
  classical
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (p := fun j : Fin N => g j = true)
  have hN : (Finset.univ : Finset (Fin N)).card = N := by simp
  have hnot : ((Finset.univ : Finset (Fin N)).filter fun j => ¬ (g j = true)).card =
      N - (Finset.univ.filter fun j : Fin N => g j = true).card := by
    omega
  rw [hnot]

lemma prod_bitPairWeight_eq (N : ℕ) (p q : ℝ) (f : Fin N → Bool × Bool) :
    (∏ j : Fin N, bitPairWeight p q (f j)) =
      p ^ ((Finset.univ.filter fun j : Fin N => (f j).1 = true).card) *
        (1 - p) ^ (N - (Finset.univ.filter fun j : Fin N => (f j).1 = true).card) *
      (q ^ ((Finset.univ.filter fun j : Fin N => (f j).2 = true).card) *
        (1 - q) ^ (N - (Finset.univ.filter fun j : Fin N => (f j).2 = true).card)) := by
  unfold bitPairWeight
  rw [Finset.prod_mul_distrib]
  rw [prod_bool_part N p (fun j => (f j).1), prod_bool_part N q (fun j => (f j).2)]



def pairRho (N kS kT : ℕ) : ℝ :=
  4 * ((kS : ℝ) / (N : ℝ)) * (1 - (kS : ℝ) / (N : ℝ)) *
    ((kT : ℝ) / (N : ℝ)) * (1 - (kT : ℝ) / (N : ℝ))

theorem pairchernoff_core (N : ℕ) (hN : 2 ≤ N) (kS kT : ℕ)
    (hkS0 : 0 < kS) (hkSN : kS < N) (hkT0 : 0 < kT) (hkTN : kT < N)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((Finset.univ.filter (fun f : Fin N → Bool × Bool =>
        (Finset.univ.filter fun j : Fin N => (f j).1 = true).card = kS ∧
        (Finset.univ.filter fun j : Fin N => (f j).2 = true).card = kT ∧
        (blockActCount f : ℝ) ≤
          (1 - δ) * (pairRho N kS kT * ((N / 2 : ℕ) : ℝ)))).card : ℝ) /
      ((Nat.choose N kS : ℝ) * (Nat.choose N kT : ℝ)) ≤
    ((N : ℝ) + 1) ^ 2 *
      Real.exp (-(δ ^ 2 * (pairRho N kS kT * ((N / 2 : ℕ) : ℝ)) / 2)) := by
  classical
  let p : ℝ := (kS : ℝ) / (N : ℝ)
  let q : ℝ := (kT : ℝ) / (N : ℝ)
  let ρ : ℝ := pairRho N kS kT
  let m : ℕ := N / 2
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hp0 : 0 < p := div_pos (by exact_mod_cast hkS0) hNr
  have hp1 : p < 1 := (div_lt_one hNr).mpr (by exact_mod_cast hkSN)
  have hq0 : 0 < q := div_pos (by exact_mod_cast hkT0) hNr
  have hq1 : q < 1 := (div_lt_one hNr).mpr (by exact_mod_cast hkTN)
  have hρeq : ρ = 4 * p * (1 - p) * q * (1 - q) := rfl
  have hρpos : 0 < ρ := by rw [hρeq]; positivity
  have hρnonneg : 0 ≤ ρ := le_of_lt hρpos
  have hρle : ρ ≤ 1 / 4 := by
    rw [hρeq]
    have hp_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hq_le : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
    have hp_nn : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (by linarith)
    have hq_nn : 0 ≤ q * (1 - q) := mul_nonneg hq0.le (by linarith)
    have hpq_le : (p * (1 - p)) * (q * (1 - q)) ≤ (1 / 4) * (1 / 4) :=
      mul_le_mul hp_le hq_le hq_nn (by norm_num)
    nlinarith
  let W : (Fin N → Bool × Bool) → ℝ := fun f => ∏ j : Fin N, bitPairWeight p q (f j)
  have hW_nonneg : ∀ f, 0 ≤ W f := by
    intro f
    apply Finset.prod_nonneg
    intro j _
    unfold bitPairWeight
    split_ifs <;> positivity
  let B : ℝ := (1 - δ) * (ρ * (m : ℝ))
  let G : Finset (Fin N → Bool × Bool) := Finset.univ.filter fun f =>
    (Finset.univ.filter fun j : Fin N => (f j).1 = true).card = kS ∧
    (Finset.univ.filter fun j : Fin N => (f j).2 = true).card = kT ∧
    (blockActCount f : ℝ) ≤ B
  let E : Finset (Fin N → Bool × Bool) := Finset.univ.filter fun f =>
    (blockActCount f : ℝ) ≤ B
  change (G.card : ℝ) / ((Nat.choose N kS : ℝ) * (Nat.choose N kT : ℝ)) ≤
    ((N : ℝ) + 1) ^ 2 * Real.exp (-(δ ^ 2 * (ρ * (m : ℝ)) / 2))
  have hGsubE : G ⊆ E := by
    intro f hf
    simp only [G, E, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact hf.2.2
  let w0 : ℝ := p ^ kS * (1 - p) ^ (N - kS) * (q ^ kT * (1 - q) ^ (N - kT))
  have hWG : ∀ f ∈ G, W f = w0 := by
    intro f hf
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨hS, hT, _⟩ := hf
    unfold W
    rw [prod_bitPairWeight_eq]
    simp only [hS, hT]
    rfl
  have hsumG : ∑ f ∈ G, W f = (G.card : ℝ) * w0 := by
    rw [Finset.sum_congr rfl hWG, Finset.sum_const, nsmul_eq_mul]
  have hsumGE : ∑ f ∈ G, W f ≤ ∑ f ∈ E, W f :=
    Finset.sum_le_sum_of_subset_of_nonneg hGsubE (fun f _ _ => hW_nonneg f)
  have hEbound : ∑ f ∈ E, W f ≤ Real.exp (-(δ ^ 2 * (ρ * (m : ℝ)) / 2)) := by
    let lam : ℝ := -Real.log (1 - δ)
    let e : ℝ := Real.exp (-lam)
    have hone_sub_pos : 0 < 1 - δ := by linarith
    have hlam_pos : 0 < lam := by
      dsimp [lam]
      exact neg_pos.mpr (Real.log_neg hone_sub_pos (by linarith))
    have hexp_lam : e = 1 - δ := by
      dsimp [e, lam]
      rw [neg_neg, Real.exp_log hone_sub_pos]
    have hsum_all : ∑ f : Fin N → Bool × Bool, W f * Real.exp (-(lam * blockActCount f)) =
        (1 - ρ + ρ * e) ^ m := by
      have h := pair_mgf_identity N p q lam
      rw [show (∑ f : Fin N → Bool × Bool,
          (∏ j : Fin N, bitPairWeight p q (f j)) * Real.exp (-(lam * blockActCount f))) = _ from h]
      congr 1
    have hpoint : ∀ f ∈ E, W f ≤
        Real.exp (lam * B) * (W f * Real.exp (-(lam * blockActCount f))) := by
      intro f hf
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hBsub : 0 ≤ B - (blockActCount f : ℝ) := by linarith
      have h1 : (1 : ℝ) ≤ Real.exp (lam * (B - (blockActCount f : ℝ))) := by
        apply Real.one_le_exp
        exact mul_nonneg hlam_pos.le hBsub
      have hEq : Real.exp (lam * (B - (blockActCount f : ℝ))) =
          Real.exp (lam * B) * Real.exp (-(lam * (blockActCount f : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc W f = W f * 1 := by ring
        _ ≤ W f * Real.exp (lam * (B - (blockActCount f : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (hW_nonneg f)
        _ = Real.exp (lam * B) * (W f * Real.exp (-(lam * (blockActCount f : ℝ)))) := by
            rw [hEq]; ring
    have hsumE_le : ∑ f ∈ E, W f ≤
        ∑ f : Fin N → Bool × Bool,
          Real.exp (lam * B) * (W f * Real.exp (-(lam * blockActCount f))) := by
      calc ∑ f ∈ E, W f
          ≤ ∑ f ∈ E, Real.exp (lam * B) * (W f * Real.exp (-(lam * blockActCount f))) :=
            Finset.sum_le_sum hpoint
        _ ≤ ∑ f : Fin N → Bool × Bool,
              Real.exp (lam * B) * (W f * Real.exp (-(lam * blockActCount f))) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
            intro f _ _
            exact mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (hW_nonneg f) (Real.exp_pos _).le)
    have hfactor : ∑ f : Fin N → Bool × Bool,
          Real.exp (lam * B) * (W f * Real.exp (-(lam * blockActCount f))) =
        Real.exp (lam * B) * (1 - ρ + ρ * e) ^ m := by
      rw [← Finset.mul_sum, hsum_all]
    refine le_trans hsumE_le ?_
    rw [hfactor]
    have hbase_eq : 1 - ρ + ρ * e = 1 - ρ * δ := by rw [hexp_lam]; ring
    have hbase_nonneg : 0 ≤ 1 - ρ * δ := by
      have : ρ * δ ≤ 1 := by nlinarith [hρle, hδ0, hδ1]
      linarith
    have hbase_le : 1 - ρ * δ ≤ Real.exp (-(ρ * δ)) := by
      have := Real.add_one_le_exp (-(ρ * δ))
      linarith
    have hpow_le : (1 - ρ * δ) ^ m ≤ Real.exp (-(ρ * δ) * (m : ℝ)) := by
      have h := pow_le_pow_left₀ hbase_nonneg hbase_le m
      have hexp : (Real.exp (-(ρ * δ))) ^ m = Real.exp (-(ρ * δ) * (m : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rwa [hexp] at h
    rw [hbase_eq]
    calc Real.exp (lam * B) * (1 - ρ * δ) ^ m
        ≤ Real.exp (lam * B) * Real.exp (-(ρ * δ) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
      _ = Real.exp (lam * B + (-(ρ * δ) * (m : ℝ))) := by rw [← Real.exp_add]
      _ ≤ Real.exp (-(δ ^ 2 * (ρ * (m : ℝ)) / 2)) := by
          apply Real.exp_le_exp.mpr
          have hscalar := gs_log_chernoff_scalar hδ0 hδ1
          have hlam_form : lam * (1 - δ) - δ = -(1 - δ) * Real.log (1 - δ) - δ := by
            dsimp [lam]; ring
          have hle : lam * (1 - δ) - δ ≤ -(δ ^ 2) / 2 := by
            rw [hlam_form]; exact hscalar
          have hexpr : lam * B + (-(ρ * δ) * (m : ℝ)) =
              (ρ * (m : ℝ)) * (lam * (1 - δ) - δ) := by
            dsimp [B]; ring
          rw [hexpr]
          have hcoef : 0 ≤ ρ * (m : ℝ) := mul_nonneg hρnonneg (Nat.cast_nonneg _)
          have := mul_le_mul_of_nonneg_left hle hcoef
          have hrhs : (ρ * (m : ℝ)) * (-(δ ^ 2) / 2) =
              -(δ ^ 2 * (ρ * (m : ℝ)) / 2) := by ring
          rwa [hrhs] at this
  have hGcard : (G.card : ℝ) * w0 ≤ Real.exp (-(δ ^ 2 * (ρ * (m : ℝ)) / 2)) := by
    calc (G.card : ℝ) * w0 = ∑ f ∈ G, W f := hsumG.symm
      _ ≤ ∑ f ∈ E, W f := hsumGE
      _ ≤ Real.exp (-(δ ^ 2 * (ρ * (m : ℝ)) / 2)) := hEbound
  have hpeakS := gs_binomial_peak hkS0 hkSN
  have hpeakT := gs_binomial_peak hkT0 hkTN
  let AS : ℝ := (Nat.choose N kS : ℝ) * p ^ kS * (1 - p) ^ (N - kS)
  let AT : ℝ := (Nat.choose N kT : ℝ) * q ^ kT * (1 - q) ^ (N - kT)
  have hASnonneg : 0 ≤ AS := by dsimp [AS]; positivity
  have hATnonneg : 0 ≤ AT := by dsimp [AT]; positivity
  have h1 : 1 ≤ ((N : ℝ) + 1) * AS := by
    simpa [AS, p] using hpeakS
  have h2 : 1 ≤ ((N : ℝ) + 1) * AT := by
    simpa [AT, q] using hpeakT
  have hden : 1 ≤ ((N : ℝ) + 1) ^ 2 *
      (((Nat.choose N kS : ℝ) * (Nat.choose N kT : ℝ)) * w0) := by
    have hmul : (1 : ℝ) ≤ (((N : ℝ) + 1) * AS) * (((N : ℝ) + 1) * AT) := by
      simpa using mul_le_mul h1 h2 (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    have heq : (((N : ℝ) + 1) * AS) * (((N : ℝ) + 1) * AT) =
        ((N : ℝ) + 1) ^ 2 *
          (((Nat.choose N kS : ℝ) * (Nat.choose N kT : ℝ)) * w0) := by
      dsimp [AS, AT, w0]
      ring
    rwa [heq] at hmul
  have hDpos : 0 < (Nat.choose N kS : ℝ) * (Nat.choose N kT : ℝ) := by
    apply mul_pos
    · exact_mod_cast Nat.choose_pos hkSN.le
    · exact_mod_cast Nat.choose_pos hkTN.le
  have hw0pos : 0 < w0 := by
    dsimp [w0]
    have hp_1 : 0 < 1 - p := by linarith
    have hq_1 : 0 < 1 - q := by linarith
    positivity
  have hDw0pos : 0 < ((Nat.choose N kS : ℝ) * (Nat.choose N kT : ℝ)) * w0 :=
    mul_pos hDpos hw0pos
  have hDinv : 1 / (((Nat.choose N kS : ℝ) * (Nat.choose N kT : ℝ)) * w0) ≤
      ((N : ℝ) + 1) ^ 2 := by
    rw [div_le_iff₀ hDw0pos]
    exact hden
  have hfrac : (G.card : ℝ) / ((Nat.choose N kS : ℝ) * (Nat.choose N kT : ℝ)) =
      ((G.card : ℝ) * w0) *
        (1 / (((Nat.choose N kS : ℝ) * (Nat.choose N kT : ℝ)) * w0)) := by
    field_simp [hDpos.ne', hw0pos.ne']
  rw [hfrac]
  calc ((G.card : ℝ) * w0) *
        (1 / (((Nat.choose N kS : ℝ) * (Nat.choose N kT : ℝ)) * w0))
      ≤ ((G.card : ℝ) * w0) * ((N : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hDinv (mul_nonneg (Nat.cast_nonneg _) hw0pos.le)
    _ = ((N : ℝ) + 1) ^ 2 * ((G.card : ℝ) * w0) := by ring
    _ ≤ ((N : ℝ) + 1) ^ 2 * Real.exp (-(δ ^ 2 * (ρ * (m : ℝ)) / 2)) :=
        mul_le_mul_of_nonneg_left hGcard (by positivity)

/-! ## Disjoint dyadic Young-diagram blocks -/
lemma exists_subset_sum_between {α : Type*} [DecidableEq α] (V : Finset α)
    (m : α → ℝ) (hm_nonneg : ∀ v ∈ V, 0 ≤ m v)
    (hsmall : ∀ v ∈ V, m v < 1) (hsum : 1 ≤ ∑ v ∈ V, m v) :
    ∃ S ⊆ V, 1 ≤ ∑ v ∈ S, m v ∧ ∑ v ∈ S, m v < 2 := by
  classical
  induction V using Finset.induction_on with
  | empty =>
      simp at hsum
      linarith
  | insert a V ha ih =>
      rw [Finset.sum_insert ha] at hsum
      by_cases hV : 1 ≤ ∑ v ∈ V, m v
      · obtain ⟨S, hSV, h1, h2⟩ := ih
          (fun v hv => hm_nonneg v (Finset.mem_insert_of_mem hv))
          (fun v hv => hsmall v (Finset.mem_insert_of_mem hv)) hV
        exact ⟨S, hSV.trans (Finset.subset_insert a V), h1, h2⟩
      · refine ⟨insert a V, Finset.Subset.refl _, ?_, ?_⟩
        · rw [Finset.sum_insert ha]; exact hsum
        · rw [Finset.sum_insert ha]
          have hltV : ∑ v ∈ V, m v < 1 := lt_of_not_ge hV
          have hltA : m a < 1 := hsmall a (Finset.mem_insert_self a V)
          linarith

lemma exists_balanced_coloring {u : ℕ} (hu : 1 ≤ u) (X : Fin u → ℝ)
    (hmax : ∀ v : ℝ,
      ((Finset.univ.filter fun i : Fin u => X i = v).card : ℝ) ≤ (2 : ℝ) * u / 3) :
    ∃ c : Fin u → Bool, (∀ i j, X i = X j → c i = c j) ∧
      (u : ℝ) / 3 ≤ ((Finset.univ.filter fun i : Fin u => c i = true).card : ℝ) ∧
      ((Finset.univ.filter fun i : Fin u => c i = true).card : ℝ) ≤ (2 : ℝ) * u / 3 := by
  classical
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  let V : Finset ℝ := Finset.univ.image X
  let mult : ℝ → ℕ := multOf X
  have hVsum : (∑ v ∈ V, (mult v : ℝ)) = (u : ℝ) := by
    have h := sum_multOf_image X
    exact_mod_cast h
  by_cases hbig : ∃ v ∈ V, (u : ℝ) / 3 ≤ (mult v : ℝ)
  · obtain ⟨v, hvV, hvge⟩ := hbig
    refine ⟨fun i => decide (X i = v), ?_, ?_, ?_⟩
    · intro i j hij
      simp [hij]
    · have hcard : ((Finset.univ.filter fun i : Fin u => decide (X i = v) = true).card : ℝ) =
          (mult v : ℝ) := by
        have hf : (Finset.univ.filter fun i : Fin u => decide (X i = v) = true) =
            (Finset.univ.filter fun i : Fin u => X i = v) := by
          ext i; simp
        rw [hf]; rfl
      rw [hcard]; exact hvge
    · have hcard : ((Finset.univ.filter fun i : Fin u => decide (X i = v) = true).card : ℝ) =
          (mult v : ℝ) := by
        have hf : (Finset.univ.filter fun i : Fin u => decide (X i = v) = true) =
            (Finset.univ.filter fun i : Fin u => X i = v) := by
          ext i; simp
        rw [hf]; rfl
      rw [hcard]
      simpa [mult, multOf] using hmax v
  · push Not at hbig
    have hsmall : ∀ v ∈ V, (3 / (u : ℝ)) * (mult v : ℝ) < 1 := by
      intro v hv
      have hlt : (mult v : ℝ) < (u : ℝ) / 3 := hbig v hv
      have hc : (0 : ℝ) < 3 / (u : ℝ) := by positivity
      have := mul_lt_mul_of_pos_left hlt hc
      have heq : (3 / (u : ℝ)) * ((u : ℝ) / 3) = 1 := by
        field_simp [huR.ne']
      linarith
    have hnonneg : ∀ v ∈ V, 0 ≤ (3 / (u : ℝ)) * (mult v : ℝ) := by
      intro v _
      positivity
    have hsum1 : 1 ≤ ∑ v ∈ V, (3 / (u : ℝ)) * (mult v : ℝ) := by
      rw [← Finset.mul_sum, hVsum]
      have : (3 / (u : ℝ)) * (u : ℝ) = 3 := by field_simp [huR.ne']
      rw [this]; norm_num
    obtain ⟨S, hSV, hS1, hS2⟩ :=
      exists_subset_sum_between V (fun v => (3 / (u : ℝ)) * (mult v : ℝ))
        hnonneg hsmall hsum1
    refine ⟨fun i => decide (X i ∈ S), ?_, ?_, ?_⟩
    · intro i j hij
      simp [hij]
    · have hcard : ((Finset.univ.filter fun i : Fin u => decide (X i ∈ S) = true).card : ℝ) =
          ∑ v ∈ S, (mult v : ℝ) := by
        have hfilt : (Finset.univ.filter fun i : Fin u => decide (X i ∈ S) = true) =
            (Finset.univ.filter fun i : Fin u => X i ∈ S) := by
          ext i; simp
        rw [hfilt]
        have hmaps : Set.MapsTo X (Finset.univ.filter fun i : Fin u => X i ∈ S) S := by
          intro i hi
          simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hi
        have h := Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter fun i : Fin u => X i ∈ S) (t := S) (f := X) hmaps
        have hfiber : ∀ v ∈ S,
            {i ∈ Finset.univ.filter fun i : Fin u => X i ∈ S | X i = v}.card = multOf X v := by
          intro v hv
          have hset : {i ∈ Finset.univ.filter fun i : Fin u => X i ∈ S | X i = v} =
              (Finset.univ.filter fun i : Fin u => X i = v) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, h⟩; exact h
            · intro h; exact ⟨by rw [h]; exact hv, h⟩
          rw [hset]; rfl
        have hnat : (Finset.univ.filter fun i : Fin u => X i ∈ S).card =
            ∑ v ∈ S, multOf X v := by
          rw [h, Finset.sum_congr rfl hfiber]
        have hnatR : ((Finset.univ.filter fun i : Fin u => X i ∈ S).card : ℝ) =
            ∑ v ∈ S, (mult v : ℝ) := by
          exact_mod_cast hnat
        exact hnatR
      rw [hcard]
      have hmS : ∑ v ∈ S, (3 / (u : ℝ)) * (mult v : ℝ) =
          (3 / (u : ℝ)) * ∑ v ∈ S, (mult v : ℝ) := by rw [Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left hS1 (le_of_lt (by positivity : (0 : ℝ) < (u : ℝ) / 3))
      rw [hmS] at h
      field_simp [huR.ne'] at h
      linarith
    · have hcard : ((Finset.univ.filter fun i : Fin u => decide (X i ∈ S) = true).card : ℝ) =
          ∑ v ∈ S, (mult v : ℝ) := by
        have hfilt : (Finset.univ.filter fun i : Fin u => decide (X i ∈ S) = true) =
            (Finset.univ.filter fun i : Fin u => X i ∈ S) := by
          ext i; simp
        rw [hfilt]
        have hmaps : Set.MapsTo X (Finset.univ.filter fun i : Fin u => X i ∈ S) S := by
          intro i hi
          simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hi
        have h := Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter fun i : Fin u => X i ∈ S) (t := S) (f := X) hmaps
        have hfiber : ∀ v ∈ S,
            {i ∈ Finset.univ.filter fun i : Fin u => X i ∈ S | X i = v}.card = multOf X v := by
          intro v hv
          have hset : {i ∈ Finset.univ.filter fun i : Fin u => X i ∈ S | X i = v} =
              (Finset.univ.filter fun i : Fin u => X i = v) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, h⟩; exact h
            · intro h; exact ⟨by rw [h]; exact hv, h⟩
          rw [hset]; rfl
        have hnat : (Finset.univ.filter fun i : Fin u => X i ∈ S).card =
            ∑ v ∈ S, multOf X v := by
          rw [h, Finset.sum_congr rfl hfiber]
        have hnatR : ((Finset.univ.filter fun i : Fin u => X i ∈ S).card : ℝ) =
            ∑ v ∈ S, (mult v : ℝ) := by
          exact_mod_cast hnat
        exact hnatR
      rw [hcard]
      have hmS : ∑ v ∈ S, (3 / (u : ℝ)) * (mult v : ℝ) =
          (3 / (u : ℝ)) * ∑ v ∈ S, (mult v : ℝ) := by rw [Finset.mul_sum]
      have h := mul_lt_mul_of_pos_left hS2 (by positivity : (0 : ℝ) < (u : ℝ) / 3)
      rw [hmS] at h
      field_simp [huR.ne'] at h
      linarith

/-! ## Weighted zero-sum Cauchy–Schwarz inequality -/

def pos0 {u : ℕ} (i : Fin (u / 2)) : Fin u :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

def pos1 {u : ℕ} (i : Fin (u / 2)) : Fin u :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

lemma blockEquiv_pos0 (u : ℕ) (i : Fin (u / 2)) :
    blockEquiv u (pos0 i) = Sum.inl (i, (0 : Fin 2)) := by
  simpa [pos0] using blockEquiv_inl_apply u i (0 : Fin 2)

lemma blockEquiv_pos1 (u : ℕ) (i : Fin (u / 2)) :
    blockEquiv u (pos1 i) = Sum.inl (i, (1 : Fin 2)) := by
  simpa [pos1] using blockEquiv_inl_apply u i (1 : Fin 2)

lemma blockEquiv_symm_pos0 (u : ℕ) (i : Fin (u / 2)) :
    (blockEquiv u).symm (Sum.inl (i, (0 : Fin 2))) = pos0 i := by
  rw [← blockEquiv_pos0 u i]
  exact (blockEquiv u).symm_apply_apply (pos0 i)

lemma blockEquiv_symm_pos1 (u : ℕ) (i : Fin (u / 2)) :
    (blockEquiv u).symm (Sum.inl (i, (1 : Fin 2))) = pos1 i := by
  rw [← blockEquiv_pos1 u i]
  exact (blockEquiv u).symm_apply_apply (pos1 i)

def wPair {u : ℕ} (X Y : Fin u → ℝ)
    (π π' : Equiv.Perm (Fin u)) (i : Fin (u / 2)) : ℝ :=
  (X (π (pos0 i)) - X (π (pos1 i))) *
    (Y (π' (pos0 i)) - Y (π' (pos1 i)))

def tauAux (u : ℕ) (ξ : Fin (u / 2) → Bool) :
    ((Fin (u / 2) × Fin 2) ⊕ Fin (u % 2)) →
      ((Fin (u / 2) × Fin 2) ⊕ Fin (u % 2))
  | Sum.inl (i, k) =>
      Sum.inl (i, if ξ i then (if k = 0 then (1 : Fin 2) else 0) else k)
  | Sum.inr t => Sum.inr t

lemma tauAux_invol (u : ℕ) (ξ : Fin (u / 2) → Bool) :
    Function.Involutive (tauAux u ξ) := by
  intro x
  rcases x with ⟨i, k⟩ | t
  · dsimp only [tauAux]
    by_cases h : ξ i = true
    · simp only [h, if_true]
      fin_cases k <;> simp
    · simp [h]
  · simp [tauAux]

noncomputable def tauEquiv (u : ℕ) (ξ : Fin (u / 2) → Bool) :
    Equiv.Perm (Fin u) :=
  (blockEquiv u).trans
    ((Equiv.ofBijective (tauAux u ξ) (tauAux_invol u ξ).bijective).trans
      (blockEquiv u).symm)

lemma tauEquiv_block (u : ℕ) (ξ : Fin (u / 2) → Bool)
    (i : Fin (u / 2)) (k : Fin 2) :
    tauEquiv u ξ ((blockEquiv u).symm (Sum.inl (i, k))) =
      (blockEquiv u).symm (Sum.inl (i, if ξ i then (if k = 0 then (1 : Fin 2) else 0) else k)) := by
  simp [tauEquiv, Equiv.trans_apply, tauAux]

lemma tauEquiv_pos0 (u : ℕ) (ξ : Fin (u / 2) → Bool) (i : Fin (u / 2)) :
    tauEquiv u ξ (pos0 i) =
      if ξ i then pos1 i else pos0 i := by
  rw [← blockEquiv_symm_pos0 u i, tauEquiv_block]
  by_cases h : ξ i = true
  · simp [h, blockEquiv_symm_pos1]
  · have hf : ξ i = false := by cases hb : ξ i <;> simp_all
    simp [hf, blockEquiv_symm_pos0]

lemma tauEquiv_pos1 (u : ℕ) (ξ : Fin (u / 2) → Bool) (i : Fin (u / 2)) :
    tauEquiv u ξ (pos1 i) =
      if ξ i then pos0 i else pos1 i := by
  rw [← blockEquiv_symm_pos1 u i, tauEquiv_block]
  by_cases h : ξ i = true
  · simp [h, blockEquiv_symm_pos0]
  · have hf : ξ i = false := by cases hb : ξ i <;> simp_all
    simp [hf, blockEquiv_symm_pos1]

lemma sum_tau_eq {u : ℕ} (X Y : Fin u → ℝ)
    (π π' : Equiv.Perm (Fin u)) (ξ : Fin (u / 2) → Bool) :
    (∑ j : Fin u, X (π j) * Y (π' (tauEquiv u ξ j))) =
      (∑ j : Fin u, X (π j) * Y (π' j)) -
        ∑ i : Fin (u / 2), (if ξ i then wPair X Y π π' i else 0) := by
  classical
  have hsplit : ∀ f : Fin u → ℝ,
      (∑ j : Fin u, f j) =
        ∑ i : Fin (u / 2), (f (pos0 i) + f (pos1 i)) +
          ∑ t : Fin (u % 2), f ((blockEquiv u).symm (Sum.inr t)) := by
    intro f
    rw [← Equiv.sum_comp (blockEquiv u).symm f]
    rw [Fintype.sum_sum_type]
    congr 1
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_two]
    simp [blockEquiv_symm_pos0, blockEquiv_symm_pos1]
  have hL := hsplit (fun j => X (π j) * Y (π' (tauEquiv u ξ j)))
  have hR0 := hsplit (fun j => X (π j) * Y (π' j))
  have hrem : (∑ t : Fin (u % 2),
        X (π ((blockEquiv u).symm (Sum.inr t))) *
          Y (π' (tauEquiv u ξ ((blockEquiv u).symm (Sum.inr t))))) =
      ∑ t : Fin (u % 2),
        X (π ((blockEquiv u).symm (Sum.inr t))) *
          Y (π' ((blockEquiv u).symm (Sum.inr t))) := by
    apply Finset.sum_congr rfl
    intro t _
    have ht : tauEquiv u ξ ((blockEquiv u).symm (Sum.inr t)) =
        (blockEquiv u).symm (Sum.inr t) := by
      simp [tauEquiv, Equiv.trans_apply, tauAux]
    rw [ht]
  have hpair : ∀ i : Fin (u / 2),
      (X (π (pos0 i)) * Y (π' (tauEquiv u ξ (pos0 i))) +
          X (π (pos1 i)) * Y (π' (tauEquiv u ξ (pos1 i)))) -
        (X (π (pos0 i)) * Y (π' (pos0 i)) +
          X (π (pos1 i)) * Y (π' (pos1 i))) =
      -(if ξ i then wPair X Y π π' i else 0) := by
    intro i
    by_cases h : ξ i = true
    · rw [if_pos h]
      simp only [tauEquiv_pos0, tauEquiv_pos1, h, if_true]
      unfold wPair
      ring
    · have hf : ξ i = false := by cases hb : ξ i <;> simp_all
      rw [if_neg h]
      simp only [tauEquiv_pos0, tauEquiv_pos1, hf]
      norm_num
  rw [hL, hR0]
  have hsub : (∑ i : Fin (u / 2),
        (X (π (pos0 i)) * Y (π' (tauEquiv u ξ (pos0 i))) +
          X (π (pos1 i)) * Y (π' (tauEquiv u ξ (pos1 i))))) =
      (∑ i : Fin (u / 2),
        (X (π (pos0 i)) * Y (π' (pos0 i)) +
          X (π (pos1 i)) * Y (π' (pos1 i)))) -
        ∑ i : Fin (u / 2), (if ξ i then wPair X Y π π' i else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := hpair i
    linarith
  rw [hsub, hrem]
  ring

lemma sum_tau_eq_permSum {u : ℕ} (X Y : Fin u → ℝ)
    (π π' : Equiv.Perm (Fin u)) (ξ : Fin (u / 2) → Bool) :
    (∑ j : Fin u, X (π j) * Y (π' (tauEquiv u ξ j))) =
      permSum X Y (π.symm.trans ((tauEquiv u ξ).trans π')) := by
  classical
  unfold permSum
  rw [← Equiv.sum_comp π (fun k : Fin u => X k * Y ((π.symm.trans ((tauEquiv u ξ).trans π')) k))]
  apply Finset.sum_congr rfl
  intro j _
  simp [Equiv.trans_apply]

lemma permAtomProb_eq_avg_tau {u : ℕ} (X Y : Fin u → ℝ) (x : ℝ) :
    permAtomProb X Y x =
      (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u),
        ∑ ξ : Fin (u / 2) → Bool,
          (if (∑ j : Fin u, X (π j) * Y (π' (tauEquiv u ξ j))) = x then (1 : ℝ) else 0))
      / ((Nat.factorial u : ℝ) ^ 2 * (2 : ℝ) ^ (u / 2)) := by
  classical
  let M : ℝ := ∑ σ : Equiv.Perm (Fin u),
    (if permSum X Y σ = x then (1 : ℝ) else 0)
  have hM : M = (Nat.factorial u : ℝ) * permAtomProb X Y x := by
    unfold permAtomProb
    have hcardR : ((Finset.univ.filter fun π : Equiv.Perm (Fin u) => permSum X Y π = x).card : ℝ) = M := by
      rw [Finset.card_filter]
      simp [M]
    rw [hcardR]
    have hfac : (Nat.factorial u : ℝ) ≠ 0 := by positivity
    field_simp [hfac]
  have hfix : ∀ (ξ : Fin (u / 2) → Bool) (π : Equiv.Perm (Fin u)),
      (∑ π' : Equiv.Perm (Fin u),
        (if (∑ j : Fin u, X (π j) * Y (π' (tauEquiv u ξ j))) = x then (1 : ℝ) else 0))
      = M := by
    intro ξ π
    let τ := tauEquiv u ξ
    let f : Equiv.Perm (Fin u) → Equiv.Perm (Fin u) :=
      fun π' => π.symm.trans (τ.trans π')
    let g : Equiv.Perm (Fin u) → Equiv.Perm (Fin u) :=
      fun σ => τ.symm.trans (π.trans σ)
    have hfg : Function.LeftInverse g f := by
      intro π'
      simp only [f, g]
      ext a
      simp [Equiv.trans_apply]
    have hgf : Function.RightInverse g f := by
      intro σ
      simp only [f, g]
      ext a
      simp [Equiv.trans_apply]
    let e : Equiv.Perm (Fin u) ≃ Equiv.Perm (Fin u) :=
      { toFun := f, invFun := g, left_inv := hfg, right_inv := hgf }
    let gfun : Equiv.Perm (Fin u) → ℝ :=
      fun σ => if permSum X Y σ = x then (1 : ℝ) else 0
    calc (∑ π' : Equiv.Perm (Fin u),
        (if (∑ j : Fin u, X (π j) * Y (π' (tauEquiv u ξ j))) = x then (1 : ℝ) else 0))
        = ∑ π' : Equiv.Perm (Fin u), gfun (e π') := by
          apply Finset.sum_congr rfl
          intro π' _
          change (if (∑ j : Fin u, X (π j) * Y (π' (tauEquiv u ξ j))) = x then (1 : ℝ) else 0)
            = (if permSum X Y (f π') = x then (1 : ℝ) else 0)
          rw [sum_tau_eq_permSum]
        _ = ∑ σ : Equiv.Perm (Fin u), gfun σ := Equiv.sum_comp e gfun
        _ = M := by rfl
  have hstep1 : (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u),
        ∑ ξ : Fin (u / 2) → Bool,
          (if (∑ j : Fin u, X (π j) * Y (π' (tauEquiv u ξ j))) = x then (1 : ℝ) else 0))
      = ∑ π : Equiv.Perm (Fin u), ∑ ξ : Fin (u / 2) → Bool,
          (∑ π' : Equiv.Perm (Fin u),
            (if (∑ j : Fin u, X (π j) * Y (π' (tauEquiv u ξ j))) = x then (1 : ℝ) else 0)) := by
    apply Finset.sum_congr rfl
    intro π _
    rw [Finset.sum_comm]
  have hstep2 : (∑ π : Equiv.Perm (Fin u), ∑ ξ : Fin (u / 2) → Bool,
          (∑ π' : Equiv.Perm (Fin u),
            (if (∑ j : Fin u, X (π j) * Y (π' (tauEquiv u ξ j))) = x then (1 : ℝ) else 0)))
      = (Nat.factorial u : ℝ) * (2 : ℝ) ^ (u / 2) * M := by
    calc (∑ π : Equiv.Perm (Fin u), ∑ ξ : Fin (u / 2) → Bool,
          (∑ π' : Equiv.Perm (Fin u),
            (if (∑ j : Fin u, X (π j) * Y (π' (tauEquiv u ξ j))) = x then (1 : ℝ) else 0)))
        = ∑ π : Equiv.Perm (Fin u), ∑ ξ : Fin (u / 2) → Bool, M := by
          apply Finset.sum_congr rfl
          intro π _
          apply Finset.sum_congr rfl
          intro ξ _
          exact hfix ξ π
      _ = (∑ π : Equiv.Perm (Fin u), (2 : ℝ) ^ (u / 2) * M) := by
          apply Finset.sum_congr rfl
          intro π _
          rw [Finset.sum_const]
          have hcardξ : (Finset.univ : Finset (Fin (u / 2) → Bool)).card = 2 ^ (u / 2) := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          rw [hcardξ]
          simp [nsmul_eq_mul]
      _ = (Nat.factorial u : ℝ) * (2 : ℝ) ^ (u / 2) * M := by
          rw [Finset.sum_const]
          have hcardπ : (Finset.univ : Finset (Equiv.Perm (Fin u))).card = Nat.factorial u := by
            rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          rw [hcardπ]
          simp [nsmul_eq_mul]
          ring
  have htotal : (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u),
        ∑ ξ : Fin (u / 2) → Bool,
          (if (∑ j : Fin u, X (π j) * Y (π' (tauEquiv u ξ j))) = x then (1 : ℝ) else 0))
      = (Nat.factorial u : ℝ) ^ 2 * (2 : ℝ) ^ (u / 2) * permAtomProb X Y x := by
    rw [hstep1, hstep2, hM]
    ring
  rw [htotal]
  have hden : ((Nat.factorial u : ℝ) ^ 2 * (2 : ℝ) ^ (u / 2)) ≠ 0 := by positivity
  field_simp [hden]



noncomputable def avgPair {u : ℕ}
    (F : Equiv.Perm (Fin u) → Equiv.Perm (Fin u) → ℝ) : ℝ :=
  (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u), F π π') /
    ((Nat.factorial u : ℝ) ^ 2)

lemma exists_perm_bool_comp {u : ℕ} (c g : Fin u → Bool)
    (hcard : (Finset.univ.filter fun j : Fin u => c j = true).card =
             (Finset.univ.filter fun j : Fin u => g j = true).card) :
    ∃ σ : Equiv.Perm (Fin u), ∀ j, c (σ j) = g j := by
  classical
  let p : Fin u → Prop := fun j => g j = true
  let q : Fin u → Prop := fun j => c j = true
  have hpc : Fintype.card {j : Fin u // p j} = Fintype.card {j : Fin u // q j} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hcard.symm
  have hnot : Fintype.card {j : Fin u // ¬ p j} = Fintype.card {j : Fin u // ¬ q j} := by
    rw [Fintype.card_subtype_compl p, Fintype.card_subtype_compl q, hpc]
  let eT : {j : Fin u // p j} ≃ {j : Fin u // q j} := Fintype.equivOfCardEq hpc
  let eF : {j : Fin u // ¬ p j} ≃ {j : Fin u // ¬ q j} := Fintype.equivOfCardEq hnot
  let sumP : {j : Fin u // p j} ⊕ {j : Fin u // ¬ p j} ≃ Fin u :=
    Equiv.sumCompl p
  let sumQ : {j : Fin u // q j} ⊕ {j : Fin u // ¬ q j} ≃ Fin u :=
    Equiv.sumCompl q
  let σ : Equiv.Perm (Fin u) :=
    sumP.symm.trans ((Equiv.sumCongr eT eF).trans sumQ)
  refine ⟨σ, ?_⟩
  intro j
  by_cases hj : g j = true
  · have hsum : sumP.symm j = Sum.inl (⟨j, hj⟩ : {j : Fin u // p j}) := by
      apply sumP.injective
      rw [Equiv.apply_symm_apply]
      rw [Equiv.sumCompl_apply_inl]
    have hσ : σ j = (eT ⟨j, hj⟩).val := by
      dsimp [σ]
      rw [hsum]
      simp [Equiv.sumCongr_apply, sumQ, Equiv.sumCompl_apply_inl]
    rw [hσ, hj]
    exact (eT ⟨j, hj⟩).2
  · have hgfalse : g j = false := by cases h : g j <;> simp_all
    have hnotp : ¬ p j := by simp [p, hgfalse]
    have hsum : sumP.symm j = Sum.inr (⟨j, hnotp⟩ : {j : Fin u // ¬ p j}) := by
      apply sumP.injective
      rw [Equiv.apply_symm_apply]
      rw [Equiv.sumCompl_apply_inr]
    have hσ : σ j = (eF ⟨j, hnotp⟩).val := by
      dsimp [σ]
      rw [hsum]
      simp [Equiv.sumCongr_apply, sumQ, Equiv.sumCompl_apply_inr]
    rw [hσ, hgfalse]
    have hnc : ¬ c (eF ⟨j, hnotp⟩).val = true := (eF ⟨j, hnotp⟩).2
    cases h : c (eF ⟨j, hnotp⟩).val <;> simp_all

lemma card_boolSeq (u k : ℕ) :
    ((Finset.univ : Finset (Fin u → Bool)).filter fun g =>
      (Finset.univ.filter fun j : Fin u => g j = true).card = k).card =
      Nat.choose u k := by
  classical
  let S : Finset (Fin u → Bool) := (Finset.univ).filter fun g =>
    (Finset.univ.filter fun j : Fin u => g j = true).card = k
  let T : Finset (Finset (Fin u)) := (Finset.univ : Finset (Fin u)).powersetCard k
  have hTcard : T.card = Nat.choose u k := by
    dsimp [T]
    rw [Finset.card_powersetCard]
    simp
  rw [← hTcard]
  refine Finset.card_bij (fun g _ => (Finset.univ : Finset (Fin u)).filter fun j => g j = true) ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter] at hg
    dsimp [T]
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hg.2⟩
  · intro g1 _ g2 _ h
    funext j
    have hmem : j ∈ (Finset.univ : Finset (Fin u)).filter (fun j => g1 j = true) ↔
        j ∈ (Finset.univ : Finset (Fin u)).filter (fun j => g2 j = true) := by
      rw [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases h1 : g1 j <;> cases h2 : g2 j <;> simp_all
  · intro A hA
    rw [Finset.mem_powersetCard] at hA
    let g : Fin u → Bool := fun j => if j ∈ A then true else false
    refine ⟨g, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hf : (Finset.univ.filter fun j : Fin u => g j = true) = A := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp [g]
      rw [hf]
      exact hA.2
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp [g]

lemma card_filter_comp_true {u : ℕ} (c : Fin u → Bool) (π : Equiv.Perm (Fin u)) :
    (Finset.univ.filter fun j : Fin u => c (π j) = true).card =
      (Finset.univ.filter fun i : Fin u => c i = true).card := by
  classical
  have hset : (Finset.univ.filter fun j : Fin u => c (π j) = true) =
      (Finset.univ.filter fun i : Fin u => c i = true).image π.symm := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨π j, h, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      simpa using hi
  rw [hset, Finset.card_image_of_injective _ π.symm.injective]

lemma boolSeq_mem_of_comp {u : ℕ} (c : Fin u → Bool) (π : Equiv.Perm (Fin u)) :
    (fun j : Fin u => c (π j)) ∈
      ((Finset.univ : Finset (Fin u → Bool)).filter fun g =>
        (Finset.univ.filter fun j : Fin u => g j = true).card =
          (Finset.univ.filter fun j : Fin u => c j = true).card) := by
  classical
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  exact card_filter_comp_true c π

lemma exists_perm_comp_of_mem {u : ℕ} (c g : Fin u → Bool)
    (hg : g ∈ ((Finset.univ : Finset (Fin u → Bool)).filter fun g =>
        (Finset.univ.filter fun j : Fin u => g j = true).card =
          (Finset.univ.filter fun j : Fin u => c j = true).card)) :
    ∃ σ : Equiv.Perm (Fin u), ∀ j, c (σ j) = g j := by
  rw [Finset.mem_filter] at hg
  exact exists_perm_bool_comp c g hg.2.symm

lemma perm_comp_fiber_card_eq {u : ℕ} (c g1 g2 : Fin u → Bool)
    (h1 : (Finset.univ.filter fun j : Fin u => g1 j = true).card =
      (Finset.univ.filter fun j : Fin u => c j = true).card)
    (h2 : (Finset.univ.filter fun j : Fin u => g2 j = true).card =
      (Finset.univ.filter fun j : Fin u => c j = true).card) :
    ((Finset.univ : Finset (Equiv.Perm (Fin u))).filter fun π =>
        ∀ j, c (π j) = g1 j).card =
    ((Finset.univ : Finset (Equiv.Perm (Fin u))).filter fun π =>
        ∀ j, c (π j) = g2 j).card := by
  classical
  obtain ⟨σ1, hσ1⟩ := exists_perm_bool_comp c g1 h1.symm
  obtain ⟨σ2, hσ2⟩ := exists_perm_bool_comp c g2 h2.symm
  let ρ : Equiv.Perm (Fin u) := σ2.trans σ1.symm
  have hρ : ∀ j, g1 (ρ j) = g2 j := by
    intro j
    have h1j : σ1 (ρ j) = σ2 j := by
      dsimp [ρ]
      simp
    calc g1 (ρ j) = c (σ1 (ρ j)) := (hσ1 (ρ j)).symm
      _ = c (σ2 j) := by rw [h1j]
      _ = g2 j := hσ2 j
  refine Finset.card_bij (fun π _ => ρ.trans π) ?_ ?_ ?_
  · intro π hπ
    rw [Finset.mem_filter] at hπ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    intro j
    have hπj : c (π (ρ j)) = g1 (ρ j) := hπ.2 (ρ j)
    rw [Equiv.trans_apply, hπj, hρ j]
  · intro π1 _ π2 _ h
    apply Equiv.ext
    intro j
    have h' : (ρ.trans π1) (ρ.symm j) = (ρ.trans π2) (ρ.symm j) :=
      congrFun (congrArg (fun e : Equiv.Perm (Fin u) => (e : Fin u → Fin u)) h) (ρ.symm j)
    simpa [Equiv.trans_apply] using h'
  · intro π2 hπ2
    rw [Finset.mem_filter] at hπ2
    refine ⟨ρ.symm.trans π2, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro j
      have hπ2j : c (π2 (ρ.symm j)) = g2 (ρ.symm j) := hπ2.2 (ρ.symm j)
      have hg1 : g2 (ρ.symm j) = g1 j := by
        have := hρ (ρ.symm j)
        simpa using this.symm
      simp only [Equiv.trans_apply]
      rw [hπ2j, hg1]
    · ext j
      simp [Equiv.trans_apply]

lemma sum_perm_comp_coloring {u : ℕ} (c : Fin u → Bool)
    (F : (Fin u → Bool) → ℝ) :
    (∑ π : Equiv.Perm (Fin u), F (fun j => c (π j))) =
      ((Nat.factorial u : ℝ) /
        (Nat.choose u (Finset.univ.filter fun j : Fin u => c j = true).card : ℝ)) *
        ∑ g ∈ ((Finset.univ : Finset (Fin u → Bool)).filter fun g =>
          (Finset.univ.filter fun j : Fin u => g j = true).card =
            (Finset.univ.filter fun j : Fin u => c j = true).card), F g := by
  classical
  let k : ℕ := (Finset.univ.filter fun j : Fin u => c j = true).card
  let B : Finset (Fin u → Bool) := (Finset.univ : Finset (Fin u → Bool)).filter fun g =>
    (Finset.univ.filter fun j : Fin u => g j = true).card = k
  have hBcard : B.card = Nat.choose u k := by
    dsimp [B, k]
    exact card_boolSeq u k
  let fiber : (Fin u → Bool) → Finset (Equiv.Perm (Fin u)) := fun g =>
    (Finset.univ : Finset (Equiv.Perm (Fin u))).filter fun π =>
      ∀ j, c (π j) = g j
  have hfiber_const : ∀ g ∈ B, (fiber g).card = (fiber c).card := by
    intro g hg
    rw [Finset.mem_filter] at hg
    dsimp [fiber]
    exact perm_comp_fiber_card_eq c g c hg.2 rfl
  have hdecomp_gen : ∀ (H : (Fin u → Bool) → ℝ),
      (∑ π : Equiv.Perm (Fin u), H (fun j => c (π j))) =
        ∑ g ∈ B, (fiber g).card * H g := by
    intro H
    have hmap : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin u))),
        (fun j => c (π j)) ∈ B := by
      intro π _
      exact boolSeq_mem_of_comp c π
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun π => H (fun j => c (π j)))]
    apply Finset.sum_congr rfl
    intro g hg
    have hfil : ((Finset.univ : Finset (Equiv.Perm (Fin u))).filter fun π =>
        (fun j => c (π j)) = g) = fiber g := by
      apply Finset.filter_congr
      intro π _
      exact funext_iff
    rw [hfil]
    have hconst : ∀ π ∈ fiber g, H (fun j => c (π j)) = H g := by
      intro π hπ
      have hπg : (fun j => c (π j)) = g := by
        funext j
        exact (Finset.mem_filter.mp hπ).2 j
      rw [hπg]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hCsum : (∑ g ∈ B, (fiber g).card * F g) =
      ((fiber c).card : ℝ) * ∑ g ∈ B, F g := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    rw [hfiber_const g hg]
  have hfact : ((Nat.factorial u : ℝ)) = ((fiber c).card : ℝ) * (B.card : ℝ) := by
    have h := hdecomp_gen (fun _ => (1 : ℝ))
    have h1 : (∑ π : Equiv.Perm (Fin u), (fun _ : Fin u → Bool => (1 : ℝ)) (fun j => c (π j))) =
        (Nat.factorial u : ℝ) := by
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      simp
    have h2 : (∑ g ∈ B, ((fiber g).card : ℝ) * (fun _ : Fin u → Bool => (1 : ℝ)) g) =
        ((fiber c).card : ℝ) * (B.card : ℝ) := by
      have : ∀ g ∈ B, ((fiber g).card : ℝ) * (fun _ : Fin u → Bool => (1 : ℝ)) g =
          ((fiber c).card : ℝ) := by
        intro g hg
        simp only [mul_one]
        rw [hfiber_const g hg]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h1] at h
    rw [h2] at h
    exact h
  have hBne : (B.card : ℝ) ≠ 0 := by
    have hpos : 0 < B.card := by
      rw [hBcard]
      apply Nat.choose_pos
      dsimp [k]
      exact le_trans (Finset.card_le_univ _) (by simp)
    exact_mod_cast hpos.ne'
  have hC0eq : ((fiber c).card : ℝ) =
      (Nat.factorial u : ℝ) / (Nat.choose u k : ℝ) := by
    rw [← hBcard]
    rw [eq_div_iff hBne]
    linarith [hfact]
  calc (∑ π : Equiv.Perm (Fin u), F (fun j => c (π j)))
      = ((fiber c).card : ℝ) * ∑ g ∈ B, F g := by
        rw [hdecomp_gen F, hCsum]
    _ = ((Nat.factorial u : ℝ) / (Nat.choose u k : ℝ)) * ∑ g ∈ B, F g := by
        rw [hC0eq]

lemma card_pairBool_filter {u kS kT : ℕ}
    (P : (Fin u → Bool × Bool) → Prop) [DecidablePred P] :
    ((((Finset.univ : Finset (Fin u → Bool)).filter fun g =>
        (Finset.univ.filter fun j : Fin u => g j = true).card = kS) ×ˢ
      ((Finset.univ : Finset (Fin u → Bool)).filter fun h =>
        (Finset.univ.filter fun j : Fin u => h j = true).card = kT)).filter
        fun p => P (fun j => (p.1 j, p.2 j))).card =
    ((Finset.univ : Finset (Fin u → Bool × Bool)).filter fun f =>
        (Finset.univ.filter fun j : Fin u => (f j).1 = true).card = kS ∧
        (Finset.univ.filter fun j : Fin u => (f j).2 = true).card = kT ∧ P f).card := by
  classical
  let BS : Finset (Fin u → Bool) := (Finset.univ).filter fun g =>
    (Finset.univ.filter fun j : Fin u => g j = true).card = kS
  let BT : Finset (Fin u → Bool) := (Finset.univ).filter fun h =>
    (Finset.univ.filter fun j : Fin u => h j = true).card = kT
  let L : Finset ((Fin u → Bool) × (Fin u → Bool)) :=
    (BS ×ˢ BT).filter fun p => P (fun j => (p.1 j, p.2 j))
  let R : Finset (Fin u → Bool × Bool) :=
    (Finset.univ).filter fun f =>
      (Finset.univ.filter fun j : Fin u => (f j).1 = true).card = kS ∧
      (Finset.univ.filter fun j : Fin u => (f j).2 = true).card = kT ∧ P f
  change L.card = R.card
  refine Finset.card_bij (fun p _ => fun j : Fin u => (p.1 j, p.2 j)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_filter]
    obtain ⟨hpProd, hP⟩ := hp
    rw [Finset.mem_product] at hpProd
    refine ⟨Finset.mem_univ _, ?_, ?_, hP⟩
    · have hp1 : p.1 ∈ BS := hpProd.1
      change (Finset.univ.filter fun j : Fin u => p.1 j = true).card = kS
      exact (Finset.mem_filter.mp hp1).2
    · have hp2 : p.2 ∈ BT := hpProd.2
      change (Finset.univ.filter fun j : Fin u => p.2 j = true).card = kT
      exact (Finset.mem_filter.mp hp2).2
  · intro p1 _ p2 _ h
    apply Prod.ext
    · funext j
      have := congrFun h j
      exact congrArg Prod.fst this
    · funext j
      have := congrFun h j
      exact congrArg Prod.snd this
  · intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨-, hc1, hc2, hP⟩ := hf
    let p : (Fin u → Bool) × (Fin u → Bool) :=
      (fun j => (f j).1, fun j => (f j).2)
    have hp1 : p.1 ∈ BS := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa [p] using hc1⟩
    have hp2 : p.2 ∈ BT := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa [p] using hc2⟩
    have hPp : P (fun j => (p.1 j, p.2 j)) := by
      have hfun : (fun j : Fin u => (p.1 j, p.2 j)) = f := by
        funext j; rfl
      rw [hfun]; exact hP
    refine ⟨p, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, hPp⟩
    · funext j; rfl

lemma avgPair_coloring_bad_le {u : ℕ} (hu : 2 ≤ u) (cX cY : Fin u → Bool)
    (hkS0 : 0 < (Finset.univ.filter fun j : Fin u => cX j = true).card)
    (hkSN : (Finset.univ.filter fun j : Fin u => cX j = true).card < u)
    (hkT0 : 0 < (Finset.univ.filter fun j : Fin u => cY j = true).card)
    (hkTN : (Finset.univ.filter fun j : Fin u => cY j = true).card < u)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    avgPair (fun π π' =>
      if (blockActCount (fun j : Fin u => (cX (π j), cY (π' j))) : ℝ) ≤
        (1 - δ) * (pairRho u
          (Finset.univ.filter fun j : Fin u => cX j = true).card
          (Finset.univ.filter fun j : Fin u => cY j = true).card *
          ((u / 2 : ℕ) : ℝ))
      then (1 : ℝ) else 0) ≤
    ((u : ℝ) + 1) ^ 2 *
      Real.exp (-(δ ^ 2 * (pairRho u
        (Finset.univ.filter fun j : Fin u => cX j = true).card
        (Finset.univ.filter fun j : Fin u => cY j = true).card *
        ((u / 2 : ℕ) : ℝ)) / 2)) := by
  classical
  let kS : ℕ := (Finset.univ.filter fun j : Fin u => cX j = true).card
  let kT : ℕ := (Finset.univ.filter fun j : Fin u => cY j = true).card
  let BS : Finset (Fin u → Bool) := (Finset.univ).filter fun g =>
    (Finset.univ.filter fun j : Fin u => g j = true).card = kS
  let BT : Finset (Fin u → Bool) := (Finset.univ).filter fun h =>
    (Finset.univ.filter fun j : Fin u => h j = true).card = kT
  let P : (Fin u → Bool × Bool) → Prop := fun f =>
    (blockActCount f : ℝ) ≤ (1 - δ) * (pairRho u kS kT * ((u / 2 : ℕ) : ℝ))
  let NS : ℕ := Nat.choose u kS
  let NT : ℕ := Nat.choose u kT
  have hNSpos : (0 : ℝ) < (NS : ℝ) := by
    dsimp [NS]
    exact_mod_cast Nat.choose_pos hkSN.le
  have hNTpos : (0 : ℝ) < (NT : ℝ) := by
    dsimp [NT]
    exact_mod_cast Nat.choose_pos hkTN.le
  have hBS : BS = (Finset.univ : Finset (Fin u → Bool)).filter fun g =>
      (Finset.univ.filter fun j : Fin u => g j = true).card =
        (Finset.univ.filter fun j : Fin u => cX j = true).card := rfl
  have hBT : BT = (Finset.univ : Finset (Fin u → Bool)).filter fun h =>
      (Finset.univ.filter fun j : Fin u => h j = true).card =
        (Finset.univ.filter fun j : Fin u => cY j = true).card := rfl
  -- sum factorization
  have hsum1 : ∀ π : Equiv.Perm (Fin u),
      (∑ π' : Equiv.Perm (Fin u),
        (if P (fun j : Fin u => (cX (π j), cY (π' j))) then (1 : ℝ) else 0)) =
      ((Nat.factorial u : ℝ) / (NT : ℝ)) *
        ∑ h ∈ BT, (if P (fun j : Fin u => (cX (π j), h j)) then (1 : ℝ) else 0) := by
    intro π
    have h := sum_perm_comp_coloring cY
      (fun h : Fin u → Bool => if P (fun j : Fin u => (cX (π j), h j)) then (1 : ℝ) else 0)
    -- h has denominator choose with count cY and sum over filter with equality to count cY
    simpa [NT, kT, BT, hBT, P] using h
  have hstep1 : (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u),
        (if P (fun j : Fin u => (cX (π j), cY (π' j))) then (1 : ℝ) else 0)) =
      ((Nat.factorial u : ℝ) / (NT : ℝ)) *
        ∑ π : Equiv.Perm (Fin u), ∑ h ∈ BT,
          (if P (fun j : Fin u => (cX (π j), h j)) then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    exact hsum1 π
  have hsum2 : ∀ h : Fin u → Bool,
      (∑ π : Equiv.Perm (Fin u),
        (if P (fun j : Fin u => (cX (π j), h j)) then (1 : ℝ) else 0)) =
      ((Nat.factorial u : ℝ) / (NS : ℝ)) *
        ∑ g ∈ BS, (if P (fun j : Fin u => (g j, h j)) then (1 : ℝ) else 0) := by
    intro h
    have := sum_perm_comp_coloring cX
      (fun g : Fin u → Bool => if P (fun j : Fin u => (g j, h j)) then (1 : ℝ) else 0)
    simpa [NS, kS, BS, hBS, P] using this
  have hstep2 : (∑ π : Equiv.Perm (Fin u), ∑ h ∈ BT,
        (if P (fun j : Fin u => (cX (π j), h j)) then (1 : ℝ) else 0)) =
      ((Nat.factorial u : ℝ) / (NS : ℝ)) *
        ∑ h ∈ BT, ∑ g ∈ BS,
          (if P (fun j : Fin u => (g j, h j)) then (1 : ℝ) else 0) := by
    calc (∑ π : Equiv.Perm (Fin u), ∑ h ∈ BT,
          (if P (fun j : Fin u => (cX (π j), h j)) then (1 : ℝ) else 0))
        = ∑ h ∈ BT, ∑ π : Equiv.Perm (Fin u),
            (if P (fun j : Fin u => (cX (π j), h j)) then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
      _ = ∑ h ∈ BT, ((Nat.factorial u : ℝ) / (NS : ℝ)) *
            ∑ g ∈ BS, (if P (fun j : Fin u => (g j, h j)) then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro h _
          exact hsum2 h
      _ = ((Nat.factorial u : ℝ) / (NS : ℝ)) *
            ∑ h ∈ BT, ∑ g ∈ BS,
              (if P (fun j : Fin u => (g j, h j)) then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
  have hsumcard : (∑ h ∈ BT, ∑ g ∈ BS,
        (if P (fun j : Fin u => (g j, h j)) then (1 : ℝ) else 0)) =
      ((((BS ×ˢ BT).filter fun p => P (fun j => (p.1 j, p.2 j))).card : ℝ)) := by
    rw [Finset.sum_comm]
    let Q : ((Fin u → Bool) × (Fin u → Bool)) → ℝ := fun p =>
      if P (fun j => (p.1 j, p.2 j)) then (1 : ℝ) else 0
    have hprod : (∑ g ∈ BS, ∑ h ∈ BT, Q (g, h)) = ∑ p ∈ BS ×ˢ BT, Q p :=
      (Finset.sum_product BS BT Q).symm
    change (∑ g ∈ BS, ∑ h ∈ BT, Q (g, h)) = _
    rw [hprod]
    have h : ((((BS ×ˢ BT).filter fun p => P (fun j => (p.1 j, p.2 j))).card : ℝ)) =
        ∑ p ∈ BS ×ˢ BT, (if P (fun j => (p.1 j, p.2 j)) then (1 : ℝ) else 0) := by
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [h]
  have hcardF : ((((BS ×ˢ BT).filter fun p => P (fun j => (p.1 j, p.2 j))).card : ℝ)) =
      (((Finset.univ : Finset (Fin u → Bool × Bool)).filter fun f =>
        (Finset.univ.filter fun j : Fin u => (f j).1 = true).card = kS ∧
        (Finset.univ.filter fun j : Fin u => (f j).2 = true).card = kT ∧ P f).card : ℝ) := by
    rw [card_pairBool_filter (kS := kS) (kT := kT) (P := P)]
  have hsumTotal : (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u),
        (if P (fun j : Fin u => (cX (π j), cY (π' j))) then (1 : ℝ) else 0)) =
      (((Nat.factorial u : ℝ) / (NT : ℝ)) *
        ((Nat.factorial u : ℝ) / (NS : ℝ))) *
      (((Finset.univ : Finset (Fin u → Bool × Bool)).filter fun f =>
        (Finset.univ.filter fun j : Fin u => (f j).1 = true).card = kS ∧
        (Finset.univ.filter fun j : Fin u => (f j).2 = true).card = kT ∧ P f).card : ℝ) := by
    rw [hstep1, hstep2, hsumcard, hcardF]
    ring
  have hfac_pos : (0 : ℝ) < (Nat.factorial u : ℝ) := by positivity
  have hfac_ne : (Nat.factorial u : ℝ) ≠ 0 := hfac_pos.ne'
  have htmp := pairchernoff_core u hu kS kT hkS0 hkSN hkT0 hkTN δ hδ0 hδ1
  have hfrac_eq : ((((Finset.univ : Finset (Fin u → Bool × Bool)).filter fun f =>
        (Finset.univ.filter fun j : Fin u => (f j).1 = true).card = kS ∧
        (Finset.univ.filter fun j : Fin u => (f j).2 = true).card = kT ∧ P f).card : ℝ) /
        ((Nat.choose u kS : ℝ) * (Nat.choose u kT : ℝ))) =
      ((((Finset.univ : Finset (Fin u → Bool × Bool)).filter fun f =>
        (Finset.univ.filter fun j : Fin u => (f j).1 = true).card = kS ∧
        (Finset.univ.filter fun j : Fin u => (f j).2 = true).card = kT ∧ P f).card : ℝ) /
        ((NS : ℝ) * (NT : ℝ))) := by
    dsimp [NS, NT]
  -- rewrite goal using division factorization
  have hgoal_eq : (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u),
        (if P (fun j : Fin u => (cX (π j), cY (π' j))) then (1 : ℝ) else 0)) /
      ((Nat.factorial u : ℝ) ^ 2) =
      ((((Finset.univ : Finset (Fin u → Bool × Bool)).filter fun f =>
        (Finset.univ.filter fun j : Fin u => (f j).1 = true).card = kS ∧
        (Finset.univ.filter fun j : Fin u => (f j).2 = true).card = kT ∧ P f).card : ℝ) /
        ((Nat.choose u kS : ℝ) * (Nat.choose u kT : ℝ))) := by
    rw [hsumTotal, hfrac_eq]
    field_simp [hfac_ne, hNSpos.ne', hNTpos.ne']
  have hgoal_eq2 :
      (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u),
        (if (blockActCount (fun j : Fin u => (cX (π j), cY (π' j))) : ℝ) ≤
          (1 - δ) * (pairRho u (Finset.univ.filter fun j : Fin u => cX j = true).card
            (Finset.univ.filter fun j : Fin u => cY j = true).card * ((u / 2 : ℕ) : ℝ))
        then (1 : ℝ) else 0)) / ((Nat.factorial u : ℝ) ^ 2)
      = (((Finset.univ : Finset (Fin u → Bool × Bool)).filter fun f =>
          (Finset.univ.filter fun j : Fin u => (f j).1 = true).card =
            (Finset.univ.filter fun j : Fin u => cX j = true).card ∧
          (Finset.univ.filter fun j : Fin u => (f j).2 = true).card =
            (Finset.univ.filter fun j : Fin u => cY j = true).card ∧
          (blockActCount f : ℝ) ≤ (1 - δ) * (pairRho u
            (Finset.univ.filter fun j : Fin u => cX j = true).card
            (Finset.univ.filter fun j : Fin u => cY j = true).card *
            ((u / 2 : ℕ) : ℝ))).card : ℝ) /
        ((Nat.choose u (Finset.univ.filter fun j : Fin u => cX j = true).card : ℝ) *
          (Nat.choose u (Finset.univ.filter fun j : Fin u => cY j = true).card : ℝ)) := by
    simpa [P, kS, kT, NS, NT] using hgoal_eq
  unfold avgPair
  dsimp only
  refine le_trans (le_of_eq hgoal_eq2) ?_
  simpa [P, kS, kT, NS, NT] using htmp
lemma avgPair_nonneg {u : ℕ}
    (F : Equiv.Perm (Fin u) → Equiv.Perm (Fin u) → ℝ)
    (h0 : ∀ π π', 0 ≤ F π π') : 0 ≤ avgPair F := by
  unfold avgPair
  have hfac : (0 : ℝ) < (Nat.factorial u : ℝ) ^ 2 := by positivity
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro π _
    apply Finset.sum_nonneg
    intro π' _
    exact h0 π π'
  · exact hfac.le

lemma avgPair_mono {u : ℕ}
    (F G : Equiv.Perm (Fin u) → Equiv.Perm (Fin u) → ℝ)
    (h : ∀ π π', F π π' ≤ G π π') : avgPair F ≤ avgPair G := by
  unfold avgPair
  have hfac : (0 : ℝ) < (Nat.factorial u : ℝ) ^ 2 := by positivity
  apply div_le_div_of_nonneg_right _ hfac.le
  apply Finset.sum_le_sum
  intro π _
  apply Finset.sum_le_sum
  intro π' _
  exact h π π'

lemma avgPair_le_one {u : ℕ}
    (F : Equiv.Perm (Fin u) → Equiv.Perm (Fin u) → ℝ)
    (_h0 : ∀ π π', 0 ≤ F π π') (h1 : ∀ π π', F π π' ≤ 1) : avgPair F ≤ 1 := by
  unfold avgPair
  have hfac : (0 : ℝ) < (Nat.factorial u : ℝ) ^ 2 := by positivity
  have hsum : (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u), F π π') ≤
      ∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u), (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro π _
    apply Finset.sum_le_sum
    intro π' _
    exact h1 π π'
  have hsum1 : (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u), (1 : ℝ)) =
      (Nat.factorial u : ℝ) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring
  have hsum2 : (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u), F π π') ≤
      (Nat.factorial u : ℝ) ^ 2 := by
    rw [← hsum1]
    exact hsum
  rw [div_le_one hfac]
  exact hsum2

lemma avgPair_sum {u : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → Equiv.Perm (Fin u) → Equiv.Perm (Fin u) → ℝ) :
    avgPair (fun π π' => ∑ i : ι, F i π π') = ∑ i : ι, avgPair (F i) := by
  classical
  have hswap : (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u),
        ∑ i : ι, F i π π') =
      ∑ i : ι, ∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u), F i π π' := by
    calc (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u), ∑ i : ι, F i π π')
        = ∑ π : Equiv.Perm (Fin u), ∑ i : ι, ∑ π' : Equiv.Perm (Fin u), F i π π' := by
          apply Finset.sum_congr rfl
          intro π _
          rw [Finset.sum_comm]
      _ = ∑ i : ι, ∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u), F i π π' := by
          rw [Finset.sum_comm]
  unfold avgPair
  rw [hswap, Finset.sum_div]
lemma avgPair_smul {u : ℕ} (c : ℝ)
    (F : Equiv.Perm (Fin u) → Equiv.Perm (Fin u) → ℝ) :
    avgPair (fun π π' => c * F π π') = c * avgPair F := by
  unfold avgPair
  dsimp only
  have hsum : (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u), c * F π π') =
      c * (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u), F π π') := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    rw [Finset.mul_sum]
  rw [hsum]
  have hfac : (0 : ℝ) < (Nat.factorial u : ℝ) ^ 2 := by positivity
  field_simp [hfac.ne']

lemma avgPair_add {u : ℕ}
    (F G : Equiv.Perm (Fin u) → Equiv.Perm (Fin u) → ℝ) :
    avgPair (fun π π' => F π π' + G π π') = avgPair F + avgPair G := by
  unfold avgPair
  dsimp only
  have hsum : (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u),
        (F π π' + G π π')) =
      (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u), F π π') +
      (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u), G π π') := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro π _
    exact Finset.sum_add_distrib
  rw [hsum, add_div]

lemma avgPair_congr {u : ℕ}
    {F G : Equiv.Perm (Fin u) → Equiv.Perm (Fin u) → ℝ}
    (h : ∀ π π', F π π' = G π π') : avgPair F = avgPair G := by
  unfold avgPair
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro π' _
  exact h π π'

def zSum {u : ℕ} (X Y : Fin u → ℝ)
    (π π' : Equiv.Perm (Fin u)) : ℝ :=
  ∑ j : Fin u, X (π j) * Y (π' j)


lemma permAtomProb_eq_avg_bern {u : ℕ} (X Y : Fin u → ℝ) (x : ℝ) :
    permAtomProb X Y x =
      avgPair (fun π π' : Equiv.Perm (Fin u) =>
        (1 / (2 : ℝ) ^ (u / 2)) *
          ((Finset.univ.filter fun ξ : Fin (u / 2) → Bool =>
            zSum X Y π π' - (∑ i : Fin (u / 2),
              (if ξ i then wPair X Y π π' i else 0)) = x).card : ℝ)) := by
  classical
  rw [permAtomProb_eq_avg_tau]
  let F : Equiv.Perm (Fin u) → Equiv.Perm (Fin u) → ℝ := fun π π' =>
    (1 / (2 : ℝ) ^ (u / 2)) *
      ((Finset.univ.filter fun ξ : Fin (u / 2) → Bool =>
        zSum X Y π π' - (∑ i : Fin (u / 2),
          (if ξ i then wPair X Y π π' i else 0)) = x).card : ℝ)
  have hinner_card : ∀ (π π' : Equiv.Perm (Fin u)),
      (∑ ξ : Fin (u / 2) → Bool,
        (if zSum X Y π π' - (∑ i : Fin (u / 2),
          (if ξ i then wPair X Y π π' i else 0)) = x then (1 : ℝ) else 0)) =
        ((Finset.univ.filter fun ξ : Fin (u / 2) → Bool =>
          zSum X Y π π' - (∑ i : Fin (u / 2),
            (if ξ i then wPair X Y π π' i else 0)) = x).card : ℝ) := by
    intro π π'
    rw [Finset.card_filter]
    push_cast
    rfl
  have hnum : (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u),
        ∑ ξ : Fin (u / 2) → Bool,
          (if (∑ j : Fin u, X (π j) * Y (π' (tauEquiv u ξ j))) = x then (1 : ℝ) else 0)) =
      (2 : ℝ) ^ (u / 2) *
        (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u), F π π') := by
    have h1 : (∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u),
          ∑ ξ : Fin (u / 2) → Bool,
            (if (∑ j : Fin u, X (π j) * Y (π' (tauEquiv u ξ j))) = x then (1 : ℝ) else 0)) =
        ∑ π : Equiv.Perm (Fin u), ∑ π' : Equiv.Perm (Fin u),
          (∑ ξ : Fin (u / 2) → Bool,
            (if zSum X Y π π' - (∑ i : Fin (u / 2),
              (if ξ i then wPair X Y π π' i else 0)) = x then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro π _
      apply Finset.sum_congr rfl
      intro π' _
      apply Finset.sum_congr rfl
      intro ξ _
      rw [sum_tau_eq]
      simp only [zSum]
      by_cases h : (∑ j : Fin u, X (π j) * Y (π' j) -
          ∑ i : Fin (u / 2), if ξ i = true then wPair X Y π π' i else 0) = x <;>
        simp [h]
    rw [h1]
    simp_rw [hinner_card]
    dsimp [F]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π' _
    have h2ne : (2 : ℝ) ^ (u / 2) ≠ 0 := by positivity
    rw [one_div, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
  rw [hnum]
  unfold avgPair
  dsimp [F]
  have h2ne : (2 : ℝ) ^ (u / 2) ≠ 0 := by positivity
  rw [mul_comm ((Nat.factorial u : ℝ) ^ 2) ((2 : ℝ) ^ (u / 2))]
  rw [mul_div_mul_left _ _ h2ne]

lemma pairRho_ge_16_81 {u kS kT : ℕ} (hu : 0 < u)
    (hkS1 : (u : ℝ) / 3 ≤ (kS : ℝ)) (hkS2 : (kS : ℝ) ≤ 2 * (u : ℝ) / 3)
    (hkT1 : (u : ℝ) / 3 ≤ (kT : ℝ)) (hkT2 : (kT : ℝ) ≤ 2 * (u : ℝ) / 3) :
    (16 / 81 : ℝ) ≤ pairRho u kS kT := by
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  let p : ℝ := (kS : ℝ) / (u : ℝ)
  let q : ℝ := (kT : ℝ) / (u : ℝ)
  have hp1 : (1 / 3 : ℝ) ≤ p := by
    dsimp [p]; rw [le_div_iff₀ huR]; linarith
  have hp2 : p ≤ (2 / 3 : ℝ) := by
    dsimp [p]; rw [div_le_iff₀ huR]; linarith
  have hq1 : (1 / 3 : ℝ) ≤ q := by
    dsimp [q]; rw [le_div_iff₀ huR]; linarith
  have hq2 : q ≤ (2 / 3 : ℝ) := by
    dsimp [q]; rw [div_le_iff₀ huR]; linarith
  have hpp : (2 / 9 : ℝ) ≤ p * (1 - p) := by nlinarith
  have hqq : (2 / 9 : ℝ) ≤ q * (1 - q) := by nlinarith
  have hprod : (4 / 81 : ℝ) ≤ (p * (1 - p)) * (q * (1 - q)) := by
    have hpnn : 0 ≤ p * (1 - p) := by linarith
    have hqnn : 0 ≤ q * (1 - q) := by linarith
    nlinarith [mul_le_mul hpp hqq (by norm_num) hpnn]
  have hgoal : (16 / 81 : ℝ) ≤ 4 * p * (1 - p) * q * (1 - q) := by
    nlinarith [hprod]
  simpa [pairRho, p, q] using hgoal

lemma exp_decay_le_inv_pow (D : ℕ) :
    ∃ U0 : ℕ, ∀ u : ℕ, U0 ≤ u →
      ((u : ℝ) + 1) ^ 2 * Real.exp (-(u : ℝ) / 200) ≤ ((u : ℝ) ^ D)⁻¹ := by
  refine ⟨max 2000 (640000 * (D + 2) ^ 2), ?_⟩
  intro u hu
  have hu2000 : 2000 ≤ u := le_trans (le_max_left _ _) hu
  have huD : 640000 * (D + 2) ^ 2 ≤ u := le_trans (le_max_right _ _) hu
  have hu1nat : 1 ≤ u := by omega
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1nat
  -- sqrt lower bound
  have hsqrt_ge : 800 * ((D : ℝ) + 2) ≤ Real.sqrt (u : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have hR : (640000 : ℝ) * ((D : ℝ) + 2) ^ 2 ≤ (u : ℝ) := by
      have hcast : ((640000 * (D + 2) ^ 2 : ℕ) : ℝ) ≤ (u : ℝ) := by
        exact_mod_cast huD
      push_cast at hcast
      exact hcast
    calc (800 * ((D : ℝ) + 2)) ^ 2 = (640000 : ℝ) * ((D : ℝ) + 2) ^ 2 := by ring
      _ ≤ (u : ℝ) := hR
  -- log bound
  have hlog_sqrt : Real.log (u : ℝ) ≤ 2 * Real.sqrt (u : ℝ) := by
    have h := Real.log_le_rpow_div (le_of_lt huR) (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))
    calc Real.log (u : ℝ) ≤ (u : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := h
      _ = 2 * Real.sqrt (u : ℝ) := by rw [Real.sqrt_eq_rpow]; ring
  have hlogu : Real.log (u : ℝ) ≤ (u : ℝ) / (400 * ((D : ℝ) + 2)) := by
    have hposD : (0 : ℝ) < (D : ℝ) + 2 := by positivity
    have hsqrt_nn : 0 ≤ Real.sqrt (u : ℝ) := Real.sqrt_nonneg _
    have hmul : (800 * ((D : ℝ) + 2)) * Real.sqrt (u : ℝ) ≤
        Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ) :=
      mul_le_mul_of_nonneg_right hsqrt_ge hsqrt_nn
    have hsq : Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ) = (u : ℝ) := by
      rw [← sq, Real.sq_sqrt (le_of_lt huR)]
    rw [hsq] at hmul
    have h2 : 2 * Real.sqrt (u : ℝ) ≤ (u : ℝ) / (400 * ((D : ℝ) + 2)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 400 * ((D : ℝ) + 2))]
      have hmul2 : (2 * Real.sqrt (u : ℝ)) * (400 * ((D : ℝ) + 2)) =
          (800 * ((D : ℝ) + 2)) * Real.sqrt (u : ℝ) := by ring
      rw [hmul2]
      exact hmul
    exact le_trans hlog_sqrt h2
  have hlogprod : Real.log (4 * (u : ℝ) ^ (D + 2)) =
      Real.log (4 : ℝ) + ((D : ℝ) + 2) * Real.log (u : ℝ) := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ huR.ne')]
    rw [Real.log_pow]
    push_cast
    ring
  have hlog_le : Real.log (4 * (u : ℝ) ^ (D + 2)) ≤ (u : ℝ) / 200 := by
    rw [hlogprod]
    have h4 : Real.log (4 : ℝ) ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have hposD : (0 : ℝ) < (D : ℝ) + 2 := by positivity
    have hlu : ((D : ℝ) + 2) * Real.log (u : ℝ) ≤ (u : ℝ) / 400 := by
      have := mul_le_mul_of_nonneg_left hlogu (le_of_lt hposD)
      have hcancel : ((D : ℝ) + 2) * ((u : ℝ) / (400 * ((D : ℝ) + 2))) =
          (u : ℝ) / 400 := by
        field_simp [hposD.ne']
      rwa [hcancel] at this
    have h3 : (3 : ℝ) ≤ (u : ℝ) / 400 := by
      have : (1200 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 1200 ≤ u by omega)
      linarith
    linarith
  have hprod_le_exp : 4 * (u : ℝ) ^ (D + 2) ≤ Real.exp ((u : ℝ) / 200) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    exact hlog_le
  have h1 : (4 * (u : ℝ) ^ (D + 2)) * Real.exp (-(u : ℝ) / 200) ≤ 1 := by
    have hexp_pos : 0 < Real.exp ((u : ℝ) / 200) := Real.exp_pos _
    rw [show -(u : ℝ) / 200 = -((u : ℝ) / 200) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_le_one hexp_pos]
    exact hprod_le_exp
  have hpow_split : (u : ℝ) ^ (D + 2) = (u : ℝ) ^ D * (u : ℝ) ^ 2 := by
    rw [pow_add]
  have huDpos : (0 : ℝ) < (u : ℝ) ^ D := by positivity
  have hstep : 4 * (u : ℝ) ^ 2 * Real.exp (-(u : ℝ) / 200) ≤ ((u : ℝ) ^ D)⁻¹ := by
    calc 4 * (u : ℝ) ^ 2 * Real.exp (-(u : ℝ) / 200)
        = ((4 * (u : ℝ) ^ (D + 2)) * Real.exp (-(u : ℝ) / 200)) / (u : ℝ) ^ D := by
          rw [hpow_split]
          field_simp [huDpos.ne']
      _ ≤ 1 / (u : ℝ) ^ D := div_le_div_of_nonneg_right h1 (le_of_lt huDpos)
      _ = ((u : ℝ) ^ D)⁻¹ := one_div _
  have hsq : ((u : ℝ) + 1) ^ 2 ≤ 4 * (u : ℝ) ^ 2 := by
    have hle : (u : ℝ) + 1 ≤ 2 * (u : ℝ) := by linarith
    have hnn : 0 ≤ (u : ℝ) + 1 := by positivity
    calc ((u : ℝ) + 1) ^ 2 ≤ (2 * (u : ℝ)) ^ 2 := pow_le_pow_left₀ hnn hle 2
      _ = 4 * (u : ℝ) ^ 2 := by ring
  have hexp_nn : 0 ≤ Real.exp (-(u : ℝ) / 200) := (Real.exp_pos (-(u : ℝ) / 200)).le
  calc ((u : ℝ) + 1) ^ 2 * Real.exp (-(u : ℝ) / 200)
      ≤ 4 * (u : ℝ) ^ 2 * Real.exp (-(u : ℝ) / 200) :=
        mul_le_mul_of_nonneg_right hsq hexp_nn
    _ ≤ ((u : ℝ) ^ D)⁻¹ := hstep

lemma half_div_ge_quarter {u : ℕ} (hu : 2 ≤ u) :
    (u : ℝ) / 4 ≤ ((u / 2 : ℕ) : ℝ) := by
  have hnat : u ≤ 4 * (u / 2) := by omega
  have hR : (u : ℝ) ≤ 4 * ((u / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

lemma blockActCount_coloring_eq {u : ℕ} (cX cY : Fin u → Bool)
    (π π' : Equiv.Perm (Fin u)) :
    blockActCount (fun j : Fin u => (cX (π j), cY (π' j))) =
      ((Finset.univ : Finset (Fin (u / 2))).filter fun i : Fin (u / 2) =>
        cX (π (pos0 i)) ≠ cX (π (pos1 i)) ∧
        cY (π' (pos0 i)) ≠ cY (π' (pos1 i))).card := by
  classical
  rw [blockActCount_eq]
  apply congr_arg Finset.card
  apply Finset.filter_congr
  intro i _
  simp [pos0, pos1]

lemma active_le_nz_coloring {u : ℕ} (X Y : Fin u → ℝ) (cX cY : Fin u → Bool)
    (hXcol : ∀ i j, X i = X j → cX i = cX j)
    (hYcol : ∀ i j, Y i = Y j → cY i = cY j)
    (π π' : Equiv.Perm (Fin u)) :
    blockActCount (fun j : Fin u => (cX (π j), cY (π' j))) ≤
      ((Finset.univ : Finset (Fin (u / 2))).filter fun i : Fin (u / 2) =>
        wPair X Y π π' i ≠ 0).card := by
  classical
  rw [blockActCount_coloring_eq]
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hx : X (π (pos0 i)) ≠ X (π (pos1 i)) := by
    intro h
    exact hi.2.1 (hXcol _ _ h)
  have hy : Y (π' (pos0 i)) ≠ Y (π' (pos1 i)) := by
    intro h
    exact hi.2.2 (hYcol _ _ h)
  unfold wPair
  exact mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)

lemma exp_decay_le_eighth :
    ∃ U0 : ℕ, ∀ u : ℕ, U0 ≤ u →
      ((u : ℝ) + 1) ^ 2 * Real.exp (-(u : ℝ) / 200) ≤ 1 / 8 := by
  obtain ⟨U0, hU0⟩ := exp_decay_le_inv_pow 1
  refine ⟨max U0 8, ?_⟩
  intro u hu
  have h1 := hU0 u (le_trans (le_max_left _ _) hu)
  have hu8 : (8 : ℕ) ≤ u := le_trans (le_max_right _ _) hu
  have huR : (8 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu8
  have huPos : (0 : ℝ) < (u : ℝ) := by linarith
  have hinv : ((u : ℝ) ^ (1 : ℕ))⁻¹ ≤ 1 / 8 := by
    rw [pow_one]
    rw [one_div]
    exact inv_anti₀ (by norm_num) huR
  simpa using le_trans h1 hinv

lemma avgPair_const {u : ℕ} (c : ℝ) :
    avgPair (fun _ _ : Equiv.Perm (Fin u) => c) = c := by
  classical
  unfold avgPair
  have hsum : (∑ π : Equiv.Perm (Fin u),
      ∑ π' : Equiv.Perm (Fin u), c) =
      ((Nat.factorial u : ℝ) ^ 2) * c := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    ring
  rw [hsum]
  have hfac : (0 : ℝ) < (Nat.factorial u : ℝ) ^ 2 := by positivity
  field_simp [hfac.ne']

lemma logb_two_le_two_log {n : ℕ} (hn : 2 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast hn)
  have hlog2gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2pos : 0 < Real.log 2 := by linarith
  rw [← Real.log_div_log]
  rw [div_le_iff₀ hlog2pos]
  nlinarith

lemma card_three_signed_sum_le {w : Fin 3 → ℝ} (hw : ∀ k, w k ≠ 0) (target : ℝ) :
    ((Finset.univ : Finset (Fin 3 → Bool)).filter fun t =>
      (∑ k : Fin 3, if t k then w k else 0) = target).card ≤ 3 := by
  classical
  let α : Fin 3 → ℝ := fun k => |w k|
  let offset : ℝ := ∑ k : Fin 3, if w k < 0 then w k else 0
  let U : (Fin 3 → Bool) → Finset (Fin 3) := fun t =>
    (Finset.univ : Finset (Fin 3)).filter fun k =>
      (if 0 ≤ w k then t k else !t k) = true
  have hαpos : ∀ k : Fin 3, 0 < α k := fun k => abs_pos.mpr (hw k)
  have hUmem : ∀ (t : Fin 3 → Bool) (k : Fin 3),
      k ∈ U t ↔ (if 0 ≤ w k then t k else !t k) = true := by
    intro t k
    simp [U]
  have hpoint : ∀ (t : Fin 3 → Bool) (k : Fin 3),
      (if t k then w k else 0) =
        (if w k < 0 then w k else 0) +
          (if k ∈ U t then α k else 0) := by
    intro t k
    by_cases hw0 : 0 ≤ w k
    · have hnot : ¬ w k < 0 := not_lt.mpr hw0
      have habs : α k = w k := by
        dsimp [α]
        exact abs_of_nonneg hw0
      cases ht : t k <;> simp [U, hw0, hnot, ht, habs]
    · have hneg : w k < 0 := lt_of_not_ge hw0
      have habs : α k = -w k := by
        dsimp [α]
        exact abs_of_neg hneg
      cases ht : t k <;> simp [U, hw0, hneg, ht, habs]
  have hsum : ∀ t : Fin 3 → Bool,
      (∑ k : Fin 3, if t k then w k else 0) =
        offset + ∑ k ∈ U t, α k := by
    intro t
    calc (∑ k : Fin 3, if t k then w k else 0)
        = ∑ k : Fin 3, ((if w k < 0 then w k else 0) +
            (if k ∈ U t then α k else 0)) :=
            Finset.sum_congr rfl fun k _ => hpoint t k
      _ = offset + ∑ k : Fin 3, (if k ∈ U t then α k else 0) := by
            dsimp [offset]
            rw [Finset.sum_add_distrib]
      _ = offset + ∑ k ∈ U t, α k := by
            congr 1
            rw [← Finset.sum_filter]
            congr 1
            ext k
            simp
  let A : Finset (Finset (Fin 3)) :=
    (Finset.univ : Finset (Finset (Fin 3))).filter fun S =>
      ∑ k ∈ S, α k = target - offset
  have hAanti : IsAntichain (fun x1 x2 : Finset (Fin 3) => x1 ⊆ x2)
      (A : Set (Finset (Fin 3))) := by
    intro S hS T hT hne hsub
    rw [Finset.mem_coe, Finset.mem_filter] at hS hT
    have hSsum : ∑ k ∈ S, α k = target - offset := hS.2
    have hTsum : ∑ k ∈ T, α k = target - offset := hT.2
    have hnonempty : (T \ S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne
      apply Finset.Subset.antisymm hsub
      intro x hxT
      by_contra hxS
      have hx : x ∈ T \ S := Finset.mem_sdiff.mpr ⟨hxT, hxS⟩
      rw [hempty] at hx
      simp at hx
    have hpos : 0 < ∑ k ∈ T \ S, α k :=
      Finset.sum_pos (fun k _ => hαpos k) hnonempty
    have hsplit := Finset.sum_sdiff (s₁ := S) (s₂ := T) (f := α) hsub
    have hzero : ∑ k ∈ T \ S, α k = 0 := by linarith
    linarith
  have hAcard : A.card ≤ 3 := by
    have h := hAanti.sperner (α := Fin 3)
    simpa using h
  let B : Finset (Fin 3 → Bool) :=
    (Finset.univ : Finset (Fin 3 → Bool)).filter fun t =>
      (∑ k : Fin 3, if t k then w k else 0) = target
  have hB_to_A : Set.MapsTo U (B : Set (Fin 3 → Bool)) (A : Set (Finset (Fin 3))) := by
    intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hs := hsum t
    linarith [ht.2]
  have hUinj : Set.InjOn U (B : Set (Fin 3 → Bool)) := by
    intro t1 ht1 t2 ht2 hU
    funext k
    have hiff : (if 0 ≤ w k then t1 k else !t1 k) = true ↔
        (if 0 ≤ w k then t2 k else !t2 k) = true := by
      rw [← hUmem t1 k, ← hUmem t2 k, hU]
    by_cases h : 0 ≤ w k
    · simp only [h, if_true] at hiff
      cases h1 : t1 k <;> cases h2 : t2 k <;> simp_all
    · simp only [h, if_false] at hiff
      cases h1 : t1 k <;> cases h2 : t2 k <;> simp_all
  have hBcard : B.card ≤ A.card := Finset.card_le_card_of_injOn U hB_to_A hUinj
  exact le_trans hBcard hAcard

lemma card_bool_filter_sum_le_three {m : ℕ} (hm : 3 ≤ m)
    (w : Fin m → ℝ) (i : Fin 3 → Fin m)
    (hi : Function.Injective i) (hw : ∀ k, w (i k) ≠ 0)
    (z x : ℝ) :
    ((Finset.univ.filter fun ξ : Fin m → Bool =>
        z - (∑ j : Fin m, if ξ j then w j else 0) = x).card : ℝ) ≤
      (3 / 8 : ℝ) * (2 : ℝ) ^ m := by
  classical
  let T : Finset (Fin m) := Finset.univ.image i
  have hTcard : T.card = 3 := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ hi]
    simp
  let Rest := {j : Fin m // j ∉ T} → Bool
  let rest : (Fin m → Bool) → Rest := fun ξ b => ξ b.val
  let S : Finset (Fin m → Bool) := (Finset.univ : Finset (Fin m → Bool)).filter fun ξ =>
    z - (∑ j : Fin m, if ξ j then w j else 0) = x
  have hcardfiber : S.card =
      ∑ b : Rest, ({ξ ∈ S | rest ξ = b} : Finset (Fin m → Bool)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (s := S)
      (t := (Finset.univ : Finset Rest)) (f := rest)
      (by intro ξ _; simp)
  have hfiber : ∀ b : Rest, ({ξ ∈ S | rest ξ = b} : Finset (Fin m → Bool)).card ≤ 3 := by
    intro b
    let outside : ℝ :=
      ∑ j : {j : Fin m // j ∉ T}, if b j then w j.val else 0
    let target' : ℝ := z - x - outside
    let Wk : Fin 3 → ℝ := fun k => w (i k)
    let TripleF : Finset (Fin 3 → Bool) :=
      (Finset.univ : Finset (Fin 3 → Bool)).filter fun t =>
        (∑ k : Fin 3, if t k then Wk k else 0) = target'
    have htriple : TripleF.card ≤ 3 :=
      card_three_signed_sum_le (fun k => hw k) target'
    let mapT : (Fin m → Bool) → (Fin 3 → Bool) := fun ξ k => ξ (i k)
    have hmap : Set.MapsTo mapT
        ↑({ξ ∈ S | rest ξ = b} : Finset (Fin m → Bool)) ↑TripleF := by
      intro ξ hξ
      rw [Finset.mem_coe, Finset.mem_filter] at hξ
      rcases hξ with ⟨hξS, hξrest⟩
      rw [Finset.mem_filter] at hξS
      have hξeq : z - (∑ j : Fin m, if ξ j then w j else 0) = x := hξS.2
      have hsum_split : (∑ j : Fin m, if ξ j then w j else 0) =
          outside + ∑ k : Fin 3, if ξ (i k) then w (i k) else 0 := by
        let f : Fin m → ℝ := fun j => if ξ j then w j else 0
        have hsplit1 := Finset.sum_add_sum_compl T f
        have hsumT : (∑ j ∈ T, f j) =
            ∑ k : Fin 3, if ξ (i k) then w (i k) else 0 := by
          have h := Finset.sum_image (s := (Finset.univ : Finset (Fin 3)))
            (f := f) (g := i) (fun a _ b _ hab => hi hab)
          simpa [T, f] using h
        have hsumC : (∑ j ∈ Tᶜ, f j) = outside := by
          dsimp [outside]
          rw [Finset.sum_subtype]
          · apply Finset.sum_congr rfl
            intro j hj
            dsimp [f]
            have hjb := congrFun hξrest j
            simp only [rest] at hjb
            rw [hjb]
          · intro x
            simp
        linarith
      change mapT ξ ∈ TripleF
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp [mapT, Wk, target']
      linarith
    have hinj : Set.InjOn mapT ↑({ξ ∈ S | rest ξ = b} : Finset (Fin m → Bool)) := by
      intro ξ1 hξ1 ξ2 hξ2 hmapEq
      rw [Finset.mem_coe, Finset.mem_filter] at hξ1 hξ2
      have hrestEq : rest ξ1 = rest ξ2 := hξ1.2.trans hξ2.2.symm
      funext j
      by_cases hj : j ∈ T
      · rw [Finset.mem_image] at hj
        rcases hj with ⟨k, _, hk⟩
        subst hk
        exact congrFun hmapEq k
      · have hval := congrFun hrestEq ⟨j, hj⟩
        simpa [rest] using hval
    have := Finset.card_le_card_of_injOn mapT hmap hinj
    exact le_trans this htriple
  have hsumle : S.card ≤ 3 * Fintype.card Rest := by
    rw [hcardfiber]
    calc (∑ b : Rest, ({ξ ∈ S | rest ξ = b} : Finset (Fin m → Bool)).card)
        ≤ ∑ _b : Rest, 3 := Finset.sum_le_sum fun b _ => hfiber b
      _ = Fintype.card Rest * 3 := by simp
      _ = 3 * Fintype.card Rest := by ring
  have hRestcard : Fintype.card Rest = 2 ^ (m - 3) := by
    dsimp [Rest]
    rw [Fintype.card_fun]
    have hsub : Fintype.card {j : Fin m // j ∉ T} = m - 3 := by
      have h := Fintype.card_subtype_compl (p := fun j : Fin m => j ∈ T)
      have hT : Fintype.card {j : Fin m // j ∈ T} = T.card := by
        simp
      rw [h, hT, hTcard, Fintype.card_fin]
    rw [hsub]
    simp
  have hSle : (S.card : ℝ) ≤ (3 : ℝ) * (2 : ℝ) ^ (m - 3) := by
    have hnat : S.card ≤ 3 * 2 ^ (m - 3) := by
      rw [← hRestcard]
      exact hsumle
    exact_mod_cast hnat
  have hpow_split : (2 : ℝ) ^ m = 8 * (2 : ℝ) ^ (m - 3) := by
    have hm' : m = (m - 3) + 3 := by omega
    rw [hm', pow_add]
    norm_num
    ring
  calc (S.card : ℝ) ≤ (3 : ℝ) * (2 : ℝ) ^ (m - 3) := hSle
    _ = (3 / 8 : ℝ) * (2 : ℝ) ^ m := by
        rw [hpow_split]
        ring

lemma permAtomProb_le_half_of_maxMult :
    ∃ U0 : ℕ, 3 ≤ U0 ∧
      ∀ {u : ℕ}, U0 ≤ u → ∀ (X Y : Fin u → ℝ),
        (∀ v : ℝ, ((Finset.univ.filter fun i : Fin u => X i = v).card : ℝ) ≤
          (2 : ℝ) * u / 3) →
        (∀ v : ℝ, ((Finset.univ.filter fun i : Fin u => Y i = v).card : ℝ) ≤
          (2 : ℝ) * u / 3) →
        ∀ x : ℝ, permAtomProb X Y x ≤ 1 / 2 := by
  classical
  obtain ⟨U0e, hU0e⟩ := exp_decay_le_eighth
  let U0 : ℕ := max U0e 1000
  refine ⟨U0, ?_, ?_⟩
  · dsimp [U0]
    omega
  intro u hu X Y hXmax hYmax x
  have hu1000 : 1000 ≤ u := le_trans (le_max_right U0e 1000) hu
  have huU0e : U0e ≤ u := le_trans (le_max_left U0e 1000) hu
  have hu4 : 4 ≤ u := by omega
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  obtain ⟨cX, hXcol, hXlo, hXhi⟩ :=
    exists_balanced_coloring (by omega : 1 ≤ u) X hXmax
  obtain ⟨cY, hYcol, hYlo, hYhi⟩ :=
    exists_balanced_coloring (by omega : 1 ≤ u) Y hYmax
  let kS : ℕ := (Finset.univ.filter fun j : Fin u => cX j = true).card
  let kT : ℕ := (Finset.univ.filter fun j : Fin u => cY j = true).card
  have hkS_lo : (u : ℝ) / 3 ≤ (kS : ℝ) := hXlo
  have hkS_hi : (kS : ℝ) ≤ 2 * (u : ℝ) / 3 := hXhi
  have hkT_lo : (u : ℝ) / 3 ≤ (kT : ℝ) := hYlo
  have hkT_hi : (kT : ℝ) ≤ 2 * (u : ℝ) / 3 := hYhi
  have hkS_posR : (0 : ℝ) < (kS : ℝ) := by
    have : (0 : ℝ) < (u : ℝ) / 3 := by positivity
    linarith
  have hkS_ltR : (kS : ℝ) < (u : ℝ) := by linarith
  have hkS0 : 0 < kS := by exact_mod_cast hkS_posR
  have hkSN : kS < u := by exact_mod_cast hkS_ltR
  have hkT_posR : (0 : ℝ) < (kT : ℝ) := by
    have : (0 : ℝ) < (u : ℝ) / 3 := by positivity
    linarith
  have hkT_ltR : (kT : ℝ) < (u : ℝ) := by linarith
  have hkT0 : 0 < kT := by exact_mod_cast hkT_posR
  have hkTN : kT < u := by exact_mod_cast hkT_ltR
  let F : Equiv.Perm (Fin u) → Equiv.Perm (Fin u) → ℝ := fun π π' =>
    (1 / (2 : ℝ) ^ (u / 2)) *
      ((Finset.univ.filter fun ξ : Fin (u / 2) → Bool =>
        zSum X Y π π' - (∑ i : Fin (u / 2),
          if ξ i then wPair X Y π π' i else 0) = x).card : ℝ)
  let Bad : Equiv.Perm (Fin u) → Equiv.Perm (Fin u) → Prop := fun π π' =>
    (blockActCount (fun j : Fin u => (cX (π j), cY (π' j))) : ℝ) ≤
      (1 - (1 / 2 : ℝ)) *
        (pairRho u kS kT * ((u / 2 : ℕ) : ℝ))
  have hperm : permAtomProb X Y x = avgPair F := by
    simpa [F] using permAtomProb_eq_avg_bern X Y x
  have hpoint : ∀ π π', F π π' ≤ (if Bad π π' then (1 : ℝ) else (3 / 8 : ℝ)) := by
    intro π π'
    by_cases hbad : Bad π π'
    · rw [if_pos hbad]
      dsimp [F]
      have hcardnat : (Finset.univ.filter fun ξ : Fin (u / 2) → Bool =>
          zSum X Y π π' - (∑ i : Fin (u / 2),
            if ξ i then wPair X Y π π' i else 0) = x).card ≤ 2 ^ (u / 2) := by
        have h := Finset.card_le_univ
          (s := (Finset.univ.filter fun ξ : Fin (u / 2) → Bool =>
            zSum X Y π π' - (∑ i : Fin (u / 2),
              if ξ i then wPair X Y π π' i else 0) = x))
        simpa [Fintype.card_fun] using h
      have hcardle : ((Finset.univ.filter fun ξ : Fin (u / 2) → Bool =>
          zSum X Y π π' - (∑ i : Fin (u / 2),
            if ξ i then wPair X Y π π' i else 0) = x).card : ℝ) ≤
          (2 : ℝ) ^ (u / 2) := by
        exact_mod_cast hcardnat
      have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (u / 2) := by positivity
      rw [one_div, inv_mul_le_iff₀ hpowpos]
      simpa using hcardle
    · rw [if_neg hbad]
      have hgt := lt_of_not_ge hbad
      let A : Finset (Fin (u / 2)) :=
        (Finset.univ : Finset (Fin (u / 2))).filter fun i =>
          wPair X Y π π' i ≠ 0
      have hdiv : (u : ℝ) / 3 ≤ ((u / 2 : ℕ) : ℝ) := by
        have hnat : u ≤ 3 * (u / 2) := by omega
        have hcast : (u : ℝ) ≤ 3 * ((u / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hρ := pairRho_ge_16_81 (u := u) (kS := kS) (kT := kT)
        (by omega : 0 < u) hkS_lo hkS_hi hkT_lo hkT_hi
      have hρnn : 0 ≤ pairRho u kS kT := by linarith
      have hmul : (16 / 81 : ℝ) * ((u : ℝ) / 3) ≤
          pairRho u kS kT * ((u / 2 : ℕ) : ℝ) :=
        mul_le_mul hρ hdiv (by positivity) hρnn
      have hu1000R : (1000 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1000
      have hthr3 : (3 : ℝ) ≤
          (1 - (1 / 2 : ℝ)) * (pairRho u kS kT * ((u / 2 : ℕ) : ℝ)) := by
        nlinarith
      have hbc_ge3 : 3 ≤ blockActCount (fun j : Fin u => (cX (π j), cY (π' j))) := by
        have hbcR : (3 : ℝ) ≤
            (blockActCount (fun j : Fin u => (cX (π j), cY (π' j))) : ℝ) := by
          linarith
        exact_mod_cast hbcR
      have hAcard : 3 ≤ A.card := by
        have hle := active_le_nz_coloring X Y cX cY hXcol hYcol π π'
        exact le_trans hbc_ge3 hle
      obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hAcard
      let eB : Fin 3 ≃ B :=
        (finCongr hBcard.symm).trans (Finset.equivFin B).symm
      let i3 : Fin 3 → Fin (u / 2) := fun k => (eB k).val
      have hi3 : Function.Injective i3 := by
        intro a b hab
        apply eB.injective
        exact Subtype.ext hab
      have hw3 : ∀ k : Fin 3, wPair X Y π π' (i3 k) ≠ 0 := by
        intro k
        have hkA : i3 k ∈ A := hBsub (eB k).property
        exact (Finset.mem_filter.mp hkA).2
      have hm3 : 3 ≤ u / 2 := by omega
      have hcard3 := card_bool_filter_sum_le_three hm3
        (fun i : Fin (u / 2) => wPair X Y π π' i) i3 hi3 hw3
        (zSum X Y π π') x
      dsimp [F]
      have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (u / 2) := by positivity
      calc (1 / (2 : ℝ) ^ (u / 2)) *
            ((Finset.univ.filter fun ξ : Fin (u / 2) → Bool =>
              zSum X Y π π' - (∑ i : Fin (u / 2),
                if ξ i then wPair X Y π π' i else 0) = x).card : ℝ)
          ≤ (1 / (2 : ℝ) ^ (u / 2)) *
              ((3 / 8 : ℝ) * (2 : ℝ) ^ (u / 2)) := by
              exact mul_le_mul_of_nonneg_left hcard3 (by positivity)
        _ = 3 / 8 := by
              field_simp [hpowpos.ne']
  have hFbound : avgPair F ≤
      avgPair (fun π π' => if Bad π π' then (1 : ℝ) else (0 : ℝ)) +
        (3 / 8 : ℝ) := by
    have hG : avgPair F ≤
        avgPair (fun π π' =>
          (if Bad π π' then (1 : ℝ) else (0 : ℝ)) + (3 / 8 : ℝ)) := by
      apply avgPair_mono
      intro π π'
      have hp := hpoint π π'
      by_cases hb : Bad π π'
      · simp [hb] at hp ⊢
        linarith
      · simp [hb] at hp ⊢
        linarith
    calc avgPair F
        ≤ avgPair (fun π π' =>
            (if Bad π π' then (1 : ℝ) else (0 : ℝ)) + (3 / 8 : ℝ)) := hG
      _ = avgPair (fun π π' => if Bad π π' then (1 : ℝ) else (0 : ℝ)) +
            avgPair (fun _ _ : Equiv.Perm (Fin u) => (3 / 8 : ℝ)) := by
            rw [avgPair_add]
      _ = avgPair (fun π π' => if Bad π π' then (1 : ℝ) else (0 : ℝ)) + 3 / 8 := by
            rw [avgPair_const]
  have hbad_bound : avgPair (fun π π' => if Bad π π' then (1 : ℝ) else (0 : ℝ)) ≤
      1 / 8 := by
    have hcol := avgPair_coloring_bad_le (u := u) (by omega : 2 ≤ u) cX cY
      hkS0 hkSN hkT0 hkTN (1 / 2 : ℝ) (by norm_num) (by norm_num)
    have hcol' : avgPair (fun π π' => if Bad π π' then (1 : ℝ) else (0 : ℝ)) ≤
        ((u : ℝ) + 1) ^ 2 *
          Real.exp (-(pairRho u kS kT * ((u / 2 : ℕ) : ℝ) / 8)) := by
      dsimp [Bad, kS, kT] at hcol ⊢
      let X : ℝ := pairRho u kS kT * ((u / 2 : ℕ) : ℝ)
      have hEq : -((1 / 2 : ℝ) ^ 2 * X / 2) = -(X / 8) := by ring
      have hcol2 : avgPair (fun π π' =>
          if (blockActCount (fun j : Fin u => (cX (π j), cY (π' j))) : ℝ) ≤
            (1 - (1 / 2 : ℝ)) * (pairRho u kS kT * ((u / 2 : ℕ) : ℝ))
          then (1 : ℝ) else 0) ≤
          ((u : ℝ) + 1) ^ 2 * Real.exp (-((1 / 2 : ℝ) ^ 2 * X / 2)) := by
        simpa [X] using hcol
      rw [hEq] at hcol2
      exact hcol2
    have hdiv : (u : ℝ) / 3 ≤ ((u / 2 : ℕ) : ℝ) := by
      have hnat : u ≤ 3 * (u / 2) := by omega
      have hcast : (u : ℝ) ≤ 3 * ((u / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hρ := pairRho_ge_16_81 (u := u) (kS := kS) (kT := kT)
      (by omega : 0 < u) hkS_lo hkS_hi hkT_lo hkT_hi
    have hρnn : 0 ≤ pairRho u kS kT := by linarith
    have hmul : (16 / 81 : ℝ) * ((u : ℝ) / 3) ≤
        pairRho u kS kT * ((u / 2 : ℕ) : ℝ) :=
      mul_le_mul hρ hdiv (by positivity) hρnn
    have hexp : (u : ℝ) / 200 ≤ pairRho u kS kT * ((u / 2 : ℕ) : ℝ) / 8 := by
      nlinarith
    have hexp_le : Real.exp (-(pairRho u kS kT * ((u / 2 : ℕ) : ℝ) / 8)) ≤
        Real.exp (-(u : ℝ) / 200) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hdecay := hU0e u huU0e
    have hmul_exp : ((u : ℝ) + 1) ^ 2 *
        Real.exp (-(pairRho u kS kT * ((u / 2 : ℕ) : ℝ) / 8)) ≤
        ((u : ℝ) + 1) ^ 2 * Real.exp (-(u : ℝ) / 200) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    exact le_trans (le_trans hcol' hmul_exp) hdecay
  rw [hperm]
  linarith [hFbound, hbad_bound]

noncomputable def pairWeight {n : ℕ} (a b : Fin n → ℝ) (p : ℕ × ℕ) : ℝ :=
  ((dyadicM a p.1 : ℝ) * (((2 ^ p.1 : ℕ) : ℝ) ^ 3)) *
    ((dyadicM b p.2 : ℝ) * (((2 ^ p.2 : ℕ) : ℝ) ^ 3))

structure Skel (n m : ℕ) where
  I : Fin m → Finset (Fin n)
  I' : Fin m → Finset (Fin n)
  f : Fin n → Fin n

noncomputable def skelDom {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) (p : Fin m) : Finset (Fin n) :=
  (dyadicJ a ((eS p).val.1)).filter fun i => π i ∈ dyadicJ b ((eS p).val.2)

noncomputable def skelImg {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) (p : Fin m) : Finset (Fin n) :=
  (skelDom a b S eS π p).image π

noncomputable def skelUnion {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin m)).biUnion fun p => skelDom a b S eS π p

noncomputable def skelOf {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) : Skel n m where
  I := fun p => skelDom a b S eS π p
  I' := fun p => skelImg a b S eS π p
  f := fun x => if x ∈ skelUnion a b S eS π then x else π x

lemma mem_skelDom_iff {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) (p : Fin m) (i : Fin n) :
    i ∈ skelDom a b S eS π p ↔
      i ∈ dyadicJ a ((eS p).val.1) ∧ π i ∈ dyadicJ b ((eS p).val.2) := by
  simp [skelDom]

lemma skelDom_disjoint {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n))
    (hpair : ∀ p : Fin m, (eS p).val.1 ∈ dyadicD a ∧
      (eS p).val.2 ∈ dyadicD b) :
    ∀ p q : Fin m, p ≠ q → Disjoint (skelDom a b S eS π p)
      (skelDom a b S eS π q) := by
  classical
  intro p q hpq
  rw [Finset.disjoint_left]
  intro x hp hq
  rw [mem_skelDom_iff] at hp hq
  have hpne : eS p ≠ eS q := by
    intro h
    exact hpq (eS.injective h)
  have hvne : (eS p).val ≠ (eS q).val := by
    intro h
    exact hpne (Subtype.ext h)
  by_cases hc : (eS p).val.1 = (eS q).val.1
  · have hd : (eS p).val.2 ≠ (eS q).val.2 := by
      intro hd
      apply hvne
      ext <;> assumption
    exact Finset.disjoint_left.mp
      (dyadicJ_disjoint b (hpair p).2 (hpair q).2 hd) hp.2 hq.2
  · exact Finset.disjoint_left.mp
      (dyadicJ_disjoint a (hpair p).1 (hpair q).1 hc) hp.1 hq.1

lemma skelImg_disjoint {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n))
    (hpair : ∀ p : Fin m, (eS p).val.1 ∈ dyadicD a ∧
      (eS p).val.2 ∈ dyadicD b) :
    ∀ p q : Fin m, p ≠ q → Disjoint (skelImg a b S eS π p)
      (skelImg a b S eS π q) := by
  classical
  intro p q hpq
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  rw [skelImg, Finset.mem_image] at hy1 hy2
  rcases hy1 with ⟨x1, hx1, h1⟩
  rcases hy2 with ⟨x2, hx2, h2⟩
  have hx : x1 = x2 := by
    apply π.injective
    rw [h1, h2]
  subst hx
  exact Finset.disjoint_left.mp
    (skelDom_disjoint a b S eS π hpair p q hpq) hx1 hx2

lemma skelImg_card {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) (p : Fin m) :
    (skelImg a b S eS π p).card = (skelDom a b S eS π p).card := by
  classical
  exact Finset.card_image_of_injective _ π.injective

lemma skelOf_I_eq {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) (F : Skel n m)
    (hF : skelOf a b S eS π = F) (p : Fin m) :
    F.I p = skelDom a b S eS π p := by
  have h := congrFun (congrArg (fun G : Skel n m => G.I) hF) p
  exact h.symm

lemma skelOf_I'_eq {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) (F : Skel n m)
    (hF : skelOf a b S eS π = F) (p : Fin m) :
    F.I' p = skelImg a b S eS π p := by
  have h := congrFun (congrArg (fun G : Skel n m => G.I') hF) p
  exact h.symm

lemma skelOf_image_eq {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) (F : Skel n m)
    (hF : skelOf a b S eS π = F) (p : Fin m) :
    (F.I p).image π = F.I' p := by
  rw [skelOf_I_eq a b S eS π F hF p, skelOf_I'_eq a b S eS π F hF p]
  rfl

lemma skelOf_f_eq {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) (F : Skel n m)
    (hF : skelOf a b S eS π = F) {x : Fin n}
    (hx : x ∉ (Finset.univ : Finset (Fin m)).biUnion F.I) :
    π x = F.f x := by
  classical
  have hf := congrFun (congrArg (fun G : Skel n m => G.f) hF) x
  have hx' : x ∉ skelUnion a b S eS π := by
    intro hmem
    rw [skelUnion, Finset.mem_biUnion] at hmem
    rcases hmem with ⟨p, _, hxp⟩
    have hxp' : x ∈ F.I p := by
      rw [skelOf_I_eq a b S eS π F hF p]
      exact hxp
    exact hx (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hxp'⟩)
  have hfval : (skelOf a b S eS π).f x = π x := by
    dsimp [skelOf]
    rw [if_neg hx']
  rw [hfval] at hf
  exact hf

lemma skelOf_not_mem_union {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) (F : Skel n m)
    (hF : skelOf a b S eS π = F) {x : Fin n}
    (hx : x ∉ (Finset.univ : Finset (Fin m)).biUnion F.I) :
    π x ∉ (Finset.univ : Finset (Fin m)).biUnion F.I' := by
  classical
  intro hy
  rw [Finset.mem_biUnion] at hy
  rcases hy with ⟨p, _, hyp⟩
  have hπimg := skelOf_image_eq a b S eS π F hF p
  have hmemimg : π x ∈ (F.I p).image π := by
    rw [hπimg]
    exact hyp
  rcases Finset.mem_image.mp hmemimg with ⟨y, hyI, hyeq⟩
  have hyx : y = x := π.injective hyeq
  subst hyx
  exact hx (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hyI⟩)

lemma skelOf_I_subset_block {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) (F : Skel n m)
    (hF : skelOf a b S eS π = F) (p : Fin m) :
    F.I p ⊆ dyadicJ a ((eS p).val.1) := by
  intro x hx
  have hx' : x ∈ skelDom a b S eS π p := by
    rw [← skelOf_I_eq a b S eS π F hF p]
    exact hx
  exact (mem_skelDom_iff a b S eS π p x).mp hx' |>.1

lemma skelOf_I'_subset_block {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) (F : Skel n m)
    (hF : skelOf a b S eS π = F) (p : Fin m) :
    F.I' p ⊆ dyadicJ b ((eS p).val.2) := by
  intro y hy
  rw [skelOf_I'_eq a b S eS π F hF p] at hy
  rw [skelImg, Finset.mem_image] at hy
  rcases hy with ⟨x, hx, rfl⟩
  exact (mem_skelDom_iff a b S eS π p x).mp hx |>.2

lemma skel_disjoint_of_skel {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) (F : Skel n m)
    (hpair : ∀ p : Fin m, (eS p).val.1 ∈ dyadicD a ∧
      (eS p).val.2 ∈ dyadicD b)
    (hF : skelOf a b S eS π = F) :
    ∀ p q : Fin m, p ≠ q → Disjoint (F.I p) (F.I q) := by
  intro p q hpq
  rw [skelOf_I_eq a b S eS π F hF p, skelOf_I_eq a b S eS π F hF q]
  exact skelDom_disjoint a b S eS π hpair p q hpq

lemma skel_disjoint'_of_skel {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) (F : Skel n m)
    (hpair : ∀ p : Fin m, (eS p).val.1 ∈ dyadicD a ∧
      (eS p).val.2 ∈ dyadicD b)
    (hF : skelOf a b S eS π = F) :
    ∀ p q : Fin m, p ≠ q → Disjoint (F.I' p) (F.I' q) := by
  intro p q hpq
  rw [skelOf_I'_eq a b S eS π F hF p, skelOf_I'_eq a b S eS π F hF q]
  exact skelImg_disjoint a b S eS π hpair p q hpq

lemma skel_card_eq_of_skel {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) (F : Skel n m)
    (hF : skelOf a b S eS π = F) :
    ∀ p : Fin m, (F.I' p).card = (F.I p).card := by
  intro p
  rw [skelOf_I'_eq a b S eS π F hF p, skelOf_I_eq a b S eS π F hF p]
  exact skelImg_card a b S eS π p

noncomputable def skelU {n m : ℕ} (F : Skel n m) (p : Fin m) : ℕ :=
  (F.I p).card

noncomputable def skelLocPerm {n m : ℕ} (F : Skel n m)
    (hcardEq : ∀ p : Fin m, (F.I' p).card = (F.I p).card)
    (π : Equiv.Perm (Fin n))
    (hπ : ∀ p : Fin m, (F.I p).image π = F.I' p) :
    (p : Fin m) → Equiv.Perm (Fin (skelU F p)) :=
  (locPermEquiv (skelU F) F.I F.I' (fun _ => rfl)
    (fun p => by
      dsimp [skelU]
      exact hcardEq p))
    (fun p => restrictLocal F.I F.I' π hπ p)

lemma skelLocPerm_injective {n m : ℕ} (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ))
    (eS : Fin m ≃ S) (F : Skel n m)
    (hcardEq : ∀ p : Fin m, (F.I' p).card = (F.I p).card)
    {π1 π2 : Equiv.Perm (Fin n)}
    (hF1 : skelOf a b S eS π1 = F) (hF2 : skelOf a b S eS π2 = F)
    (hloc : skelLocPerm F hcardEq π1
        (fun p => skelOf_image_eq a b S eS π1 F hF1 p) =
      skelLocPerm F hcardEq π2
        (fun p => skelOf_image_eq a b S eS π2 F hF2 p)) :
    π1 = π2 := by
  classical
  let eLoc := locPermEquiv (skelU F) F.I F.I' (fun _ => rfl)
    (fun p => by
      dsimp [skelU]
      exact hcardEq p)
  have hloc' : (fun p => restrictLocal F.I F.I' π1
        (fun q => skelOf_image_eq a b S eS π1 F hF1 q) p) =
      (fun p => restrictLocal F.I F.I' π2
        (fun q => skelOf_image_eq a b S eS π2 F hF2 q) p) := by
    apply eLoc.injective
    simpa [eLoc, skelLocPerm] using hloc
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ (Finset.univ : Finset (Fin m)).biUnion F.I
  · rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨p, _, hxp⟩
    have hp := congrFun hloc' p
    have hv := congrArg
      (fun e : ({z : Fin n // z ∈ F.I p} ≃ {y : Fin n // y ∈ F.I' p}) =>
        (e ⟨x, hxp⟩).val) hp
    simpa [restrictLocal] using hv
  · rw [skelOf_f_eq a b S eS π1 F hF1 hx,
      skelOf_f_eq a b S eS π2 F hF2 hx]

noncomputable def skelExtSum {n m : ℕ} (F : Skel n m) (a b : Fin n → ℝ) :
    ℝ :=
  ∑ x ∈ (Finset.univ : Finset (Fin n)) \
      ((Finset.univ : Finset (Fin m)).biUnion F.I),
    if x ∉ (Finset.univ : Finset (Fin m)).biUnion F.I then
      a x * b (F.f x) else 0

lemma glueBlocks_skel_eq_self {n m : ℕ} (a b : Fin n → ℝ)
    (S : Finset (ℕ × ℕ)) (eS : Fin m ≃ S) (π0 : Equiv.Perm (Fin n))
    (F : Skel n m) (hF0 : skelOf a b S eS π0 = F)
    (hJdisj : ∀ p q : Fin m, p ≠ q → Disjoint (F.I p) (F.I q))
    (hIdisj : ∀ p q : Fin m, p ≠ q → Disjoint (F.I' p) (F.I' q))
    (π : Equiv.Perm (Fin n)) (hF : skelOf a b S eS π = F) :
    glueBlocks F.I F.I' hJdisj hIdisj
      (fun p => restrictLocal F.I F.I' π
        (fun q => skelOf_image_eq a b S eS π F hF q) p)
      (restrictComp F.I F.I' π0
        (fun q => skelOf_image_eq a b S eS π0 F hF0 q)) = π := by
  classical
  let loc : (p : Fin m) → ({x : Fin n // x ∈ F.I p} ≃
      {y : Fin n // y ∈ F.I' p}) :=
    fun p => restrictLocal F.I F.I' π (fun q => skelOf_image_eq a b S eS π F hF q) p
  let comp0 := restrictComp F.I F.I' π0
    (fun q => skelOf_image_eq a b S eS π0 F hF0 q)
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ (Finset.univ : Finset (Fin m)).biUnion F.I
  · rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨p, _, hxp⟩
    have hglue := glueBlocks_apply_mem F.I F.I' hJdisj hIdisj loc comp0 p ⟨x, hxp⟩
    have hval : (loc p ⟨x, hxp⟩).val = π x := rfl
    change glueBlocks F.I F.I' hJdisj hIdisj loc comp0 x = π x
    rw [hglue, hval]
  · have hglue := glueBlocks_apply_not_mem F.I F.I' hJdisj hIdisj loc comp0 ⟨x, hx⟩
    have hcompval : (comp0 ⟨x, hx⟩).val = π0 x := rfl
    have hτx : glueBlocks F.I F.I' hJdisj hIdisj loc comp0 x = π0 x := by
      rw [hglue, hcompval]
    rw [hτx, skelOf_f_eq a b S eS π0 F hF0 hx,
      skelOf_f_eq a b S eS π F hF hx]

lemma skelOf_glueBlocks_eq {n m : ℕ} (a b : Fin n → ℝ)
    (S : Finset (ℕ × ℕ)) (eS : Fin m ≃ S)
    (hpair : ∀ p : Fin m, (eS p).val.1 ∈ dyadicD a ∧
      (eS p).val.2 ∈ dyadicD b)
    (π0 : Equiv.Perm (Fin n))
    (F : Skel n m) (hF0 : skelOf a b S eS π0 = F)
    (hJdisj : ∀ p q : Fin m, p ≠ q → Disjoint (F.I p) (F.I q))
    (hIdisj : ∀ p q : Fin m, p ≠ q → Disjoint (F.I' p) (F.I' q))
    (loc : (p : Fin m) → ({x : Fin n // x ∈ F.I p} ≃
      {y : Fin n // y ∈ F.I' p})) :
    skelOf a b S eS
      (glueBlocks F.I F.I' hJdisj hIdisj loc
        (restrictComp F.I F.I' π0
          (fun p => skelOf_image_eq a b S eS π0 F hF0 p))) = F := by
  classical
  let comp0 := restrictComp F.I F.I' π0
    (fun p => skelOf_image_eq a b S eS π0 F hF0 p)
  let τ := glueBlocks F.I F.I' hJdisj hIdisj loc comp0
  have hcardF := skel_card_eq_of_skel a b S eS π0 F hF0
  have hIdom : ∀ p : Fin m, skelDom a b S eS τ p = F.I p := by
    intro p
    apply Finset.Subset.antisymm
    · intro x hx
      rw [mem_skelDom_iff] at hx
      by_contra hxnotp
      by_cases hxU : x ∈ (Finset.univ : Finset (Fin m)).biUnion F.I
      · rw [Finset.mem_biUnion] at hxU
        rcases hxU with ⟨q, _, hxq⟩
        have hglue := glueBlocks_apply_mem F.I F.I' hJdisj hIdisj loc comp0
          q ⟨x, hxq⟩
        have hτx : τ x = (loc q ⟨x, hxq⟩).val := by
          dsimp [τ]
          exact hglue
        have hmemq' : τ x ∈ F.I' q := by
          rw [hτx]
          exact (loc q ⟨x, hxq⟩).property
        have hmemqK := skelOf_I'_subset_block a b S eS π0 F hF0 q hmemq'
        have hmemqJ := skelOf_I_subset_block a b S eS π0 F hF0 q hxq
        have hc_eq : (eS p).val.1 = (eS q).val.1 := by
          by_contra hc
          exact Finset.disjoint_left.mp
            (dyadicJ_disjoint a (hpair p).1 (hpair q).1 hc) hx.1 hmemqJ
        have hd_eq : (eS p).val.2 = (eS q).val.2 := by
          by_contra hd
          exact Finset.disjoint_left.mp
            (dyadicJ_disjoint b (hpair p).2 (hpair q).2 hd) hx.2 hmemqK
        have hpq : p = q := eS.injective (Subtype.ext (Prod.ext hc_eq hd_eq))
        subst hpq
        exact hxnotp hxq
      · have hglue := glueBlocks_apply_not_mem F.I F.I' hJdisj hIdisj loc comp0
          ⟨x, hxU⟩
        have hcompval : (comp0 ⟨x, hxU⟩).val = π0 x := rfl
        have hτx : τ x = π0 x := by
          dsimp [τ]
          rw [hglue, hcompval]
        have hxπ0 : x ∈ skelDom a b S eS π0 p := by
          rw [mem_skelDom_iff]
          refine ⟨hx.1, ?_⟩
          rw [← hτx]
          exact hx.2
        have hxFI : x ∈ F.I p := by
          rw [skelOf_I_eq a b S eS π0 F hF0 p]
          exact hxπ0
        exact hxnotp hxFI
    · intro x hxFI
      have hxJ := skelOf_I_subset_block a b S eS π0 F hF0 p hxFI
      have hglue := glueBlocks_apply_mem F.I F.I' hJdisj hIdisj loc comp0
        p ⟨x, hxFI⟩
      have hτx : τ x = (loc p ⟨x, hxFI⟩).val := by
        dsimp [τ]
        exact hglue
      have hmemI' : τ x ∈ F.I' p := by
        rw [hτx]
        exact (loc p ⟨x, hxFI⟩).property
      have hmemK := skelOf_I'_subset_block a b S eS π0 F hF0 p hmemI'
      rw [mem_skelDom_iff]
      exact ⟨hxJ, hmemK⟩
  have hI'eq : ∀ p : Fin m, skelImg a b S eS τ p = F.I' p := by
    intro p
    have himg_eq : skelImg a b S eS τ p = (F.I p).image τ := by
      dsimp [skelImg]
      rw [hIdom p]
    rw [himg_eq]
    have hsub : (F.I p).image τ ⊆ F.I' p := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      have hglue := glueBlocks_apply_mem F.I F.I' hJdisj hIdisj loc comp0
        p ⟨x, hx⟩
      have hτx : τ x = (loc p ⟨x, hx⟩).val := by
        dsimp [τ]
        exact hglue
      rw [hτx]
      exact (loc p ⟨x, hx⟩).property
    have hcardimg : ((F.I p).image τ).card = (F.I' p).card := by
      rw [Finset.card_image_of_injective _ τ.injective]
      exact (hcardF p).symm
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcardimg])
  have hfeq : ∀ x : Fin n, (skelOf a b S eS τ).f x = F.f x := by
    intro x
    by_cases hx : x ∈ (Finset.univ : Finset (Fin m)).biUnion F.I
    · have hxτ : x ∈ skelUnion a b S eS τ := by
        rw [skelUnion, Finset.mem_biUnion]
        rcases Finset.mem_biUnion.mp hx with ⟨p, _, hxp⟩
        refine ⟨p, Finset.mem_univ _, ?_⟩
        rw [hIdom p]
        exact hxp
      have hfτ : (skelOf a b S eS τ).f x = x := by
        dsimp [skelOf]
        rw [if_pos hxτ]
      have hxπ0 : x ∈ skelUnion a b S eS π0 := by
        rw [skelUnion, Finset.mem_biUnion]
        rcases Finset.mem_biUnion.mp hx with ⟨p, _, hxp⟩
        refine ⟨p, Finset.mem_univ _, ?_⟩
        rw [← skelOf_I_eq a b S eS π0 F hF0 p]
        exact hxp
      have hfF : F.f x = x := by
        have hf := congrFun (congrArg (fun G : Skel n m => G.f) hF0) x
        have hval : (skelOf a b S eS π0).f x = x := by
          dsimp [skelOf]
          rw [if_pos hxπ0]
        rw [hval] at hf
        exact hf.symm
      rw [hfτ, hfF]
    · have hxτ : x ∉ skelUnion a b S eS τ := by
        intro hmem
        rw [skelUnion, Finset.mem_biUnion] at hmem
        rcases hmem with ⟨p, _, hxp⟩
        have hxp' : x ∈ F.I p := by
          rw [← hIdom p]
          exact hxp
        exact hx (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hxp'⟩)
      have hfτ : (skelOf a b S eS τ).f x = τ x := by
        dsimp [skelOf]
        rw [if_neg hxτ]
      have hglue := glueBlocks_apply_not_mem F.I F.I' hJdisj hIdisj loc comp0
        ⟨x, hx⟩
      have hcompval : (comp0 ⟨x, hx⟩).val = π0 x := rfl
      have hτx : τ x = π0 x := by
        dsimp [τ]
        rw [hglue, hcompval]
      have hFf : F.f x = π0 x :=
        (skelOf_f_eq a b S eS π0 F hF0 hx).symm
      rw [hfτ, hτx, hFf]
  change Skel.mk (fun p => skelDom a b S eS τ p)
      (fun p => skelImg a b S eS τ p)
      (fun x => if x ∈ skelUnion a b S eS τ then x else τ x) = F
  rw [show F = Skel.mk F.I F.I' F.f by cases F; rfl, Skel.mk.injEq]
  exact ⟨funext hIdom, funext hI'eq, funext hfeq⟩

lemma permSum_eq_skel_local {n m : ℕ} (a b : Fin n → ℝ)
    (S : Finset (ℕ × ℕ)) (eS : Fin m ≃ S) (π0 : Equiv.Perm (Fin n))
    (F : Skel n m) (hF0 : skelOf a b S eS π0 = F)
    (hJdisj : ∀ p q : Fin m, p ≠ q → Disjoint (F.I p) (F.I q))
    (hIdisj : ∀ p q : Fin m, p ≠ q → Disjoint (F.I' p) (F.I' q))
    (π : Equiv.Perm (Fin n)) (hF : skelOf a b S eS π = F)
    (hπ : ∀ p : Fin m, (F.I p).image π = F.I' p) :
    permSum a b π =
      (∑ p : Fin m,
        permSum (subseqU a (skelU F p) (F.I p))
          (subseqU b (skelU F p) (F.I' p))
          (skelLocPerm F (skel_card_eq_of_skel a b S eS π0 F hF0)
            π hπ p)) +
      skelExtSum F a b := by
  classical
  let hcardF := skel_card_eq_of_skel a b S eS π0 F hF0
  let loc : (p : Fin m) → ({x : Fin n // x ∈ F.I p} ≃
      {y : Fin n // y ∈ F.I' p}) :=
    fun p => restrictLocal F.I F.I' π hπ p
  let comp0 := restrictComp F.I F.I' π0
    (fun q => skelOf_image_eq a b S eS π0 F hF0 q)
  have hπglue : π = glueBlocks F.I F.I' hJdisj hIdisj loc comp0 := by
    symm
    exact glueBlocks_skel_eq_self a b S eS π0 F hF0 hJdisj hIdisj π hF
  have hsumglue : permSum a b π =
      permSum a b (glueBlocks F.I F.I' hJdisj hIdisj loc comp0) := by
    rw [hπglue]
  rw [hsumglue]
  rw [permSum_glueBlocks_eq F.I F.I' hJdisj hIdisj loc comp0 a b]
  have hlocEq :
      (∑ p : Fin m, ∑ x ∈ F.I p,
        if h : x ∈ F.I p then a x * b ((loc p ⟨x, h⟩).val) else 0) =
      ∑ p : Fin m,
        permSum (subseqU a (skelU F p) (F.I p))
          (subseqU b (skelU F p) (F.I' p))
          (skelLocPerm F hcardF π hπ p) := by
    have h1 := locSum_eq_locFinset (skelU F) F.I F.I'
      (fun _ => rfl) (fun p => by dsimp [skelU]; exact hcardF p) a b loc
    have h2 := sumLoc_eq_permSum (skelU F) F.I F.I'
      (fun _ => rfl) (fun p => by dsimp [skelU]; exact hcardF p) a b loc
    rw [← h1]
    rw [h2]
    apply Finset.sum_congr rfl
    intro p _
    dsimp [loc, skelLocPerm]
  have hextEq :
      (∑ x ∈ (Finset.univ : Finset (Fin n)) \
          ((Finset.univ : Finset (Fin m)).biUnion F.I),
        if h : x ∉ (Finset.univ : Finset (Fin m)).biUnion F.I then
          a x * b ((comp0 ⟨x, h⟩).val) else 0) =
      skelExtSum F a b := by
    dsimp [skelExtSum, comp0]
    apply Finset.sum_congr rfl
    intro x hx
    have hxnot : x ∉ (Finset.univ : Finset (Fin m)).biUnion F.I :=
      (Finset.mem_sdiff.mp hx).2
    have hf : π0 x = F.f x := skelOf_f_eq a b S eS π0 F hF0 hxnot
    rw [dif_pos hxnot]
    simp only [hxnot]
    have hcomp : ((restrictComp F.I F.I' π0
        (fun q => skelOf_image_eq a b S eS π0 F hF0 q)) ⟨x, hxnot⟩).val =
          π0 x := rfl
    rw [hcomp, hf]
    simp
  rw [hlocEq, hextEq]

lemma skel_target_card_le {n m : ℕ} (hm : 0 < m) (a b : Fin n → ℝ)
    (S : Finset (ℕ × ℕ)) (eS : Fin m ≃ S) (π0 : Equiv.Perm (Fin n))
    (F : Skel n m) (hF0 : skelOf a b S eS π0 = F)
    (hJdisj : ∀ p q : Fin m, p ≠ q → Disjoint (F.I p) (F.I q))
    (hIdisj : ∀ p q : Fin m, p ≠ q → Disjoint (F.I' p) (F.I' q))
    (x : ℝ) :
    ((Fintype.card {π : Equiv.Perm (Fin n) //
        permSum a b π = x ∧ skelOf a b S eS π = F} : ℝ) ≤
      (Fintype.card ((p : Fin m) → Equiv.Perm (Fin (skelU F p))) : ℝ) *
        (FinDist.sumDist (fun p : Fin m =>
          permSumDist (skelU F p) (subseqU a (skelU F p) (F.I p))
            (subseqU b (skelU F p) (F.I' p)))).Q) := by
  classical
  let u := skelU F
  let Y : Fin m → FinDist := fun p =>
    permSumDist (u p) (subseqU a (u p) (F.I p))
      (subseqU b (u p) (F.I' p))
  let Z : FinDist := FinDist.sumDist Y
  let T := {π : Equiv.Perm (Fin n) //
    permSum a b π = x ∧ skelOf a b S eS π = F}
  let LocSub := (p : Fin m) → ({z : Fin n // z ∈ F.I p} ≃
    {y : Fin n // y ∈ F.I' p})
  let locOf : T → LocSub := fun π p =>
    restrictLocal F.I F.I' π.val
      (fun q => skelOf_image_eq a b S eS π.val F π.property.2 q) p
  have hcardF := skel_card_eq_of_skel a b S eS π0 F hF0
  let hJc : ∀ p : Fin m, (F.I p).card = u p := fun _ => rfl
  let hIc : ∀ p : Fin m, (F.I' p).card = u p := fun p => by
    dsimp [u]
    exact hcardF p
  have hlocOf_inj : Function.Injective locOf := by
    intro π1 π2 hloc
    apply Subtype.ext
    apply skelLocPerm_injective a b S eS F hcardF π1.property.2 π2.property.2
    have hEq := congrArg
      (locPermEquiv u F.I F.I' hJc hIc) hloc
    simpa [u, skelLocPerm, locOf] using hEq
  let locSum : LocSub → ℝ := fun loc =>
    ∑ p : Fin m, ∑ z : {z : Fin n // z ∈ F.I p},
      a z.val * b ((loc p z).val)
  let ext := skelExtSum F a b
  have hpermSum : ∀ π : T, permSum a b π.val = locSum (locOf π) + ext := by
    intro π
    have h1 := permSum_eq_skel_local a b S eS π0 F hF0 hJdisj hIdisj
      π.val π.property.2
      (fun p => skelOf_image_eq a b S eS π.val F π.property.2 p)
    have h2 := sumLoc_eq_permSum u F.I F.I' hJc hIc a b (locOf π)
    have hlocEq : (∑ p : Fin m,
        permSum (subseqU a (u p) (F.I p))
          (subseqU b (u p) (F.I' p))
          (skelLocPerm F hcardF π.val
            (fun q => skelOf_image_eq a b S eS π.val F π.property.2 q) p)) =
        ∑ p : Fin m, ∑ z : {z : Fin n // z ∈ F.I p},
          a z.val * b ((locOf π p z).val) := by
      rw [h2]
      apply Finset.sum_congr rfl
      intro p _
      dsimp [locOf, skelLocPerm, u]
    rw [h1, hlocEq]
  let Fset : Finset LocSub :=
    (Finset.univ : Finset LocSub).filter fun loc => locSum loc = x - ext
  have hmaps : Set.MapsTo locOf ↑(Finset.univ : Finset T) ↑Fset := by
    intro π _
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hπx : permSum a b π.val = x := π.property.1
    have h := hpermSum π
    linarith
  have hcardTle : (Finset.univ : Finset T).card ≤ Fset.card :=
    Finset.card_le_card_of_injOn locOf hmaps (by
      intro a _ c _ h
      exact hlocOf_inj h)
  have hFintypeT : (Fintype.card T : ℝ) = ((Finset.univ : Finset T).card : ℝ) := by
    simp
  have hprob' : Z.prob (x - ext) =
      (Fset.card : ℝ) / ∏ p : Fin m, (Nat.factorial (u p) : ℝ) := by
    have hprob_u := sumDist_permSumDist_prob_eq_count (n := n) (m := m) hm
      u F.I F.I' hJc hIc a b (x - ext)
    dsimp [Z, Y]
    rw [hprob_u]
  have hQle : Z.prob (x - ext) ≤ Z.Q := FinDist.prob_le_Q Z _
  have hprodpos : (0 : ℝ) < ∏ p : Fin m, (Nat.factorial (u p) : ℝ) := by
    apply Finset.prod_pos
    intro p _
    exact_mod_cast Nat.factorial_pos (u p)
  have hFset_le : (Fset.card : ℝ) ≤
      (∏ p : Fin m, (Nat.factorial (u p) : ℝ)) * Z.Q := by
    rw [hprob'] at hQle
    rw [div_le_iff₀ hprodpos] at hQle
    nlinarith
  have hlocCard : (Fintype.card LocSub : ℝ) =
      ∏ p : Fin m, (Nat.factorial (u p) : ℝ) := by
    have h := card_loc_eq_prod_factorial (u := u) F.I F.I' hJc hIc
    exact_mod_cast h
  have hTypeCard : Fintype.card ((p : Fin m) → Equiv.Perm (Fin (u p))) =
      Fintype.card LocSub := by
    apply Fintype.card_congr
    exact (locPermEquiv u F.I F.I' hJc hIc).symm
  calc (Fintype.card T : ℝ)
      = ((Finset.univ : Finset T).card : ℝ) := hFintypeT
    _ ≤ (Fset.card : ℝ) := by exact_mod_cast hcardTle
    _ ≤ (∏ p : Fin m, (Nat.factorial (u p) : ℝ)) * Z.Q := hFset_le
    _ = (Fintype.card ((p : Fin m) → Equiv.Perm (Fin (skelU F p))) : ℝ) * Z.Q := by
        rw [← hlocCard, hTypeCard]

lemma skel_loc_card_le_fiber {n m : ℕ} (a b : Fin n → ℝ)
    (S : Finset (ℕ × ℕ)) (eS : Fin m ≃ S)
    (hpair : ∀ p : Fin m, (eS p).val.1 ∈ dyadicD a ∧
      (eS p).val.2 ∈ dyadicD b)
    (π0 : Equiv.Perm (Fin n)) (F : Skel n m)
    (hF0 : skelOf a b S eS π0 = F)
    (hJdisj : ∀ p q : Fin m, p ≠ q → Disjoint (F.I p) (F.I q))
    (hIdisj : ∀ p q : Fin m, p ≠ q → Disjoint (F.I' p) (F.I' q)) :
    Fintype.card ((p : Fin m) → Equiv.Perm (Fin (skelU F p))) ≤
      Fintype.card {π : Equiv.Perm (Fin n) // skelOf a b S eS π = F} := by
  classical
  let u := skelU F
  let LocType := (p : Fin m) → Equiv.Perm (Fin (u p))
  let LocSub := (p : Fin m) → ({z : Fin n // z ∈ F.I p} ≃
    {y : Fin n // y ∈ F.I' p})
  let hcardF := skel_card_eq_of_skel a b S eS π0 F hF0
  let hJc : ∀ p : Fin m, (F.I p).card = u p := fun _ => rfl
  let hIc : ∀ p : Fin m, (F.I' p).card = u p := fun p => by
    dsimp [u]
    exact hcardF p
  let eLoc : LocSub ≃ LocType := locPermEquiv u F.I F.I' hJc hIc
  let comp0 := restrictComp F.I F.I' π0
    (fun p => skelOf_image_eq a b S eS π0 F hF0 p)
  let Φ : LocType → {π : Equiv.Perm (Fin n) // skelOf a b S eS π = F} :=
    fun loc =>
      ⟨glueBlocks F.I F.I' hJdisj hIdisj (eLoc.symm loc) comp0,
        skelOf_glueBlocks_eq a b S eS hpair π0 F hF0 hJdisj hIdisj
          (eLoc.symm loc)⟩
  have hΦinj : Function.Injective Φ := by
    intro l1 l2 hEq
    have hpermEq : glueBlocks F.I F.I' hJdisj hIdisj (eLoc.symm l1) comp0 =
        glueBlocks F.I F.I' hJdisj hIdisj (eLoc.symm l2) comp0 :=
      congrArg Subtype.val hEq
    have hlocSub : eLoc.symm l1 = eLoc.symm l2 := by
      funext p
      apply Equiv.ext
      intro x
      have hx := congrArg (fun τ : Equiv.Perm (Fin n) => τ x.val) hpermEq
      have h1 := glueBlocks_apply_mem F.I F.I' hJdisj hIdisj
        (eLoc.symm l1) comp0 p x
      have h2 := glueBlocks_apply_mem F.I F.I' hJdisj hIdisj
        (eLoc.symm l2) comp0 p x
      rw [h1, h2] at hx
      exact Subtype.ext hx
    exact eLoc.symm.injective hlocSub
  exact Fintype.card_le_of_injective Φ hΦinj

noncomputable def skelQ {n m : ℕ} (a b : Fin n → ℝ)
    (S : Finset (ℕ × ℕ)) (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n)) : ℝ :=
  let F := skelOf a b S eS π
  (FinDist.sumDist (fun p : Fin m =>
    permSumDist (skelU F p) (subseqU a (skelU F p) (F.I p))
      (subseqU b (skelU F p) (F.I' p)))).Q

lemma permAtomProb_le_avg_skelQ {n m : ℕ} (hm : 0 < m)
    (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ)) (eS : Fin m ≃ S)
    (hpair : ∀ p : Fin m, (eS p).val.1 ∈ dyadicD a ∧
      (eS p).val.2 ∈ dyadicD b)
    (x : ℝ) :
    permAtomProb a b x ≤
      (1 / (Nat.factorial n : ℝ)) *
        ∑ π : Equiv.Perm (Fin n), skelQ a b S eS π := by
  classical
  let P := Equiv.Perm (Fin n)
  let skel := skelOf a b S eS
  let Img : Finset (Skel n m) := (Finset.univ : Finset P).image skel
  let Target : Finset P := (Finset.univ : Finset P).filter fun π => permSum a b π = x
  let QF : Skel n m → ℝ := fun F =>
    (FinDist.sumDist (fun p : Fin m =>
      permSumDist (skelU F p) (subseqU a (skelU F p) (F.I p))
        (subseqU b (skelU F p) (F.I' p)))).Q
  have hfiberEq : ∀ F ∈ Img,
      ((Target.filter fun π => skel π = F).card) =
        (((Finset.univ : Finset P).filter fun π =>
          permSum a b π = x ∧ skel π = F).card) := by
    intro F _
    congr 1
    ext π
    simp [Target, skel]
  have hTargetCard : (Target.card : ℝ) =
      ∑ F ∈ Img,
        (((Finset.univ : Finset P).filter fun π =>
          permSum a b π = x ∧ skel π = F).card : ℝ) := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := Target) (t := Img) (f := skel)
      (by
        intro π hπ
        exact Finset.mem_image.mpr ⟨π, Finset.mem_univ _, rfl⟩)
    rw [h]
    push_cast
    apply Finset.sum_congr rfl
    intro F hF
    exact_mod_cast hfiberEq F hF
  have hsum_bound : (Target.card : ℝ) ≤
      ∑ F ∈ Img,
        (((Finset.univ : Finset P).filter fun π => skel π = F).card : ℝ) *
          QF F := by
    rw [hTargetCard]
    apply Finset.sum_le_sum
    intro F hF
    rw [Finset.mem_image] at hF
    rcases hF with ⟨π0, _, hπ0⟩
    have hJdisj := skel_disjoint_of_skel a b S eS π0 F hpair hπ0
    have hIdisj := skel_disjoint'_of_skel a b S eS π0 F hpair hπ0
    have htarget := skel_target_card_le hm a b S eS π0 F hπ0 hJdisj hIdisj x
    have hloc := skel_loc_card_le_fiber a b S eS hpair π0 F hπ0 hJdisj hIdisj
    have hlocR : (Fintype.card ((p : Fin m) → Equiv.Perm (Fin (skelU F p))) : ℝ) ≤
        (((Finset.univ : Finset P).filter fun π => skel π = F).card : ℝ) := by
      have hc : (Fintype.card {π : Equiv.Perm (Fin n) //
          skelOf a b S eS π = F} : ℝ) =
          (((Finset.univ : Finset P).filter fun π =>
            skelOf a b S eS π = F).card : ℝ) := by
        have h := Fintype.card_subtype (fun π : Equiv.Perm (Fin n) =>
          skelOf a b S eS π = F)
        have hfilt : ({π : Equiv.Perm (Fin n) | skelOf a b S eS π = F} :
            Finset (Equiv.Perm (Fin n))) =
            (Finset.univ.filter fun π => skelOf a b S eS π = F) := by
          ext π
          simp
        rw [h, hfilt]
      have hcl : (Fintype.card {π : Equiv.Perm (Fin n) //
          skelOf a b S eS π = F} : ℝ) ≤
          (((Finset.univ : Finset P).filter fun π =>
            skelOf a b S eS π = F).card : ℝ) := le_of_eq hc
      have hloc' : (Fintype.card ((p : Fin m) → Equiv.Perm (Fin (skelU F p))) : ℝ) ≤
          (Fintype.card {π : Equiv.Perm (Fin n) // skelOf a b S eS π = F} : ℝ) := by
        exact_mod_cast hloc
      have hcl' : (Fintype.card {π : Equiv.Perm (Fin n) //
          skelOf a b S eS π = F} : ℝ) ≤
          (((Finset.univ : Finset P).filter fun π => skel π = F).card : ℝ) := by
        simpa [skel] using hcl
      exact le_trans hloc' hcl'
    have htarget' : (((Finset.univ : Finset P).filter fun π =>
          permSum a b π = x ∧ skel π = F).card : ℝ) ≤
        (Fintype.card ((p : Fin m) → Equiv.Perm (Fin (skelU F p))) : ℝ) * QF F := by
      have hfilterCard : (((Finset.univ : Finset P).filter fun π =>
            permSum a b π = x ∧ skel π = F).card : ℝ) =
          (Fintype.card {π : P //
            permSum a b π = x ∧ skel π = F} : ℝ) := by
        have h := Fintype.card_subtype (fun π : P =>
          permSum a b π = x ∧ skel π = F)
        have hf : ({π : P | permSum a b π = x ∧ skel π = F} : Finset P) =
            (Finset.univ.filter fun π =>
              permSum a b π = x ∧ skel π = F) := by
          ext π
          simp
        rw [h, hf]
      rw [hfilterCard]
      have h0 := htarget
      have hQ : QF F = (FinDist.sumDist (fun p : Fin m =>
          permSumDist (skelU F p) (subseqU a (skelU F p) (F.I p))
            (subseqU b (skelU F p) (F.I' p)))).Q := rfl
      have h0' : (Fintype.card {π : Equiv.Perm (Fin n) //
            permSum a b π = x ∧ skelOf a b S eS π = F} : ℝ) ≤
          (Fintype.card ((p : Fin m) → Equiv.Perm (Fin (skelU F p))) : ℝ) * QF F := by
        rw [hQ]
        exact h0
      simpa [P, skel] using h0'
    have hQF_nonneg : 0 ≤ QF F := FinDist.Q_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hlocR hQF_nonneg
    exact le_trans htarget' hmul
  have hsum_rewrite : (∑ F ∈ Img,
        (((Finset.univ : Finset P).filter fun π => skel π = F).card : ℝ) * QF F) =
      ∑ π : P, QF (skel π) := by
    have hmaps : ∀ π ∈ (Finset.univ : Finset P), skel π ∈ Img := by
      intro π _
      rw [Finset.mem_image]
      exact ⟨π, Finset.mem_univ _, rfl⟩
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset P))
      (t := Img) (g := skel) (f := fun π => QF (skel π)) hmaps
    rw [← hfib]
    apply Finset.sum_congr rfl
    intro F _
    have hconst : (∑ π ∈ (Finset.univ : Finset P).filter fun π => skel π = F,
        QF (skel π)) =
        ∑ _π ∈ (Finset.univ : Finset P).filter fun π => skel π = F,
          QF F := by
      apply Finset.sum_congr rfl
      intro π hπ
      rw [Finset.mem_filter] at hπ
      rw [hπ.2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hsumQ : (Target.card : ℝ) ≤ ∑ π : P, skelQ a b S eS π := by
    refine le_trans hsum_bound ?_
    rw [hsum_rewrite]
    apply Finset.sum_le_sum
    intro π _
    simp [skelQ, QF, skel]
  have hfacpos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  have h1 : (Target.card : ℝ) / (Nat.factorial n : ℝ) ≤
      (∑ π : P, skelQ a b S eS π) / (Nat.factorial n : ℝ) :=
    div_le_div_of_nonneg_right hsumQ (le_of_lt hfacpos)
  calc permAtomProb a b x
      = (Target.card : ℝ) / (Nat.factorial n : ℝ) := rfl
    _ ≤ (∑ π : P, skelQ a b S eS π) / (Nat.factorial n : ℝ) := h1
    _ = (1 / (Nat.factorial n : ℝ)) *
          ∑ π : Equiv.Perm (Fin n), skelQ a b S eS π := by
        ring

lemma powersetCard_filter_emb {b n : ℕ} (emb : Fin b ↪ Fin n)
    (J : Finset (Fin n)) (hJ : J = (Finset.univ : Finset (Fin b)).map emb)
    (u : ℕ) (P : Finset (Fin n) → Prop) [DecidablePred P] :
    (((Finset.univ : Finset (Fin b)).powersetCard u).filter
        fun S => P (S.map emb)).card =
      ((J.powersetCard u).filter P).card := by
  classical
  refine Finset.card_bij (fun S _ => S.map emb) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, hS.2⟩
    · rw [hJ, Finset.map_subset_map]
      exact Finset.subset_univ S
    · rw [Finset.card_map]
      exact hS.1.2
  · intro S1 _ S2 _ h
    exact Finset.map_inj.mp h
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    let S : Finset (Fin b) := Finset.univ.filter fun r => emb r ∈ T
    have hmap : S.map emb = T := by
      apply Finset.Subset.antisymm
      · intro x hx
        rw [Finset.mem_map] at hx
        rcases hx with ⟨r, hr, rfl⟩
        rw [Finset.mem_filter] at hr
        exact hr.2
      · intro x hx
        rw [Finset.mem_map]
        have hxJ : x ∈ J := hT.1.1 hx
        rw [hJ, Finset.mem_map] at hxJ
        rcases hxJ with ⟨r, _, rfl⟩
        refine ⟨r, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hx⟩
    have hScard : S.card = u := by
      have hc := Finset.card_map emb (s := S)
      rw [hmap] at hc
      omega
    refine ⟨S, ?_, hmap⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hScard⟩, by rw [hmap]; exact hT.2⟩

lemma block_bad_T_count_le {n b : ℕ} (J : Finset (Fin n)) (hJ : J.card = b)
    (a : Fin n → ℝ)
    (hmax : ∀ v : ℝ,
      ((J.filter fun i => a i = v).card : ℝ) ≤ (b : ℝ) / 2)
    (v : ℝ) (hv : v ∈ J.image a)
    (u : ℕ) (hu0 : 0 < u) (hub : u < b) :
    (((J.powersetCard u).filter fun T =>
        (2 * (u : ℝ) / 3) <
          ((T.filter fun i => a i = v).card : ℝ)).card : ℝ) ≤
      (Nat.choose b u : ℝ) *
        (((b : ℝ) + 1) * Real.exp (-(u : ℝ) / 64)) := by
  classical
  have hbpos : 0 < b := by omega
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbpos
  let eJ : Fin b ≃ {i : Fin n // i ∈ J} :=
    (Finset.equivFinOfCardEq hJ).symm
  let fEmb : Fin b → Fin n := fun r => (eJ r).val
  have hfEmb_inj : Function.Injective fEmb := by
    intro r1 r2 h
    exact eJ.injective (Subtype.ext h)
  let emb : Fin b ↪ Fin n := ⟨fEmb, hfEmb_inj⟩
  have hJmap : J = (Finset.univ : Finset (Fin b)).map emb := by
    ext x
    constructor
    · intro hx
      let r := eJ.symm ⟨x, hx⟩
      rw [Finset.mem_map]
      exact ⟨r, Finset.mem_univ _, by simp [emb, fEmb, r]⟩
    · intro hx
      rw [Finset.mem_map] at hx
      rcases hx with ⟨r, _, rfl⟩
      exact (eJ r).property
  let Fv : Finset (Fin n) := J.filter fun i => a i = v
  let Kv : Finset (Fin n) := J \ Fv
  have hFv_sub : Fv ⊆ J := Finset.filter_subset _ _
  have hKv_card : Kv.card = b - Fv.card := by
    dsimp [Kv]
    rw [Finset.card_sdiff]
    have hInter : Fv ∩ J = Fv := Finset.inter_eq_left.mpr hFv_sub
    rw [hInter, hJ]
  have hFv_pos : 0 < Fv.card := by
    rw [Finset.mem_image] at hv
    rcases hv with ⟨i, hiJ, hiv⟩
    have hiF : i ∈ Fv := by
      dsimp [Fv]
      rw [Finset.mem_filter]
      exact ⟨hiJ, hiv⟩
    exact Finset.card_pos.mpr ⟨i, hiF⟩
  have hFv_le : (Fv.card : ℝ) ≤ (b : ℝ) / 2 := by
    have h := hmax v
    simpa [Fv] using h
  have hFv_le_half_nat : Fv.card ≤ b / 2 := by
    have : Fv.card ≤ b := by
      rw [← hJ]
      exact Finset.card_le_card hFv_sub
    have h2 : 2 * Fv.card ≤ b := by
      have hR : 2 * (Fv.card : ℝ) ≤ (b : ℝ) := by linarith
      exact_mod_cast hR
    omega
  have hKv_pos : 0 < Kv.card := by
    rw [hKv_card]
    omega
  have hKv_lt : Kv.card < b := by
    rw [hKv_card]
    omega
  let Kvb : Finset (Fin b) := Finset.univ.filter fun r => fEmb r ∈ Kv
  have hKvb_card : Kvb.card = Kv.card := by
    have hmap : Kvb.map emb = Kv := by
      apply Finset.Subset.antisymm
      · intro x hx
        rw [Finset.mem_map] at hx
        rcases hx with ⟨r, hr, rfl⟩
        dsimp [Kvb] at hr
        rw [Finset.mem_filter] at hr
        exact hr.2
      · intro x hx
        have hxJ : x ∈ J := by
          dsimp [Kv] at hx
          exact (Finset.mem_sdiff.mp hx).1
        rw [hJmap, Finset.mem_map] at hxJ
        rcases hxJ with ⟨r, _, rfl⟩
        rw [Finset.mem_map]
        refine ⟨r, ?_, rfl⟩
        dsimp [Kvb]
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hx⟩
    have hc := Finset.card_map emb (s := Kvb)
    rw [hmap] at hc
    omega
  have hFv_le_b : Fv.card ≤ b := by
    rw [← hJ]
    exact Finset.card_le_card hFv_sub
  have hKv_ge : (b : ℝ) / 2 ≤ (Kvb.card : ℝ) := by
    rw [hKvb_card, hKv_card, Nat.cast_sub hFv_le_b]
    linarith
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu0
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbpos
  have hratio_ge : (u : ℝ) / 2 ≤ ((u : ℝ) / (b : ℝ)) * (Kvb.card : ℝ) := by
    have hnonneg : 0 ≤ (u : ℝ) / (b : ℝ) := div_nonneg huR.le hbR.le
    have hmul := mul_le_mul_of_nonneg_left hKv_ge hnonneg
    have hcalc : ((u : ℝ) / (b : ℝ)) * ((b : ℝ) / 2) = (u : ℝ) / 2 := by
      field_simp [hbR.ne']
    linarith
  let BadFin : Finset (Finset (Fin b)) :=
    ((Finset.univ : Finset (Fin b)).powersetCard u).filter fun S =>
      (2 * (u : ℝ) / 3) <
        ((S.filter fun r => a (fEmb r) = v).card : ℝ)
  have hBadP_eq : BadFin.card =
      (((Finset.univ : Finset (Fin b)).powersetCard u).filter fun S =>
        (2 * (u : ℝ) / 3) <
          (((S.map emb).filter fun i => a i = v).card : ℝ)).card := by
    congr 1
    apply Finset.filter_congr
    intro S _
    have hcardfilter : ((S.map emb).filter fun i => a i = v).card =
        (S.filter fun r => a (fEmb r) = v).card := by
      rw [Finset.filter_map, Finset.card_map]
      rfl
    rw [hcardfilter]
  have hbad_eq_original :
      (((Finset.univ : Finset (Fin b)).powersetCard u).filter fun S =>
        (2 * (u : ℝ) / 3) <
          (((S.map emb).filter fun i => a i = v).card : ℝ)).card =
      ((J.powersetCard u).filter fun T =>
        (2 * (u : ℝ) / 3) <
          ((T.filter fun i => a i = v).card : ℝ)).card :=
    powersetCard_filter_emb emb J hJmap u
      (fun T => (2 * (u : ℝ) / 3) <
        ((T.filter fun i => a i = v).card : ℝ))
  let Fvb : Finset (Fin b) := Finset.univ.filter fun r => fEmb r ∈ Fv
  let HpzSet : Finset (Finset (Fin b)) :=
    ((Finset.univ : Finset (Fin b)).powersetCard u).filter fun S =>
      ((S ∩ Kvb).card : ℝ) ≤
        (1 - (1 / 4 : ℝ)) * ((u : ℝ) / (b : ℝ)) * (Kvb.card : ℝ)
  have hsubset_hpz : BadFin ⊆ HpzSet := by
    intro S hS
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨hS.1, ?_⟩
    have hScard : S.card = u := (Finset.mem_powersetCard.mp hS.1).2
    have hFfilter : (S.filter fun r => a (fEmb r) = v) = S ∩ Fvb := by
      ext r
      constructor
      · intro hr
        rw [Finset.mem_filter] at hr
        refine Finset.mem_inter.mpr ⟨hr.1, ?_⟩
        dsimp only [Fvb]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [Fv]
        rw [Finset.mem_filter]
        exact ⟨(eJ r).property, hr.2⟩
      · intro hr
        rw [Finset.mem_inter] at hr
        rw [Finset.mem_filter]
        refine ⟨hr.1, ?_⟩
        dsimp only [Fvb] at hr
        rw [Finset.mem_filter] at hr
        dsimp only [Fv] at hr
        rw [Finset.mem_filter] at hr
        exact hr.2.2.2
    have hKfilter : (S.filter fun r => ¬ a (fEmb r) = v) = S ∩ Kvb := by
      ext r
      constructor
      · intro hr
        rw [Finset.mem_filter] at hr
        refine Finset.mem_inter.mpr ⟨hr.1, ?_⟩
        dsimp [Kvb]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp [Kv]
        rw [Finset.mem_sdiff]
        refine ⟨(eJ r).property, ?_⟩
        intro hFv
        exact hr.2 (Finset.mem_filter.mp hFv).2
      · intro hr
        rw [Finset.mem_inter] at hr
        rw [Finset.mem_filter]
        refine ⟨hr.1, ?_⟩
        have hKvb := hr.2
        dsimp [Kvb] at hKvb
        rw [Finset.mem_filter] at hKvb
        have hKv := hKvb.2
        dsimp [Kv] at hKv
        rw [Finset.mem_sdiff] at hKv
        intro hav
        exact hKv.2 (Finset.mem_filter.mpr ⟨hKv.1, hav⟩)
    have hsumreb : (S ∩ Fvb).card + (S ∩ Kvb).card = u := by
      rw [← hScard, ← hFfilter, ← hKfilter]
      exact Finset.card_filter_add_card_filter_not _
    have hAB : ((S ∩ Fvb).card : ℝ) + ((S ∩ Kvb).card : ℝ) = (u : ℝ) := by
      have := congrArg (fun x : ℕ => (x : ℝ)) hsumreb
      simpa using this
    have hbadA : (2 * (u : ℝ) / 3) < ((S ∩ Fvb).card : ℝ) := by
      rw [← hFfilter]
      exact hS.2
    have hBlt : ((S ∩ Kvb).card : ℝ) < (u : ℝ) / 3 := by linarith
    have hthr : (u : ℝ) / 3 ≤
        (1 - (1 / 4 : ℝ)) * ((u : ℝ) / (b : ℝ)) * (Kvb.card : ℝ) := by
      nlinarith [hratio_ge, huR]
    exact le_of_lt (lt_of_lt_of_le hBlt hthr)
  have hchoose_posR : (0 : ℝ) < (Nat.choose b u : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_of_lt hub)
  have hpz := hpz_fixsum_chernoff_proved (N := b) Kvb u (1 / 4 : ℝ)
    hu0 hub (by simpa [hKvb_card] using hKv_pos)
    (by norm_num) (by norm_num)
  have hBad_le_Hpz : (BadFin.card : ℝ) ≤ (HpzSet.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset_hpz
  have hHpz_le : (HpzSet.card : ℝ) ≤
      (Nat.choose b u : ℝ) *
        (((b : ℝ) + 1) * Real.exp
          (-((1 / 4 : ℝ) ^ 2 * ((u : ℝ) / (b : ℝ)) * (Kvb.card : ℝ)) / 2)) := by
    have hpz' : (HpzSet.card : ℝ) / (Nat.choose b u : ℝ) ≤
        (((b : ℝ) + 1) * Real.exp
          (-((1 / 4 : ℝ) ^ 2 * ((u : ℝ) / (b : ℝ)) * (Kvb.card : ℝ)) / 2)) := by
      simpa [HpzSet] using hpz
    have hm := (div_le_iff₀ hchoose_posR).mp hpz'
    simpa [mul_comm, mul_left_comm, mul_assoc] using hm
  have hexp_le :
      Real.exp (-((1 / 4 : ℝ) ^ 2 * ((u : ℝ) / (b : ℝ)) * (Kvb.card : ℝ)) / 2) ≤
        Real.exp (-(u : ℝ) / 64) := by
    apply Real.exp_le_exp.mpr
    have hE : (u : ℝ) / 64 ≤
        (1 / 4 : ℝ) ^ 2 * ((u : ℝ) / (b : ℝ)) * (Kvb.card : ℝ) / 2 := by
      nlinarith [hratio_ge, huR]
    linarith
  have hBadFin_real : (BadFin.card : ℝ) ≤
      (Nat.choose b u : ℝ) *
        (((b : ℝ) + 1) * Real.exp (-(u : ℝ) / 64)) := by
    refine le_trans hBad_le_Hpz (le_trans hHpz_le ?_)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
  calc (((J.powersetCard u).filter fun T =>
          (2 * (u : ℝ) / 3) <
            ((T.filter fun i => a i = v).card : ℝ)).card : ℝ)
      = (BadFin.card : ℝ) := by
        rw [← hbad_eq_original, ← hBadP_eq]
    _ ≤ _ := hBadFin_real

lemma fiber_count_k_subset_inter_le {n : ℕ} (J T : Finset (Fin n))
    (_hTJ : T ⊆ J) (k : ℕ) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S =>
        S ∩ J = T).card ≤ Nat.choose (n - J.card) (k - T.card) := by
  classical
  let U : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ J
  let L : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S => S ∩ J = T
  let R : Finset (Finset (Fin n)) := U.powersetCard (k - T.card)
  have hRcard : R.card = Nat.choose (n - J.card) (k - T.card) := by
    dsimp [R, U]
    rw [Finset.card_powersetCard]
    congr 1
    rw [Finset.card_sdiff]
    simp
  have hmaps : Set.MapsTo (fun S : Finset (Fin n) => S \ J) (L : Set _) (R : Set _) := by
    intro S hS
    change S \ J ∈ R
    have hSf : S ∈ L := by simpa using hS
    rw [Finset.mem_filter] at hSf
    rcases hSf with ⟨hSpc, hST⟩
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hSpc).2
    dsimp [R]
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2⟩
    · rw [Finset.card_sdiff]
      have hInter : J ∩ S = T := by
        rw [Finset.inter_comm]
        exact hST
      rw [hInter, hScard]
  have hinj : Set.InjOn (fun S : Finset (Fin n) => S \ J) (L : Set _) := by
    intro S1 hS1 S2 hS2 hEq
    change S1 \ J = S2 \ J at hEq
    rw [Finset.mem_coe, Finset.mem_filter] at hS1 hS2
    have hT1 : S1 ∩ J = T := hS1.2
    have hT2 : S2 ∩ J = T := hS2.2
    ext x
    constructor
    · intro hx
      by_cases hxJ : x ∈ J
      · have hxT : x ∈ T := by
          rw [← hT1]
          exact Finset.mem_inter.mpr ⟨hx, hxJ⟩
        have hxT2 : x ∈ T := hxT
        rw [← hT2] at hxT2
        exact (Finset.mem_inter.mp hxT2).1
      · have hxS1 : x ∈ S1 \ J := Finset.mem_sdiff.mpr ⟨hx, hxJ⟩
        rw [hEq] at hxS1
        exact (Finset.mem_sdiff.mp hxS1).1
    · intro hx
      by_cases hxJ : x ∈ J
      · have hxT : x ∈ T := by
          rw [← hT2]
          exact Finset.mem_inter.mpr ⟨hx, hxJ⟩
        have hxT1 : x ∈ T := hxT
        rw [← hT1] at hxT1
        exact (Finset.mem_inter.mp hxT1).1
      · have hxS2 : x ∈ S2 \ J := Finset.mem_sdiff.mpr ⟨hx, hxJ⟩
        rw [← hEq] at hxS2
        exact (Finset.mem_sdiff.mp hxS2).1
  have hcardle := Finset.card_le_card_of_injOn (fun S : Finset (Fin n) => S \ J)
    hmaps hinj
  calc L.card ≤ R.card := hcardle
    _ = Nat.choose (n - J.card) (k - T.card) := hRcard

lemma sum_choose_mul_choose_le (n b k : ℕ) (hb : b ≤ n) :
    (∑ u ∈ Finset.range (min b k + 1),
      Nat.choose b u * Nat.choose (n - b) (k - u)) ≤ Nat.choose n k := by
  classical
  let f : ℕ → ℕ := fun u => Nat.choose b u * Nat.choose (n - b) (k - u)
  have hsub : Finset.range (min b k + 1) ⊆ Finset.range (k + 1) := by
    intro u hu
    rw [Finset.mem_range] at hu ⊢
    omega
  have hzero : ∀ u ∈ Finset.range (k + 1),
      u ∉ Finset.range (min b k + 1) → f u = 0 := by
    intro u hu hunot
    have huk : u ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have hmin : min b k = b := by
      by_contra hne
      have hminlt : min b k < b := by
        have hle := Nat.min_le_left b k
        have hle' := Nat.min_le_right b k
        omega
      have hrange : u < min b k + 1 := by omega
      exact hunot (Finset.mem_range.mpr hrange)
    have hub : b < u := by
      have : ¬ u < min b k + 1 := fun h => hunot (Finset.mem_range.mpr h)
      omega
    have hchoose0 : Nat.choose b u = 0 := Nat.choose_eq_zero_of_lt hub
    simp [f, hchoose0]
  have hsum_subset : (∑ u ∈ Finset.range (min b k + 1), f u) =
      ∑ u ∈ Finset.range (k + 1), f u :=
    Finset.sum_subset hsub hzero
  rw [hsum_subset]
  have hanti := (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun ij : ℕ × ℕ => Nat.choose b ij.1 * Nat.choose (n - b) ij.2) k).symm
  rw [hanti]
  have hchoose : Nat.choose n k =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        Nat.choose b ij.1 * Nat.choose (n - b) ij.2 := by
    conv_lhs => rw [show n = b + (n - b) from (Nat.add_sub_of_le hb).symm]
    exact Nat.add_choose_eq b (n - b) k
  rw [hchoose]

lemma block_mult_value_subset_count_le {n b : ℕ} (J : Finset (Fin n))
    (hJ : J.card = b) (hbpos : 0 < b) (hble : b ≤ n)
    (a : Fin n → ℝ)
    (hmax : ∀ v : ℝ,
      ((J.filter fun i => a i = v).card : ℝ) ≤ (b : ℝ) / 2)
    (v : ℝ) (hv : v ∈ J.image a) (k : ℕ) (Tlow : ℕ) :
    (((
        (((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S =>
          Tlow < (S ∩ J).card ∧
          (2 * ((S ∩ J).card : ℝ) / 3) <
            (((S ∩ J).filter fun i => a i = v).card : ℝ))).card
      ) : ℝ) ≤
      (Nat.choose n k : ℝ) *
        (((b : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64)) := by
  classical
  let Sset : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S =>
      Tlow < (S ∩ J).card ∧
      (2 * ((S ∩ J).card : ℝ) / 3) <
        (((S ∩ J).filter fun i => a i = v).card : ℝ)
  let Tbad : Finset (Finset (Fin n)) :=
    (J.powerset).filter fun T =>
      T.card ≤ k ∧ Tlow < T.card ∧
      (2 * (T.card : ℝ) / 3) <
        ((T.filter fun i => a i = v).card : ℝ)
  have hmaps : Set.MapsTo (fun S : Finset (Fin n) => S ∩ J)
      (Sset : Set (Finset (Fin n))) (J.powerset : Set (Finset (Fin n))) := by
    intro S hS
    change S ∩ J ∈ J.powerset
    rw [Finset.mem_powerset]
    exact Finset.inter_subset_right
  have hfib := Finset.card_eq_sum_card_fiberwise (s := Sset)
    (t := J.powerset) (f := fun S : Finset (Fin n) => S ∩ J) hmaps
  have hfiber_bound : ∀ T ∈ J.powerset,
      ((Sset.filter fun S => S ∩ J = T).card : ℝ) ≤
        if T ∈ Tbad then (Nat.choose (n - b) (k - T.card) : ℝ) else 0 := by
    intro T hT
    by_cases hTbad : T ∈ Tbad
    · rw [if_pos hTbad]
      have hTJ : T ⊆ J := Finset.mem_powerset.mp hT
      have hsub : (Sset.filter fun S => S ∩ J = T) ⊆
          (((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S =>
            S ∩ J = T) := by
        intro S hS
        rw [Finset.mem_filter] at hS ⊢
        rcases hS with ⟨hSS, hST⟩
        have hSS' := hSS
        rw [Finset.mem_filter] at hSS'
        exact ⟨hSS'.1, hST⟩
      have hcardle := Finset.card_le_card hsub
      have hle := fiber_count_k_subset_inter_le J T hTJ k
      rw [← hJ]
      exact_mod_cast le_trans hcardle hle
    · rw [if_neg hTbad]
      have hempty : (Sset.filter fun S => S ∩ J = T) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro S hSS hST
        have hSS' := hSS
        rw [Finset.mem_filter] at hSS'
        rcases hSS' with ⟨hSpc, hP⟩
        have hSk : S.card = k := (Finset.mem_powersetCard.mp hSpc).2
        have hpred : Tlow < T.card ∧
            (2 * (T.card : ℝ) / 3) <
              ((T.filter fun i => a i = v).card : ℝ) := by
          rw [← hST]
          exact hP
        have hTsubJ : T ⊆ J := Finset.mem_powerset.mp hT
        have hTcard : T.card ≤ k := by
          rw [← hST]
          calc (S ∩ J).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
            _ = k := hSk
        exact hTbad (Finset.mem_filter.mpr ⟨hT, hTcard, hpred.1, hpred.2⟩)
      rw [hempty]
      norm_num
  have hSset_le : (Sset.card : ℝ) ≤
      ∑ T ∈ Tbad, (Nat.choose (n - b) (k - T.card) : ℝ) := by
    have hfib_real : (Sset.card : ℝ) =
        ∑ T ∈ J.powerset, ((Sset.filter fun S => S ∩ J = T).card : ℝ) := by
      exact_mod_cast hfib
    rw [hfib_real]
    calc (∑ T ∈ J.powerset, ((Sset.filter fun S => S ∩ J = T).card : ℝ))
        ≤ ∑ T ∈ J.powerset,
            (if T ∈ Tbad then (Nat.choose (n - b) (k - T.card) : ℝ) else 0) :=
          Finset.sum_le_sum hfiber_bound
      _ = ∑ T ∈ Tbad, (Nat.choose (n - b) (k - T.card) : ℝ) := by
          rw [← Finset.sum_filter]
          have hset : (J.powerset.filter fun a => a ∈ Tbad) = Tbad := by
            ext T
            simp [Tbad]
          rw [hset]
  let TbadU : ℕ → Finset (Finset (Fin n)) := fun u =>
    Tbad.filter fun T => T.card = u
  have hmapsU : ∀ T ∈ Tbad, T.card ∈ Finset.range (min b k + 1) := by
    intro T hT
    rw [Finset.mem_filter] at hT
    rcases hT with ⟨hTJ, hTcardle, _⟩
    have hTb : T.card ≤ b := by
      rw [← hJ]
      exact Finset.card_le_card (Finset.mem_powerset.mp hTJ)
    rw [Finset.mem_range]
    omega
  have hfiber_card := Finset.sum_fiberwise_of_maps_to (s := Tbad)
    (t := Finset.range (min b k + 1)) (g := fun T : Finset (Fin n) => T.card)
    (f := fun T : Finset (Fin n) => (Nat.choose (n - b) (k - T.card) : ℝ))
    hmapsU
  have hbadT_count : ∀ u ∈ Finset.range (min b k + 1),
      ((TbadU u).card : ℝ) ≤
        (Nat.choose b u : ℝ) *
          (((b : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64)) := by
    intro u hu
    have huk : u ≤ k := by
      rw [Finset.mem_range] at hu
      have := Nat.min_le_right b k
      omega
    have hub : u ≤ b := by
      rw [Finset.mem_range] at hu
      have := Nat.min_le_left b k
      omega
    by_cases hu0 : u = 0
    · subst u
      have hempty : TbadU 0 = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro T hTbad hTcard
        rw [Finset.mem_filter] at hTbad
        rcases hTbad with ⟨_, _, hTlow, _⟩
        rw [hTcard] at hTlow
        omega
      rw [hempty]
      norm_num
      positivity
    · by_cases hub_eq : u = b
      · subst u
        have hempty : TbadU b = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro T hTbad hTcard
          rw [Finset.mem_filter] at hTbad
          rcases hTbad with ⟨hTJ, _, _, hmult⟩
          have hTJsub : T ⊆ J := Finset.mem_powerset.mp hTJ
          have hTeq : T = J := by
            apply Finset.eq_of_subset_of_card_le hTJsub
            rw [hJ, hTcard]
          rw [hTeq] at hmult
          have hJcardR : (J.card : ℝ) = (b : ℝ) := by exact_mod_cast hJ
          rw [hJcardR] at hmult
          have hFvle := hmax v
          have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbpos
          nlinarith
        rw [hempty]
        norm_num
        positivity
      · have hu0pos : 0 < u := by omega
        have hub_lt : u < b := by omega
        let TbadU_sub : Finset (Finset (Fin n)) :=
          (J.powersetCard u).filter fun T =>
            (2 * (u : ℝ) / 3) <
              ((T.filter fun i => a i = v).card : ℝ)
        have hsub : TbadU u ⊆ TbadU_sub := by
          intro T hT
          rw [Finset.mem_filter] at hT
          rcases hT with ⟨hTbad, hTcard⟩
          rw [Finset.mem_filter] at hTbad
          rcases hTbad with ⟨hTJ, _, hTlow, hmult⟩
          rw [Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rw [Finset.mem_powersetCard]
            exact ⟨Finset.mem_powerset.mp hTJ, hTcard⟩
          · rw [← hTcard]
            exact hmult
        have hle1 : (TbadU u).card ≤ TbadU_sub.card := Finset.card_le_card hsub
        have hle2 := block_bad_T_count_le J hJ a hmax v hv u hu0pos hub_lt
        have hle2' : (TbadU_sub.card : ℝ) ≤
            (Nat.choose b u : ℝ) *
              (((b : ℝ) + 1) * Real.exp (-(u : ℝ) / 64)) := by
          simpa [TbadU_sub] using hle2
        have hle1R : ((TbadU u).card : ℝ) ≤ (TbadU_sub.card : ℝ) := by
          exact_mod_cast hle1
        by_cases htu : Tlow < u
        · have hle_u := le_trans hle1R hle2'
          have hexp : Real.exp (-(u : ℝ) / 64) ≤
              Real.exp (-(Tlow : ℝ) / 64) := by
            apply Real.exp_le_exp.mpr
            have hcast : (Tlow : ℝ) < (u : ℝ) := by exact_mod_cast htu
            linarith
          have hRHS_le : (Nat.choose b u : ℝ) *
                (((b : ℝ) + 1) * Real.exp (-(u : ℝ) / 64)) ≤
              (Nat.choose b u : ℝ) *
                (((b : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hexp (by positivity)
          exact le_trans hle_u hRHS_le
        · have hempty : TbadU u = ∅ := by
            apply Finset.filter_eq_empty_iff.mpr
            intro T hTbad hTcard
            rw [Finset.mem_filter] at hTbad
            rcases hTbad with ⟨_, _, hTlow, _⟩
            rw [hTcard] at hTlow
            omega
          rw [hempty]
          norm_num
          positivity
  have hSset_le2 : (Sset.card : ℝ) ≤
      ∑ u ∈ Finset.range (min b k + 1),
        ((TbadU u).card : ℝ) * (Nat.choose (n - b) (k - u) : ℝ) := by
    refine le_trans hSset_le ?_
    rw [← hfiber_card]
    apply Finset.sum_le_sum
    intro u hu
    have hconst : (∑ T ∈ TbadU u,
        (Nat.choose (n - b) (k - T.card) : ℝ)) =
        ((TbadU u).card : ℝ) * (Nat.choose (n - b) (k - u) : ℝ) := by
      have hinner : ∀ T ∈ TbadU u,
          (Nat.choose (n - b) (k - T.card) : ℝ) =
            (Nat.choose (n - b) (k - u) : ℝ) := by
        intro T hT
        rw [Finset.mem_filter] at hT
        rw [hT.2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
  have hsum_step : (∑ u ∈ Finset.range (min b k + 1),
        ((TbadU u).card : ℝ) * (Nat.choose (n - b) (k - u) : ℝ)) ≤
      ∑ u ∈ Finset.range (min b k + 1),
        ((Nat.choose b u : ℝ) *
          (((b : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64))) *
          (Nat.choose (n - b) (k - u) : ℝ) := by
    apply Finset.sum_le_sum
    intro u hu
    apply mul_le_mul_of_nonneg_right (hbadT_count u hu) (by positivity)
  have hsumV : (∑ u ∈ Finset.range (min b k + 1),
        ((Nat.choose b u : ℝ) *
          (((b : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64))) *
          (Nat.choose (n - b) (k - u) : ℝ)) ≤
      (Nat.choose n k : ℝ) *
        (((b : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64)) := by
    have hfactor : (∑ u ∈ Finset.range (min b k + 1),
        ((Nat.choose b u : ℝ) *
          (((b : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64))) *
          (Nat.choose (n - b) (k - u) : ℝ)) =
        (((b : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64)) *
          (∑ u ∈ Finset.range (min b k + 1),
            (Nat.choose b u : ℝ) * (Nat.choose (n - b) (k - u) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [hfactor]
    have hvand := sum_choose_mul_choose_le n b k hble
    have hvandR : (∑ u ∈ Finset.range (min b k + 1),
          (Nat.choose b u : ℝ) * (Nat.choose (n - b) (k - u) : ℝ)) ≤
        (Nat.choose n k : ℝ) := by
      exact_mod_cast hvand
    calc (((b : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64)) *
          (∑ u ∈ Finset.range (min b k + 1),
            (Nat.choose b u : ℝ) * (Nat.choose (n - b) (k - u) : ℝ))
        ≤ (((b : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64)) *
            (Nat.choose n k : ℝ) :=
          mul_le_mul_of_nonneg_left hvandR (by positivity)
      _ = (Nat.choose n k : ℝ) *
            (((b : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64)) := by ring
  exact le_trans hSset_le2 (le_trans hsum_step hsumV)

def blockBadPred {n : ℕ} (J : Finset (Fin n)) (a : Fin n → ℝ) (Tlow : ℕ)
    (S : Finset (Fin n)) : Prop :=
  (S ∩ J).card ≤ Tlow ∨
  ∃ v : ℝ, Tlow < (S ∩ J).card ∧
    (2 * ((S ∩ J).card : ℝ) / 3) <
      (((S ∩ J).filter fun i => a i = v).card : ℝ)

lemma block_bad_subset_count_le {n : ℕ} (hn : 2 ≤ n)
    (J : Finset (Fin n)) (hJpos : 0 < J.card)
    (a : Fin n → ℝ)
    (hmax : ∀ v : ℝ,
      ((J.filter fun i => a i = v).card : ℝ) ≤ (J.card : ℝ) / 2)
    (k : ℕ) (hk0 : 0 < k) (hk_le : k ≤ n)
    (Tlow : ℕ)
    (hTlow_le : (Tlow : ℝ) ≤
      (k : ℝ) * (J.card : ℝ) / (2 * (n : ℝ))) :
    (Finset.card (((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (blockBadPred J a Tlow)) : ℝ) ≤
      (Nat.choose n k : ℝ) *
        (((n : ℝ) + 1) *
            Real.exp (-((k : ℝ) * (J.card : ℝ) / ((n : ℝ) * 8))) +
          (J.card : ℝ) *
            (((J.card : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64))) := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hbposR : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJpos
  let Spc : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powersetCard k
  let Bad : Finset (Finset (Fin n)) := Spc.filter (blockBadPred J a Tlow)
  let Bad1 : Finset (Finset (Fin n)) := Spc.filter fun S => (S ∩ J).card ≤ Tlow
  let Bad2 : Finset (Finset (Fin n)) := Spc.filter fun S =>
    ∃ v : ℝ, Tlow < (S ∩ J).card ∧
      (2 * ((S ∩ J).card : ℝ) / 3) <
        (((S ∩ J).filter fun i => a i = v).card : ℝ)
  have hBad_sub : Bad ⊆ Bad1 ∪ Bad2 := by
    intro S hS
    rw [Finset.mem_filter] at hS
    rcases hS with ⟨hSpc, hOr⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hOr with h1 | h2
    · exact Or.inl ⟨hSpc, h1⟩
    · exact Or.inr ⟨hSpc, h2⟩
  have hBad_card : (Bad.card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
    have h1 : Bad.card ≤ (Bad1 ∪ Bad2).card := Finset.card_le_card hBad_sub
    have h2 : (Bad1 ∪ Bad2).card ≤ Bad1.card + Bad2.card := Finset.card_union_le _ _
    have h3 : Bad.card ≤ Bad1.card + Bad2.card := le_trans h1 h2
    exact_mod_cast h3
  have hBad1_bound : (Bad1.card : ℝ) ≤
      (Nat.choose n k : ℝ) *
        (((n : ℝ) + 1) *
          Real.exp (-((k : ℝ) * (J.card : ℝ) / ((n : ℝ) * 8)))) := by
    by_cases hkl : k < n
    · let Hpz1 : Finset (Finset (Fin n)) := Spc.filter fun S =>
        ((S ∩ J).card : ℝ) ≤
          (1 - (1 / 2 : ℝ)) * ((k : ℝ) / (n : ℝ)) * (J.card : ℝ)
      have hsub : Bad1 ⊆ Hpz1 := by
        intro S hS
        rw [Finset.mem_filter] at hS ⊢
        refine ⟨hS.1, ?_⟩
        have hU := hS.2
        have hU_R : ((S ∩ J).card : ℝ) ≤ (Tlow : ℝ) := by exact_mod_cast hU
        have hthr : (Tlow : ℝ) ≤
            (1 - (1 / 2 : ℝ)) * ((k : ℝ) / (n : ℝ)) * (J.card : ℝ) := by
          have heq : (1 - (1 / 2 : ℝ)) * ((k : ℝ) / (n : ℝ)) * (J.card : ℝ) =
              (k : ℝ) * (J.card : ℝ) / (2 * (n : ℝ)) := by
            field_simp [hnpos.ne']
            ring
          rw [heq]
          exact hTlow_le
        linarith
      have hcardle : (Bad1.card : ℝ) ≤ (Hpz1.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hpz := hpz_fixsum_chernoff_proved (N := n) J k (1 / 2 : ℝ)
        hk0 hkl hJpos (by norm_num) (by norm_num)
      have hchoose_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by
        exact_mod_cast Nat.choose_pos hk_le
      have hpz' : (Hpz1.card : ℝ) / (Nat.choose n k : ℝ) ≤
          ((n : ℝ) + 1) * Real.exp
            (-((1 / 2 : ℝ) ^ 2 * ((k : ℝ) / (n : ℝ)) * (J.card : ℝ)) / 2) := by
        simpa [Hpz1, Spc] using hpz
      have hm := (div_le_iff₀ hchoose_pos).mp hpz'
      have hcard_le : (Hpz1.card : ℝ) ≤
          (Nat.choose n k : ℝ) *
            (((n : ℝ) + 1) * Real.exp
              (-((1 / 2 : ℝ) ^ 2 * ((k : ℝ) / (n : ℝ)) * (J.card : ℝ)) / 2)) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hm
      have hexp_eq :
          Real.exp (-((1 / 2 : ℝ) ^ 2 * ((k : ℝ) / (n : ℝ)) * (J.card : ℝ)) / 2) =
            Real.exp (-((k : ℝ) * (J.card : ℝ) / ((n : ℝ) * 8))) := by
        congr 1
        field_simp [hnpos.ne']
        ring
      rw [hexp_eq] at hcard_le
      exact le_trans hcardle hcard_le
    · have hkn : k = n := by omega
      have hempty : Bad1 = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro S hSpc hU
        rw [Finset.mem_powersetCard] at hSpc
        have hS_card : S.card = n := by
          have := hSpc.2
          omega
        have hSuniv : S = Finset.univ :=
          Finset.eq_univ_of_card S (by simpa using hS_card)
        rw [hSuniv] at hU
        have hInter : (Finset.univ ∩ J) = J := Finset.univ_inter J
        rw [hInter] at hU
        have hU_R : (J.card : ℝ) ≤ (Tlow : ℝ) := by exact_mod_cast hU
        have hTlow_half : (Tlow : ℝ) ≤ (J.card : ℝ) / 2 := by
          have h := hTlow_le
          have hkR : (k : ℝ) = (n : ℝ) := by exact_mod_cast hkn
          rw [hkR] at h
          have heq : (n : ℝ) * (J.card : ℝ) / (2 * (n : ℝ)) =
              (J.card : ℝ) / 2 := by
            field_simp [hnpos.ne']
          rwa [heq] at h
        linarith
      rw [hempty]
      norm_num
      positivity
  let V : Finset ℝ := J.image a
  have hVcard_le : V.card ≤ J.card := Finset.card_image_le
  let Bv : ℝ → Finset (Finset (Fin n)) := fun v =>
    Spc.filter fun S =>
      Tlow < (S ∩ J).card ∧
      (2 * ((S ∩ J).card : ℝ) / 3) <
        (((S ∩ J).filter fun i => a i = v).card : ℝ)
  have hBad2_sub : Bad2 ⊆ V.biUnion Bv := by
    intro S hS
    rw [Finset.mem_filter] at hS
    rcases hS with ⟨hSpc, v, hTlowv, hmult⟩
    rw [Finset.mem_biUnion]
    have hpos : 0 < (((S ∩ J).filter fun i => a i = v).card : ℝ) := by
      have hnn : 0 ≤ 2 * ((S ∩ J).card : ℝ) / 3 := by positivity
      linarith
    have hcardpos : 0 < ((S ∩ J).filter fun i => a i = v).card := by
      exact_mod_cast hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hcardpos
    rw [Finset.mem_filter] at hi
    have hiJ : i ∈ J := (Finset.mem_inter.mp hi.1).2
    have hiv : a i = v := hi.2
    have hvmem : v ∈ V := by
      dsimp [V]
      rw [Finset.mem_image]
      exact ⟨i, hiJ, hiv⟩
    refine ⟨v, hvmem, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨hSpc, hTlowv, hmult⟩
  have hBad2_card_sum : (Bad2.card : ℝ) ≤
      ∑ v ∈ V, ((Bv v).card : ℝ) := by
    have h1 : Bad2.card ≤ (V.biUnion Bv).card := Finset.card_le_card hBad2_sub
    have h2 : (V.biUnion Bv).card ≤ ∑ v ∈ V, (Bv v).card := Finset.card_biUnion_le
    have h3 : Bad2.card ≤ ∑ v ∈ V, (Bv v).card := le_trans h1 h2
    exact_mod_cast h3
  have hJle_n : J.card ≤ n := by
    simpa using Finset.card_le_univ J
  have hBv_bound : ∀ v ∈ V,
      ((Bv v).card : ℝ) ≤
        (Nat.choose n k : ℝ) *
          (((J.card : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64)) := by
    intro v hv
    have h := block_mult_value_subset_count_le (n := n) (b := J.card)
      J rfl hJpos hJle_n a hmax v hv k Tlow
    simpa [Bv, Spc] using h
  have hBad2_bound : (Bad2.card : ℝ) ≤
      (Nat.choose n k : ℝ) *
        ((J.card : ℝ) *
          (((J.card : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64))) := by
    refine le_trans hBad2_card_sum ?_
    calc (∑ v ∈ V, ((Bv v).card : ℝ))
        ≤ ∑ _v ∈ V,
            ((Nat.choose n k : ℝ) *
              (((J.card : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64))) :=
          Finset.sum_le_sum hBv_bound
      _ = (V.card : ℝ) *
            ((Nat.choose n k : ℝ) *
              (((J.card : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (J.card : ℝ) *
            ((Nat.choose n k : ℝ) *
              (((J.card : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hVcard_le
      _ = (Nat.choose n k : ℝ) *
            ((J.card : ℝ) *
              (((J.card : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64))) := by ring
  have hsum_bound : (Bad.card : ℝ) ≤
      (Nat.choose n k : ℝ) *
          (((n : ℝ) + 1) *
            Real.exp (-((k : ℝ) * (J.card : ℝ) / ((n : ℝ) * 8)))) +
        (Nat.choose n k : ℝ) *
          ((J.card : ℝ) *
            (((J.card : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64))) :=
    le_trans hBad_card (add_le_add hBad1_bound hBad2_bound)
  calc (Bad.card : ℝ)
      ≤ (Nat.choose n k : ℝ) *
          (((n : ℝ) + 1) *
            Real.exp (-((k : ℝ) * (J.card : ℝ) / ((n : ℝ) * 8)))) +
        (Nat.choose n k : ℝ) *
          ((J.card : ℝ) *
            (((J.card : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64))) := hsum_bound
    _ = (Nat.choose n k : ℝ) *
        (((n : ℝ) + 1) *
            Real.exp (-((k : ℝ) * (J.card : ℝ) / ((n : ℝ) * 8))) +
          (J.card : ℝ) *
            (((J.card : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64))) := by ring

lemma avg_perm_image_blockBad_le {n : ℕ} (hn : 2 ≤ n)
    (J0 : Finset (Fin n)) (hJ0pos : 0 < J0.card)
    (B : Finset (Fin n)) (hBpos : 0 < B.card)
    (a : Fin n → ℝ)
    (hmax : ∀ v : ℝ,
      ((B.filter fun i => a i = v).card : ℝ) ≤ (B.card : ℝ) / 2)
    (Tlow : ℕ)
    (hTlow_le : (Tlow : ℝ) ≤
      (J0.card : ℝ) * (B.card : ℝ) / (2 * (n : ℝ))) :
    (1 / (Nat.factorial n : ℝ)) *
      (∑ π : Equiv.Perm (Fin n),
        (if blockBadPred B a Tlow (J0.image π) then (1 : ℝ) else 0)) ≤
      ((n : ℝ) + 1) *
          Real.exp (-((J0.card : ℝ) * (B.card : ℝ) / ((n : ℝ) * 8))) +
        (B.card : ℝ) *
          (((B.card : ℝ) + 1) * Real.exp (-(Tlow : ℝ) / 64)) := by
  classical
  let F : Finset (Fin n) → ℝ := fun S =>
    if blockBadPred B a Tlow S then (1 : ℝ) else 0
  have hsub := avg_perm_image_eq_avg_subset J0 rfl F
  have hFsum : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard J0.card, F S) =
      (((((Finset.univ : Finset (Fin n)).powersetCard J0.card).filter fun S =>
          blockBadPred B a Tlow S)).card : ℝ) := by
    have h := Finset.sum_boole
      (p := fun S : Finset (Fin n) => blockBadPred B a Tlow S)
      (s := (Finset.univ : Finset (Fin n)).powersetCard J0.card)
      (R := ℝ)
    dsimp [F]
    exact h
  have hkle : J0.card ≤ n := by
    simpa using Finset.card_le_univ J0
  have hbad := block_bad_subset_count_le hn B hBpos a hmax J0.card hJ0pos hkle
    Tlow hTlow_le
  rw [show (1 / (Nat.factorial n : ℝ)) *
        (∑ π : Equiv.Perm (Fin n),
          (if blockBadPred B a Tlow (J0.image π) then (1 : ℝ) else 0)) =
      (1 / (Nat.factorial n : ℝ)) *
        (∑ π : Equiv.Perm (Fin n), F (J0.image π)) from rfl]
  rw [hsub, hFsum]
  have hchoose_pos : (0 : ℝ) < (Nat.choose n J0.card : ℝ) := by
    exact_mod_cast Nat.choose_pos hkle
  rw [one_div, inv_mul_le_iff₀ hchoose_pos]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hbad

lemma dyadic_block_fiber_le_half {n d : ℕ} (w : Fin n → ℝ)
    (hd : d ∈ dyadicD w) (v : ℝ) :
    (((dyadicJ w d).filter fun i => w i = v).card : ℝ) ≤
      ((dyadicJ w d).card : ℝ) / 2 := by
  classical
  by_cases hv : v ∈ dyadicB w d
  · have hcard := dyadic_fiber_card w hd hv
    have hJcard := dyadicJ_card w hd
    have hd1 : 1 ≤ d := ((mem_dyadicD w d).mp hd).2.1
    have hmpos : 0 < dyadicM w d := ((mem_dyadicD w d).mp hd).2.2
    have hmposR : (0 : ℝ) < (dyadicM w d : ℝ) := by exact_mod_cast hmpos
    have hr2 : (2 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by
      have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) hd1
      have hR : (2 : ℕ) ≤ 2 ^ d := by simpa using h
      exact_mod_cast hR
    have h2pow : (((2 ^ d : ℕ) : ℝ)) = (2 : ℝ) ^ d := by
      push_cast
      rfl
    rw [h2pow] at hr2
    rw [hcard, hJcard]
    push_cast
    nlinarith
  · have hempty : (dyadicJ w d).filter (fun i => w i = v) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi hiv
      have hBi : w i ∈ dyadicB w d :=
        ((dyadicJ_mem w hd i).mp hi).2
      rw [hiv] at hBi
      exact hv hBi
    rw [hempty]
    norm_num
    positivity

lemma image_symm_eq_preimage {n : ℕ} (K : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) :
    K.image π.symm = Finset.univ.filter fun i : Fin n => π i ∈ K := by
  classical
  ext i
  rw [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨y, hy, h⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← h, Equiv.apply_symm_apply]
    exact hy
  · rintro ⟨_, hi⟩
    refine ⟨π i, hi, ?_⟩
    exact Equiv.symm_apply_apply π i

noncomputable def skelTlow {n m : ℕ} (a b : Fin n → ℝ)
    (S : Finset (ℕ × ℕ)) (eS : Fin m ≃ S) (p : Fin m) : ℕ :=
  Nat.floor (((dyadicJ a ((eS p).val.1)).card : ℝ) *
    ((dyadicJ b ((eS p).val.2)).card : ℝ) / (2 * (n : ℝ)))

def skelGoodCore {n m : ℕ} (a b : Fin n → ℝ)
    (S : Finset (ℕ × ℕ)) (eS : Fin m ≃ S) (F : Skel n m) : Prop :=
  ∀ p : Fin m,
    skelTlow a b S eS p < (F.I p).card ∧
    (∀ v : ℝ,
      (((F.I p).filter fun i => a i = v).card : ℝ) ≤
        2 * ((F.I p).card : ℝ) / 3) ∧
    (∀ v : ℝ,
      (((F.I' p).filter fun i => b i = v).card : ℝ) ≤
        2 * ((F.I p).card : ℝ) / 3)

lemma skelOf_I_eq_inter {n m : ℕ} (a b : Fin n → ℝ)
    (S : Finset (ℕ × ℕ)) (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n))
    (p : Fin m) :
    (skelOf a b S eS π).I p =
      dyadicJ a ((eS p).val.1) ∩
        (dyadicJ b ((eS p).val.2)).image π.symm := by
  classical
  dsimp [skelOf, skelDom]
  have himg := image_symm_eq_preimage (dyadicJ b ((eS p).val.2)) π
  rw [himg]
  ext x
  simp [Finset.mem_filter, Finset.mem_inter]

lemma skelOf_I'_eq_inter {n m : ℕ} (a b : Fin n → ℝ)
    (S : Finset (ℕ × ℕ)) (eS : Fin m ≃ S) (π : Equiv.Perm (Fin n))
    (p : Fin m) :
    (skelOf a b S eS π).I' p =
      (dyadicJ a ((eS p).val.1)).image π ∩
        dyadicJ b ((eS p).val.2) := by
  classical
  dsimp [skelOf, skelImg, skelDom]
  ext y
  constructor
  · intro hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x, hx.1, rfl⟩, hx.2⟩
  · intro hy
    rw [Finset.mem_inter] at hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨hyJ, hyK⟩
    rcases hyJ with ⟨x, hxJ, rfl⟩
    rw [Finset.mem_image]
    refine ⟨x, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨hxJ, hyK⟩

lemma skelTlow_le_real {n m : ℕ} (a b : Fin n → ℝ)
    (S : Finset (ℕ × ℕ)) (eS : Fin m ≃ S) (p : Fin m)
    (hn : 0 < n) :
    ((skelTlow a b S eS p : ℕ) : ℝ) ≤
      ((dyadicJ a ((eS p).val.1)).card : ℝ) *
        ((dyadicJ b ((eS p).val.2)).card : ℝ) / (2 * (n : ℝ)) := by
  dsimp [skelTlow]
  apply Nat.floor_le
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

lemma avg_skel_bad_le {n m : ℕ} (hn : 2 ≤ n)
    (a b : Fin n → ℝ) (S : Finset (ℕ × ℕ)) (eS : Fin m ≃ S)
    (hpair : ∀ p : Fin m, (eS p).val.1 ∈ dyadicD a ∧
      (eS p).val.2 ∈ dyadicD b) :
    (1 / (Nat.factorial n : ℝ)) *
      (∑ π : Equiv.Perm (Fin n),
        (if skelGoodCore a b S eS (skelOf a b S eS π) then (0 : ℝ) else 1)) ≤
      ∑ p : Fin m,
        ((((n : ℝ) + 1) *
            Real.exp (-(((dyadicJ b ((eS p).val.2)).card : ℝ) *
              ((dyadicJ a ((eS p).val.1)).card : ℝ) / ((n : ℝ) * 8))) +
            ((dyadicJ a ((eS p).val.1)).card : ℝ) *
              ((((dyadicJ a ((eS p).val.1)).card : ℝ) + 1) *
                Real.exp (-((skelTlow a b S eS p : ℕ) : ℝ) / 64))) +
          (((n : ℝ) + 1) *
            Real.exp (-(((dyadicJ a ((eS p).val.1)).card : ℝ) *
              ((dyadicJ b ((eS p).val.2)).card : ℝ) / ((n : ℝ) * 8))) +
            ((dyadicJ b ((eS p).val.2)).card : ℝ) *
              ((((dyadicJ b ((eS p).val.2)).card : ℝ) + 1) *
                Real.exp (-((skelTlow a b S eS p : ℕ) : ℝ) / 64)))) := by
  classical
  have hnpos_nat : 0 < n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos_nat
  have hfacpos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  have hJpos : ∀ p : Fin m,
      0 < (dyadicJ a ((eS p).val.1)).card := by
    intro p
    have hd := (hpair p).1
    have hm := ((mem_dyadicD a _).mp hd).2.2
    rw [dyadicJ_card a hd]
    exact Nat.mul_pos hm (pow_pos (by norm_num) _)
  have hKpos : ∀ p : Fin m,
      0 < (dyadicJ b ((eS p).val.2)).card := by
    intro p
    have hd := (hpair p).2
    have hm := ((mem_dyadicD b _).mp hd).2.2
    rw [dyadicJ_card b hd]
    exact Nat.mul_pos hm (pow_pos (by norm_num) _)
  have hmaxJ : ∀ p : Fin m, ∀ v : ℝ,
      (((dyadicJ a ((eS p).val.1)).filter fun i => a i = v).card : ℝ) ≤
        ((dyadicJ a ((eS p).val.1)).card : ℝ) / 2 := by
    intro p v
    exact dyadic_block_fiber_le_half a (hpair p).1 v
  have hmaxK : ∀ p : Fin m, ∀ v : ℝ,
      (((dyadicJ b ((eS p).val.2)).filter fun i => b i = v).card : ℝ) ≤
        ((dyadicJ b ((eS p).val.2)).card : ℝ) / 2 := by
    intro p v
    exact dyadic_block_fiber_le_half b (hpair p).2 v
  let badA : Fin m → Equiv.Perm (Fin n) → Prop := fun p π =>
    blockBadPred (dyadicJ a ((eS p).val.1)) a (skelTlow a b S eS p)
      ((dyadicJ b ((eS p).val.2)).image π.symm)
  let badB : Fin m → Equiv.Perm (Fin n) → Prop := fun p π =>
    blockBadPred (dyadicJ b ((eS p).val.2)) b (skelTlow a b S eS p)
      ((dyadicJ a ((eS p).val.1)).image π)
  have hbadA_iff : ∀ p π,
      badA p π ↔
        (((skelOf a b S eS π).I p).card ≤ skelTlow a b S eS p ∨
          ∃ v : ℝ, skelTlow a b S eS p < ((skelOf a b S eS π).I p).card ∧
            (2 * (((skelOf a b S eS π).I p).card : ℝ) / 3) <
              ((((skelOf a b S eS π).I p).filter fun i => a i = v).card : ℝ)) := by
    intro p π
    dsimp [badA, blockBadPred]
    have hInter : ((dyadicJ b ((eS p).val.2)).image π.symm) ∩
        dyadicJ a ((eS p).val.1) = (skelOf a b S eS π).I p := by
      rw [Finset.inter_comm]
      exact (skelOf_I_eq_inter a b S eS π p).symm
    rw [hInter]
  have hbadB_iff : ∀ p π,
      badB p π ↔
        (((skelOf a b S eS π).I' p).card ≤ skelTlow a b S eS p ∨
          ∃ v : ℝ, skelTlow a b S eS p < ((skelOf a b S eS π).I' p).card ∧
            (2 * (((skelOf a b S eS π).I' p).card : ℝ) / 3) <
              ((((skelOf a b S eS π).I' p).filter fun i => b i = v).card : ℝ)) := by
    intro p π
    dsimp [badB, blockBadPred]
    have hInter : ((dyadicJ a ((eS p).val.1)).image π) ∩
        dyadicJ b ((eS p).val.2) = (skelOf a b S eS π).I' p := by
      exact (skelOf_I'_eq_inter a b S eS π p).symm
    rw [hInter]
  have hpoint : ∀ π : Equiv.Perm (Fin n),
      (if skelGoodCore a b S eS (skelOf a b S eS π) then (0 : ℝ) else 1) ≤
        ∑ p : Fin m,
          ((if badA p π then (1 : ℝ) else 0) +
            (if badB p π then (1 : ℝ) else 0)) := by
    intro π
    let F := skelOf a b S eS π
    have hcardF : ∀ p : Fin m, (F.I' p).card = (F.I p).card :=
      skel_card_eq_of_skel a b S eS π F rfl
    by_cases hg : skelGoodCore a b S eS F
    · rw [if_pos hg]
      apply Finset.sum_nonneg
      intro p _
      by_cases h1 : badA p π <;> by_cases h2 : badB p π <;> simp [h1, h2]
    · rw [if_neg hg]
      have hnotall : ¬ ∀ p : Fin m,
          skelTlow a b S eS p < (F.I p).card ∧
          (∀ v : ℝ, (((F.I p).filter fun i => a i = v).card : ℝ) ≤
            2 * ((F.I p).card : ℝ) / 3) ∧
          (∀ v : ℝ, (((F.I' p).filter fun i => b i = v).card : ℝ) ≤
            2 * ((F.I p).card : ℝ) / 3) := hg
      obtain ⟨p, hpnot⟩ := not_forall.mp hnotall
      have hterm : (1 : ℝ) ≤
          (if badA p π then (1 : ℝ) else 0) +
            (if badB p π then (1 : ℝ) else 0) := by
        by_cases hA : badA p π
        · have h1 : (if badA p π then (1 : ℝ) else 0) = 1 := if_pos hA
          have h2 : 0 ≤ (if badB p π then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          linarith
        · have hB : badB p π := by
            by_contra hBnot
            apply hpnot
            let T := skelTlow a b S eS p
            have hAn : ¬ ((F.I p).card ≤ T ∨
                ∃ v : ℝ, T < (F.I p).card ∧
                  (2 * ((F.I p).card : ℝ) / 3) <
                    (((F.I p).filter fun i => a i = v).card : ℝ)) := by
              intro h
              exact hA ((hbadA_iff p π).mpr h)
            have hBn : ¬ ((F.I' p).card ≤ T ∨
                ∃ v : ℝ, T < (F.I' p).card ∧
                  (2 * ((F.I' p).card : ℝ) / 3) <
                    (((F.I' p).filter fun i => b i = v).card : ℝ)) := by
              intro h
              exact hBnot ((hbadB_iff p π).mpr h)
            have h1 : T < (F.I p).card := by
              by_contra hle
              exact hAn (Or.inl (by omega))
            have h2 : ∀ v : ℝ,
                (((F.I p).filter fun i => a i = v).card : ℝ) ≤
                  2 * ((F.I p).card : ℝ) / 3 := by
              intro v
              by_contra hgt
              exact hAn (Or.inr ⟨v, h1, lt_of_not_ge hgt⟩)
            have h3 : T < (F.I' p).card := by
              by_contra hle
              exact hBn (Or.inl (by omega))
            have h4 : ∀ v : ℝ,
                (((F.I' p).filter fun i => b i = v).card : ℝ) ≤
                  2 * ((F.I p).card : ℝ) / 3 := by
              intro v
              by_contra hgt
              have hgt' : 2 * ((F.I' p).card : ℝ) / 3 <
                  (((F.I' p).filter fun i => b i = v).card : ℝ) := by
                have hc := hcardF p
                have hcR : ((F.I' p).card : ℝ) = ((F.I p).card : ℝ) := by
                  exact_mod_cast hc
                rw [hcR]
                exact lt_of_not_ge hgt
              exact hBn (Or.inr ⟨v, h3, hgt'⟩)
            exact ⟨h1, h2, h4⟩
          have h1 : (if badB p π then (1 : ℝ) else 0) = 1 := if_pos hB
          have h2 : 0 ≤ (if badA p π then (1 : ℝ) else 0) := by
            split_ifs; norm_num
          linarith
      have hnonneg : ∀ q : Fin m, 0 ≤
          (if badA q π then (1 : ℝ) else 0) +
            (if badB q π then (1 : ℝ) else 0) := by
        intro q
        by_cases h1 : badA q π <;> by_cases h2 : badB q π <;> simp [h1, h2]
      exact le_trans hterm
        (Finset.single_le_sum (f := fun q : Fin m =>
          (if badA q π then (1 : ℝ) else 0) +
            (if badB q π then (1 : ℝ) else 0))
          (fun q _ => hnonneg q) (Finset.mem_univ p))
  let BA : Fin m → ℝ := fun p =>
    ((n : ℝ) + 1) *
        Real.exp (-(((dyadicJ b ((eS p).val.2)).card : ℝ) *
          ((dyadicJ a ((eS p).val.1)).card : ℝ) / ((n : ℝ) * 8))) +
      ((dyadicJ a ((eS p).val.1)).card : ℝ) *
        ((((dyadicJ a ((eS p).val.1)).card : ℝ) + 1) *
          Real.exp (-((skelTlow a b S eS p : ℕ) : ℝ) / 64))
  let BB : Fin m → ℝ := fun p =>
    ((n : ℝ) + 1) *
        Real.exp (-(((dyadicJ a ((eS p).val.1)).card : ℝ) *
          ((dyadicJ b ((eS p).val.2)).card : ℝ) / ((n : ℝ) * 8))) +
      ((dyadicJ b ((eS p).val.2)).card : ℝ) *
        ((((dyadicJ b ((eS p).val.2)).card : ℝ) + 1) *
          Real.exp (-((skelTlow a b S eS p : ℕ) : ℝ) / 64))
  have hsum_point : (∑ π : Equiv.Perm (Fin n),
        (if skelGoodCore a b S eS (skelOf a b S eS π) then (0 : ℝ) else 1)) ≤
      ∑ π : Equiv.Perm (Fin n), ∑ p : Fin m,
        ((if badA p π then (1 : ℝ) else 0) +
          (if badB p π then (1 : ℝ) else 0)) :=
    Finset.sum_le_sum fun π _ => hpoint π
  have hsum_rewrite :
      (1 / (Nat.factorial n : ℝ)) *
        (∑ π : Equiv.Perm (Fin n), ∑ p : Fin m,
          ((if badA p π then (1 : ℝ) else 0) +
            (if badB p π then (1 : ℝ) else 0))) =
        ∑ p : Fin m,
          ((1 / (Nat.factorial n : ℝ)) *
              (∑ π : Equiv.Perm (Fin n),
                (if badA p π then (1 : ℝ) else 0)) +
            (1 / (Nat.factorial n : ℝ)) *
              (∑ π : Equiv.Perm (Fin n),
                (if badB p π then (1 : ℝ) else 0))) := by
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_add_distrib, mul_add]
  have hterm_bound : ∀ p : Fin m,
      (1 / (Nat.factorial n : ℝ)) *
          (∑ π : Equiv.Perm (Fin n),
            (if badA p π then (1 : ℝ) else 0)) +
        (1 / (Nat.factorial n : ℝ)) *
          (∑ π : Equiv.Perm (Fin n),
            (if badB p π then (1 : ℝ) else 0)) ≤
        BA p + BB p := by
    intro p
    let J := dyadicJ a ((eS p).val.1)
    let K := dyadicJ b ((eS p).val.2)
    let T := skelTlow a b S eS p
    have hAle := avg_perm_image_blockBad_le hn (J0 := K) (hKpos p)
      (B := J) (hJpos p) a (hmaxJ p) T (by
        have h := skelTlow_le_real a b S eS p hnpos_nat
        have hcomm : ((dyadicJ a ((eS p).val.1)).card : ℝ) *
            ((dyadicJ b ((eS p).val.2)).card : ℝ) / (2 * (n : ℝ)) =
            ((dyadicJ b ((eS p).val.2)).card : ℝ) *
              ((dyadicJ a ((eS p).val.1)).card : ℝ) / (2 * (n : ℝ)) := by ring
        rw [hcomm] at h
        simpa [J, K, T] using h)
    have hBle := avg_perm_image_blockBad_le hn (J0 := J) (hJpos p)
      (B := K) (hKpos p) b (hmaxK p) T (by
        have h := skelTlow_le_real a b S eS p hnpos_nat
        simpa [J, K, T] using h)
    have hAsum : (∑ π : Equiv.Perm (Fin n),
          (if badA p π then (1 : ℝ) else 0)) =
        ∑ π : Equiv.Perm (Fin n),
          (if blockBadPred J a T (K.image π) then (1 : ℝ) else 0) := by
      let g : Equiv.Perm (Fin n) → ℝ := fun ρ =>
        if blockBadPred J a T (K.image ρ) then (1 : ℝ) else 0
      have h := Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) g
      have hleft : (∑ π : Equiv.Perm (Fin n),
            (if badA p π then (1 : ℝ) else 0)) =
          ∑ π : Equiv.Perm (Fin n),
            g ((Equiv.inv (Equiv.Perm (Fin n))) π) := by
        apply Finset.sum_congr rfl
        intro π _
        dsimp [badA, g, J, K, T]
        rfl
      have hright : (∑ π : Equiv.Perm (Fin n), g π) =
          ∑ π : Equiv.Perm (Fin n),
            (if blockBadPred J a T (K.image π) then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro π _
        rfl
      rw [hleft, h, hright]
    have hBsum : (∑ π : Equiv.Perm (Fin n),
          (if badB p π then (1 : ℝ) else 0)) =
        ∑ π : Equiv.Perm (Fin n),
          (if blockBadPred K b T (J.image π) then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro π _
      dsimp [badB, J, K, T]
    have hAterm : (1 / (Nat.factorial n : ℝ)) *
          (∑ π : Equiv.Perm (Fin n),
            (if badA p π then (1 : ℝ) else 0)) ≤ BA p := by
      rw [hAsum]
      simpa [BA, J, K, T] using hAle
    have hBterm : (1 / (Nat.factorial n : ℝ)) *
          (∑ π : Equiv.Perm (Fin n),
            (if badB p π then (1 : ℝ) else 0)) ≤ BB p := by
      rw [hBsum]
      simpa [BB, J, K, T] using hBle
    exact add_le_add hAterm hBterm
  have hmain :
      (1 / (Nat.factorial n : ℝ)) *
        (∑ π : Equiv.Perm (Fin n),
          (if skelGoodCore a b S eS (skelOf a b S eS π) then (0 : ℝ) else 1)) ≤
        ∑ p : Fin m, (BA p + BB p) := by
    calc (1 / (Nat.factorial n : ℝ)) *
          (∑ π : Equiv.Perm (Fin n),
            (if skelGoodCore a b S eS (skelOf a b S eS π) then (0 : ℝ) else 1))
        ≤ (1 / (Nat.factorial n : ℝ)) *
            (∑ π : Equiv.Perm (Fin n), ∑ p : Fin m,
              ((if badA p π then (1 : ℝ) else 0) +
                (if badB p π then (1 : ℝ) else 0))) :=
          mul_le_mul_of_nonneg_left hsum_point (by positivity)
      _ = ∑ p : Fin m,
            ((1 / (Nat.factorial n : ℝ)) *
                (∑ π : Equiv.Perm (Fin n),
                  (if badA p π then (1 : ℝ) else 0)) +
              (1 / (Nat.factorial n : ℝ)) *
                (∑ π : Equiv.Perm (Fin n),
                  (if badB p π then (1 : ℝ) else 0))) := hsum_rewrite
      _ ≤ ∑ p : Fin m, (BA p + BB p) :=
          Finset.sum_le_sum fun p _ => hterm_bound p
  simpa [BA, BB] using hmain

lemma pairWeight_eq_card_mul_four {n : ℕ} (a b : Fin n → ℝ) {c d : ℕ}
    (hc : c ∈ dyadicD a) (hd : d ∈ dyadicD b) :
    pairWeight a b (c, d) =
      (((dyadicJ a c).card : ℝ) * ((dyadicJ b d).card : ℝ)) *
        (4 : ℝ) ^ (c + d) := by
  classical
  have hca := dyadicJ_card a hc
  have hdb := dyadicJ_card b hd
  have h2c : ((2 ^ c : ℕ) : ℝ) = (2 : ℝ) ^ c := by
    push_cast
    rfl
  have h2d : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by
    push_cast
    rfl
  dsimp [pairWeight]
  rw [hca, hdb, h2c, h2d]
  push_cast
  have h1 : ((2 : ℝ) ^ c) ^ 3 = (2 : ℝ) ^ (c * 3) := by rw [← pow_mul]
  have h2 : ((2 : ℝ) ^ d) ^ 3 = (2 : ℝ) ^ (d * 3) := by rw [← pow_mul]
  have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  have h3 : ((2 : ℝ) ^ 2) ^ (c + d) = (2 : ℝ) ^ (2 * (c + d)) := by
    rw [← pow_mul]
  calc (dyadicM a c : ℝ) * ((2 : ℝ) ^ c) ^ 3 *
        ((dyadicM b d : ℝ) * ((2 : ℝ) ^ d) ^ 3)
      = (dyadicM a c : ℝ) * (dyadicM b d : ℝ) *
          ((((2 : ℝ) ^ c) ^ 3) * (((2 : ℝ) ^ d) ^ 3)) := by ring
    _ = (dyadicM a c : ℝ) * (dyadicM b d : ℝ) *
          ((2 : ℝ) ^ (c * 3) * (2 : ℝ) ^ (d * 3)) := by rw [h1, h2]
    _ = (dyadicM a c : ℝ) * (dyadicM b d : ℝ) *
          (2 : ℝ) ^ (c * 3 + d * 3) := by rw [← pow_add]
    _ = (dyadicM a c : ℝ) * (dyadicM b d : ℝ) *
          (2 : ℝ) ^ (c + d + 2 * (c + d)) := by
            have hexp : c * 3 + d * 3 = c + d + 2 * (c + d) := by omega
            rw [hexp]
    _ = (dyadicM a c : ℝ) * (dyadicM b d : ℝ) *
          ((2 : ℝ) ^ (c + d) * (2 : ℝ) ^ (2 * (c + d))) := by rw [pow_add]
    _ = (dyadicM a c : ℝ) * (dyadicM b d : ℝ) *
          (((2 : ℝ) ^ c * (2 : ℝ) ^ d) * ((2 : ℝ) ^ 2) ^ (c + d)) := by
            rw [pow_add, ← h3]
    _ = (((dyadicM a c : ℝ) * (2 : ℝ) ^ c) *
          ((dyadicM b d : ℝ) * (2 : ℝ) ^ d)) * (4 : ℝ) ^ (c + d) := by
            rw [h4]
            ring

/-! ## Generic quadratic subset MGF contraction -/

private def quadSum {n : ℕ} (K : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, K x y

private lemma quadSum_insert {n : ℕ} (K : Fin n → Fin n → ℝ)
    (hK_symm : ∀ x y, K x y = K y x) (hK_self : ∀ x, K x x = 0)
    (R : Finset (Fin n)) (x : Fin n) (hx : x ∉ R) :
    quadSum K (insert x R) = quadSum K R + 2 * ∑ z ∈ R, K x z := by
  classical
  have hdiag := hK_self x
  have hsymm : ∀ z : Fin n, K z x = K x z := fun z => hK_symm z x
  dsimp only [quadSum]
  rw [Finset.sum_insert hx]
  have hinner : ∀ z : Fin n,
      (∑ w ∈ insert x R, K z w) = K z x + ∑ w ∈ R, K z w := by
    intro z
    exact Finset.sum_insert hx
  rw [hinner x]
  simp only [hdiag, zero_add]
  have hrest : (∑ z ∈ R, ∑ w ∈ insert x R, K z w) =
      ∑ z ∈ R, (K z x + ∑ w ∈ R, K z w) := by
    apply Finset.sum_congr rfl; intro z _
    exact hinner z
  rw [hrest, Finset.sum_add_distrib]
  have hsymm_sum : (∑ z ∈ R, K z x) = ∑ z ∈ R, K x z := by
    apply Finset.sum_congr rfl; intro z _
    exact hsymm z
  rw [hsymm_sum]
  ring

private lemma quadSum_replace {n : ℕ} (K : Fin n → Fin n → ℝ)
    (hK_symm : ∀ x y, K x y = K y x) (hK_self : ∀ x, K x x = 0)
    (S : Finset (Fin n)) (x y : Fin n) (hx : x ∈ S) (hy : y ∉ S) :
    let R := S.erase x
    quadSum K S - quadSum K (insert y R) =
      2 * ∑ z ∈ R, (K x z - K y z) := by
  classical
  intro R
  have hS : S = insert x R := (Finset.insert_erase hx).symm
  have hyR : y ∉ R := by
    intro hy'
    exact hy (Finset.mem_erase.mp hy').2
  have hxR : x ∉ R := by
    intro h
    exact (Finset.mem_erase.mp h).1 rfl
  have h1 := quadSum_insert K hK_symm hK_self R x hxR
  have h2 := quadSum_insert K hK_symm hK_self R y hyR
  rw [hS, h1, h2]
  calc quadSum K R + 2 * ∑ z ∈ R, K x z -
        (quadSum K R + 2 * ∑ z ∈ R, K y z)
      = 2 * ((∑ z ∈ R, K x z) - (∑ z ∈ R, K y z)) := by ring
    _ = 2 * ∑ z ∈ R, (K x z - K y z) := by
          rw [Finset.sum_sub_distrib]

private lemma avg_subset_quad_exp_le
    {n u : ℕ} (hn : 2 ≤ n) (hu : 2 ≤ u)
    (J : Finset (Fin n)) (hJ : J.card = u)
    (K : Fin n → Fin n → ℝ)
    (hK_nonneg : ∀ x y, 0 ≤ K x y)
    (hK_symm : ∀ x y, K x y = K y x)
    (hK_self : ∀ x, K x x = 0)
    (M : ℝ) (hM : 0 < M) (hK_le : ∀ x y, K x y ≤ M)
    (lam : ℝ) (hlam : 0 < lam) :
    let κ : ℝ := Real.exp (-(4 * (Real.exp (2 * lam * (u : ℝ) * M) - 1)))
    (1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          Real.exp (-(lam * quadSum K I))) ≤
      Real.exp (-(lam * κ *
        ((1 / (Nat.choose n u : ℝ)) *
          (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
            quadSum K I)))) := by
  classical
  have hnpos : 0 < n := by omega
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  let κ : ℝ := Real.exp (-(4 * (Real.exp (2 * lam * (u : ℝ) * M) - 1)))
  have hκpos : 0 < κ := Real.exp_pos _
  let I : Equiv.Perm (Fin n) → Finset (Fin n) := fun σ => J.image σ
  let f : Equiv.Perm (Fin n) → ℝ := fun σ => lam * quadSum K (I σ)
  let w : Equiv.Perm (Fin n) → Fin n → ℝ := fun σ t =>
    if t ∈ J then
      lam * (2 * ∑ z ∈ (I σ).erase (σ t), K (σ t) z)
    else 0
  have hIcard : ∀ σ, (I σ).card = u := by
    intro σ
    dsimp only [I]
    rw [Finset.card_image_of_injective _ σ.injective, hJ]
  have hf_nonneg : ∀ σ, 0 ≤ f σ := by
    intro σ
    dsimp only [f, quadSum]
    apply mul_nonneg hlam.le
    apply Finset.sum_nonneg; intro x _
    apply Finset.sum_nonneg; intro y _
    exact hK_nonneg x y
  have hw_nonneg : ∀ σ t, 0 ≤ w σ t := by
    intro σ t
    dsimp only [w]
    split_ifs with ht
    · apply mul_nonneg hlam.le
      apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg; intro z _
      exact hK_nonneg _ _
    · rfl
  have hw_le : ∀ σ t, w σ t ≤ 2 * lam * (u : ℝ) * M := by
    intro σ t
    dsimp only [w]
    split_ifs with ht
    · have hmem : σ t ∈ I σ :=
        Finset.mem_image.mpr ⟨t, ht, rfl⟩
      have hsum_le1 : (∑ z ∈ (I σ).erase (σ t), K (σ t) z) ≤
          ∑ z ∈ I σ, K (σ t) z := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.erase_subset _ _
        · intro z _ _
          exact hK_nonneg _ _
      have hsum_le2 : (∑ z ∈ I σ, K (σ t) z) ≤
          ∑ _z ∈ I σ, M := by
        apply Finset.sum_le_sum; intro z _
        exact hK_le _ _
      have hsum_const : (∑ _z ∈ I σ, M) = (u : ℝ) * M := by
        rw [Finset.sum_const, nsmul_eq_mul, hIcard σ]
      have hsum_le : (∑ z ∈ (I σ).erase (σ t), K (σ t) z) ≤ (u : ℝ) * M := by
        linarith
      calc lam * (2 * ∑ z ∈ (I σ).erase (σ t), K (σ t) z)
          = (2 * lam) * (∑ z ∈ (I σ).erase (σ t), K (σ t) z) := by ring
        _ ≤ (2 * lam) * ((u : ℝ) * M) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 2 * lam * (u : ℝ) * M := by ring
    · positivity
  have hw_sum : ∀ σ, (∑ t : Fin n, w σ t) = 2 * f σ := by
    intro σ
    let Iσ : Finset (Fin n) := I σ
    have hsum_if : (∑ t : Fin n, w σ t) =
        ∑ t ∈ J, lam * (2 * ∑ z ∈ Iσ.erase (σ t), K (σ t) z) := by
      dsimp only [w, Iσ]
      rw [← Finset.sum_filter]
      congr 1
      ext t
      simp
    rw [hsum_if]
    have hinner_eq : ∀ t ∈ J,
        (∑ z ∈ Iσ.erase (σ t), K (σ t) z) =
          ∑ z ∈ Iσ, K (σ t) z := by
      intro t ht
      have hmem : σ t ∈ Iσ := by
        dsimp only [Iσ, I]
        exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
      calc (∑ z ∈ Iσ.erase (σ t), K (σ t) z)
          = K (σ t) (σ t) + ∑ z ∈ Iσ.erase (σ t), K (σ t) z := by
              rw [hK_self, zero_add]
        _ = ∑ z ∈ Iσ, K (σ t) z :=
              Finset.add_sum_erase Iσ (fun z => K (σ t) z) hmem
    calc (∑ t ∈ J, lam * (2 * ∑ z ∈ Iσ.erase (σ t), K (σ t) z))
        = lam * (∑ t ∈ J, (2 * ∑ z ∈ Iσ.erase (σ t), K (σ t) z)) := by
            rw [← Finset.mul_sum]
      _ = lam * (2 * ∑ t ∈ J, ∑ z ∈ Iσ, K (σ t) z) := by
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t ht
            rw [hinner_eq t ht]
      _ = lam * (2 * ∑ x ∈ Iσ, ∑ z ∈ Iσ, K x z) := by
            congr 2
            rw [Finset.sum_image (fun a _ b _ h => σ.injective h)]
      _ = 2 * f σ := by
            dsimp only [f, quadSum, Iσ]
            ring
  have hjump_w : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n),
      max 0 (f σ - f (σ * Equiv.swap i j)) ≤ w σ i + w σ j := by
    intro σ i j
    by_cases hij : (i ∈ J ↔ j ∈ J)
    · have himg : I (σ * Equiv.swap i j) = I σ :=
        image_perm_mul_swap_eq_of_mem_iff J σ i j hij
      have hdiff0 : f (σ * Equiv.swap i j) = f σ := by
        simpa only [f] using
          congrArg (fun S : Finset (Fin n) => lam * quadSum K S) himg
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
            lam * quadSum K (insert y ((I σ).erase x)) := by
          simpa only [f] using
            congrArg (fun S : Finset (Fin n) => lam * quadSum K S) himg
        have hreplace := quadSum_replace K hK_symm hK_self (I σ) x y hx hy
        dsimp only at hreplace
        have hdiff_le : f σ - f (σ * Equiv.swap i j) ≤ w σ i := by
          rw [hf']
          change lam * quadSum K (I σ) -
              lam * quadSum K (insert y ((I σ).erase x)) ≤ w σ i
          rw [show lam * quadSum K (I σ) -
              lam * quadSum K (insert y ((I σ).erase x)) =
              lam * (quadSum K (I σ) - quadSum K (insert y ((I σ).erase x))) by ring]
          rw [hreplace]
          have hsum_le : (∑ z ∈ (I σ).erase x,
              (K x z - K y z)) ≤ ∑ z ∈ (I σ).erase x, K x z := by
            apply Finset.sum_le_sum; intro z _
            have hyz : 0 ≤ K y z := hK_nonneg y z
            linarith
          have hwEq : w σ i = lam * (2 * ∑ z ∈ (I σ).erase x, K x z) := by
            dsimp only [w]
            rw [if_pos hi]
          rw [hwEq]
          calc lam * (2 * ∑ z ∈ (I σ).erase x, (K x z - K y z))
              = (2 * lam) * ∑ z ∈ (I σ).erase x, (K x z - K y z) := by ring
            _ ≤ (2 * lam) * ∑ z ∈ (I σ).erase x, K x z :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = lam * (2 * ∑ z ∈ (I σ).erase x, K x z) := by ring
        have hwj0 : w σ j = 0 := by
          dsimp only [w]
          rw [if_neg hj]
        have hdiff_le2 : f σ - f (σ * Equiv.swap i j) ≤ w σ i + w σ j := by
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
            lam * quadSum K (insert y ((I σ).erase x)) := by
          simpa only [f] using
            congrArg (fun S : Finset (Fin n) => lam * quadSum K S) himg
        have hreplace := quadSum_replace K hK_symm hK_self (I σ) x y hx hy
        dsimp only at hreplace
        have hdiff_le : f σ - f (σ * Equiv.swap i j) ≤ w σ j := by
          rw [hf']
          change lam * quadSum K (I σ) -
              lam * quadSum K (insert y ((I σ).erase x)) ≤ w σ j
          rw [show lam * quadSum K (I σ) -
              lam * quadSum K (insert y ((I σ).erase x)) =
              lam * (quadSum K (I σ) - quadSum K (insert y ((I σ).erase x))) by ring]
          rw [hreplace]
          have hsum_le : (∑ z ∈ (I σ).erase x,
              (K x z - K y z)) ≤ ∑ z ∈ (I σ).erase x, K x z := by
            apply Finset.sum_le_sum; intro z _
            have hyz : 0 ≤ K y z := hK_nonneg y z
            linarith
          have hwEq : w σ j = lam * (2 * ∑ z ∈ (I σ).erase x, K x z) := by
            dsimp only [w]
            rw [if_pos hj]
          rw [hwEq]
          calc lam * (2 * ∑ z ∈ (I σ).erase x, (K x z - K y z))
              = (2 * lam) * ∑ z ∈ (I σ).erase x, (K x z - K y z) := by ring
            _ ≤ (2 * lam) * ∑ z ∈ (I σ).erase x, K x z :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = lam * (2 * ∑ z ∈ (I σ).erase x, K x z) := by ring
        have hwi0 : w σ i = 0 := by
          dsimp only [w]
          rw [if_neg hi]
        have hdiff_le2 : f σ - f (σ * Equiv.swap i j) ≤ w σ i + w σ j := by
          rw [hwi0, zero_add]
          exact hdiff_le
        have h0 : 0 ≤ w σ i + w σ j :=
          add_nonneg (hw_nonneg σ i) (hw_nonneg σ j)
        exact max_le h0 hdiff_le2
  have hjump_c : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n),
      f σ - f (σ * Equiv.swap i j) ≤ 2 * lam * (u : ℝ) * M := by
    intro σ i j
    by_cases hij : (i ∈ J ↔ j ∈ J)
    · have himg : I (σ * Equiv.swap i j) = I σ :=
        image_perm_mul_swap_eq_of_mem_iff J σ i j hij
      have hdiff0 : f (σ * Equiv.swap i j) = f σ := by
        simpa only [f] using
          congrArg (fun S : Finset (Fin n) => lam * quadSum K S) himg
      rw [hdiff0, sub_self]
      have : 0 ≤ 2 * lam * (u : ℝ) * M := by positivity
      exact this
    · have hmax := hjump_w σ i j
      have hle : f σ - f (σ * Equiv.swap i j) ≤ w σ i + w σ j :=
        le_trans (le_max_right _ _) hmax
      have hpairs : w σ i + w σ j ≤ 2 * lam * (u : ℝ) * M := by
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
    2 (2 * lam * (u : ℝ) * M) (by norm_num) (by positivity) hjump_c w hw_nonneg
    (fun σ => by rw [hw_sum σ])
    (fun σ i j => hjump_w σ i j) 1 (by norm_num)
  have hfac : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (Nat.factorial n : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have havgExp : (1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          Real.exp (-(lam * quadSum K I))) =
      (∑ σ : Equiv.Perm (Fin n), Real.exp (-f σ)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    have h := avg_perm_image_eq_avg_subset J hJ
      (fun I : Finset (Fin n) => Real.exp (-(lam * quadSum K I)))
    rw [← h]
    rw [hfac]
    dsimp only [f, I]
    ring
  have hmain' : (∑ σ : Equiv.Perm (Fin n), Real.exp (-f σ)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      Real.exp (-(κ * ((∑ σ : Equiv.Perm (Fin n), f σ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)))) := by
    have hk_eq : Real.exp (-(2 * 2 * (Real.exp (2 * lam * (u : ℝ) * M) - 1))) = κ := by
      dsimp only [κ]
      congr 1
      ring
    have hmain'' : (∑ σ : Equiv.Perm (Fin n), Real.exp (-f σ)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        Real.exp (-(Real.exp (-(2 * 2 * (Real.exp (2 * lam * (u : ℝ) * M) - 1))) *
            ((∑ σ : Equiv.Perm (Fin n), f σ) /
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ)))) := by
      simpa only [one_mul, neg_mul] using hmain
    rwa [hk_eq] at hmain''
  have hfavg : (∑ σ : Equiv.Perm (Fin n), f σ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      lam * ((1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          quadSum K I)) := by
    have hsumf : (∑ σ : Equiv.Perm (Fin n), f σ) =
        lam * ∑ σ : Equiv.Perm (Fin n), quadSum K (I σ) := by
      dsimp only [f]
      rw [Finset.mul_sum]
    rw [hsumf]
    have h1 : (lam * ∑ σ : Equiv.Perm (Fin n), quadSum K (I σ)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
        lam * ((∑ σ : Equiv.Perm (Fin n), quadSum K (I σ)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by ring
    rw [h1]
    have hq : (∑ σ : Equiv.Perm (Fin n), quadSum K (I σ)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
        (1 / (Nat.choose n u : ℝ)) *
          (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
            quadSum K I) := by
      dsimp only [I]
      have h := avg_perm_image_eq_avg_subset J hJ
        (fun I : Finset (Fin n) => quadSum K I)
      rw [hfac, div_eq_mul_inv]
      rw [← h]
      ring
    rw [hq]
  calc (1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          Real.exp (-(lam * quadSum K I)))
      = (∑ σ : Equiv.Perm (Fin n), Real.exp (-f σ)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := havgExp
    _ ≤ Real.exp (-(κ * ((∑ σ : Equiv.Perm (Fin n), f σ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)))) := hmain'
    _ = Real.exp (-(lam * κ *
          ((1 / (Nat.choose n u : ℝ)) *
            (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
              quadSum K I)))) := by
        rw [hfavg]
        ring_nf

/-! ## Lemma 1.1: Self-consistent 2D dyadic trimming -/

private lemma multisetM_nonneg {n : ℕ} (w : Fin n → ℝ) : 0 ≤ multisetM w := by
  unfold multisetM
  apply Finset.sum_nonneg
  intro i _
  positivity

private lemma geom_quarter_sum_le (M : ℕ) :
    ∑ j ∈ Finset.range M, ((1 / 4 : ℝ) ^ j) ≤ 4 / 3 := by
  have hid : (3 / 4 : ℝ) * ∑ j ∈ Finset.range M, (1 / 4 : ℝ) ^ j =
      1 - (1 / 4 : ℝ) ^ M := by
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        rw [pow_succ]
        ring
  have hpow : 0 ≤ (1 / 4 : ℝ) ^ M := by positivity
  linarith

private lemma weighted_quarter_sum_le (M : ℕ) :
    ∑ j ∈ Finset.range M, ((j : ℝ) * (1 / 4 : ℝ) ^ j) ≤ 4 / 9 := by
  have hid : (9 / 16 : ℝ) * ∑ j ∈ Finset.range M, (j : ℝ) * (1 / 4 : ℝ) ^ j =
      1 / 4 - ((M : ℝ) * (3 / 4 : ℝ) + 1 / 4) * (1 / 4 : ℝ) ^ M := by
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        push_cast
        rw [pow_succ]
        ring
  have hnonneg : 0 ≤ ((M : ℝ) * (3 / 4 : ℝ) + 1 / 4) * (1 / 4 : ℝ) ^ M := by
    positivity
  linarith

private lemma trim_ratio_lt_half {lam : ℝ} (hlam : 81 / 8 < lam) :
    (4 / 9 : ℝ) * (Real.log lam / Real.log 2) + 28 / 9 < lam / 2 := by
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (0.694 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hlog10_lt : Real.log 10 < 4 * Real.log 2 := by
    have h10_16 : (10 : ℝ) < 2 ^ 4 := by norm_num
    have hlt := Real.log_lt_log (by norm_num : (0 : ℝ) < 10) h10_16
    rw [Real.log_pow] at hlt
    simpa using hlt
  have hlog_lam_le : Real.log lam ≤ Real.log 10 + (lam / 10 - 1) := by
    have h10pos : (0 : ℝ) < lam / 10 := by linarith
    have htan := Real.log_le_sub_one_of_pos h10pos
    have hsplit : Real.log lam = Real.log 10 + Real.log (lam / 10) := by
      rw [← Real.log_mul (by norm_num) h10pos.ne']
      congr 1
      ring
    linarith
  have hlog_lam_bound : Real.log lam < 1.776 + lam / 10 := by
    linarith
  have hcoef_lt : (4 / 9 : ℝ) / Real.log 2 < 0.642 := by
    rw [div_lt_iff₀ hlog2_pos]
    nlinarith [hlog2_lo]
  have hlog_lam_nn : 0 ≤ Real.log lam := by
    apply Real.log_nonneg
    linarith
  have hmul : ((4 / 9 : ℝ) / Real.log 2) * Real.log lam ≤ 0.642 * (1.776 + lam / 10) := by
    nlinarith [hcoef_lt, hlog_lam_nn, hlog_lam_bound]
  have hrew : (4 / 9 : ℝ) * (Real.log lam / Real.log 2) =
      ((4 / 9 : ℝ) / Real.log 2) * Real.log lam := by ring
  rw [hrew]
  nlinarith [hmul, hlam]

lemma dyadic_trimmed2D_bound {n : ℕ} (hn : 3 ≤ n)
    (a b : Fin n → ℝ) {C0 : ℝ} (hC0 : 3200 ≤ C0)
    (hM : 72 * C0 ^ 3 * (n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 9 ≤
      multisetM a * multisetM b) :
    let τ : ℝ := C0 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3
    let S : Finset (ℕ × ℕ) :=
      (dyadicD a ×ˢ dyadicD b).filter fun p =>
        τ ≤ ((dyadicJ a p.1).card : ℝ) * ((dyadicJ b p.2).card : ℝ)
    0 < multisetM a ∧ 0 < multisetM b ∧ S.Nonempty ∧
      (9 / 128 : ℝ) * (multisetM a * multisetM b) <
        ∑ p ∈ S, pairWeight a b p := by
  classical
  intro τ S
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hτ_gt4 : 4 < τ := by
    dsimp [τ]
    have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog3 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := one_le_pow₀ hlog_ge1
    have h1 : 4 < C0 * (n : ℝ) := by nlinarith [hC0, hn3R]
    have h2 : C0 * (n : ℝ) ≤ C0 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 :=
      le_mul_of_one_le_right (by positivity) hlog3
    linarith
  have hMa_nn : 0 ≤ multisetM a := multisetM_nonneg a
  have hMb_nn : 0 ≤ multisetM b := multisetM_nonneg b
  have hprod_pos : 0 < multisetM a * multisetM b := by
    have h1 : 0 < 72 * C0 ^ 3 * (n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 9 := by positivity
    linarith
  have hMa_pos : 0 < multisetM a := by
    by_contra hle
    have h0 : multisetM a = 0 := le_antisymm (not_lt.mp hle) hMa_nn
    rw [h0, zero_mul] at hprod_pos
    exact lt_irrefl _ hprod_pos
  have hMb_pos : 0 < multisetM b := by
    by_contra hle
    have h0 : multisetM b = 0 := le_antisymm (not_lt.mp hle) hMb_nn
    rw [h0, mul_zero] at hprod_pos
    exact lt_irrefl _ hprod_pos
  let E_A : ℝ := ∑ c ∈ dyadicD a, (dyadicM a c : ℝ) * (((2 ^ c : ℕ) : ℝ) ^ 3)
  let E_B : ℝ := ∑ d ∈ dyadicD b, (dyadicM b d : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3)
  have hEA_gt : (3 / 8 : ℝ) * multisetM a < E_A := dyadic_weight_bound a hMa_pos
  have hEB_gt : (3 / 8 : ℝ) * multisetM b < E_B := dyadic_weight_bound b hMb_pos
  have hEA_pos : 0 < E_A := by linarith [mul_pos (by norm_num : (0 : ℝ) < 3 / 8) hMa_pos]
  have hEB_pos : 0 < E_B := by linarith [mul_pos (by norm_num : (0 : ℝ) < 3 / 8) hMb_pos]
  have hEAEB_gt : (9 / 64 : ℝ) * (multisetM a * multisetM b) < E_A * E_B := by
    nlinarith [hEA_gt, hEB_gt, hMa_pos, hMb_pos]
  have hsum_all : (∑ p ∈ dyadicD a ×ˢ dyadicD b, pairWeight a b p) = E_A * E_B := by
    rw [Finset.sum_product]
    dsimp only [E_A, E_B]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    rfl
  let lam : ℝ := E_A * E_B / τ ^ 3
  have hτ3_eq : 72 * τ ^ 3 = 72 * C0 ^ 3 * (n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 9 := by
    dsimp only [τ]; ring
  have hlam_gt : 81 / 8 < lam := by
    dsimp only [lam]
    rw [lt_div_iff₀ (pow_pos hτ_pos 3)]
    nlinarith [hEAEB_gt, hM, hτ3_eq]
  have hlam_ge1 : 1 ≤ lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let x_tau : ℝ := Real.log τ / Real.log 2
  have hx_tau_gt2 : 2 < x_tau := by
    dsimp only [x_tau]
    rw [lt_div_iff₀ hlog2_pos]
    have h4 : Real.log (2 ^ 2 : ℝ) < Real.log τ := by
      apply Real.log_lt_log (by norm_num)
      linarith
    rw [Real.log_pow] at h4
    simpa using h4
  let s_max : ℕ := Nat.ceil x_tau - 1
  have hceil_ge3 : 3 ≤ Nat.ceil x_tau := by
    by_contra hlt
    have hle2 : Nat.ceil x_tau ≤ 2 := by omega
    have hxle : x_tau ≤ (Nat.ceil x_tau : ℝ) := Nat.le_ceil x_tau
    have h2R : (Nat.ceil x_tau : ℝ) ≤ 2 := by exact_mod_cast hle2
    linarith
  have hsmax_ge2 : 2 ≤ s_max := by omega
  have hsmax_succ : s_max + 1 = Nat.ceil x_tau := by omega
  have hsmax_lt : (s_max : ℝ) < x_tau := by
    have hlt := Nat.ceil_lt_add_one (le_of_lt (by linarith : 0 < x_tau))
    have h1 : ((s_max + 1 : ℕ) : ℝ) < x_tau + 1 := by
      rw [hsmax_succ]
      exact hlt
    push_cast at h1
    linarith
  have hpow2_lt_tau : (2 : ℝ) ^ s_max < τ := by
    have h1 : (s_max : ℝ) * Real.log 2 < Real.log τ := by
      have := (lt_div_iff₀ hlog2_pos).mp hsmax_lt
      exact this
    have h2 : Real.exp ((s_max : ℝ) * Real.log 2) < Real.exp (Real.log τ) :=
      Real.exp_lt_exp.mpr h1
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log hτ_pos] at h2
    exact h2
  have hpow4_lt_tau2 : (4 : ℝ) ^ s_max < τ ^ 2 := by
    have h1 : ((2 : ℝ) ^ s_max) ^ 2 < τ ^ 2 :=
      pow_lt_pow_left₀ hpow2_lt_tau (by positivity) (by norm_num)
    have h2 : ((2 : ℝ) ^ s_max) ^ 2 = (4 : ℝ) ^ s_max := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rwa [h2] at h1
  have htau_le_pow_succ : τ ≤ (2 : ℝ) ^ (s_max + 1) := by
    have hle : x_tau ≤ ((s_max + 1 : ℕ) : ℝ) := by
      rw [hsmax_succ]
      exact Nat.le_ceil x_tau
    have h1 : Real.log τ ≤ ((s_max + 1 : ℕ) : ℝ) * Real.log 2 := by
      exact (div_le_iff₀ hlog2_pos).mp hle
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hτ_pos, Real.exp_nat_mul, Real.exp_log (by norm_num)] at h2
    exact h2
  have hx_tau_le_succ : x_tau ≤ (s_max : ℝ) + 1 := by
    have hle : x_tau ≤ ((s_max + 1 : ℕ) : ℝ) := by
      rw [hsmax_succ]
      exact Nat.le_ceil x_tau
    push_cast at hle
    exact hle
  let T : Finset (ℕ × ℕ) := (dyadicD a ×ˢ dyadicD b) \ S
  have hT_cd_le : ∀ p ∈ T, p.1 + p.2 ≤ s_max := by
    intro p hp
    have hp_mem := (Finset.mem_sdiff.mp hp)
    have hp_prod := Finset.mem_product.mp hp_mem.1
    have hp_notS := hp_mem.2
    have hlt_tau : ((dyadicJ a p.1).card : ℝ) * ((dyadicJ b p.2).card : ℝ) < τ := by
      by_contra hge
      apply hp_notS
      exact Finset.mem_filter.mpr ⟨hp_mem.1, not_lt.mp hge⟩
    have hmA : 1 ≤ dyadicM a p.1 := ((mem_dyadicD a p.1).mp hp_prod.1).2.2
    have hmB : 1 ≤ dyadicM b p.2 := ((mem_dyadicD b p.2).mp hp_prod.2).2.2
    have hca := dyadicJ_card a hp_prod.1
    have hdb := dyadicJ_card b hp_prod.2
    have hpow_le : (2 : ℝ) ^ (p.1 + p.2) ≤
        ((dyadicJ a p.1).card : ℝ) * ((dyadicJ b p.2).card : ℝ) := by
      rw [hca, hdb]
      push_cast
      have hmAR : (1 : ℝ) ≤ (dyadicM a p.1 : ℝ) := by exact_mod_cast hmA
      have hmBR : (1 : ℝ) ≤ (dyadicM b p.2 : ℝ) := by exact_mod_cast hmB
      have h1 : (2 : ℝ) ^ p.1 ≤ (dyadicM a p.1 : ℝ) * (2 : ℝ) ^ p.1 := by
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) p.1]
      have h2 : (2 : ℝ) ^ p.2 ≤ (dyadicM b p.2 : ℝ) * (2 : ℝ) ^ p.2 := by
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) p.2]
      rw [pow_add]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hpow_lt : (2 : ℝ) ^ (p.1 + p.2) < (2 : ℝ) ^ (s_max + 1) :=
      lt_of_lt_of_le (lt_of_le_of_lt hpow_le hlt_tau) htau_le_pow_succ
    by_contra hgt
    have hge : s_max + 1 ≤ p.1 + p.2 := by omega
    have hpow_ge : (2 : ℝ) ^ (s_max + 1) ≤ (2 : ℝ) ^ (p.1 + p.2) :=
      pow_le_pow_right₀ (by norm_num) hge
    linarith
  have hc_bound : ∀ c ∈ dyadicD a,
      (c : ℝ) ≤ (Real.log E_A / Real.log 2) / 3 := by
    intro c hc
    have hmA : 1 ≤ dyadicM a c := ((mem_dyadicD a c).mp hc).2.2
    have hterm_le : (2 : ℝ) ^ (3 * c) ≤ E_A := by
      have h1 : (2 : ℝ) ^ (3 * c) ≤ (dyadicM a c : ℝ) * (((2 ^ c : ℕ) : ℝ) ^ 3) := by
        have hmAR : (1 : ℝ) ≤ (dyadicM a c : ℝ) := by exact_mod_cast hmA
        have hpow_eq : (2 : ℝ) ^ (3 * c) = (((2 ^ c : ℕ) : ℝ) ^ 3) := by
          push_cast; rw [← pow_mul, mul_comm]
        rw [hpow_eq]
        have hmul := mul_le_mul_of_nonneg_right hmAR (by positivity : 0 ≤ (((2 ^ c : ℕ) : ℝ) ^ 3))
        simpa using hmul
      have h2 : (dyadicM a c : ℝ) * (((2 ^ c : ℕ) : ℝ) ^ 3) ≤ E_A := by
        dsimp only [E_A]
        exact Finset.single_le_sum
          (f := fun x => (dyadicM a x : ℝ) * (((2 ^ x : ℕ) : ℝ) ^ 3))
          (fun x _ => by positivity) hc
      exact le_trans h1 h2
    have hlog_le : ((3 * c : ℕ) : ℝ) * Real.log 2 ≤ Real.log E_A := by
      have h := Real.log_le_log (by positivity) hterm_le
      rwa [Real.log_pow] at h
    push_cast at hlog_le
    have h1 : 3 * (c : ℝ) ≤ Real.log E_A / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr (by linarith)
    linarith
  have hd_bound : ∀ d ∈ dyadicD b,
      (d : ℝ) ≤ (Real.log E_B / Real.log 2) / 3 := by
    intro d hd
    have hmB : 1 ≤ dyadicM b d := ((mem_dyadicD b d).mp hd).2.2
    have hterm_le : (2 : ℝ) ^ (3 * d) ≤ E_B := by
      have h1 : (2 : ℝ) ^ (3 * d) ≤ (dyadicM b d : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3) := by
        have hmBR : (1 : ℝ) ≤ (dyadicM b d : ℝ) := by exact_mod_cast hmB
        have hpow_eq : (2 : ℝ) ^ (3 * d) = (((2 ^ d : ℕ) : ℝ) ^ 3) := by
          push_cast; rw [← pow_mul, mul_comm]
        rw [hpow_eq]
        have hmul := mul_le_mul_of_nonneg_right hmBR (by positivity : 0 ≤ (((2 ^ d : ℕ) : ℝ) ^ 3))
        simpa using hmul
      have h2 : (dyadicM b d : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3) ≤ E_B := by
        dsimp only [E_B]
        exact Finset.single_le_sum
          (f := fun x => (dyadicM b x : ℝ) * (((2 ^ x : ℕ) : ℝ) ^ 3))
          (fun x _ => by positivity) hd
      exact le_trans h1 h2
    have hlog_le : ((3 * d : ℕ) : ℝ) * Real.log 2 ≤ Real.log E_B := by
      have h := Real.log_le_log (by positivity) hterm_le
      rwa [Real.log_pow] at h
    push_cast at hlog_le
    have h1 : 3 * (d : ℝ) ≤ Real.log E_B / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr (by linarith)
    linarith
  let Tj : ℕ → Finset (ℕ × ℕ) := fun j => T.filter fun p => s_max - (p.1 + p.2) = j
  have hT_part : (∑ p ∈ T, pairWeight a b p) =
      ∑ j ∈ Finset.range (s_max + 1), ∑ p ∈ Tj j, pairWeight a b p := by
    have hmaps : ∀ p ∈ T, s_max - (p.1 + p.2) ∈ Finset.range (s_max + 1) := by
      intro p _
      rw [Finset.mem_range]
      omega
    exact (Finset.sum_fiberwise_of_maps_to (s := T) (t := Finset.range (s_max + 1))
      (g := fun p : ℕ × ℕ => s_max - (p.1 + p.2)) hmaps (fun p => pairWeight a b p)).symm
  let L0_const : ℝ := (Real.log lam / Real.log 2) / 3 + 2
  have hL0_nn : 0 ≤ L0_const := by
    have hlog_lam_nn : 0 ≤ Real.log lam := Real.log_nonneg hlam_ge1
    dsimp only [L0_const]
    positivity
  have hTj_bound : ∀ j ∈ Finset.range (s_max + 1),
      (∑ p ∈ Tj j, pairWeight a b p) ≤
        τ ^ 3 * ((j : ℝ) + L0_const) * (1 / 4 : ℝ) ^ j := by
    intro j hj
    have hj_le : j ≤ s_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hterm_le : ∀ p ∈ Tj j, pairWeight a b p ≤ τ ^ 3 * (1 / 4 : ℝ) ^ j := by
      intro p hp
      have hpT := (Finset.mem_filter.mp hp).1
      have hpj := (Finset.mem_filter.mp hp).2
      have hp_mem := Finset.mem_sdiff.mp hpT
      have hp_prod := Finset.mem_product.mp hp_mem.1
      have hcd_le : p.1 + p.2 ≤ s_max := hT_cd_le p hpT
      have hlt_tau : ((dyadicJ a p.1).card : ℝ) * ((dyadicJ b p.2).card : ℝ) < τ := by
        by_contra hge
        apply hp_mem.2
        exact Finset.mem_filter.mpr ⟨hp_mem.1, not_lt.mp hge⟩
      rw [pairWeight_eq_card_mul_four a b hp_prod.1 hp_prod.2]
      have hsum_eq : p.1 + p.2 + j = s_max := by omega
      have hpow4_eq : (4 : ℝ) ^ (p.1 + p.2) = (4 : ℝ) ^ s_max * (1 / 4 : ℝ) ^ j := by
        have h1 : (4 : ℝ) ^ (p.1 + p.2) * (4 : ℝ) ^ j = (4 : ℝ) ^ s_max := by
          rw [← pow_add, hsum_eq]
        have h4j : (4 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
        calc (4 : ℝ) ^ (p.1 + p.2)
            = (4 : ℝ) ^ (p.1 + p.2) * ((4 : ℝ) * (1 / 4 : ℝ)) ^ j := by norm_num
          _ = (4 : ℝ) ^ (p.1 + p.2) * ((4 : ℝ) ^ j * (1 / 4 : ℝ) ^ j) := by rw [mul_pow]
          _ = ((4 : ℝ) ^ (p.1 + p.2) * (4 : ℝ) ^ j) * (1 / 4 : ℝ) ^ j := by ring
          _ = (4 : ℝ) ^ s_max * (1 / 4 : ℝ) ^ j := by rw [h1]
      rw [hpow4_eq]
      have hmul1 : (((dyadicJ a p.1).card : ℝ) * ((dyadicJ b p.2).card : ℝ)) *
            ((4 : ℝ) ^ s_max * (1 / 4 : ℝ) ^ j) ≤
          τ * (τ ^ 2 * (1 / 4 : ℝ) ^ j) := by
        apply mul_le_mul hlt_tau.le _ (by positivity) hτ_pos.le
        apply mul_le_mul_of_nonneg_right hpow4_lt_tau2.le (by positivity)
      linarith
    have hcard_le : ((Tj j).card : ℝ) ≤ (j : ℝ) + L0_const := by
      by_cases hne : (Tj j).Nonempty
      · let Cs : Finset ℕ := (Tj j).image Prod.fst
        have hCs_ne : Cs.Nonempty := hne.image Prod.fst
        have hcard_eq : (Tj j).card = Cs.card := by
          symm
          apply Finset.card_image_of_injOn
          intro p1 hp1 p2 hp2 hfst
          have hp1T := (Finset.mem_filter.mp hp1).1
          have hp2T := (Finset.mem_filter.mp hp2).1
          have hp1j := (Finset.mem_filter.mp hp1).2
          have hp2j := (Finset.mem_filter.mp hp2).2
          have h1 := hT_cd_le p1 hp1T
          have h2 := hT_cd_le p2 hp2T
          ext
          · exact hfst
          · omega
        let cmin := Cs.min' hCs_ne
        let cmax := Cs.max' hCs_ne
        have hCs_sub : Cs ⊆ Finset.Icc cmin cmax := by
          intro c hc
          exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hc, Finset.le_max' _ _ hc⟩
        have hcmin_le_max : cmin ≤ cmax := Finset.min'_le _ _ (Finset.max'_mem _ hCs_ne)
        have hcard_nat : (Tj j).card ≤ cmax - cmin + 1 := by
          rw [hcard_eq]
          calc Cs.card ≤ (Finset.Icc cmin cmax).card := Finset.card_le_card hCs_sub
            _ = cmax + 1 - cmin := Nat.card_Icc cmin cmax
            _ = cmax - cmin + 1 := by omega
        have hcardR : ((Tj j).card : ℝ) ≤ (cmax : ℝ) - (cmin : ℝ) + 1 := by
          have h1 : ((Tj j).card : ℝ) ≤ ((cmax - cmin + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
          have h2 : ((cmax - cmin + 1 : ℕ) : ℝ) = (cmax : ℝ) - (cmin : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_sub hcmin_le_max, Nat.cast_one]
          linarith
        rcases Finset.mem_image.mp (Finset.max'_mem Cs hCs_ne) with ⟨pmax, hpmax_mem, hpmax_fst⟩
        rcases Finset.mem_image.mp (Finset.min'_mem Cs hCs_ne) with ⟨pmin, hpmin_mem, hpmin_fst⟩
        change pmax.1 = cmax at hpmax_fst
        change pmin.1 = cmin at hpmin_fst
        have hpmaxT := (Finset.mem_filter.mp hpmax_mem).1
        have hpminT := (Finset.mem_filter.mp hpmin_mem).1
        have hpmax_prod := Finset.mem_product.mp (Finset.mem_sdiff.mp hpmaxT).1
        have hpmin_prod := Finset.mem_product.mp (Finset.mem_sdiff.mp hpminT).1
        have hcmax_le : (cmax : ℝ) ≤ (Real.log E_A / Real.log 2) / 3 := by
          rw [← hpmax_fst]; exact hc_bound pmax.1 hpmax_prod.1
        have hdmin_le : (pmin.2 : ℝ) ≤ (Real.log E_B / Real.log 2) / 3 :=
          hd_bound pmin.2 hpmin_prod.2
        have hpminj := (Finset.mem_filter.mp hpmin_mem).2
        have hpmin_cd := hT_cd_le pmin hpminT
        have hsum_min : pmin.1 + pmin.2 + j = s_max := by omega
        have hsum_minR : (cmin : ℝ) + (pmin.2 : ℝ) + (j : ℝ) = (s_max : ℝ) := by
          rw [← hpmin_fst]
          exact_mod_cast hsum_min
        have hlog_prod : Real.log E_A + Real.log E_B = Real.log lam + 3 * Real.log τ := by
          have hlam_eq : E_A * E_B = lam * τ ^ 3 := by
            dsimp only [lam]
            field_simp [(pow_pos hτ_pos 3).ne']
          rw [← Real.log_mul hEA_pos.ne' hEB_pos.ne', hlam_eq,
            Real.log_mul hlam_pos.ne' (pow_pos hτ_pos 3).ne', Real.log_pow]
          ring
        have hdiff_le : (cmax : ℝ) - (cmin : ℝ) + 1 ≤
            ((Real.log E_A + Real.log E_B) / Real.log 2) / 3 -
              ((s_max : ℝ) - (j : ℝ)) + 1 := by
          linarith [hcmax_le, hdmin_le, hsum_minR,
            show ((Real.log E_A / Real.log 2) / 3 + (Real.log E_B / Real.log 2) / 3 =
              ((Real.log E_A + Real.log E_B) / Real.log 2) / 3) by ring]
        have hsplit : ((Real.log E_A + Real.log E_B) / Real.log 2) / 3 =
            (Real.log lam / Real.log 2) / 3 + x_tau := by
          rw [hlog_prod]
          dsimp only [x_tau]
          ring
        rw [hsplit] at hdiff_le
        dsimp only [L0_const]
        linarith [hcardR, hdiff_le, hx_tau_le_succ]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith [hL0_nn]
    calc ∑ p ∈ Tj j, pairWeight a b p
        ≤ ∑ _p ∈ Tj j, (τ ^ 3 * (1 / 4 : ℝ) ^ j) := Finset.sum_le_sum hterm_le
      _ = ((Tj j).card : ℝ) * (τ ^ 3 * (1 / 4 : ℝ) ^ j) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((j : ℝ) + L0_const) * (τ ^ 3 * (1 / 4 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = τ ^ 3 * ((j : ℝ) + L0_const) * (1 / 4 : ℝ) ^ j := by ring
  have hT_bound : (∑ p ∈ T, pairWeight a b p) ≤
      τ ^ 3 * ((4 / 9 : ℝ) * (Real.log lam / Real.log 2) + 28 / 9) := by
    rw [hT_part]
    have hsum1 := Finset.sum_le_sum hTj_bound
    have hsum2 : (∑ j ∈ Finset.range (s_max + 1),
          τ ^ 3 * ((j : ℝ) + L0_const) * (1 / 4 : ℝ) ^ j) =
        τ ^ 3 * ((∑ j ∈ Finset.range (s_max + 1), (j : ℝ) * (1 / 4 : ℝ) ^ j) +
          L0_const * (∑ j ∈ Finset.range (s_max + 1), (1 / 4 : ℝ) ^ j)) := by
      have hrew : ∀ j : ℕ, τ ^ 3 * ((j : ℝ) + L0_const) * (1 / 4 : ℝ) ^ j =
          τ ^ 3 * ((j : ℝ) * (1 / 4 : ℝ) ^ j) +
          τ ^ 3 * (L0_const * (1 / 4 : ℝ) ^ j) := fun j => by ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hsum_j : (∑ j ∈ Finset.range (s_max + 1), (j : ℝ) * (1 / 4 : ℝ) ^ j) +
          L0_const * (∑ j ∈ Finset.range (s_max + 1), (1 / 4 : ℝ) ^ j) ≤
        4 / 9 + L0_const * (4 / 3) := by
      apply add_le_add (weighted_quarter_sum_le (s_max + 1))
      exact mul_le_mul_of_nonneg_left (geom_quarter_sum_le (s_max + 1)) hL0_nn
    have hrew : (4 / 9 : ℝ) + L0_const * (4 / 3) =
        (4 / 9 : ℝ) * (Real.log lam / Real.log 2) + 28 / 9 := by
      dsimp only [L0_const]; ring
    calc ∑ j ∈ Finset.range (s_max + 1), ∑ p ∈ Tj j, pairWeight a b p
        ≤ ∑ j ∈ Finset.range (s_max + 1),
            τ ^ 3 * ((j : ℝ) + L0_const) * (1 / 4 : ℝ) ^ j := hsum1
      _ = τ ^ 3 * ((∑ j ∈ Finset.range (s_max + 1), (j : ℝ) * (1 / 4 : ℝ) ^ j) +
            L0_const * (∑ j ∈ Finset.range (s_max + 1), (1 / 4 : ℝ) ^ j)) := hsum2
      _ ≤ τ ^ 3 * (4 / 9 + L0_const * (4 / 3)) :=
          mul_le_mul_of_nonneg_left hsum_j (by positivity)
      _ = τ ^ 3 * ((4 / 9 : ℝ) * (Real.log lam / Real.log 2) + 28 / 9) := by rw [hrew]
  have hT_half : (∑ p ∈ T, pairWeight a b p) < (1 / 2 : ℝ) * (E_A * E_B) := by
    have hratio := trim_ratio_lt_half hlam_gt
    have hmul := mul_lt_mul_of_pos_left hratio (pow_pos hτ_pos 3)
    have hrhs : τ ^ 3 * (lam / 2) = (1 / 2 : ℝ) * (E_A * E_B) := by
      dsimp only [lam]
      field_simp [(pow_pos hτ_pos 3).ne']
    linarith [hT_bound, hmul, hrhs]
  have hsplit_ST : (∑ p ∈ S, pairWeight a b p) + (∑ p ∈ T, pairWeight a b p) = E_A * E_B := by
    have hsub : S ⊆ dyadicD a ×ˢ dyadicD b := Finset.filter_subset _ _
    have hsd := Finset.sum_sdiff hsub (f := pairWeight a b)
    change (∑ p ∈ T, pairWeight a b p) + (∑ p ∈ S, pairWeight a b p) =
      ∑ p ∈ dyadicD a ×ˢ dyadicD b, pairWeight a b p at hsd
    linarith [hsd, hsum_all]
  have hS_gt : (9 / 128 : ℝ) * (multisetM a * multisetM b) < ∑ p ∈ S, pairWeight a b p := by
    nlinarith [hsplit_ST, hT_half, hEAEB_gt]
  have hSne : S.Nonempty := by
    by_contra h
    have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hSe, Finset.sum_empty] at hS_gt
    have h9 : (0 : ℝ) < (9 / 128 : ℝ) * (multisetM a * multisetM b) := by positivity
    linarith
  exact ⟨hMa_pos, hMb_pos, hSne, hS_gt⟩

/-! ## Bad-event tail bound on `skelGoodCore` -/

lemma avg_skel_bad_le_inv_rpow {n m : ℕ} (hn : 3 ≤ n)
    (a b : Fin n → ℝ) (hMpos : 0 < multisetM a * multisetM b)
    (S : Finset (ℕ × ℕ)) (eS : Fin m ≃ S)
    (hpair : ∀ p : Fin m, (eS p).val.1 ∈ dyadicD a ∧
      (eS p).val.2 ∈ dyadicD b)
    (C0 : ℝ) (hC0 : 3200 ≤ C0)
    (hS_tau : ∀ p : Fin m,
      C0 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 ≤
        ((dyadicJ a ((eS p).val.1)).card : ℝ) *
          ((dyadicJ b ((eS p).val.2)).card : ℝ)) :
    (1 / (Nat.factorial n : ℝ)) *
      (∑ π : Equiv.Perm (Fin n),
        (if skelGoodCore a b S eS (skelOf a b S eS π) then (0 : ℝ) else 1)) ≤
      Real.sqrt (n : ℝ) / Real.sqrt (multisetM a * multisetM b) := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
  have hlog_cube_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := one_le_pow₀ hlog_ge1
  have hlog_le_cube : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 :=
    le_self_pow₀ hlog_ge1 (by norm_num)
  have havg := avg_skel_bad_le hn2 a b S eS hpair
  have hterm_le : ∀ p : Fin m,
      (((n : ℝ) + 1) *
          Real.exp (-(((dyadicJ b ((eS p).val.2)).card : ℝ) *
            ((dyadicJ a ((eS p).val.1)).card : ℝ) / ((n : ℝ) * 8))) +
          ((dyadicJ a ((eS p).val.1)).card : ℝ) *
            ((((dyadicJ a ((eS p).val.1)).card : ℝ) + 1) *
              Real.exp (-((skelTlow a b S eS p : ℕ) : ℝ) / 64))) +
        (((n : ℝ) + 1) *
          Real.exp (-(((dyadicJ a ((eS p).val.1)).card : ℝ) *
            ((dyadicJ b ((eS p).val.2)).card : ℝ) / ((n : ℝ) * 8))) +
          ((dyadicJ b ((eS p).val.2)).card : ℝ) *
            ((((dyadicJ b ((eS p).val.2)).card : ℝ) + 1) *
              Real.exp (-((skelTlow a b S eS p : ℕ) : ℝ) / 64))) ≤
      4 * ((n : ℝ) + 1) ^ 2 * Real.exp (-(24 : ℝ) * Real.log (n : ℝ)) := by
    intro p
    have htau := hS_tau p
    have hJle : ((dyadicJ a ((eS p).val.1)).card : ℝ) ≤ (n : ℝ) := by
      have h1 : (dyadicJ a ((eS p).val.1)).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_univ _
      simpa using (Nat.cast_le (α := ℝ)).mpr h1
    have hKle : ((dyadicJ b ((eS p).val.2)).card : ℝ) ≤ (n : ℝ) := by
      have h1 : (dyadicJ b ((eS p).val.2)).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_univ _
      simpa using (Nat.cast_le (α := ℝ)).mpr h1
    have hTlow_ge : 1599 * (Real.log (n : ℝ)) ^ 3 ≤ ((skelTlow a b S eS p : ℕ) : ℝ) := by
      have hlt : ((dyadicJ a ((eS p).val.1)).card : ℝ) *
          ((dyadicJ b ((eS p).val.2)).card : ℝ) / (2 * (n : ℝ)) - 1 <
          ((skelTlow a b S eS p : ℕ) : ℝ) := by
        dsimp [skelTlow]
        linarith [Nat.lt_floor_add_one (((dyadicJ a ((eS p).val.1)).card : ℝ) *
          ((dyadicJ b ((eS p).val.2)).card : ℝ) / (2 * (n : ℝ)))]
      have hdiv : C0 / 2 * (Real.log (n : ℝ)) ^ 3 ≤
          ((dyadicJ a ((eS p).val.1)).card : ℝ) *
            ((dyadicJ b ((eS p).val.2)).card : ℝ) / (2 * (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [htau]
      have h1600 : 1600 * (Real.log (n : ℝ)) ^ 3 ≤
          ((dyadicJ a ((eS p).val.1)).card : ℝ) *
            ((dyadicJ b ((eS p).val.2)).card : ℝ) / (2 * (n : ℝ)) := by
        have hC : 1600 ≤ C0 / 2 := by linarith
        nlinarith [hdiv, hC, hlog_cube_ge1]
      linarith
    have hexp1 : Real.exp (-(((dyadicJ b ((eS p).val.2)).card : ℝ) *
          ((dyadicJ a ((eS p).val.1)).card : ℝ) / ((n : ℝ) * 8))) ≤
        Real.exp (-(24 : ℝ) * Real.log (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h1 : 400 * (Real.log (n : ℝ)) ^ 3 ≤
          ((dyadicJ b ((eS p).val.2)).card : ℝ) *
            ((dyadicJ a ((eS p).val.1)).card : ℝ) / ((n : ℝ) * 8) := by
        rw [le_div_iff₀ (by positivity)]
        have h3200 : 3200 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 ≤
            C0 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by
          have h1 : 3200 * (n : ℝ) ≤ C0 * (n : ℝ) := mul_le_mul_of_nonneg_right hC0 hnR.le
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have hcomm : ((dyadicJ b ((eS p).val.2)).card : ℝ) *
            ((dyadicJ a ((eS p).val.1)).card : ℝ) =
            ((dyadicJ a ((eS p).val.1)).card : ℝ) *
            ((dyadicJ b ((eS p).val.2)).card : ℝ) := mul_comm _ _
        linarith [htau, h3200, hcomm,
          show (400 * (Real.log (n : ℝ)) ^ 3 * ((n : ℝ) * 8) =
            3200 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3) by ring]
      have h2 : (24 : ℝ) * Real.log (n : ℝ) ≤ 400 * (Real.log (n : ℝ)) ^ 3 := by
        linarith [hlog_le_cube, hlog_ge1]
      linarith
    have hexp2 : Real.exp (-(((dyadicJ a ((eS p).val.1)).card : ℝ) *
          ((dyadicJ b ((eS p).val.2)).card : ℝ) / ((n : ℝ) * 8))) ≤
        Real.exp (-(24 : ℝ) * Real.log (n : ℝ)) := by
      rw [mul_comm ((dyadicJ a ((eS p).val.1)).card : ℝ) _]
      exact hexp1
    have hexp3 : Real.exp (-((skelTlow a b S eS p : ℕ) : ℝ) / 64) ≤
        Real.exp (-(24 : ℝ) * Real.log (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h1 : (24 : ℝ) * Real.log (n : ℝ) ≤ ((skelTlow a b S eS p : ℕ) : ℝ) / 64 := by
        have h2 : 1536 * Real.log (n : ℝ) ≤ 1599 * (Real.log (n : ℝ)) ^ 3 := by
          linarith [hlog_le_cube, hlog_ge1]
        linarith
      linarith
    have hcoeff1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [hnR]
    have hcoeffJ : ((dyadicJ a ((eS p).val.1)).card : ℝ) *
          (((dyadicJ a ((eS p).val.1)).card : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by
      nlinarith [hJle, hnR, Nat.cast_nonneg (α := ℝ) ((dyadicJ a ((eS p).val.1)).card)]
    have hcoeffK : ((dyadicJ b ((eS p).val.2)).card : ℝ) *
          (((dyadicJ b ((eS p).val.2)).card : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by
      nlinarith [hKle, hnR, Nat.cast_nonneg (α := ℝ) ((dyadicJ b ((eS p).val.2)).card)]
    have hexp_nn : 0 ≤ Real.exp (-(24 : ℝ) * Real.log (n : ℝ)) := (Real.exp_pos _).le
    have hA1 : ((n : ℝ) + 1) *
          Real.exp (-(((dyadicJ b ((eS p).val.2)).card : ℝ) *
            ((dyadicJ a ((eS p).val.1)).card : ℝ) / ((n : ℝ) * 8))) ≤
        ((n : ℝ) + 1) ^ 2 * Real.exp (-(24 : ℝ) * Real.log (n : ℝ)) :=
      mul_le_mul hcoeff1 hexp1 (Real.exp_pos _).le (by positivity)
    have hA2 : ((dyadicJ a ((eS p).val.1)).card : ℝ) *
          ((((dyadicJ a ((eS p).val.1)).card : ℝ) + 1) *
            Real.exp (-((skelTlow a b S eS p : ℕ) : ℝ) / 64)) ≤
        ((n : ℝ) + 1) ^ 2 * Real.exp (-(24 : ℝ) * Real.log (n : ℝ)) := by
      rw [← mul_assoc]
      exact mul_le_mul hcoeffJ hexp3 (Real.exp_pos _).le (by positivity)
    have hB1 : ((n : ℝ) + 1) *
          Real.exp (-(((dyadicJ a ((eS p).val.1)).card : ℝ) *
            ((dyadicJ b ((eS p).val.2)).card : ℝ) / ((n : ℝ) * 8))) ≤
        ((n : ℝ) + 1) ^ 2 * Real.exp (-(24 : ℝ) * Real.log (n : ℝ)) :=
      mul_le_mul hcoeff1 hexp2 (Real.exp_pos _).le (by positivity)
    have hB2 : ((dyadicJ b ((eS p).val.2)).card : ℝ) *
          ((((dyadicJ b ((eS p).val.2)).card : ℝ) + 1) *
            Real.exp (-((skelTlow a b S eS p : ℕ) : ℝ) / 64)) ≤
        ((n : ℝ) + 1) ^ 2 * Real.exp (-(24 : ℝ) * Real.log (n : ℝ)) := by
      rw [← mul_assoc]
      exact mul_le_mul hcoeffK hexp3 (Real.exp_pos _).le (by positivity)
    linarith
  have hm_le : m ≤ (n + 1) * (n + 1) := by
    have hS_sub : S ⊆ dyadicD a ×ˢ dyadicD b := by
      intro x hx
      have hp := hpair (eS.symm ⟨x, hx⟩)
      simpa using Finset.mem_product.mpr hp
    have hDa : (dyadicD a).card ≤ n + 1 := by
      calc (dyadicD a).card ≤ (Finset.range (n + 1)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = n + 1 := Finset.card_range (n + 1)
    have hDb : (dyadicD b).card ≤ n + 1 := by
      calc (dyadicD b).card ≤ (Finset.range (n + 1)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = n + 1 := Finset.card_range (n + 1)
    calc m = S.card := by simpa using Fintype.card_congr eS
      _ ≤ (dyadicD a ×ˢ dyadicD b).card := Finset.card_le_card hS_sub
      _ = (dyadicD a).card * (dyadicD b).card := Finset.card_product _ _
      _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul hDa hDb
  have hmR_le : (m : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have h : ((m : ℕ) : ℝ) ≤ (((n + 1) * (n + 1) : ℕ) : ℝ) := by exact_mod_cast hm_le
    push_cast at h
    nlinarith
  have hsum_le : (∑ p : Fin m,
      4 * ((n : ℝ) + 1) ^ 2 * Real.exp (-(24 : ℝ) * Real.log (n : ℝ))) ≤
      4 * ((n : ℝ) + 1) ^ 4 * Real.exp (-(24 : ℝ) * Real.log (n : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have hexp_nn : 0 ≤ Real.exp (-(24 : ℝ) * Real.log (n : ℝ)) := (Real.exp_pos _).le
    calc (m : ℝ) * (4 * ((n : ℝ) + 1) ^ 2 * Real.exp (-(24 : ℝ) * Real.log (n : ℝ)))
        ≤ ((n : ℝ) + 1) ^ 2 *
            (4 * ((n : ℝ) + 1) ^ 2 * Real.exp (-(24 : ℝ) * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hmR_le (by positivity)
      _ = 4 * ((n : ℝ) + 1) ^ 4 * Real.exp (-(24 : ℝ) * Real.log (n : ℝ)) := by ring
  have hexp_eq : Real.exp (-(24 : ℝ) * Real.log (n : ℝ)) = ((n : ℝ) ^ 24)⁻¹ := by
    rw [show -(24 : ℝ) * Real.log (n : ℝ) = ((24 : ℕ) : ℝ) * (-Real.log (n : ℝ)) by
      push_cast; ring]
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log hnR, inv_pow]
  have hn_pow_le : 4 * ((n : ℝ) + 1) ^ 4 ≤ (n : ℝ) ^ 8 := by
    have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have h2 : ((n : ℝ) + 1) ^ 4 ≤ (2 * (n : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h1 4
    have h3 : 4 * (2 * (n : ℝ)) ^ 4 = 64 * (n : ℝ) ^ 4 := by ring
    have h4 : (64 : ℝ) ≤ (n : ℝ) ^ 4 := by
      have h34 : (3 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hn3R 4
      linarith [show (64 : ℝ) ≤ (3 : ℝ) ^ 4 by norm_num]
    nlinarith [pow_pos hnR 4]
  have hprod_le : 4 * ((n : ℝ) + 1) ^ 4 * Real.exp (-(24 : ℝ) * Real.log (n : ℝ)) ≤
      1 / (n : ℝ) ^ 3 := by
    rw [hexp_eq]
    have h1 : 4 * ((n : ℝ) + 1) ^ 4 * ((n : ℝ) ^ 24)⁻¹ ≤ (n : ℝ) ^ 8 * ((n : ℝ) ^ 24)⁻¹ :=
      mul_le_mul_of_nonneg_right hn_pow_le (by positivity)
    have h2 : (n : ℝ) ^ 8 * ((n : ℝ) ^ 24)⁻¹ ≤ 1 / (n : ℝ) ^ 3 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hpow : (n : ℝ) ^ 11 ≤ (n : ℝ) ^ 24 := pow_le_pow_right₀ hn1 (by norm_num)
      rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hnR 24) (pow_pos hnR 3)]
      nlinarith [show (n : ℝ) ^ 8 * (n : ℝ) ^ 3 = (n : ℝ) ^ 11 by ring]
    exact le_trans h1 h2
  have hfinal_rhs : 1 / (n : ℝ) ^ 3 ≤
      Real.sqrt (n : ℝ) / Real.sqrt (multisetM a * multisetM b) := by
    have hMle : multisetM a * multisetM b ≤ (n : ℝ) ^ 6 := by
      calc multisetM a * multisetM b ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 3 :=
            mul_le_mul (multisetM_le_cube a) (multisetM_le_cube b) (multisetM_nonneg b) (by positivity)
        _ = (n : ℝ) ^ 6 := by ring
    have hsqrt_le : Real.sqrt (multisetM a * multisetM b) ≤ (n : ℝ) ^ 3 := by
      have h := Real.sqrt_le_sqrt hMle
      rwa [show (n : ℝ) ^ 6 = ((n : ℝ) ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h
    have hsqrt_pos : 0 < Real.sqrt (multisetM a * multisetM b) := Real.sqrt_pos.mpr hMpos
    have h1 : 1 / (n : ℝ) ^ 3 ≤ 1 / Real.sqrt (multisetM a * multisetM b) :=
      one_div_le_one_div_of_le hsqrt_pos hsqrt_le
    have h2 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
    calc 1 / (n : ℝ) ^ 3 ≤ 1 / Real.sqrt (multisetM a * multisetM b) := h1
      _ ≤ Real.sqrt (n : ℝ) / Real.sqrt (multisetM a * multisetM b) :=
          div_le_div_of_nonneg_right h2 hsqrt_pos.le
  calc (1 / (Nat.factorial n : ℝ)) *
        (∑ π : Equiv.Perm (Fin n),
          (if skelGoodCore a b S eS (skelOf a b S eS π) then (0 : ℝ) else 1))
      ≤ ∑ p : Fin m, _ := havg
    _ ≤ ∑ p : Fin m, 4 * ((n : ℝ) + 1) ^ 2 * Real.exp (-(24 : ℝ) * Real.log (n : ℝ)) :=
        Finset.sum_le_sum (fun p _ => hterm_le p)
    _ ≤ 4 * ((n : ℝ) + 1) ^ 4 * Real.exp (-(24 : ℝ) * Real.log (n : ℝ)) := hsum_le
    _ ≤ 1 / (n : ℝ) ^ 3 := hprod_le
    _ ≤ Real.sqrt (n : ℝ) / Real.sqrt (multisetM a * multisetM b) := hfinal_rhs

/-! ## Marginal distribution of `(I_p(π), I'_p(π))` conditioned on `|I_p(π)| = u` -/

private lemma exists_perm_map_subset_and_ambient {n u : ℕ} (J I1 I2 : Finset (Fin n))
    (hI1J : I1 ⊆ J) (hI2J : I2 ⊆ J) (hI1 : I1.card = u) (hI2 : I2.card = u) :
    ∃ α : Equiv.Perm (Fin n), I1.image α = I2 ∧ J.image α = J := by
  classical
  let A : Fin 2 → Finset (Fin n) := fun i => if i = 0 then I1 else J \ I1
  let B : Fin 2 → Finset (Fin n) := fun i => if i = 0 then I2 else J \ I2
  have hAdisj : ∀ i j : Fin 2, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_sdiff_self_right
    · exact disjoint_sdiff_self_left
    · exact absurd rfl hij
  have hBdisj : ∀ i j : Fin 2, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_sdiff_self_right
    · exact disjoint_sdiff_self_left
    · exact absurd rfl hij
  have hAunion : (Finset.univ : Finset (Fin 2)).biUnion A = J := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two]
    constructor
    · rintro (hx | hx)
      · exact hI1J hx
      · exact (Finset.mem_sdiff.mp hx).1
    · intro hxJ
      by_cases hx1 : x ∈ I1
      · exact Or.inl hx1
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hxJ, hx1⟩)
  have hBunion : (Finset.univ : Finset (Fin 2)).biUnion B = J := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two]
    constructor
    · rintro (hx | hx)
      · exact hI2J hx
      · exact (Finset.mem_sdiff.mp hx).1
    · intro hxJ
      by_cases hx2 : x ∈ I2
      · exact Or.inl hx2
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hxJ, hx2⟩)
  have hcard_sdiff : (J \ I1).card = (J \ I2).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hI1J, Finset.inter_eq_left.mpr hI2J, hI1, hI2]
  have hcard_eq : ∀ i : Fin 2, (A i).card = (B i).card := by
    intro i
    fin_cases i
    · simp [A, B, hI1, hI2]
    · simp [A, B, hcard_sdiff]
  let loc : (i : Fin 2) → ({x : Fin n // x ∈ A i} ≃ {y : Fin n // y ∈ B i}) :=
    fun i => (Finset.equivFinOfCardEq (hcard_eq i)).trans (Finset.equivFinOfCardEq rfl).symm
  let comp : {x : Fin n // x ∉ (Finset.univ : Finset (Fin 2)).biUnion A} ≃
      {y : Fin n // y ∉ (Finset.univ : Finset (Fin 2)).biUnion B} :=
    { toFun := fun x => ⟨x.val, by rw [hBunion, ← hAunion]; exact x.property⟩
      invFun := fun y => ⟨y.val, by rw [hAunion, ← hBunion]; exact y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨glueBlocks A B hAdisj hBdisj loc comp, ?_, ?_⟩
  · simpa [A, B] using glueBlocks_image A B hAdisj hBdisj loc comp 0
  · have h1 := glueBlocks_image A B hAdisj hBdisj loc comp 0
    have h2 := glueBlocks_image A B hAdisj hBdisj loc comp 1
    have hJu1 : J = A 0 ∪ A 1 := by
      ext x
      constructor
      · intro hxJ
        by_cases hx1 : x ∈ I1
        · exact Finset.mem_union_left _ (by simpa [A] using hx1)
        · exact Finset.mem_union_right _ (by simp [A, hxJ, hx1])
      · intro hx
        rcases Finset.mem_union.mp hx with hx0 | hx1
        · exact hI1J (by simpa [A] using hx0)
        · exact (Finset.mem_sdiff.mp (by simpa [A] using hx1)).1
    have hJu2 : J = B 0 ∪ B 1 := by
      ext x
      constructor
      · intro hxJ
        by_cases hx2 : x ∈ I2
        · exact Finset.mem_union_left _ (by simpa [B] using hx2)
        · exact Finset.mem_union_right _ (by simp [B, hxJ, hx2])
      · intro hx
        rcases Finset.mem_union.mp hx with hx0 | hx1
        · exact hI2J (by simpa [B] using hx0)
        · exact (Finset.mem_sdiff.mp (by simpa [B] using hx1)).1
    conv_lhs => rw [hJu1]
    rw [Finset.image_union, h1, h2, ← hJu2]

private lemma avg_perm_skel_block_eq {n u : ℕ}
    (J K : Finset (Fin n)) (g : Finset (Fin n) → Finset (Fin n) → ℝ) :
    let I_of : Equiv.Perm (Fin n) → Finset (Fin n) := fun π =>
      J.filter fun i => π i ∈ K
    let I'_of : Equiv.Perm (Fin n) → Finset (Fin n) := fun π =>
      (I_of π).image π
    let Uset : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun π => (I_of π).card = u
    (Uset.Nonempty → 0 < Nat.choose J.card u * Nat.choose K.card u) ∧
    (Uset.Nonempty →
      (1 / (Nat.factorial n : ℝ)) *
        (∑ π ∈ Uset, g (I_of π) (I'_of π)) =
      ((Uset.card : ℝ) / (Nat.factorial n : ℝ)) *
        ((1 / ((Nat.choose J.card u : ℝ) * (Nat.choose K.card u : ℝ))) *
          ∑ I ∈ J.powersetCard u, ∑ I' ∈ K.powersetCard u, g I I')) := by
  classical
  intro I_of I'_of Uset
  let PairSet : Finset (Finset (Fin n) × Finset (Fin n)) :=
    J.powersetCard u ×ˢ K.powersetCard u
  have hmaps : ∀ π ∈ Uset, (I_of π, I'_of π) ∈ PairSet := by
    intro π hπ
    have hcard : (I_of π).card = u := (Finset.mem_filter.mp hπ).2
    have hIsub : I_of π ⊆ J := Finset.filter_subset _ _
    have hI'sub : I'_of π ⊆ K := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    have hI'card : (I'_of π).card = u := by
      dsimp only [I'_of]
      rw [Finset.card_image_of_injective _ π.injective, hcard]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hIsub, hcard⟩,
        Finset.mem_powersetCard.mpr ⟨hI'sub, hI'card⟩⟩
  have hfiber_card : ∀ p1 p2 : Finset (Fin n) × Finset (Fin n),
      p1 ∈ PairSet → p2 ∈ PairSet →
      (Uset.filter fun π => (I_of π, I'_of π) = p1).card =
        (Uset.filter fun π => (I_of π, I'_of π) = p2).card := by
    intro p1 p2 hp1 hp2
    rcases p1 with ⟨I1, I'1⟩
    rcases p2 with ⟨I2, I'2⟩
    have hp1' := Finset.mem_product.mp hp1
    have hp2' := Finset.mem_product.mp hp2
    have hI1 := Finset.mem_powersetCard.mp hp1'.1
    have hI'1 := Finset.mem_powersetCard.mp hp1'.2
    have hI2 := Finset.mem_powersetCard.mp hp2'.1
    have hI'2 := Finset.mem_powersetCard.mp hp2'.2
    obtain ⟨α, hαI, hαJ⟩ := exists_perm_map_subset_and_ambient J I1 I2 hI1.1 hI2.1 hI1.2 hI2.2
    obtain ⟨β, hβI, hβK⟩ := exists_perm_map_subset_and_ambient K I'1 I'2 hI'1.1 hI'2.1 hI'1.2 hI'2.2
    have hα_mem_J : ∀ x : Fin n, α⁻¹ x ∈ J ↔ x ∈ J := by
      intro x
      constructor
      · intro hx
        have h := Finset.mem_image_of_mem α hx
        rw [hαJ] at h
        simpa using h
      · intro hx
        rw [← hαJ] at hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, hyx⟩
        have h : α⁻¹ x = y := by rw [← hyx]; simp
        rwa [h]
    have hβ_mem_K : ∀ y : Fin n, β y ∈ K ↔ y ∈ K := by
      intro y
      constructor
      · intro hy
        rw [← hβK] at hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, hzy⟩
        rw [← β.injective hzy]
        exact hz
      · intro hy
        rw [← hβK]
        exact Finset.mem_image_of_mem β hy
    let Φ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun π => β * π * α⁻¹
    have hΦ_inj : Function.Injective Φ := by
      intro π1 π2 hEq
      have h1 := congrArg (fun ρ : Equiv.Perm (Fin n) => β⁻¹ * ρ * α) hEq
      simpa [Φ, mul_assoc] using h1
    have hI_Φ : ∀ π : Equiv.Perm (Fin n),
        I_of π = I1 → I_of (Φ π) = I2 := by
      intro π hπ1
      ext x
      simp only [I_of, Finset.mem_filter, Φ, Equiv.Perm.mul_apply, hβ_mem_K]
      constructor
      · rintro ⟨hxJ, hπK⟩
        have hxαJ : α⁻¹ x ∈ J := (hα_mem_J x).mpr hxJ
        have hxI1 : α⁻¹ x ∈ I1 := by
          rw [← hπ1]
          exact Finset.mem_filter.mpr ⟨hxαJ, hπK⟩
        rw [← hαI]
        have hx_eq : α (α⁻¹ x) = x := Equiv.apply_symm_apply α x
        rw [← hx_eq]
        exact Finset.mem_image_of_mem α hxI1
      · intro hxI2
        refine ⟨hI2.1 hxI2, ?_⟩
        rw [← hαI] at hxI2
        rcases Finset.mem_image.mp hxI2 with ⟨y, hy1, hyx⟩
        have hαx : α⁻¹ x = y := by
          have := congrArg α.symm hyx
          simpa using this.symm
        rw [hαx]
        rw [← hπ1] at hy1
        exact (Finset.mem_filter.mp hy1).2
    have hI'_Φ : ∀ π : Equiv.Perm (Fin n),
        I_of π = I1 → I'_of π = I'1 → I'_of (Φ π) = I'2 := by
      intro π hπ1 hπ'1
      have h2 := hI_Φ π hπ1
      dsimp only [I'_of]
      rw [h2, ← hβI, ← hπ'1]
      dsimp only [I'_of]
      rw [hπ1]
      ext z
      simp only [Finset.mem_image, Φ, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨x, hxI2, rfl⟩
        rw [← hαI] at hxI2
        rcases Finset.mem_image.mp hxI2 with ⟨y, hy1, hyx⟩
        have hαx : α⁻¹ x = y := by
          have := congrArg α.symm hyx
          simpa using this.symm
        rw [hαx]
        exact ⟨π y, ⟨y, hy1, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨y, hy1, rfl⟩, rfl⟩
        refine ⟨α y, ?_, by simp⟩
        rw [← hαI]
        exact Finset.mem_image_of_mem α hy1
    refine Finset.card_bij (fun π _ => Φ π) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      have hEq : (I_of π, I'_of π) = (I1, I'1) := hπ.2
      have h1 : I_of π = I1 := congrArg Prod.fst hEq
      have h2 : I'_of π = I'1 := congrArg Prod.snd hEq
      have h1' := hI_Φ π h1
      have h2' := hI'_Φ π h1 h2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext h1' h2'⟩
      rw [h1', hI2.2]
    · intro π1 _ π2 _ h
      exact hΦ_inj h
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      have hEq : (I_of ρ, I'_of ρ) = (I2, I'2) := hρ.2
      have h1 : I_of ρ = I2 := congrArg Prod.fst hEq
      have h2 : I'_of ρ = I'2 := congrArg Prod.snd hEq
      let π : Equiv.Perm (Fin n) := β⁻¹ * ρ * α
      have hΦπ : Φ π = ρ := by
        dsimp [Φ, π]
        ext x
        simp
      have hπ_I1 : I_of π = I1 := by
        ext x
        rw [show x ∈ I_of π ↔ x ∈ J ∧ β.symm (ρ (α x)) ∈ K by
          dsimp only [I_of, π]; rw [Finset.mem_filter]; rfl]
        have hβinv_K : ∀ y : Fin n, β.symm y ∈ K ↔ y ∈ K := by
          intro y
          have h := hβ_mem_K (β.symm y)
          rw [Equiv.apply_symm_apply] at h
          exact h.symm
        rw [hβinv_K]
        constructor
        · rintro ⟨hxJ, hρK⟩
          have hxαJ : α x ∈ J := by
            rw [← hαJ]
            exact Finset.mem_image_of_mem α hxJ
          have hxI2 : α x ∈ I2 := by
            rw [← h1]
            exact Finset.mem_filter.mpr ⟨hxαJ, hρK⟩
          rw [← hαI] at hxI2
          rcases Finset.mem_image.mp hxI2 with ⟨y, hy1, hyx⟩
          rwa [← α.injective hyx]
        · intro hxI1
          refine ⟨hI1.1 hxI1, ?_⟩
          have hxI2 : α x ∈ I2 := by rw [← hαI]; exact Finset.mem_image_of_mem α hxI1
          rw [← h1] at hxI2
          exact (Finset.mem_filter.mp hxI2).2
      have hπ_I'1 : I'_of π = I'1 := by
        dsimp only [I'_of]
        rw [hπ_I1]
        ext z
        simp only [Finset.mem_image, π, Equiv.Perm.mul_apply]
        constructor
        · rintro ⟨x, hx1, rfl⟩
          have hxI2 : α x ∈ I2 := by rw [← hαI]; exact Finset.mem_image_of_mem α hx1
          rw [← h1] at hxI2
          have hmem : ρ (α x) ∈ I'2 := by
            rw [← h2]; exact Finset.mem_image_of_mem ρ hxI2
          rw [← hβI] at hmem
          rcases Finset.mem_image.mp hmem with ⟨w, hw1, hw⟩
          have hinv : β⁻¹ (ρ (α x)) = w := by
            have := congrArg β.symm hw
            simpa using this.symm
          rwa [hinv]
        · intro hz1
          have hz2 : β z ∈ I'2 := by rw [← hβI]; exact Finset.mem_image_of_mem β hz1
          rw [← h2] at hz2
          dsimp only [I'_of] at hz2
          rw [h1] at hz2
          rcases Finset.mem_image.mp hz2 with ⟨y, hy2, hyz⟩
          rw [← hαI] at hy2
          rcases Finset.mem_image.mp hy2 with ⟨x, hx1, rfl⟩
          refine ⟨x, hx1, ?_⟩
          have h := congrArg β.symm hyz
          simpa using h
      refine ⟨π, ?_, hΦπ⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hπ_I1, hI1.2]⟩,
        Prod.ext hπ_I1 hπ_I'1⟩
  constructor
  · intro hUne
    obtain ⟨π0, hπ0⟩ := hUne
    have hp0 := hmaps π0 hπ0
    have hcard_pos : 0 < PairSet.card := Finset.card_pos.mpr ⟨(I_of π0, I'_of π0), hp0⟩
    dsimp only [PairSet] at hcard_pos
    rwa [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard] at hcard_pos
  · intro hUne
    obtain ⟨π0, hπ0⟩ := hUne
    let p0 : Finset (Fin n) × Finset (Fin n) := (I_of π0, I'_of π0)
    have hp0 : p0 ∈ PairSet := hmaps π0 hπ0
    let C : ℕ := (Uset.filter fun π => (I_of π, I'_of π) = p0).card
    have hUcard : Uset.card = PairSet.card * C := by
      have h := Finset.card_eq_sum_card_fiberwise (s := Uset) (t := PairSet)
        (f := fun π => (I_of π, I'_of π)) hmaps
      rw [h]
      have hconst : ∀ p ∈ PairSet,
          (Uset.filter fun π => (I_of π, I'_of π) = p).card = C :=
        fun p hp => hfiber_card p p0 hp hp0
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum : (∑ π ∈ Uset, g (I_of π) (I'_of π)) =
        (C : ℝ) * ∑ p ∈ PairSet, g p.1 p.2 := by
      have h := Finset.sum_fiberwise_of_maps_to (s := Uset) (t := PairSet)
        (g := fun π => (I_of π, I'_of π)) hmaps (fun π => g (I_of π) (I'_of π))
      rw [← h]
      have hconst : ∀ p ∈ PairSet,
          (∑ π ∈ Uset.filter fun π => (I_of π, I'_of π) = p,
            g (I_of π) (I'_of π)) = (C : ℝ) * g p.1 p.2 := by
        intro p hp
        have hcongr : (∑ π ∈ Uset.filter fun π => (I_of π, I'_of π) = p,
              g (I_of π) (I'_of π)) =
            ∑ _π ∈ Uset.filter fun π => (I_of π, I'_of π) = p, g p.1 p.2 := by
          apply Finset.sum_congr rfl; intro π hπ
          have hEq : (I_of π, I'_of π) = p := (Finset.mem_filter.mp hπ).2
          rw [← hEq]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, hfiber_card p p0 hp hp0]
      rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
    have hPairCard : (PairSet.card : ℝ) =
        (Nat.choose J.card u : ℝ) * (Nat.choose K.card u : ℝ) := by
      dsimp only [PairSet]
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
      push_cast; rfl
    have hPairPos : 0 < (PairSet.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨p0, hp0⟩
    have hsum_pair : (∑ p ∈ PairSet, g p.1 p.2) =
        ∑ I ∈ J.powersetCard u, ∑ I' ∈ K.powersetCard u, g I I' := by
      dsimp only [PairSet]
      rw [Finset.sum_product]
    have hUcardR : (Uset.card : ℝ) = (PairSet.card : ℝ) * (C : ℝ) := by
      exact_mod_cast hUcard
    rw [hsum, hsum_pair, ← hPairCard, hUcardR]
    field_simp [hPairPos.ne']

/-! ## Lemma 1.3: Two-sided `RoosElementary` double pullback -/

noncomputable def zHExp2 {p rA rB : ℕ} [NeZero p] (κ : ℝ)
    (Ap : Fin rA → ZMod p) (Bp : Fin rB → ZMod p) (u : ℕ) (θ : ZMod p) : ℝ :=
  κ * (u : ℝ) / (2 * (rB : ℝ) ^ 2) *
    ∑ b : Fin rB, ∑ b' : Fin rB, (distFp Ap (θ * (Bp b - Bp b'))) ^ 2

lemma zHExp2_nonneg {p rA rB : ℕ} [NeZero p] (κ : ℝ) (hκ : 0 ≤ κ)
    (Ap : Fin rA → ZMod p) (Bp : Fin rB → ZMod p) (u : ℕ) (θ : ZMod p) :
    0 ≤ zHExp2 κ Ap Bp u θ := by
  dsimp only [zHExp2]
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg; intro b _
  apply Finset.sum_nonneg; intro b' _
  positivity

lemma zHExp2_zero {p rA rB : ℕ} [NeZero p] (κ : ℝ)
    (Ap : Fin rA → ZMod p) (Bp : Fin rB → ZMod p) (u : ℕ) (hrA : 0 < rA) :
    zHExp2 κ Ap Bp u 0 = 0 := by
  dsimp only [zHExp2]
  have h0 : (∑ b : Fin rB, ∑ b' : Fin rB,
      (distFp Ap ((0 : ZMod p) * (Bp b - Bp b'))) ^ 2) = 0 := by
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro b' _
    rw [zero_mul, distFp_zero hrA]
    norm_num
  rw [h0, mul_zero]

lemma sqrt_zHExp2_subadd {p rA rB : ℕ} [NeZero p]
    (κ : ℝ) (hκ : 0 ≤ κ) (Ap : Fin rA → ZMod p) (Bp : Fin rB → ZMod p)
    (u : ℕ) (ξ η : ZMod p) :
    Real.sqrt (zHExp2 κ Ap Bp u (ξ + η)) ≤
      Real.sqrt (zHExp2 κ Ap Bp u ξ) + Real.sqrt (zHExp2 κ Ap Bp u η) := by
  let V : Fin rB × Fin rB → ZMod p := fun q => Bp q.1 - Bp q.2
  let β : ℝ := κ * (u : ℝ) / (2 * (rB : ℝ) ^ 2)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hz : ∀ θ : ZMod p,
      zHExp2 κ Ap Bp u θ = β * ∑ q : Fin rB × Fin rB, (distFp Ap (V q * θ)) ^ 2 := by
    intro θ
    dsimp only [zHExp2, β]
    congr 1
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro b' _
    have hcomm : V (b, b') * θ = θ * (Bp b - Bp b') := by dsimp [V]; ring
    rw [hcomm]
  rw [hz (ξ + η), hz ξ, hz η]
  exact sqrt_weighted_distFp_sum_subadd Ap V β hβ ξ η

lemma zHExp2_eq_sin_sum {p rA rB : ℕ} [NeZero p] (κ : ℝ)
    (Ap : Fin rA → ZMod p) (Bp : Fin rB → ZMod p)
    (hrA : 0 < rA) (hrB : 0 < rB) (u : ℕ) (θ : ZMod p) :
    zHExp2 κ Ap Bp u θ =
      (κ * (u : ℝ) / ((rA : ℝ) ^ 2 * (rB : ℝ) ^ 2)) *
        ∑ a : Fin rA, ∑ a' : Fin rA, ∑ b : Fin rB, ∑ b' : Fin rB,
          (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
            (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2 := by
  classical
  have hrAR : (0 : ℝ) < (rA : ℝ) := by exact_mod_cast hrA
  have hrBR : (0 : ℝ) < (rB : ℝ) := by exact_mod_cast hrB
  let Sin : Fin rA → Fin rA → Fin rB → Fin rB → ℝ := fun a a' b b' =>
    (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
      (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
      (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2
  have hswap : (∑ a : Fin rA, ∑ a' : Fin rA, ∑ b : Fin rB, ∑ b' : Fin rB, Sin a a' b b') =
      ∑ b : Fin rB, ∑ b' : Fin rB, ∑ a : Fin rA, ∑ a' : Fin rA, Sin a a' b b' := by
    calc (∑ a : Fin rA, ∑ a' : Fin rA, ∑ b : Fin rB, ∑ b' : Fin rB, Sin a a' b b')
        = ∑ a : Fin rA, ∑ b : Fin rB, ∑ a' : Fin rA, ∑ b' : Fin rB, Sin a a' b b' := by
            apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
      _ = ∑ b : Fin rB, ∑ a : Fin rA, ∑ a' : Fin rA, ∑ b' : Fin rB, Sin a a' b b' :=
            Finset.sum_comm
      _ = ∑ b : Fin rB, ∑ b' : Fin rB, ∑ a : Fin rA, ∑ a' : Fin rA, Sin a a' b b' := by
            apply Finset.sum_congr rfl; intro b _
            calc (∑ a : Fin rA, ∑ a' : Fin rA, ∑ b' : Fin rB, Sin a a' b b')
                = ∑ a : Fin rA, ∑ b' : Fin rB, ∑ a' : Fin rA, Sin a a' b b' := by
                    apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
              _ = ∑ b' : Fin rB, ∑ a : Fin rA, ∑ a' : Fin rA, Sin a a' b b' := Finset.sum_comm
  have hinner : ∀ b b' : Fin rB,
      (∑ a : Fin rA, ∑ a' : Fin rA, Sin a a' b b') =
        ((rA : ℝ) ^ 2 / 2) * (distFp Ap (θ * (Bp b - Bp b'))) ^ 2 := by
    intro b b'
    have h1 : (∑ a : Fin rA, ∑ a' : Fin rA, Sin a a' b b') =
        ∑ a : Fin rA, ∑ a' : Fin rA,
          (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Bp b - Bp b').val : ℝ)) *
            (((Ap a).val : ℝ) - ((Ap a').val : ℝ))))) ^ 2 := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro a' _
      dsimp only [Sin]
      have harg : Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
            (((Bp b).val : ℝ) - ((Bp b').val : ℝ))) =
          Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Bp b).val : ℝ) - ((Bp b').val : ℝ)) *
            (((Ap a).val : ℝ) - ((Ap a').val : ℝ))) := by ring
      rw [harg]
      exact zlog_sin_sq_zmod_sub_arg p θ (Bp b) (Bp b') (Ap a) (Ap a')
    rw [h1]
    exact sum_sin_sq_zmod_eq_distFp Ap hrA θ (Bp b - Bp b')
  rw [hswap]
  simp_rw [hinner, ← Finset.mul_sum]
  dsimp only [zHExp2]
  field_simp [hrAR.ne', hrBR.ne']

lemma zHExp2_symm {p rA rB : ℕ} [NeZero p] (κ : ℝ)
    (Ap : Fin rA → ZMod p) (Bp : Fin rB → ZMod p)
    (hrA : 0 < rA) (hrB : 0 < rB) (u : ℕ) (θ : ZMod p) :
    zHExp2 κ Ap Bp u θ = zHExp2 κ Bp Ap u θ := by
  rw [zHExp2_eq_sin_sum κ Ap Bp hrA hrB u θ, zHExp2_eq_sin_sum κ Bp Ap hrB hrA u θ]
  have hswap : (∑ a : Fin rA, ∑ a' : Fin rA, ∑ b : Fin rB, ∑ b' : Fin rB,
        (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
          (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
          (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2) =
      ∑ b : Fin rB, ∑ b' : Fin rB, ∑ a : Fin rA, ∑ a' : Fin rA,
        (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
          (((Bp b).val : ℝ) - ((Bp b').val : ℝ)) *
          (((Ap a).val : ℝ) - ((Ap a').val : ℝ))))) ^ 2 := by
    calc (∑ a : Fin rA, ∑ a' : Fin rA, ∑ b : Fin rB, ∑ b' : Fin rB,
          (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
            (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2)
        = ∑ a : Fin rA, ∑ b : Fin rB, ∑ a' : Fin rA, ∑ b' : Fin rB,
            (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
              (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
              (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2 := by
            apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
      _ = ∑ b : Fin rB, ∑ a : Fin rA, ∑ a' : Fin rA, ∑ b' : Fin rB,
            (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
              (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
              (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2 := Finset.sum_comm
      _ = ∑ b : Fin rB, ∑ b' : Fin rB, ∑ a : Fin rA, ∑ a' : Fin rA,
            (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
              (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
              (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2 := by
            apply Finset.sum_congr rfl; intro b _
            calc (∑ a : Fin rA, ∑ a' : Fin rA, ∑ b' : Fin rB,
                  (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
                    (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
                    (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2)
                = ∑ a : Fin rA, ∑ b' : Fin rB, ∑ a' : Fin rA,
                    (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
                      (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
                      (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2 := by
                    apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
              _ = ∑ b' : Fin rB, ∑ a : Fin rA, ∑ a' : Fin rA,
                    (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
                      (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
                      (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2 := Finset.sum_comm
      _ = ∑ b : Fin rB, ∑ b' : Fin rB, ∑ a : Fin rA, ∑ a' : Fin rA,
            (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
              (((Bp b).val : ℝ) - ((Bp b').val : ℝ)) *
              (((Ap a).val : ℝ) - ((Ap a').val : ℝ))))) ^ 2 := by
            apply Finset.sum_congr rfl; intro b _
            apply Finset.sum_congr rfl; intro b' _
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro a' _
            congr 2; ring
  rw [hswap]
  ring_nf

private lemma sum_powersetCard_map_emb {n b u : ℕ} (emb : Fin b ↪ Fin n)
    (J : Finset (Fin n)) (hJ : J = (Finset.univ : Finset (Fin b)).map emb)
    (F : Finset (Fin n) → ℝ) :
    ∑ I ∈ J.powersetCard u, F I =
      ∑ S ∈ (Finset.univ : Finset (Fin b)).powersetCard u, F (S.map emb) := by
  classical
  symm
  refine Finset.sum_bij (fun S _ => S.map emb) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨?_, ?_⟩
    · rw [hJ]
      exact Finset.map_subset_map.mpr hS.1
    · rw [Finset.card_map, hS.2]
  · intro S1 _ S2 _ h
    exact Finset.map_injective emb h
  · intro I hI
    rw [Finset.mem_powersetCard] at hI
    have hIsub : I ⊆ (Finset.univ : Finset (Fin b)).map emb := hJ ▸ hI.1
    let S : Finset (Fin b) := (Finset.univ : Finset (Fin b)).filter fun t => emb t ∈ I
    have hSmap : S.map emb = I := by
      ext x
      rw [Finset.mem_map]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact (Finset.mem_filter.mp ht).2
      · intro hx
        rcases Finset.mem_map.mp (hIsub hx) with ⟨t, _, rfl⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ?_⟩, hSmap⟩
    rw [← Finset.card_map emb, hSmap]
    exact hI.2
  · intro S _
    rfl

noncomputable def zκ1 (c_R : ℝ) : ℝ :=
  Real.exp (-(4 * (Real.exp (2 * (c_R / Real.pi ^ 2)) - 1)))

noncomputable def zκ2 (c_R : ℝ) : ℝ :=
  (zκ1 c_R) ^ 2 * (c_R / Real.pi ^ 2) / 4

lemma zκ1_pos {c_R : ℝ} : 0 < zκ1 c_R := Real.exp_pos _

lemma zκ1_le_one {c_R : ℝ} (hcR : 0 ≤ c_R) : zκ1 c_R ≤ 1 := by
  dsimp only [zκ1]
  apply Real.exp_le_one_iff.mpr
  have h0 : 0 ≤ 2 * (c_R / Real.pi ^ 2) := by positivity
  have h1 : 1 ≤ Real.exp (2 * (c_R / Real.pi ^ 2)) := Real.one_le_exp h0
  linarith

lemma zκ2_pos {c_R : ℝ} (hcR : 0 < c_R) : 0 < zκ2 c_R := by
  dsimp only [zκ2]
  have h1 : 0 < zκ1 c_R := zκ1_pos
  positivity

lemma avg_twoSided_fourier_le_H {p n u vc ud rA rB mA mB : ℕ} [NeZero p]
    (c_R : ℝ) (hcR : 0 < c_R)
    (hu : 2 ≤ u) (huvc : u ≤ vc) (huud : u ≤ ud)
    (hrA : 1 ≤ rA) (hrB : 1 ≤ rB) (hmA : 1 ≤ mA) (hmB : 1 ≤ mB)
    (hvc_eq : vc = mA * rA) (hud_eq : ud = mB * rB)
    (J K : Finset (Fin n)) (hJ : J.card = vc) (hK : K.card = ud)
    (aP bP : Fin n → ZMod p)
    (Ap : Fin rA → ZMod p) (Bp : Fin rB → ZMod p)
    (eJ : Fin vc ≃ {i : Fin n // i ∈ J})
    (eK : Fin ud ≃ {k : Fin n // k ∈ K})
    (fA : Fin vc → Fin rA) (fB : Fin ud → Fin rB)
    (hfA_fib : ∀ a : Fin rA, ((Finset.univ : Finset (Fin vc)).filter fun t => fA t = a).card = mA)
    (hfB_fib : ∀ b : Fin rB, ((Finset.univ : Finset (Fin ud)).filter fun s => fB s = b).card = mB)
    (haP_eq : ∀ t : Fin vc, aP (eJ t).val = Ap (fA t))
    (hbP_eq : ∀ s : Fin ud, bP (eK s).val = Bp (fB s)) :
    let aR : Fin n → ℝ := fun i => ((aP i).val : ℝ)
    let bR : Fin n → ℝ := fun k => ((bP k).val : ℝ)
    (1 / ((Nat.choose vc u : ℝ) * (Nat.choose ud u : ℝ))) *
      ∑ I ∈ J.powersetCard u, ∑ I' ∈ K.powersetCard u,
        (1 / (p : ℝ)) * ∑ θ : ZMod p,
          Real.exp (- zFourierExp (c_R / Real.pi ^ 2)
            (subseqU aR u I) (subseqU bR u I') θ) ≤
      (1 / (p : ℝ)) * ∑ θ : ZMod p,
        Real.exp (- zHExp2 (zκ2 c_R) Ap Bp u θ) := by
  classical
  intro aR bR
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hvc2 : 2 ≤ vc := le_trans hu huvc
  have hud2 : 2 ≤ ud := le_trans hu huud
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hvcR : (0 : ℝ) < (vc : ℝ) := by exact_mod_cast (by omega : 0 < vc)
  have hudR : (0 : ℝ) < (ud : ℝ) := by exact_mod_cast (by omega : 0 < ud)
  have hrAR : (0 : ℝ) < (rA : ℝ) := by exact_mod_cast hrA
  have hrBR : (0 : ℝ) < (rB : ℝ) := by exact_mod_cast hrB
  have hmAR : (0 : ℝ) < (mA : ℝ) := by exact_mod_cast hmA
  have hmBR : (0 : ℝ) < (mB : ℝ) := by exact_mod_cast hmB
  let embJ : Fin vc ↪ Fin n :=
    ⟨fun t => (eJ t).val, fun t1 t2 h => eJ.injective (Subtype.ext h)⟩
  let embK : Fin ud ↪ Fin n :=
    ⟨fun s => (eK s).val, fun s1 s2 h => eK.injective (Subtype.ext h)⟩
  have hJemb : J = (Finset.univ : Finset (Fin vc)).map embJ := by
    ext x
    rw [Finset.mem_map]
    constructor
    · intro hx; refine ⟨eJ.symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      change (eJ (eJ.symm ⟨x, hx⟩)).val = x; rw [Equiv.apply_symm_apply]
    · rintro ⟨t, _, rfl⟩; exact (eJ t).property
  have hKemb : K = (Finset.univ : Finset (Fin ud)).map embK := by
    ext x
    rw [Finset.mem_map]
    constructor
    · intro hx; refine ⟨eK.symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      change (eK (eK.symm ⟨x, hx⟩)).val = x; rw [Equiv.apply_symm_apply]
    · rintro ⟨s, _, rfl⟩; exact (eK s).property
  let c : ℝ := c_R / Real.pi ^ 2
  have hcpos : 0 < c := by dsimp [c]; positivity
  let κ1 : ℝ := zκ1 c_R
  have hκ1_pos : 0 < κ1 := zκ1_pos
  have hκ1_le : κ1 ≤ 1 := zκ1_le_one hcR.le
  -- Rewrite the LHS sum over powersetCard via embJ and embK and swap θ outside
  let Pvc : Finset (Finset (Fin vc)) := (Finset.univ : Finset (Fin vc)).powersetCard u
  let Pud : Finset (Finset (Fin ud)) := (Finset.univ : Finset (Fin ud)).powersetCard u
  let Kbase : ZMod p → Fin vc → Fin vc → Fin ud → Fin ud → ℝ := fun θ t t' s s' =>
    (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
      (((Ap (fA t)).val : ℝ) - ((Ap (fA t')).val : ℝ)) *
      (((Bp (fB s)).val : ℝ) - ((Bp (fB s')).val : ℝ))))) ^ 2
  have hz_eq : ∀ (S : Finset (Fin vc)) (S' : Finset (Fin ud)) (θ : ZMod p),
      S.card = u → S'.card = u →
      zFourierExp c (subseqU aR u (S.map embJ)) (subseqU bR u (S'.map embK)) θ =
        (c / (u : ℝ) ^ 3) * ∑ t ∈ S, ∑ t' ∈ S, ∑ s ∈ S', ∑ s' ∈ S',
          Kbase θ t t' s s' := by
    intro S S' θ hS hS'
    dsimp only [zFourierExp]
    congr 1
    have hI : (S.map embJ).card = u := by rw [Finset.card_map, hS]
    have hI' : (S'.map embK).card = u := by rw [Finset.card_map, hS']
    let F1 : ℝ → ℝ → ℝ := fun x y =>
      ∑ k : Fin u, ∑ l : Fin u,
        (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
          (x - y) * (subseqU bR u (S'.map embK) k - subseqU bR u (S'.map embK) l)))) ^ 2
    have hsub1 := zlog_sum_subseqU₂ aR (S.map embJ) hI F1
    have h1 : (∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
          (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (subseqU aR u (S.map embJ) i - subseqU aR u (S.map embJ) j) *
            (subseqU bR u (S'.map embK) k - subseqU bR u (S'.map embK) l)))) ^ 2) =
        ∑ x ∈ S.map embJ, ∑ y ∈ S.map embJ, F1 (aR x) (aR y) := hsub1
    have h2 : ∀ x y : Fin n, F1 (aR x) (aR y) =
        ∑ z ∈ S'.map embK, ∑ w ∈ S'.map embK,
          (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (aR x - aR y) * (bR z - bR w)))) ^ 2 := by
      intro x y
      exact zlog_sum_subseqU₂ bR (S'.map embK) hI' (fun z w =>
        (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
          (aR x - aR y) * (z - w)))) ^ 2)
    rw [h1]
    simp_rw [h2, Finset.sum_map]
    apply Finset.sum_congr rfl; intro t _
    apply Finset.sum_congr rfl; intro t' _
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro s' _
    dsimp only [Kbase, aR, bR]
    change (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
      (((aP (eJ t).val).val : ℝ) - ((aP (eJ t').val).val : ℝ)) *
      (((bP (eK s).val).val : ℝ) - ((bP (eK s').val).val : ℝ))))) ^ 2 =
      (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        (((Ap (fA t)).val : ℝ) - ((Ap (fA t')).val : ℝ)) *
        (((Bp (fB s)).val : ℝ) - ((Bp (fB s')).val : ℝ))))) ^ 2
    rw [haP_eq t, haP_eq t', hbP_eq s, hbP_eq s']
  have hθ_bound : ∀ θ : ZMod p,
      (1 / ((Nat.choose vc u : ℝ) * (Nat.choose ud u : ℝ))) *
        ∑ S ∈ Pvc, ∑ S' ∈ Pud,
          Real.exp (- ((c / (u : ℝ) ^ 3) *
            ∑ t ∈ S, ∑ t' ∈ S, ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s')) ≤
        Real.exp (- zHExp2 (zκ2 c_R) Ap Bp u θ) := by
    intro θ
    let K2 : Fin ud → Fin ud → ℝ := fun s s' =>
      (1 / (u : ℝ) ^ 3) * ((u : ℝ) * ((u : ℝ) - 1) / ((vc : ℝ) * ((vc : ℝ) - 1))) *
        ∑ t : Fin vc, ∑ t' : Fin vc, Kbase θ t t' s s'
    have hKbase_nn : ∀ t t' s s', 0 ≤ Kbase θ t t' s s' := fun _ _ _ _ => by positivity
    have hKbase_le1 : ∀ t t' s s', Kbase θ t t' s s' ≤ 1 := by
      intro t t' s s'
      have h := Real.abs_sin_le_one (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        (((Ap (fA t)).val : ℝ) - ((Ap (fA t')).val : ℝ)) *
        (((Bp (fB s)).val : ℝ) - ((Bp (fB s')).val : ℝ))))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs, Kbase] using hsq
    have hK2_nn : ∀ s s', 0 ≤ K2 s s' := by
      intro s s'
      dsimp only [K2]
      have hvcR2 : (2 : ℝ) ≤ (vc : ℝ) := by exact_mod_cast hvc2
      have huR2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      have hvc1 : 0 ≤ (vc : ℝ) - 1 := by linarith
      have hu1 : 0 ≤ (u : ℝ) - 1 := by linarith
      apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg; intro t _
      apply Finset.sum_nonneg; intro t' _
      exact hKbase_nn t t' s s'
    have hK2_symm : ∀ s s', K2 s s' = K2 s' s := by
      intro s s'
      dsimp only [K2]
      apply congrArg (((1 / (u : ℝ) ^ 3) * ((u : ℝ) * ((u : ℝ) - 1) / ((vc : ℝ) * ((vc : ℝ) - 1)))) * ·)
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro t' _
      dsimp only [Kbase]
      have harg : Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Ap (fA t)).val : ℝ) - ((Ap (fA t')).val : ℝ)) *
            (((Bp (fB s)).val : ℝ) - ((Bp (fB s')).val : ℝ))) =
          -(Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Ap (fA t)).val : ℝ) - ((Ap (fA t')).val : ℝ)) *
            (((Bp (fB s')).val : ℝ) - ((Bp (fB s)).val : ℝ)))) := by ring
      rw [harg, Real.sin_neg]
      ring
    have hK2_self : ∀ s, K2 s s = 0 := by
      intro s
      dsimp only [K2]
      have h0 : (∑ t : Fin vc, ∑ t' : Fin vc, Kbase θ t t' s s) = 0 := by
        apply Finset.sum_eq_zero; intro t _
        apply Finset.sum_eq_zero; intro t' _
        dsimp only [Kbase]
        have hz : (((Bp (fB s)).val : ℝ) - ((Bp (fB s)).val : ℝ)) = 0 := sub_self _
        rw [hz]; ring_nf; simp
      rw [h0, mul_zero]
    have hK2_le : ∀ s s', K2 s s' ≤ 1 / (u : ℝ) := by
      intro s s'
      dsimp only [K2]
      have hsum_le : (∑ t : Fin vc, ∑ t' : Fin vc, Kbase θ t t' s s') ≤
          (vc : ℝ) * ((vc : ℝ) - 1) := by
        have hdiag : ∀ t : Fin vc, Kbase θ t t s s' = 0 := by
          intro t
          dsimp only [Kbase]
          have hz : (((Ap (fA t)).val : ℝ) - ((Ap (fA t)).val : ℝ)) = 0 := sub_self _
          rw [hz]; ring_nf; simp
        have hrow : ∀ t : Fin vc, (∑ t' : Fin vc, Kbase θ t t' s s') ≤ (vc : ℝ) - 1 := by
          intro t
          rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin vc)) _ (Finset.mem_univ t)]
          rw [hdiag t, zero_add]
          calc ∑ t' ∈ (Finset.univ : Finset (Fin vc)).erase t, Kbase θ t t' s s'
              ≤ ∑ _t' ∈ (Finset.univ : Finset (Fin vc)).erase t, (1 : ℝ) :=
                Finset.sum_le_sum (fun t' _ => hKbase_le1 t t' s s')
            _ = (((Finset.univ : Finset (Fin vc)).erase t).card : ℝ) := by simp
            _ = (vc : ℝ) - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin,
                  Nat.cast_sub (by omega : 1 ≤ vc)]
                norm_num
        calc ∑ t : Fin vc, ∑ t' : Fin vc, Kbase θ t t' s s'
            ≤ ∑ _t : Fin vc, ((vc : ℝ) - 1) := Finset.sum_le_sum (fun t _ => hrow t)
          _ = (vc : ℝ) * ((vc : ℝ) - 1) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have hvc1 : 0 < (vc : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (vc : ℝ) := by exact_mod_cast hvc2
        linarith
      have hu1 : 0 ≤ (u : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
        linarith
      have hcoef_nn : 0 ≤ (1 / (u : ℝ) ^ 3) * ((u : ℝ) * ((u : ℝ) - 1) / ((vc : ℝ) * ((vc : ℝ) - 1))) := by
        positivity
      calc (1 / (u : ℝ) ^ 3) * ((u : ℝ) * ((u : ℝ) - 1) / ((vc : ℝ) * ((vc : ℝ) - 1))) *
            ∑ t : Fin vc, ∑ t' : Fin vc, Kbase θ t t' s s'
          ≤ (1 / (u : ℝ) ^ 3) * ((u : ℝ) * ((u : ℝ) - 1) / ((vc : ℝ) * ((vc : ℝ) - 1))) *
              ((vc : ℝ) * ((vc : ℝ) - 1)) := mul_le_mul_of_nonneg_left hsum_le hcoef_nn
        _ = ((u : ℝ) - 1) / (u : ℝ) ^ 2 := by
            field_simp [huR.ne', hvcR.ne', hvc1.ne']
        _ ≤ 1 / (u : ℝ) := by
            rw [div_le_div_iff₀ (pow_pos huR 2) huR]
            nlinarith [huR]
    -- First pullback: fix S' ∈ Pud, average over S ∈ Pvc
    have hpull1 : ∀ S' ∈ Pud,
        (1 / (Nat.choose vc u : ℝ)) *
          ∑ S ∈ Pvc, Real.exp (- ((c / (u : ℝ) ^ 3) *
            ∑ t ∈ S, ∑ t' ∈ S, ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s')) ≤
          Real.exp (- (c * κ1 * quadSum K2 S')) := by
      intro S' hS'
      have hS'card : S'.card = u := (Finset.mem_powersetCard.mp hS').2
      let K1 : Fin vc → Fin vc → ℝ := fun t t' =>
        (1 / (u : ℝ) ^ 3) * ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s'
      have hK1_nn : ∀ t t', 0 ≤ K1 t t' := by
        intro t t'; dsimp only [K1]
        apply mul_nonneg (by positivity)
        apply Finset.sum_nonneg; intro s _
        apply Finset.sum_nonneg; intro s' _
        exact hKbase_nn t t' s s'
      have hK1_symm : ∀ t t', K1 t t' = K1 t' t := by
        intro t t'; dsimp only [K1]
        apply congrArg ((1 / (u : ℝ) ^ 3) * ·)
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro s' _
        dsimp only [Kbase]
        have harg : Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
              (((Ap (fA t)).val : ℝ) - ((Ap (fA t')).val : ℝ)) *
              (((Bp (fB s)).val : ℝ) - ((Bp (fB s')).val : ℝ))) =
            -(Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
              (((Ap (fA t')).val : ℝ) - ((Ap (fA t)).val : ℝ)) *
              (((Bp (fB s)).val : ℝ) - ((Bp (fB s')).val : ℝ)))) := by ring
        rw [harg, Real.sin_neg]; ring
      have hK1_self : ∀ t, K1 t t = 0 := by
        intro t; dsimp only [K1]
        have h0 : (∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t s s') = 0 := by
          apply Finset.sum_eq_zero; intro s _
          apply Finset.sum_eq_zero; intro s' _
          dsimp only [Kbase]
          have hz : (((Ap (fA t)).val : ℝ) - ((Ap (fA t)).val : ℝ)) = 0 := sub_self _
          rw [hz]; ring_nf; simp
        rw [h0, mul_zero]
      have hK1_le : ∀ t t', K1 t t' ≤ 1 / (u : ℝ) := by
        intro t t'; dsimp only [K1]
        have hsum : (∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s') ≤ (u : ℝ) ^ 2 := by
          calc ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s'
              ≤ ∑ _s ∈ S', ∑ _s' ∈ S', (1 : ℝ) := by
                apply Finset.sum_le_sum; intro s _
                apply Finset.sum_le_sum; intro s' _
                exact hKbase_le1 t t' s s'
            _ = (u : ℝ) ^ 2 := by
                simp [Finset.sum_const, nsmul_eq_mul, hS'card]; ring
        calc (1 / (u : ℝ) ^ 3) * ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s'
            ≤ (1 / (u : ℝ) ^ 3) * (u : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 1 / (u : ℝ) := by field_simp [huR.ne']
      let Jvc : Finset (Fin vc) := Finset.univ.filter fun i : Fin vc => i.val < u
      have hJvc : Jvc.card = u := zlog_filter_lt_card huvc
      have havg1 := avg_subset_quad_exp_le hvc2 hu Jvc hJvc K1 hK1_nn hK1_symm hK1_self
        (1 / (u : ℝ)) (by positivity) hK1_le c hcpos
      have hκ_eq : Real.exp (-(4 * (Real.exp (2 * c * (u : ℝ) * (1 / (u : ℝ))) - 1))) = κ1 := by
        dsimp only [κ1, zκ1, c]
        congr 2
        field_simp [huR.ne']
      have havg_quad : (1 / (Nat.choose vc u : ℝ)) * ∑ S ∈ Pvc, quadSum K1 S = quadSum K2 S' := by
        have hpair := avg_powerset_pair_sum hvc2 hu huvc K1 hK1_self
        change (1 / (Nat.choose vc u : ℝ)) * ∑ S ∈ Pvc, quadSum K1 S =
          ((u : ℝ) * ((u : ℝ) - 1) / ((vc : ℝ) * ((vc : ℝ) - 1))) *
            ∑ t : Fin vc, ∑ t' : Fin vc, K1 t t' at hpair
        rw [hpair]
        dsimp only [quadSum, K1, K2]
        have hswap_t : (∑ t : Fin vc, ∑ t' : Fin vc,
              (1 / (u : ℝ) ^ 3) * ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s') =
            (1 / (u : ℝ) ^ 3) * ∑ s ∈ S', ∑ s' ∈ S', ∑ t : Fin vc, ∑ t' : Fin vc,
              Kbase θ t t' s s' := by
          have h1 : ∀ t : Fin vc, (∑ t' : Fin vc,
                (1 / (u : ℝ) ^ 3) * ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s') =
              (1 / (u : ℝ) ^ 3) * ∑ t' : Fin vc, ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s' :=
            fun t => (Finset.mul_sum _ _ _).symm
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          calc (∑ t : Fin vc, ∑ t' : Fin vc, ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s')
              = ∑ t : Fin vc, ∑ s ∈ S', ∑ t' : Fin vc, ∑ s' ∈ S', Kbase θ t t' s s' := by
                  apply Finset.sum_congr rfl; intro t _; rw [Finset.sum_comm]
            _ = ∑ s ∈ S', ∑ t : Fin vc, ∑ t' : Fin vc, ∑ s' ∈ S', Kbase θ t t' s s' :=
                  Finset.sum_comm
            _ = ∑ s ∈ S', ∑ s' ∈ S', ∑ t : Fin vc, ∑ t' : Fin vc, Kbase θ t t' s s' := by
                  apply Finset.sum_congr rfl; intro s _
                  calc (∑ t : Fin vc, ∑ t' : Fin vc, ∑ s' ∈ S', Kbase θ t t' s s')
                      = ∑ t : Fin vc, ∑ s' ∈ S', ∑ t' : Fin vc, Kbase θ t t' s s' := by
                          apply Finset.sum_congr rfl; intro t _; rw [Finset.sum_comm]
                    _ = ∑ s' ∈ S', ∑ t : Fin vc, ∑ t' : Fin vc, Kbase θ t t' s s' := Finset.sum_comm
        rw [hswap_t]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro s' _
        ring
      have hLHS_eq : ∀ S : Finset (Fin vc),
          c * quadSum K1 S =
            (c / (u : ℝ) ^ 3) * ∑ t ∈ S, ∑ t' ∈ S, ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s' := by
        intro S; dsimp only [quadSum, K1]; simp_rw [← Finset.mul_sum]; ring
      calc (1 / (Nat.choose vc u : ℝ)) *
            ∑ S ∈ Pvc, Real.exp (- ((c / (u : ℝ) ^ 3) *
              ∑ t ∈ S, ∑ t' ∈ S, ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s'))
          = (1 / (Nat.choose vc u : ℝ)) *
              ∑ S ∈ Pvc, Real.exp (- (c * quadSum K1 S)) := by
              congr 1; apply Finset.sum_congr rfl; intro S _; rw [hLHS_eq S]
        _ ≤ Real.exp (- (c * κ1 * ((1 / (Nat.choose vc u : ℝ)) * ∑ S ∈ Pvc, quadSum K1 S))) := by
              simpa only [Pvc, hκ_eq] using havg1
        _ = Real.exp (- (c * κ1 * quadSum K2 S')) := by rw [havg_quad]
    -- Second pullback: average over S' ∈ Pud
    let Jud : Finset (Fin ud) := Finset.univ.filter fun s : Fin ud => s.val < u
    have hJud : Jud.card = u := zlog_filter_lt_card huud
    have hck1_pos : 0 < c * κ1 := mul_pos hcpos hκ1_pos
    have hpull2 := avg_subset_quad_exp_le hud2 hu Jud hJud K2 hK2_nn hK2_symm hK2_self
      (1 / (u : ℝ)) (by positivity) hK2_le (c * κ1) hck1_pos
    have hκ'_ge : κ1 ≤ Real.exp (-(4 * (Real.exp (2 * (c * κ1) * (u : ℝ) * (1 / (u : ℝ))) - 1))) := by
      have harg_le : 2 * (c * κ1) * (u : ℝ) * (1 / (u : ℝ)) ≤ 2 * c := by
        rw [show 2 * (c * κ1) * (u : ℝ) * (1 / (u : ℝ)) = 2 * c * κ1 by field_simp [huR.ne']]
        exact mul_le_of_le_one_right (by positivity) hκ1_le
      have hexp_le : Real.exp (2 * (c * κ1) * (u : ℝ) * (1 / (u : ℝ))) ≤
          Real.exp (2 * (c_R / Real.pi ^ 2)) := by
        simpa only [c] using Real.exp_le_exp.mpr harg_le
      have hκ_le' : zκ1 c_R ≤
          Real.exp (-(4 * (Real.exp (2 * (c * κ1) * (u : ℝ) * (1 / (u : ℝ))) - 1))) := by
        dsimp only [zκ1]
        apply Real.exp_le_exp.mpr
        linarith [hexp_le]
      exact hκ_le'
    have havg_quad2 : (1 / (Nat.choose ud u : ℝ)) * ∑ S' ∈ Pud, quadSum K2 S' =
        ((u : ℝ) * ((u : ℝ) - 1) / ((vc : ℝ) * ((vc : ℝ) - 1))) *
          ((u : ℝ) * ((u : ℝ) - 1) / ((ud : ℝ) * ((ud : ℝ) - 1))) *
          ((1 / (u : ℝ) ^ 3) *
            ∑ t : Fin vc, ∑ t' : Fin vc, ∑ s : Fin ud, ∑ s' : Fin ud, Kbase θ t t' s s') := by
      have hpair := avg_powerset_pair_sum hud2 hu huud K2 hK2_self
      change (1 / (Nat.choose ud u : ℝ)) * ∑ S' ∈ Pud, quadSum K2 S' =
        ((u : ℝ) * ((u : ℝ) - 1) / ((ud : ℝ) * ((ud : ℝ) - 1))) *
          ∑ s : Fin ud, ∑ s' : Fin ud, K2 s s' at hpair
      rw [hpair]
      dsimp only [K2]
      simp_rw [← Finset.mul_sum]
      have hswap_st : (∑ s : Fin ud, ∑ s' : Fin ud, ∑ t : Fin vc, ∑ t' : Fin vc,
            Kbase θ t t' s s') =
          ∑ t : Fin vc, ∑ t' : Fin vc, ∑ s : Fin ud, ∑ s' : Fin ud, Kbase θ t t' s s' := by
        calc (∑ s : Fin ud, ∑ s' : Fin ud, ∑ t : Fin vc, ∑ t' : Fin vc, Kbase θ t t' s s')
            = ∑ s : Fin ud, ∑ t : Fin vc, ∑ s' : Fin ud, ∑ t' : Fin vc, Kbase θ t t' s s' := by
                apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_comm]
          _ = ∑ t : Fin vc, ∑ s : Fin ud, ∑ s' : Fin ud, ∑ t' : Fin vc, Kbase θ t t' s s' :=
                Finset.sum_comm
          _ = ∑ t : Fin vc, ∑ t' : Fin vc, ∑ s : Fin ud, ∑ s' : Fin ud, Kbase θ t t' s s' := by
                apply Finset.sum_congr rfl; intro t _
                calc (∑ s : Fin ud, ∑ s' : Fin ud, ∑ t' : Fin vc, Kbase θ t t' s s')
                    = ∑ s : Fin ud, ∑ t' : Fin vc, ∑ s' : Fin ud, Kbase θ t t' s s' := by
                        apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_comm]
                  _ = ∑ t' : Fin vc, ∑ s : Fin ud, ∑ s' : Fin ud, Kbase θ t t' s s' := Finset.sum_comm
      rw [hswap_st]
      ring
    have hKbase_fib :
        (∑ t : Fin vc, ∑ t' : Fin vc, ∑ s : Fin ud, ∑ s' : Fin ud, Kbase θ t t' s s') =
          (mA : ℝ) ^ 2 * (mB : ℝ) ^ 2 *
            ∑ a : Fin rA, ∑ a' : Fin rA, ∑ b : Fin rB, ∑ b' : Fin rB,
              (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
                (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
                (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2 := by
      have hinner_s : ∀ t t' : Fin vc,
          (∑ s : Fin ud, ∑ s' : Fin ud, Kbase θ t t' s s') =
            (mB : ℝ) ^ 2 * ∑ b : Fin rB, ∑ b' : Fin rB,
              (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
                (((Ap (fA t)).val : ℝ) - ((Ap (fA t')).val : ℝ)) *
                (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2 := by
        intro t t'
        exact zlog_fiber_sum₂ fB hfB_fib (fun b b' =>
          (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Ap (fA t)).val : ℝ) - ((Ap (fA t')).val : ℝ)) *
            (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2)
      simp_rw [hinner_s, ← Finset.mul_sum]
      have houter := zlog_fiber_sum₂ fA hfA_fib (fun a a' =>
        ∑ b : Fin rB, ∑ b' : Fin rB,
          (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
            (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2)
      rw [houter]
      ring
    have hexp_ge : zHExp2 (zκ2 c_R) Ap Bp u θ ≤
        c * κ1 * Real.exp (-(4 * (Real.exp (2 * (c * κ1) * (u : ℝ) * (1 / (u : ℝ))) - 1))) *
          ((1 / (Nat.choose ud u : ℝ)) * ∑ S' ∈ Pud, quadSum K2 S') := by
      rw [havg_quad2, hKbase_fib]
      have hsum_nn : 0 ≤ ∑ a : Fin rA, ∑ a' : Fin rA, ∑ b : Fin rB, ∑ b' : Fin rB,
          (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
            (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2 := by
        apply Finset.sum_nonneg; intro a _
        apply Finset.sum_nonneg; intro a' _
        apply Finset.sum_nonneg; intro b _
        apply Finset.sum_nonneg; intro b' _
        positivity
      rw [zHExp2_eq_sin_sum (zκ2 c_R) Ap Bp hrA hrB u θ]
      have hvc_cast : (vc : ℝ) = (mA : ℝ) * (rA : ℝ) := by exact_mod_cast hvc_eq
      have hud_cast : (ud : ℝ) = (mB : ℝ) * (rB : ℝ) := by exact_mod_cast hud_eq
      have hvc2R : (2 : ℝ) ≤ (vc : ℝ) := by exact_mod_cast hvc2
      have hud2R : (2 : ℝ) ≤ (ud : ℝ) := by exact_mod_cast hud2
      have hu2R : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      have hvc1 : 0 < (vc : ℝ) - 1 := by linarith
      have hud1 : 0 < (ud : ℝ) - 1 := by linarith
      have hcoef1 : (u : ℝ) ^ 2 / (2 * (vc : ℝ) ^ 2) ≤
          ((u : ℝ) * ((u : ℝ) - 1) / ((vc : ℝ) * ((vc : ℝ) - 1))) := by
        have hvc_le : (vc : ℝ) * ((vc : ℝ) - 1) ≤ (vc : ℝ) ^ 2 := by nlinarith [hvcR]
        have hu_le : (u : ℝ) ≤ 2 * ((u : ℝ) - 1) := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (u : ℝ) ^ 2 * ((vc : ℝ) * ((vc : ℝ) - 1)) ≤ (u : ℝ) ^ 2 * (vc : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hvc_le (sq_nonneg (u : ℝ))
        have h2 : (u : ℝ) * (u : ℝ) * (vc : ℝ) ^ 2 ≤
            (u : ℝ) * (2 * ((u : ℝ) - 1)) * (vc : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg (vc : ℝ))
          exact mul_le_mul_of_nonneg_left hu_le huR.le
        nlinarith [h1, h2]
      have hcoef2 : (u : ℝ) ^ 2 / (2 * (ud : ℝ) ^ 2) ≤
          ((u : ℝ) * ((u : ℝ) - 1) / ((ud : ℝ) * ((ud : ℝ) - 1))) := by
        have hud_le : (ud : ℝ) * ((ud : ℝ) - 1) ≤ (ud : ℝ) ^ 2 := by nlinarith [hudR]
        have hu_le : (u : ℝ) ≤ 2 * ((u : ℝ) - 1) := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (u : ℝ) ^ 2 * ((ud : ℝ) * ((ud : ℝ) - 1)) ≤ (u : ℝ) ^ 2 * (ud : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hud_le (sq_nonneg (u : ℝ))
        have h2 : (u : ℝ) * (u : ℝ) * (ud : ℝ) ^ 2 ≤
            (u : ℝ) * (2 * ((u : ℝ) - 1)) * (ud : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg (ud : ℝ))
          exact mul_le_mul_of_nonneg_left hu_le huR.le
        nlinarith [h1, h2]
      have hprod_coef : ((u : ℝ) ^ 2 / (2 * (vc : ℝ) ^ 2)) * ((u : ℝ) ^ 2 / (2 * (ud : ℝ) ^ 2)) *
            ((1 / (u : ℝ) ^ 3) * ((mA : ℝ) ^ 2 * (mB : ℝ) ^ 2)) ≤
          ((u : ℝ) * ((u : ℝ) - 1) / ((vc : ℝ) * ((vc : ℝ) - 1))) *
            ((u : ℝ) * ((u : ℝ) - 1) / ((ud : ℝ) * ((ud : ℝ) - 1))) *
            ((1 / (u : ℝ) ^ 3) * ((mA : ℝ) ^ 2 * (mB : ℝ) ^ 2)) := by
        have htail_nn : 0 ≤ (1 / (u : ℝ) ^ 3) * ((mA : ℝ) ^ 2 * (mB : ℝ) ^ 2) := by positivity
        have hc2_nn : 0 ≤ (u : ℝ) ^ 2 / (2 * (ud : ℝ) ^ 2) := by positivity
        have hc1_nn : 0 ≤ (u : ℝ) * ((u : ℝ) - 1) / ((vc : ℝ) * ((vc : ℝ) - 1)) :=
          div_nonneg (mul_nonneg huR.le (by linarith)) (mul_nonneg hvcR.le hvc1.le)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hcoef1 hcoef2 hc2_nn hc1_nn) htail_nn
      have hleft_simp : ((u : ℝ) ^ 2 / (2 * (vc : ℝ) ^ 2)) * ((u : ℝ) ^ 2 / (2 * (ud : ℝ) ^ 2)) *
            ((1 / (u : ℝ) ^ 3) * ((mA : ℝ) ^ 2 * (mB : ℝ) ^ 2)) =
          (u : ℝ) / (4 * ((rA : ℝ) ^ 2 * (rB : ℝ) ^ 2)) := by
        rw [hvc_cast, hud_cast]
        field_simp [huR.ne', hmAR.ne', hmBR.ne', hrAR.ne', hrBR.ne']
        norm_num
      have hκ_prod : (zκ2 c_R) * (u : ℝ) / ((rA : ℝ) ^ 2 * (rB : ℝ) ^ 2) ≤
          c * κ1 * Real.exp (-(4 * (Real.exp (2 * (c * κ1) * (u : ℝ) * (1 / (u : ℝ))) - 1))) *
            ((u : ℝ) / (4 * ((rA : ℝ) ^ 2 * (rB : ℝ) ^ 2))) := by
        have h1 : (zκ2 c_R) * (u : ℝ) / ((rA : ℝ) ^ 2 * (rB : ℝ) ^ 2) =
            c * κ1 * κ1 * ((u : ℝ) / (4 * ((rA : ℝ) ^ 2 * (rB : ℝ) ^ 2))) := by
          dsimp only [zκ2, κ1, c]
          ring
        rw [h1]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hκ'_ge (by positivity)
      have hcoef_final : (zκ2 c_R) * (u : ℝ) / ((rA : ℝ) ^ 2 * (rB : ℝ) ^ 2) ≤
          c * κ1 * Real.exp (-(4 * (Real.exp (2 * (c * κ1) * (u : ℝ) * (1 / (u : ℝ))) - 1))) *
            (((u : ℝ) * ((u : ℝ) - 1) / ((vc : ℝ) * ((vc : ℝ) - 1))) *
              ((u : ℝ) * ((u : ℝ) - 1) / ((ud : ℝ) * ((ud : ℝ) - 1))) *
              ((1 / (u : ℝ) ^ 3) * ((mA : ℝ) ^ 2 * (mB : ℝ) ^ 2))) := by
        refine le_trans hκ_prod ?_
        rw [← hleft_simp]
        exact mul_le_mul_of_nonneg_left hprod_coef (by positivity)
      calc zκ2 c_R * (u : ℝ) / ((rA : ℝ) ^ 2 * (rB : ℝ) ^ 2) *
            ∑ a : Fin rA, ∑ a' : Fin rA, ∑ b : Fin rB, ∑ b' : Fin rB,
              (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
                (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
                (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2
          ≤ c * κ1 * Real.exp (-(4 * (Real.exp (2 * (c * κ1) * (u : ℝ) * (1 / (u : ℝ))) - 1))) *
              (((u : ℝ) * ((u : ℝ) - 1) / ((vc : ℝ) * ((vc : ℝ) - 1))) *
                ((u : ℝ) * ((u : ℝ) - 1) / ((ud : ℝ) * ((ud : ℝ) - 1))) *
                ((1 / (u : ℝ) ^ 3) * ((mA : ℝ) ^ 2 * (mB : ℝ) ^ 2))) *
              ∑ a : Fin rA, ∑ a' : Fin rA, ∑ b : Fin rB, ∑ b' : Fin rB,
                (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
                  (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
                  (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef_final hsum_nn
        _ = _ := by ring
    have hpull2' := le_trans hpull2 (Real.exp_le_exp.mpr (neg_le_neg hexp_ge))
    calc (1 / ((Nat.choose vc u : ℝ) * (Nat.choose ud u : ℝ))) *
          ∑ S ∈ Pvc, ∑ S' ∈ Pud,
            Real.exp (- ((c / (u : ℝ) ^ 3) *
              ∑ t ∈ S, ∑ t' ∈ S, ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s'))
        = (1 / (Nat.choose ud u : ℝ)) * ∑ S' ∈ Pud,
            ((1 / (Nat.choose vc u : ℝ)) * ∑ S ∈ Pvc,
              Real.exp (- ((c / (u : ℝ) ^ 3) *
                ∑ t ∈ S, ∑ t' ∈ S, ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s'))) := by
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
            ring
      _ ≤ (1 / (Nat.choose ud u : ℝ)) * ∑ S' ∈ Pud, Real.exp (- (c * κ1 * quadSum K2 S')) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum (fun S' hS' => hpull1 S' hS')
      _ ≤ Real.exp (- zHExp2 (zκ2 c_R) Ap Bp u θ) := hpull2'
  -- Assemble the full average over θ, S, S'
  have hmap_sum :
      (∑ I ∈ J.powersetCard u, ∑ I' ∈ K.powersetCard u,
        (1 / (p : ℝ)) * ∑ θ : ZMod p,
          Real.exp (- zFourierExp c (subseqU aR u I) (subseqU bR u I') θ)) =
      ∑ θ : ZMod p, (1 / (p : ℝ)) *
        ∑ S ∈ Pvc, ∑ S' ∈ Pud,
          Real.exp (- ((c / (u : ℝ) ^ 3) *
            ∑ t ∈ S, ∑ t' ∈ S, ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s')) := by
    rw [sum_powersetCard_map_emb embJ J hJemb]
    have hinner : ∀ S ∈ Pvc,
        (∑ I' ∈ K.powersetCard u,
          (1 / (p : ℝ)) * ∑ θ : ZMod p,
            Real.exp (- zFourierExp c (subseqU aR u (S.map embJ)) (subseqU bR u I') θ)) =
        ∑ S' ∈ Pud, (1 / (p : ℝ)) * ∑ θ : ZMod p,
          Real.exp (- ((c / (u : ℝ) ^ 3) *
            ∑ t ∈ S, ∑ t' ∈ S, ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s')) := by
      intro S hS
      rw [sum_powersetCard_map_emb embK K hKemb]
      apply Finset.sum_congr rfl; intro S' hS'
      congr 1
      apply Finset.sum_congr rfl; intro θ _
      rw [hz_eq S S' θ (Finset.mem_powersetCard.mp hS).2 (Finset.mem_powersetCard.mp hS').2]
    rw [Finset.sum_congr rfl hinner]
    have h1 : ∀ S ∈ Pvc,
        (∑ S' ∈ Pud, (1 / (p : ℝ)) * ∑ θ : ZMod p,
          Real.exp (- ((c / (u : ℝ) ^ 3) *
            ∑ t ∈ S, ∑ t' ∈ S, ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s'))) =
        (1 / (p : ℝ)) * ∑ θ : ZMod p, ∑ S' ∈ Pud,
          Real.exp (- ((c / (u : ℝ) ^ 3) *
            ∑ t ∈ S, ∑ t' ∈ S, ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s')) := by
      intro S _
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.mul_sum]
  calc (1 / ((Nat.choose vc u : ℝ) * (Nat.choose ud u : ℝ))) *
        ∑ I ∈ J.powersetCard u, ∑ I' ∈ K.powersetCard u,
          (1 / (p : ℝ)) * ∑ θ : ZMod p,
            Real.exp (- zFourierExp c (subseqU aR u I) (subseqU bR u I') θ)
      = (1 / (p : ℝ)) * ∑ θ : ZMod p,
          ((1 / ((Nat.choose vc u : ℝ) * (Nat.choose ud u : ℝ))) *
            ∑ S ∈ Pvc, ∑ S' ∈ Pud,
              Real.exp (- ((c / (u : ℝ) ^ 3) *
                ∑ t ∈ S, ∑ t' ∈ S, ∑ s ∈ S', ∑ s' ∈ S', Kbase θ t t' s s'))) := by
          rw [hmap_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro θ _
          ring
    _ ≤ (1 / (p : ℝ)) * ∑ θ : ZMod p, Real.exp (- zHExp2 (zκ2 c_R) Ap Bp u θ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum (fun θ _ => hθ_bound θ)

/-! ## Lemma 1.4: Three aspect-ratio cases on `zHExp2` -/

private lemma zHExp2_level_bound_case1 {p rA rB : ℕ} [Fact p.Prime]
    (κ : ℝ) (hκ : 0 < κ)
    (Ap : Fin rA → ZMod p) (Bp : Fin rB → ZMod p)
    (hBp : Function.Injective Bp)
    (u : ℕ) (hu : 1 ≤ u) (hrB2 : 2 ≤ rB) (hrA : 0 < rA)
    (δ : ℝ) (hδpos : 0 < δ)
    (Ω : ℝ) (hΩ : 0 ≤ Ω)
    (hhit : ∀ V : Finset (ZMod p), (0 : ZMod p) ∉ V → V.card = rB - 1 →
      (((hitSetFp V (2 / 3) (ballFp Ap δ)).erase 0).card : ℝ) / (p : ℝ) ≤
        Ω * δ / ((rA : ℝ) * ((rB : ℝ) - 1)))
    (T : ℝ) (hTdef : T = κ * (u : ℝ) * δ ^ 2 / 48) :
    let E_T : Finset (ZMod p) :=
      Finset.univ.filter fun θ : ZMod p => zHExp2 κ Ap Bp u θ ≤ T
    ((E_T.card : ℝ) / (p : ℝ) ≤
      4 * Ω * δ / ((rA : ℝ) * (rB : ℝ)) + 2 / (p : ℝ)) := by
  classical
  intro E_T
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hrAR : (0 : ℝ) < (rA : ℝ) := by exact_mod_cast hrA
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hrBR : (0 : ℝ) < (rB : ℝ) := by exact_mod_cast (by omega : 0 < rB)
  have hrB2R : (2 : ℝ) ≤ (rB : ℝ) := by exact_mod_cast hrB2
  have hrm1 : (1 : ℝ) ≤ (rB : ℝ) - 1 := by linarith
  let badB : ZMod p → Fin rB → ℝ := fun θ b =>
    ∑ a : Fin rB,
      if a ≠ b ∧ δ < distFp Ap (θ * (Bp a - Bp b)) then (1 : ℝ) else 0
  let badTotal : ZMod p → ℝ := fun θ => ∑ b : Fin rB, badB θ b
  have hbadB_eq_card : ∀ θ b,
      badB θ b = ((((Finset.univ : Finset (Fin rB)).erase b).filter
        (fun a : Fin rB => δ < distFp Ap (θ * (Bp a - Bp b)))).card : ℝ) := by
    intro θ b
    dsimp only [badB]
    rw [Finset.sum_boole (R := ℝ)]
    have hfilt : ((Finset.univ : Finset (Fin rB)).filter
          (fun a : Fin rB => a ≠ b ∧ δ < distFp Ap (θ * (Bp a - Bp b)))) =
        ((Finset.univ : Finset (Fin rB)).erase b).filter
          (fun a : Fin rB => δ < distFp Ap (θ * (Bp a - Bp b))) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      tauto
    rw [hfilt]
  have hbad_ineq : ∀ θ ∈ E_T, badTotal θ ≤ (rB : ℝ) ^ 2 / 24 := by
    intro θ hθ
    have hz_le : zHExp2 κ Ap Bp u θ ≤ T := (Finset.mem_filter.mp hθ).2
    have hpair_le : ∀ a b : Fin rB,
        (if a ≠ b ∧ δ < distFp Ap (θ * (Bp a - Bp b)) then (1 : ℝ) else 0) *
            δ ^ 2 ≤ (distFp Ap (θ * (Bp a - Bp b))) ^ 2 := by
      intro a b
      by_cases h : a ≠ b ∧ δ < distFp Ap (θ * (Bp a - Bp b))
      · rw [if_pos h, one_mul]
        have hd_nonneg : 0 ≤ distFp Ap (θ * (Bp a - Bp b)) := distFp_nonneg Ap _
        nlinarith [h.2, hd_nonneg]
      · rw [if_neg h, zero_mul]
        positivity
    have hsum_le : badTotal θ * δ ^ 2 ≤
        ∑ b : Fin rB, ∑ a : Fin rB,
          (distFp Ap (θ * (Bp a - Bp b))) ^ 2 := by
      dsimp only [badTotal, badB]
      rw [Finset.sum_mul]
      calc (∑ b : Fin rB, (∑ a : Fin rB,
            if a ≠ b ∧ δ < distFp Ap (θ * (Bp a - Bp b)) then (1 : ℝ) else 0) * δ ^ 2)
          = ∑ b : Fin rB, ∑ a : Fin rB,
              (if a ≠ b ∧ δ < distFp Ap (θ * (Bp a - Bp b)) then (1 : ℝ) else 0) *
                δ ^ 2 := by
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.sum_mul]
        _ ≤ ∑ b : Fin rB, ∑ a : Fin rB,
              (distFp Ap (θ * (Bp a - Bp b))) ^ 2 := by
            apply Finset.sum_le_sum; intro b _
            apply Finset.sum_le_sum; intro a _
            exact hpair_le a b
    have hsum_comm : (∑ b : Fin rB, ∑ a : Fin rB,
          (distFp Ap (θ * (Bp a - Bp b))) ^ 2) =
        ∑ a : Fin rB, ∑ b : Fin rB,
          (distFp Ap (θ * (Bp a - Bp b))) ^ 2 := Finset.sum_comm
    have hz_def : zHExp2 κ Ap Bp u θ =
        κ * (u : ℝ) / (2 * (rB : ℝ) ^ 2) *
          ∑ a : Fin rB, ∑ b : Fin rB,
            (distFp Ap (θ * (Bp a - Bp b))) ^ 2 := rfl
    have hfactor_pos : 0 < κ * (u : ℝ) / (2 * (rB : ℝ) ^ 2) * δ ^ 2 := by positivity
    have hT_eq : T = (κ * (u : ℝ) / (2 * (rB : ℝ) ^ 2) * δ ^ 2) *
        ((rB : ℝ) ^ 2 / 24) := by
      rw [hTdef]
      field_simp [hrBR.ne']
      ring
    have h1 : badTotal θ * (κ * (u : ℝ) / (2 * (rB : ℝ) ^ 2) * δ ^ 2) ≤
        ((rB : ℝ) ^ 2 / 24) * (κ * (u : ℝ) / (2 * (rB : ℝ) ^ 2) * δ ^ 2) := by
      calc badTotal θ * (κ * (u : ℝ) / (2 * (rB : ℝ) ^ 2) * δ ^ 2)
          = (κ * (u : ℝ) / (2 * (rB : ℝ) ^ 2)) * (badTotal θ * δ ^ 2) := by ring
        _ ≤ (κ * (u : ℝ) / (2 * (rB : ℝ) ^ 2)) *
              (∑ a : Fin rB, ∑ b : Fin rB,
                (distFp Ap (θ * (Bp a - Bp b))) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rwa [← hsum_comm]
        _ ≤ T := by
            rw [hz_def] at hz_le
            exact hz_le
        _ = ((rB : ℝ) ^ 2 / 24) * (κ * (u : ℝ) / (2 * (rB : ℝ) ^ 2) * δ ^ 2) := by
            rw [hT_eq]; ring
    exact (mul_le_mul_iff_left₀ hfactor_pos).mp h1
  have hgood_ge : ∀ θ ∈ E_T,
      (rB : ℝ) / 2 ≤ (((Finset.univ : Finset (Fin rB)).filter
        (fun b : Fin rB => badB θ b ≤ ((rB : ℝ) - 1) / 3)).card : ℝ) := by
    intro θ hθ
    let Good : Finset (Fin rB) :=
      (Finset.univ : Finset (Fin rB)).filter
        (fun b : Fin rB => badB θ b ≤ ((rB : ℝ) - 1) / 3)
    by_contra hnot
    have hcard_lt : (Good.card : ℝ) < (rB : ℝ) / 2 := lt_of_not_ge hnot
    let NG : Finset (Fin rB) := (Finset.univ : Finset (Fin rB)) \ Good
    have hGood_le : Good.card ≤ rB := by
      calc Good.card ≤ (Finset.univ : Finset (Fin rB)).card := Finset.card_le_univ _
        _ = rB := by simp
    have hNGnat : NG.card = rB - Good.card := by
      dsimp only [NG]
      rw [Finset.card_sdiff]
      simp [Finset.inter_eq_left.mpr (Finset.subset_univ _)]
    have hNGcard : (NG.card : ℝ) = (rB : ℝ) - (Good.card : ℝ) := by
      rw [hNGnat, Nat.cast_sub hGood_le]
    have hNGgt : (rB : ℝ) / 2 < (NG.card : ℝ) := by linarith
    have hgt : ∀ b ∈ NG, (((rB : ℝ) - 1) / 3) < badB θ b := by
      intro b hb
      have hbNotGood : b ∉ Good := (Finset.mem_sdiff.mp hb).2
      have hnotLE : ¬ (badB θ b ≤ ((rB : ℝ) - 1) / 3) := by
        intro hle
        apply hbNotGood
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hle⟩
      linarith
    have hex : ∃ b ∈ NG, (((rB : ℝ) - 1) / 3) < badB θ b := by
      have hNGposR : (0 : ℝ) < (NG.card : ℝ) := by linarith [hNGgt, hrBR]
      have hNGpos : 0 < NG.card := by exact_mod_cast hNGposR
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hNGpos
      exact ⟨b, hb, hgt b hb⟩
    have hsum_gt : (NG.card : ℝ) * (((rB : ℝ) - 1) / 3) <
        ∑ b ∈ NG, badB θ b := by
      have hconst : (NG.card : ℝ) * (((rB : ℝ) - 1) / 3) =
          ∑ _b ∈ NG, (((rB : ℝ) - 1) / 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      exact Finset.sum_lt_sum (fun b hb => le_of_lt (hgt b hb)) hex
    have hsum_le_total : (∑ b ∈ NG, badB θ b) ≤ badTotal θ := by
      dsimp only [badTotal]
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      intro b _ _
      dsimp only [badB]
      apply Finset.sum_nonneg; intro a _
      split_ifs <;> norm_num
    have hchain : (rB : ℝ) / 2 * (((rB : ℝ) - 1) / 3) < badTotal θ := by
      have hpos : 0 < ((rB : ℝ) - 1) / 3 := by linarith
      have h1 := mul_lt_mul_of_pos_right hNGgt hpos
      linarith [h1, hsum_gt, hsum_le_total]
    have hbad := hbad_ineq θ hθ
    have hgap : (rB : ℝ) ^ 2 / 24 < (rB : ℝ) / 2 * (((rB : ℝ) - 1) / 3) := by
      have : (rB : ℝ) / 2 * (((rB : ℝ) - 1) / 3) -
          (rB : ℝ) ^ 2 / 24 = (rB : ℝ) * (3 * (rB : ℝ) - 4) / 24 := by ring
      have hpos : 0 < (rB : ℝ) * (3 * (rB : ℝ) - 4) / 24 := by
        apply div_pos (mul_pos hrBR (by nlinarith)) (by norm_num)
      linarith
    linarith
  let hitB : Fin rB → Finset (ZMod p) := fun b =>
    hitSetFp (zDiffSet Bp b) (2 / 3) (ballFp Ap δ)
  have hcoverage : ∀ θ ∈ E_T,
      (rB : ℝ) / 2 ≤ ∑ b : Fin rB, (if θ ∈ hitB b then (1 : ℝ) else 0) := by
    intro θ hθ
    have hgg := hgood_ge θ hθ
    let Good : Finset (Fin rB) :=
      (Finset.univ : Finset (Fin rB)).filter
        (fun b : Fin rB => badB θ b ≤ ((rB : ℝ) - 1) / 3)
    have hsum_good : (∑ b : Fin rB, (if θ ∈ hitB b then (1 : ℝ) else 0)) =
        ∑ b : Fin rB, (if b ∈ Good then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl; intro b _
      have hiff : θ ∈ hitB b ↔ b ∈ Good := by
        dsimp only [hitB, Good]
        rw [Finset.mem_filter]
        have hcardnear : (((Finset.univ : Finset (Fin rB)).erase b).filter
              (fun a : Fin rB => distFp Ap (θ * (Bp a - Bp b)) ≤ δ)).card +
            (((Finset.univ : Finset (Fin rB)).erase b).filter
              (fun a : Fin rB => δ < distFp Ap (θ * (Bp a - Bp b)))).card = rB - 1 := by
          have h := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin rB)).erase b)
            (p := fun a : Fin rB => distFp Ap (θ * (Bp a - Bp b)) ≤ δ)
          rw [Finset.card_erase_of_mem (Finset.mem_univ b)] at h
          have hcard_univ : (Finset.univ : Finset (Fin rB)).card = rB := by simp
          rw [hcard_univ] at h
          have hnot : ((Finset.univ : Finset (Fin rB)).erase b).filter
              (fun a : Fin rB => ¬ distFp Ap (θ * (Bp a - Bp b)) ≤ δ) =
              ((Finset.univ : Finset (Fin rB)).erase b).filter
              (fun a : Fin rB => δ < distFp Ap (θ * (Bp a - Bp b))) := by
            apply Finset.filter_congr; intro a _; exact not_le
          rwa [hnot] at h
        have hbadR : badB θ b =
            ((((Finset.univ : Finset (Fin rB)).erase b).filter
              (fun a : Fin rB => δ < distFp Ap (θ * (Bp a - Bp b)))).card : ℝ) :=
          hbadB_eq_card θ b
        have hrm1 : ((rB - 1 : ℕ) : ℝ) = (rB : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ rB)]; norm_num
        have hcast_near : ((((Finset.univ : Finset (Fin rB)).erase b).filter
              (fun a : Fin rB => distFp Ap (θ * (Bp a - Bp b)) ≤ δ)).card : ℝ) =
            ((rB : ℝ) - 1) - badB θ b := by
          have hc := congrArg (fun k : ℕ => (k : ℝ)) hcardnear
          push_cast at hc
          rw [hrm1] at hc
          linarith [hbadR, hc]
        constructor
        · intro hhit
          have hhit' : (2 / 3) * ((zDiffSet Bp b).card : ℝ) ≤
              (((zDiffSet Bp b).filter (fun v => v * θ ∈ ballFp Ap δ)).card : ℝ) := by
            dsimp only [hitSetFp] at hhit
            exact (Finset.mem_filter.mp hhit).2
          rw [zDiffSet_card Bp hBp b, zDiffSet_filter_card Ap Bp hBp b θ δ,
            hcast_near, hrm1] at hhit'
          exact ⟨Finset.mem_univ b, by linarith⟩
        · intro hbGood
          have hbad_le : badB θ b ≤ ((rB : ℝ) - 1) / 3 := hbGood.2
          dsimp only [hitSetFp]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [zDiffSet_card Bp hBp b, zDiffSet_filter_card Ap Bp hBp b θ δ, hcast_near, ← hrm1]
          have hrb : (0 : ℝ) ≤ ((rB - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
      by_cases h : θ ∈ hitB b
      · have hb : b ∈ Good := hiff.mp h; simp [h, hb]
      · have hb : b ∉ Good := fun hb => h (hiff.mpr hb); simp [h, hb]
    rw [hsum_good]
    have hsum_good_card : (∑ b : Fin rB, (if b ∈ Good then (1 : ℝ) else 0)) = (Good.card : ℝ) := by
      rw [Finset.sum_boole (R := ℝ)]
      have hfilt : ((Finset.univ : Finset (Fin rB)).filter (fun b : Fin rB => b ∈ Good)) = Good := by
        ext b; simp
      rw [hfilt]
    rw [hsum_good_card]
    simpa only [Good] using hgg
  have hdouble : (E_T.card : ℝ) * ((rB : ℝ) / 2) ≤ ∑ b : Fin rB, ((hitB b).card : ℝ) := by
    calc (E_T.card : ℝ) * ((rB : ℝ) / 2)
        = ∑ _θ ∈ E_T, ((rB : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ θ ∈ E_T, ∑ b : Fin rB, (if θ ∈ hitB b then (1 : ℝ) else 0) :=
            Finset.sum_le_sum (fun θ hθ => hcoverage θ hθ)
      _ = ∑ b : Fin rB, ∑ θ ∈ E_T, (if θ ∈ hitB b then (1 : ℝ) else 0) := Finset.sum_comm
      _ ≤ ∑ b : Fin rB, ((hitB b).card : ℝ) := by
            apply Finset.sum_le_sum; intro b _
            rw [Finset.sum_boole (R := ℝ)]
            have hsub : E_T.filter (fun θ : ZMod p => θ ∈ hitB b) ⊆ hitB b :=
              fun x hx => (Finset.mem_filter.mp hx).2
            exact_mod_cast Finset.card_le_card hsub
  have hhit_bound : ∀ b : Fin rB, ((hitB b).card : ℝ) ≤
      Ω * δ * (p : ℝ) / ((rA : ℝ) * ((rB : ℝ) - 1)) + 1 := by
    intro b
    have h0 : (0 : ZMod p) ∈ hitB b := by
      dsimp only [hitB, hitSetFp]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hball0 : (0 : ZMod p) ∈ ballFp Ap δ := by
        simp only [ballFp, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [distFp_zero hrA]; exact hδpos.le
      have hfilter : ((zDiffSet Bp b).filter (fun v => v * (0 : ZMod p) ∈ ballFp Ap δ)) =
          zDiffSet Bp b := by
        apply Finset.filter_eq_self.mpr; intro v _; simpa using hball0
      rw [hfilter, zDiffSet_card Bp hBp b]
      have : (0 : ℝ) ≤ ((rB - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hcard_erase := Finset.card_erase_add_one h0
    have hcast := congrArg (fun k : ℕ => (k : ℝ)) hcard_erase
    push_cast at hcast
    have hbound := hhit (zDiffSet Bp b) (zDiffSet_zero_notMem Bp hBp b) (zDiffSet_card Bp hBp b)
    calc ((hitB b).card : ℝ)
        = (((hitB b).erase 0).card : ℝ) + 1 := by rw [← hcast]
      _ ≤ Ω * δ * (p : ℝ) / ((rA : ℝ) * ((rB : ℝ) - 1)) + 1 := by
          have hmul := mul_le_mul_of_nonneg_right hbound hpR.le
          have hleft : (((hitB b).erase 0).card : ℝ) / (p : ℝ) * (p : ℝ) =
              (((hitB b).erase 0).card : ℝ) := by
            dsimp only [hitB]; field_simp [hpR.ne']
          have hright : Ω * δ / ((rA : ℝ) * ((rB : ℝ) - 1)) * (p : ℝ) =
              Ω * δ * (p : ℝ) / ((rA : ℝ) * ((rB : ℝ) - 1)) := by ring
          dsimp only [hitB] at hleft
          rw [hleft, hright] at hmul
          linarith
  have hsum_hit : (∑ b : Fin rB, ((hitB b).card : ℝ)) ≤
      (rB : ℝ) * (Ω * δ * (p : ℝ) / ((rA : ℝ) * ((rB : ℝ) - 1)) + 1) := by
    calc (∑ b : Fin rB, ((hitB b).card : ℝ))
        ≤ ∑ _b : Fin rB, (Ω * δ * (p : ℝ) / ((rA : ℝ) * ((rB : ℝ) - 1)) + 1) :=
          Finset.sum_le_sum (fun b _ => hhit_bound b)
      _ = (rB : ℝ) * (Ω * δ * (p : ℝ) / ((rA : ℝ) * ((rB : ℝ) - 1)) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hmain := le_trans hdouble hsum_hit
  have hr_half_pos : (0 : ℝ) < (rB : ℝ) / 2 := by positivity
  have hres : (E_T.card : ℝ) / (p : ℝ) ≤
      ((rB : ℝ) * (Ω * δ * (p : ℝ) / ((rA : ℝ) * ((rB : ℝ) - 1)) + 1)) / (p : ℝ) / ((rB : ℝ) / 2) := by
    have h1 : (E_T.card : ℝ) / (p : ℝ) * ((rB : ℝ) / 2) ≤
        ((rB : ℝ) * (Ω * δ * (p : ℝ) / ((rA : ℝ) * ((rB : ℝ) - 1)) + 1)) / (p : ℝ) := by
      calc (E_T.card : ℝ) / (p : ℝ) * ((rB : ℝ) / 2)
          = (E_T.card : ℝ) * ((rB : ℝ) / 2) / (p : ℝ) := by ring
        _ ≤ ((rB : ℝ) * (Ω * δ * (p : ℝ) / ((rA : ℝ) * ((rB : ℝ) - 1)) + 1)) / (p : ℝ) :=
            div_le_div_of_nonneg_right hmain hpR.le
    exact (le_div_iff₀ hr_half_pos).mpr h1
  calc (E_T.card : ℝ) / (p : ℝ)
      ≤ ((rB : ℝ) * (Ω * δ * (p : ℝ) / ((rA : ℝ) * ((rB : ℝ) - 1)) + 1)) / (p : ℝ) / ((rB : ℝ) / 2) := hres
    _ = 2 * (Ω * δ / ((rA : ℝ) * ((rB : ℝ) - 1)) + 1 / (p : ℝ)) := by
        field_simp [hrBR.ne', hpR.ne']
    _ ≤ 4 * Ω * δ / ((rA : ℝ) * (rB : ℝ)) + 2 / (p : ℝ) := by
        have hden1 : (0 : ℝ) < (rA : ℝ) * ((rB : ℝ) - 1) := mul_pos hrAR (by linarith)
        have hden2 : (0 : ℝ) < (rA : ℝ) * (rB : ℝ) := mul_pos hrAR hrBR
        have h1 : 2 * (Ω * δ / ((rA : ℝ) * ((rB : ℝ) - 1))) ≤
            4 * Ω * δ / ((rA : ℝ) * (rB : ℝ)) := by
          have hleft_eq : 2 * (Ω * δ / ((rA : ℝ) * ((rB : ℝ) - 1))) =
              (2 * (Ω * δ)) / ((rA : ℝ) * ((rB : ℝ) - 1)) := by field_simp [hden1.ne']
          rw [hleft_eq, div_le_div_iff₀ hden1 hden2]
          have hcoef_nonneg : 0 ≤ Ω * δ * (rA : ℝ) := mul_nonneg (mul_nonneg hΩ hδpos.le) hrAR.le
          have hrle : 2 * (rB : ℝ) ≤ 4 * ((rB : ℝ) - 1) := by linarith [hrB2R]
          nlinarith [mul_le_mul_of_nonneg_left hrle hcoef_nonneg]
        have h2 : 2 * (Ω * δ / ((rA : ℝ) * ((rB : ℝ) - 1)) + 1 / (p : ℝ)) =
            2 * (Ω * δ / ((rA : ℝ) * ((rB : ℝ) - 1))) + 2 / (p : ℝ) := by ring
        linarith [h1, h2]

private lemma zHExp2_sum_bound_case1 {p n rA rB : ℕ} [Fact p.Prime]
    (κ : ℝ) (hκ : 0 < κ)
    (Ap : Fin rA → ZMod p) (Bp : Fin rB → ZMod p)
    (hBp : Function.Injective Bp)
    (u : ℕ) (hu : 2 ≤ u) (hrB2 : 2 ≤ rB) (hrAB : rB ≤ rA) (hrAn : rA ≤ n) (hun : u ≤ n) (hn3 : 3 ≤ n)
    (δ : ℝ) (hδpos : 0 < δ) (hδle1 : δ ≤ 1)
    (Ω : ℝ) (hΩ : 0 ≤ Ω)
    (hhit : ∀ V : Finset (ZMod p), (0 : ZMod p) ∉ V → V.card = rB - 1 →
      (((hitSetFp V (2 / 3) (ballFp Ap δ)).erase 0).card : ℝ) / (p : ℝ) ≤
        Ω * δ / ((rA : ℝ) * ((rB : ℝ) - 1)))
    (hTail : Real.exp (-((κ * (u : ℝ) * δ ^ 2 / 48) - 1)) ≤ 1 / (n : ℝ) ^ 3)
    (hLevelLt : 4 * Ω * δ / ((rA : ℝ) * (rB : ℝ)) + 2 / (p : ℝ) < 1) :
    (1 / (p : ℝ)) * ∑ θ : ZMod p, Real.exp (- zHExp2 κ Ap Bp u θ) ≤
      (32 * Ω / Real.sqrt (κ / 48) + 1) /
          ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) +
        (κ * (n : ℝ) / 48 + 16) / (p : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hrA : 0 < rA := by omega
  have hrAR : (0 : ℝ) < (rA : ℝ) := by exact_mod_cast hrA
  have hrBR : (0 : ℝ) < (rB : ℝ) := by exact_mod_cast (by omega : 0 < rB)
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let T : ℝ := κ * (u : ℝ) * δ ^ 2 / 48
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hTge1 : 1 ≤ T := by
    have hRHS_lt_one : (1 : ℝ) / (n : ℝ) ^ 3 < 1 := by
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      have hn3' : (1 : ℝ) < (n : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn2R 3
        norm_num at h; linarith
      rw [div_lt_one (pow_pos hnR 3)]; exact hn3'
    by_contra hlt
    have hTle : T ≤ 1 := le_of_not_ge hlt
    have hexp_ge_one : 1 ≤ Real.exp (-(T - 1)) := Real.one_le_exp (by linarith)
    linarith [hTail]
  let E_T : Finset (ZMod p) := Finset.univ.filter fun θ : ZMod p => zHExp2 κ Ap Bp u θ ≤ T
  have hE_level : ((E_T.card : ℝ) / (p : ℝ)) ≤
      4 * Ω * δ / ((rA : ℝ) * (rB : ℝ)) + 2 / (p : ℝ) :=
    zHExp2_level_bound_case1 κ hκ Ap Bp hBp u (by omega) hrB2 hrA δ hδpos Ω hΩ hhit T rfl
  let L : ℝ := 4 * Ω * δ / ((rA : ℝ) * (rB : ℝ)) + 2 / (p : ℝ)
  have hshell := zlog_cd_shell_bound hp (Ψ := fun θ : ZMod p => zHExp2 κ Ap Bp u θ)
    (fun θ => zHExp2_nonneg κ hκ.le Ap Bp u θ)
    (zHExp2_zero κ Ap Bp u hrA)
    (fun ξ η => sqrt_zHExp2_subadd κ hκ.le Ap Bp u ξ η)
    T hTpos L hLevelLt (by simpa only [L, E_T, T] using hE_level)
  have hdelta_sq_le : δ ^ 2 ≤ 1 := by nlinarith [hδpos, hδle1]
  have hT_le_n : T ≤ κ * (n : ℝ) / 48 := by
    have hunR : (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast hun
    dsimp only [T]
    have h1 : κ * (u : ℝ) * δ ^ 2 / 48 ≤ κ * (u : ℝ) / 48 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hdelta_sq_le (mul_nonneg hκ.le huR.le)
    have h2 : κ * (u : ℝ) / 48 ≤ κ * (n : ℝ) / 48 := by
      apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hunR hκ.le) (by norm_num)
    linarith
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hinv_sqrt_le : (1 : ℝ) / Real.sqrt T ≤ 1 := by
    rw [div_le_one hsqrtT_pos]; exact Real.one_le_sqrt.mpr hTge1
  have hsqrtT_eq : Real.sqrt T = Real.sqrt (κ / 48) * Real.sqrt (u : ℝ) * δ := by
    have hTarg : T = (κ / 48) * (u : ℝ) * δ ^ 2 := by dsimp only [T]; ring
    rw [hTarg, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hδpos.le]
  have hcoef_eq : 32 * Ω * δ / ((rA : ℝ) * (rB : ℝ) * Real.sqrt T) =
      (32 * Ω / Real.sqrt (κ / 48)) / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) := by
    rw [hsqrtT_eq]
    have hs1 : Real.sqrt (κ / 48) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2 : Real.sqrt (u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr huR).ne'
    field_simp [hδpos.ne', hrAR.ne', hrBR.ne', hs1, hs2]
  have hterm1 : 8 * L / Real.sqrt T ≤
      32 * Ω * δ / ((rA : ℝ) * (rB : ℝ) * Real.sqrt T) + 16 / (p : ℝ) := by
    have heq : 8 * L / Real.sqrt T =
        32 * Ω * δ / ((rA : ℝ) * (rB : ℝ) * Real.sqrt T) + 16 / ((p : ℝ) * Real.sqrt T) := by
      dsimp only [L]; field_simp [hsqrtT_pos.ne', hpR.ne']; ring
    rw [heq]
    have hright : 16 / ((p : ℝ) * Real.sqrt T) ≤ 16 / (p : ℝ) := by
      have hinv := mul_le_mul_of_nonneg_left hinv_sqrt_le (by positivity : (0 : ℝ) ≤ 16 / (p : ℝ))
      have heq2 : 16 / ((p : ℝ) * Real.sqrt T) = (16 / (p : ℝ)) * (1 / Real.sqrt T) := by ring
      rw [heq2]; simpa using hinv
    linarith
  have htail_bound : Real.exp (-(T - 1)) ≤
      1 / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) := by
    have hden_le : (rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ) ≤ (n : ℝ) ^ 3 := by
      have hrAR_le : (rA : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrAn
      have hrBR_le : (rB : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hrAB hrAn)
      have huR_le : (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast hun
      have hsqrt_le : Real.sqrt (u : ℝ) ≤ (n : ℝ) := by
        have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h1 : (u : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [huR_le, hn1R]
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq hnR.le] at h2
      have h12 : (rA : ℝ) * (rB : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
        mul_le_mul hrAR_le hrBR_le hrBR.le hnR.le
      calc (rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)
          ≤ ((n : ℝ) * (n : ℝ)) * (n : ℝ) :=
            mul_le_mul h12 hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        _ = (n : ℝ) ^ 3 := by ring
    have hden_pos : 0 < (rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ) :=
      mul_pos (mul_pos hrAR hrBR) (Real.sqrt_pos.mpr huR)
    exact le_trans hTail (one_div_le_one_div_of_le hden_pos hden_le)
  have hpterm_le : T / (p : ℝ) + 16 / (p : ℝ) ≤ (κ * (n : ℝ) / 48 + 16) / (p : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hpR.le
  have hcombine : (32 * Ω / Real.sqrt (κ / 48)) / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) +
      1 / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) =
      (32 * Ω / Real.sqrt (κ / 48) + 1) / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) := by ring
  linarith [hshell, hterm1, hcoef_eq, htail_bound, hpterm_le, hcombine]

private lemma zHExp2_sum_bound_case2 {p n rA rB : ℕ} [Fact p.Prime]
    (κ : ℝ) (hκ : 0 < κ)
    (Ap : Fin rA → ZMod p) (Bp : Fin rB → ZMod p)
    (hAp : Function.Injective Ap) (hBp : Function.Injective Bp)
    (u : ℕ) (hu : 2 ≤ u) (hrB2 : 2 ≤ rB) (hrAB : rB ≤ rA) (hrAn : rA ≤ n) (hun : u ≤ n) (hn3 : 3 ≤ n)
    (L0 : ℝ) (hrBL0 : (rB : ℝ) ≤ L0)
    (hTail : Real.exp (-((κ * (u : ℝ) / (8 * (rB : ℝ) ^ 2)) - 1)) ≤ 1 / (n : ℝ) ^ 3)
    (hLevelLt : 8 / (7 * (rA : ℝ)) < 1) :
    (1 / (p : ℝ)) * ∑ θ : ZMod p, Real.exp (- zHExp2 κ Ap Bp u θ) ≤
      (64 / (7 * Real.sqrt (κ / 8)) * L0 ^ 2 + 1) /
          ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) +
        (κ * (n : ℝ) / 32 + 16) / (p : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hrA : 0 < rA := by omega
  have hrAR : (0 : ℝ) < (rA : ℝ) := by exact_mod_cast hrA
  have hrBR : (0 : ℝ) < (rB : ℝ) := by exact_mod_cast (by omega : 0 < rB)
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let b0 : Fin rB := ⟨0, by omega⟩
  let b1 : Fin rB := ⟨1, by omega⟩
  have hb01 : b0 ≠ b1 := fun h => by have := congrArg Fin.val h; simp [b0, b1] at this
  let v0 : ZMod p := Bp b0 - Bp b1
  have hv0 : v0 ≠ 0 := fun h => hb01 (hBp (sub_eq_zero.mp h))
  let δ : ℝ := 1 / (2 * Real.sqrt 2)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδ2 : δ ^ 2 = 1 / 8 := by
    dsimp [δ]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  let T : ℝ := κ * (u : ℝ) / (8 * (rB : ℝ) ^ 2)
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hTge1 : 1 ≤ T := by
    have hRHS_lt_one : (1 : ℝ) / (n : ℝ) ^ 3 < 1 := by
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      have hn3' : (1 : ℝ) < (n : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn2R 3
        norm_num at h; linarith
      rw [div_lt_one (pow_pos hnR 3)]; exact hn3'
    by_contra hlt
    have hTle : T ≤ 1 := le_of_not_ge hlt
    have hexp_ge_one : 1 ≤ Real.exp (-(T - 1)) := Real.one_le_exp (by linarith)
    linarith [hTail]
  let E_T : Finset (ZMod p) := Finset.univ.filter fun θ : ZMod p => zHExp2 κ Ap Bp u θ ≤ T
  have hH_ge : ∀ θ : ZMod p,
      (κ * (u : ℝ) / (rB : ℝ) ^ 2) * (distFp Ap (θ * v0)) ^ 2 ≤ zHExp2 κ Ap Bp u θ := by
    intro θ
    let f : Fin rB → Fin rB → ℝ := fun a b => (distFp Ap (θ * (Bp a - Bp b))) ^ 2
    have hf_nn : ∀ a b, 0 ≤ f a b := fun a b => sq_nonneg _
    have hrow0 : f b0 b1 ≤ ∑ b : Fin rB, f b0 b :=
      Finset.single_le_sum (fun b _ => hf_nn b0 b) (Finset.mem_univ b1)
    have hrow1 : f b1 b0 ≤ ∑ b : Fin rB, f b1 b :=
      Finset.single_le_sum (fun b _ => hf_nn b1 b) (Finset.mem_univ b0)
    have hf_symm : f b1 b0 = f b0 b1 := by
      dsimp only [f]
      rw [show θ * (Bp b1 - Bp b0) = -(θ * (Bp b0 - Bp b1)) by ring, distFp_neg]
    have hrows_le : (∑ b : Fin rB, f b0 b) + (∑ b : Fin rB, f b1 b) ≤
        ∑ a : Fin rB, ∑ b : Fin rB, f a b := by
      rw [← Finset.sum_pair (f := fun a => ∑ b : Fin rB, f a b) hb01]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro a _ _; exact Finset.sum_nonneg (fun b _ => hf_nn a b)
    have htwo : 2 * f b0 b1 ≤ ∑ a : Fin rB, ∑ b : Fin rB, f a b := by
      have : f b0 b1 + f b1 b0 = 2 * f b0 b1 := by rw [hf_symm]; ring
      linarith [hrow0, hrow1, hrows_le]
    have hmul := mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ κ * (u : ℝ) / (2 * (rB : ℝ) ^ 2))
    have hleft_eq : (κ * (u : ℝ) / (2 * (rB : ℝ) ^ 2)) * (2 * f b0 b1) =
        (κ * (u : ℝ) / (rB : ℝ) ^ 2) * (distFp Ap (θ * v0)) ^ 2 := by
      dsimp only [f, v0]; ring
    rw [hleft_eq] at hmul
    exact hmul
  have hE_level : ((E_T.card : ℝ) / (p : ℝ)) ≤ 8 / (7 * (rA : ℝ)) := by
    have hfactor_pos : 0 < κ * (u : ℝ) / (rB : ℝ) ^ 2 := by positivity
    have hT_eq : T = (κ * (u : ℝ) / (rB : ℝ) ^ 2) * δ ^ 2 := by
      dsimp only [T]; rw [hδ2]; ring
    have hsubset : E_T ⊆ Finset.univ.filter fun θ : ZMod p => θ * v0 ∈ ballFp Ap δ := by
      intro θ hθ
      have h1 := le_trans (hH_ge θ) (Finset.mem_filter.mp hθ).2
      rw [hT_eq] at h1
      have hd2 : (distFp Ap (θ * v0)) ^ 2 ≤ δ ^ 2 := (mul_le_mul_iff_right₀ hfactor_pos).mp h1
      have hd : distFp Ap (θ * v0) ≤ δ := by nlinarith [hd2, distFp_nonneg Ap (θ * v0), hδpos]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
    have hcard_le : ((E_T.card : ℝ) / (p : ℝ)) ≤
        (((Finset.univ.filter fun θ : ZMod p => θ * v0 ∈ ballFp Ap δ).card : ℝ) / (p : ℝ)) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsubset)) hpR.le
    refine le_trans hcard_le ?_
    rw [preimage_mul_ballFp_card_eq Ap v0 hv0 δ]
    exact ballFp_card_le_eighth Ap hAp hrA
  let k_lvl : ℝ := 8 / (7 * (rA : ℝ))
  have hshell := zlog_cd_shell_bound hp (Ψ := fun θ : ZMod p => zHExp2 κ Ap Bp u θ)
    (fun θ => zHExp2_nonneg κ hκ.le Ap Bp u θ)
    (zHExp2_zero κ Ap Bp u hrA)
    (fun ξ η => sqrt_zHExp2_subadd κ hκ.le Ap Bp u ξ η)
    T hTpos k_lvl hLevelLt (by simpa only [k_lvl, E_T, T] using hE_level)
  have hsqrtT_eq : Real.sqrt T = Real.sqrt (κ / 8) * Real.sqrt (u : ℝ) / (rB : ℝ) := by
    have hTarg : T = (κ / 8) * (u : ℝ) / (rB : ℝ) ^ 2 := by dsimp only [T]; ring
    rw [hTarg, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hrBR.le]
  have hterm_eq : 8 * k_lvl / Real.sqrt T =
      (64 / (7 * Real.sqrt (κ / 8)) * (rB : ℝ) ^ 2) / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) := by
    dsimp only [k_lvl]
    rw [hsqrtT_eq]
    have hs1 : Real.sqrt (κ / 8) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2 : Real.sqrt (u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr huR).ne'
    field_simp [hrAR.ne', hrBR.ne', hs1, hs2]
    ring
  have hterm_le : 8 * k_lvl / Real.sqrt T ≤
      (64 / (7 * Real.sqrt (κ / 8)) * L0 ^ 2) / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) := by
    rw [hterm_eq]
    have hL0nn : 0 ≤ L0 := le_trans hrBR.le hrBL0
    have hr2_le : (rB : ℝ) ^ 2 ≤ L0 ^ 2 := pow_le_pow_left₀ hrBR.le hrBL0 2
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hr2_le (by positivity)
  have hT_le_n : T ≤ κ * (n : ℝ) / 32 := by
    have hunR : (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast hun
    have hrB2R : (2 : ℝ) ≤ (rB : ℝ) := by exact_mod_cast hrB2
    have hrB2_ge4 : (4 : ℝ) ≤ (rB : ℝ) ^ 2 := by nlinarith [hrB2R]
    dsimp only [T]
    have h1 : κ * (u : ℝ) / (8 * (rB : ℝ) ^ 2) ≤ κ * (u : ℝ) / (8 * 4) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have h2 : κ * (u : ℝ) / 32 ≤ κ * (n : ℝ) / 32 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hunR hκ.le) (by norm_num)
    linarith
  have hTp_le : T / (p : ℝ) ≤ (κ * (n : ℝ) / 32 + 16) / (p : ℝ) := by
    apply div_le_div_of_nonneg_right (by linarith) hpR.le
  have htail_bound : Real.exp (-(T - 1)) ≤
      1 / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) := by
    have hden_le : (rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ) ≤ (n : ℝ) ^ 3 := by
      have hrAR_le : (rA : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrAn
      have hrBR_le : (rB : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hrAB hrAn)
      have huR_le : (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast hun
      have hsqrt_le : Real.sqrt (u : ℝ) ≤ (n : ℝ) := by
        have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h1 : (u : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [huR_le, hn1R]
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq hnR.le] at h2
      have h12 : (rA : ℝ) * (rB : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
        mul_le_mul hrAR_le hrBR_le hrBR.le hnR.le
      calc (rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)
          ≤ ((n : ℝ) * (n : ℝ)) * (n : ℝ) :=
            mul_le_mul h12 hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        _ = (n : ℝ) ^ 3 := by ring
    have hden_pos : 0 < (rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ) :=
      mul_pos (mul_pos hrAR hrBR) (Real.sqrt_pos.mpr huR)
    exact le_trans hTail (one_div_le_one_div_of_le hden_pos hden_le)
  have hcombine : (64 / (7 * Real.sqrt (κ / 8)) * L0 ^ 2) / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) +
      1 / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) =
      (64 / (7 * Real.sqrt (κ / 8)) * L0 ^ 2 + 1) / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) := by ring
  linarith [hshell, hterm_le, hTp_le, htail_bound, hcombine]

private lemma zlog_sin_pi_div_ge_two_min (p k : ℕ) [NeZero p] (hk : k < p) :
    2 * ((min k (p - k) : ℕ) : ℝ) / (p : ℝ) ≤
      |Real.sin (Real.pi * ((k : ℝ) / (p : ℝ)))| := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hsin := zlog_sin_pi_ge_two_dist ((k : ℝ) / (p : ℝ))
  have hdist : ((min k (p - k) : ℕ) : ℝ) / (p : ℝ) ≤ distToInt ((k : ℝ) / (p : ℝ)) := by
    let t : ℝ := (k : ℝ) / (p : ℝ)
    let m : ℤ := round t
    have hm_abs : |t - (m : ℝ)| ≤ 1 / 2 := distToInt_le_half t
    have h0 : 0 ≤ t := by positivity
    have h1 : t < 1 := by
      rw [div_lt_one hpR]; exact_mod_cast hk
    have hm_cases : m = 0 ∨ m = 1 := by
      have hm_gt : -1 < (m : ℝ) := by linarith [abs_le.mp hm_abs]
      have hm_lt : (m : ℝ) < 2 := by linarith [abs_le.mp hm_abs]
      have hm_gt' : (-1 : ℤ) < m := by exact_mod_cast hm_gt
      have hm_lt' : m < (2 : ℤ) := by exact_mod_cast hm_lt
      omega
    rcases hm_cases with hm0 | hm1
    · have hd : distToInt t = t := by
        change |t - ((round t : ℤ) : ℝ)| = t
        rw [show round t = m from rfl, hm0, Int.cast_zero, sub_zero, abs_of_nonneg h0]
      rw [hd]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left k (p - k))) hpR.le
    · have hd : distToInt t = 1 - t := by
        change |t - ((round t : ℤ) : ℝ)| = 1 - t
        rw [show round t = m from rfl, hm1, Int.cast_one, abs_of_nonpos (by linarith)]
        ring
      have hsub_eq : 1 - t = ((p - k : ℕ) : ℝ) / (p : ℝ) := by
        dsimp only [t]
        rw [Nat.cast_sub (le_of_lt hk)]
        field_simp [hpR.ne']
      rw [hd, hsub_eq]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right k (p - k))) hpR.le
  have h2dist := mul_le_mul_of_nonneg_left hdist (by norm_num : (0 : ℝ) ≤ 2)
  have h2eq : 2 * (((min k (p - k) : ℕ) : ℝ) / (p : ℝ)) =
      2 * ((min k (p - k) : ℕ) : ℝ) / (p : ℝ) := by ring
  linarith [hsin, h2dist, h2eq]

private lemma zlog_bin_gauss_sum_le (p : ℕ) (hp : 0 < p) (β : ℝ) (hβ : 0 < β) :
    (1 / (p : ℝ)) *
      ∑ m ∈ Finset.Icc 1 (p / 2), Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2) ≤
      2 / Real.sqrt β + 1 / (p : ℝ) := by
  classical
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hsqrtβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  let w : ℝ := (p : ℝ) / Real.sqrt β
  have hwpos : 0 < w := div_pos hpR hsqrtβ
  let M : ℕ := Nat.floor (((p / 2 : ℕ) : ℝ) / w)
  let I : Finset ℕ := Finset.Icc 1 (p / 2)
  let bin : ℕ → Finset ℕ := fun r => I.filter fun m => Nat.floor ((m : ℝ) / w) = r
  have hmaps : ∀ m ∈ I, Nat.floor ((m : ℝ) / w) ∈ Finset.range (M + 1) := by
    intro m hm
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ hwpos.le
    exact_mod_cast (Finset.mem_Icc.mp hm).2
  have hpart : (∑ m ∈ I, Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2)) =
      ∑ r ∈ Finset.range (M + 1), ∑ m ∈ bin r, Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2) :=
    (Finset.sum_fiberwise_of_maps_to (s := I) (t := Finset.range (M + 1))
      (g := fun m => Nat.floor ((m : ℝ) / w)) hmaps
      (fun m => Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2))).symm
  have hbin0 : (∑ m ∈ bin 0, Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2)) ≤ w := by
    have hcard : ((bin 0).card : ℝ) ≤ w := by
      by_cases hne : (bin 0).Nonempty
      · let mmax := (bin 0).max' hne
        have hmmax_mem : mmax ∈ bin 0 := Finset.max'_mem _ hne
        have hfl : Nat.floor ((mmax : ℝ) / w) = 0 := (Finset.mem_filter.mp hmmax_mem).2
        have hlt1 : (mmax : ℝ) / w < 1 := by
          by_contra hge
          have hge1 : ((1 : ℕ) : ℝ) ≤ (mmax : ℝ) / w := by
            push_cast
            exact not_lt.mp hge
          have h1 : 1 ≤ Nat.floor ((mmax : ℝ) / w) := Nat.le_floor hge1
          omega
        have hmmax_lt : (mmax : ℝ) < w := (div_lt_one hwpos).mp hlt1
        have hsub : bin 0 ⊆ Finset.Icc 1 mmax := by
          intro m hm
          exact Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, Finset.le_max' _ _ hm⟩
        have hcard_le : (bin 0).card ≤ mmax := by
          calc (bin 0).card ≤ (Finset.Icc 1 mmax).card := Finset.card_le_card hsub
            _ = mmax := by rw [Nat.card_Icc]; omega
        exact le_trans (Nat.cast_le.mpr hcard_le) hmmax_lt.le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        exact hwpos.le
    calc (∑ m ∈ bin 0, Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2))
        ≤ ∑ _m ∈ bin 0, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro m _
          exact Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (sq_nonneg _))
      _ = ((bin 0).card : ℝ) := by simp
      _ ≤ w := hcard
  have hbin_pos : ∀ r : ℕ, 1 ≤ r →
      (∑ m ∈ bin r, Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2)) ≤
        (w + 1) * (1 / 2 : ℝ) ^ r := by
    intro r _hr
    have hcard : ((bin r).card : ℝ) ≤ w + 1 := by
      by_cases hne : (bin r).Nonempty
      · let mmin := (bin r).min' hne
        let mmax := (bin r).max' hne
        have hmmin_mem : mmin ∈ bin r := Finset.min'_mem _ hne
        have hmmax_mem : mmax ∈ bin r := Finset.max'_mem _ hne
        have hmmin_fl : Nat.floor ((mmin : ℝ) / w) = r := (Finset.mem_filter.mp hmmin_mem).2
        have hmmax_fl : Nat.floor ((mmax : ℝ) / w) = r := (Finset.mem_filter.mp hmmax_mem).2
        have hmmin_ge : (r : ℝ) * w ≤ (mmin : ℝ) := by
          have h1 : (r : ℝ) ≤ (mmin : ℝ) / w := by
            rw [← hmmin_fl]; exact Nat.floor_le (by positivity)
          exact (le_div_iff₀ hwpos).mp h1
        have hmmax_lt : (mmax : ℝ) < ((r : ℝ) + 1) * w := by
          have h1 : (mmax : ℝ) / w < (r : ℝ) + 1 := by
            rw [← hmmax_fl]; exact Nat.lt_floor_add_one _
          exact (div_lt_iff₀ hwpos).mp h1
        have hsub : bin r ⊆ Finset.Icc mmin mmax := by
          intro m hm
          exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hm, Finset.le_max' _ _ hm⟩
        have hmle : mmin ≤ mmax := Finset.min'_le _ _ hmmax_mem
        have hcard_le : (bin r).card ≤ mmax - mmin + 1 := by
          calc (bin r).card ≤ (Finset.Icc mmin mmax).card := Finset.card_le_card hsub
            _ = mmax + 1 - mmin := Nat.card_Icc mmin mmax
            _ = mmax - mmin + 1 := by omega
        have hcardR : ((bin r).card : ℝ) ≤ (mmax : ℝ) - (mmin : ℝ) + 1 := by
          have h1 : ((bin r).card : ℝ) ≤ ((mmax - mmin + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
          have h2 : ((mmax - mmin + 1 : ℕ) : ℝ) = (mmax : ℝ) - (mmin : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_sub hmle, Nat.cast_one]
          linarith
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        positivity
    have hterm : ∀ m ∈ bin r, Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2) ≤ (1 / 2 : ℝ) ^ r := by
      intro m hm
      have hfl : Nat.floor ((m : ℝ) / w) = r := (Finset.mem_filter.mp hm).2
      have hm_ge : (r : ℝ) ≤ (m : ℝ) / w := by rw [← hfl]; exact Nat.floor_le (by positivity)
      have hm_sq : (r : ℝ) ^ 2 ≤ β * ((m : ℝ) / (p : ℝ)) ^ 2 := by
        have heq : β * ((m : ℝ) / (p : ℝ)) ^ 2 = ((m : ℝ) / w) ^ 2 := by
          dsimp only [w]
          field_simp [hpR.ne', hsqrtβ.ne']
          rw [Real.sq_sqrt hβ.le]
          ring
        rw [heq]
        exact pow_le_pow_left₀ (Nat.cast_nonneg r) hm_ge 2
      have hr_le_sq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
        have : r ≤ r * r := Nat.le_mul_self r
        have h : (r : ℝ) ≤ ((r * r : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h
        nlinarith [h]
      have hexp1 : Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2) ≤ Real.exp (-(r : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp2 : Real.exp (-(r : ℝ)) = (Real.exp (-1)) ^ r := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp3 : (Real.exp (-1)) ^ r ≤ (1 / 2 : ℝ) ^ r :=
        pow_le_pow_left₀ (Real.exp_pos _).le zlog_exp_neg_one_le_half r
      linarith [hexp1, hexp2, hexp3]
    calc (∑ m ∈ bin r, Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2))
        ≤ ∑ _m ∈ bin r, (1 / 2 : ℝ) ^ r := Finset.sum_le_sum hterm
      _ = ((bin r).card : ℝ) * (1 / 2 : ℝ) ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (w + 1) * (1 / 2 : ℝ) ^ r := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hgeom_half : ∑ r ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ r ≤ 1 := by
    have hid : ∀ N : ℕ, (1 / 2 : ℝ) * ∑ r ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ r =
        1 - (1 / 2 : ℝ) ^ (N + 1) := by
      intro N
      induction N with
      | zero => simp; norm_num
      | succ N ih =>
          rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
          ring
    have hsub_le : ∑ r ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ r ≤
        (∑ r ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ r) - 1 := by
      have hIcc : Finset.Icc 1 M ⊆ (Finset.range (M + 1)).erase 0 := by
        intro r hr
        rw [Finset.mem_erase, Finset.mem_range]
        have := Finset.mem_Icc.mp hr
        omega
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => (1 / 2 : ℝ) ^ r)
        hIcc (fun r _ _ => by positivity)
      have h2 := Finset.add_sum_erase (Finset.range (M + 1)) (fun r => (1 / 2 : ℝ) ^ r)
        (Finset.mem_range.mpr (Nat.succ_pos M))
      simp only [pow_zero] at h2
      linarith
    have htot := hid M
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
    linarith
  have hsum_all : (∑ m ∈ I, Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2)) ≤ 2 * w + 1 := by
    rw [hpart, Finset.sum_range_succ']
    have hsplit_Icc : (∑ r ∈ Finset.range M,
          ∑ m ∈ bin (r + 1), Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2)) =
        ∑ r ∈ Finset.Icc 1 M,
          ∑ m ∈ bin r, Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2) := by
      symm
      apply Finset.sum_bij (fun r _ => r - 1)
      · intro r hr; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hr; omega
      · intro r1 hr1 r2 hr2 h
        have h1 := (Finset.mem_Icc.mp hr1).1
        have h2 := (Finset.mem_Icc.mp hr2).1
        omega
      · intro r hr; refine ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩, by omega⟩
      · intro r hr
        have h1 := (Finset.mem_Icc.mp hr).1
        rw [Nat.sub_add_cancel h1]
    rw [hsplit_Icc]
    have htail_bins : (∑ r ∈ Finset.Icc 1 M,
          ∑ m ∈ bin r, Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2)) ≤ w + 1 := by
      calc ∑ r ∈ Finset.Icc 1 M, ∑ m ∈ bin r, Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2)
          ≤ ∑ r ∈ Finset.Icc 1 M, (w + 1) * (1 / 2 : ℝ) ^ r :=
            Finset.sum_le_sum (fun r hr => hbin_pos r (Finset.mem_Icc.mp hr).1)
        _ = (w + 1) * ∑ r ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ r := by rw [← Finset.mul_sum]
        _ ≤ (w + 1) * 1 := mul_le_mul_of_nonneg_left hgeom_half (by positivity)
        _ = w + 1 := mul_one _
    linarith [hbin0, htail_bins]
  calc (1 / (p : ℝ)) * ∑ m ∈ Finset.Icc 1 (p / 2), Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2)
      ≤ (1 / (p : ℝ)) * (2 * w + 1) := mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ = 2 / Real.sqrt β + 1 / (p : ℝ) := by
        dsimp only [w]
        field_simp [hpR.ne', hsqrtβ.ne']

private lemma zHExp2_sum_bound_case3 {p rA rB : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (κ : ℝ) (hκ : 0 < κ)
    (Ap : Fin rA → ZMod p) (Bp : Fin rB → ZMod p)
    (hAp : Function.Injective Ap) (hBp : Function.Injective Bp)
    (u : ℕ) (hu : 1 ≤ u) (hrB2 : 2 ≤ rB) (hrA2 : 2 ≤ rA)
    (N1 : ℝ) (hrAN1 : (rA : ℝ) ≤ N1) (hrBN1 : (rB : ℝ) ≤ N1) :
    (1 / (p : ℝ)) * ∑ θ : ZMod p, Real.exp (- zHExp2 κ Ap Bp u θ) ≤
      (N1 ^ 4 / Real.sqrt κ) / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) +
        3 / (p : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpPos : 0 < p := hp.pos
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPos
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hrAR : (0 : ℝ) < (rA : ℝ) := by exact_mod_cast (by omega : 0 < rA)
  have hrBR : (0 : ℝ) < (rB : ℝ) := by exact_mod_cast (by omega : 0 < rB)
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  let a0 : Fin rA := ⟨0, by omega⟩
  let a1 : Fin rA := ⟨1, by omega⟩
  let b0 : Fin rB := ⟨0, by omega⟩
  let b1 : Fin rB := ⟨1, by omega⟩
  have ha01 : a0 ≠ a1 := fun h => by have := congrArg Fin.val h; simp [a0, a1] at this
  have hb01 : b0 ≠ b1 := fun h => by have := congrArg Fin.val h; simp [b0, b1] at this
  let δ0 : ZMod p := (Ap a0 - Ap a1) * (Bp b0 - Bp b1)
  have hδ0 : δ0 ≠ 0 := by
    apply mul_ne_zero
    · exact sub_ne_zero.mpr (fun h => ha01 (hAp h))
    · exact sub_ne_zero.mpr (fun h => hb01 (hBp h))
  let α : ℝ := 4 * κ * (u : ℝ) / ((rA : ℝ) ^ 2 * (rB : ℝ) ^ 2)
  have hα : 0 < α := by dsimp [α]; positivity
  have hH_ge : ∀ θ : ZMod p,
      α * (Real.sin (Real.pi * (((θ * δ0).val : ℝ) / (p : ℝ)))) ^ 2 ≤
        zHExp2 κ Ap Bp u θ := by
    intro θ
    rw [zHExp2_eq_sin_sum κ Ap Bp (by omega) (by omega) u θ]
    let f : Fin rA → Fin rA → Fin rB → Fin rB → ℝ := fun a a' b b' =>
      (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
        (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
        (((Bp b).val : ℝ) - ((Bp b').val : ℝ))))) ^ 2
    have hf_nn : ∀ a a' b b', 0 ≤ f a a' b b' := fun _ _ _ _ => sq_nonneg _
    have hf_symmA : ∀ a a' b b', f a' a b b' = f a a' b b' := by
      intro a a' b b'; dsimp only [f]
      rw [show Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Ap a').val : ℝ) - ((Ap a).val : ℝ)) *
            (((Bp b).val : ℝ) - ((Bp b').val : ℝ))) =
          -(Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
            (((Bp b).val : ℝ) - ((Bp b').val : ℝ)))) by ring, Real.sin_neg]
      ring
    have hf_symmB : ∀ a a' b b', f a a' b' b = f a a' b b' := by
      intro a a' b b'; dsimp only [f]
      rw [show Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
            (((Bp b').val : ℝ) - ((Bp b).val : ℝ))) =
          -(Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Ap a).val : ℝ) - ((Ap a').val : ℝ)) *
            (((Bp b).val : ℝ) - ((Bp b').val : ℝ)))) by ring, Real.sin_neg]
      ring
    have hinnerB : ∀ a a' : Fin rA,
        f a a' b0 b1 + f a a' b1 b0 ≤ ∑ b : Fin rB, ∑ b' : Fin rB, f a a' b b' := by
      intro a a'
      have h0 : f a a' b0 b1 ≤ ∑ b' : Fin rB, f a a' b0 b' :=
        Finset.single_le_sum (fun b' _ => hf_nn a a' b0 b') (Finset.mem_univ b1)
      have h1 : f a a' b1 b0 ≤ ∑ b' : Fin rB, f a a' b1 b' :=
        Finset.single_le_sum (fun b' _ => hf_nn a a' b1 b') (Finset.mem_univ b0)
      have hsum : (∑ b' : Fin rB, f a a' b0 b') + (∑ b' : Fin rB, f a a' b1 b') ≤
          ∑ b : Fin rB, ∑ b' : Fin rB, f a a' b b' := by
        rw [← Finset.sum_pair (f := fun b => ∑ b' : Fin rB, f a a' b b') hb01]
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro b _ _; exact Finset.sum_nonneg (fun b' _ => hf_nn a a' b b')
      linarith
    have hfour : 4 * f a0 a1 b0 b1 ≤
        ∑ a : Fin rA, ∑ a' : Fin rA, ∑ b : Fin rB, ∑ b' : Fin rB, f a a' b b' := by
      let g : Fin rA → Fin rA → ℝ := fun a a' => ∑ b : Fin rB, ∑ b' : Fin rB, f a a' b b'
      have hg_nn : ∀ a a', 0 ≤ g a a' := fun a a' =>
        Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun b' _ => hf_nn a a' b b'))
      have h01 : 2 * f a0 a1 b0 b1 ≤ g a0 a1 := by
        have := hinnerB a0 a1; rw [hf_symmB a0 a1 b0 b1] at this; linarith
      have h10 : 2 * f a0 a1 b0 b1 ≤ g a1 a0 := by
        have := hinnerB a1 a0; rw [hf_symmB a1 a0 b0 b1, hf_symmA a0 a1 b0 b1] at this; linarith
      have h0 : g a0 a1 ≤ ∑ a' : Fin rA, g a0 a' :=
        Finset.single_le_sum (fun a' _ => hg_nn a0 a') (Finset.mem_univ a1)
      have h1 : g a1 a0 ≤ ∑ a' : Fin rA, g a1 a' :=
        Finset.single_le_sum (fun a' _ => hg_nn a1 a') (Finset.mem_univ a0)
      have hsum : (∑ a' : Fin rA, g a0 a') + (∑ a' : Fin rA, g a1 a') ≤
          ∑ a : Fin rA, ∑ a' : Fin rA, g a a' := by
        rw [← Finset.sum_pair (f := fun a => ∑ a' : Fin rA, g a a') ha01]
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro a _ _; exact Finset.sum_nonneg (fun a' _ => hg_nn a a')
      linarith
    have hsin_eq : f a0 a1 b0 b1 =
        (Real.sin (Real.pi * (((θ * δ0).val : ℝ) / (p : ℝ)))) ^ 2 := by
      dsimp only [f]
      have hsub1 := zlog_sin_sq_zmod_sub_arg p θ (Ap a0) (Ap a1) (Bp b0) (Bp b1)
      have h1 : (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Ap a0).val : ℝ) - ((Ap a1).val : ℝ)) *
            (((Bp b0).val : ℝ) - ((Bp b1).val : ℝ))))) ^ 2 =
          (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Ap a0 - Ap a1).val : ℝ)) *
            (((Bp b0).val : ℝ) - ((Bp b1).val : ℝ))))) ^ 2 := hsub1
      have h2 : (Real.sin (Real.pi * (((θ.val : ℝ) / (p : ℝ)) *
            (((Ap a0 - Ap a1).val : ℝ)) *
            (((Bp b0).val : ℝ) - ((Bp b1).val : ℝ))))) ^ 2 =
          (Real.sin (Real.pi * (((θ * (Ap a0 - Ap a1)).val : ℝ) / (p : ℝ) *
            (((Bp b0).val : ℝ) - ((Bp b1).val : ℝ))))) ^ 2 := by
        have hm := zlog_sin_sq_zmod_mul_arg p θ (Ap a0 - Ap a1) (Bp b0) (Bp b1)
        simpa [mul_assoc] using hm.symm
      have h3 : (Real.sin (Real.pi * (((θ * (Ap a0 - Ap a1)).val : ℝ) / (p : ℝ) *
            (((Bp b0).val : ℝ) - ((Bp b1).val : ℝ))))) ^ 2 =
          (Real.sin (Real.pi * (((θ * (Ap a0 - Ap a1)).val : ℝ) / (p : ℝ) *
            (((Bp b0 - Bp b1).val : ℝ)) * (((1 : ZMod p).val : ℝ) - ((0 : ZMod p).val : ℝ))))) ^ 2 := by
        have h1val : ((1 : ZMod p).val : ℝ) - ((0 : ZMod p).val : ℝ) = 1 := by
          rw [ZMod.val_one, ZMod.val_zero]; norm_num
        rw [h1val, mul_one]
        have hs := zlog_sin_sq_zmod_sub_arg p (θ * (Ap a0 - Ap a1)) (Bp b0) (Bp b1) 1 0
        rw [h1val, mul_one, mul_one] at hs
        exact hs
      have h4 : (Real.sin (Real.pi * (((θ * (Ap a0 - Ap a1)).val : ℝ) / (p : ℝ) *
            (((Bp b0 - Bp b1).val : ℝ)) * (((1 : ZMod p).val : ℝ) - ((0 : ZMod p).val : ℝ))))) ^ 2 =
          (Real.sin (Real.pi * (((θ * δ0).val : ℝ) / (p : ℝ)))) ^ 2 := by
        have hm := zlog_sin_sq_zmod_mul_arg p (θ * (Ap a0 - Ap a1)) (Bp b0 - Bp b1) 1 0
        have h1val : ((1 : ZMod p).val : ℝ) - ((0 : ZMod p).val : ℝ) = 1 := by
          rw [ZMod.val_one, ZMod.val_zero]; norm_num
        have hδeq : θ * (Ap a0 - Ap a1) * (Bp b0 - Bp b1) = θ * δ0 := by dsimp [δ0]; ring
        rw [hδeq, h1val, mul_one] at hm
        rw [h1val, mul_one]
        simpa only [mul_one] using hm.symm
      exact h1.trans (h2.trans (h3.trans h4))
    have hmul := mul_le_mul_of_nonneg_left hfour (by positivity : 0 ≤ κ * (u : ℝ) / ((rA : ℝ) ^ 2 * (rB : ℝ) ^ 2))
    rw [hsin_eq] at hmul
    have hleft_eq : κ * (u : ℝ) / ((rA : ℝ) ^ 2 * (rB : ℝ) ^ 2) *
          (4 * (Real.sin (Real.pi * (((θ * δ0).val : ℝ) / (p : ℝ)))) ^ 2) =
        α * (Real.sin (Real.pi * (((θ * δ0).val : ℝ) / (p : ℝ)))) ^ 2 := by
      dsimp only [α]; ring
    rwa [hleft_eq] at hmul
  have hsum_exp : (∑ θ : ZMod p, Real.exp (- zHExp2 κ Ap Bp u θ)) ≤
      ∑ ξ : ZMod p, Real.exp (- α * (Real.sin (Real.pi * ((ξ.val : ℝ) / (p : ℝ)))) ^ 2) := by
    calc (∑ θ : ZMod p, Real.exp (- zHExp2 κ Ap Bp u θ))
        ≤ ∑ θ : ZMod p,
            Real.exp (- α * (Real.sin (Real.pi * (((θ * δ0).val : ℝ) / (p : ℝ)))) ^ 2) := by
          apply Finset.sum_le_sum; intro θ _
          exact Real.exp_le_exp.mpr (by linarith [hH_ge θ])
      _ = ∑ ξ : ZMod p,
            Real.exp (- α * (Real.sin (Real.pi * ((ξ.val : ℝ) / (p : ℝ)))) ^ 2) := by
          exact Equiv.sum_comp (Equiv.mulRight₀ δ0 hδ0)
            (fun ξ : ZMod p => Real.exp (- α * (Real.sin (Real.pi * ((ξ.val : ℝ) / (p : ℝ)))) ^ 2))
  let β : ℝ := 4 * α
  have hβ : 0 < β := by dsimp [β]; positivity
  have hξ_bound : (∑ ξ : ZMod p, Real.exp (- α * (Real.sin (Real.pi * ((ξ.val : ℝ) / (p : ℝ)))) ^ 2)) ≤
      1 + 2 * ∑ m ∈ Finset.Icc 1 (p / 2), Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2) := by
    have hsplit0 : (∑ ξ : ZMod p, Real.exp (- α * (Real.sin (Real.pi * ((ξ.val : ℝ) / (p : ℝ)))) ^ 2)) =
        1 + ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          Real.exp (- α * (Real.sin (Real.pi * ((ξ.val : ℝ) / (p : ℝ)))) ^ 2) := by
      rw [← Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) _ (Finset.mem_univ (0 : ZMod p))]
      simp
    rw [hsplit0]
    have hterm_le : ∀ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        Real.exp (- α * (Real.sin (Real.pi * ((ξ.val : ℝ) / (p : ℝ)))) ^ 2) ≤
          Real.exp (- β * (((min ξ.val (p - ξ.val) : ℕ) : ℝ) / (p : ℝ)) ^ 2) := by
      intro ξ _
      have hsin := zlog_sin_pi_div_ge_two_min p ξ.val (ZMod.val_lt ξ)
      have hsq : 4 * (((min ξ.val (p - ξ.val) : ℕ) : ℝ) / (p : ℝ)) ^ 2 ≤
          (Real.sin (Real.pi * ((ξ.val : ℝ) / (p : ℝ)))) ^ 2 := by
        have h1 : (2 * ((min ξ.val (p - ξ.val) : ℕ) : ℝ) / (p : ℝ)) ^ 2 ≤
            |Real.sin (Real.pi * ((ξ.val : ℝ) / (p : ℝ)))| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsin 2
        rw [sq_abs] at h1
        linarith [show (2 * ((min ξ.val (p - ξ.val) : ℕ) : ℝ) / (p : ℝ)) ^ 2 =
          4 * (((min ξ.val (p - ξ.val) : ℕ) : ℝ) / (p : ℝ)) ^ 2 by ring]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hsq hα.le
      dsimp only [β]; linarith
    have hsum1 : (∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          Real.exp (- α * (Real.sin (Real.pi * ((ξ.val : ℝ) / (p : ℝ)))) ^ 2)) ≤
        ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          Real.exp (- β * (((min ξ.val (p - ξ.val) : ℕ) : ℝ) / (p : ℝ)) ^ 2) :=
      Finset.sum_le_sum hterm_le
    have hmaps : ∀ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        min ξ.val (p - ξ.val) ∈ Finset.Icc 1 (p / 2) := by
      intro ξ hξ
      have hne0 : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
      have hval_pos : 0 < ξ.val := by
        refine Nat.pos_of_ne_zero fun hv => hne0 ?_
        have h0 : ((ξ.val : ℕ) : ZMod p) = 0 := by rw [hv]; simp
        rwa [ZMod.natCast_zmod_val] at h0
      have hval_lt : ξ.val < p := ZMod.val_lt ξ
      rw [Finset.mem_Icc]
      omega
    have hfib : (∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          Real.exp (- β * (((min ξ.val (p - ξ.val) : ℕ) : ℝ) / (p : ℝ)) ^ 2)) =
        ∑ m ∈ Finset.Icc 1 (p / 2),
          ∑ _ξ ∈ ((Finset.univ : Finset (ZMod p)).erase 0).filter
            (fun ξ => min ξ.val (p - ξ.val) = m),
            Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (ZMod p)).erase 0)
        (t := Finset.Icc 1 (p / 2)) (g := fun ξ => min ξ.val (p - ξ.val)) hmaps]
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro ξ hξ
      rw [(Finset.mem_filter.mp hξ).2]
    have hfib_card : ∀ m ∈ Finset.Icc 1 (p / 2),
        (((Finset.univ : Finset (ZMod p)).erase 0).filter
          (fun ξ => min ξ.val (p - ξ.val) = m)).card ≤ 2 := by
      intro m hm
      let S2 : Finset (ZMod p) := {(m : ZMod p), (-(m : ZMod p))}
      have hsub : ((Finset.univ : Finset (ZMod p)).erase 0).filter
          (fun ξ => min ξ.val (p - ξ.val) = m) ⊆ S2 := by
        intro ξ hξ
        have hmin := (Finset.mem_filter.mp hξ).2
        have hlt : ξ.val < p := ZMod.val_lt ξ
        have h1 : ξ.val = m ∨ p - ξ.val = m := by omega
        rcases h1 with h | h
        · rw [Finset.mem_insert]
          left
          rw [← h, ZMod.natCast_zmod_val]
        · rw [Finset.mem_insert, Finset.mem_singleton]
          right
          have hm_lt : m < p := by have := (Finset.mem_Icc.mp hm).2; omega
          have hξ_eq : ξ.val = p - m := by omega
          have hsum : (ξ + (m : ZMod p)).val = 0 := by
            have hcas : (m : ZMod p).val = m := ZMod.val_cast_of_lt hm_lt
            rw [ZMod.val_add, hξ_eq, hcas, Nat.sub_add_cancel hm_lt.le, Nat.mod_self]
          have hz : ξ + (m : ZMod p) = 0 := by
            rw [← ZMod.natCast_zmod_val (ξ + (m : ZMod p)), hsum]; simp
          exact eq_neg_of_add_eq_zero_left hz
      calc (((Finset.univ : Finset (ZMod p)).erase 0).filter
            (fun ξ => min ξ.val (p - ξ.val) = m)).card
          ≤ S2.card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    have hfib_le : (∑ m ∈ Finset.Icc 1 (p / 2),
          ∑ _ξ ∈ ((Finset.univ : Finset (ZMod p)).erase 0).filter
            (fun ξ => min ξ.val (p - ξ.val) = m),
            Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2)) ≤
        2 * ∑ m ∈ Finset.Icc 1 (p / 2), Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro m hm
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : ((((Finset.univ : Finset (ZMod p)).erase 0).filter
          (fun ξ => min ξ.val (p - ξ.val) = m)).card : ℝ) ≤ 2 := by exact_mod_cast hfib_card m hm
      exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    linarith [hsum1, hfib, hfib_le]
  have hbin := zlog_bin_gauss_sum_le p hpPos β hβ
  have hsqrtβ_eq : Real.sqrt β = 4 * Real.sqrt κ * Real.sqrt (u : ℝ) / ((rA : ℝ) * (rB : ℝ)) := by
    have hβ_eq : β = (4 * Real.sqrt κ * Real.sqrt (u : ℝ) / ((rA : ℝ) * (rB : ℝ))) ^ 2 := by
      dsimp only [β, α]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hκ.le, Real.sq_sqrt huR.le]
      ring
    rw [hβ_eq, Real.sqrt_sq (by positivity)]
  have h4div : 4 / Real.sqrt β = ((rA : ℝ) * (rB : ℝ)) / (Real.sqrt κ * Real.sqrt (u : ℝ)) := by
    rw [hsqrtβ_eq]
    have hs1 : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
    have hs2 : Real.sqrt (u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr huR).ne'
    field_simp [hrAR.ne', hrBR.ne', hs1, hs2]
  have hN1_le : ((rA : ℝ) * (rB : ℝ)) / (Real.sqrt κ * Real.sqrt (u : ℝ)) ≤
      (N1 ^ 4 / Real.sqrt κ) / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) := by
    have h1 : ((rA : ℝ) * (rB : ℝ)) / (Real.sqrt κ * Real.sqrt (u : ℝ)) =
        ((rA : ℝ) ^ 2 * (rB : ℝ) ^ 2 / Real.sqrt κ) / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) := by
      have hs1 : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
      have hs2 : Real.sqrt (u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr huR).ne'
      field_simp [hrAR.ne', hrBR.ne', hs1, hs2]
    rw [h1]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hN1nn : 0 ≤ N1 := le_trans hrAR.le hrAN1
    have hA2 : (rA : ℝ) ^ 2 ≤ N1 ^ 2 := pow_le_pow_left₀ hrAR.le hrAN1 2
    have hB2 : (rB : ℝ) ^ 2 ≤ N1 ^ 2 := pow_le_pow_left₀ hrBR.le hrBN1 2
    calc (rA : ℝ) ^ 2 * (rB : ℝ) ^ 2 ≤ N1 ^ 2 * N1 ^ 2 :=
          mul_le_mul hA2 hB2 (by positivity) (by positivity)
      _ = N1 ^ 4 := by ring
  calc (1 / (p : ℝ)) * ∑ θ : ZMod p, Real.exp (- zHExp2 κ Ap Bp u θ)
      ≤ (1 / (p : ℝ)) *
          (1 + 2 * ∑ m ∈ Finset.Icc 1 (p / 2), Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (le_trans hsum_exp hξ_bound) (by positivity)
    _ = 1 / (p : ℝ) +
          2 * ((1 / (p : ℝ)) * ∑ m ∈ Finset.Icc 1 (p / 2),
            Real.exp (- β * ((m : ℝ) / (p : ℝ)) ^ 2)) := by ring
    _ ≤ 1 / (p : ℝ) + 2 * (2 / Real.sqrt β + 1 / (p : ℝ)) := by linarith [hbin]
    _ = 4 / Real.sqrt β + 3 / (p : ℝ) := by ring
    _ ≤ (N1 ^ 4 / Real.sqrt κ) / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) + 3 / (p : ℝ) := by
        linarith [h4div, hN1_le]

private lemma zHExp2_sum_bound_ordered {p n rA rB : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp8 : 8 ≤ p)
    (κ : ℝ) (hκ : 0 < κ)
    (Ap : Fin rA → ZMod p) (Bp : Fin rB → ZMod p)
    (hAp : Function.Injective Ap) (hBp : Function.Injective Bp)
    (u : ℕ) (hu : 2 ≤ u) (hrB2 : 2 ≤ rB) (hrAB : rB ≤ rA) (hrAn : rA ≤ n) (hun : u ≤ n) (hn3 : 3 ≤ n)
    (N0 L0 : ℕ) (Ω : ℝ) (hN0 : 3 ≤ N0) (hL0 : 10 ^ 6 ≤ L0) (hΩ : 0 < Ω)
    (hgood : ∀ (n' : ℕ), N0 < n' → ∀ (ℓ : ℕ), L0 ≤ ℓ →
      ∀ (p' : ℕ) [Fact p'.Prime], p' ≠ 2 → commonPmin n' ℓ ≤ p' →
      ∀ (A' : Fin n' → ZMod p'), Function.Injective A' →
        ∃ r_star : ℝ,
          1 / (2 * Real.sqrt 2 * Real.log (ℓ : ℝ)) < r_star ∧
          r_star ≤ 1 / (2 * Real.sqrt 2) ∧
          ∀ V : Finset (ZMod p'), (0 : ZMod p') ∉ V → V.card = ℓ →
            (((hitSetFp V (2 / 3) (ballFp A' r_star)).erase 0).card : ℝ) / (p' : ℝ) ≤
              Ω * r_star / ((n' : ℝ) * (ℓ : ℝ)))
    (hu_tail : max (1536 / κ) (32 * (L0 : ℝ) ^ 2 / κ) * (Real.log (n : ℝ)) ^ 3 ≤ (u : ℝ))
    (hp_pmin : max N0 (Nat.ceil (16 * Ω)) < rA → L0 + 1 ≤ rB → commonPmin rA (rB - 1) ≤ p) :
    let N1 : ℕ := max N0 (Nat.ceil (16 * Ω))
    let C1 : ℝ := 32 * Ω / Real.sqrt (κ / 48) + 1
    let C2 : ℝ := 64 / (7 * Real.sqrt (κ / 8)) * (L0 : ℝ) ^ 2 + 1
    let C3 : ℝ := (N1 : ℝ) ^ 4 / Real.sqrt κ
    (1 / (p : ℝ)) * ∑ θ : ZMod p, Real.exp (- zHExp2 κ Ap Bp u θ) ≤
      max C1 (max C2 C3) / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) +
        (κ * (n : ℝ) + 16) / (p : ℝ) := by
  classical
  intro N1 C1 C2 C3
  have hp : p.Prime := Fact.out
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hrAR : (0 : ℝ) < (rA : ℝ) := by exact_mod_cast (by omega : 0 < rA)
  have hrBR : (0 : ℝ) < (rB : ℝ) := by exact_mod_cast (by omega : 0 < rB)
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hden_pos : 0 < (rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ) := by positivity
  by_cases hN1 : N1 < rA
  · by_cases hL : L0 + 1 ≤ rB
    · -- Case 1: N1 < rA and L0 ≤ rB - 1
      have hrAN0 : N0 < rA := lt_of_le_of_lt (le_max_left _ _) hN1
      have hℓL0 : L0 ≤ rB - 1 := by omega
      have hpmin := hp_pmin hN1 hL
      obtain ⟨δ, hδ_lo, hδ_hi, hhit⟩ := hgood rA hrAN0 (rB - 1) hℓL0 p hp2 hpmin Ap hAp
      have hℓpos : 0 < rB - 1 := by omega
      have hℓ3 : 3 ≤ rB - 1 := by omega
      have hlogℓ_pos : 0 < Real.log ((rB - 1 : ℕ) : ℝ) :=
        lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hℓ3)
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hδpos : 0 < δ := lt_trans (by positivity) hδ_lo
      have hδle1 : δ ≤ 1 := by
        have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
        have h2 : 1 / (2 * Real.sqrt 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      have hlogℓ_le_n : Real.log ((rB - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
        apply Real.log_le_log (by exact_mod_cast hℓpos)
        exact_mod_cast (by omega : rB - 1 ≤ n)
      have hδ_inv_sq : 1 / (8 * (Real.log (n : ℝ)) ^ 2) ≤ δ ^ 2 := by
        have h1 : 1 / (2 * Real.sqrt 2 * Real.log (n : ℝ)) ≤
            1 / (2 * Real.sqrt 2 * Real.log ((rB - 1 : ℕ) : ℝ)) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact mul_le_mul_of_nonneg_left hlogℓ_le_n (by positivity)
        have h2 : 1 / (2 * Real.sqrt 2 * Real.log (n : ℝ)) ≤ δ := le_trans h1 hδ_lo.le
        have hsq := pow_le_pow_left₀ (by positivity) h2 2
        have hheq : (1 / (2 * Real.sqrt 2 * Real.log (n : ℝ))) ^ 2 =
            1 / (8 * (Real.log (n : ℝ)) ^ 2) := by
          rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
          ring
        linarith
      have hTail : Real.exp (-((κ * (u : ℝ) * δ ^ 2 / 48) - 1)) ≤ 1 / (n : ℝ) ^ 3 := by
        have hu1 : (1536 / κ) * (Real.log (n : ℝ)) ^ 3 ≤ (u : ℝ) := by
          have h1 : 1536 / κ ≤ max (1536 / κ) (32 * (L0 : ℝ) ^ 2 / κ) := le_max_left _ _
          have h2 : 0 ≤ (Real.log (n : ℝ)) ^ 3 := by positivity
          exact le_trans (mul_le_mul_of_nonneg_right h1 h2) hu_tail
        have hT1 : 4 * Real.log (n : ℝ) ≤ κ * (u : ℝ) * δ ^ 2 / 48 := by
          have hA : κ * ((1536 / κ) * (Real.log (n : ℝ)) ^ 3) * (1 / (8 * (Real.log (n : ℝ)) ^ 2)) / 48 =
              4 * Real.log (n : ℝ) := by
            field_simp [hκ.ne', hlog_pos.ne']
            ring
          have hB : κ * ((1536 / κ) * (Real.log (n : ℝ)) ^ 3) * (1 / (8 * (Real.log (n : ℝ)) ^ 2)) / 48 ≤
              κ * (u : ℝ) * δ ^ 2 / 48 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hu1 hκ.le) hδ_inv_sq
              (by positivity) (mul_nonneg hκ.le huR.le)
          linarith
        have hT2 : 3 * Real.log (n : ℝ) ≤ κ * (u : ℝ) * δ ^ 2 / 48 - 1 := by linarith [hlog_ge1]
        have hexp : Real.exp (-((κ * (u : ℝ) * δ ^ 2 / 48) - 1)) ≤
            Real.exp (-(3 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        have hpow : Real.exp (-(3 * Real.log (n : ℝ))) = 1 / (n : ℝ) ^ 3 := by
          rw [show -(3 * Real.log (n : ℝ)) = ((3 : ℕ) : ℝ) * (-Real.log (n : ℝ)) by
            push_cast; ring]
          rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log hnR, inv_pow, one_div]
        linarith
      have hLevelLt : 4 * Ω * δ / ((rA : ℝ) * (rB : ℝ)) + 2 / (p : ℝ) < 1 := by
        have hceil : 16 * Ω ≤ (Nat.ceil (16 * Ω) : ℝ) := Nat.le_ceil _
        have hN1r : (Nat.ceil (16 * Ω) : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast le_max_right _ _
        have hrAg : 16 * Ω ≤ (rA : ℝ) := by
          have : (N1 : ℝ) ≤ (rA : ℝ) := by exact_mod_cast hN1.le
          linarith
        have h4Ω : 4 * Ω * δ ≤ (rA : ℝ) / 4 := by
          have h1 : 4 * Ω * δ ≤ 4 * Ω * 1 := mul_le_mul_of_nonneg_left hδle1 (by positivity)
          linarith
        have hrB2R : (2 : ℝ) ≤ (rB : ℝ) := by exact_mod_cast hrB2
        have hterm1 : 4 * Ω * δ / ((rA : ℝ) * (rB : ℝ)) ≤ 1 / 8 := by
          rw [div_le_iff₀ (mul_pos hrAR hrBR)]
          have : (rA : ℝ) / 4 ≤ 1 / 8 * ((rA : ℝ) * 2) := by ring_nf; rfl
          have hprod : 1 / 8 * ((rA : ℝ) * 2) ≤ 1 / 8 * ((rA : ℝ) * (rB : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hrB2R hrAR.le
          linarith
        have hp8R : (8 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp8
        have hterm2 : 2 / (p : ℝ) ≤ 1 / 4 := by
          rw [div_le_iff₀ hpR]; linarith
        linarith
      have hcase1 := zHExp2_sum_bound_case1 κ hκ Ap Bp hBp u hu hrB2 hrAB hrAn hun hn3
        δ hδpos hδle1 Ω hΩ.le
        (fun V hV0 hVc => by
          have h := hhit V hV0 hVc
          rwa [Nat.cast_sub (by omega : 1 ≤ rB), Nat.cast_one] at h)
        hTail hLevelLt
      have hC_le : C1 ≤ max C1 (max C2 C3) := le_max_left _ _
      have h1 : C1 / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) ≤
          max C1 (max C2 C3) / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) :=
        div_le_div_of_nonneg_right hC_le hden_pos.le
      have h2 : (κ * (n : ℝ) / 48 + 16) / (p : ℝ) ≤ (κ * (n : ℝ) + 16) / (p : ℝ) := by
        apply div_le_div_of_nonneg_right _ hpR.le
        linarith [mul_nonneg hκ.le hnR.le]
      exact le_trans hcase1 (add_le_add h1 h2)
    · -- Case 2: N1 < rA and rB ≤ L0
      have hrBL0N : rB ≤ L0 := by omega
      have hrBL0 : (rB : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hrBL0N
      have hL0pos : (0 : ℝ) < (L0 : ℝ) := by exact_mod_cast (by omega : 0 < L0)
      have hTail : Real.exp (-((κ * (u : ℝ) / (8 * (rB : ℝ) ^ 2)) - 1)) ≤ 1 / (n : ℝ) ^ 3 := by
        have hu2 : (32 * (L0 : ℝ) ^ 2 / κ) * (Real.log (n : ℝ)) ^ 3 ≤ (u : ℝ) := by
          have h1 : 32 * (L0 : ℝ) ^ 2 / κ ≤ max (1536 / κ) (32 * (L0 : ℝ) ^ 2 / κ) := le_max_right _ _
          exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) hu_tail
        have hlog_le_cube : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 :=
          le_self_pow₀ hlog_ge1 (by norm_num)
        have hu2' : (32 * (L0 : ℝ) ^ 2 / κ) * Real.log (n : ℝ) ≤ (u : ℝ) := by
          have : (32 * (L0 : ℝ) ^ 2 / κ) * Real.log (n : ℝ) ≤
              (32 * (L0 : ℝ) ^ 2 / κ) * (Real.log (n : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_left hlog_le_cube (by positivity)
          linarith
        have hB2_le : (rB : ℝ) ^ 2 ≤ (L0 : ℝ) ^ 2 := pow_le_pow_left₀ hrBR.le hrBL0 2
        have hT1 : 4 * Real.log (n : ℝ) ≤ κ * (u : ℝ) / (8 * (rB : ℝ) ^ 2) := by
          have hA : κ * ((32 * (L0 : ℝ) ^ 2 / κ) * Real.log (n : ℝ)) / (8 * (L0 : ℝ) ^ 2) =
              4 * Real.log (n : ℝ) := by
            field_simp [hκ.ne', hL0pos.ne']
            ring
          have hB : κ * ((32 * (L0 : ℝ) ^ 2 / κ) * Real.log (n : ℝ)) / (8 * (L0 : ℝ) ^ 2) ≤
              κ * (u : ℝ) / (8 * (rB : ℝ) ^ 2) := by
            have hnum : κ * ((32 * (L0 : ℝ) ^ 2 / κ) * Real.log (n : ℝ)) ≤ κ * (u : ℝ) :=
              mul_le_mul_of_nonneg_left hu2' hκ.le
            have hden : 8 * (rB : ℝ) ^ 2 ≤ 8 * (L0 : ℝ) ^ 2 := by nlinarith [hB2_le]
            exact le_trans
              (div_le_div_of_nonneg_right hnum (by positivity))
              (div_le_div_of_nonneg_left (mul_nonneg hκ.le huR.le) (by positivity) hden)
          linarith
        have hT2 : 3 * Real.log (n : ℝ) ≤ κ * (u : ℝ) / (8 * (rB : ℝ) ^ 2) - 1 := by linarith [hlog_ge1]
        have hexp : Real.exp (-((κ * (u : ℝ) / (8 * (rB : ℝ) ^ 2)) - 1)) ≤
            Real.exp (-(3 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        have hpow : Real.exp (-(3 * Real.log (n : ℝ))) = 1 / (n : ℝ) ^ 3 := by
          rw [show -(3 * Real.log (n : ℝ)) = ((3 : ℕ) : ℝ) * (-Real.log (n : ℝ)) by
            push_cast; ring]
          rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log hnR, inv_pow, one_div]
        linarith
      have hLevelLt : 8 / (7 * (rA : ℝ)) < 1 := by
        have hrA4 : 4 ≤ rA := by
          have : 3 ≤ N1 := le_trans hN0 (le_max_left _ _)
          omega
        have hrA4R : (4 : ℝ) ≤ (rA : ℝ) := by exact_mod_cast hrA4
        rw [div_lt_one (by positivity)]
        linarith
      have hcase2 := zHExp2_sum_bound_case2 κ hκ Ap Bp hAp hBp u hu hrB2 hrAB hrAn hun hn3
        (L0 : ℝ) hrBL0 hTail hLevelLt
      have hC_le : C2 ≤ max C1 (max C2 C3) := le_trans (le_max_left _ _) (le_max_right _ _)
      have h1 : C2 / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) ≤
          max C1 (max C2 C3) / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) :=
        div_le_div_of_nonneg_right hC_le hden_pos.le
      have h2 : (κ * (n : ℝ) / 32 + 16) / (p : ℝ) ≤ (κ * (n : ℝ) + 16) / (p : ℝ) := by
        apply div_le_div_of_nonneg_right _ hpR.le
        linarith [mul_nonneg hκ.le hnR.le]
      exact le_trans hcase2 (add_le_add h1 h2)
  · -- Case 3: rB ≤ rA ≤ N1
    have hrAN1N : rA ≤ N1 := Nat.le_of_not_lt hN1
    have hrAN1 : (rA : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hrAN1N
    have hrBN1 : (rB : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast (le_trans hrAB hrAN1N)
    have hcase3 := zHExp2_sum_bound_case3 hp2 κ hκ Ap Bp hAp hBp u (by omega) hrB2
      (le_trans hrB2 hrAB) (N1 : ℝ) hrAN1 hrBN1
    have hC_le : C3 ≤ max C1 (max C2 C3) := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1 : C3 / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) ≤
        max C1 (max C2 C3) / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) :=
      div_le_div_of_nonneg_right hC_le hden_pos.le
    have h2 : 3 / (p : ℝ) ≤ (κ * (n : ℝ) + 16) / (p : ℝ) := by
      apply div_le_div_of_nonneg_right _ hpR.le
      linarith [mul_nonneg hκ.le hnR.le]
    exact le_trans hcase3 (add_le_add h1 h2)

private lemma zHExp2_sum_bound {p n rA rB : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp8 : 8 ≤ p)
    (κ : ℝ) (hκ : 0 < κ)
    (Ap : Fin rA → ZMod p) (Bp : Fin rB → ZMod p)
    (hAp : Function.Injective Ap) (hBp : Function.Injective Bp)
    (u : ℕ) (hu : 2 ≤ u) (hrA2 : 2 ≤ rA) (hrB2 : 2 ≤ rB)
    (hrAn : rA ≤ n) (hrBn : rB ≤ n) (hun : u ≤ n) (hn3 : 3 ≤ n)
    (N0 L0 : ℕ) (Ω : ℝ) (hN0 : 3 ≤ N0) (hL0 : 10 ^ 6 ≤ L0) (hΩ : 0 < Ω)
    (hgood : ∀ (n' : ℕ), N0 < n' → ∀ (ℓ : ℕ), L0 ≤ ℓ →
      ∀ (p' : ℕ) [Fact p'.Prime], p' ≠ 2 → commonPmin n' ℓ ≤ p' →
      ∀ (A' : Fin n' → ZMod p'), Function.Injective A' →
        ∃ r_star : ℝ,
          1 / (2 * Real.sqrt 2 * Real.log (ℓ : ℝ)) < r_star ∧
          r_star ≤ 1 / (2 * Real.sqrt 2) ∧
          ∀ V : Finset (ZMod p'), (0 : ZMod p') ∉ V → V.card = ℓ →
            (((hitSetFp V (2 / 3) (ballFp A' r_star)).erase 0).card : ℝ) / (p' : ℝ) ≤
              Ω * r_star / ((n' : ℝ) * (ℓ : ℝ)))
    (hu_tail : max (1536 / κ) (32 * (L0 : ℝ) ^ 2 / κ) * (Real.log (n : ℝ)) ^ 3 ≤ (u : ℝ))
    (hp_pmin : max N0 (Nat.ceil (16 * Ω)) < rA → L0 + 1 ≤ rB → commonPmin rA (rB - 1) ≤ p)
    (hp_pmin_symm : max N0 (Nat.ceil (16 * Ω)) < rB → L0 + 1 ≤ rA → commonPmin rB (rA - 1) ≤ p) :
    let N1 : ℕ := max N0 (Nat.ceil (16 * Ω))
    let C1 : ℝ := 32 * Ω / Real.sqrt (κ / 48) + 1
    let C2 : ℝ := 64 / (7 * Real.sqrt (κ / 8)) * (L0 : ℝ) ^ 2 + 1
    let C3 : ℝ := (N1 : ℝ) ^ 4 / Real.sqrt κ
    (1 / (p : ℝ)) * ∑ θ : ZMod p, Real.exp (- zHExp2 κ Ap Bp u θ) ≤
      max C1 (max C2 C3) / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) +
        (κ * (n : ℝ) + 16) / (p : ℝ) := by
  by_cases hrAB : rB ≤ rA
  · exact zHExp2_sum_bound_ordered hp2 hp8 κ hκ Ap Bp hAp hBp u hu hrB2 hrAB hrAn hun hn3
      N0 L0 Ω hN0 hL0 hΩ hgood hu_tail hp_pmin
  · have hrBA : rA ≤ rB := Nat.le_of_not_le hrAB
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have hsym := zHExp2_sum_bound_ordered hp2 hp8 κ hκ Bp Ap hBp hAp u hu hrA2 hrBA hrBn hun hn3
      N0 L0 Ω hN0 hL0 hΩ hgood hu_tail hp_pmin_symm
    have hsum_eq : (∑ θ : ZMod p, Real.exp (- zHExp2 κ Ap Bp u θ)) =
        ∑ θ : ZMod p, Real.exp (- zHExp2 κ Bp Ap u θ) := by
      apply Finset.sum_congr rfl; intro θ _
      rw [zHExp2_symm κ Ap Bp (by omega) (by omega) u θ]
    rw [hsum_eq, show (rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ) =
      (rB : ℝ) * (rA : ℝ) * Real.sqrt (u : ℝ) by ring]
    exact hsym

private lemma zFourierExp_subseqU_cast {p n u₁ u₂ : ℕ} [NeZero p] (c : ℝ)
    (X Y : Fin n → ℝ) (I I' : Finset (Fin n)) (hu : u₁ = u₂) (θ : ZMod p) :
    zFourierExp c (subseqU X u₁ I) (subseqU Y u₁ I') θ =
      zFourierExp c (subseqU X u₂ I) (subseqU Y u₂ I') θ := by
  subst hu
  rfl

/-- Strengthened Zero-Log HPZ Theorem 1.3 with polylogarithmic threshold `C_* * n^3 * (log n)^9`
    and absolute constant `C_abs` (independent of `ε`). -/
theorem theorem_zero_log_hpz13_polylog_threshold_real :
    ∃ (C_star C_abs : ℝ), 0 < C_star ∧ 0 < C_abs ∧
      ∀ (n : ℕ), 2 ≤ n →
        ∀ (a b : Fin n → ℝ),
          C_star * (n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 9 ≤ multisetM a * multisetM b →
          ∀ (x : ℝ),
            permAtomProb a b x ≤
              C_abs * Real.sqrt (n : ℝ) / Real.sqrt (multisetM a * multisetM b) := by
  classical
  obtain ⟨c_R, hcR, hroos⟩ := roos_weak_rank1_zero_axiom
  obtain ⟨N0, L0, Ω, hN0, hL0, hΩ, hgood⟩ := common_good_scale_fp
  obtain ⟨U0, hU03, hSperner⟩ := permAtomProb_le_half_of_maxMult
  let κ : ℝ := zκ2 c_R
  have hκ : 0 < κ := zκ2_pos hcR
  let M_tail : ℝ := max (1536 / κ) (32 * (L0 : ℝ) ^ 2 / κ)
  let C0 : ℝ := max (max 3200 (2 * (U0 : ℝ))) (2 * M_tail)
  have hC0_3200 : 3200 ≤ C0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC0_U0 : 2 * (U0 : ℝ) ≤ C0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC0_tail : 2 * M_tail ≤ C0 := le_max_right _ _
  have hC0_pos : 0 < C0 := by linarith
  let C_star : ℝ := 72 * C0 ^ 3
  have hC_star_pos : 0 < C_star := by dsimp [C_star]; positivity
  let N1 : ℕ := max N0 (Nat.ceil (16 * Ω))
  let C1 : ℝ := 32 * Ω / Real.sqrt (κ / 48) + 1
  let C2 : ℝ := 64 / (7 * Real.sqrt (κ / 8)) * (L0 : ℝ) ^ 2 + 1
  let C3 : ℝ := (N1 : ℝ) ^ 4 / Real.sqrt κ
  let C_II : ℝ := max C1 (max C2 C3)
  have hC_II_pos : 0 < C_II := by
    have h1 : 0 < C1 := by dsimp [C1]; positivity
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  let C_Ren : ℝ := 2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2))
  have hC_Ren_pos : 0 < C_Ren := by dsimp [C_Ren]; positivity
  let C_abs : ℝ := (16 / 3) * C_Ren * C_II + 1
  have hC_abs_pos : 0 < C_abs := by dsimp [C_abs]; positivity
  refine ⟨C_star, C_abs, hC_star_pos, hC_abs_pos, ?_⟩
  intro n hn2 a b hM x
  by_cases hn2_eq : n = 2
  · exfalso
    subst hn2_eq
    have hMa : multisetM a ≤ 8 := le_trans (multisetM_le_cube a) (by norm_num)
    have hMb : multisetM b ≤ 8 := le_trans (multisetM_le_cube b) (by norm_num)
    have hMle64 : multisetM a * multisetM b ≤ 64 :=
      le_trans (mul_le_mul hMa hMb (multisetM_nonneg b) (by norm_num)) (by norm_num)
    have hlog2 : (0.6 : ℝ) < Real.log ((2 : ℕ) : ℝ) := by
      simpa using (by linarith [Real.log_two_gt_d9] : (0.6 : ℝ) < Real.log 2)
    have hlog2_9 : (0.6 : ℝ) ^ 9 < (Real.log ((2 : ℕ) : ℝ)) ^ 9 :=
      pow_lt_pow_left₀ hlog2 (by norm_num) (by norm_num : 9 ≠ 0)
    have hC_star_lo : 72 * (3200 : ℝ) ^ 3 ≤ C_star := by
      dsimp [C_star]
      have hpow : (3200 : ℝ) ^ 3 ≤ C0 ^ 3 := pow_le_pow_left₀ (by norm_num) hC0_3200 3
      linarith
    have hbig : 64 < C_star * ((2 : ℕ) : ℝ) ^ 3 * (Real.log ((2 : ℕ) : ℝ)) ^ 9 := by
      have h06 : (0.01 : ℝ) < (0.6 : ℝ) ^ 9 := by norm_num
      have h1 : (0.01 : ℝ) < (Real.log ((2 : ℕ) : ℝ)) ^ 9 := lt_trans h06 hlog2_9
      have hpos1 : (0 : ℝ) < 72 * (3200 : ℝ) ^ 3 * 8 := by norm_num
      have hmul1 := mul_lt_mul_of_pos_left h1 hpos1
      have hpow_nn : (0 : ℝ) ≤ (Real.log ((2 : ℕ) : ℝ)) ^ 9 :=
        pow_nonneg (Real.log_nonneg (by norm_num)) 9
      have hmul2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_star_lo (by norm_num : (0 : ℝ) ≤ 8)) hpow_nn
      have h8 : ((2 : ℕ) : ℝ) ^ 3 = 8 := by norm_num
      have hnum : (64 : ℝ) < 72 * (3200 : ℝ) ^ 3 * 8 * (0.01 : ℝ) := by norm_num
      rw [h8]
      exact lt_of_lt_of_le (lt_trans hnum hmul1) hmul2
    linarith
  · have hn3 : 3 ≤ n := by omega
    have hnpos : 0 < n := by omega
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn3
    have hlog_cube_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := one_le_pow₀ hlog_ge1
    let τ : ℝ := C0 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3
    let S : Finset (ℕ × ℕ) :=
      (dyadicD a ×ˢ dyadicD b).filter fun p =>
        τ ≤ ((dyadicJ a p.1).card : ℝ) * ((dyadicJ b p.2).card : ℝ)
    have htrim := dyadic_trimmed2D_bound hn3 a b hC0_3200 hM
    rcases htrim with ⟨hMa_pos, hMb_pos, hSne, hS_gt⟩
    have hMpos : 0 < multisetM a * multisetM b := mul_pos hMa_pos hMb_pos
    have hsqrtM_pos : 0 < Real.sqrt (multisetM a * multisetM b) := Real.sqrt_pos.mpr hMpos
    let m : ℕ := S.card
    have hm_pos : 0 < m := Finset.card_pos.mpr hSne
    let eS : Fin m ≃ S := (Finset.equivFin S).symm
    have hpair : ∀ q : Fin m, (eS q).val.1 ∈ dyadicD a ∧ (eS q).val.2 ∈ dyadicD b := by
      intro q
      exact Finset.mem_product.mp (Finset.mem_filter.mp (eS q).property).1
    have hS_tau : ∀ q : Fin m,
        τ ≤ ((dyadicJ a (eS q).val.1).card : ℝ) * ((dyadicJ b (eS q).val.2).card : ℝ) := by
      intro q
      exact (Finset.mem_filter.mp (eS q).property).2
    have hsum_pair_eq : (∑ q : Fin m, pairWeight a b (eS q).val) =
        ∑ p ∈ S, pairWeight a b p := by
      simpa using Equiv.sum_comp eS (fun p : S => pairWeight a b p.val) |>.trans
        (Finset.sum_coe_sort S (pairWeight a b))
    have hsum_pair_gt : (9 / 128 : ℝ) * (multisetM a * multisetM b) <
        ∑ q : Fin m, pairWeight a b (eS q).val := by
      rw [hsum_pair_eq]; exact hS_gt
    have havg_skel := permAtomProb_le_avg_skelQ hm_pos a b S eS hpair x
    let Gset : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun π => skelGoodCore a b S eS (skelOf a b S eS π)
    have hfacpos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hsplit_skel :
        (1 / (Nat.factorial n : ℝ)) * (∑ π : Equiv.Perm (Fin n), skelQ a b S eS π) ≤
          (1 / (Nat.factorial n : ℝ)) * (∑ π ∈ Gset, skelQ a b S eS π) +
            (1 / (Nat.factorial n : ℝ)) *
              (∑ π : Equiv.Perm (Fin n),
                (if skelGoodCore a b S eS (skelOf a b S eS π) then (0 : ℝ) else 1)) := by
      have hterm : ∀ π : Equiv.Perm (Fin n),
          skelQ a b S eS π ≤
            (if π ∈ Gset then skelQ a b S eS π else 0) +
              (if skelGoodCore a b S eS (skelOf a b S eS π) then (0 : ℝ) else 1) := by
        intro π
        by_cases hG : skelGoodCore a b S eS (skelOf a b S eS π)
        · have hmem : π ∈ Gset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩
          rw [if_pos hmem, if_pos hG, add_zero]
        · have hnot : π ∉ Gset := by
            intro hmem
            exact hG (Finset.mem_filter.mp hmem).2
          rw [if_neg hnot, if_neg hG, zero_add]
          exact FinDist.Q_le_one _
      have hsum_split := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
        (fun π _ => hterm π)
      rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum_split
      have hGfilt : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π ∈ Gset) = Gset := by
        ext π; simp [Gset]
      rw [hGfilt] at hsum_split
      have hmul := mul_le_mul_of_nonneg_left hsum_split (by positivity : (0 : ℝ) ≤ 1 / (Nat.factorial n : ℝ))
      linarith
    have hbad_bound :
        (1 / (Nat.factorial n : ℝ)) *
            (∑ π : Equiv.Perm (Fin n),
              (if skelGoodCore a b S eS (skelOf a b S eS π) then (0 : ℝ) else 1)) ≤
          Real.sqrt (n : ℝ) / Real.sqrt (multisetM a * multisetM b) :=
      avg_skel_bad_le_inv_rpow hn3 a b hMpos S eS hpair C0 hC0_3200 hS_tau
    have hgood_bound :
        (1 / (Nat.factorial n : ℝ)) * (∑ π ∈ Gset, skelQ a b S eS π) ≤
          C_Ren * C_II * Real.sqrt (2 * (n : ℝ)) /
            Real.sqrt (∑ q : Fin m, pairWeight a b (eS q).val) := by
      by_cases hGne : Gset.Nonempty
      · have hw_pos : ∀ q : Fin m, 0 < pairWeight a b (eS q).val := by
          intro q
          rw [pairWeight_eq_card_mul_four a b (hpair q).1 (hpair q).2]
          have hτq := hS_tau q
          have hτpos : 0 < τ := by dsimp [τ]; positivity
          have h4pos : (0 : ℝ) < (4 : ℝ) ^ ((eS q).val.1 + (eS q).val.2) := by positivity
          exact mul_pos (lt_of_lt_of_le hτpos hτq) h4pos
        have hsumw_pos : 0 < ∑ q : Fin m, pairWeight a b (eS q).val :=
          Finset.sum_pos (fun q _ => hw_pos q) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
        let M0 : ℝ := C_Ren * C_II * Real.sqrt (2 * (n : ℝ)) /
          Real.sqrt (∑ q : Fin m, pairWeight a b (eS q).val)
        have hM0_pos : 0 < M0 := div_pos (by positivity) (Real.sqrt_pos.mpr hsumw_pos)
        apply le_of_forall_pos_le_add
        intro η hη
        let ε : ℝ := η / M0
        have hεpos : 0 < ε := div_pos hη hM0_pos
        let L_q : Fin m → ℝ := fun q =>
          C_II * Real.sqrt (2 * (n : ℝ)) / Real.sqrt (pairWeight a b (eS q).val)
        have hLq_pos : ∀ q : Fin m, 0 < L_q q := fun q =>
          div_pos (by positivity) (Real.sqrt_pos.mpr (hw_pos q))
        let L_min : ℝ := (Finset.univ : Finset (Fin m)).inf'
          ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ L_q
        have hLmin_pos : 0 < L_min := by
          obtain ⟨q0, _, hq0⟩ := Finset.exists_mem_eq_inf'
            (⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty) L_q
          simpa [L_min, ← hq0] using hLq_pos q0
        have hLmin_le : ∀ q : Fin m, L_min ≤ L_q q :=
          fun q => Finset.inf'_le L_q (Finset.mem_univ q)
        let S_real : Finset ℝ := Finset.univ.image a ∪ Finset.univ.image b
        let Δa : Finset ℝ :=
          ((Finset.univ : Finset (Fin n × Fin n)).filter fun q => a q.1 ≠ a q.2).image
            fun q => a q.1 - a q.2
        let Δb : Finset ℝ :=
          ((Finset.univ : Finset (Fin n × Fin n)).filter fun q => b q.1 ≠ b q.2).image
            fun q => b q.1 - b q.2
        let Δ : Finset ℝ := Δa ∪ Δb
        have ha_mem : ∀ i : Fin n, a i ∈ S_real := fun i =>
          Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
        have hb_mem : ∀ k : Fin n, b k ∈ S_real := fun k =>
          Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ k))
        have hΔ_sub : ∀ δ ∈ Δ, δ ∈ Subring.closure (S_real : Set ℝ) := by
          intro δ hδ
          simp only [Δ, Δa, Δb, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at hδ
          rcases hδ with ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩
          · exact Subring.sub_mem _ (Subring.subset_closure (by simpa using ha_mem q.1))
              (Subring.subset_closure (by simpa using ha_mem q.2))
          · exact Subring.sub_mem _ (Subring.subset_closure (by simpa using hb_mem q.1))
              (Subring.subset_closure (by simpa using hb_mem q.2))
        have hΔ_ne : ∀ δ ∈ Δ, δ ≠ 0 := by
          intro δ hδ
          simp only [Δ, Δa, Δb, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at hδ
          rcases hδ with ⟨q, hne, rfl⟩ | ⟨q, hne, rfl⟩
          · exact sub_ne_zero.mpr hne
          · exact sub_ne_zero.mpr hne
        let C_err : ℝ := κ * (n : ℝ) + 16
        have hCerr_pos : 0 < C_err := by dsimp [C_err]; positivity
        let P_pmin : ℕ := (Finset.univ : Finset (Fin m)).sup fun q =>
          max (commonPmin (2 ^ (eS q).val.1) (2 ^ (eS q).val.2 - 1))
              (commonPmin (2 ^ (eS q).val.2) (2 ^ (eS q).val.1 - 1))
        let P0 : ℕ := max 8 (max P_pmin (Nat.ceil (C_err / (ε * L_min))))
        obtain ⟨p, hp, hpge, hp2, φ, hφ⟩ :=
          exists_splitting_prime_ringHom S_real Δ hΔ_sub hΔ_ne P0
        haveI : Fact p.Prime := ⟨hp⟩
        have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have hp8 : 8 ≤ p := le_trans (le_max_left _ _) hpge
        have hp_pmin_q : ∀ q : Fin m,
            commonPmin (2 ^ (eS q).val.1) (2 ^ (eS q).val.2 - 1) ≤ p ∧
            commonPmin (2 ^ (eS q).val.2) (2 ^ (eS q).val.1 - 1) ≤ p := by
          intro q
          have hsup1 : max (commonPmin (2 ^ (eS q).val.1) (2 ^ (eS q).val.2 - 1))
              (commonPmin (2 ^ (eS q).val.2) (2 ^ (eS q).val.1 - 1)) ≤ P_pmin :=
            Finset.le_sup (f := fun q : Fin m =>
              max (commonPmin (2 ^ (eS q).val.1) (2 ^ (eS q).val.2 - 1))
                  (commonPmin (2 ^ (eS q).val.2) (2 ^ (eS q).val.1 - 1))) (Finset.mem_univ q)
          have hP : P_pmin ≤ p := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hpge)
          exact ⟨le_trans (le_max_left _ _) (le_trans hsup1 hP),
                 le_trans (le_max_right _ _) (le_trans hsup1 hP)⟩
        have hCerr_div_le : ∀ q : Fin m, C_err / (p : ℝ) ≤ ε * L_q q := by
          intro q
          have hceil : C_err / (ε * L_min) ≤ (Nat.ceil (C_err / (ε * L_min)) : ℝ) := Nat.le_ceil _
          have hP0_c : Nat.ceil (C_err / (ε * L_min)) ≤ p :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hpge)
          have hp_ge_c : C_err / (ε * L_min) ≤ (p : ℝ) :=
            le_trans hceil (by exact_mod_cast hP0_c)
          have h1 : C_err ≤ (p : ℝ) * (ε * L_min) := (div_le_iff₀ (mul_pos hεpos hLmin_pos)).mp hp_ge_c
          have h2 : C_err / (p : ℝ) ≤ ε * L_min := (div_le_iff₀ hpR).mpr (by linarith)
          exact le_trans h2 (mul_le_mul_of_nonneg_left (hLmin_le q) hεpos.le)
        let aP : Fin n → ZMod p := fun i => zMapVal S_real φ (a i) (ha_mem i)
        let bP : Fin n → ZMod p := fun k => zMapVal S_real φ (b k) (hb_mem k)
        let aR : Fin n → ℝ := fun i => ((aP i).val : ℝ)
        let bR : Fin n → ℝ := fun k => ((bP k).val : ℝ)
        let Ztilde : Equiv.Perm (Fin n) → Fin m → ℝ := fun π q =>
          if π ∈ Gset then
            let F := skelOf a b S eS π
            let u := (F.I q).card
            (1 / (p : ℝ)) * ∑ θ : ZMod p,
              Real.exp (- zFourierExp (c_R / Real.pi ^ 2)
                (subseqU aR u (F.I q)) (subseqU bR u (F.I' q)) θ)
          else 1
        have hZpos : ∀ π q, 0 < Ztilde π q := by
          intro π q
          dsimp only [Ztilde]
          split_ifs
          · refine mul_pos (by positivity) ?_
            exact Finset.sum_pos (fun θ _ => Real.exp_pos _) ⟨0, Finset.mem_univ _⟩
          · norm_num
        have hQ_le_Z : ∀ π ∈ Gset, ∀ q : Fin m,
            (permSumDist (skelU (skelOf a b S eS π) q)
              (subseqU a (skelU (skelOf a b S eS π) q) ((skelOf a b S eS π).I q))
              (subseqU b (skelU (skelOf a b S eS π) q) ((skelOf a b S eS π).I' q))).Q ≤
              Ztilde π q := by
          intro π hπ q
          let F := skelOf a b S eS π
          let u := (F.I q).card
          have hu_eq : skelU F q = u := rfl
          have hcore := (Finset.mem_filter.mp hπ).2 q
          have hu_gt_tlow : skelTlow a b S eS q < u := hcore.1
          have hTlow_ge_U0 : U0 ≤ u := by
            have hlt : τ / (2 * (n : ℝ)) - 1 < ((skelTlow a b S eS q : ℕ) : ℝ) := by
              have h1 := Nat.lt_floor_add_one
                (((dyadicJ a (eS q).val.1).card : ℝ) *
                  ((dyadicJ b (eS q).val.2).card : ℝ) / (2 * (n : ℝ)))
              have h2 : τ / (2 * (n : ℝ)) ≤
                  ((dyadicJ a (eS q).val.1).card : ℝ) *
                    ((dyadicJ b (eS q).val.2).card : ℝ) / (2 * (n : ℝ)) :=
                div_le_div_of_nonneg_right (hS_tau q) (by positivity)
              change _ < ((Nat.floor _ : ℕ) : ℝ) + 1 at h1
              dsimp [skelTlow]
              linarith
            have hτ_ge : (U0 : ℝ) ≤ τ / (2 * (n : ℝ)) := by
              dsimp [τ]
              have h1 : (2 * (U0 : ℝ)) * (n : ℝ) * 1 ≤ C0 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hC0_U0 hnR.le) hlog_cube_ge1
                  (by norm_num) (mul_nonneg hC0_pos.le hnR.le)
              rw [le_div_iff₀ (by positivity)]
              linarith
            have hltR : (U0 : ℝ) - 1 < ((skelTlow a b S eS q : ℕ) : ℝ) := by linarith
            have huR_gt : (U0 : ℝ) - 1 < (u : ℝ) := lt_trans hltR (by exact_mod_cast hu_gt_tlow)
            have : (U0 : ℕ) ≤ skelTlow a b S eS q + 1 := by
              have hnat : (U0 : ℝ) < ((skelTlow a b S eS q + 1 : ℕ) : ℝ) := by
                push_cast; linarith
              have hnat' : U0 < skelTlow a b S eS q + 1 := by exact_mod_cast hnat
              omega
            omega
          have hu2 : 2 ≤ u := by omega
          apply permSumDist_Q_le
          intro y
          rw [permAtomProb_comm]
          by_cases hypos : 0 < permAtomProb (subseqU b u (F.I' q)) (subseqU a u (F.I q)) y
          · have hcardI : (F.I q).card = u := rfl
            have hcardI' : (F.I' q).card = u := skelImg_card a b S eS π q
            have hwmem : ∀ k : Fin u, subseqU b u (F.I' q) k ∈ S_real := by
              intro k
              have hsub : subseqU b u (F.I' q) k =
                  b (((Finset.equivFinOfCardEq hcardI').symm k).1) := by
                simp [subseqU, hcardI']
              rw [hsub]; exact hb_mem _
            have hxmem : ∀ k : Fin u, subseqU a u (F.I q) k ∈ S_real := by
              intro k
              have hsub : subseqU a u (F.I q) k =
                  a (((Finset.equivFinOfCardEq hcardI).symm k).1) := by
                simp [subseqU, hcardI]
              rw [hsub]; exact ha_mem _
            have hfour := permAtomProb_le_fourier_of_hom S_real φ
              (subseqU b u (F.I' q)) (subseqU a u (F.I q)) hwmem hxmem hu2 c_R hcR hroos y hypos
            have hx_eq : (fun k : Fin u => ((zMapVal S_real φ (subseqU a u (F.I q) k) (hxmem k)).val : ℝ)) =
                subseqU aR u (F.I q) := by
              funext k
              let idx := ((Finset.equivFinOfCardEq hcardI).symm k).1
              have hsub : subseqU a u (F.I q) k = a idx := by simp [subseqU, hcardI, idx]
              have hsubR : subseqU aR u (F.I q) k = aR idx := by simp [subseqU, hcardI, idx]
              rw [hsubR]
              have hval : zMapVal S_real φ (subseqU a u (F.I q) k) (hxmem k) = aP idx := by
                dsimp only [zMapVal, aP]
                congr 1
                exact Subtype.ext hsub
              rw [hval]
            have hw_eq : (fun k : Fin u => ((zMapVal S_real φ (subseqU b u (F.I' q) k) (hwmem k)).val : ℝ)) =
                subseqU bR u (F.I' q) := by
              funext k
              let idx := ((Finset.equivFinOfCardEq hcardI').symm k).1
              have hsub : subseqU b u (F.I' q) k = b idx := by simp [subseqU, hcardI', idx]
              have hsubR : subseqU bR u (F.I' q) k = bR idx := by simp [subseqU, hcardI', idx]
              rw [hsubR]
              have hval : zMapVal S_real φ (subseqU b u (F.I' q) k) (hwmem k) = bP idx := by
                dsimp only [zMapVal, bP]
                congr 1
                exact Subtype.ext hsub
              rw [hval]
            rw [hx_eq, hw_eq] at hfour
            have hZeq : Ztilde π q =
                (1 / (p : ℝ)) * ∑ θ : ZMod p,
                  Real.exp (- zFourierExp (c_R / Real.pi ^ 2)
                    (subseqU aR u (F.I q)) (subseqU bR u (F.I' q)) θ) := by
              dsimp only [Ztilde]; rw [if_pos hπ]
            rw [hZeq]
            exact hfour
          · have hzero : permAtomProb (subseqU b u (F.I' q)) (subseqU a u (F.I q)) y = 0 :=
              le_antisymm (not_lt.mp hypos) (permAtomProb_nonneg _ _ _)
            change permAtomProb (subseqU b u (F.I' q)) (subseqU a u (F.I q)) y ≤ Ztilde π q
            rw [hzero]
            exact (hZpos π q).le
        have hQhalf : ∀ π ∈ Gset, ∀ q : Fin m,
            (permSumDist (skelU (skelOf a b S eS π) q)
              (subseqU a (skelU (skelOf a b S eS π) q) ((skelOf a b S eS π).I q))
              (subseqU b (skelU (skelOf a b S eS π) q) ((skelOf a b S eS π).I' q))).Q ≤ 1 / 2 := by
          intro π hπ q
          let F := skelOf a b S eS π
          let u := (F.I q).card
          have hcore := (Finset.mem_filter.mp hπ).2 q
          have hu_gt_tlow : skelTlow a b S eS q < u := hcore.1
          have hTlow_ge_U0 : U0 ≤ u := by
            have hlt : τ / (2 * (n : ℝ)) - 1 < ((skelTlow a b S eS q : ℕ) : ℝ) := by
              have h1 := Nat.lt_floor_add_one
                (((dyadicJ a (eS q).val.1).card : ℝ) *
                  ((dyadicJ b (eS q).val.2).card : ℝ) / (2 * (n : ℝ)))
              have h2 : τ / (2 * (n : ℝ)) ≤
                  ((dyadicJ a (eS q).val.1).card : ℝ) *
                    ((dyadicJ b (eS q).val.2).card : ℝ) / (2 * (n : ℝ)) :=
                div_le_div_of_nonneg_right (hS_tau q) (by positivity)
              change _ < ((Nat.floor _ : ℕ) : ℝ) + 1 at h1
              dsimp [skelTlow]
              linarith
            have hτ_ge : (U0 : ℝ) ≤ τ / (2 * (n : ℝ)) := by
              dsimp [τ]
              have h1 : (2 * (U0 : ℝ)) * (n : ℝ) * 1 ≤ C0 * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hC0_U0 hnR.le) hlog_cube_ge1
                  (by norm_num) (mul_nonneg hC0_pos.le hnR.le)
              rw [le_div_iff₀ (by positivity)]
              linarith
            have hnat : (U0 : ℝ) < ((skelTlow a b S eS q + 1 : ℕ) : ℝ) := by
              push_cast; linarith
            have hnat' : U0 < skelTlow a b S eS q + 1 := by exact_mod_cast hnat
            omega
          apply permSumDist_Q_le
          intro y
          have hcardI : (F.I q).card = u := rfl
          have hcardI' : (F.I' q).card = u := skelImg_card a b S eS π q
          have hmaxA : ∀ v : ℝ,
              ((Finset.univ.filter fun k : Fin u => subseqU a u (F.I q) k = v).card : ℝ) ≤
                2 * (u : ℝ) / 3 := by
            intro v
            have hcard_eq : (Finset.univ.filter fun k : Fin u => subseqU a u (F.I q) k = v).card =
                ((F.I q).filter fun i => a i = v).card := by
              let eqv := (Finset.equivFinOfCardEq hcardI).symm
              refine Finset.card_bij (fun k _ => (eqv k).val) ?_ ?_ ?_
              · intro k hk
                rw [Finset.mem_filter] at hk ⊢
                refine ⟨(eqv k).property, ?_⟩
                have hsub : subseqU a u (F.I q) k = a (eqv k).val := by simp [subseqU, hcardI, eqv]
                rw [← hsub]
                exact hk.2
              · intro k1 _ k2 _ h
                exact eqv.injective (Subtype.ext h)
              · intro i hi
                rw [Finset.mem_filter] at hi
                refine ⟨eqv.symm ⟨i, hi.1⟩, ?_, by simp⟩
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                have hsub : subseqU a u (F.I q) (eqv.symm ⟨i, hi.1⟩) = a i := by
                  simp [subseqU, hcardI, eqv]
                rw [hsub]; exact hi.2
            rw [hcard_eq]
            exact hcore.2.1 v
          have hmaxB : ∀ v : ℝ,
              ((Finset.univ.filter fun k : Fin u => subseqU b u (F.I' q) k = v).card : ℝ) ≤
                2 * (u : ℝ) / 3 := by
            intro v
            have hcard_eq : (Finset.univ.filter fun k : Fin u => subseqU b u (F.I' q) k = v).card =
                ((F.I' q).filter fun i => b i = v).card := by
              let eqv := (Finset.equivFinOfCardEq hcardI').symm
              refine Finset.card_bij (fun k _ => (eqv k).val) ?_ ?_ ?_
              · intro k hk
                rw [Finset.mem_filter] at hk ⊢
                refine ⟨(eqv k).property, ?_⟩
                have hsub : subseqU b u (F.I' q) k = b (eqv k).val := by simp [subseqU, hcardI', eqv]
                rw [← hsub]
                exact hk.2
              · intro k1 _ k2 _ h
                exact eqv.injective (Subtype.ext h)
              · intro i hi
                rw [Finset.mem_filter] at hi
                refine ⟨eqv.symm ⟨i, hi.1⟩, ?_, by simp⟩
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                have hsub : subseqU b u (F.I' q) (eqv.symm ⟨i, hi.1⟩) = b i := by
                  simp [subseqU, hcardI', eqv]
                rw [hsub]; exact hi.2
            rw [hcard_eq]
            exact hcore.2.2 v
          exact hSperner hTlow_ge_U0 (subseqU a u (F.I q)) (subseqU b u (F.I' q)) hmaxA hmaxB y
        have hskel_le_agg : ∀ π ∈ Gset,
            skelQ a b S eS π ≤ C_Ren * aggFun (Finset.univ : Finset (Fin m)) (Ztilde π) := by
          intro π hπ
          let F := skelOf a b S eS π
          let Yd : Fin m → FinDist := fun q =>
            permSumDist (skelU F q) (subseqU a (skelU F q) (F.I q))
              (subseqU b (skelU F q) (F.I' q))
          have hagg := sumDist_Q_le_C0_aggFun (m := m) hm_pos Yd
            (fun q => hQhalf π hπ q) (Ztilde π) (fun q => hZpos π q) (fun q => hQ_le_Z π hπ q)
          simpa [skelQ, F, Yd, C_Ren] using hagg
        have hGcard_pos : (0 : ℝ) < (Gset.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hGne
        let pπ : Equiv.Perm (Fin n) → ℝ := fun π =>
          if π ∈ Gset then 1 / (Gset.card : ℝ) else 0
        have hp0 : ∀ π, 0 ≤ pπ π := by
          intro π; dsimp only [pπ]; split_ifs <;> positivity
        have hpsum : ∑ π : Equiv.Perm (Fin n), pπ π = 1 := by
          dsimp only [pπ]
          rw [← Finset.sum_filter]
          have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π ∈ Gset) = Gset := by
            ext π; simp
          rw [hfilt, Finset.sum_const, nsmul_eq_mul]
          field_simp [hGcard_pos.ne']
        have hjensen := aggFun_jensen (S := (Finset.univ : Finset (Fin m)))
          ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ pπ hp0 hpsum Ztilde (fun π q _ => hZpos π q)
        have hLHS_sum :
            (1 / (Nat.factorial n : ℝ)) * (∑ π ∈ Gset, skelQ a b S eS π) ≤
              C_Ren * ((Gset.card : ℝ) / (Nat.factorial n : ℝ)) *
                aggFun (Finset.univ : Finset (Fin m))
                  (fun q => ∑ π : Equiv.Perm (Fin n), pπ π * Ztilde π q) := by
          have h1 : (∑ π ∈ Gset, skelQ a b S eS π) ≤
              C_Ren * ∑ π ∈ Gset, aggFun (Finset.univ : Finset (Fin m)) (Ztilde π) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum (fun π hπ => hskel_le_agg π hπ)
          have h2 : (∑ π ∈ Gset, aggFun (Finset.univ : Finset (Fin m)) (Ztilde π)) =
              (Gset.card : ℝ) * ∑ π : Equiv.Perm (Fin n),
                pπ π * aggFun (Finset.univ : Finset (Fin m)) (Ztilde π) := by
            dsimp only [pπ]
            have hrew : (∑ π : Equiv.Perm (Fin n),
                  (if π ∈ Gset then 1 / (Gset.card : ℝ) else 0) *
                    aggFun (Finset.univ : Finset (Fin m)) (Ztilde π)) =
                (1 / (Gset.card : ℝ)) *
                  ∑ π ∈ Gset, aggFun (Finset.univ : Finset (Fin m)) (Ztilde π) := by
              have : ∀ π : Equiv.Perm (Fin n),
                  (if π ∈ Gset then 1 / (Gset.card : ℝ) else 0) *
                    aggFun (Finset.univ : Finset (Fin m)) (Ztilde π) =
                  if π ∈ Gset then (1 / (Gset.card : ℝ)) *
                    aggFun (Finset.univ : Finset (Fin m)) (Ztilde π) else 0 := by
                intro π; split_ifs <;> ring
              simp_rw [this, ← Finset.sum_filter]
              have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π ∈ Gset) = Gset := by
                ext π; simp
              rw [hfilt, ← Finset.mul_sum]
            rw [hrew]
            field_simp [hGcard_pos.ne']
          have h3 : (1 / (Nat.factorial n : ℝ)) * (∑ π ∈ Gset, skelQ a b S eS π) ≤
              C_Ren * ((Gset.card : ℝ) / (Nat.factorial n : ℝ)) *
                ∑ π : Equiv.Perm (Fin n),
                  pπ π * aggFun (Finset.univ : Finset (Fin m)) (Ztilde π) := by
            have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (Nat.factorial n : ℝ))
            rw [h2] at hmul
            linarith [show (1 / (Nat.factorial n : ℝ)) *
              (C_Ren * ((Gset.card : ℝ) * ∑ π : Equiv.Perm (Fin n),
                pπ π * aggFun (Finset.univ : Finset (Fin m)) (Ztilde π))) =
              C_Ren * ((Gset.card : ℝ) / (Nat.factorial n : ℝ)) *
                ∑ π : Equiv.Perm (Fin n),
                  pπ π * aggFun (Finset.univ : Finset (Fin m)) (Ztilde π) by ring]
          exact le_trans h3 (mul_le_mul_of_nonneg_left hjensen (by positivity))
        have havg_Z_pos : ∀ q ∈ (Finset.univ : Finset (Fin m)),
            0 < ∑ π : Equiv.Perm (Fin n), pπ π * Ztilde π q := by
          intro q _
          obtain ⟨π0, hπ0⟩ := hGne
          have h0 : pπ π0 * Ztilde π0 q ≤ ∑ π : Equiv.Perm (Fin n), pπ π * Ztilde π q :=
            Finset.single_le_sum (fun π _ => mul_nonneg (hp0 π) (hZpos π q).le) (Finset.mem_univ π0)
          have hpos0 : 0 < pπ π0 * Ztilde π0 q := by
            have : pπ π0 = 1 / (Gset.card : ℝ) := by dsimp [pπ]; rw [if_pos hπ0]
            rw [this]; exact mul_pos (by positivity) (hZpos π0 q)
          linarith
        have hsmul_G : ((Gset.card : ℝ) / (Nat.factorial n : ℝ)) *
              aggFun (Finset.univ : Finset (Fin m))
                (fun q => ∑ π : Equiv.Perm (Fin n), pπ π * Ztilde π q) =
            aggFun (Finset.univ : Finset (Fin m))
              (fun q => (1 / (Nat.factorial n : ℝ)) * ∑ π ∈ Gset, Ztilde π q) := by
          rw [← aggFun_smul (Finset.univ : Finset (Fin m)) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
            (fun q => ∑ π : Equiv.Perm (Fin n), pπ π * Ztilde π q) havg_Z_pos
            ((Gset.card : ℝ) / (Nat.factorial n : ℝ)) (by positivity)]
          congr 1; funext q
          dsimp only [pπ]
          have : ∀ π : Equiv.Perm (Fin n),
              (if π ∈ Gset then 1 / (Gset.card : ℝ) else 0) * Ztilde π q =
              if π ∈ Gset then (1 / (Gset.card : ℝ)) * Ztilde π q else 0 := by
            intro π; split_ifs <;> ring
          simp_rw [this, ← Finset.sum_filter]
          have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π ∈ Gset) = Gset := by
            ext π; simp
          rw [hfilt, ← Finset.mul_sum]
          field_simp [hGcard_pos.ne']
        -- Marginal expectation bound for each block q : Fin m
        have hZavg_q : ∀ q : Fin m,
            (1 / (Nat.factorial n : ℝ)) * (∑ π ∈ Gset, Ztilde π q) ≤ (1 + ε) * L_q q := by
          intro q
          let c_q : ℕ := (eS q).val.1
          let d_q : ℕ := (eS q).val.2
          have hc_q : c_q ∈ dyadicD a := (hpair q).1
          have hd_q : d_q ∈ dyadicD b := (hpair q).2
          let J : Finset (Fin n) := dyadicJ a c_q
          let K : Finset (Fin n) := dyadicJ b d_q
          let vc : ℕ := J.card
          let ud : ℕ := K.card
          let rA : ℕ := (dyadicB a c_q).card
          let rB : ℕ := (dyadicB b d_q).card
          let mA : ℕ := dyadicM a c_q
          let mB : ℕ := dyadicM b d_q
          have hrA_eq : rA = 2 ^ c_q := dyadicB_card a hc_q
          have hrB_eq : rB = 2 ^ d_q := dyadicB_card b hd_q
          have hc1 : 1 ≤ c_q := ((mem_dyadicD a c_q).mp hc_q).2.1
          have hd1 : 1 ≤ d_q := ((mem_dyadicD b d_q).mp hd_q).2.1
          have hrA2 : 2 ≤ rA := by
            rw [hrA_eq]
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ c_q := Nat.pow_le_pow_right (by norm_num) hc1
          have hrB2 : 2 ≤ rB := by
            rw [hrB_eq]
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ d_q := Nat.pow_le_pow_right (by norm_num) hd1
          have hmA1 : 1 ≤ mA := ((mem_dyadicD a c_q).mp hc_q).2.2
          have hmB1 : 1 ≤ mB := ((mem_dyadicD b d_q).mp hd_q).2.2
          have hvc_eq : vc = mA * rA := by
            dsimp [vc, mA]; rw [dyadicJ_card a hc_q, hrA_eq]
          have hud_eq : ud = mB * rB := by
            dsimp [ud, mB]; rw [dyadicJ_card b hd_q, hrB_eq]
          have hrAn : rA ≤ n := by
            have h1 : vc ≤ n := by simpa [vc] using Finset.card_le_univ J
            have h2 : rA ≤ mA * rA := Nat.le_mul_of_pos_left rA hmA1
            omega
          have hrBn : rB ≤ n := by
            have h1 : ud ≤ n := by simpa [ud] using Finset.card_le_univ K
            have h2 : rB ≤ mB * rB := Nat.le_mul_of_pos_left rB hmB1
            omega
          let eBA : Fin rA ≃ {v : ℝ // v ∈ dyadicB a c_q} :=
            (Finset.equivFinOfCardEq (rfl : (dyadicB a c_q).card = rA)).symm
          let eBB : Fin rB ≃ {v : ℝ // v ∈ dyadicB b d_q} :=
            (Finset.equivFinOfCardEq (rfl : (dyadicB b d_q).card = rB)).symm
          have hvA_mem : ∀ v ∈ dyadicB a c_q, v ∈ S_real := by
            intro v hv
            have hsub := dyadicB_subset a hc_q hv
            have himg := (Finset.mem_filter.mp hsub).1
            exact Finset.mem_union_left _ himg
          have hvB_mem : ∀ v ∈ dyadicB b d_q, v ∈ S_real := by
            intro v hv
            have hsub := dyadicB_subset b hd_q hv
            have himg := (Finset.mem_filter.mp hsub).1
            exact Finset.mem_union_right _ himg
          let Ap : Fin rA → ZMod p := fun t =>
            φ ⟨(eBA t).val, Subring.subset_closure (by simpa using hvA_mem (eBA t).val (eBA t).property)⟩
          let Bp : Fin rB → ZMod p := fun s =>
            φ ⟨(eBB s).val, Subring.subset_closure (by simpa using hvB_mem (eBB s).val (eBB s).property)⟩
          have hAp_inj : Function.Injective Ap := by
            intro t1 t2 hij
            by_contra hne
            have hvne : (eBA t1).val ≠ (eBA t2).val := fun h => hne (eBA.injective (Subtype.ext h))
            have h1 := Finset.mem_image.mp (Finset.mem_filter.mp (dyadicB_subset a hc_q (eBA t1).property)).1
            have h2 := Finset.mem_image.mp (Finset.mem_filter.mp (dyadicB_subset a hc_q (eBA t2).property)).1
            rcases h1 with ⟨i1, _, hi1⟩
            rcases h2 with ⟨i2, _, hi2⟩
            have hmemΔ : (eBA t1).val - (eBA t2).val ∈ Δ := by
              rw [← hi1, ← hi2]
              simp only [Δ, Δa, Δb, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact Or.inl ⟨(i1, i2), by rwa [hi1, hi2], rfl⟩
            apply hφ ((eBA t1).val - (eBA t2).val) hmemΔ
            have hsub : (⟨(eBA t1).val, Subring.subset_closure (by simpa using hvA_mem (eBA t1).val (eBA t1).property)⟩ :
                Subring.closure (S_real : Set ℝ)) -
                ⟨(eBA t2).val, Subring.subset_closure (by simpa using hvA_mem (eBA t2).val (eBA t2).property)⟩ =
                ⟨(eBA t1).val - (eBA t2).val, hΔ_sub _ hmemΔ⟩ := by ext; rfl
            rw [← hsub, map_sub]
            change Ap t1 - Ap t2 = 0
            rw [hij, sub_self]
          have hBp_inj : Function.Injective Bp := by
            intro s1 s2 hij
            by_contra hne
            have hvne : (eBB s1).val ≠ (eBB s2).val := fun h => hne (eBB.injective (Subtype.ext h))
            have h1 := Finset.mem_image.mp (Finset.mem_filter.mp (dyadicB_subset b hd_q (eBB s1).property)).1
            have h2 := Finset.mem_image.mp (Finset.mem_filter.mp (dyadicB_subset b hd_q (eBB s2).property)).1
            rcases h1 with ⟨i1, _, hi1⟩
            rcases h2 with ⟨i2, _, hi2⟩
            have hmemΔ : (eBB s1).val - (eBB s2).val ∈ Δ := by
              rw [← hi1, ← hi2]
              simp only [Δ, Δa, Δb, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact Or.inr ⟨(i1, i2), by rwa [hi1, hi2], rfl⟩
            apply hφ ((eBB s1).val - (eBB s2).val) hmemΔ
            have hsub : (⟨(eBB s1).val, Subring.subset_closure (by simpa using hvB_mem (eBB s1).val (eBB s1).property)⟩ :
                Subring.closure (S_real : Set ℝ)) -
                ⟨(eBB s2).val, Subring.subset_closure (by simpa using hvB_mem (eBB s2).val (eBB s2).property)⟩ =
                ⟨(eBB s1).val - (eBB s2).val, hΔ_sub _ hmemΔ⟩ := by ext; rfl
            rw [← hsub, map_sub]
            change Bp s1 - Bp s2 = 0
            rw [hij, sub_self]
          let eJ : Fin vc ≃ {i : Fin n // i ∈ J} := (Finset.equivFinOfCardEq (rfl : J.card = vc)).symm
          let eK : Fin ud ≃ {k : Fin n // k ∈ K} := (Finset.equivFinOfCardEq (rfl : K.card = ud)).symm
          let fA : Fin vc → Fin rA := fun t =>
            eBA.symm ⟨a (eJ t).val, ((dyadicJ_mem a hc_q (eJ t).val).mp (eJ t).property).2⟩
          let fB : Fin ud → Fin rB := fun s =>
            eBB.symm ⟨b (eK s).val, ((dyadicJ_mem b hd_q (eK s).val).mp (eK s).property).2⟩
          have hfA_fib : ∀ α : Fin rA, ((Finset.univ : Finset (Fin vc)).filter fun t => fA t = α).card = mA := by
            intro α
            dsimp only [mA]
            rw [← dyadic_fiber_card a hc_q (eBA α).property]
            refine Finset.card_bij (fun t _ => (eJ t).val) ?_ ?_ ?_
            · intro t ht
              have hft : fA t = α := (Finset.mem_filter.mp ht).2
              have hv : a (eJ t).val = (eBA α).val := by
                have h := congrArg (fun x => (eBA x).val) hft
                simpa [fA] using h
              exact Finset.mem_filter.mpr ⟨(eJ t).property, hv⟩
            · intro t1 _ t2 _ h; exact eJ.injective (Subtype.ext h)
            · intro i hi
              have hiJ := (Finset.mem_filter.mp hi).1
              have hia := (Finset.mem_filter.mp hi).2
              refine ⟨eJ.symm ⟨i, hiJ⟩, ?_, by simp⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              apply eBA.injective; ext; simpa [fA] using hia
          have hfB_fib : ∀ β : Fin rB, ((Finset.univ : Finset (Fin ud)).filter fun s => fB s = β).card = mB := by
            intro β
            dsimp only [mB]
            rw [← dyadic_fiber_card b hd_q (eBB β).property]
            refine Finset.card_bij (fun s _ => (eK s).val) ?_ ?_ ?_
            · intro s hs
              have hfs : fB s = β := (Finset.mem_filter.mp hs).2
              have hv : b (eK s).val = (eBB β).val := by
                have h := congrArg (fun x => (eBB x).val) hfs
                simpa [fB] using h
              exact Finset.mem_filter.mpr ⟨(eK s).property, hv⟩
            · intro s1 _ s2 _ h; exact eK.injective (Subtype.ext h)
            · intro i hi
              have hiK := (Finset.mem_filter.mp hi).1
              have hib := (Finset.mem_filter.mp hi).2
              refine ⟨eK.symm ⟨i, hiK⟩, ?_, by simp⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              apply eBB.injective; ext; simpa [fB] using hib
          have haP_eq : ∀ t : Fin vc, aP (eJ t).val = Ap (fA t) := by
            intro t
            dsimp only [aP, Ap, zMapVal]
            congr 1
            exact Subtype.ext (congrArg Subtype.val (eBA.apply_symm_apply
              ⟨a (eJ t).val, ((dyadicJ_mem a hc_q (eJ t).val).mp (eJ t).property).2⟩)).symm
          have hbP_eq : ∀ s : Fin ud, bP (eK s).val = Bp (fB s) := by
            intro s
            dsimp only [bP, Bp, zMapVal]
            congr 1
            exact Subtype.ext (congrArg Subtype.val (eBB.apply_symm_apply
              ⟨b (eK s).val, ((dyadicJ_mem b hd_q (eK s).val).mp (eK s).property).2⟩)).symm
          let U_lo : ℕ := skelTlow a b S eS q + 1
          let U_hi : ℕ := min vc ud
          let I_of : Equiv.Perm (Fin n) → Finset (Fin n) := fun π => J.filter fun i => π i ∈ K
          let I'_of : Equiv.Perm (Fin n) → Finset (Fin n) := fun π => (I_of π).image π
          let Uset : ℕ → Finset (Equiv.Perm (Fin n)) := fun u =>
            Finset.univ.filter fun π => (I_of π).card = u
          have hI_eq : ∀ π : Equiv.Perm (Fin n), (skelOf a b S eS π).I q = I_of π := fun _ => rfl
          have hI'_eq : ∀ π : Equiv.Perm (Fin n), (skelOf a b S eS π).I' q = I'_of π := fun _ => rfl
          have hG_maps : ∀ π ∈ Gset, (I_of π).card ∈ Finset.Icc U_lo U_hi := by
            intro π hπ
            have hcore := (Finset.mem_filter.mp hπ).2 q
            have hlo : U_lo ≤ (I_of π).card := by dsimp [U_lo]; rw [← hI_eq π]; exact hcore.1
            have hsubJ : I_of π ⊆ J := Finset.filter_subset _ _
            have hsubK : I'_of π ⊆ K := by
              intro y hy
              rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
              exact (Finset.mem_filter.mp hi).2
            have hleJ : (I_of π).card ≤ vc := Finset.card_le_card hsubJ
            have hleK : (I_of π).card ≤ ud := by
              rw [← Finset.card_image_of_injective _ π.injective]
              exact Finset.card_le_card hsubK
            exact Finset.mem_Icc.mpr ⟨hlo, le_min hleJ hleK⟩
          have hG_split : (∑ π ∈ Gset, Ztilde π q) ≤
              ∑ u ∈ Finset.Icc U_lo U_hi, ∑ π ∈ Uset u,
                ((1 / (p : ℝ)) * ∑ θ : ZMod p,
                  Real.exp (- zFourierExp (c_R / Real.pi ^ 2)
                    (subseqU aR u (I_of π)) (subseqU bR u (I'_of π)) θ)) := by
            let Zraw : Equiv.Perm (Fin n) → ℝ := fun π =>
              (1 / (p : ℝ)) * ∑ θ : ZMod p,
                Real.exp (- zFourierExp (c_R / Real.pi ^ 2)
                  (subseqU aR (I_of π).card (I_of π))
                  (subseqU bR (I_of π).card (I'_of π)) θ)
            have hZ_eq_raw : ∀ π ∈ Gset, Ztilde π q = Zraw π := by
              intro π hπ
              dsimp only [Ztilde, Zraw]
              rw [if_pos hπ]
              rfl
            have h1 : (∑ π ∈ Gset, Ztilde π q) = ∑ π ∈ Gset, Zraw π :=
              Finset.sum_congr rfl hZ_eq_raw
            have h2 : (∑ π ∈ Gset, Zraw π) ≤
                ∑ u ∈ Finset.Icc U_lo U_hi, ∑ π ∈ Uset u, Zraw π := by
              have hsub : Gset ⊆ (Finset.Icc U_lo U_hi).biUnion Uset := by
                intro π hπ
                exact Finset.mem_biUnion.mpr ⟨(I_of π).card, hG_maps π hπ,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
              have hZraw_nn : ∀ π, 0 ≤ Zraw π := fun π => by
                dsimp [Zraw]; positivity
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun π _ _ => hZraw_nn π)
              have hdisj : ∀ u ∈ Finset.Icc U_lo U_hi, ∀ u' ∈ Finset.Icc U_lo U_hi,
                  u ≠ u' → Disjoint (Uset u) (Uset u') := by
                intro u _ u' _ huu'
                rw [Finset.disjoint_left]
                intro π h1 h2
                exact huu' ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
              rw [Finset.sum_biUnion hdisj] at hle
              exact hle
            have h3 : (∑ u ∈ Finset.Icc U_lo U_hi, ∑ π ∈ Uset u, Zraw π) =
                ∑ u ∈ Finset.Icc U_lo U_hi, ∑ π ∈ Uset u,
                  ((1 / (p : ℝ)) * ∑ θ : ZMod p,
                    Real.exp (- zFourierExp (c_R / Real.pi ^ 2)
                      (subseqU aR u (I_of π)) (subseqU bR u (I'_of π)) θ)) := by
              apply Finset.sum_congr rfl; intro u _
              apply Finset.sum_congr rfl; intro π hπ
              have hu_eq : (I_of π).card = u := (Finset.mem_filter.mp hπ).2
              dsimp only [Zraw]
              apply congrArg ((1 / (p : ℝ)) * ·)
              apply Finset.sum_congr rfl; intro θ _
              rw [zFourierExp_subseqU_cast (c_R / Real.pi ^ 2) aR bR (I_of π) (I'_of π) hu_eq θ]
            linarith
          have hu_bound : ∀ u ∈ Finset.Icc U_lo U_hi,
              (1 / (Nat.factorial n : ℝ)) *
                (∑ π ∈ Uset u,
                  ((1 / (p : ℝ)) * ∑ θ : ZMod p,
                    Real.exp (- zFourierExp (c_R / Real.pi ^ 2)
                      (subseqU aR u (I_of π)) (subseqU bR u (I'_of π)) θ))) ≤
              ((Uset u).card : ℝ) / (Nat.factorial n : ℝ) * ((1 + ε) * L_q q) := by
            intro u huIcc
            have hu_lo : U_lo ≤ u := (Finset.mem_Icc.mp huIcc).1
            have hu_hi : u ≤ U_hi := (Finset.mem_Icc.mp huIcc).2
            by_cases hUne : (Uset u).Nonempty
            · have huvc : u ≤ vc := le_trans hu_hi (min_le_left _ _)
              have huud : u ≤ ud := le_trans hu_hi (min_le_right _ _)
              have hun : u ≤ n := le_trans huvc (by simpa [vc] using Finset.card_le_univ J)
              have htau_q : τ ≤ (vc : ℝ) * (ud : ℝ) := hS_tau q
              have hu_ge_div : (vc : ℝ) * (ud : ℝ) / (2 * (n : ℝ)) < (u : ℝ) := by
                have h1 := Nat.lt_floor_add_one ((vc : ℝ) * (ud : ℝ) / (2 * (n : ℝ)))
                have h2 : (U_lo : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_lo
                have hUlo_eq : (U_lo : ℝ) = ((Nat.floor ((vc : ℝ) * (ud : ℝ) / (2 * (n : ℝ))) : ℕ) : ℝ) + 1 := by
                  dsimp [U_lo, skelTlow]; push_cast; rfl
                linarith
              have hu_tail : M_tail * (Real.log (n : ℝ)) ^ 3 ≤ (u : ℝ) := by
                have h1 : (2 * M_tail) * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 ≤ (vc : ℝ) * (ud : ℝ) := by
                  have hC := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hC0_tail hnR.le) (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 3)
                  dsimp only [τ] at htau_q
                  linarith
                have h2 : M_tail * (Real.log (n : ℝ)) ^ 3 ≤ (vc : ℝ) * (ud : ℝ) / (2 * (n : ℝ)) := by
                  rw [le_div_iff₀ (by positivity)]
                  linarith
                linarith
              have hu_ge_U0 : U0 ≤ u := by
                have hM_ge : (U0 : ℝ) ≤ C0 / 2 * (Real.log (n : ℝ)) ^ 3 := by
                  have h1 : (U0 : ℝ) * 1 ≤ (C0 / 2) * (Real.log (n : ℝ)) ^ 3 :=
                    mul_le_mul (by linarith [hC0_U0]) hlog_cube_ge1 (by norm_num) (by linarith)
                  linarith
                have hdiv : C0 / 2 * (Real.log (n : ℝ)) ^ 3 ≤ (vc : ℝ) * (ud : ℝ) / (2 * (n : ℝ)) := by
                  rw [le_div_iff₀ (by positivity)]
                  dsimp only [τ] at htau_q
                  linarith
                have hlt : (U0 : ℝ) < (u : ℝ) := by linarith
                have hltN : U0 < u := by exact_mod_cast hlt
                omega
              have hu2 : 2 ≤ u := by omega
              let g : Finset (Fin n) → Finset (Fin n) → ℝ := fun I I' =>
                (1 / (p : ℝ)) * ∑ θ : ZMod p,
                  Real.exp (- zFourierExp (c_R / Real.pi ^ 2)
                    (subseqU aR u I) (subseqU bR u I') θ)
              have havg := (avg_perm_skel_block_eq (n := n) (u := u) J K g).2 hUne
              have hpull := avg_twoSided_fourier_le_H (p := p) (n := n) (u := u)
                (vc := vc) (ud := ud) (rA := rA) (rB := rB) (mA := mA) (mB := mB)
                c_R hcR hu2 huvc huud (by omega) (by omega) hmA1 hmB1 hvc_eq hud_eq
                J K rfl rfl aP bP Ap Bp eJ eK fA fB hfA_fib hfB_fib haP_eq hbP_eq
              have hsumH := zHExp2_sum_bound (p := p) (n := n) (rA := rA) (rB := rB)
                hp2 hp8 κ hκ Ap Bp hAp_inj hBp_inj u hu2 hrA2 hrB2 hrAn hrBn hun hn3
                N0 L0 Ω hN0 hL0 hΩ hgood hu_tail
                (fun _ _ => by rw [hrA_eq, hrB_eq]; exact (hp_pmin_q q).1)
                (fun _ _ => by rw [hrA_eq, hrB_eq]; exact (hp_pmin_q q).2)
              have hrA_pos : (0 : ℝ) < (rA : ℝ) := by exact_mod_cast (by omega : 0 < rA)
              have hrB_pos : (0 : ℝ) < (rB : ℝ) := by exact_mod_cast (by omega : 0 < rB)
              have huR_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
              have hmA_pos : (0 : ℝ) < (mA : ℝ) := by exact_mod_cast (by omega : 0 < mA)
              have hmB_pos : (0 : ℝ) < (mB : ℝ) := by exact_mod_cast (by omega : 0 < mB)
              have hvc_pos : (0 : ℝ) < (vc : ℝ) := by
                rw [hvc_eq]; push_cast; exact mul_pos hmA_pos hrA_pos
              have hud_pos : (0 : ℝ) < (ud : ℝ) := by
                rw [hud_eq]; push_cast; exact mul_pos hmB_pos hrB_pos
              have hpw_eq : pairWeight a b (eS q).val =
                  (rA : ℝ) ^ 2 * (rB : ℝ) ^ 2 * ((vc : ℝ) * (ud : ℝ)) := by
                rw [pairWeight_eq_card_mul_four a b hc_q hd_q]
                have hvc_c : ((dyadicJ a c_q).card : ℝ) = (vc : ℝ) := rfl
                have hud_c : ((dyadicJ b d_q).card : ℝ) = (ud : ℝ) := rfl
                have h4eq : (4 : ℝ) ^ (c_q + d_q) = (rA : ℝ) ^ 2 * (rB : ℝ) ^ 2 := by
                  have h2c : (rA : ℝ) = (2 : ℝ) ^ c_q := by rw [hrA_eq]; push_cast; rfl
                  have h2d : (rB : ℝ) = (2 : ℝ) ^ d_q := by rw [hrB_eq]; push_cast; rfl
                  rw [h2c, h2d, pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul,
                    ← pow_mul, ← pow_mul, mul_comm 2 c_q, mul_comm 2 d_q]
                rw [hvc_c, hud_c, h4eq]
                ring
              have hsqrt_pw : Real.sqrt (pairWeight a b (eS q).val) =
                  (rA : ℝ) * (rB : ℝ) * Real.sqrt ((vc : ℝ) * (ud : ℝ)) := by
                rw [hpw_eq, show (rA : ℝ) ^ 2 * (rB : ℝ) ^ 2 * ((vc : ℝ) * (ud : ℝ)) =
                    ((rA : ℝ) * (rB : ℝ)) ^ 2 * ((vc : ℝ) * (ud : ℝ)) by ring,
                  Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
              have hsqrt_u : Real.sqrt ((vc : ℝ) * (ud : ℝ)) / Real.sqrt (2 * (n : ℝ)) ≤
                  Real.sqrt (u : ℝ) := by
                rw [← Real.sqrt_div (by positivity)]
                exact Real.sqrt_le_sqrt hu_ge_div.le
              have hCII_le : C_II / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) ≤ L_q q := by
                dsimp only [L_q]
                rw [hsqrt_pw]
                have hden1 : (rA : ℝ) * (rB : ℝ) * (Real.sqrt ((vc : ℝ) * (ud : ℝ)) / Real.sqrt (2 * (n : ℝ))) ≤
                    (rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ) :=
                  mul_le_mul_of_nonneg_left hsqrt_u (by positivity)
                have hden_pos1 : 0 < (rA : ℝ) * (rB : ℝ) *
                    (Real.sqrt ((vc : ℝ) * (ud : ℝ)) / Real.sqrt (2 * (n : ℝ))) :=
                  mul_pos (by positivity) (div_pos (Real.sqrt_pos.mpr (by positivity))
                    (Real.sqrt_pos.mpr (by positivity)))
                have hdiv := div_le_div_of_nonneg_left hC_II_pos.le hden_pos1 hden1
                have heq : C_II / ((rA : ℝ) * (rB : ℝ) *
                    (Real.sqrt ((vc : ℝ) * (ud : ℝ)) / Real.sqrt (2 * (n : ℝ)))) =
                    C_II * Real.sqrt (2 * (n : ℝ)) /
                      ((rA : ℝ) * (rB : ℝ) * Real.sqrt ((vc : ℝ) * (ud : ℝ))) := by
                  have hs1 : Real.sqrt (2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
                  have hs2 : Real.sqrt ((vc : ℝ) * (ud : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
                  field_simp [hrA_pos.ne', hrB_pos.ne', hs1, hs2]
                rwa [heq] at hdiv
              have hcomb : C_II / ((rA : ℝ) * (rB : ℝ) * Real.sqrt (u : ℝ)) + C_err / (p : ℝ) ≤
                  (1 + ε) * L_q q := by
                have hε_eq : L_q q + ε * L_q q = (1 + ε) * L_q q := by ring
                linarith [hCII_le, hCerr_div_le q, hε_eq]
              have hmul_U : ((Uset u).card : ℝ) / (Nat.factorial n : ℝ) *
                  ((1 / ((Nat.choose vc u : ℝ) * (Nat.choose ud u : ℝ))) *
                    ∑ I ∈ J.powersetCard u, ∑ I' ∈ K.powersetCard u, g I I') ≤
                  ((Uset u).card : ℝ) / (Nat.factorial n : ℝ) * ((1 + ε) * L_q q) :=
                mul_le_mul_of_nonneg_left (le_trans (le_trans hpull hsumH) hcomb) (by positivity)
              dsimp only [g, Uset, I_of, I'_of, vc, ud] at havg hmul_U ⊢
              rw [havg]
              exact hmul_U
            · have hUe : Uset u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUne
              simp [hUe]
          have hsum_Uset : (∑ u ∈ Finset.Icc U_lo U_hi, ((Uset u).card : ℝ) / (Nat.factorial n : ℝ)) ≤ 1 := by
            have hdisj : ∀ u ∈ Finset.Icc U_lo U_hi, ∀ u' ∈ Finset.Icc U_lo U_hi,
                u ≠ u' → Disjoint (Uset u) (Uset u') := by
              intro u _ u' _ huu'
              rw [Finset.disjoint_left]
              intro π h1 h2
              exact huu' ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            have hcard_le : (∑ u ∈ Finset.Icc U_lo U_hi, (Uset u).card) ≤
                (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
              rw [← Finset.card_biUnion hdisj]
              exact Finset.card_le_univ _
            have hcardR : (∑ u ∈ Finset.Icc U_lo U_hi, ((Uset u).card : ℝ)) ≤ (Nat.factorial n : ℝ) := by
              have h1 : ((∑ u ∈ Finset.Icc U_lo U_hi, (Uset u).card : ℕ) : ℝ) ≤
                  ((Finset.univ : Finset (Equiv.Perm (Fin n))).card : ℝ) := by exact_mod_cast hcard_le
              simpa [Fintype.card_perm, Fintype.card_fin] using h1
            rw [← Finset.sum_div]
            exact (div_le_one hfacpos).mpr hcardR
          calc (1 / (Nat.factorial n : ℝ)) * (∑ π ∈ Gset, Ztilde π q)
              ≤ (1 / (Nat.factorial n : ℝ)) *
                  ∑ u ∈ Finset.Icc U_lo U_hi, ∑ π ∈ Uset u,
                    ((1 / (p : ℝ)) * ∑ θ : ZMod p,
                      Real.exp (- zFourierExp (c_R / Real.pi ^ 2)
                        (subseqU aR u (I_of π)) (subseqU bR u (I'_of π)) θ)) :=
                  mul_le_mul_of_nonneg_left hG_split (by positivity)
            _ = ∑ u ∈ Finset.Icc U_lo U_hi,
                  (1 / (Nat.factorial n : ℝ)) * ∑ π ∈ Uset u,
                    ((1 / (p : ℝ)) * ∑ θ : ZMod p,
                      Real.exp (- zFourierExp (c_R / Real.pi ^ 2)
                        (subseqU aR u (I_of π)) (subseqU bR u (I'_of π)) θ)) := by
                  rw [Finset.mul_sum]
            _ ≤ ∑ u ∈ Finset.Icc U_lo U_hi,
                  ((Uset u).card : ℝ) / (Nat.factorial n : ℝ) * ((1 + ε) * L_q q) :=
                  Finset.sum_le_sum hu_bound
            _ = (∑ u ∈ Finset.Icc U_lo U_hi, ((Uset u).card : ℝ) / (Nat.factorial n : ℝ)) *
                  ((1 + ε) * L_q q) := by rw [← Finset.sum_mul]
            _ ≤ 1 * ((1 + ε) * L_q q) :=
                  mul_le_mul_of_nonneg_right hsum_Uset (by positivity)
            _ = (1 + ε) * L_q q := one_mul _
        have hmono := aggFun_mono (Finset.univ : Finset (Fin m))
          (fun q => (1 / (Nat.factorial n : ℝ)) * ∑ π ∈ Gset, Ztilde π q)
          (fun q => (1 + ε) * L_q q)
          ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
          (fun q _ => by
            obtain ⟨π0, hπ0⟩ := hGne
            have h1 : Ztilde π0 q ≤ ∑ π ∈ Gset, Ztilde π q :=
              Finset.single_le_sum (fun π _ => (hZpos π q).le) hπ0
            exact mul_pos (by positivity) (lt_of_lt_of_le (hZpos π0 q) h1))
          (fun q _ => hZavg_q q)
        have hagg_smul := aggFun_smul (Finset.univ : Finset (Fin m))
          ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ L_q (fun q _ => hLq_pos q) (1 + ε) (by linarith)
        have hagg_const := aggFun_const_div_sqrt_sum hm_pos
          (fun q => pairWeight a b (eS q).val) hw_pos (C_II * Real.sqrt (2 * (n : ℝ))) (by positivity)
        have hchain : (1 / (Nat.factorial n : ℝ)) * (∑ π ∈ Gset, skelQ a b S eS π) ≤
            M0 + η := by
          calc (1 / (Nat.factorial n : ℝ)) * (∑ π ∈ Gset, skelQ a b S eS π)
              ≤ C_Ren * ((Gset.card : ℝ) / (Nat.factorial n : ℝ)) *
                  aggFun (Finset.univ : Finset (Fin m))
                    (fun q => ∑ π : Equiv.Perm (Fin n), pπ π * Ztilde π q) := hLHS_sum
            _ = C_Ren * aggFun (Finset.univ : Finset (Fin m))
                  (fun q => (1 / (Nat.factorial n : ℝ)) * ∑ π ∈ Gset, Ztilde π q) := by
                  rw [mul_assoc, hsmul_G]
            _ ≤ C_Ren * aggFun (Finset.univ : Finset (Fin m)) (fun q => (1 + ε) * L_q q) :=
                  mul_le_mul_of_nonneg_left hmono hC_Ren_pos.le
            _ = C_Ren * ((1 + ε) * aggFun (Finset.univ : Finset (Fin m)) L_q) := by
                  rw [hagg_smul]
            _ = C_Ren * ((1 + ε) * (C_II * Real.sqrt (2 * (n : ℝ)) /
                  Real.sqrt (∑ q : Fin m, pairWeight a b (eS q).val))) := by
                  rw [hagg_const]
            _ = (1 + ε) * M0 := by dsimp only [M0]; ring
            _ = M0 + η := by dsimp only [ε]; field_simp [hM0_pos.ne']
        exact hchain
      · have hGe : Gset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hGne
        rw [hGe, Finset.sum_empty, mul_zero]
        positivity
    -- Combine good and bad bounds
    have hsqrt_pw_gt : (3 / (8 * Real.sqrt 2)) * Real.sqrt (multisetM a * multisetM b) ≤
        Real.sqrt (∑ q : Fin m, pairWeight a b (eS q).val) := by
      have h1 : (9 / 128 : ℝ) * (multisetM a * multisetM b) ≤
          ∑ q : Fin m, pairWeight a b (eS q).val := hsum_pair_gt.le
      have h2 := Real.sqrt_le_sqrt h1
      have h9 : (9 / 128 : ℝ) = (3 / (8 * Real.sqrt 2)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [h9, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h2
      exact h2
    have hgood_final :
        C_Ren * C_II * Real.sqrt (2 * (n : ℝ)) /
          Real.sqrt (∑ q : Fin m, pairWeight a b (eS q).val) ≤
          (16 / 3) * C_Ren * C_II * Real.sqrt (n : ℝ) /
            Real.sqrt (multisetM a * multisetM b) := by
      have hden_pos1 : 0 < (3 / (8 * Real.sqrt 2)) * Real.sqrt (multisetM a * multisetM b) := by
        positivity
      have h1 := div_le_div_of_nonneg_left
        (by positivity : 0 ≤ C_Ren * C_II * Real.sqrt (2 * (n : ℝ))) hden_pos1 hsqrt_pw_gt
      have hr2 : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
        Real.sqrt_mul (by norm_num) _
      have heq : C_Ren * C_II * (Real.sqrt 2 * Real.sqrt (n : ℝ)) /
          ((3 / (8 * Real.sqrt 2)) * Real.sqrt (multisetM a * multisetM b)) =
          (16 / 3) * C_Ren * C_II * Real.sqrt (n : ℝ) /
            Real.sqrt (multisetM a * multisetM b) := by
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs2, hsqrtM_pos.ne']
        rw [Real.sq_sqrt (by norm_num)]
        ring
      rw [hr2] at h1 ⊢
      rw [heq] at h1
      exact h1
    have hcomb : permAtomProb a b x ≤
        ((16 / 3) * C_Ren * C_II + 1) * Real.sqrt (n : ℝ) /
          Real.sqrt (multisetM a * multisetM b) := by
      have hsum_rhs : (16 / 3) * C_Ren * C_II * Real.sqrt (n : ℝ) /
            Real.sqrt (multisetM a * multisetM b) +
            Real.sqrt (n : ℝ) / Real.sqrt (multisetM a * multisetM b) =
          ((16 / 3) * C_Ren * C_II + 1) * Real.sqrt (n : ℝ) /
            Real.sqrt (multisetM a * multisetM b) := by ring
      linarith [havg_skel, hsplit_skel, hgood_bound, hbad_bound, hgood_final, hsum_rhs]
    exact hcomb

/-- Direct Zero-Log HPZ Theorem 1.3 (eliminating the `(log n)^2` factor from HPZ Thm. 1.3
    for all `ε > 0` and all real multisets `a, b` with `M(a) * M(b) ≥ n^(3 + ε)`). -/
theorem theorem_zero_log_hpz13_eps_real :
    ∀ (ε : ℝ), 0 < ε →
      ∃ C_eps : ℝ, 0 < C_eps ∧
        ∀ (n : ℕ), 2 ≤ n →
          ∀ (a b : Fin n → ℝ),
            ((n : ℝ) ^ (3 + ε)) ≤ multisetM a * multisetM b →
            ∀ (x : ℝ),
              permAtomProb a b x ≤
                C_eps * Real.sqrt (n : ℝ) / Real.sqrt (multisetM a * multisetM b) := by
  classical
  intro ε hε
  obtain ⟨C_star, C_abs, hC_star_pos, hC_abs_pos, hpoly⟩ :=
    theorem_zero_log_hpz13_polylog_threshold_real
  let δ : ℝ := ε / 9
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let C9 : ℝ := C_star ^ (1 / 9 : ℝ)
  have hC9 : 0 < C9 := Real.rpow_pos_of_pos hC_star_pos _
  obtain ⟨Nε, hNε1, hlog_dom⟩ := exists_nat_rpow_ge_mul_log hδ hC9
  let C_eps : ℝ := max C_abs ((Nε : ℝ) ^ 3)
  have hC_eps_pos : 0 < C_eps := lt_of_lt_of_le hC_abs_pos (le_max_left _ _)
  refine ⟨C_eps, hC_eps_pos, ?_⟩
  intro n hn2 a b hM x
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  by_cases hN : Nε ≤ n
  · have hlog_le : C9 * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := hlog_dom n hN
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1R
    have hpow9 := pow_le_pow_left₀ (mul_nonneg hC9.le hlog_nn) hlog_le 9
    have hLHS : (C9 * Real.log (n : ℝ)) ^ 9 = C_star * (Real.log (n : ℝ)) ^ 9 := by
      rw [mul_pow]
      congr 1
      dsimp only [C9]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC_star_pos.le]
      norm_num
    have hRHS : ((n : ℝ) ^ δ) ^ 9 = (n : ℝ) ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
      dsimp only [δ]
      ring_nf
    rw [hLHS, hRHS] at hpow9
    have hthr : C_star * (n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 9 ≤ multisetM a * multisetM b := by
      have h1 : C_star * (n : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 9 =
          (n : ℝ) ^ 3 * (C_star * (Real.log (n : ℝ)) ^ 9) := by ring
      have h2 : (n : ℝ) ^ 3 * (C_star * (Real.log (n : ℝ)) ^ 9) ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left hpow9 (by positivity)
      have h3 : (n : ℝ) ^ 3 * (n : ℝ) ^ ε = (n : ℝ) ^ (3 + ε) := by
        rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hnR]
        norm_num
      linarith
    have hbd := hpoly n hn2 a b hthr x
    have hC_le : C_abs ≤ C_eps := le_max_left _ _
    have hsqrtM_nn : 0 ≤ Real.sqrt (multisetM a * multisetM b) := Real.sqrt_nonneg _
    have hmono : C_abs * Real.sqrt (n : ℝ) / Real.sqrt (multisetM a * multisetM b) ≤
        C_eps * Real.sqrt (n : ℝ) / Real.sqrt (multisetM a * multisetM b) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _)) hsqrtM_nn
    exact le_trans hbd hmono
  · have hn_lt : n ≤ Nε := by omega
    have hn_le_N : (n : ℝ) ≤ (Nε : ℝ) := by exact_mod_cast hn_lt
    have hMa : multisetM a ≤ (n : ℝ) ^ 3 := multisetM_le_cube a
    have hMb : multisetM b ≤ (n : ℝ) ^ 3 := multisetM_le_cube b
    have hM_le : multisetM a * multisetM b ≤ ((Nε : ℝ) ^ 3) ^ 2 := by
      have hn3_le : (n : ℝ) ^ 3 ≤ (Nε : ℝ) ^ 3 := pow_le_pow_left₀ hnR.le hn_le_N 3
      calc multisetM a * multisetM b ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 3 :=
            mul_le_mul hMa hMb (multisetM_nonneg b) (by positivity)
        _ ≤ (Nε : ℝ) ^ 3 * (Nε : ℝ) ^ 3 := mul_le_mul hn3_le hn3_le (by positivity) (by positivity)
        _ = ((Nε : ℝ) ^ 3) ^ 2 := by ring
    have hsqrt_le : Real.sqrt (multisetM a * multisetM b) ≤ (Nε : ℝ) ^ 3 := by
      have h1 := Real.sqrt_le_sqrt hM_le
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hM_pos : 0 < multisetM a * multisetM b := by
      have h1 : 0 < (n : ℝ) ^ (3 + ε) := Real.rpow_pos_of_pos hnR _
      linarith
    have hsqrtM_pos : 0 < Real.sqrt (multisetM a * multisetM b) := Real.sqrt_pos.mpr hM_pos
    have hsqrt_n_ge1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn1R
    have hN3_le : (Nε : ℝ) ^ 3 ≤ C_eps := le_max_right _ _
    have h1 : permAtomProb a b x ≤ 1 := permAtomProb_le_one a b x
    have h2 : 1 ≤ (Nε : ℝ) ^ 3 * 1 / Real.sqrt (multisetM a * multisetM b) := by
      rw [mul_one, le_div_iff₀ hsqrtM_pos, one_mul]
      exact hsqrt_le
    have h3 : (Nε : ℝ) ^ 3 * 1 / Real.sqrt (multisetM a * multisetM b) ≤
        C_eps * Real.sqrt (n : ℝ) / Real.sqrt (multisetM a * multisetM b) := by
      apply div_le_div_of_nonneg_right _ hsqrtM_pos.le
      exact mul_le_mul hN3_le hsqrt_n_ge1 zero_le_one (by positivity)
    linarith

end

end PermAnticoncentration
