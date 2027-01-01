module

public import PermAnticoncentration.Target1_AP_ZeroLog_Pure3
public import PermAnticoncentration.RudnevAxiom
public import PermAnticoncentration.SplittingPrime

@[expose] public section

open scoped BigOperators
open scoped Classical

namespace PermAnticoncentration
noncomputable section

set_option maxHeartbeats 400000

lemma one_sub_normSq_avg_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : 0 < Fintype.card ι) (w : ι → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    1 - ‖(1 / (Fintype.card ι : ℂ)) * ∑ i, w i‖ ^ 2 =
      (1 / (2 * (Fintype.card ι : ℝ) ^ 2)) * ∑ i, ∑ j, ‖w i - w j‖ ^ 2 := by
  classical
  let N : ℕ := Fintype.card ι
  let NR : ℝ := (N : ℝ)
  let NC : ℂ := (N : ℂ)
  have hNRpos : 0 < NR := by
    dsimp [NR, N]
    exact_mod_cast hN
  have hNCne : NC ≠ 0 := by
    dsimp [NC, N]
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  let S : ℂ := ∑ i, w i
  let avg : ℂ := (1 / NC) * S
  let A : ℝ := ∑ i : ι, ∑ j : ι, (w i * (starRingEnd ℂ) (w j)).re
  have hnorm : ‖avg‖ ^ 2 = (1 / NR ^ 2) * A := by
    have h1 : ‖avg‖ ^ 2 = (avg * (starRingEnd ℂ) avg).re := by
      have h := Complex.mul_conj' avg
      have h2 : (avg * (starRingEnd ℂ) avg).re = ‖avg‖ ^ 2 := by
        rw [h]
        norm_cast
      exact h2.symm
    have hconj : (starRingEnd ℂ) avg = (1 / NC) * ∑ j, (starRingEnd ℂ) (w j) := by
      dsimp [avg, S]
      rw [map_mul, map_sum]
      have hscalar : (starRingEnd ℂ) (1 / NC) = 1 / NC := by
        have : (1 / NC) = (((1 : ℝ) / NR : ℝ) : ℂ) := by
          dsimp [NC, NR]; push_cast; ring
        rw [this]
        exact Complex.conj_ofReal _
      rw [hscalar]
    have hprod : avg * (starRingEnd ℂ) avg =
        ((((1 / NR ^ 2) : ℝ) : ℝ) : ℂ) * ∑ i, ∑ j, w i * (starRingEnd ℂ) (w j) := by
      have hcoef : (1 / NC) * (1 / NC) = (((1 / NR ^ 2) : ℝ) : ℂ) := by
        dsimp [NC, NR]
        push_cast
        field_simp
      dsimp [avg, S]
      rw [hconj]
      calc (1 / NC * ∑ i, w i) * (1 / NC * ∑ j, (starRingEnd ℂ) (w j))
          = (1 / NC * (1 / NC)) * ((∑ i, w i) * (∑ j, (starRingEnd ℂ) (w j))) := by ring
        _ = (1 / NC * (1 / NC)) * (∑ i, ∑ j, w i * (starRingEnd ℂ) (w j)) := by
              rw [Finset.sum_mul_sum]
        _ = ((((1 / NR ^ 2) : ℝ) : ℝ) : ℂ) * ∑ i, ∑ j, w i * (starRingEnd ℂ) (w j) := by
              rw [hcoef]
    rw [h1, hprod]
    rw [Complex.re_ofReal_mul]
    congr 1
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.re_sum]
  have hdiff : ∀ i j : ι, ‖w i - w j‖ ^ 2 = 2 - 2 * (w i * (starRingEnd ℂ) (w j)).re := by
    intro i j
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    have hi : Complex.normSq (w i) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hw i]; norm_num
    have hj : Complex.normSq (w j) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hw j]; norm_num
    rw [hi, hj]
    ring
  have hsum_diff : (∑ i : ι, ∑ j : ι, ‖w i - w j‖ ^ 2) = 2 * NR ^ 2 - 2 * A := by
    have h1 : (∑ i : ι, ∑ j : ι, ‖w i - w j‖ ^ 2) =
        ∑ i : ι, ∑ j : ι, (2 - 2 * (w i * (starRingEnd ℂ) (w j)).re) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      exact hdiff i j
    rw [h1]
    have h2 : (∑ i : ι, ∑ j : ι, (2 - 2 * (w i * (starRingEnd ℂ) (w j)).re)) =
        (∑ i : ι, ∑ _j : ι, (2 : ℝ)) - (∑ i : ι, ∑ j : ι, 2 * (w i * (starRingEnd ℂ) (w j)).re) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_sub_distrib]
    rw [h2]
    have hcard : (∑ i : ι, ∑ _j : ι, (2 : ℝ)) = 2 * NR ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [NR, N]
      ring
    have hA : (∑ i : ι, ∑ j : ι, 2 * (w i * (starRingEnd ℂ) (w j)).re) = 2 * A := by
      dsimp [A]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    rw [hcard, hA]
  rw [hnorm, hsum_diff]
  field_simp [hNRpos.ne']
  ring

private lemma sqrt_scaled_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : 0 < Fintype.card ι) (w : ι → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    Real.sqrt (1 - ‖(1 / (Fintype.card ι : ℂ)) * ∑ i, w i‖ ^ 2) =
      Real.sqrt (∑ i : ι, ∑ j : ι, ‖w i - w j‖ ^ 2) /
        (Real.sqrt 2 * (Fintype.card ι : ℝ)) := by
  let N : ℕ := Fintype.card ι
  let NR : ℝ := (N : ℝ)
  have hNRpos : 0 < NR := by
    dsimp [NR, N]; exact_mod_cast hN
  have hident := one_sub_normSq_avg_eq hN w hw
  rw [hident]
  set S : ℝ := ∑ i : ι, ∑ j : ι, ‖w i - w j‖ ^ 2 with hS
  have hSnn : 0 ≤ S := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    positivity
  have hrnn : 0 ≤ Real.sqrt S / (Real.sqrt 2 * NR) := by positivity
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) hrnn]
  rw [div_pow, mul_pow, Real.sq_sqrt hSnn, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  dsimp [NR, N]
  field_simp [hNRpos.ne']

private lemma avg_dist_subadd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : 0 < Fintype.card ι)
    (u v : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    Real.sqrt (1 - ‖(1 / (Fintype.card ι : ℂ)) * ∑ i, u i * v i‖ ^ 2) ≤
      Real.sqrt (1 - ‖(1 / (Fintype.card ι : ℂ)) * ∑ i, u i‖ ^ 2) +
        Real.sqrt (1 - ‖(1 / (Fintype.card ι : ℂ)) * ∑ i, v i‖ ^ 2) := by
  classical
  let N : ℕ := Fintype.card ι
  let NR : ℝ := (N : ℝ)
  have hNRpos : 0 < NR := by dsimp [NR, N]; exact_mod_cast hN
  let w : ι → ℂ := fun i => u i * v i
  have hw : ∀ i, ‖w i‖ = 1 := by
    intro i; dsimp [w]; rw [norm_mul, hu i, hv i, one_mul]
  rw [sqrt_scaled_identity hN w hw, sqrt_scaled_identity hN u hu, sqrt_scaled_identity hN v hv]
  let a : ι → ι → ℝ := fun i j => ‖u i - u j‖
  let b : ι → ι → ℝ := fun i j => ‖v i - v j‖
  let c : ι → ι → ℝ := fun i j => ‖w i - w j‖
  let A2 : ℝ := ∑ i, ∑ j, a i j ^ 2
  let B2 : ℝ := ∑ i, ∑ j, b i j ^ 2
  let C2 : ℝ := ∑ i, ∑ j, c i j ^ 2
  have hAnn : 0 ≤ A2 := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _; positivity
  have hBnn : 0 ≤ B2 := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _; positivity
  have hpoint : ∀ i j, c i j ≤ a i j + b i j := by
    intro i j
    dsimp [c, a, b, w]
    have hdecomp : u i * v i - u j * v j = (u i - u j) * v i + u j * (v i - v j) := by ring
    rw [hdecomp]
    calc ‖(u i - u j) * v i + u j * (v i - v j)‖
        ≤ ‖(u i - u j) * v i‖ + ‖u j * (v i - v j)‖ := norm_add_le _ _
      _ = ‖u i - u j‖ * ‖v i‖ + ‖u j‖ * ‖v i - v j‖ := by rw [norm_mul, norm_mul]
      _ = ‖u i - u j‖ + ‖v i - v j‖ := by rw [hv i, hu j]; ring
  have hC_le : C2 ≤ ∑ i, ∑ j, (a i j + b i j) ^ 2 := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    exact pow_le_pow_left₀ (norm_nonneg _) (hpoint i j) 2
  have hexpand : (∑ i, ∑ j, (a i j + b i j) ^ 2) =
      A2 + B2 + 2 * ∑ i, ∑ j, a i j * b i j := by
    have h1 : ∀ i j, (a i j + b i j) ^ 2 = a i j ^ 2 + b i j ^ 2 + 2 * a i j * b i j := by
      intro i j; ring
    simp_rw [h1]
    have hsplit : (∑ i, ∑ j, (a i j ^ 2 + b i j ^ 2 + 2 * a i j * b i j)) =
        (∑ i, ∑ j, a i j ^ 2) + (∑ i, ∑ j, b i j ^ 2) + (∑ i, ∑ j, 2 * a i j * b i j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [hsplit]
    have h2 : (∑ i, ∑ j, 2 * a i j * b i j) = 2 * ∑ i, ∑ j, a i j * b i j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [h2]
  have hCS : (∑ i, ∑ j, a i j * b i j) ≤ Real.sqrt A2 * Real.sqrt B2 := by
    have hsq : ((∑ i, ∑ j, a i j * b i j)) ^ 2 ≤ A2 * B2 := by
      let f : ι × ι → ℝ := fun p => a p.1 p.2
      let g : ι × ι → ℝ := fun p => b p.1 p.2
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι)) f g
      have hsum : (∑ p : ι × ι, f p * g p) = ∑ i, ∑ j, a i j * b i j := by
        rw [Fintype.sum_prod_type]
      have hf : (∑ p : ι × ι, f p ^ 2) = A2 := by
        rw [Fintype.sum_prod_type]
      have hg : (∑ p : ι × ι, g p ^ 2) = B2 := by
        rw [Fintype.sum_prod_type]
      rwa [hsum, hf, hg] at h
    have hnn : 0 ≤ ∑ i, ∑ j, a i j * b i j := by
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      positivity
    have := Real.le_sqrt_of_sq_le (x := ∑ i, ∑ j, a i j * b i j) (y := A2 * B2) hsq
    rwa [Real.sqrt_mul hAnn B2] at this
  have hC_le2 : C2 ≤ (Real.sqrt A2 + Real.sqrt B2) ^ 2 := by
    calc C2 ≤ A2 + B2 + 2 * ∑ i, ∑ j, a i j * b i j := by
          calc C2 ≤ ∑ i, ∑ j, (a i j + b i j) ^ 2 := hC_le
            _ = A2 + B2 + 2 * ∑ i, ∑ j, a i j * b i j := hexpand
      _ ≤ A2 + B2 + 2 * (Real.sqrt A2 * Real.sqrt B2) := by
          have := hCS; linarith
      _ = (Real.sqrt A2 + Real.sqrt B2) ^ 2 := by
          have hA := Real.sq_sqrt hAnn
          have hB := Real.sq_sqrt hBnn
          nlinarith
  have hsqrt_le : Real.sqrt C2 ≤ Real.sqrt A2 + Real.sqrt B2 := by
    have h := Real.sqrt_le_sqrt hC_le2
    rwa [Real.sqrt_sq (by positivity)] at h
  calc Real.sqrt C2 / (Real.sqrt 2 * NR)
      ≤ (Real.sqrt A2 + Real.sqrt B2) / (Real.sqrt 2 * NR) := by
        apply div_le_div_of_nonneg_right hsqrt_le (by positivity)
    _ = Real.sqrt A2 / (Real.sqrt 2 * NR) + Real.sqrt B2 / (Real.sqrt 2 * NR) := by
        rw [add_div]

def charFp {p n : ℕ} (A : Fin n → ZMod p) (ξ : ZMod p) : ℂ :=
  (1 / (n : ℂ)) * ∑ i : Fin n,
    Complex.exp (2 * Real.pi * Complex.I * ((A i * ξ).val : ℂ) / (p : ℂ))

def distFp {p n : ℕ} (A : Fin n → ZMod p) (ξ : ZMod p) : ℝ :=
  Real.sqrt (1 - ‖charFp A ξ‖ ^ 2)

def ballFp {p n : ℕ} [NeZero p] (A : Fin n → ZMod p) (r : ℝ) : Finset (ZMod p) :=
  Finset.univ.filter (fun ξ => distFp A ξ ≤ r)

def hitSetFp {p : ℕ} [NeZero p] (V : Finset (ZMod p)) (α : ℝ) (H : Finset (ZMod p)) :
    Finset (ZMod p) :=
  Finset.univ.filter (fun θ => α * (V.card : ℝ) ≤ ((V.filter (fun v => v * θ ∈ H)).card : ℝ))

def iidAtomProbFp {n ℓ p : ℕ} (A : Fin n → ZMod p) (V : Fin ℓ → ZMod p) (x : ZMod p) : ℝ :=
  ((Finset.univ.filter fun f : Fin ℓ → Fin n => (∑ j : Fin ℓ, V j * A (f j)) = x).card : ℝ) /
    (n : ℝ) ^ ℓ

lemma zExp_nat_div_mod_eq (p a b : ℕ) [NeZero p] (h : a % p = b % p) :
    zExp ((a : ℝ) / (p : ℝ)) = zExp ((b : ℝ) / (p : ℝ)) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hmod : (a : ℤ) % (p : ℤ) = (b : ℤ) % (p : ℤ) := by
    have hcast := congrArg (fun x : ℕ => (x : ℤ)) h
    simpa [Int.natCast_mod] using hcast
  have hsub : ((a : ℤ) - (b : ℤ)) % (p : ℤ) = 0 := by
    rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
  have hdvd : (p : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := Int.dvd_of_emod_eq_zero hsub
  obtain ⟨q, hq⟩ := hdvd
  have hqR : (a : ℝ) - (b : ℝ) = (p : ℝ) * (q : ℝ) := by exact_mod_cast hq
  have hdivR : (a : ℝ) / (p : ℝ) = (b : ℝ) / (p : ℝ) + (q : ℝ) := by
    field_simp [hpR]
    linarith [hqR]
  unfold zExp
  have harg : (((2 * Real.pi * ((a : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * ((b : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) +
        (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hdivR]
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma charFp_eq_zExp {p n : ℕ} [NeZero p] (A : Fin n → ZMod p) (ξ : ZMod p) :
    charFp A ξ =
      (1 / (n : ℂ)) * ∑ i : Fin n,
        zExp ((ξ.val : ℝ) / (p : ℝ) * ((A i).val : ℝ)) := by
  unfold charFp
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hval : (A i * ξ).val % p = ((A i).val * ξ.val) % p := by
    have h1 : (((A i * ξ).val : ℕ) : ZMod p) = A i * ξ := ZMod.natCast_zmod_val _
    have h2 : ((((A i).val * ξ.val : ℕ) : ZMod p)) = A i * ξ := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have heq : (((A i * ξ).val : ℕ) : ZMod p) = ((((A i).val * ξ.val : ℕ) : ZMod p)) := by
      rw [h1, h2]
    have hmod := (ZMod.natCast_eq_natCast_iff' (A i * ξ).val ((A i).val * ξ.val) p).mp heq
    simpa [Nat.mod_eq_of_lt (ZMod.val_lt (A i * ξ))] using hmod
  have hExp := zExp_nat_div_mod_eq p (A i * ξ).val ((A i).val * ξ.val) hval
  have hleft : Complex.exp (2 * Real.pi * Complex.I * ((A i * ξ).val : ℂ) / (p : ℂ)) =
      zExp (((A i * ξ).val : ℝ) / (p : ℝ)) := by
    unfold zExp
    congr 1
    push_cast
    ring
  rw [hleft, hExp]
  congr 1
  push_cast
  ring

lemma zExp_val_add_mul (p : ℕ) [NeZero p] (ξ1 ξ2 : ZMod p) (a : ℕ) :
    zExp (((ξ1 + ξ2).val : ℝ) / (p : ℝ) * (a : ℝ)) =
      zExp ((ξ1.val : ℝ) / (p : ℝ) * (a : ℝ)) *
        zExp ((ξ2.val : ℝ) / (p : ℝ) * (a : ℝ)) := by
  have hleft : zExp (((ξ1 + ξ2).val : ℝ) / (p : ℝ) * (a : ℝ)) =
      zExp ((((ξ1 + ξ2).val * a : ℕ) : ℝ) / (p : ℝ)) := by
    congr 1; push_cast; ring
  have h1 : zExp ((ξ1.val : ℝ) / (p : ℝ) * (a : ℝ)) =
      zExp (((ξ1.val * a : ℕ) : ℝ) / (p : ℝ)) := by
    congr 1; push_cast; ring
  have h2 : zExp ((ξ2.val : ℝ) / (p : ℝ) * (a : ℝ)) =
      zExp (((ξ2.val * a : ℕ) : ℝ) / (p : ℝ)) := by
    congr 1; push_cast; ring
  rw [hleft, h1, h2]
  have hsum : zExp (((ξ1.val * a : ℕ) : ℝ) / (p : ℝ)) *
        zExp (((ξ2.val * a : ℕ) : ℝ) / (p : ℝ)) =
      zExp ((((ξ1.val * a + ξ2.val * a : ℕ)) : ℝ) / (p : ℝ)) := by
    rw [← zExp_add]
    congr 1
    push_cast
    ring
  rw [hsum]
  apply zExp_nat_div_mod_eq
  have hmod : ((ξ1 + ξ2).val * a) % p = ((ξ1.val + ξ2.val) * a) % p := by
    have hcast : ((((ξ1 + ξ2).val : ℕ) : ZMod p)) =
        (((ξ1.val + ξ2.val : ℕ) : ZMod p)) := by
      rw [ZMod.natCast_zmod_val]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hmul : ((((ξ1 + ξ2).val * a : ℕ) : ZMod p)) =
        ((((ξ1.val + ξ2.val) * a : ℕ) : ZMod p)) := by
      push_cast
      rw [hcast]
      push_cast
      ring
    exact (ZMod.natCast_eq_natCast_iff' ((ξ1 + ξ2).val * a) ((ξ1.val + ξ2.val) * a) p).mp hmul
  rw [hmod]
  ring_nf

lemma distFp_subadd {p n : ℕ} [NeZero p] (A : Fin n → ZMod p) (ξ1 ξ2 : ZMod p) :
    distFp A (ξ1 + ξ2) ≤ distFp A ξ1 + distFp A ξ2 := by
  by_cases hn : n = 0
  · subst n
    simp [distFp, charFp]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let u : Fin n → ℂ := fun i => zExp ((ξ1.val : ℝ) / (p : ℝ) * ((A i).val : ℝ))
    let v : Fin n → ℂ := fun i => zExp ((ξ2.val : ℝ) / (p : ℝ) * ((A i).val : ℝ))
    have hu : ∀ i, ‖u i‖ = 1 := by intro i; exact zExp_norm _
    have hv : ∀ i, ‖v i‖ = 1 := by intro i; exact zExp_norm _
    have hchar1 : charFp A ξ1 = (1 / (n : ℂ)) * ∑ i, u i := by
      simpa [u] using charFp_eq_zExp A ξ1
    have hchar2 : charFp A ξ2 = (1 / (n : ℂ)) * ∑ i, v i := by
      simpa [v] using charFp_eq_zExp A ξ2
    have hchar12 : charFp A (ξ1 + ξ2) = (1 / (n : ℂ)) * ∑ i, u i * v i := by
      rw [charFp_eq_zExp]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact zExp_val_add_mul p ξ1 ξ2 ((A i).val)
    have hN : 0 < Fintype.card (Fin n) := by simpa using hnpos
    have h := avg_dist_subadd hN u v hu hv
    rw [Fintype.card_fin] at h
    simpa [distFp, hchar12, hchar1, hchar2] using h

lemma norm_charFp_le_one {p n : ℕ} (A : Fin n → ZMod p) (ξ : ZMod p) :
    ‖charFp A ξ‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    simp [charFp]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hsum : ‖∑ i : Fin n, Complex.exp (2 * Real.pi * Complex.I * ((A i * ξ).val : ℂ) / (p : ℂ))‖ ≤ (n : ℝ) := by
      calc ‖∑ i : Fin n, Complex.exp (2 * Real.pi * Complex.I * ((A i * ξ).val : ℂ) / (p : ℂ))‖
          ≤ ∑ i : Fin n, ‖Complex.exp (2 * Real.pi * Complex.I * ((A i * ξ).val : ℂ) / (p : ℂ))‖ := norm_sum_le _ _
        _ = ∑ _i : Fin n, (1 : ℝ) := by
              apply Finset.sum_congr rfl
              intro i _
              have harg : 2 * Real.pi * Complex.I * ((A i * ξ).val : ℂ) / (p : ℂ) =
                  (((2 * Real.pi * ((A i * ξ).val : ℝ) / (p : ℝ) : ℝ)) : ℂ) * Complex.I := by
                push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
        _ = (n : ℝ) := by simp
    unfold charFp
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    calc ‖(1 / (n : ℂ)) * ∑ i : Fin n, Complex.exp (2 * Real.pi * Complex.I * ((A i * ξ).val : ℂ) / (p : ℂ))‖
        = (1 / (n : ℝ)) * ‖∑ i : Fin n, Complex.exp (2 * Real.pi * Complex.I * ((A i * ξ).val : ℂ) / (p : ℂ))‖ := by
          rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div]
      _ ≤ 1 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_one hnR]
          exact hsum

lemma charFp_zero {p n : ℕ} (hn : 0 < n) (A : Fin n → ZMod p) : charFp A 0 = 1 := by
  unfold charFp
  have hterm : ∀ i : Fin n, Complex.exp (2 * Real.pi * Complex.I * ((A i * (0 : ZMod p)).val : ℂ) / (p : ℂ)) = 1 := by
    intro i
    rw [mul_zero, ZMod.val_zero]
    simp
  have hsum : (∑ i : Fin n, Complex.exp (2 * Real.pi * Complex.I * ((A i * (0 : ZMod p)).val : ℂ) / (p : ℂ))) = (n : ℂ) := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    simp
  rw [hsum]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
  field_simp

lemma distFp_nonneg {p n : ℕ} (A : Fin n → ZMod p) (ξ : ZMod p) : 0 ≤ distFp A ξ :=
  Real.sqrt_nonneg _

lemma distFp_zero {p n : ℕ} (hn : 0 < n) (A : Fin n → ZMod p) : distFp A 0 = 0 := by
  unfold distFp
  rw [charFp_zero hn]
  norm_num

lemma distFp_sq {p n : ℕ} (A : Fin n → ZMod p) (ξ : ZMod p) :
    (distFp A ξ) ^ 2 = 1 - ‖charFp A ξ‖ ^ 2 := by
  unfold distFp
  rw [Real.sq_sqrt]
  have hsq : ‖charFp A ξ‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (charFp A ξ), norm_charFp_le_one A ξ]
  linarith

lemma distFp_le_one {p n : ℕ} (A : Fin n → ZMod p) (ξ : ZMod p) : distFp A ξ ≤ 1 := by
  unfold distFp
  have hsq : 0 ≤ ‖charFp A ξ‖ ^ 2 := by positivity
  calc Real.sqrt (1 - ‖charFp A ξ‖ ^ 2) ≤ Real.sqrt 1 := by
        apply Real.sqrt_le_sqrt
        linarith
    _ = 1 := Real.sqrt_one

lemma parseval_charFp {p n : ℕ} [Fact p.Prime] (A : Fin n → ZMod p)
    (hA : Function.Injective A) :
    (1 / (p : ℝ)) * ∑ ξ : ZMod p, ‖charFp A ξ‖ ^ 2 = 1 / (n : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  by_cases hn : n = 0
  · subst n
    simp [charFp]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hdvd_iff : ∀ i j : Fin n, ((p : ℤ) ∣ ((A i).val : ℤ) - ((A j).val : ℤ)) ↔ i = j := by
      intro i j
      constructor
      · intro hdvd
        have hzero : ((A i).val : ZMod p) - ((A j).val : ZMod p) = 0 := by
          have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (((A i).val : ℤ) - ((A j).val : ℤ)) p).mpr hdvd
          push_cast at h
          exact h
        have hzero' : A i - A j = 0 := by
          rwa [ZMod.natCast_zmod_val (A i), ZMod.natCast_zmod_val (A j)] at hzero
        exact hA (sub_eq_zero.mp hzero')
      · intro hij
        subst hij
        simp
    have hcomplex : ((∑ ξ : ZMod p, ‖charFp A ξ‖ ^ 2 : ℝ) : ℂ) =
        ((((p : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
      have h1 : ∀ ξ : ZMod p,
          ((‖charFp A ξ‖ ^ 2 : ℝ) : ℂ) = charFp A ξ * (starRingEnd ℂ) (charFp A ξ) := by
        intro ξ
        have h := (Complex.mul_conj' (charFp A ξ)).symm
        calc ((‖charFp A ξ‖ ^ 2 : ℝ) : ℂ)
            = ((‖charFp A ξ‖ : ℂ)) ^ 2 := by push_cast; rfl
          _ = charFp A ξ * (starRingEnd ℂ) (charFp A ξ) := h
      have hstar : ∀ ξ : ZMod p,
          (starRingEnd ℂ) (charFp A ξ) =
            (1 / (n : ℂ)) * ∑ j : Fin n,
              zExp (-((ξ.val : ℝ) / (p : ℝ) * ((A j).val : ℝ))) := by
        intro ξ
        rw [charFp_eq_zExp]
        have hscalar : (starRingEnd ℂ) (1 / (n : ℂ)) = 1 / (n : ℂ) := by
          have hcast : (1 / (n : ℂ)) = (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [hcast]
          exact Complex.conj_ofReal _
        rw [map_mul, hscalar, map_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        exact zExp_conj _
      calc ((∑ ξ : ZMod p, ‖charFp A ξ‖ ^ 2 : ℝ) : ℂ)
          = ∑ ξ : ZMod p, ((‖charFp A ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = ∑ ξ : ZMod p, charFp A ξ * (starRingEnd ℂ) (charFp A ξ) := by
              apply Finset.sum_congr rfl; intro ξ _; exact h1 ξ
        _ = ∑ ξ : ZMod p, charFp A ξ *
              ((1 / (n : ℂ)) * ∑ j : Fin n, zExp (-((ξ.val : ℝ) / (p : ℝ) * ((A j).val : ℝ)))) := by
              apply Finset.sum_congr rfl
              intro ξ _
              rw [hstar ξ]
        _ = ∑ ξ : ZMod p, (1 / (n : ℂ)) * (∑ i : Fin n, zExp ((ξ.val : ℝ) / (p : ℝ) * ((A i).val : ℝ))) *
              ((1 / (n : ℂ)) * ∑ j : Fin n, zExp (-((ξ.val : ℝ) / (p : ℝ) * ((A j).val : ℝ)))) := by
              apply Finset.sum_congr rfl
              intro ξ _
              rw [charFp_eq_zExp]
        _ = (1 / (n : ℂ)) ^ 2 * ∑ ξ : ZMod p, ∑ i : Fin n, ∑ j : Fin n,
              zExp ((ξ.val : ℝ) / (p : ℝ) * ((A i).val : ℝ)) *
                zExp (-((ξ.val : ℝ) / (p : ℝ) * ((A j).val : ℝ))) := by
              have hfactor : ∀ ξ : ZMod p,
                  (1 / (n : ℂ)) * (∑ i : Fin n, zExp ((ξ.val : ℝ) / (p : ℝ) * ((A i).val : ℝ))) *
                  ((1 / (n : ℂ)) * ∑ j : Fin n, zExp (-((ξ.val : ℝ) / (p : ℝ) * ((A j).val : ℝ)))) =
                  (1 / (n : ℂ)) ^ 2 * ((∑ i : Fin n, zExp ((ξ.val : ℝ) / (p : ℝ) * ((A i).val : ℝ))) *
                    (∑ j : Fin n, zExp (-((ξ.val : ℝ) / (p : ℝ) * ((A j).val : ℝ))))) := by
                intro ξ; ring
              simp_rw [hfactor]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro ξ _
              rw [Finset.sum_mul_sum]
        _ = (1 / (n : ℂ)) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ∑ ξ : ZMod p,
              zExp ((ξ.val : ℝ) / (p : ℝ) * ((((A i).val : ℤ) - ((A j).val : ℤ) : ℤ) : ℝ)) := by
              congr 1
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j _
              apply Finset.sum_congr rfl
              intro ξ _
              rw [show (ξ.val : ℝ) / (p : ℝ) * ((((A i).val : ℤ) - ((A j).val : ℤ) : ℤ) : ℝ) =
                  ((ξ.val : ℝ) / (p : ℝ) * ((A i).val : ℝ)) -
                    ((ξ.val : ℝ) / (p : ℝ) * ((A j).val : ℝ)) by push_cast; ring]
              rw [zExp_sub, zExp_conj]
        _ = (1 / (n : ℂ)) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
              (if (p : ℤ) ∣ ((A i).val : ℤ) - ((A j).val : ℤ) then (p : ℂ) else 0) := by
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              exact zlog_zmod_orthogonality p (((A i).val : ℤ) - ((A j).val : ℤ))
        _ = (1 / (n : ℂ)) ^ 2 * ((n : ℂ) * (p : ℂ)) := by
              congr 1
              have hinner : ∀ i : Fin n,
                  (∑ j : Fin n, if (p : ℤ) ∣ ((A i).val : ℤ) - ((A j).val : ℤ) then (p : ℂ) else 0) = (p : ℂ) := by
                intro i
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hji
                  have hnot : ¬ ((p : ℤ) ∣ ((A i).val : ℤ) - ((A j).val : ℤ)) := by
                    intro hd
                    have hij : i = j := (hdvd_iff i j).mp hd
                    exact hji hij.symm
                  rw [if_neg hnot]
                · intro hi; simp at hi
              rw [Finset.sum_congr rfl (fun i _ => hinner i)]
              simp
        _ = ((((p : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
              have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
              push_cast
              field_simp
    have hreal : (∑ ξ : ZMod p, ‖charFp A ξ‖ ^ 2 : ℝ) = (p : ℝ) / (n : ℝ) :=
      Complex.ofReal_injective hcomplex
    rw [hreal]
    field_simp [hpR.ne', hnR.ne']

/-! ## Constants extracted from the Rudnev axiom -/

noncomputable def rudnevC_R : ℝ := Classical.choose rudnev_point_plane

noncomputable def rudnevC_p : ℝ :=
  Classical.choose (Classical.choose_spec rudnev_point_plane)

lemma rudnevC_R_pos : 0 < rudnevC_R :=
  (Classical.choose_spec (Classical.choose_spec rudnev_point_plane)).1

private lemma rudnevC_p_pos : 0 < rudnevC_p :=
  (Classical.choose_spec (Classical.choose_spec rudnev_point_plane)).2.1

lemma rudnev_axiom_apply (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (P : Finset (ZMod p × ZMod p × ZMod p))
    (Pl : Finset (ZMod p × ZMod p × ZMod p × ZMod p)) (k_col : ℕ)
    (hPl : ∀ pl ∈ Pl, (pl.1, pl.2.1, pl.2.2.1) ≠ (0, 0, 0))
    (hPl_proj : ∀ pl₁ ∈ Pl, ∀ pl₂ ∈ Pl, ∀ c : ZMod p, c ≠ 0 →
      pl₁.1 = c * pl₂.1 → pl₁.2.1 = c * pl₂.2.1 →
      pl₁.2.2.1 = c * pl₂.2.2.1 → pl₁.2.2.2 = c * pl₂.2.2.2 → pl₁ = pl₂)
    (hcard : P.card ≤ Pl.card)
    (hsmall : (P.card : ℝ) ≤ rudnevC_p * (p : ℝ) ^ 2)
    (hcol : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → collinearCount P p₁ p₂ ≤ k_col) :
    (incidenceCount P Pl : ℝ) ≤
      rudnevC_R * (Real.sqrt (P.card : ℝ) * (Pl.card : ℝ) + (k_col : ℝ) * (Pl.card : ℝ)) :=
  (Classical.choose_spec (Classical.choose_spec rudnev_point_plane)).2.2 p hp2 P Pl k_col
    hPl hPl_proj hcard hsmall hcol

noncomputable def rudnevCp' : ℝ := min rudnevC_p (3 / 4)

noncomputable def rudnevCR' : ℝ :=
  max (max (64 * rudnevC_R ^ 2) (16 * rudnevC_R)) 1

noncomputable def c_2 (α : ℝ) : ℝ :=
  Real.sqrt (min (α * rudnevCp' / 2) (α ^ 4 * rudnevCp' / (2 * rudnevCR')))

lemma rudnevCp'_pos : 0 < rudnevCp' := by
  unfold rudnevCp'
  exact lt_min rudnevC_p_pos (by norm_num)

lemma rudnevCp'_le : rudnevCp' ≤ rudnevC_p := by
  unfold rudnevCp'
  exact min_le_left _ _

lemma rudnevCp'_le_three_quarters : rudnevCp' ≤ 3 / 4 := by
  unfold rudnevCp'
  exact min_le_right _ _

lemma rudnevCR'_pos : 0 < rudnevCR' := by
  unfold rudnevCR'
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)

lemma rudnevCR'_ge_one : 1 ≤ rudnevCR' := by
  unfold rudnevCR'
  exact le_max_right _ _

lemma rudnevCR'_ge_16 : 16 * rudnevC_R ≤ rudnevCR' := by
  unfold rudnevCR'
  exact le_trans (le_max_right _ _) (le_max_left _ _)

lemma rudnevCR'_ge_64 : 64 * rudnevC_R ^ 2 ≤ rudnevCR' := by
  unfold rudnevCR'
  exact le_trans (le_max_left _ _) (le_max_left _ _)

lemma c_2_pos {α : ℝ} (hα : 0 < α) : 0 < c_2 α := by
  unfold c_2
  apply Real.sqrt_pos.mpr
  apply lt_min
  · exact div_pos (mul_pos hα rudnevCp'_pos) (by norm_num)
  · exact div_pos (mul_pos (pow_pos hα 4) rudnevCp'_pos)
      (mul_pos (by norm_num) rudnevCR'_pos)

lemma c_2_sq_eq {α : ℝ} (hα : 0 ≤ α) :
    c_2 α ^ 2 = min (α * rudnevCp' / 2) (α ^ 4 * rudnevCp' / (2 * rudnevCR')) := by
  unfold c_2
  apply Real.sq_sqrt
  apply le_min
  · exact div_nonneg (mul_nonneg hα (le_of_lt rudnevCp'_pos)) (by norm_num)
  · exact div_nonneg (mul_nonneg (pow_nonneg hα 4) (le_of_lt rudnevCp'_pos))
      (mul_nonneg (by norm_num) (le_of_lt rudnevCR'_pos))

lemma c_2_sq_le_left {α : ℝ} (hα : 0 ≤ α) : c_2 α ^ 2 ≤ α * rudnevCp' / 2 := by
  rw [c_2_sq_eq hα]
  exact min_le_left _ _

lemma c_2_sq_le_right {α : ℝ} (hα : 0 ≤ α) :
    c_2 α ^ 2 ≤ α ^ 4 * rudnevCp' / (2 * rudnevCR') := by
  rw [c_2_sq_eq hα]
  exact min_le_right _ _


private lemma test_real_ineq
    {ℓ n0 g gp α CR CR' kc Q : ℝ}
    (hℓ : 0 < ℓ) (hn0 : 0 < n0) (hg : 0 < g) (hgp : 0 < gp)
    (hggp : g ≤ gp)
    (hα : 0 < α) (hα1 : α ≤ 1) (hCR : 0 < CR)
    (hCR64 : 64 * CR ^ 2 ≤ CR') (hCR16 : 16 * CR ≤ CR')
    (hkc : kc ≤ (2 / α) * g)
    (hQlow : (α ^ 2 * ℓ ^ 2 * n0 ^ 2 * g ^ 2) / (4 * gp) ≤ Q)
    (hQup : Q ≤ CR * (Real.sqrt (ℓ * n0 * g) * (ℓ * n0 * g) + kc * (ℓ * n0 * g))) :
    ℓ * n0 ≤ (CR' / α ^ 4) * (gp ^ 2 / g) := by
  let M : ℝ := ℓ * n0 * g
  let s : ℝ := Real.sqrt M
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hs2 : s ^ 2 = M := Real.sq_sqrt (le_of_lt hMpos)
  have hcomb : (α ^ 2 * ℓ ^ 2 * n0 ^ 2 * g ^ 2) / (4 * gp) ≤
      CR * (s * M + kc * M) := by
    refine le_trans hQlow ?_
    simpa [M, s] using hQup
  have hdivide : α ^ 2 * M ≤ 4 * gp * CR * (s + kc) := by
    have h1 : α ^ 2 * ℓ ^ 2 * n0 ^ 2 * g ^ 2 ≤
        4 * gp * CR * (s * M + kc * M) := by
      have := (div_le_iff₀ (by positivity : 0 < 4 * gp)).mp hcomb
      nlinarith [this]
    have hL : α ^ 2 * ℓ ^ 2 * n0 ^ 2 * g ^ 2 = (α ^ 2 * M) * M := by
      dsimp [M]; ring
    have hR : 4 * gp * CR * (s * M + kc * M) = (4 * gp * CR * (s + kc)) * M := by ring
    rw [hL, hR] at h1
    exact le_of_mul_le_mul_right h1 hMpos
  have hkey : (α ^ 2 / 4) * (ℓ * n0) ≤ CR * (gp / g) * s + (2 * CR / α) * gp := by
    have hM_eq : M = ℓ * n0 * g := rfl
    have hdivide' : α ^ 2 * (ℓ * n0 * g) ≤ 4 * gp * CR * (s + kc) := by
      rwa [← hM_eq]
    have hgne : g ≠ 0 := ne_of_gt hg
    have hαne : α ≠ 0 := ne_of_gt hα
    calc (α ^ 2 / 4) * (ℓ * n0)
        = (α ^ 2 * (ℓ * n0 * g)) / (4 * g) := by
          field_simp [hgne]
      _ ≤ (4 * gp * CR * (s + kc)) / (4 * g) := by
          apply div_le_div_of_nonneg_right hdivide' (by positivity)
      _ = (gp * CR / g) * s + (gp * CR / g) * kc := by
          field_simp [hgne]
      _ ≤ (gp * CR / g) * s + (gp * CR / g) * ((2 / α) * g) := by
          have hterm : (gp * CR / g) * kc ≤ (gp * CR / g) * ((2 / α) * g) :=
            mul_le_mul_of_nonneg_left hkc (by positivity)
          linarith
      _ = CR * (gp / g) * s + (2 * CR / α) * gp := by
          field_simp [hgne, hαne]
  let A : ℝ := CR * (gp / g) * s
  let B : ℝ := (2 * CR / α) * gp
  have hkeyAB : (α ^ 2 / 4) * (ℓ * n0) ≤ A + B := by
    simpa [A, B] using hkey
  have hA : A ^ 2 = CR ^ 2 * (gp ^ 2 / g) * (ℓ * n0) := by
    dsimp [A]
    have hgne : g ≠ 0 := ne_of_gt hg
    rw [show (CR * (gp / g) * s) ^ 2 = CR ^ 2 * (gp / g) ^ 2 * s ^ 2 by ring, hs2]
    dsimp [M]
    field_simp [hgne]
  have hlnpos : 0 < ℓ * n0 := by positivity
  have hX : 0 < (α ^ 2 / 8) * (ℓ * n0) := by positivity
  rcases le_total ((α ^ 2 / 8) * (ℓ * n0)) A with hcaseA | hcaseB
  · -- A large
    have hsq : ((α ^ 2 / 8) * (ℓ * n0)) ^ 2 ≤ A ^ 2 := by
      exact pow_le_pow_left₀ (le_of_lt hX) hcaseA 2
    rw [hA] at hsq
    have h1 : ((α ^ 2 / 8) * (ℓ * n0)) ^ 2 = (α ^ 4 / 64) * (ℓ * n0) ^ 2 := by ring
    rw [h1] at hsq
    have h2 : (α ^ 4 / 64) * (ℓ * n0) ≤ CR ^ 2 * (gp ^ 2 / g) := by
      have hsq2 : ((α ^ 4 / 64) * (ℓ * n0)) * (ℓ * n0) ≤ (CR ^ 2 * (gp ^ 2 / g)) * (ℓ * n0) := by
        nlinarith [hsq]
      exact le_of_mul_le_mul_right hsq2 hlnpos
    have h3 : ℓ * n0 ≤ (64 / α ^ 4) * (CR ^ 2 * (gp ^ 2 / g)) := by
      have heq : ℓ * n0 = (64 / α ^ 4) * ((α ^ 4 / 64) * (ℓ * n0)) := by
        field_simp [ne_of_gt (pow_pos hα 4)]
      rw [heq]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (64 / α ^ 4) * (CR ^ 2 * (gp ^ 2 / g)) =
        (64 * CR ^ 2 / α ^ 4) * (gp ^ 2 / g) := by
      field_simp [ne_of_gt (pow_pos hα 4)]
    have h5 : (64 * CR ^ 2 / α ^ 4) * (gp ^ 2 / g) ≤ (CR' / α ^ 4) * (gp ^ 2 / g) := by
      apply mul_le_mul_of_nonneg_right
      · exact div_le_div_of_nonneg_right hCR64 (le_of_lt (pow_pos hα 4))
      · positivity
    exact le_trans (le_trans h3 (le_of_eq h4)) h5
  · -- B large
    have hBhalf : (α ^ 2 / 8) * (ℓ * n0) ≤ B := by
      have := hkeyAB
      linarith [hcaseB, this]
    have hln : ℓ * n0 ≤ (16 * CR / α ^ 3) * gp := by
      have hα2 : 0 < α ^ 2 := by positivity
      have h1 : (α ^ 2 / 8) * (ℓ * n0) ≤ B := hBhalf
      have h2 : ℓ * n0 ≤ (8 / α ^ 2) * B := by
        calc ℓ * n0 = (8 / α ^ 2) * ((α ^ 2 / 8) * (ℓ * n0)) := by
              field_simp [ne_of_gt hα2]
          _ ≤ (8 / α ^ 2) * B := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (8 / α ^ 2) * B = (16 * CR / α ^ 3) * gp := by
        dsimp [B]
        field_simp [ne_of_gt hα]
        ring
      linarith
    have hgp_le : gp ≤ gp ^ 2 / g := by
      have hratio : 1 ≤ gp / g := (one_le_div hg).mpr hggp
      have : gp = gp * 1 := by ring
      calc gp = gp * 1 := by ring
        _ ≤ gp * (gp / g) := mul_le_mul_of_nonneg_left hratio (le_of_lt hgp)
        _ = gp ^ 2 / g := by field_simp [ne_of_gt hg]
    have hα43 : α ^ 4 ≤ α ^ 3 := by
      calc α ^ 4 = α ^ 3 * α := by ring
        _ ≤ α ^ 3 * 1 := mul_le_mul_of_nonneg_left hα1 (by positivity)
        _ = α ^ 3 := by ring
    have hcoef : 16 * CR / α ^ 3 ≤ CR' / α ^ 4 := by
      have hα3 : 0 < α ^ 3 := pow_pos hα 3
      have hα4 : 0 < α ^ 4 := pow_pos hα 4
      rw [div_le_div_iff₀ hα3 hα4]
      have h1 : (16 * CR) * α ^ 4 ≤ (16 * CR) * α ^ 3 := by
        exact mul_le_mul_of_nonneg_left hα43 (by positivity)
      have h2 : (16 * CR) * α ^ 3 ≤ CR' * α ^ 3 := by
        exact mul_le_mul_of_nonneg_right hCR16 (by positivity)
      nlinarith
    have hfinal : (16 * CR / α ^ 3) * gp ≤ (CR' / α ^ 4) * (gp ^ 2 / g) := by
      calc (16 * CR / α ^ 3) * gp
          ≤ (16 * CR / α ^ 3) * (gp ^ 2 / g) := by
            apply mul_le_mul_of_nonneg_left hgp_le (by positivity)
        _ ≤ (CR' / α ^ 4) * (gp ^ 2 / g) := by
            apply mul_le_mul_of_nonneg_right hcoef (by positivity)
    exact le_trans hln hfinal

private lemma incidence_sum_eq {p : ℕ} (V E H : Finset (ZMod p)) :
    (((V ×ˢ E).filter (fun ve => ve.1 * ve.2 ∈ H)).card : ℝ) =
      ∑ x ∈ E, (((V.filter (fun v => v * x ∈ H)).card : ℕ) : ℝ) := by
  classical
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_product]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_boole (fun v : ZMod p => v * x ∈ H) V]

private lemma incidence_sum_eq_EV {p : ℕ} (E V H : Finset (ZMod p)) :
    (((E ×ˢ V).filter (fun ev => ev.1 * ev.2 ∈ H)).card : ℝ) =
      ∑ x ∈ E, (((V.filter (fun v => v * x ∈ H)).card : ℕ) : ℝ) := by
  classical
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [mul_comm x]
  rw [← Finset.sum_boole (fun v : ZMod p => v * x ∈ H) V]

private lemma point_card_image {p : ℕ} [DecidableEq (ZMod p)] (E0 V H : Finset (ZMod p)) :
    let T : Finset ((ZMod p × ZMod p) × ZMod p) := (E0 ×ˢ V) ×ˢ H
    let P : Finset (ZMod p × ZMod p × ZMod p) :=
      T.image (fun q => (q.1.1, q.1.2, q.2))
    P.card = E0.card * V.card * H.card := by
  classical
  intro T P
  rw [show P = T.image (fun q => (q.1.1, q.1.2, q.2)) from rfl]
  rw [Finset.card_image_of_injective]
  · simp [T, Finset.card_product]
  · intro q q' h
    have h1 : q.1.1 = q'.1.1 := by
      have := congrArg (fun z : ZMod p × ZMod p × ZMod p => z.1) h
      simpa using this
    have h2 : q.1.2 = q'.1.2 := by
      have := congrArg (fun z : ZMod p × ZMod p × ZMod p => z.2.1) h
      simpa using this
    have h3 : q.2 = q'.2 := by
      have := congrArg (fun z : ZMod p × ZMod p × ZMod p => z.2.2) h
      simpa using this
    exact Prod.ext (Prod.ext h1 h2) h3

private lemma plane_card_image {p : ℕ} [DecidableEq (ZMod p)] (E0 V H : Finset (ZMod p)) :
    let T : Finset ((ZMod p × ZMod p) × ZMod p) := (E0 ×ˢ V) ×ˢ H
    let Pl : Finset (ZMod p × ZMod p × ZMod p × ZMod p) :=
      T.image (fun q => (q.1.2, -q.1.1, (-1 : ZMod p), q.2))
    Pl.card = E0.card * V.card * H.card := by
  classical
  intro T Pl
  rw [show Pl = T.image (fun q => (q.1.2, -q.1.1, (-1 : ZMod p), q.2)) from rfl]
  rw [Finset.card_image_of_injective]
  · simp [T, Finset.card_product, mul_assoc]
  · intro q q' h
    have h1 : q.1.2 = q'.1.2 := by
      have := congrArg (fun z : ZMod p × ZMod p × ZMod p × ZMod p => z.1) h
      simpa using this
    have h2 : q.1.1 = q'.1.1 := by
      have := congrArg (fun z : ZMod p × ZMod p × ZMod p × ZMod p => z.2.1) h
      simpa using this
    have h3 : q.2 = q'.2 := by
      have := congrArg (fun z : ZMod p × ZMod p × ZMod p × ZMod p => z.2.2.2) h
      simpa using this
    exact Prod.ext (Prod.ext h2 h1) h3

private lemma point_coords {p : ℕ} [DecidableEq (ZMod p)] (E0 V H : Finset (ZMod p))
    {q : ZMod p × ZMod p × ZMod p}
    (hq : q ∈ ((E0 ×ˢ V) ×ˢ H).image (fun q => (q.1.1, q.1.2, q.2))) :
    q.1 ∈ E0 ∧ q.2.1 ∈ V ∧ q.2.2 ∈ H := by
  classical
  rw [Finset.mem_image] at hq
  rcases hq with ⟨s, hs, rfl⟩
  simp only [Finset.mem_product] at hs
  exact ⟨hs.1.1, hs.1.2, hs.2⟩

private lemma point_collinear_le {p : ℕ} [Fact p.Prime] [DecidableEq (ZMod p)]
    (E0 V H : Finset (ZMod p)) :
    let T : Finset ((ZMod p × ZMod p) × ZMod p) := (E0 ×ˢ V) ×ˢ H
    let P : Finset (ZMod p × ZMod p × ZMod p) :=
      T.image (fun q => (q.1.1, q.1.2, q.2))
    ∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 →
      collinearCount P p1 p2 ≤ max (max E0.card V.card) H.card := by
  classical
  intro T P p1 hp1 p2 hp2 hne
  let S : Finset (ZMod p × ZMod p × ZMod p) :=
    P.filter (fun q => ∃ t : ZMod p,
      q.1 = p1.1 + t * (p2.1 - p1.1) ∧
      q.2.1 = p1.2.1 + t * (p2.2.1 - p1.2.1) ∧
      q.2.2 = p1.2.2 + t * (p2.2.2 - p1.2.2))
  have hS : collinearCount P p1 p2 = S.card := by
    unfold collinearCount S
    rw [Finset.filter_congr_decidable]
  let d1 : ZMod p := p2.1 - p1.1
  let d2 : ZMod p := p2.2.1 - p1.2.1
  let d3 : ZMod p := p2.2.2 - p1.2.2
  have hd : d1 ≠ 0 ∨ d2 ≠ 0 ∨ d3 ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    rcases h with ⟨h1, h2, h3⟩
    apply hne
    dsimp [d1, d2, d3] at h1 h2 h3
    apply Prod.ext
    · exact (sub_eq_zero.mp h1).symm
    · apply Prod.ext
      · exact (sub_eq_zero.mp h2).symm
      · exact (sub_eq_zero.mp h3).symm
  rw [hS]
  rcases hd with hd1 | hd2 | hd3
  · have hmaps : Set.MapsTo (fun q : ZMod p × ZMod p × ZMod p => q.1) ↑S ↑E0 := by
      intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq
      exact (point_coords E0 V H hq.1).1
    have hinj : Set.InjOn (fun q : ZMod p × ZMod p × ZMod p => q.1) ↑S := by
      intro q hq q' hq' hEq
      dsimp only at hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
      rcases hq.2 with ⟨t, ht1, ht2, ht3⟩
      rcases hq'.2 with ⟨t', ht1', ht2', ht3'⟩
      have htd : t * d1 = t' * d1 := by
        dsimp [d1]
        calc t * (p2.1 - p1.1) = q.1 - p1.1 := by rw [ht1]; ring
          _ = q'.1 - p1.1 := by rw [hEq]
          _ = t' * (p2.1 - p1.1) := by rw [ht1']; ring
      have htt : t = t' := mul_right_cancel₀ hd1 htd
      apply Prod.ext
      · exact hEq
      · apply Prod.ext
        · rw [ht2, ht2', htt]
        · rw [ht3, ht3', htt]
    have hcard := Finset.card_le_card_of_injOn (fun q : ZMod p × ZMod p × ZMod p => q.1) hmaps hinj
    exact le_trans hcard (le_trans (le_max_left _ _) (le_max_left _ _))
  · have hmaps : Set.MapsTo (fun q : ZMod p × ZMod p × ZMod p => q.2.1) ↑S ↑V := by
      intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq
      exact (point_coords E0 V H hq.1).2.1
    have hinj : Set.InjOn (fun q : ZMod p × ZMod p × ZMod p => q.2.1) ↑S := by
      intro q hq q' hq' hEq
      dsimp only at hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
      rcases hq.2 with ⟨t, ht1, ht2, ht3⟩
      rcases hq'.2 with ⟨t', ht1', ht2', ht3'⟩
      have htd : t * d2 = t' * d2 := by
        dsimp [d2]
        calc t * (p2.2.1 - p1.2.1) = q.2.1 - p1.2.1 := by rw [ht2]; ring
          _ = q'.2.1 - p1.2.1 := by rw [hEq]
          _ = t' * (p2.2.1 - p1.2.1) := by rw [ht2']; ring
      have htt : t = t' := mul_right_cancel₀ hd2 htd
      apply Prod.ext
      · rw [ht1, ht1', htt]
      · apply Prod.ext
        · exact hEq
        · rw [ht3, ht3', htt]
    have hcard := Finset.card_le_card_of_injOn (fun q : ZMod p × ZMod p × ZMod p => q.2.1) hmaps hinj
    exact le_trans hcard (le_trans (le_max_right _ _) (le_max_left _ _))
  · have hmaps : Set.MapsTo (fun q : ZMod p × ZMod p × ZMod p => q.2.2) ↑S ↑H := by
      intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq
      exact (point_coords E0 V H hq.1).2.2
    have hinj : Set.InjOn (fun q : ZMod p × ZMod p × ZMod p => q.2.2) ↑S := by
      intro q hq q' hq' hEq
      dsimp only at hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
      rcases hq.2 with ⟨t, ht1, ht2, ht3⟩
      rcases hq'.2 with ⟨t', ht1', ht2', ht3'⟩
      have htd : t * d3 = t' * d3 := by
        dsimp [d3]
        calc t * (p2.2.2 - p1.2.2) = q.2.2 - p1.2.2 := by rw [ht3]; ring
          _ = q'.2.2 - p1.2.2 := by rw [hEq]
          _ = t' * (p2.2.2 - p1.2.2) := by rw [ht3']; ring
      have htt : t = t' := mul_right_cancel₀ hd3 htd
      apply Prod.ext
      · rw [ht1, ht1', htt]
      · apply Prod.ext
        · rw [ht2, ht2', htt]
        · exact hEq
    have hcard := Finset.card_le_card_of_injOn (fun q : ZMod p × ZMod p × ZMod p => q.2.2) hmaps hinj
    exact le_trans hcard (le_max_right _ _)

private lemma fiber_square_identity {p : ℕ} (T : Finset ((ZMod p × ZMod p) × ZMod p))
    (G' : Finset (ZMod p)) :
    let s : ((ZMod p × ZMod p) × ZMod p) → ZMod p := fun q => q.1.1 * q.1.2 + q.2
    (((T ×ˢ T).filter (fun d => s d.1 = s d.2 ∧ s d.1 ∈ G')).card : ℝ) =
      ∑ y ∈ G', (((T.filter (fun q => s q = y)).card : ℕ) : ℝ) ^ 2 := by
  classical
  intro s
  let ι := ((ZMod p × ZMod p) × ZMod p) × ((ZMod p × ZMod p) × ZMod p)
  let S : Finset ι :=
    (T ×ˢ T).filter (fun d => s d.1 = s d.2 ∧ s d.1 ∈ G')
  have hmaps : Set.MapsTo (fun (d : ι) => s d.1) ↑S ↑G' := by
    intro d hd
    rw [Finset.mem_coe, Finset.mem_filter] at hd
    exact hd.2.2
  have hcard := Finset.card_eq_sum_card_fiberwise (f := fun (d : ι) => s d.1) (s := S) (t := G') hmaps
  rw [hcard]
  push_cast
  apply Finset.sum_congr rfl
  intro y hy
  have hfiber : (Finset.filter (fun d : ι => s d.1 = y) S) =
      (T.filter (fun q => s q = y)) ×ˢ (T.filter (fun q => s q = y)) := by
    ext d
    constructor
    · intro hd
      rw [Finset.mem_filter] at hd
      rcases hd with ⟨hdS, hdy⟩
      rw [Finset.mem_filter] at hdS
      rcases hdS with ⟨hdT, hpred⟩
      rcases hpred with ⟨heq, hyG⟩
      rw [Finset.mem_product] at hdT
      rcases hdT with ⟨h1T, h2T⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨h1T, hdy⟩, ⟨h2T, heq.symm.trans hdy⟩⟩
    · intro hd
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hd
      rcases hd with ⟨⟨h1T, h1y⟩, ⟨h2T, h2y⟩⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨?_, ?_⟩, h1y⟩
      · exact Finset.mem_product.mpr ⟨h1T, h2T⟩
      · exact ⟨h1y.trans h2y.symm, by rw [h1y]; exact hy⟩
  rw [hfiber, Finset.card_product]
  push_cast
  ring

private lemma incidence_injection_lower {p : ℕ} [DecidableEq (ZMod p)]
    (E0 V H G' : Finset (ZMod p)) :
    let T : Finset ((ZMod p × ZMod p) × ZMod p) := (E0 ×ˢ V) ×ˢ H
    let s : ((ZMod p × ZMod p) × ZMod p) → ZMod p := fun q => q.1.1 * q.1.2 + q.2
    let P : Finset (ZMod p × ZMod p × ZMod p) :=
      T.image (fun q => (q.1.1, q.1.2, q.2))
    let Pl : Finset (ZMod p × ZMod p × ZMod p × ZMod p) :=
      T.image (fun q => (q.1.2, -q.1.1, (-1 : ZMod p), q.2))
    let S : Finset (((ZMod p × ZMod p) × ZMod p) × ((ZMod p × ZMod p) × ZMod p)) :=
      (T ×ˢ T).filter (fun d => s d.1 = s d.2 ∧ s d.1 ∈ G')
    S.card ≤ incidenceCount P Pl := by
  classical
  intro T s P Pl S
  let F : (((ZMod p × ZMod p) × ZMod p) × ((ZMod p × ZMod p) × ZMod p)) →
      ((ZMod p × ZMod p × ZMod p) × (ZMod p × ZMod p × ZMod p × ZMod p)) :=
    fun d => ((d.1.1.1, d.2.1.2, d.2.2), (d.1.1.2, -(d.2.1.1), (-1 : ZMod p), d.1.2))
  have hle : S.card ≤ ((P ×ˢ Pl).filter (fun x =>
      x.2.1 * x.1.1 + x.2.2.1 * x.1.2.1 + x.2.2.2.1 * x.1.2.2 + x.2.2.2.2 = 0)).card := by
    apply Finset.card_le_card_of_injOn F
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd
      rcases hd with ⟨hdT, heq, hyG⟩
      rw [Finset.mem_product] at hdT
      rcases hdT with ⟨hq1T, hq2T⟩
      have hq1T' := hq1T
      have hq2T' := hq2T
      rw [show T = (E0 ×ˢ V) ×ˢ H from rfl, Finset.mem_product, Finset.mem_product] at hq1T'
      rw [show T = (E0 ×ˢ V) ×ˢ H from rfl, Finset.mem_product, Finset.mem_product] at hq2T'
      rcases hq1T' with ⟨⟨hx1E, hv1V⟩, hw1H⟩
      rcases hq2T' with ⟨⟨hx2E, hv2V⟩, hw2H⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      constructor
      · rw [Finset.mem_product]
        constructor
        · rw [show P = T.image (fun q => (q.1.1, q.1.2, q.2)) from rfl]
          apply Finset.mem_image.mpr
          refine ⟨((d.1.1.1, d.2.1.2), d.2.2), ?_, rfl⟩
          rw [show T = (E0 ×ˢ V) ×ˢ H from rfl]
          exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx1E, hv2V⟩, hw2H⟩
        · rw [show Pl = T.image (fun q => (q.1.2, -q.1.1, (-1 : ZMod p), q.2)) from rfl]
          apply Finset.mem_image.mpr
          refine ⟨((d.2.1.1, d.1.1.2), d.1.2), ?_, rfl⟩
          rw [show T = (E0 ×ˢ V) ×ˢ H from rfl]
          exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx2E, hv1V⟩, hw1H⟩
      · dsimp [s] at heq
        dsimp [F]
        rw [mul_comm d.1.1.2 d.1.1.1]
        have hneg1 : (-d.2.1.1) * d.2.1.2 = -(d.2.1.1 * d.2.1.2) := by ring
        have hneg2 : (-1 : ZMod p) * d.2.2 = -d.2.2 := by ring
        rw [hneg1, hneg2]
        calc d.1.1.1 * d.1.1.2 + -(d.2.1.1 * d.2.1.2) + -d.2.2 + d.1.2
            = (d.1.1.1 * d.1.1.2 + d.1.2) - (d.2.1.1 * d.2.1.2 + d.2.2) := by ring
          _ = 0 := by rw [heq]; ring
    · intro d hd d' hd' hF
      dsimp [F] at hF
      have hpt := congrArg Prod.fst hF
      have hpl := congrArg Prod.snd hF
      have hx1 : d.1.1.1 = d'.1.1.1 := by
        have := congrArg (fun z : ZMod p × ZMod p × ZMod p => z.1) hpt
        simpa using this
      have hv2 : d.2.1.2 = d'.2.1.2 := by
        have := congrArg (fun z : ZMod p × ZMod p × ZMod p => z.2.1) hpt
        simpa using this
      have hw2 : d.2.2 = d'.2.2 := by
        have := congrArg (fun z : ZMod p × ZMod p × ZMod p => z.2.2) hpt
        simpa using this
      have hv1 : d.1.1.2 = d'.1.1.2 := by
        have := congrArg (fun z : ZMod p × ZMod p × ZMod p × ZMod p => z.1) hpl
        simpa using this
      have hx2 : d.2.1.1 = d'.2.1.1 := by
        have := congrArg (fun z : ZMod p × ZMod p × ZMod p × ZMod p => z.2.1) hpl
        simpa using this
      have hw1 : d.1.2 = d'.1.2 := by
        have := congrArg (fun z : ZMod p × ZMod p × ZMod p × ZMod p => z.2.2.2) hpl
        simpa using this
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · exact hx1
          · exact hv1
        · exact hw1
      · apply Prod.ext
        · apply Prod.ext
          · exact hx2
          · exact hv2
        · exact hw2
  unfold incidenceCount
  convert hle using 2
  exact Finset.filter_congr_decidable _ _ _

private lemma lemma1_kcol_bound
    {p : ℕ} [Fact p.Prime]
    (V E0 H G' : Finset (ZMod p))
    (hV0 : (0 : ZMod p) ∉ V) (hE0_no0 : (0 : ZMod p) ∉ E0)
    (hVpos : 0 < V.card) (hHpos : 0 < H.card) (hE0pos : 0 < E0.card)
    (_hHG : H ⊆ G')
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hd : ∀ x ∈ E0, α * (V.card : ℝ) / 2 ≤
      (((V.filter (fun v => v * x ∈ H)).card : ℕ) : ℝ)) :
    ((max (max E0.card V.card) H.card : ℕ) : ℝ) ≤ (2 / α) * (H.card : ℝ) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hVbound : (V.card : ℝ) ≤ 2 * (H.card : ℝ) / α := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hE0pos
    have hx0ne : x0 ≠ 0 := by
      intro h0
      exact hE0_no0 (h0 ▸ hx0)
    have hd0 : α * (V.card : ℝ) / 2 ≤
        (((V.filter (fun v => v * x0 ∈ H)).card : ℕ) : ℝ) := hd x0 hx0
    have hdle : (((V.filter (fun v => v * x0 ∈ H)).card : ℕ) : ℝ) ≤ (H.card : ℝ) := by
      have hcard_le : (V.filter (fun v => v * x0 ∈ H)).card ≤ H.card := by
        apply Finset.card_le_card_of_injOn (fun v : ZMod p => v * x0)
        · intro v hv
          rw [Finset.mem_coe] at hv
          exact (Finset.mem_filter.mp hv).2
        · intro v hv v' hv' heq
          exact mul_right_cancel₀ hx0ne heq
      exact_mod_cast hcard_le
    rw [le_div_iff₀ hα0]
    nlinarith
  have hE0bound : (E0.card : ℝ) ≤ 2 * (H.card : ℝ) / α := by
    let count : ZMod p → ℕ := fun v => (E0.filter (fun x => x * v ∈ H)).card
    let Icard : ℕ := ((E0 ×ˢ V).filter (fun ev => ev.1 * ev.2 ∈ H)).card
    have hsum_count : (Icard : ℝ) = ∑ v ∈ V, (count v : ℝ) := by
      dsimp [Icard, count]
      rw [Finset.card_filter]
      push_cast
      rw [Finset.sum_product, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_boole (fun x : ZMod p => x * v ∈ H) E0]
    have hI0_nat : (Icard : ℝ) = ∑ x ∈ E0,
        (((V.filter (fun v => v * x ∈ H)).card : ℕ) : ℝ) := by
      dsimp [Icard]
      exact incidence_sum_eq_EV E0 V H
    have hI0 : α * (V.card : ℝ) * (E0.card : ℝ) / 2 ≤ (Icard : ℝ) := by
      rw [hI0_nat]
      have hsumle : ∑ x ∈ E0, (α * (V.card : ℝ) / 2) ≤
          ∑ x ∈ E0, (((V.filter (fun v => v * x ∈ H)).card : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        exact hd x hx
      calc α * (V.card : ℝ) * (E0.card : ℝ) / 2
          = ∑ x ∈ E0, (α * (V.card : ℝ) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ ∑ x ∈ E0, (((V.filter (fun v => v * x ∈ H)).card : ℕ) : ℝ) := hsumle
    have hI0' : α * (V.card : ℝ) * (E0.card : ℝ) / 2 ≤ ∑ v ∈ V, (count v : ℝ) := by
      rw [← hsum_count]; exact hI0
    have hVne : V.Nonempty := Finset.card_pos.mp hVpos
    have hsum_le : ∑ v ∈ V, (α * (E0.card : ℝ) / 2) ≤ ∑ v ∈ V, (count v : ℝ) := by
      have hconst : ∑ v ∈ V, (α * (E0.card : ℝ) / 2) =
          α * (V.card : ℝ) * (E0.card : ℝ) / 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hconst]; exact hI0'
    obtain ⟨v0, hv0V, hv0ge⟩ :=
      Finset.exists_le_of_sum_le (s := V)
        (f := fun _ : ZMod p => α * (E0.card : ℝ) / 2)
        (g := fun v : ZMod p => (count v : ℝ)) hVne hsum_le
    have hv0ne : v0 ≠ 0 := by
      intro h0
      exact hV0 (h0 ▸ hv0V)
    have hcle : (count v0 : ℝ) ≤ (H.card : ℝ) := by
      have hcard_le : (E0.filter (fun x => x * v0 ∈ H)).card ≤ H.card := by
        apply Finset.card_le_card_of_injOn (fun x : ZMod p => x * v0)
        · intro x hx
          rw [Finset.mem_coe] at hx
          exact (Finset.mem_filter.mp hx).2
        · intro x hx x' hx' heq
          exact mul_right_cancel₀ hv0ne heq
      exact_mod_cast hcard_le
    rw [le_div_iff₀ hα0]
    nlinarith
  have hhle : (H.card : ℝ) ≤ (2 / α) * (H.card : ℝ) := by
    have h2α : 1 ≤ 2 / α := by
      rw [le_div_iff₀ hα0]; linarith
    calc (H.card : ℝ) = 1 * (H.card : ℝ) := by ring
      _ ≤ (2 / α) * (H.card : ℝ) := mul_le_mul_of_nonneg_right h2α (by positivity)
  rw [Nat.cast_max, Nat.cast_max]
  apply max_le
  · apply max_le
    · have heq : 2 * (H.card : ℝ) / α = (2 / α) * (H.card : ℝ) := by ring
      rwa [heq] at hE0bound
    · have heq : 2 * (H.card : ℝ) / α = (2 / α) * (H.card : ℝ) := by ring
      rwa [heq] at hVbound
  · exact hhle


private lemma lemma1_lower_bound
    {p : ℕ} [Fact p.Prime]
    (V E0 H G' : Finset (ZMod p))
    (hHpos : 0 < H.card) (hE0pos : 0 < E0.card)
    (hHG : H ⊆ G')
    (hsum : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 + h2 ∈ G')
    (α : ℝ) (hα0 : 0 < α)
    (hd : ∀ x ∈ E0, α * (V.card : ℝ) / 2 ≤
      (((V.filter (fun v => v * x ∈ H)).card : ℕ) : ℝ)) :
    let T : Finset ((ZMod p × ZMod p) × ZMod p) := (E0 ×ˢ V) ×ˢ H
    let P : Finset (ZMod p × ZMod p × ZMod p) :=
      T.image (fun q => (q.1.1, q.1.2, q.2))
    let Pl : Finset (ZMod p × ZMod p × ZMod p × ZMod p) :=
      T.image (fun q => (q.1.2, -q.1.1, (-1 : ZMod p), q.2))
    (α ^ 2 * (V.card : ℝ) ^ 2 * (E0.card : ℝ) ^ 2 * (H.card : ℝ) ^ 2) /
      (4 * (G'.card : ℝ)) ≤ (incidenceCount P Pl : ℝ) := by
  classical
  intro T P Pl
  let s : ((ZMod p × ZMod p) × ZMod p) → ZMod p := fun q => q.1.1 * q.1.2 + q.2
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let Icard : ℕ := ((E0 ×ˢ V).filter (fun ev => ev.1 * ev.2 ∈ H)).card
  let S : Finset (((ZMod p × ZMod p) × ZMod p) × ((ZMod p × ZMod p) × ZMod p)) :=
    (T ×ˢ T).filter (fun dd => s dd.1 = s dd.2 ∧ s dd.1 ∈ G')
  -- hI0
  have hI0_nat : (Icard : ℝ) = ∑ x ∈ E0,
      (((V.filter (fun v => v * x ∈ H)).card : ℕ) : ℝ) := by
    dsimp [Icard]
    exact incidence_sum_eq_EV E0 V H
  have hI0 : α * (V.card : ℝ) * (E0.card : ℝ) / 2 ≤ (Icard : ℝ) := by
    rw [hI0_nat]
    have hsumle : ∑ x ∈ E0, (α * (V.card : ℝ) / 2) ≤
        ∑ x ∈ E0, (((V.filter (fun v => v * x ∈ H)).card : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      exact hd x hx
    calc α * (V.card : ℝ) * (E0.card : ℝ) / 2
        = ∑ x ∈ E0, (α * (V.card : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ x ∈ E0, (((V.filter (fun v => v * x ∈ H)).card : ℕ) : ℝ) := hsumle
  -- fiber identity and injection
  have hfiber := fiber_square_identity T G'
  have hInj := incidence_injection_lower E0 V H G'
  have hInj' : S.card ≤ incidenceCount P Pl := by
    exact hInj
  let r : ZMod p → ℝ := fun y => ((T.filter (fun q => s q = y)).card : ℝ)
  have hr_sq : (∑ y ∈ G', r y ^ 2) ≤ (incidenceCount P Pl : ℝ) := by
    have h1 : (∑ y ∈ G', r y ^ 2) = (S.card : ℝ) := by
      exact hfiber.symm
    rw [h1]
    exact_mod_cast hInj'
  -- lower bound on sum r
  let T' : Finset ((ZMod p × ZMod p) × ZMod p) := T.filter (fun q => s q ∈ G')
  have hT'maps : Set.MapsTo s ↑T' ↑G' := by
    intro q hq
    rw [Finset.mem_coe, Finset.mem_filter] at hq
    exact hq.2
  have hsumr_eq : (∑ y ∈ G', r y) = (T'.card : ℝ) := by
    have hTfiber : ∀ y ∈ G', (T.filter (fun q => s q = y)) =
        (T'.filter (fun q => s q = y)) := by
      intro y hy
      ext q
      simp only [T', Finset.mem_filter]
      constructor
      · intro h
        exact ⟨⟨h.1, by rw [h.2]; exact hy⟩, h.2⟩
      · intro h
        exact ⟨h.1.1, h.2⟩
    calc ∑ y ∈ G', r y
        = ∑ y ∈ G', ((T'.filter (fun q => s q = y)).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro y hy
          dsimp [r]
          rw [hTfiber y hy]
      _ = (T'.card : ℝ) := by
          have hcard := Finset.card_eq_sum_card_fiberwise (f := s) (s := T') (t := G') hT'maps
          have hcast : (T'.card : ℝ) =
              ∑ y ∈ G', ((T'.filter (fun q => s q = y)).card : ℝ) := by
            rw [hcard]
            push_cast
            rfl
          exact hcast.symm
  have hTH_card : ((((T.filter (fun q => q.1.1 * q.1.2 ∈ H)).card : ℕ) : ℝ)) =
      (Icard : ℝ) * (H.card : ℝ) := by
    have hset : T.filter (fun q => q.1.1 * q.1.2 ∈ H) =
        (((E0 ×ˢ V).filter (fun ev => ev.1 * ev.2 ∈ H)) ×ˢ H) := by
      ext q
      simp only [T, Finset.mem_filter, Finset.mem_product]
      constructor
      · intro h
        rcases h with ⟨⟨⟨hx, hv⟩, hw⟩, hcond⟩
        exact ⟨⟨⟨hx, hv⟩, hcond⟩, hw⟩
      · intro h
        rcases h with ⟨⟨⟨hx, hv⟩, hcond⟩, hw⟩
        exact ⟨⟨⟨hx, hv⟩, hw⟩, hcond⟩
    rw [hset, Finset.card_product]
    dsimp [Icard]
    push_cast
    ring
  have hTH_le : ((T.filter (fun q => q.1.1 * q.1.2 ∈ H)).card : ℝ) ≤ (T'.card : ℝ) := by
    have hsubset : T.filter (fun q => q.1.1 * q.1.2 ∈ H) ⊆ T' := by
      intro q hq
      rw [Finset.mem_filter] at hq
      dsimp [T']
      rw [Finset.mem_filter]
      refine ⟨hq.1, ?_⟩
      dsimp [s]
      exact hsum (q.1.1 * q.1.2) hq.2 q.2 (by
        have hqT := hq.1
        simp only [T, Finset.mem_product] at hqT
        exact hqT.2)
    exact_mod_cast Finset.card_le_card hsubset
  have hsumr_low : α * (V.card : ℝ) * (E0.card : ℝ) * (H.card : ℝ) / 2 ≤ ∑ y ∈ G', r y := by
    rw [hsumr_eq]
    have h1 : (T.filter (fun q => q.1.1 * q.1.2 ∈ H)).card = Icard * H.card := by
      have := hTH_card
      exact_mod_cast this
    have h2 : (Icard : ℝ) * (H.card : ℝ) ≥
        (α * (V.card : ℝ) * (E0.card : ℝ) / 2) * (H.card : ℝ) :=
      mul_le_mul_of_nonneg_right hI0 (by positivity)
    have h3 : ((T.filter (fun q => q.1.1 * q.1.2 ∈ H)).card : ℝ) =
        (Icard : ℝ) * (H.card : ℝ) := by
      rw [h1]; push_cast; ring
    have h4 : ((T.filter (fun q => q.1.1 * q.1.2 ∈ H)).card : ℝ) ≤ (T'.card : ℝ) := hTH_le
    calc α * (V.card : ℝ) * (E0.card : ℝ) * (H.card : ℝ) / 2
        = (α * (V.card : ℝ) * (E0.card : ℝ) / 2) * (H.card : ℝ) := by ring
      _ ≤ (Icard : ℝ) * (H.card : ℝ) := h2
      _ = ((T.filter (fun q => q.1.1 * q.1.2 ∈ H)).card : ℝ) := h3.symm
      _ ≤ (T'.card : ℝ) := h4
  have hCS : (∑ y ∈ G', r y) ^ 2 ≤ (G'.card : ℝ) * ∑ y ∈ G', r y ^ 2 := by
    exact sq_sum_le_card_mul_sum_sq (s := G') (f := fun y => r y)
  have hGpos : (0 : ℝ) < (G'.card : ℝ) := by
    have hne : G'.Nonempty := by
      obtain ⟨h, hh⟩ := Finset.card_pos.mp hHpos
      exact ⟨h, hHG hh⟩
    exact_mod_cast Finset.card_pos.mpr hne
  have hQlow : (α ^ 2 * (V.card : ℝ) ^ 2 * (E0.card : ℝ) ^ 2 *
      (H.card : ℝ) ^ 2) / (4 * (G'.card : ℝ)) ≤ (incidenceCount P Pl : ℝ) := by
    have hlow_sq : (α * (V.card : ℝ) * (E0.card : ℝ) * (H.card : ℝ) / 2) ^ 2 ≤
        (∑ y ∈ G', r y) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) hsumr_low 2
    have hdiv1 : (α * (V.card : ℝ) * (E0.card : ℝ) * (H.card : ℝ) / 2) ^ 2 /
        (G'.card : ℝ) ≤ (∑ y ∈ G', r y) ^ 2 / (G'.card : ℝ) := by
      apply div_le_div_of_nonneg_right hlow_sq (le_of_lt hGpos)
    have hdiv2 : (∑ y ∈ G', r y) ^ 2 / (G'.card : ℝ) ≤ ∑ y ∈ G', r y ^ 2 := by
      rw [div_le_iff₀ hGpos]
      have := hCS
      nlinarith
    have h3 : ∑ y ∈ G', r y ^ 2 ≤ (incidenceCount P Pl : ℝ) := hr_sq
    have h4 : (α * (V.card : ℝ) * (E0.card : ℝ) * (H.card : ℝ) / 2) ^ 2 /
        (G'.card : ℝ) ≤ (incidenceCount P Pl : ℝ) := le_trans (le_trans hdiv1 hdiv2) h3
    have hlhs : (α ^ 2 * (V.card : ℝ) ^ 2 * (E0.card : ℝ) ^ 2 *
        (H.card : ℝ) ^ 2) / (4 * (G'.card : ℝ)) =
        (α * (V.card : ℝ) * (E0.card : ℝ) * (H.card : ℝ) / 2) ^ 2 /
          (G'.card : ℝ) := by
      field_simp [ne_of_gt hGpos]
      ring
    rw [hlhs]
    exact h4
  exact hQlow


private lemma lemma1_upper_bound
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (V E0 H _G' : Finset (ZMod p))
    (hsmall : (E0.card : ℝ) * (V.card : ℝ) * (H.card : ℝ) ≤
      rudnevCp' * (p : ℝ) ^ 2) :
    let T : Finset ((ZMod p × ZMod p) × ZMod p) := (E0 ×ˢ V) ×ˢ H
    let P : Finset (ZMod p × ZMod p × ZMod p) :=
      T.image (fun q => (q.1.1, q.1.2, q.2))
    let Pl : Finset (ZMod p × ZMod p × ZMod p × ZMod p) :=
      T.image (fun q => (q.1.2, -q.1.1, (-1 : ZMod p), q.2))
    (incidenceCount P Pl : ℝ) ≤ rudnevC_R *
      (Real.sqrt ((V.card : ℝ) * (E0.card : ℝ) * (H.card : ℝ)) *
        ((V.card : ℝ) * (E0.card : ℝ) * (H.card : ℝ)) +
        ((max (max E0.card V.card) H.card : ℕ) : ℝ) *
          ((V.card : ℝ) * (E0.card : ℝ) * (H.card : ℝ))) := by
  classical
  intro T P Pl
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let k_col : ℕ := max (max E0.card V.card) H.card
  have hPcard : P.card = E0.card * V.card * H.card := by
    dsimp [P, T]
    exact point_card_image E0 V H
  have hPlcard : Pl.card = E0.card * V.card * H.card := by
    dsimp [Pl, T]
    exact plane_card_image E0 V H
  have hPcardR : (P.card : ℝ) = (V.card : ℝ) * (E0.card : ℝ) * (H.card : ℝ) := by
    rw [hPcard]; push_cast; ring
  have hPlcardR : (Pl.card : ℝ) = (V.card : ℝ) * (E0.card : ℝ) * (H.card : ℝ) := by
    rw [hPlcard]; push_cast; ring
  have hP_le_Pl : P.card ≤ Pl.card := by rw [hPcard, hPlcard]
  have hPsmall : (P.card : ℝ) ≤ rudnevC_p * (p : ℝ) ^ 2 := by
    rw [hPcardR]
    have h1 : (V.card : ℝ) * (E0.card : ℝ) * (H.card : ℝ) ≤
        rudnevCp' * (p : ℝ) ^ 2 := by
      have hcomm : (V.card : ℝ) * (E0.card : ℝ) * (H.card : ℝ) =
          (E0.card : ℝ) * (V.card : ℝ) * (H.card : ℝ) := by ring
      rw [hcomm]
      exact hsmall
    have h2 : rudnevCp' * (p : ℝ) ^ 2 ≤ rudnevC_p * (p : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_right rudnevCp'_le
      positivity
    exact le_trans h1 h2
  have hPl_normal : ∀ pl ∈ Pl, (pl.1, pl.2.1, pl.2.2.1) ≠ (0, 0, 0) := by
    intro pl hpl
    rw [Finset.mem_image] at hpl
    rcases hpl with ⟨q, hq, rfl⟩
    intro hzero
    have hthird : (-1 : ZMod p) = 0 := by
      have := congrArg (fun z : ZMod p × ZMod p × ZMod p => z.2.2) hzero
      exact this
    have hne : (-1 : ZMod p) ≠ 0 := by
      exact neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)
    exact hne hthird
  have hPl_proj : ∀ pl₁ ∈ Pl, ∀ pl₂ ∈ Pl, ∀ c : ZMod p, c ≠ 0 →
      pl₁.1 = c * pl₂.1 → pl₁.2.1 = c * pl₂.2.1 →
      pl₁.2.2.1 = c * pl₂.2.2.1 → pl₁.2.2.2 = c * pl₂.2.2.2 → pl₁ = pl₂ := by
    intro pl₁ h₁ pl₂ h₂ c _ e0 e1 e2 e3
    rcases Finset.mem_image.mp h₁ with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨q₂, _, rfl⟩
    have hc1 : c = 1 := by
      have : (-1 : ZMod p) = c * (-1 : ZMod p) := e2
      linear_combination this
    rw [hc1, one_mul] at e0 e1 e3
    exact Prod.ext e0 (Prod.ext e1 (Prod.ext rfl e3))
  have hcol : ∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 →
      collinearCount P p1 p2 ≤ k_col := by
    intro p1 hp1 p2 hp2 hne
    dsimp [k_col, P, T]
    exact point_collinear_le E0 V H p1 hp1 p2 hp2 hne
  have hQrud := rudnev_axiom_apply p hp2 P Pl k_col hPl_normal hPl_proj hP_le_Pl hPsmall hcol
  have h := hQrud
  rw [hPcardR, hPlcardR] at h
  simpa [k_col] using h


private lemma lemma1_core
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (V E0 H G' : Finset (ZMod p))
    (hV0 : (0 : ZMod p) ∉ V) (hE0_no0 : (0 : ZMod p) ∉ E0)
    (hVpos : 0 < V.card) (hHpos : 0 < H.card) (hE0pos : 0 < E0.card)
    (hHG : H ⊆ G')
    (hsum : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 + h2 ∈ G')
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hd : ∀ x ∈ E0, α * (V.card : ℝ) / 2 ≤
      (((V.filter (fun v => v * x ∈ H)).card : ℕ) : ℝ))
    (hsmall : (E0.card : ℝ) * (V.card : ℝ) * (H.card : ℝ) ≤
      rudnevCp' * (p : ℝ) ^ 2)
    (_hG : (G'.card : ℝ) < c_2 α * (p : ℝ)) :
    (V.card : ℝ) * (E0.card : ℝ) ≤
      (rudnevCR' / α ^ 4) * (((G'.card : ℝ) ^ 2) / (H.card : ℝ)) := by
  classical
  let T : Finset ((ZMod p × ZMod p) × ZMod p) := (E0 ×ˢ V) ×ˢ H
  let s : ((ZMod p × ZMod p) × ZMod p) → ZMod p := fun q => q.1.1 * q.1.2 + q.2
  let P : Finset (ZMod p × ZMod p × ZMod p) :=
    T.image (fun q => (q.1.1, q.1.2, q.2))
  let Pl : Finset (ZMod p × ZMod p × ZMod p × ZMod p) :=
    T.image (fun q => (q.1.2, -q.1.1, (-1 : ZMod p), q.2))
  have hlow := lemma1_lower_bound V E0 H G' hHpos hE0pos hHG hsum α hα0 hd
  have hup := lemma1_upper_bound (p := p) hp2 V E0 H G' hsmall
  have hkcol := lemma1_kcol_bound V E0 H G' hV0 hE0_no0 hVpos hHpos hE0pos hHG α hα0 hα1 hd
  let kc : ℝ := ((max (max E0.card V.card) H.card : ℕ) : ℝ)
  have hkc : kc ≤ (2 / α) * (H.card : ℝ) := by
    dsimp [kc]
    exact hkcol
  let Q : ℝ := (incidenceCount P Pl : ℝ)
  have hQlow : (α ^ 2 * (V.card : ℝ) ^ 2 * (E0.card : ℝ) ^ 2 *
      (H.card : ℝ) ^ 2) / (4 * (G'.card : ℝ)) ≤ Q := by
    dsimp [Q]
    exact hlow
  have hQup : Q ≤ rudnevC_R *
      (Real.sqrt ((V.card : ℝ) * (E0.card : ℝ) * (H.card : ℝ)) *
        ((V.card : ℝ) * (E0.card : ℝ) * (H.card : ℝ)) +
        kc * ((V.card : ℝ) * (E0.card : ℝ) * (H.card : ℝ))) := by
    dsimp [Q, kc]
    exact hup
  have hggp : (H.card : ℝ) ≤ (G'.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hHG
  have hGpos : (0 : ℝ) < (G'.card : ℝ) := by
    have hne : G'.Nonempty := by
      obtain ⟨h, hh⟩ := Finset.card_pos.mp hHpos
      exact ⟨h, hHG hh⟩
    exact_mod_cast Finset.card_pos.mpr hne
  have hreal := test_real_ineq
    (ℓ := (V.card : ℝ)) (n0 := (E0.card : ℝ)) (g := (H.card : ℝ))
    (gp := (G'.card : ℝ)) (α := α) (CR := rudnevC_R) (CR' := rudnevCR')
    (kc := kc) (Q := Q)
    (by positivity) (by positivity) (by positivity) hGpos
    hggp hα0 hα1 rudnevC_R_pos
    rudnevCR'_ge_64 rudnevCR'_ge_16 hkc hQlow hQup
  exact hreal


lemma lemma1_shift_rudnev_fp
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
      (((G'.card : ℝ) ^ 2) / (H.card : ℝ)) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp_prime : p.Prime := Fact.out
  have hpRpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp2pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  by_cases hEempty : E.card = 0
  · rw [hEempty]
    simp only [Nat.cast_zero]
    have h1 : 0 ≤ 2 * rudnevCR' / (α ^ 5 * (V.card : ℝ)) := by
      apply div_nonneg
      · exact mul_nonneg (by norm_num) (le_of_lt rudnevCR'_pos)
      · exact mul_nonneg (pow_nonneg (le_of_lt hα0) 5) (Nat.cast_nonneg _)
    have h2 : 0 ≤ ((G'.card : ℝ) ^ 2) / (H.card : ℝ) := by
      apply div_nonneg
      · exact pow_nonneg (Nat.cast_nonneg _) 2
      · exact Nat.cast_nonneg _
    exact mul_nonneg h1 h2
  · have hEpos : 0 < E.card := Nat.pos_of_ne_zero hEempty
    let d : ZMod p → ℕ := fun x => (V.filter (fun v => v * x ∈ H)).card
    let E0 : Finset (ZMod p) := E.filter (fun x => α * (V.card : ℝ) / 2 ≤ (d x : ℝ))
    have hE0_sub : E0 ⊆ E := by
      intro x hx; exact (Finset.mem_filter.mp hx).1
    have hE0_no0 : (0 : ZMod p) ∉ E0 := by
      intro hx
      have hx' := hx
      dsimp [E0] at hx'
      exact hE0 (Finset.mem_filter.mp hx').1
    have hE0_ge : (α / 2) * (E.card : ℝ) ≤ (E0.card : ℝ) := by
      have hI_sum : (((V ×ˢ E).filter (fun ve => ve.1 * ve.2 ∈ H)).card : ℝ) =
          ∑ x ∈ E, (d x : ℝ) := by
        dsimp [d]
        exact incidence_sum_eq V E H
      have hsum_split : ∑ x ∈ E, (d x : ℝ) =
          ∑ x ∈ E0, (d x : ℝ) + ∑ x ∈ E \ E0, (d x : ℝ) := by
        rw [← Finset.sum_sdiff hE0_sub, add_comm]
      have hsumE0_le : ∑ x ∈ E0, (d x : ℝ) ≤ (E0.card : ℝ) * (V.card : ℝ) := by
        calc ∑ x ∈ E0, (d x : ℝ) ≤ ∑ x ∈ E0, (V.card : ℝ) := by
              apply Finset.sum_le_sum
              intro x hx
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          _ = (E0.card : ℝ) * (V.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hsumDiff_le : ∑ x ∈ E \ E0, (d x : ℝ) ≤
          ((E \ E0).card : ℝ) * (α * (V.card : ℝ) / 2) := by
        calc ∑ x ∈ E \ E0, (d x : ℝ) ≤ ∑ x ∈ E \ E0, (α * (V.card : ℝ) / 2) := by
              apply Finset.sum_le_sum
              intro x hx
              have hxE : x ∈ E := (Finset.mem_sdiff.mp hx).1
              have hxnotE0 : x ∉ E0 := (Finset.mem_sdiff.mp hx).2
              have hnot : ¬ (α * (V.card : ℝ) / 2 ≤ (d x : ℝ)) := by
                intro hle
                exact hxnotE0 (Finset.mem_filter.mpr ⟨hxE, hle⟩)
              exact le_of_lt (lt_of_not_ge hnot)
          _ = ((E \ E0).card : ℝ) * (α * (V.card : ℝ) / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hEcard_split : (E.card : ℝ) = (E0.card : ℝ) + ((E \ E0).card : ℝ) := by
        have h := Finset.card_sdiff_of_subset hE0_sub
        have hle : E0.card ≤ E.card := Finset.card_le_card hE0_sub
        have hcast : ((E \ E0).card : ℝ) = (E.card : ℝ) - (E0.card : ℝ) := by
          rw [h]
          exact Nat.cast_sub hle
        rw [hcast]; ring
      have hI' : α * (V.card : ℝ) * (E.card : ℝ) ≤
          ∑ x ∈ E0, (d x : ℝ) + ∑ x ∈ E \ E0, (d x : ℝ) := by
        calc α * (V.card : ℝ) * (E.card : ℝ)
            ≤ (((V ×ˢ E).filter (fun ve => ve.1 * ve.2 ∈ H)).card : ℝ) := hI
          _ = ∑ x ∈ E, (d x : ℝ) := hI_sum
          _ = ∑ x ∈ E0, (d x : ℝ) + ∑ x ∈ E \ E0, (d x : ℝ) := hsum_split
      have h1 : α * (V.card : ℝ) * (E.card : ℝ) ≤
          (E0.card : ℝ) * (V.card : ℝ) + ((E \ E0).card : ℝ) * (α * (V.card : ℝ) / 2) :=
        le_trans hI' (add_le_add hsumE0_le hsumDiff_le)
      have hVposR : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hVpos
      have h2 : (α * (V.card : ℝ) / 2) * (E.card : ℝ) ≤
          (E0.card : ℝ) * (V.card : ℝ) := by
        have h3 : α * (V.card : ℝ) * (E.card : ℝ) =
            α * (V.card : ℝ) * ((E0.card : ℝ) + ((E \ E0).card : ℝ)) := by rw [hEcard_split]
        have h4 : ((E \ E0).card : ℝ) * (α * (V.card : ℝ) / 2) =
            (α * (V.card : ℝ) / 2) * ((E \ E0).card : ℝ) := by ring
        nlinarith [h1, h3, h4, hVposR, hα0]
      have hVne : (V.card : ℝ) ≠ 0 := ne_of_gt hVposR
      have : (E0.card : ℝ) * (V.card : ℝ) / (V.card : ℝ) = (E0.card : ℝ) := by
        field_simp [hVne]
      nlinarith [h2, hVposR, this]
    have hE0_pos : 0 < E0.card := by
      have hpos : 0 < (α / 2) * (E.card : ℝ) := by positivity
      have hcardpos : 0 < (E0.card : ℝ) := lt_of_lt_of_le hpos hE0_ge
      exact_mod_cast hcardpos
    -- now main cases
    have hdE0 : ∀ x ∈ E0, α * (V.card : ℝ) / 2 ≤ (d x : ℝ) := by
      intro x hx
      exact (Finset.mem_filter.mp hx).2
    let k_col : ℕ := max (max E0.card V.card) H.card
    have hk_col := lemma1_kcol_bound V E0 H G' hV0 hE0_no0 hVpos hHpos hE0_pos hHG α hα0 hα1 hdE0
    have hVbound : (V.card : ℝ) ≤ (2 / α) * (H.card : ℝ) := by
      have hle_nat : V.card ≤ k_col := by
        dsimp [k_col]
        exact le_trans (le_max_right _ _) (le_max_left _ _)
      have hle_real : (V.card : ℝ) ≤ (k_col : ℝ) := by exact_mod_cast hle_nat
      exact le_trans hle_real hk_col
    -- Case 1: small E0
    by_cases hsmall1 : (E0.card : ℝ) * (V.card : ℝ) * (H.card : ℝ) ≤
        rudnevCp' * (p : ℝ) ^ 2
    · have hcore := lemma1_core (p := p) hp2 V E0 H G' hV0 hE0_no0 hVpos hHpos hE0_pos hHG
        hsum α hα0 hα1 hdE0 hsmall1 hG
      have hVposR : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hVpos
      have hE0ge' : (E.card : ℝ) ≤ (2 / α) * (E0.card : ℝ) := by
        have := hE0_ge
        rw [div_mul_eq_mul_div, le_div_iff₀ hα0]
        nlinarith
      calc (E.card : ℝ) ≤ (2 / α) * (E0.card : ℝ) := hE0ge'
        _ ≤ (2 / α) * (((rudnevCR' / α ^ 4) * (((G'.card : ℝ) ^ 2) / (H.card : ℝ))) / (V.card : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact (le_div_iff₀ hVposR).mpr (by
                rw [mul_comm (E0.card : ℝ) (V.card : ℝ)]
                exact hcore)
        _ = (2 * rudnevCR' / (α ^ 5 * (V.card : ℝ))) *
              (((G'.card : ℝ) ^ 2) / (H.card : ℝ)) := by
              field_simp [ne_of_gt hα0, ne_of_gt hVposR]
    · -- Case 2: large E0, choose T
      have hsmall1' : rudnevCp' * (p : ℝ) ^ 2 <
          (E0.card : ℝ) * (V.card : ℝ) * (H.card : ℝ) := lt_of_not_ge hsmall1
      let x : ℝ := (rudnevCp' * (p : ℝ) ^ 2) / ((V.card : ℝ) * (H.card : ℝ))
      have hVposR : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hVpos
      have hHposR : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast hHpos
      have hx_gt_one : 1 < x := by
        have hg_lt : (H.card : ℝ) < c_2 α * (p : ℝ) := by
          exact lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hHG) hG
        have hc2sq : c_2 α ^ 2 ≤ α * rudnevCp' / 2 := c_2_sq_le_left (le_of_lt hα0)
        have hg2 : (H.card : ℝ) ^ 2 < α * rudnevCp' * (p : ℝ) ^ 2 / 2 := by
          have h1 : (H.card : ℝ) ^ 2 < (c_2 α * (p : ℝ)) ^ 2 := by
            exact pow_lt_pow_left₀ hg_lt (by positivity) (by norm_num : 2 ≠ 0)
          have h2 : (c_2 α * (p : ℝ)) ^ 2 ≤ (α * rudnevCp' / 2) * (p : ℝ) ^ 2 := by
            rw [mul_pow]
            have := mul_le_mul_of_nonneg_right hc2sq (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 2)
            nlinarith
          nlinarith
        have hlg_le : (V.card : ℝ) * (H.card : ℝ) < rudnevCp' * (p : ℝ) ^ 2 := by
          have hVle : (V.card : ℝ) ≤ (2 / α) * (H.card : ℝ) := hVbound
          have h1 : (V.card : ℝ) * (H.card : ℝ) ≤ ((2 / α) * (H.card : ℝ)) * (H.card : ℝ) := by
            exact mul_le_mul_of_nonneg_right hVle (by positivity)
          have h2 : ((2 / α) * (H.card : ℝ)) * (H.card : ℝ) = (2 / α) * (H.card : ℝ) ^ 2 := by ring
          rw [h2] at h1
          have h3 : (2 / α) * (H.card : ℝ) ^ 2 < rudnevCp' * (p : ℝ) ^ 2 := by
            have hαpos := hα0
            have h4 : (2 / α) * (H.card : ℝ) ^ 2 < (2 / α) * (α * rudnevCp' * (p : ℝ) ^ 2 / 2) := by
              apply mul_lt_mul_of_pos_left hg2 (by positivity)
            have h5 : (2 / α) * (α * rudnevCp' * (p : ℝ) ^ 2 / 2) = rudnevCp' * (p : ℝ) ^ 2 := by
              field_simp [ne_of_gt hα0]
            rwa [h5] at h4
          exact lt_of_le_of_lt h1 h3
        dsimp [x]
        rw [one_lt_div (mul_pos hVposR hHposR)]
        exact hlg_le
      have hx_lt_E0 : x < (E0.card : ℝ) := by
        dsimp [x]
        rw [div_lt_iff₀ (mul_pos hVposR hHposR)]
        have := hsmall1'
        nlinarith [mul_assoc (E0.card : ℝ) (V.card : ℝ) (H.card : ℝ)]
      let T : ℕ := Nat.floor x
      have hT_pos : 1 ≤ T := by
        dsimp [T]
        have h1x : ((1 : ℕ) : ℝ) ≤ x := by
          norm_num
          exact le_of_lt hx_gt_one
        exact Nat.le_floor h1x
      have hT_le_E0 : T ≤ E0.card := by
        dsimp [T]
        have hfloor_le : (Nat.floor x : ℝ) ≤ x :=
          Nat.floor_le (le_of_lt (lt_trans zero_lt_one hx_gt_one))
        have hlt : (Nat.floor x : ℝ) < (E0.card : ℝ) := lt_of_le_of_lt hfloor_le hx_lt_E0
        have hlt_nat : Nat.floor x < E0.card := by exact_mod_cast hlt
        exact le_of_lt hlt_nat
      have hT_ge_half : x / 2 ≤ (T : ℝ) := by
        dsimp [T]
        exact zlog_floor_ge_half_of_one_le (le_of_lt hx_gt_one)
      -- choose E1 subset E0 of size T
      obtain ⟨E1, hE1_sub, hE1_card⟩ := Finset.exists_subset_card_eq hT_le_E0
      have hE1_subE : E1 ⊆ E := subset_trans hE1_sub hE0_sub
      have hE1_no0 : (0 : ZMod p) ∉ E1 := by
        intro hx; exact hE0_no0 (hE1_sub hx)
      have hE1_pos : 0 < E1.card := by rw [hE1_card]; omega
      have hdE1 : ∀ x ∈ E1, α * (V.card : ℝ) / 2 ≤ (d x : ℝ) := by
        intro x hx; exact hdE0 x (hE1_sub hx)
      have hsmall2 : (E1.card : ℝ) * (V.card : ℝ) * (H.card : ℝ) ≤
          rudnevCp' * (p : ℝ) ^ 2 := by
        rw [hE1_card]
        have hTle : (T : ℝ) ≤ x :=
          Nat.floor_le (le_of_lt (lt_trans zero_lt_one hx_gt_one))
        have h1 : (T : ℝ) * (V.card : ℝ) * (H.card : ℝ) ≤
            x * (V.card : ℝ) * (H.card : ℝ) := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_right hTle (by positivity)
          · positivity
        have h2 : x * (V.card : ℝ) * (H.card : ℝ) = rudnevCp' * (p : ℝ) ^ 2 := by
          dsimp [x]
          field_simp [ne_of_gt hVposR, ne_of_gt hHposR]
        linarith
      have hcore := lemma1_core (p := p) hp2 V E1 H G' hV0 hE1_no0 hVpos hHpos hE1_pos hHG
        hsum α hα0 hα1 hdE1 hsmall2 hG
      -- contradiction
      have hT_lower : rudnevCp' * (p : ℝ) ^ 2 / (2 * (V.card : ℝ) * (H.card : ℝ)) ≤ (T : ℝ) := by
        have hxhalf := hT_ge_half
        dsimp [x] at hxhalf
        have hden : 0 < 2 * (V.card : ℝ) * (H.card : ℝ) := by
          exact mul_pos (mul_pos (by norm_num) hVposR) hHposR
        rw [div_le_iff₀ hden]
        have h1 : (V.card : ℝ) * (H.card : ℝ) * (T : ℝ) ≥
            (V.card : ℝ) * (H.card : ℝ) * (x / 2) :=
          mul_le_mul_of_nonneg_left hxhalf (by positivity)
        have h2 : (V.card : ℝ) * (H.card : ℝ) * (x / 2) =
            rudnevCp' * (p : ℝ) ^ 2 / 2 := by
          dsimp [x]
          field_simp [ne_of_gt hVposR, ne_of_gt hHposR]
        nlinarith
      have hcore' : (V.card : ℝ) * (T : ℝ) ≤
          (rudnevCR' / α ^ 4) * (((G'.card : ℝ) ^ 2) / (H.card : ℝ)) := by
        rw [← hE1_card]; exact hcore
      have hTprod : (V.card : ℝ) * (T : ℝ) ≥
          rudnevCp' * (p : ℝ) ^ 2 / (2 * (H.card : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hT_lower (by positivity : (0 : ℝ) ≤ (V.card : ℝ))
        have heq : (V.card : ℝ) * (rudnevCp' * (p : ℝ) ^ 2 /
            (2 * (V.card : ℝ) * (H.card : ℝ))) = rudnevCp' * (p : ℝ) ^ 2 / (2 * (H.card : ℝ)) := by
          field_simp [ne_of_gt hVposR, ne_of_gt hHposR]
        linarith
      have hbound : rudnevCp' * (p : ℝ) ^ 2 / (2 * (H.card : ℝ)) ≤
          (rudnevCR' / α ^ 4) * (((G'.card : ℝ) ^ 2) / (H.card : ℝ)) := le_trans hTprod hcore'
      -- multiply by H.card > 0
      have hbound2 : rudnevCp' * (p : ℝ) ^ 2 / 2 ≤
          (rudnevCR' / α ^ 4) * ((G'.card : ℝ) ^ 2) := by
        have h := mul_le_mul_of_nonneg_right hbound (by positivity : (0 : ℝ) ≤ (H.card : ℝ))
        have h1 : (rudnevCp' * (p : ℝ) ^ 2 / (2 * (H.card : ℝ))) * (H.card : ℝ) =
            rudnevCp' * (p : ℝ) ^ 2 / 2 := by
          field_simp [ne_of_gt hHposR]
        have h2 : ((rudnevCR' / α ^ 4) * (((G'.card : ℝ) ^ 2) / (H.card : ℝ))) * (H.card : ℝ) =
            (rudnevCR' / α ^ 4) * ((G'.card : ℝ) ^ 2) := by
          field_simp [ne_of_gt hHposR]
        linarith
      have hg2_ge : (G'.card : ℝ) ^ 2 ≥ α ^ 4 * rudnevCp' * (p : ℝ) ^ 2 / (2 * rudnevCR') := by
        have hCRpos : 0 < rudnevCR' := rudnevCR'_pos
        have hα4pos : 0 < α ^ 4 := pow_pos hα0 4
        have h1 : rudnevCp' * (p : ℝ) ^ 2 / 2 ≤
            (rudnevCR' / α ^ 4) * ((G'.card : ℝ) ^ 2) := hbound2
        have h2 : α ^ 4 * (rudnevCp' * (p : ℝ) ^ 2 / 2) ≤
            α ^ 4 * ((rudnevCR' / α ^ 4) * ((G'.card : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : α ^ 4 * ((rudnevCR' / α ^ 4) * ((G'.card : ℝ) ^ 2)) =
            rudnevCR' * ((G'.card : ℝ) ^ 2) := by
          field_simp [ne_of_gt hα4pos]
        rw [h3] at h2
        have h4 : α ^ 4 * (rudnevCp' * (p : ℝ) ^ 2 / 2) =
            α ^ 4 * rudnevCp' * (p : ℝ) ^ 2 / 2 := by ring
        rw [h4] at h2
        rw [ge_iff_le, div_le_iff₀ (by positivity : 0 < 2 * rudnevCR')]
        nlinarith [h2, hCRpos]
      have hc2sq_right : c_2 α ^ 2 ≤ α ^ 4 * rudnevCp' / (2 * rudnevCR') :=
        c_2_sq_le_right (le_of_lt hα0)
      have hc2sq_le : c_2 α ^ 2 ≤ ((G'.card : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
        have h1 : c_2 α ^ 2 * (p : ℝ) ^ 2 ≤ α ^ 4 * rudnevCp' * (p : ℝ) ^ 2 / (2 * rudnevCR') := by
          have := mul_le_mul_of_nonneg_right hc2sq_right hp2pos.le
          have heq : (α ^ 4 * rudnevCp' / (2 * rudnevCR')) * (p : ℝ) ^ 2 =
              α ^ 4 * rudnevCp' * (p : ℝ) ^ 2 / (2 * rudnevCR') := by ring
          rwa [heq] at this
        rw [le_div_iff₀ hp2pos]
        nlinarith [h1, hg2_ge]
      have hg_ge : c_2 α * (p : ℝ) ≤ (G'.card : ℝ) := by
        have hc2nn : 0 ≤ c_2 α := le_of_lt (c_2_pos hα0)
        have hpnn : 0 ≤ (p : ℝ) := by positivity
        have hGnn : 0 ≤ (G'.card : ℝ) := by positivity
        have hsq : (c_2 α * (p : ℝ)) ^ 2 ≤ ((G'.card : ℝ)) ^ 2 := by
          rw [mul_pow]
          have := mul_le_mul_of_nonneg_right hc2sq_le hp2pos.le
          have h1 : ((G'.card : ℝ) ^ 2 / (p : ℝ) ^ 2) * (p : ℝ) ^ 2 = (G'.card : ℝ) ^ 2 := by
            field_simp [ne_of_gt hp2pos]
          rwa [h1] at this
        nlinarith [sq_nonneg (c_2 α * (p : ℝ) - (G'.card : ℝ))]
      linarith [hG, hg_ge]


lemma lemma2_sharp_cd_fp {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n)
    (A : Fin n → ZMod p) (hA : Function.Injective A)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / Real.sqrt 2) :
    (((ballFp A r).card : ℕ) : ℝ) ≤
      4 * Real.sqrt 2 * r * (p : ℝ) / (n : ℝ) + 1 := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  let B : Finset (ZMod p) := ballFp A r
  let B0 : Finset (ZMod p) := ballFp A (1 / Real.sqrt 2)
  have hB0mem : (0 : ZMod p) ∈ B := by
    dsimp [B, ballFp]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [distFp_zero hnpos]; exact le_of_lt hr0⟩
  have hBne : B.Nonempty := ⟨0, hB0mem⟩
  -- Parseval + Markov bound for B0
  have hB0_card : ((B0.card : ℕ) : ℝ) ≤ 2 * (p : ℝ) / (n : ℝ) := by
    have hsum_parseval := parseval_charFp (p := p) (n := n) A hA
    have hhalf : ∀ ξ ∈ B0, (1 / 2 : ℝ) ≤ ‖charFp A ξ‖ ^ 2 := by
      intro ξ hξ
      dsimp [B0, ballFp] at hξ
      have hdist : distFp A ξ ≤ 1 / Real.sqrt 2 := (Finset.mem_filter.mp hξ).2
      have hdist_sq : (distFp A ξ) ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
        exact pow_le_pow_left₀ (distFp_nonneg A ξ) hdist 2
      rw [distFp_sq] at hdist_sq
      have hsqrt2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h1 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, one_pow, hsqrt2sq]
      rw [h1] at hdist_sq
      linarith
    have hsum_lower : (B0.card : ℝ) * (1 / 2 : ℝ) ≤
        ∑ ξ ∈ B0, ‖charFp A ξ‖ ^ 2 := by
      calc (B0.card : ℝ) * (1 / 2 : ℝ) = ∑ ξ ∈ B0, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ξ ∈ B0, ‖charFp A ξ‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro ξ hξ
            exact hhalf ξ hξ
    have hsum_le_univ : ∑ ξ ∈ B0, ‖charFp A ξ‖ ^ 2 ≤
        ∑ ξ : ZMod p, ‖charFp A ξ‖ ^ 2 := by
      exact Finset.sum_le_univ_sum_of_nonneg (fun ξ => by positivity)
    have hsum_univ : ∑ ξ : ZMod p, ‖charFp A ξ‖ ^ 2 = (p : ℝ) / (n : ℝ) := by
      have h2 := congrArg (fun x : ℝ => x * (p : ℝ))
        (parseval_charFp (p := p) (n := n) A hA)
      field_simp [ne_of_gt hpR] at h2
      rw [eq_div_iff (ne_of_gt hnR)]
      simpa [mul_comm] using h2
    have hcard_half : (B0.card : ℝ) * (1 / 2 : ℝ) ≤ (p : ℝ) / (n : ℝ) := by
      linarith [hsum_lower, hsum_le_univ, hsum_univ]
    have htarget : 2 * (p : ℝ) / (n : ℝ) = 2 * ((p : ℝ) / (n : ℝ)) := by ring
    rw [htarget]
    nlinarith [hcard_half]
  have hB0_lt_p : B0.card < p := by
    have hle : (B0.card : ℝ) ≤ 2 * (p : ℝ) / (n : ℝ) := hB0_card
    have h2 : 2 * (p : ℝ) / (n : ℝ) < (p : ℝ) := by
      have : 2 / (n : ℝ) < 1 := by
        rw [div_lt_one hnR]
        exact_mod_cast (show 2 < n by omega)
      calc 2 * (p : ℝ) / (n : ℝ) = (2 / (n : ℝ)) * (p : ℝ) := by ring
        _ < 1 * (p : ℝ) := mul_lt_mul_of_pos_right this hpR
        _ = (p : ℝ) := one_mul _
    have hltR : (B0.card : ℝ) < (p : ℝ) := lt_of_le_of_lt hle h2
    exact_mod_cast hltR
  -- k and sumset containment
  let k : ℕ := Nat.floor (1 / (Real.sqrt 2 * r))
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : Real.sqrt 2 * r ≤ 1 := by
    calc Real.sqrt 2 * r ≤ Real.sqrt 2 * (1 / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hr1 (le_of_lt hsqrt2pos)
      _ = 1 := by field_simp
  have hk_ge_one : 1 ≤ k := by
    dsimp [k]
    have hx : (1 : ℝ) ≤ 1 / (Real.sqrt 2 * r) := by
      rw [le_div_iff₀ (mul_pos hsqrt2pos hr0)]
      simpa using hr2
    have h1x : ((1 : ℕ) : ℝ) ≤ 1 / (Real.sqrt 2 * r) := by
      simpa using hx
    exact Nat.le_floor h1x
  have hk_lower : 1 / (2 * (Real.sqrt 2 * r)) ≤ (k : ℝ) := by
    have hfloor := zlog_floor_ge_half_of_one_le (x := 1 / (Real.sqrt 2 * r))
      (by
        rw [le_div_iff₀ (mul_pos hsqrt2pos hr0)]
        simpa using hr2)
    dsimp [k]
    have h2 : 1 / (Real.sqrt 2 * r) / 2 = 1 / (2 * (Real.sqrt 2 * r)) := by
      field_simp [ne_of_gt (mul_pos hsqrt2pos hr0)]
    rwa [h2] at hfloor
  -- containment k * B ⊆ B0
  have hkB_sub : zSumsetPow B k ⊆ B0 := by
    intro ξ hξ
    have hPsi_sub : ∀ ξ η : ZMod p,
        Real.sqrt ((distFp A (ξ + η)) ^ 2) ≤
          Real.sqrt ((distFp A ξ) ^ 2) + Real.sqrt ((distFp A η) ^ 2) := by
      intro ξ η
      rw [Real.sqrt_sq (distFp_nonneg A (ξ + η)),
        Real.sqrt_sq (distFp_nonneg A ξ), Real.sqrt_sq (distFp_nonneg A η)]
      exact distFp_subadd A ξ η
    have hS : ∀ ξ ∈ B, (distFp A ξ) ^ 2 ≤ r ^ 2 := by
      intro ξ hξ
      have hd : distFp A ξ ≤ r := by
        dsimp [B, ballFp] at hξ
        exact (Finset.mem_filter.mp hξ).2
      exact pow_le_pow_left₀ (distFp_nonneg A ξ) hd 2
    have hbound := zSumsetPow_sqrt_le (P := p)
      (fun ξ => (distFp A ξ) ^ 2) hPsi_sub (fun ξ => sq_nonneg _) B (r ^ 2) (sq_nonneg r) hS k hk_ge_one ξ hξ
    rw [Real.sqrt_sq (distFp_nonneg A ξ), Real.sqrt_sq (le_of_lt hr0)] at hbound
    dsimp [B0, ballFp]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    -- dist ≤ k*r ≤ 1/sqrt 2
    have hkr : (k : ℝ) * r ≤ 1 / Real.sqrt 2 := by
      have hk_le : (k : ℝ) ≤ 1 / (Real.sqrt 2 * r) := Nat.floor_le (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hk_le (le_of_lt hr0)
      have heq : (1 / (Real.sqrt 2 * r)) * r = 1 / Real.sqrt 2 := by
        field_simp [ne_of_gt hsqrt2pos, ne_of_gt hr0]
      rwa [heq] at hmul
    exact le_trans hbound hkr
  -- Cauchy-Davenport cardinal bound
  have hcd := zlog_card_sumsetPow_ge (P := p) hp B hBne k hk_ge_one
  have hkB_le : (zSumsetPow B k).card ≤ B0.card := Finset.card_le_card hkB_sub
  have hmin_lt : min p (k * B.card - (k - 1)) < p := by
    have hle : min p (k * B.card - (k - 1)) ≤ (zSumsetPow B k).card := hcd
    exact lt_of_le_of_lt (le_trans hle hkB_le) hB0_lt_p
  have hmin_eq : min p (k * B.card - (k - 1)) = k * B.card - (k - 1) := by
    by_cases h : p ≤ k * B.card - (k - 1)
    · rw [Nat.min_eq_left h] at hmin_lt; omega
    · rw [Nat.min_eq_right (le_of_not_ge h)]
  have hBcard_pos : 1 ≤ B.card := Nat.succ_le_of_lt (Finset.card_pos.mpr hBne)
  have harith : k * (B.card - 1) + 1 ≤ B0.card := by
    have h1 : k * B.card - (k - 1) ≤ B0.card := by
      calc k * B.card - (k - 1) = min p (k * B.card - (k - 1)) := hmin_eq.symm
        _ ≤ (zSumsetPow B k).card := hcd
        _ ≤ B0.card := hkB_le
    have hmul : k * B.card = k * (B.card - 1) + k := by
      have hdist : k * (B.card - 1) = k * B.card - k := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hle : k ≤ k * B.card := by
        have := Nat.mul_le_mul_left k hBcard_pos
        simpa using this
      omega
    have hkm1 : k - 1 ≤ k := Nat.sub_le k 1
    -- k * B.card - (k - 1) = k*(B.card-1)+1
    have heq : k * B.card - (k - 1) = k * (B.card - 1) + 1 := by
      rw [hmul]
      omega
    rwa [heq] at h1
  have hB_bound : (B.card : ℝ) ≤ 4 * Real.sqrt 2 * r * (p : ℝ) / (n : ℝ) + 1 := by
    have hkRpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk_ge : 1 / (2 * Real.sqrt 2 * r) ≤ (k : ℝ) := by
      have := hk_lower
      have heq : 1 / (2 * (Real.sqrt 2 * r)) = 1 / (2 * Real.sqrt 2 * r) := by ring
      rwa [heq] at this
    -- from k*(B.card-1)+1 ≤ B0.card
    have hcard_sub : (B.card : ℝ) - 1 ≤ (B0.card : ℝ) / (k : ℝ) := by
      have hnat : k * (B.card - 1) ≤ B0.card := by omega
      have hreal : (k : ℝ) * ((B.card : ℝ) - 1) ≤ (B0.card : ℝ) := by
        have hBcard_ge1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hBcard_pos
        have hcast_sub : ((B.card - 1 : ℕ) : ℝ) = (B.card : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ B.card)]
          norm_num
        have h1 : ((k * (B.card - 1) : ℕ) : ℝ) ≤ (B0.card : ℝ) := by exact_mod_cast hnat
        push_cast at h1
        rwa [hcast_sub] at h1
      have hreal' : ((B.card : ℝ) - 1) * (k : ℝ) ≤ (B0.card : ℝ) := by
        rw [mul_comm]
        exact hreal
      exact (le_div_iff₀ hkRpos).mpr hreal'
    have hB0_div : (B0.card : ℝ) / (k : ℝ) ≤
        2 * (p : ℝ) / (n : ℝ) * (2 * Real.sqrt 2 * r) := by
      have h1 : (1 : ℝ) / (k : ℝ) ≤ 2 * Real.sqrt 2 * r := by
        have hden : 0 < 2 * Real.sqrt 2 * r := by positivity
        have hmul1 : 1 ≤ (k : ℝ) * (2 * Real.sqrt 2 * r) := by
          have := mul_le_mul_of_nonneg_right hk_ge (le_of_lt hden)
          have h1 : (1 / (2 * Real.sqrt 2 * r)) * (2 * Real.sqrt 2 * r) = 1 := by
            field_simp [ne_of_gt hden]
          rwa [h1] at this
        rw [div_le_iff₀ hkRpos]
        nlinarith [hmul1]
      calc (B0.card : ℝ) / (k : ℝ) = (B0.card : ℝ) * (1 / (k : ℝ)) := by ring
        _ ≤ (2 * (p : ℝ) / (n : ℝ)) * (2 * Real.sqrt 2 * r) := by
            apply mul_le_mul hB0_card h1 (by positivity) (by positivity)
    have hfinal : (B.card : ℝ) ≤ (2 * (p : ℝ) / (n : ℝ) * (2 * Real.sqrt 2 * r)) + 1 := by
      linarith [hcard_sub, hB0_div]
    calc (B.card : ℝ) ≤ 2 * (p : ℝ) / (n : ℝ) * (2 * Real.sqrt 2 * r) + 1 := hfinal
      _ = 4 * Real.sqrt 2 * r * (p : ℝ) / (n : ℝ) + 1 := by ring
  exact hB_bound


noncomputable def commonC1 : ℝ := 2 * rudnevCR' / ((2 / 3 : ℝ) ^ 5)

lemma commonC1_pos : 0 < commonC1 := by
  unfold commonC1
  apply div_pos
  · exact mul_pos (by norm_num) rudnevCR'_pos
  · positivity

lemma commonC1_ge_one : 1 ≤ commonC1 := by
  unfold commonC1
  have hden : (2 / 3 : ℝ) ^ 5 ≤ 1 := by norm_num
  have hnum : 1 ≤ 2 * rudnevCR' := by nlinarith [rudnevCR'_ge_one]
  have hdenpos : 0 < (2 / 3 : ℝ) ^ 5 := by positivity
  rw [le_div_iff₀ hdenpos]
  nlinarith

noncomputable def commonPmin (n ℓ : ℕ) : ℕ :=
  max (Nat.ceil (2 * Real.sqrt 2 * (n : ℝ) * ((ℓ : ℝ) + 1)))
    (max (Nat.ceil (8 / c_2 (2 / 3))) (max 3 (n + ℓ + 1)))

private lemma hitSet_erase_card_le {p : ℕ} [Fact p.Prime]
    (V H : Finset (ZMod p)) (hV0 : (0 : ZMod p) ∉ V) (hVpos : 0 < V.card) :
    (((hitSetFp V (2 / 3) H).erase 0).card : ℝ) ≤ (3 / 2) * (H.card : ℝ) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let E : Finset (ZMod p) := (hitSetFp V (2 / 3) H).erase 0
  have hinc_lower : (2 / 3) * (V.card : ℝ) * (E.card : ℝ) ≤
      (((V ×ˢ E).filter (fun ve => ve.1 * ve.2 ∈ H)).card : ℝ) := by
    have hsum : (((V ×ˢ E).filter (fun ve => ve.1 * ve.2 ∈ H)).card : ℝ) =
        ∑ e ∈ E, (((V.filter (fun v => v * e ∈ H)).card : ℕ) : ℝ) :=
      incidence_sum_eq V E H
    rw [hsum]
    have hconst : (2 / 3) * (V.card : ℝ) * (E.card : ℝ) =
        ∑ e ∈ E, ((2 / 3) * (V.card : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hconst]
    apply Finset.sum_le_sum
    intro e he
    have he_mem : e ∈ hitSetFp V (2 / 3) H := (Finset.mem_erase.mp he).2
    have hcond := (Finset.mem_filter.mp he_mem).2
    exact hcond
  have hinc_upper : (((V ×ˢ E).filter (fun ve => ve.1 * ve.2 ∈ H)).card : ℝ) ≤
      (V.card : ℝ) * (H.card : ℝ) := by
    have hle_nat : ((V ×ˢ E).filter (fun ve => ve.1 * ve.2 ∈ H)).card ≤
        (V ×ˢ H).card := by
      apply Finset.card_le_card_of_injOn
        (fun ve : ZMod p × ZMod p => (ve.1, ve.1 * ve.2))
      · intro ve hve
        rw [Finset.mem_coe, Finset.mem_filter] at hve
        rw [Finset.mem_coe, Finset.mem_product]
        exact ⟨(Finset.mem_product.mp hve.1).1, hve.2⟩
      · intro ve hve ve' hve' heq
        rw [Finset.mem_coe, Finset.mem_filter] at hve hve'
        dsimp only at heq
        have hpair := (Prod.mk.injEq (ve.1) (ve.1 * ve.2) (ve'.1) (ve'.1 * ve'.2)).mp heq
        have hv : ve.1 = ve'.1 := hpair.1
        have hmul : ve.1 * ve.2 = ve'.1 * ve'.2 := hpair.2
        have hne' : ve'.1 ≠ 0 := by
          intro h0
          exact hV0 (h0 ▸ (Finset.mem_product.mp hve'.1).1)
        rw [hv] at hmul
        have h2 : ve.2 = ve'.2 := by
          have hmul' : ve.2 * ve'.1 = ve'.2 * ve'.1 := by
            rw [mul_comm ve.2 ve'.1, mul_comm ve'.2 ve'.1]
            exact hmul
          exact mul_right_cancel₀ hne' hmul'
        exact Prod.ext hv h2
    have hcast : (((V ×ˢ H).card : ℕ) : ℝ) = (V.card : ℝ) * (H.card : ℝ) := by
      rw [Finset.card_product]
      push_cast
      ring
    exact le_trans (by exact_mod_cast hle_nat) (le_of_eq hcast)
  have hcomb : (2 / 3) * (V.card : ℝ) * (E.card : ℝ) ≤
      (V.card : ℝ) * (H.card : ℝ) := le_trans hinc_lower hinc_upper
  have hVposR : 0 < (V.card : ℝ) := by exact_mod_cast hVpos
  have h1 : (V.card : ℝ) * ((2 / 3) * (E.card : ℝ)) ≤
      (V.card : ℝ) * (H.card : ℝ) := by nlinarith [hcomb]
  have h2 := (mul_le_mul_iff_right₀ hVposR).mp h1
  linarith

lemma hitSet_rudnev_bound
    {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (A : Fin n → ZMod p) (hn : 0 < n)
    (V : Finset (ZMod p)) (hV0 : (0 : ZMod p) ∉ V) (hVpos : 0 < V.card)
    (r : ℝ) (hr0 : 0 < r) (_hr1 : r ≤ 1 / (2 * Real.sqrt 2))
    (hG : ((ballFp A (2 * r)).card : ℝ) < c_2 (2 / 3) * (p : ℝ)) :
    (((hitSetFp V (2 / 3) (ballFp A r)).erase 0).card : ℝ) ≤
      (commonC1 / (V.card : ℝ)) *
        (((ballFp A (2 * r)).card : ℝ) ^ 2 / ((ballFp A r).card : ℝ)) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let H : Finset (ZMod p) := ballFp A r
  let G' : Finset (ZMod p) := ballFp A (2 * r)
  let E : Finset (ZMod p) := (hitSetFp V (2 / 3) H).erase 0
  have hHpos : 0 < H.card := by
    have h0 : (0 : ZMod p) ∈ H := by
      dsimp [H, ballFp]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [distFp_zero hn]; exact le_of_lt hr0⟩
    exact Finset.card_pos.mpr ⟨0, h0⟩
  have hHG : H ⊆ G' := by
    intro x hx
    dsimp [H, G', ballFp] at hx ⊢
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hd : distFp A x ≤ r := hx.2
    nlinarith [hd, hr0]
  have hsum : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 + h2 ∈ G' := by
    intro h1 hh1 h2 hh2
    dsimp [H, G', ballFp] at hh1 hh2 ⊢
    rw [Finset.mem_filter] at hh1 hh2 ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hd1 : distFp A h1 ≤ r := hh1.2
    have hd2 : distFp A h2 ≤ r := hh2.2
    calc distFp A (h1 + h2) ≤ distFp A h1 + distFp A h2 := distFp_subadd A h1 h2
      _ ≤ r + r := add_le_add hd1 hd2
      _ = 2 * r := by ring
  have hE0 : (0 : ZMod p) ∉ E := by
    dsimp [E]
    simp
  have hinc : (2 / 3) * (V.card : ℝ) * (E.card : ℝ) ≤
      (((V ×ˢ E).filter (fun ve => ve.1 * ve.2 ∈ H)).card : ℝ) := by
    have hsum_eq : (((V ×ˢ E).filter (fun ve => ve.1 * ve.2 ∈ H)).card : ℝ) =
        ∑ e ∈ E, (((V.filter (fun v => v * e ∈ H)).card : ℕ) : ℝ) :=
      incidence_sum_eq V E H
    rw [hsum_eq]
    have hconst : (2 / 3) * (V.card : ℝ) * (E.card : ℝ) =
        ∑ e ∈ E, ((2 / 3) * (V.card : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hconst]
    apply Finset.sum_le_sum
    intro e he
    have he_mem : e ∈ hitSetFp V (2 / 3) H := (Finset.mem_erase.mp he).2
    exact (Finset.mem_filter.mp he_mem).2
  have hcore := lemma1_shift_rudnev_fp (p := p) hp2 V E H G' hV0 hE0 hVpos hHpos hHG
    hsum (2 / 3) (by norm_num) (by norm_num) hinc hG
  have heq : 2 * rudnevCR' / ((2 / 3 : ℝ) ^ 5 * (V.card : ℝ)) =
      commonC1 / (V.card : ℝ) := by
    unfold commonC1
    field_simp
  rw [heq] at hcore
  exact hcore

private lemma omega_hit_algebra {n ℓ p r E B : ℝ}
    (hn : 0 < n) (hℓ : 0 < ℓ) (hp : 0 < p) (hr : 0 < r)
    (hE : E ≤ (3 / 2) * B) :
    n * ℓ * E / (p * r) ≤ (3 / 2) * ℓ * (n * B / (p * r)) := by
  have h1 : n * ℓ * E ≤ n * ℓ * ((3 / 2) * B) := by
    apply mul_le_mul_of_nonneg_left hE
    positivity
  have h2 : n * ℓ * E / (p * r) ≤ n * ℓ * ((3 / 2) * B) / (p * r) := by
    apply div_le_div_of_nonneg_right h1 (by positivity)
  calc n * ℓ * E / (p * r) ≤ n * ℓ * ((3 / 2) * B) / (p * r) := h2
    _ = (3 / 2) * ℓ * (n * B / (p * r)) := by
      field_simp [hn.ne', hp.ne', hr.ne']

private lemma omega_rudnev_algebra {n ℓ p r E B B2 aj an : ℝ}
    (hn : 0 < n) (hℓ : 0 < ℓ) (hp : 0 < p) (hr : 0 < r)
    (hB : 0 < B)
    (haj : aj = n * B / (p * r))
    (han : an = n * B2 / (p * (2 * r)))
    (hE : E ≤ (commonC1 / ℓ) * (B2 ^ 2 / B)) :
    n * ℓ * E / (p * r) ≤ 4 * commonC1 * an ^ 2 / aj := by
  have h1 : n * ℓ * E / (p * r) ≤
      n * ℓ * ((commonC1 / ℓ) * (B2 ^ 2 / B)) / (p * r) := by
    apply div_le_div_of_nonneg_right
    · apply mul_le_mul_of_nonneg_left hE
      positivity
    · positivity
  calc n * ℓ * E / (p * r) ≤
        n * ℓ * ((commonC1 / ℓ) * (B2 ^ 2 / B)) / (p * r) := h1
    _ = 4 * commonC1 * an ^ 2 / aj := by
      rw [han, haj]
      field_simp [hn.ne', hℓ.ne', hp.ne', hr.ne', hB.ne']
      ring

private lemma log_halving_bound (b : ℕ → ℝ) :
    ∀ m : ℕ, 1 ≤ m → (∀ j < m, b (j + 1) ≤ (1 / 2) * b j) →
      b m ≤ b 0 / (2 : ℝ) ^ m := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
      intro hm hstep
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · subst hm0
        have h := hstep 0 (by omega)
        have hdiv : (1 / 2) * b 0 = b 0 / 2 := by ring
        linarith [h, hdiv]
      · have h1 := ih (by omega) (fun j hj => hstep j (by omega))
        have h2 := hstep m (by omega)
        have h3 : (1 / 2) * b m ≤ (1 / 2) * (b 0 / (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
        have h4 : (1 / 2) * (b 0 / (2 : ℝ) ^ m) = b 0 / (2 : ℝ) ^ (m + 1) := by
          field_simp
          ring
        calc b (m + 1) ≤ (1 / 2) * b m := h2
          _ ≤ b 0 / (2 : ℝ) ^ (m + 1) := by linarith [h3, h4]


private lemma dyadic_m_bounds (ℓ : ℕ) (hℓ : 10 ^ 6 ≤ ℓ) :
    let m : ℕ := Nat.ceil (Real.log (Real.log (ℓ : ℝ)) / Real.log 2)
    1 ≤ m ∧ Real.log (ℓ : ℝ) ≤ (2 : ℝ) ^ m ∧
      (2 : ℝ) ^ m < 2 * Real.log (ℓ : ℝ) := by
  classical
  intro m
  have hℓ1 : (1 : ℝ) < (ℓ : ℝ) := by
    have : (10 ^ 6 : ℕ) ≤ ℓ := hℓ
    exact_mod_cast (show 1 < ℓ by omega)
  have hlogℓ_gt1 : 1 < Real.log (ℓ : ℝ) := by
    have h3 : Real.exp 1 < (ℓ : ℝ) := by
      have := lt_of_lt_of_le Real.exp_one_lt_three (by norm_num : (3 : ℝ) ≤ (10 ^ 6 : ℝ))
      have hle : (10 ^ 6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hlogℓ_pos : 0 < Real.log (ℓ : ℝ) := lt_trans zero_lt_one hlogℓ_gt1
  have hloglog_pos : 0 < Real.log (Real.log (ℓ : ℝ)) := Real.log_pos hlogℓ_gt1
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy_pos : 0 < Real.log (Real.log (ℓ : ℝ)) / Real.log 2 := by positivity
  let y : ℝ := Real.log (Real.log (ℓ : ℝ)) / Real.log 2
  have hy_le_m : y ≤ (m : ℝ) := Nat.le_ceil y
  have hm_lt : (m : ℝ) < y + 1 := Nat.ceil_lt_add_one (le_of_lt hy_pos)
  have h2y : (2 : ℝ) ^ y = Real.log (ℓ : ℝ) := by
    dsimp [y]
    have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt hlog2pos
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have harg : Real.log 2 * (Real.log (Real.log (ℓ : ℝ)) / Real.log 2) =
        Real.log (Real.log (ℓ : ℝ)) := by field_simp [hlog2ne]
    rw [harg, Real.exp_log hlogℓ_pos]
  have hm1 : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    have : y ≤ 0 := by simpa [hm0] using hy_le_m
    linarith
  have hge : Real.log (ℓ : ℝ) ≤ (2 : ℝ) ^ m := by
    rw [← h2y]
    have hle : y ≤ (m : ℝ) := hy_le_m
    calc (2 : ℝ) ^ y ≤ (2 : ℝ) ^ (m : ℝ) := by
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
      _ = (2 : ℝ) ^ m := by rw [Real.rpow_natCast]
  have hlt : (2 : ℝ) ^ m < 2 * Real.log (ℓ : ℝ) := by
    have hm_lt' : (m : ℝ) < y + 1 := hm_lt
    calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := by rw [Real.rpow_natCast]
      _ < (2 : ℝ) ^ (y + 1) := by
          exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hm_lt'
      _ = (2 : ℝ) ^ y * (2 : ℝ) ^ (1 : ℝ) := by
          exact Real.rpow_add (by norm_num : (0 : ℝ) < 2) y 1
      _ = 2 * Real.log (ℓ : ℝ) := by
          rw [h2y, Real.rpow_one]
          ring
  exact ⟨hm1, hge, hlt⟩


private lemma ball_two_r_card_lt
    {p n : ℕ} [Fact p.Prime] (_hp2 : p ≠ 2) (hn3 : 3 ≤ n)
    (hn_large : 8 / c_2 (2 / 3) < (n : ℝ))
    (hp_large : 8 / c_2 (2 / 3) ≤ (p : ℝ))
    (A : Fin n → ZMod p) (hA : Function.Injective A)
    (r : ℝ) (hr0 : 0 < r) (hr : r ≤ 1 / (2 * Real.sqrt 2)) :
    ((ballFp A (2 * r)).card : ℝ) < c_2 (2 / 3) * (p : ℝ) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : p.Prime := Fact.out
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc2pos : 0 < c_2 (2 / 3) := c_2_pos (by norm_num)
  have h2r_le : 2 * r ≤ 1 / Real.sqrt 2 := by
    have := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)
    have heq : 2 * (1 / (2 * Real.sqrt 2)) = 1 / Real.sqrt 2 := by
      field_simp [ne_of_gt hsqrt2pos]
    rwa [heq] at this
  have hlem := lemma2_sharp_cd_fp (p := p) (n := n) hn3 A hA (2 * r) (by positivity) h2r_le
  have hcoef : 4 * Real.sqrt 2 * (2 * r) ≤ 4 := by
    have h := mul_le_mul_of_nonneg_left h2r_le
      (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt 2)
    have heq : 4 * Real.sqrt 2 * (1 / Real.sqrt 2) = 4 := by
      field_simp [ne_of_gt hsqrt2pos]
    rwa [heq] at h
  have h1 : 4 * Real.sqrt 2 * (2 * r) * (p : ℝ) / (n : ℝ) ≤ 4 * (p : ℝ) / (n : ℝ) := by
    calc 4 * Real.sqrt 2 * (2 * r) * (p : ℝ) / (n : ℝ)
        = (4 * Real.sqrt 2 * (2 * r)) * ((p : ℝ) / (n : ℝ)) := by ring
      _ ≤ 4 * ((p : ℝ) / (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_right hcoef (div_nonneg (le_of_lt hpR) (le_of_lt hnR))
      _ = 4 * (p : ℝ) / (n : ℝ) := by ring
  have h2 : 4 * (p : ℝ) / (n : ℝ) < (c_2 (2 / 3) / 2) * (p : ℝ) := by
    have h4n : 4 / (n : ℝ) < c_2 (2 / 3) / 2 := by
      rw [div_lt_div_iff₀ hnR (by norm_num : (0 : ℝ) < 2)]
      have hnprod : 8 < c_2 (2 / 3) * (n : ℝ) := by
        have := (div_lt_iff₀ hc2pos).mp hn_large
        nlinarith
      nlinarith [hnprod]
    calc 4 * (p : ℝ) / (n : ℝ) = (4 / (n : ℝ)) * (p : ℝ) := by ring
      _ < (c_2 (2 / 3) / 2) * (p : ℝ) := mul_lt_mul_of_pos_right h4n hpR
  have h3 : (1 : ℝ) < (c_2 (2 / 3) / 2) * (p : ℝ) := by
    have hp8 : 8 / c_2 (2 / 3) ≤ (p : ℝ) := hp_large
    have hc2pos' := hc2pos
    have h1p : 1 / (p : ℝ) ≤ c_2 (2 / 3) / 8 := by
      rw [div_le_iff₀ hpR]
      have h8 : 8 ≤ (p : ℝ) * c_2 (2 / 3) := by
        have := (div_le_iff₀ hc2pos).mp hp8
        nlinarith
      have h2 : (c_2 (2 / 3) / 8) * (p : ℝ) = (p : ℝ) * c_2 (2 / 3) / 8 := by ring
      rw [h2, le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
      linarith
    calc (1 : ℝ) = (1 / (p : ℝ)) * (p : ℝ) := by field_simp [ne_of_gt hpR]
      _ ≤ (c_2 (2 / 3) / 8) * (p : ℝ) := mul_le_mul_of_nonneg_right h1p (le_of_lt hpR)
      _ < (c_2 (2 / 3) / 2) * (p : ℝ) := by
          have : c_2 (2 / 3) / 8 < c_2 (2 / 3) / 2 := by
            have h1 : c_2 (2 / 3) / 8 = (1 / 8) * c_2 (2 / 3) := by ring
            have h2 : c_2 (2 / 3) / 2 = (1 / 2) * c_2 (2 / 3) := by ring
            rw [h1, h2]
            apply mul_lt_mul_of_pos_right _ hc2pos
            norm_num
          exact mul_lt_mul_of_pos_right this hpR
  have h4 : 4 * Real.sqrt 2 * (2 * r) * (p : ℝ) / (n : ℝ) + 1 <
      (c_2 (2 / 3) / 2) * (p : ℝ) + (c_2 (2 / 3) / 2) * (p : ℝ) := by
    linarith
  have h5 : (c_2 (2 / 3) / 2) * (p : ℝ) + (c_2 (2 / 3) / 2) * (p : ℝ) =
      c_2 (2 / 3) * (p : ℝ) := by ring
  linarith [hlem, h1, h2, h3, h4, h5]


private lemma dyadic_good_index
    {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ} {ℓ Λ2 C1 A0 : ℝ}
    (hℓ : 0 < ℓ) (hΛ2pos : 0 < Λ2) (hC1pos : 0 < C1)
    (hC1gt : (3 : ℝ) / 8 < C1)
    (_hA0pos : 0 < A0)
    (h_e : Real.exp 1 < Λ2 / A0)
    (ha_pos : ∀ j, j ≤ m → 0 < a j)
    (ha_le : ∀ j, j ≤ m → a j ≤ A0)
    (hlog2m : Real.log ℓ ≤ (2 : ℝ) ^ m) :
    ∃ j < m,
      a j ≤ 2 * (4 * C1 * Λ2) / (3 * ℓ) ∨
      4 * C1 * a (j + 1) ^ 2 / a j ≤ 4 * C1 * Λ2 := by
  classical
  by_cases hex : ∃ j < m, a j ≤ 2 * (4 * C1 * Λ2) / (3 * ℓ)
  · obtain ⟨j, hj, hle⟩ := hex
    exact ⟨j, hj, Or.inl hle⟩
  · have hall : ∀ j < m, 2 * (4 * C1 * Λ2) / (3 * ℓ) < a j := by
      intro j hj
      exact lt_of_not_ge (fun h => hex ⟨j, hj, h⟩)
    by_cases hex2 : ∃ j < m, 4 * C1 * a (j + 1) ^ 2 / a j ≤ 4 * C1 * Λ2
    · obtain ⟨j, hj, hle⟩ := hex2
      exact ⟨j, hj, Or.inr hle⟩
    · exfalso
      have hall2 : ∀ j < m, 4 * C1 * Λ2 < 4 * C1 * a (j + 1) ^ 2 / a j := by
        intro j hj
        exact lt_of_not_ge (fun h => hex2 ⟨j, hj, h⟩)
      have hstep : ∀ j < m, Λ2 * a j < (a (j + 1)) ^ 2 := by
        intro j hj
        have hlt := hall2 j hj
        have hajpos : 0 < a j := ha_pos j (by omega)
        have h4pos : 0 < 4 * C1 := by positivity
        have h1 : (4 * C1 * Λ2) * a j < (4 * C1 * a (j + 1) ^ 2 / a j) * a j :=
          mul_lt_mul_of_pos_right hlt hajpos
        have h2 : (4 * C1 * a (j + 1) ^ 2 / a j) * a j = 4 * C1 * (a (j + 1)) ^ 2 := by
          field_simp [ne_of_gt hajpos]
        have h3 : (4 * C1 * Λ2) * a j = 4 * C1 * (Λ2 * a j) := by ring
        rw [h2, h3] at h1
        exact (mul_lt_mul_iff_right₀ h4pos).mp h1
      let b : ℕ → ℝ := fun j => Real.log (Λ2 / a j)
      have hblog : ∀ j < m, b (j + 1) ≤ (1 / 2) * b j := by
        intro j hj
        have hajpos : 0 < a j := ha_pos j (by omega)
        have haj1pos : 0 < a (j + 1) := ha_pos (j + 1) (by omega)
        have hxpos : 0 < Λ2 / a (j + 1) := div_pos hΛ2pos haj1pos
        have hypos : 0 < Λ2 / a j := div_pos hΛ2pos hajpos
        have hsq : (Λ2 / a (j + 1)) ^ 2 < Λ2 / a j := by
          have h1 := hstep j hj
          have h2 : (Λ2 / a (j + 1)) ^ 2 = Λ2 ^ 2 / (a (j + 1)) ^ 2 := by
            field_simp [ne_of_gt haj1pos]
          rw [h2]
          rw [div_lt_div_iff₀ (pow_pos haj1pos 2) hajpos]
          -- Λ2² * a j < Λ2 * a(j+1)²? need orientation
          have : Λ2 ^ 2 * a j < Λ2 * (a (j + 1)) ^ 2 := by
            have hpos : 0 < Λ2 := hΛ2pos
            have := mul_lt_mul_of_pos_left h1 hpos
            -- Λ2*(Λ2*a_j) < Λ2*a_{j+1}²
            nlinarith [this]
          linarith
        have hlt : Λ2 / a (j + 1) < Real.sqrt (Λ2 / a j) := by
          rw [Real.lt_sqrt (le_of_lt hxpos)]
          exact hsq
        have hloglt := Real.log_lt_log hxpos hlt
        have hlogs : Real.log (Real.sqrt (Λ2 / a j)) = (1 / 2) * b j := by
          rw [Real.log_sqrt (le_of_lt hypos)]
          dsimp [b]
          ring
        dsimp [b]
        linarith
      have hhalf := log_halving_bound b m hm hblog
      have hb0_lt : b 0 < Real.log ℓ := by
        have h0 : 0 < a 0 := ha_pos 0 (by omega)
        have h00 := hall 0 (by omega)
        have hden : 0 < 3 * ℓ := by positivity
        have h1 : Λ2 < a 0 * ℓ := by
          have hmul := mul_lt_mul_of_pos_right h00 hℓ
          have hleft : (2 * (4 * C1 * Λ2) / (3 * ℓ)) * ℓ = 8 * C1 * Λ2 / 3 := by
            field_simp [ne_of_gt hℓ]
            ring
          have h2 : Λ2 < 8 * C1 * Λ2 / 3 := by
            have hC : 1 < 8 * C1 / 3 := by nlinarith [hC1gt]
            have h3 : Λ2 * 1 < Λ2 * (8 * C1 / 3) := mul_lt_mul_of_pos_left hC hΛ2pos
            have heq : Λ2 * (8 * C1 / 3) = 8 * C1 * Λ2 / 3 := by ring
            linarith
          linarith [hmul, hleft, h2]
        have hlt : Λ2 / a 0 < ℓ := by
          rw [div_lt_iff₀ h0]
          nlinarith [h1]
        exact Real.log_lt_log (div_pos hΛ2pos h0) hlt
      have hb0_div : b 0 / (2 : ℝ) ^ m < 1 := by
        have h2mpos : 0 < (2 : ℝ) ^ m := by positivity
        have h1 : Real.log ℓ / (2 : ℝ) ^ m ≤ 1 := by
          rw [div_le_one h2mpos]
          exact hlog2m
        have h2 : b 0 / (2 : ℝ) ^ m < Real.log ℓ / (2 : ℝ) ^ m := by
          exact div_lt_div_of_pos_right hb0_lt h2mpos
        linarith
      have hbm_lt : b m < 1 := lt_of_le_of_lt hhalf hb0_div
      -- hhalf is ≤, so b m ≤ b0/2^m <1
      have hbm_gt : 1 < b m := by
        have ham_le : a m ≤ A0 := ha_le m (le_refl m)
        have h1 : Λ2 / A0 ≤ Λ2 / a m := by
          have hampos : 0 < a m := ha_pos m (le_refl m)
          exact div_le_div_of_nonneg_left (le_of_lt hΛ2pos) hampos ham_le
        have h2 : Real.exp 1 < Λ2 / a m := lt_of_lt_of_le h_e h1
        have := Real.log_lt_log (Real.exp_pos 1) h2
        rwa [Real.log_exp] at this
      linarith


theorem common_good_scale_fp :
    ∃ (N₀ L₀ : ℕ) (Ω_abs : ℝ),
      3 ≤ N₀ ∧ 10 ^ 6 ≤ L₀ ∧ 0 < Ω_abs ∧
      ∀ (n : ℕ), N₀ < n → ∀ (ℓ : ℕ), L₀ ≤ ℓ →
        ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → commonPmin n ℓ ≤ p →
        ∀ (A : Fin n → ZMod p), Function.Injective A →
          ∃ r_star : ℝ,
            1 / (2 * Real.sqrt 2 * Real.log (ℓ : ℝ)) < r_star ∧
            r_star ≤ 1 / (2 * Real.sqrt 2) ∧
            ∀ V : Finset (ZMod p), (0 : ZMod p) ∉ V → V.card = ℓ →
              (((hitSetFp V (2 / 3) (ballFp A r_star)).erase 0).card : ℝ) / (p : ℝ) ≤
                Ω_abs * r_star / ((n : ℝ) * (ℓ : ℝ)) := by
  classical
  let Λ2 : ℝ := 8 * Real.sqrt 2 * Real.exp 1
  let Ωabs : ℝ := 4 * commonC1 * Λ2
  let N0 : ℕ := max (max 3 (Nat.ceil (8 / c_2 (2 / 3)))) (Nat.ceil (16 * Ωabs))
  let L0 : ℕ := 10 ^ 6
  refine ⟨N0, L0, Ωabs, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_rfl
  · have hC1 := commonC1_pos
    have hΛ2 : 0 < Λ2 := by dsimp [Λ2]; positivity
    dsimp [Ωabs]
    exact mul_pos (mul_pos (by norm_num) hC1) hΛ2
  · intro n hn ℓ hℓ p hpinst hp2 hpmin A hA
    have hp : p.Prime := Fact.out
    haveI : NeZero p := ⟨hp.ne_zero⟩
    have hℓ10 : 10 ^ 6 ≤ ℓ := by simpa [L0] using hℓ
    have hℓpos : 0 < ℓ := by omega
    have hnpos : 0 < n := by
      have h1 : 3 ≤ N0 := le_trans (le_max_left _ _) (le_max_left _ _)
      omega
    have hn3 : 3 ≤ n := by
      have h1 : 3 ≤ N0 := le_trans (le_max_left _ _) (le_max_left _ _)
      omega
    have hℓposR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓpos
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hlogℓ_gt1 : 1 < Real.log (ℓ : ℝ) := by
      have h3 : Real.exp 1 < (ℓ : ℝ) := by
        have := lt_of_lt_of_le Real.exp_one_lt_three (by norm_num : (3 : ℝ) ≤ (10 ^ 6 : ℝ))
        have hle : (10 ^ 6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ10
        linarith
      have := Real.log_lt_log (Real.exp_pos 1) h3
      rwa [Real.log_exp] at this
    have hlogℓ_pos : 0 < Real.log (ℓ : ℝ) := lt_trans zero_lt_one hlogℓ_gt1
    let m : ℕ := Nat.ceil (Real.log (Real.log (ℓ : ℝ)) / Real.log 2)
    have hm_bounds : 1 ≤ m ∧ Real.log (ℓ : ℝ) ≤ (2 : ℝ) ^ m ∧
        (2 : ℝ) ^ m < 2 * Real.log (ℓ : ℝ) := by
      simpa [m] using dyadic_m_bounds ℓ hℓ10
    rcases hm_bounds with ⟨hm1, h2m_ge, h2m_lt⟩
    let r : ℕ → ℝ := fun j => (2 : ℝ) ^ j / ((2 : ℝ) ^ m * Real.sqrt 2)
    have hr_pos : ∀ j, 0 < r j := by
      intro j; dsimp [r]; positivity
    have hr_succ : ∀ j, r (j + 1) = 2 * r j := by
      intro j
      dsimp [r]
      rw [pow_succ]
      field_simp [pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0), ne_of_gt hsqrt2pos]
    have hr0_eq : r 0 = 1 / ((2 : ℝ) ^ m * Real.sqrt 2) := by
      dsimp [r]; simp
    have hr0_gt : 1 / (2 * Real.sqrt 2 * Real.log (ℓ : ℝ)) < r 0 := by
      rw [hr0_eq]
      have hdenA : 0 < 2 * Real.sqrt 2 * Real.log (ℓ : ℝ) := by positivity
      have hdenB : 0 < (2 : ℝ) ^ m * Real.sqrt 2 := by positivity
      apply one_div_lt_one_div_of_lt hdenB
      have := mul_lt_mul_of_pos_right h2m_lt hsqrt2pos
      nlinarith [this, hsqrt2pos]
    have hpow_split : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1]
      rw [pow_succ]
    have hr_pred : r (m - 1) = 1 / (2 * Real.sqrt 2) := by
      dsimp [r]
      rw [hpow_split]
      field_simp [pow_ne_zero (m - 1) (by norm_num : (2 : ℝ) ≠ 0), ne_of_gt hsqrt2pos]
    have hr_m : r m = 1 / Real.sqrt 2 := by
      dsimp [r]
      field_simp [pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0), ne_of_gt hsqrt2pos]
    have hr_mono : ∀ i j : ℕ, i ≤ j → r i ≤ r j := by
      intro i j hij
      dsimp [r]
      apply div_le_div_of_nonneg_right
      · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij
      · positivity
    have hr_le_sqrt2 : ∀ j, j ≤ m → r j ≤ 1 / Real.sqrt 2 := by
      intro j hj
      rw [← hr_m]
      exact hr_mono j m hj
    have hr_lt_m_le : ∀ j, j < m → r j ≤ 1 / (2 * Real.sqrt 2) := by
      intro j hj
      have hjm : j ≤ m - 1 := by omega
      rw [← hr_pred]
      exact hr_mono j (m - 1) hjm
    have hp_large : 2 * Real.sqrt 2 * (n : ℝ) * ((ℓ : ℝ) + 1) ≤ (p : ℝ) := by
      have hpmin1 : Nat.ceil (2 * Real.sqrt 2 * (n : ℝ) * ((ℓ : ℝ) + 1)) ≤ p := by
        have hle1 : Nat.ceil (2 * Real.sqrt 2 * (n : ℝ) * ((ℓ : ℝ) + 1)) ≤
            commonPmin n ℓ := by
          dsimp [commonPmin]
          exact le_max_left _ _
        exact le_trans hle1 hpmin
      have h1 := Nat.le_ceil (2 * Real.sqrt 2 * (n : ℝ) * ((ℓ : ℝ) + 1))
      have h2 : (Nat.ceil (2 * Real.sqrt 2 * (n : ℝ) * ((ℓ : ℝ) + 1)) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast hpmin1
      exact le_trans h1 h2
    let B : ℕ → Finset (ZMod p) := fun j => ballFp A (r j)
    let a : ℕ → ℝ := fun j => (n : ℝ) * ((B j).card : ℝ) / ((p : ℝ) * r j)
    have hB_mem0 : ∀ j, (0 : ZMod p) ∈ B j := by
      intro j
      dsimp [B, ballFp]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [distFp_zero hnpos]; exact le_of_lt (hr_pos j)⟩
    have hB_pos : ∀ j, 0 < (B j).card := by
      intro j
      exact Finset.card_pos.mpr ⟨0, hB_mem0 j⟩
    have ha_pos : ∀ j, j ≤ m → 0 < a j := by
      intro j hj
      dsimp [a]
      have hcard : (0 : ℝ) < ((B j).card : ℝ) := by exact_mod_cast hB_pos j
      have hden : 0 < (p : ℝ) * r j := mul_pos hpR (hr_pos j)
      exact div_pos (mul_pos hnR hcard) hden
    have ha_le : ∀ j, j ≤ m → a j ≤ 4 * Real.sqrt 2 + 1 := by
      intro j hj
      have hlem := lemma2_sharp_cd_fp (p := p) (n := n) hn3 A hA (r j) (hr_pos j) (hr_le_sqrt2 j hj)
      have hnpr : (n : ℝ) / ((p : ℝ) * r j) ≤ 1 := by
        have hrj_gt : 1 / (2 * Real.sqrt 2 * Real.log (ℓ : ℝ)) < r j :=
          lt_of_lt_of_le hr0_gt (hr_mono 0 j (Nat.zero_le j))
        have hdenlog : 0 < 2 * Real.sqrt 2 * Real.log (ℓ : ℝ) := by positivity
        have hlog_le : Real.log (ℓ : ℝ) ≤ (ℓ : ℝ) + 1 := by
          have := Real.log_le_sub_one_of_pos hℓposR
          linarith
        have h3 : (n : ℝ) * (2 * Real.sqrt 2 * Real.log (ℓ : ℝ)) ≤
            (n : ℝ) * (2 * Real.sqrt 2 * ((ℓ : ℝ) + 1)) := by
          have h3' := mul_le_mul_of_nonneg_left hlog_le
            (by positivity : (0 : ℝ) ≤ (n : ℝ) * (2 * Real.sqrt 2))
          nlinarith [h3']
        have h4 : (n : ℝ) * (2 * Real.sqrt 2 * ((ℓ : ℝ) + 1)) =
            2 * Real.sqrt 2 * (n : ℝ) * ((ℓ : ℝ) + 1) := by ring
        have h5 : (n : ℝ) * (2 * Real.sqrt 2 * Real.log (ℓ : ℝ)) ≤ (p : ℝ) := by
          rw [h4] at h3
          linarith [h3, hp_large]
        rw [div_le_one (mul_pos hpR (hr_pos j))]
        have h1 : (1 / (2 * Real.sqrt 2 * Real.log (ℓ : ℝ))) * (p : ℝ) < r j * (p : ℝ) :=
          mul_lt_mul_of_pos_right hrj_gt hpR
        have h2 : (1 / (2 * Real.sqrt 2 * Real.log (ℓ : ℝ))) * (p : ℝ) =
            (p : ℝ) / (2 * Real.sqrt 2 * Real.log (ℓ : ℝ)) := by ring
        rw [h2] at h1
        have h3 : (n : ℝ) ≤ (p : ℝ) / (2 * Real.sqrt 2 * Real.log (ℓ : ℝ)) := by
          rw [le_div_iff₀ hdenlog]
          linarith [h5]
        have h4 : (p : ℝ) * r j = r j * (p : ℝ) := by ring
        linarith [h1, h3, h4]
      have hden : 0 < (p : ℝ) * r j := mul_pos hpR (hr_pos j)
      have h1 : a j ≤ 4 * Real.sqrt 2 + (n : ℝ) / ((p : ℝ) * r j) := by
        dsimp [a, B]
        rw [div_le_iff₀ hden]
        have := mul_le_mul_of_nonneg_left hlem (le_of_lt hnR)
        have heq : (n : ℝ) * (4 * Real.sqrt 2 * (r j) * (p : ℝ) / (n : ℝ) + 1) =
            4 * Real.sqrt 2 * (r j) * (p : ℝ) + (n : ℝ) := by
          field_simp [ne_of_gt hnR]
        rw [heq] at this
        have h2 : (4 * Real.sqrt 2 + (n : ℝ) / ((p : ℝ) * r j)) * ((p : ℝ) * r j) =
            4 * Real.sqrt 2 * ((p : ℝ) * r j) + (n : ℝ) := by
          field_simp [ne_of_gt hpR, ne_of_gt (hr_pos j)]
        rw [h2]
        nlinarith [this]
      linarith [h1, hnpr]
    have hC1gt : (3 : ℝ) / 8 < commonC1 := by nlinarith [commonC1_ge_one]
    have hA0pos : 0 < 4 * Real.sqrt 2 + 1 := by positivity
    have hΛ2pos : 0 < Λ2 := by dsimp [Λ2]; positivity
    have h_e : Real.exp 1 < Λ2 / (4 * Real.sqrt 2 + 1) := by
      dsimp [Λ2]
      rw [lt_div_iff₀ hA0pos]
      have h1 : 4 * Real.sqrt 2 + 1 < 8 * Real.sqrt 2 := by
        nlinarith [Real.one_lt_sqrt_two]
      have h2 : 0 < Real.exp 1 := Real.exp_pos 1
      have h3 := mul_lt_mul_of_pos_right h1 h2
      nlinarith [h3]
    have hgood := dyadic_good_index (m := m) hm1 (a := a) (ℓ := (ℓ : ℝ))
      (Λ2 := Λ2) (C1 := commonC1) (A0 := 4 * Real.sqrt 2 + 1)
      hℓposR hΛ2pos commonC1_pos hC1gt hA0pos h_e ha_pos ha_le h2m_ge
    rcases hgood with ⟨j0, hj0_lt, hcase⟩
    refine ⟨r j0, ?_, ?_, ?_⟩
    · exact lt_of_lt_of_le hr0_gt (hr_mono 0 j0 (Nat.zero_le j0))
    · exact hr_lt_m_le j0 hj0_lt
    · intro V hV0 hVcard
      have hVpos : 0 < V.card := by rw [hVcard]; exact hℓpos
      let E : Finset (ZMod p) := (hitSetFp V (2 / 3) (B j0)).erase 0
      have hE_hit : (E.card : ℝ) ≤ (3 / 2) * ((B j0).card : ℝ) := by
        dsimp [E, B]
        exact hitSet_erase_card_le V (ballFp A (r j0)) hV0 hVpos
      have hΩ_hit : (n : ℝ) * (ℓ : ℝ) * (E.card : ℝ) / ((p : ℝ) * r j0) ≤
          (3 / 2) * (ℓ : ℝ) * a j0 := by
        have h := omega_hit_algebra (n := (n : ℝ)) (ℓ := (ℓ : ℝ)) (p := (p : ℝ))
          (r := r j0) (E := (E.card : ℝ)) (B := ((B j0).card : ℝ))
          hnR hℓposR hpR (hr_pos j0) hE_hit
        simpa [a] using h
      have hΩ_le : (n : ℝ) * (ℓ : ℝ) * (E.card : ℝ) / ((p : ℝ) * r j0) ≤ Ωabs := by
        rcases hcase with hleft | hright
        · calc (n : ℝ) * (ℓ : ℝ) * (E.card : ℝ) / ((p : ℝ) * r j0)
            ≤ (3 / 2) * (ℓ : ℝ) * a j0 := hΩ_hit
            _ ≤ (3 / 2) * (ℓ : ℝ) * (2 * Ωabs / (3 * (ℓ : ℝ))) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                dsimp [Ωabs, Λ2] at hleft ⊢
                exact hleft
            _ = Ωabs := by
                field_simp [ne_of_gt hℓposR]
        · -- use Rudnev bound
          have hug : Ωabs = 4 * commonC1 * Λ2 := rfl
          have hN0ceil : Nat.ceil (8 / c_2 (2 / 3)) ≤ N0 :=
            le_trans (le_max_right 3 _) (le_max_left _ _)
          have hn_large : 8 / c_2 (2 / 3) < (n : ℝ) := by
            have h1 : Nat.ceil (8 / c_2 (2 / 3)) < n := lt_of_le_of_lt hN0ceil hn
            have h2 : (Nat.ceil (8 / c_2 (2 / 3)) : ℝ) < (n : ℝ) := by exact_mod_cast h1
            have h3 := Nat.le_ceil (8 / c_2 (2 / 3))
            exact lt_of_le_of_lt h3 h2
          have hpmin_c2 : Nat.ceil (8 / c_2 (2 / 3)) ≤ p := by
            have hle2 : Nat.ceil (8 / c_2 (2 / 3)) ≤ commonPmin n ℓ := by
              dsimp [commonPmin]
              exact le_trans (le_max_left _ _) (le_max_right _ _)
            exact le_trans hle2 hpmin
          have hp_large_c2 : 8 / c_2 (2 / 3) ≤ (p : ℝ) := by
            have h1 := Nat.le_ceil (8 / c_2 (2 / 3))
            have h2 : (Nat.ceil (8 / c_2 (2 / 3)) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpmin_c2
            exact le_trans h1 h2
          have hG := ball_two_r_card_lt (p := p) (n := n) hp2 hn3 hn_large hp_large_c2
            A hA (r j0) (hr_pos j0) (hr_lt_m_le j0 hj0_lt)
          have hE_rud : (E.card : ℝ) ≤
              (commonC1 / (ℓ : ℝ)) *
                (((ballFp A (2 * r j0)).card : ℝ) ^ 2 / ((B j0).card : ℝ)) := by
            have := hitSet_rudnev_bound (p := p) hp2 A hnpos V hV0 hVpos
              (r j0) (hr_pos j0) (hr_lt_m_le j0 hj0_lt) hG
            dsimp [E, B]
            rw [hVcard] at this
            exact this
          have hBpos : 0 < ((B j0).card : ℝ) := by exact_mod_cast hB_pos j0
          have hE_rud' : (E.card : ℝ) ≤ (commonC1 / (ℓ : ℝ)) *
              (((ballFp A (2 * r j0)).card : ℝ) ^ 2 / ((ballFp A (r j0)).card : ℝ)) := by
            simpa [B] using hE_rud
          have han : a (j0 + 1) =
              (n : ℝ) * ((ballFp A (2 * r j0)).card : ℝ) / ((p : ℝ) * (2 * r j0)) := by
            dsimp [a, B]
            rw [hr_succ j0]
          have hΩ_rud := omega_rudnev_algebra (n := (n : ℝ)) (ℓ := (ℓ : ℝ))
            (p := (p : ℝ)) (r := r j0) (E := (E.card : ℝ))
            (B := ((ballFp A (r j0)).card : ℝ))
            (B2 := ((ballFp A (2 * r j0)).card : ℝ))
            (aj := a j0) (an := a (j0 + 1))
            hnR hℓposR hpR (hr_pos j0) hBpos rfl han hE_rud'
          calc (n : ℝ) * (ℓ : ℝ) * (E.card : ℝ) / ((p : ℝ) * r j0)
              ≤ 4 * commonC1 * a (j0 + 1) ^ 2 / a j0 := hΩ_rud
            _ ≤ Ωabs := by
                dsimp [Ωabs, Λ2] at hright ⊢
                exact hright
      have hfinal : (E.card : ℝ) / (p : ℝ) ≤
          Ωabs * r j0 / ((n : ℝ) * (ℓ : ℝ)) := by
        have hpos_r : 0 < r j0 := hr_pos j0
        have hpos_nl : 0 < (n : ℝ) * (ℓ : ℝ) := by positivity
        have hmult := mul_le_mul_of_nonneg_right hΩ_le (by positivity : (0 : ℝ) ≤ r j0 / ((n : ℝ) * (ℓ : ℝ)))
        have heqL : (n : ℝ) * (ℓ : ℝ) * (E.card : ℝ) / ((p : ℝ) * r j0) *
            (r j0 / ((n : ℝ) * (ℓ : ℝ))) = (E.card : ℝ) / (p : ℝ) := by
          field_simp [ne_of_gt hnR, ne_of_gt hℓposR, ne_of_gt hpR, ne_of_gt hpos_r]
        have heqR : Ωabs * (r j0 / ((n : ℝ) * (ℓ : ℝ))) =
            Ωabs * r j0 / ((n : ℝ) * (ℓ : ℝ)) := by ring
        rw [heqL, heqR] at hmult
        exact hmult
      dsimp [E] at hfinal ⊢
      exact hfinal



private lemma zExp_eq_one_iff (a : ℝ) :
    zExp a = 1 ↔ ∃ m : ℤ, a = (m : ℝ) := by
  unfold zExp
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, h⟩
    have him := congrArg Complex.im h
    have hlhs : (((2 * Real.pi * a : ℝ) : ℂ) * Complex.I).im = 2 * Real.pi * a := by
      simp
    have hrhs : ((n : ℂ) * (2 * ↑Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
      simp
    rw [hlhs, hrhs] at him
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have : a = (n : ℝ) := by
      field_simp [hpi] at him
      linarith
    exact ⟨n, this⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    ring

private lemma distFp_eq_zero_iff {p n : ℕ} [Fact p.Prime]
    (A : Fin n → ZMod p) (hA : Function.Injective A) (hn : 2 ≤ n) (ξ : ZMod p) :
    distFp A ξ = 0 ↔ ξ = 0 := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  constructor
  · intro hdist
    have hnpos : 0 < n := by omega
    have hnorm1 : ‖charFp A ξ‖ = 1 := by
      have hsq : (distFp A ξ) ^ 2 = 0 := by rw [hdist]; ring
      rw [distFp_sq] at hsq
      have h2 : ‖charFp A ξ‖ ^ 2 = 1 := by linarith
      have hnn : 0 ≤ ‖charFp A ξ‖ := norm_nonneg _
      nlinarith
    let w : Fin n → ℂ := fun i => zExp ((ξ.val : ℝ) / (p : ℝ) * ((A i).val : ℝ))
    have hw : ∀ i, ‖w i‖ = 1 := by intro i; exact zExp_norm _
    have hchar : charFp A ξ = (1 / (Fintype.card (Fin n) : ℂ)) * ∑ i, w i := by
      rw [charFp_eq_zExp]
      simp [w]
    have hN : 0 < Fintype.card (Fin n) := by simpa using hnpos
    have hid := one_sub_normSq_avg_eq hN w hw
    rw [Fintype.card_fin] at hid
    have hchar' : charFp A ξ = (1 / (n : ℂ)) * ∑ i, w i := by
      simpa [Fintype.card_fin] using hchar
    rw [← hchar'] at hid
    have hnorm1sq : ‖charFp A ξ‖ ^ 2 = 1 := by rw [hnorm1]; norm_num
    rw [hnorm1sq] at hid
    have hcoefpos : 0 < 1 / (2 * (n : ℝ) ^ 2) := by positivity
    have hsum0 : (∑ i : Fin n, ∑ j : Fin n, ‖w i - w j‖ ^ 2) = 0 := by
      have hmul : (1 / (2 * (n : ℝ) ^ 2)) *
          (∑ i : Fin n, ∑ j : Fin n, ‖w i - w j‖ ^ 2) = 0 := by linarith [hid]
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hcoefpos)
    have hinner_zero : ∀ i : Fin n, (∑ j : Fin n, ‖w i - w j‖ ^ 2) = 0 := by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ ∑ j : Fin n, ‖w i - w j‖ ^ 2 := by
        intro i _; apply Finset.sum_nonneg; intro j _; positivity
      have h := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0
      intro i; exact h i (Finset.mem_univ i)
    have hterm_zero : ∀ i j : Fin n, ‖w i - w j‖ ^ 2 = 0 := by
      intro i j
      have hnonneg : ∀ j' ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ ‖w i - w j'‖ ^ 2 := by
        intro j' _; positivity
      have h := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (hinner_zero i)
      exact h j (Finset.mem_univ j)
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      simp [i0, i1] at this
    have hw_eq : w i0 = w i1 := by
      have hsq := hterm_zero i0 i1
      have hnn : 0 ≤ ‖w i0 - w i1‖ := norm_nonneg _
      have hnorm0 : ‖w i0 - w i1‖ = 0 := by nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hratio : zExp (((ξ.val : ℝ) / (p : ℝ)) *
        (((A i0).val : ℝ) - ((A i1).val : ℝ))) = 1 := by
      have h1 : zExp (((ξ.val : ℝ) / (p : ℝ)) *
          (((A i0).val : ℝ) - ((A i1).val : ℝ))) =
          zExp (((ξ.val : ℝ) / (p : ℝ)) * ((A i0).val : ℝ)) *
            (starRingEnd ℂ) (zExp (((ξ.val : ℝ) / (p : ℝ)) * ((A i1).val : ℝ))) := by
        have harg : ((ξ.val : ℝ) / (p : ℝ)) *
            (((A i0).val : ℝ) - ((A i1).val : ℝ)) =
            ((ξ.val : ℝ) / (p : ℝ)) * ((A i0).val : ℝ) -
              ((ξ.val : ℝ) / (p : ℝ)) * ((A i1).val : ℝ) := by ring
        rw [harg, zExp_sub]
      have hnormw : w i0 * (starRingEnd ℂ) (w i0) = 1 := by
        have := Complex.mul_conj' (w i0)
        rw [this, hw i0]
        norm_num
      rw [h1]
      have hw0 : w i0 = zExp (((ξ.val : ℝ) / (p : ℝ)) * ((A i0).val : ℝ)) := rfl
      have hw1 : w i1 = zExp (((ξ.val : ℝ) / (p : ℝ)) * ((A i1).val : ℝ)) := rfl
      rw [← hw0, ← hw1, ← hw_eq]
      exact hnormw
    obtain ⟨m, hm⟩ := (zExp_eq_one_iff _).mp hratio
    have hmul : ((ξ.val : ℝ) / (p : ℝ)) *
        (((A i0).val : ℝ) - ((A i1).val : ℝ)) = (m : ℝ) := hm
    have hreal : (ξ.val : ℝ) * (((A i0).val : ℝ) - ((A i1).val : ℝ)) =
        (m : ℝ) * (p : ℝ) := by
      field_simp [ne_of_gt hpR] at hmul
      linarith
    have hint : (ξ.val : ℤ) * (((A i0).val : ℤ) - ((A i1).val : ℤ)) =
        m * (p : ℤ) := by
      exact_mod_cast hreal
    have hz : ((ξ.val : ℤ) : ZMod p) *
        ((((A i0).val : ℤ) : ZMod p) - (((A i1).val : ℤ) : ZMod p)) = 0 := by
      have := congrArg (fun z : ℤ => (z : ZMod p)) hint
      push_cast at this
      simpa using this
    have hz' : ξ * (A i0 - A i1) = 0 := by
      have h1 : ((ξ.val : ℕ) : ZMod p) = ξ := ZMod.natCast_zmod_val ξ
      have h2 : (((A i0).val : ℕ) : ZMod p) = A i0 := ZMod.natCast_zmod_val _
      have h3 : (((A i1).val : ℕ) : ZMod p) = A i1 := ZMod.natCast_zmod_val _
      simpa [h1, h2, h3] using hz
    have hdiff_ne : A i0 - A i1 ≠ 0 := sub_ne_zero.mpr (hA.ne h01)
    exact (mul_eq_zero.mp hz').resolve_right hdiff_ne
  · intro hξ
    subst hξ
    exact distFp_zero (by omega) A


private lemma val_mul_mod (p : ℕ) [NeZero p] (a b : ZMod p) :
    (a * b).val % p = (a.val * b.val) % p := by
  have h1 : (((a * b).val : ℕ) : ZMod p) = a * b := ZMod.natCast_zmod_val _
  have h2 : ((((a.val * b.val : ℕ) : ℕ)) : ZMod p) = a * b := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have heq : (((a * b).val : ℕ) : ZMod p) = ((((a.val * b.val : ℕ)) : ℕ) : ZMod p) := by
    rw [h1, h2]
  exact (ZMod.natCast_eq_natCast_iff' (a * b).val (a.val * b.val) p).mp heq

lemma zExp_val_div_eq_stdAddChar (p : ℕ) [NeZero p] (z : ZMod p) :
    zExp ((z.val : ℝ) / (p : ℝ)) = ZMod.stdAddChar z := by
  unfold zExp
  have hcoe : ZMod.stdAddChar z =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z.val : ℂ) / (p : ℂ)) := by
    have h := ZMod.stdAddChar_coe (N := p) (j := (z.val : ℤ))
    have hj : (((z.val : ℤ) : ℤ) : ZMod p) = z := by
      push_cast
      exact ZMod.natCast_zmod_val z
    rwa [hj] at h
  rw [hcoe]
  congr 1
  push_cast
  ring

lemma charFp_eq_stdAddChar {p n : ℕ} [NeZero p] (A : Fin n → ZMod p) (ξ : ZMod p) :
    charFp A ξ = (1 / (n : ℂ)) * ∑ i : Fin n, ZMod.stdAddChar (A i * ξ) := by
  rw [charFp_eq_zExp]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← zExp_val_div_eq_stdAddChar p (A i * ξ)]
  have hmod := val_mul_mod p (A i) ξ
  have hmod' : (A i * ξ).val % p = (ξ.val * (A i).val) % p := by
    rw [hmod]
    ring_nf
  have hExp := zExp_nat_div_mod_eq p (A i * ξ).val (ξ.val * (A i).val) hmod'
  have harg : (ξ.val : ℝ) / (p : ℝ) * ((A i).val : ℝ) =
      (((ξ.val * (A i).val : ℕ) : ℝ)) / (p : ℝ) := by
    push_cast
    ring
  rw [harg, hExp]

private lemma stdAddChar_finset_sum {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι)
    (f : ι → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma stdAddChar_univ_sum {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι]
    (f : ι → ZMod p) :
    ZMod.stdAddChar (∑ i : ι, f i) = ∏ i : ι, ZMod.stdAddChar (f i) := by
  simpa using stdAddChar_finset_sum (Finset.univ : Finset ι) f

private lemma sum_stdAddChar_mul_eq (p : ℕ) [Fact p.Prime] (y : ZMod p) :
    (∑ ξ : ZMod p, ZMod.stdAddChar (ξ * y)) = if y = 0 then (p : ℂ) else 0 := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hterm : ∀ ξ : ZMod p,
      ZMod.stdAddChar (ξ * y) = zExp ((ξ.val : ℝ) / (p : ℝ) * (y.val : ℝ)) := by
    intro ξ
    rw [← zExp_val_div_eq_stdAddChar p (ξ * y)]
    have hmod := val_mul_mod p ξ y
    have hExp := zExp_nat_div_mod_eq p (ξ * y).val (ξ.val * y.val) hmod
    rw [hExp]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun ξ _ => hterm ξ)]
  have hcast : (y.val : ℝ) = ((y.val : ℤ) : ℝ) := by norm_num
  simp_rw [hcast]
  rw [zlog_zmod_orthogonality p (y.val : ℤ)]
  by_cases hy : y = 0
  · subst hy
    simp
  · have hndvd : ¬ ((p : ℤ) ∣ (y.val : ℤ)) := by
      intro hdvd
      have hlt : y.val < p := ZMod.val_lt y
      have hdvd_nat : p ∣ y.val := by exact_mod_cast hdvd
      have hvalne : y.val ≠ 0 := by
        intro h0
        apply hy
        rw [← ZMod.natCast_zmod_val y, h0]
        simp
      have hposv : 0 < y.val := Nat.pos_of_ne_zero hvalne
      have hle : p ≤ y.val := Nat.le_of_dvd hposv hdvd_nat
      omega
    rw [if_neg hndvd, if_neg hy]

private lemma charFp_norm_le_exp_neg_half {p n : ℕ} (A : Fin n → ZMod p) (ξ : ZMod p) :
    ‖charFp A ξ‖ ≤ Real.exp (-(1 / 2) * (distFp A ξ) ^ 2) := by
  let u : ℝ := (distFp A ξ) ^ 2
  have hnorm : ‖charFp A ξ‖ = Real.sqrt (1 - u) := by
    have hn : 0 ≤ ‖charFp A ξ‖ := norm_nonneg _
    have h1 : (1 - u) = ‖charFp A ξ‖ ^ 2 := by
      dsimp [u]
      rw [distFp_sq]
      ring
    rw [h1]
    have hs : Real.sqrt (‖charFp A ξ‖ ^ 2) = ‖charFp A ξ‖ :=
      (Real.sqrt_eq_iff_eq_sq (by positivity) hn).mpr (by ring)
    exact hs.symm
  rw [hnorm]
  have h1 : 1 - u ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u)
    linarith
  have hsqrt_le : Real.sqrt (1 - u) ≤ Real.sqrt (Real.exp (-u)) :=
    Real.sqrt_le_sqrt h1
  have hexp_sqrt : Real.sqrt (Real.exp (-u)) = Real.exp (-(1 / 2) * u) := by
    apply (Real.sqrt_eq_iff_eq_sq (le_of_lt (Real.exp_pos (-u)))
      (le_of_lt (Real.exp_pos (-(1 / 2) * u)))).mpr
    calc Real.exp (-u) = Real.exp (-(1 / 2) * u) * Real.exp (-(1 / 2) * u) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ = Real.exp (-(1 / 2) * u) ^ 2 := by ring
  rw [hexp_sqrt] at hsqrt_le
  simpa [u] using hsqrt_le


noncomputable def PhiFp {p n ℓ : ℕ} (A : Fin n → ZMod p) (V : Fin ℓ → ZMod p)
    (ξ : ZMod p) : ℝ :=
  ∑ j : Fin ℓ, (distFp A (V j * ξ)) ^ 2

private lemma iidAtomProbFp_eq_fourier {p n ℓ : ℕ} [Fact p.Prime]
    (hn : 0 < n) (A : Fin n → ZMod p) (V : Fin ℓ → ZMod p) (x : ZMod p) :
    (iidAtomProbFp A V x : ℂ) =
      (1 / (p : ℂ)) * ∑ ξ : ZMod p,
        ZMod.stdAddChar (-(x * ξ)) * ∏ j : Fin ℓ, charFp A (V j * ξ) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let Sf : (Fin ℓ → Fin n) → ZMod p := fun f => ∑ j : Fin ℓ, V j * A (f j)
  have hprob : (iidAtomProbFp A V x : ℂ) =
      (1 / (n : ℂ) ^ ℓ) *
        ∑ f : Fin ℓ → Fin n, (if Sf f = x then (1 : ℂ) else 0) := by
    unfold iidAtomProbFp
    change ((((Finset.univ.filter fun f : Fin ℓ → Fin n => Sf f = x).card : ℝ) /
      (n : ℝ) ^ ℓ : ℝ) : ℂ) =
      (1 / (n : ℂ) ^ ℓ) *
        ∑ f : Fin ℓ → Fin n, (if Sf f = x then (1 : ℂ) else 0)
    have hsum : (∑ f : Fin ℓ → Fin n, (if Sf f = x then (1 : ℂ) else 0)) =
        (((Finset.univ.filter fun f : Fin ℓ → Fin n => Sf f = x).card : ℕ) : ℂ) := by
      rw [← Finset.sum_boole (fun f : Fin ℓ → Fin n => Sf f = x) Finset.univ]
    rw [hsum]
    push_cast
    field_simp [pow_ne_zero ℓ hnC]
  have hind : ∀ f : Fin ℓ → Fin n,
      (if Sf f = x then (1 : ℂ) else 0) =
        (1 / (p : ℂ)) * ∑ ξ : ZMod p, ZMod.stdAddChar (ξ * (Sf f - x)) := by
    intro f
    by_cases hfx : Sf f = x
    · have hsub : Sf f - x = 0 := sub_eq_zero.mpr hfx
      rw [if_pos hfx, hsub, sum_stdAddChar_mul_eq p 0]
      simp
    · have hsub : Sf f - x ≠ 0 := by
        intro h0; exact hfx (sub_eq_zero.mp h0)
      rw [if_neg hfx, sum_stdAddChar_mul_eq p (Sf f - x), if_neg hsub]
      simp
  have hsumf : (∑ f : Fin ℓ → Fin n, (if Sf f = x then (1 : ℂ) else 0)) =
      (1 / (p : ℂ)) * ∑ ξ : ZMod p,
        ∑ f : Fin ℓ → Fin n, ZMod.stdAddChar (ξ * (Sf f - x)) := by
    calc (∑ f : Fin ℓ → Fin n, (if Sf f = x then (1 : ℂ) else 0))
        = ∑ f : Fin ℓ → Fin n, (1 / (p : ℂ)) *
            ∑ ξ : ZMod p, ZMod.stdAddChar (ξ * (Sf f - x)) := by
          apply Finset.sum_congr rfl; intro f _; exact hind f
      _ = (1 / (p : ℂ)) * ∑ f : Fin ℓ → Fin n,
            ∑ ξ : ZMod p, ZMod.stdAddChar (ξ * (Sf f - x)) := by
          rw [Finset.mul_sum]
      _ = (1 / (p : ℂ)) * ∑ ξ : ZMod p,
            ∑ f : Fin ℓ → Fin n, ZMod.stdAddChar (ξ * (Sf f - x)) := by
          congr 1
          rw [Finset.sum_comm]
  have hfactor : ∀ ξ : ZMod p, ∀ f : Fin ℓ → Fin n,
      ZMod.stdAddChar (ξ * (Sf f - x)) =
        ZMod.stdAddChar (-(x * ξ)) *
          ∏ j : Fin ℓ, ZMod.stdAddChar (ξ * (V j * A (f j))) := by
    intro ξ f
    have harg : ξ * (Sf f - x) = -(x * ξ) + ∑ j : Fin ℓ, ξ * (V j * A (f j)) := by
      dsimp [Sf]
      have hsum : ξ * (∑ j : Fin ℓ, V j * A (f j)) =
          ∑ j : Fin ℓ, ξ * (V j * A (f j)) := by
        rw [Finset.mul_sum]
      calc ξ * ((∑ j : Fin ℓ, V j * A (f j)) - x)
          = ξ * (∑ j : Fin ℓ, V j * A (f j)) - ξ * x := by rw [mul_sub]
        _ = (∑ j : Fin ℓ, ξ * (V j * A (f j))) - ξ * x := by rw [hsum]
        _ = -(x * ξ) + ∑ j : Fin ℓ, ξ * (V j * A (f j)) := by ring
    rw [harg, AddChar.map_add_eq_mul, stdAddChar_univ_sum]
  have hprod_sum : ∀ ξ : ZMod p,
      (∑ f : Fin ℓ → Fin n, ∏ j : Fin ℓ, ZMod.stdAddChar (ξ * (V j * A (f j)))) =
        ∏ j : Fin ℓ, (∑ i : Fin n, ZMod.stdAddChar (ξ * (V j * A i))) := by
    intro ξ
    exact (Fintype.prod_sum (fun (j : Fin ℓ) (i : Fin n) =>
      ZMod.stdAddChar (ξ * (V j * A i)))).symm
  have hinner : ∀ ξ : ZMod p, ∀ j : Fin ℓ,
      (∑ i : Fin n, ZMod.stdAddChar (ξ * (V j * A i))) =
        (n : ℂ) * charFp A (V j * ξ) := by
    intro ξ j
    have h := charFp_eq_stdAddChar (A := A) (ξ := V j * ξ)
    rw [h]
    have hsum_eq : (∑ i : Fin n, ZMod.stdAddChar (ξ * (V j * A i))) =
        ∑ i : Fin n, ZMod.stdAddChar (A i * (V j * ξ)) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    rw [hsum_eq]
    have hnn : (n : ℂ) * (1 / (n : ℂ)) = 1 := by field_simp [hnC]
    symm
    calc (n : ℂ) * ((1 / (n : ℂ)) *
          ∑ i : Fin n, ZMod.stdAddChar (A i * (V j * ξ)))
        = ((n : ℂ) * (1 / (n : ℂ))) *
          ∑ i : Fin n, ZMod.stdAddChar (A i * (V j * ξ)) := by ring
      _ = ∑ i : Fin n, ZMod.stdAddChar (A i * (V j * ξ)) := by
          rw [hnn]
          ring
  have hinner_sum : ∀ ξ : ZMod p,
      (∑ f : Fin ℓ → Fin n, ZMod.stdAddChar (ξ * (Sf f - x))) =
        ZMod.stdAddChar (-(x * ξ)) *
          ((n : ℂ) ^ ℓ * ∏ j : Fin ℓ, charFp A (V j * ξ)) := by
    intro ξ
    calc ∑ f : Fin ℓ → Fin n, ZMod.stdAddChar (ξ * (Sf f - x))
        = ∑ f : Fin ℓ → Fin n, ZMod.stdAddChar (-(x * ξ)) *
            ∏ j : Fin ℓ, ZMod.stdAddChar (ξ * (V j * A (f j))) := by
          apply Finset.sum_congr rfl; intro f _; exact hfactor ξ f
      _ = ZMod.stdAddChar (-(x * ξ)) *
            ∑ f : Fin ℓ → Fin n, ∏ j : Fin ℓ, ZMod.stdAddChar (ξ * (V j * A (f j))) := by
          rw [Finset.mul_sum]
      _ = ZMod.stdAddChar (-(x * ξ)) *
            ∏ j : Fin ℓ, (∑ i : Fin n, ZMod.stdAddChar (ξ * (V j * A i))) := by
          rw [hprod_sum ξ]
      _ = ZMod.stdAddChar (-(x * ξ)) *
            ∏ j : Fin ℓ, ((n : ℂ) * charFp A (V j * ξ)) := by
          congr 1
          apply Finset.prod_congr rfl; intro j _; exact hinner ξ j
      _ = ZMod.stdAddChar (-(x * ξ)) *
            ((n : ℂ) ^ ℓ * ∏ j : Fin ℓ, charFp A (V j * ξ)) := by
          congr 1
          rw [Finset.prod_mul_distrib]
          simp [Finset.prod_const, Fintype.card_fin]
  calc (iidAtomProbFp A V x : ℂ)
      = (1 / (n : ℂ) ^ ℓ) *
          ∑ f : Fin ℓ → Fin n, (if Sf f = x then (1 : ℂ) else 0) := hprob
    _ = (1 / (n : ℂ) ^ ℓ) * ((1 / (p : ℂ)) * ∑ ξ : ZMod p,
          ∑ f : Fin ℓ → Fin n, ZMod.stdAddChar (ξ * (Sf f - x))) := by rw [hsumf]
    _ = (1 / (n : ℂ) ^ ℓ) * ((1 / (p : ℂ)) * ∑ ξ : ZMod p,
          ZMod.stdAddChar (-(x * ξ)) *
            ((n : ℂ) ^ ℓ * ∏ j : Fin ℓ, charFp A (V j * ξ))) := by
          congr 2
          apply Finset.sum_congr rfl
          intro ξ _; exact hinner_sum ξ
    _ = (1 / (n : ℂ) ^ ℓ) * ((1 / (p : ℂ)) * ((n : ℂ) ^ ℓ *
          ∑ ξ : ZMod p, ZMod.stdAddChar (-(x * ξ)) *
            ∏ j : Fin ℓ, charFp A (V j * ξ))) := by
          congr 2
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ξ _; ring
    _ = (1 / (p : ℂ)) * ∑ ξ : ZMod p,
          ZMod.stdAddChar (-(x * ξ)) * ∏ j : Fin ℓ, charFp A (V j * ξ) := by
          field_simp [pow_ne_zero ℓ hnC]


private lemma stdAddChar_norm {p : ℕ} [NeZero p] (z : ZMod p) :
    ‖ZMod.stdAddChar z‖ = 1 := by
  rw [← zExp_val_div_eq_stdAddChar p z]
  exact zExp_norm _

private lemma iidAtomProbFp_le_exp_neg_Phi {p n ℓ : ℕ} [Fact p.Prime]
    (hn : 0 < n) (A : Fin n → ZMod p) (V : Fin ℓ → ZMod p) (x : ZMod p) :
    iidAtomProbFp A V x ≤
      (1 / (p : ℝ)) * ∑ ξ : ZMod p, Real.exp (-(1 / 2) * PhiFp A V ξ) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hnonneg : 0 ≤ iidAtomProbFp A V x := by
    unfold iidAtomProbFp
    apply div_nonneg
    · exact Nat.cast_nonneg _
    · exact pow_nonneg (le_of_lt hnR) ℓ
  have hEq := iidAtomProbFp_eq_fourier (p := p) (n := n) (ℓ := ℓ) hn A V x
  have hnorm : iidAtomProbFp A V x = ‖(iidAtomProbFp A V x : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  rw [hnorm, hEq]
  calc ‖(1 / (p : ℂ)) * ∑ ξ : ZMod p,
        ZMod.stdAddChar (-(x * ξ)) * ∏ j : Fin ℓ, charFp A (V j * ξ)‖
      ≤ ‖(1 / (p : ℂ))‖ * ‖∑ ξ : ZMod p,
          ZMod.stdAddChar (-(x * ξ)) * ∏ j : Fin ℓ, charFp A (V j * ξ)‖ :=
        norm_mul_le _ _
    _ ≤ (1 / (p : ℝ)) * ∑ ξ : ZMod p,
          ‖ZMod.stdAddChar (-(x * ξ)) * ∏ j : Fin ℓ, charFp A (V j * ξ)‖ := by
        have hcoef : ‖(1 / (p : ℂ))‖ = 1 / (p : ℝ) := by
          rw [norm_div, norm_one, Complex.norm_natCast]
        rw [hcoef]
        apply mul_le_mul_of_nonneg_left (norm_sum_le _ _)
        positivity
    _ = (1 / (p : ℝ)) * ∑ ξ : ZMod p,
          ∏ j : Fin ℓ, ‖charFp A (V j * ξ)‖ := by
        congr 1
        apply Finset.sum_congr rfl
        intro ξ _
        rw [norm_mul, Complex.norm_prod, stdAddChar_norm, one_mul]
    _ ≤ (1 / (p : ℝ)) * ∑ ξ : ZMod p,
          Real.exp (-(1 / 2) * PhiFp A V ξ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro ξ _
        have hprod : ∏ j : Fin ℓ, ‖charFp A (V j * ξ)‖ ≤
            ∏ j : Fin ℓ, Real.exp (-(1 / 2) * (distFp A (V j * ξ)) ^ 2) := by
          apply Finset.prod_le_prod₀
          · intro j _; exact norm_nonneg _
          · intro j _; exact charFp_norm_le_exp_neg_half A (V j * ξ)
        have hexp : ∏ j : Fin ℓ, Real.exp (-(1 / 2) * (distFp A (V j * ξ)) ^ 2) =
            Real.exp (-(1 / 2) * PhiFp A V ξ) := by
          rw [← Real.exp_sum]
          congr 1
          dsimp [PhiFp]
          rw [Finset.mul_sum]
        rwa [hexp] at hprod


private lemma integral_exp_neg_half (a b : ℝ) :
    ∫ t in a..b, Real.exp (-(1 / 2) * t) = 2 * (Real.exp (-(1 / 2) * a) - Real.exp (-(1 / 2) * b)) := by
  have hc : (-(1 / 2) : ℝ) ≠ 0 := by norm_num
  have h := intervalIntegral.integral_comp_mul_left (f := Real.exp) (a := a) (b := b)
    (c := (-(1 / 2) : ℝ)) hc
  -- h : ∫ x in a..b, exp((-1/2)*x) = (-1/2)⁻¹ • ∫ x in (-1/2)*a..(-1/2)*b, exp x
  rw [h]
  rw [integral_exp]
  simp
  ring

private lemma intervalIntegrable_indicator_Ioi_exp (a c d : ℝ) :
    IntervalIntegrable (fun t : ℝ => if a < t then Real.exp (-(1 / 2) * t) else 0)
      MeasureTheory.volume c d := by
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-(1 / 2) * t)) (Set.uIcc c d) := by
    apply Continuous.continuousOn
    fun_prop
  have hbase : IntervalIntegrable (fun t : ℝ => Real.exp (-(1 / 2) * t))
      MeasureTheory.volume c d := hcont.intervalIntegrable
  rw [intervalIntegrable_iff] at hbase ⊢
  have hind : (Set.Ioi a).indicator (fun t : ℝ => Real.exp (-(1 / 2) * t)) =
      fun t : ℝ => if a < t then Real.exp (-(1 / 2) * t) else 0 := by
    funext t
    simp [Set.indicator, Set.mem_Ioi]
  rw [← hind]
  exact hbase.indicator measurableSet_Ioi

private lemma sqrt_exp_neg_quarter_le_one {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt t * Real.exp (-(t / 4)) ≤ 1 := by
  have hsqrt : Real.sqrt t ≤ 1 + t / 4 := by
    have hsq : t ≤ (1 + t / 4) ^ 2 := by
      nlinarith [sq_nonneg (t / 4 - 1)]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + t / 4)] at h
  have hexp : 1 + t / 4 ≤ Real.exp (t / 4) := by
    have := Real.add_one_le_exp (t / 4)
    linarith
  have hpos : 0 < 1 + t / 4 := by linarith
  have hexp_pos : 0 < Real.exp (t / 4) := Real.exp_pos _
  have hinv : Real.exp (-(t / 4)) ≤ 1 / (1 + t / 4) := by
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ hexp_pos hpos).mpr hexp
  have h1 : Real.sqrt t * Real.exp (-(t / 4)) ≤ (1 + t / 4) * (1 / (1 + t / 4)) := by
    apply mul_le_mul hsqrt hinv (by positivity) (by positivity)
  calc Real.sqrt t * Real.exp (-(t / 4)) ≤ (1 + t / 4) * (1 / (1 + t / 4)) := h1
    _ = 1 := by field_simp [hpos.ne']

private lemma integral_sqrt_exp_le (T : ℝ) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, Real.exp (-(1 / 2) * t) * Real.sqrt t ≤ 4 := by
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Real.exp (-(1 / 2) * t) * Real.sqrt t ≤ Real.exp (-(1 / 4) * t) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have h1 : Real.sqrt t * Real.exp (-(t / 4)) ≤ 1 := sqrt_exp_neg_quarter_le_one ht0
    have h2 : Real.exp (-(1 / 2) * t) * Real.sqrt t =
        (Real.sqrt t * Real.exp (-(t / 4))) * Real.exp (-(t / 4)) := by
      rw [show -(1 / 2) * t = -(t / 4) + -(t / 4) by ring, Real.exp_add]
      ring
    rw [h2]
    have h3 : (Real.sqrt t * Real.exp (-(t / 4))) * Real.exp (-(t / 4)) ≤
        1 * Real.exp (-(t / 4)) := by
      apply mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    calc (Real.sqrt t * Real.exp (-(t / 4))) * Real.exp (-(t / 4))
        ≤ 1 * Real.exp (-(t / 4)) := h3
      _ = Real.exp (-(1 / 4) * t) := by ring_nf
  have hcont1 : ContinuousOn (fun t : ℝ => Real.exp (-(1 / 2) * t) * Real.sqrt t)
      (Set.uIcc 0 T) := by
    apply ContinuousOn.mul
    · apply Continuous.continuousOn; fun_prop
    · apply ContinuousOn.sqrt
      exact Continuous.continuousOn (by fun_prop)
  have hcont2 : ContinuousOn (fun t : ℝ => Real.exp (-(1 / 4) * t))
      (Set.uIcc 0 T) := by
    apply Continuous.continuousOn; fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (a := (0 : ℝ)) (b := T) hT
    hcont1.intervalIntegrable hcont2.intervalIntegrable hpoint
  have hcalc : ∫ t in (0 : ℝ)..T, Real.exp (-(1 / 4) * t) =
      4 * (1 - Real.exp (-(1 / 4) * T)) := by
    have := integral_exp_neg_half (a := 0) (b := T)
    -- not same coefficient; prove similarly
    have hc : (-(1 / 4) : ℝ) ≠ 0 := by norm_num
    have h := intervalIntegral.integral_comp_mul_left (f := Real.exp) (a := (0 : ℝ)) (b := T)
      (c := (-(1 / 4) : ℝ)) hc
    rw [h, integral_exp]
    simp
    ring
  have hbound : ∫ t in (0 : ℝ)..T, Real.exp (-(1 / 4) * t) ≤ 4 := by
    rw [hcalc]
    have hexpnn : 0 ≤ Real.exp (-(1 / 4) * T) := le_of_lt (Real.exp_pos _)
    nlinarith
  exact le_trans hmono hbound


private lemma PhiFp_nonneg {p n ℓ : ℕ} (A : Fin n → ZMod p) (V : Fin ℓ → ZMod p)
    (ξ : ZMod p) : 0 ≤ PhiFp A V ξ := by
  dsimp [PhiFp]
  apply Finset.sum_nonneg
  intro j _
  positivity

private lemma PhiFp_zero {p n ℓ : ℕ} (hn : 0 < n) (A : Fin n → ZMod p)
    (V : Fin ℓ → ZMod p) : PhiFp A V 0 = 0 := by
  dsimp [PhiFp]
  apply Finset.sum_eq_zero
  intro j _
  rw [mul_zero, distFp_zero hn]
  ring

private lemma sqrt_PhiFp_subadd {p n ℓ : ℕ} [Fact p.Prime]
    (A : Fin n → ZMod p) (V : Fin ℓ → ZMod p) :
    ∀ ξ η : ZMod p, Real.sqrt (PhiFp A V (ξ + η)) ≤
      Real.sqrt (PhiFp A V ξ) + Real.sqrt (PhiFp A V η) := by
  intro ξ η
  have hA_nn : 0 ≤ PhiFp A V ξ := PhiFp_nonneg A V ξ
  have hB_nn : 0 ≤ PhiFp A V η := PhiFp_nonneg A V η
  have hterm : ∀ j : Fin ℓ,
      (distFp A (V j * (ξ + η))) ^ 2 ≤
        (distFp A (V j * ξ) + distFp A (V j * η)) ^ 2 := by
    intro j
    have harg : V j * (ξ + η) = V j * ξ + V j * η := by ring
    rw [harg]
    exact pow_le_pow_left₀ (distFp_nonneg A _) (distFp_subadd A _ _) 2
  have hsum_le : PhiFp A V (ξ + η) ≤
      ∑ j : Fin ℓ, (distFp A (V j * ξ) + distFp A (V j * η)) ^ 2 :=
    Finset.sum_le_sum (fun j _ => hterm j)
  have hexpand : (∑ j : Fin ℓ, (distFp A (V j * ξ) + distFp A (V j * η)) ^ 2) =
      PhiFp A V ξ + PhiFp A V η + 2 * ∑ j : Fin ℓ,
        distFp A (V j * ξ) * distFp A (V j * η) := by
    dsimp [PhiFp]
    have h1 : ∀ j : Fin ℓ, (distFp A (V j * ξ) + distFp A (V j * η)) ^ 2 =
        (distFp A (V j * ξ)) ^ 2 + (distFp A (V j * η)) ^ 2 +
          2 * (distFp A (V j * ξ) * distFp A (V j * η)) := by intro j; ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hCS_sq : (∑ j : Fin ℓ, distFp A (V j * ξ) * distFp A (V j * η)) ^ 2 ≤
      PhiFp A V ξ * PhiFp A V η := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin ℓ))
      (fun j => distFp A (V j * ξ)) (fun j => distFp A (V j * η))
    simpa [PhiFp] using h
  have hCS_nn : 0 ≤ ∑ j : Fin ℓ, distFp A (V j * ξ) * distFp A (V j * η) := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (distFp_nonneg A _) (distFp_nonneg A _)
  have hCS : (∑ j : Fin ℓ, distFp A (V j * ξ) * distFp A (V j * η)) ≤
      Real.sqrt (PhiFp A V ξ) * Real.sqrt (PhiFp A V η) := by
    have := Real.le_sqrt_of_sq_le (x := ∑ j : Fin ℓ,
      distFp A (V j * ξ) * distFp A (V j * η))
      (y := PhiFp A V ξ * PhiFp A V η) hCS_sq
    rwa [Real.sqrt_mul hA_nn (PhiFp A V η)] at this
  have hsq : (Real.sqrt (PhiFp A V ξ) + Real.sqrt (PhiFp A V η)) ^ 2 =
      PhiFp A V ξ + PhiFp A V η +
        2 * (Real.sqrt (PhiFp A V ξ) * Real.sqrt (PhiFp A V η)) := by
    have hsx := Real.sq_sqrt hA_nn
    have hsy := Real.sq_sqrt hB_nn
    nlinarith
  have hfinal : PhiFp A V (ξ + η) ≤
      (Real.sqrt (PhiFp A V ξ) + Real.sqrt (PhiFp A V η)) ^ 2 := by
    rw [hsq]
    linarith [hsum_le, hexpand, hCS]
  have hsqrt := Real.sqrt_le_sqrt hfinal
  rwa [Real.sqrt_sq (by positivity)] at hsqrt

lemma level_set_bound {p n ℓ : ℕ} [Fact p.Prime]
    (A : Fin n → ZMod p) (V : Fin ℓ → ZMod p) (hn : 2 ≤ n)
    (T t : ℝ) (ht0 : 0 < t) (htT : t ≤ T)
    (hET_lt : ((Finset.univ.filter fun ξ => PhiFp A V ξ ≤ T).card : ℕ) < p) :
    (((Finset.univ.filter fun ξ => PhiFp A V ξ ≤ t).card : ℕ) : ℝ) ≤
      1 + 2 * (((Finset.univ.filter fun ξ => PhiFp A V ξ ≤ T).card : ℕ) : ℝ) *
        Real.sqrt (t / T) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hnpos : 0 < n := by omega
  let S : Finset (ZMod p) := Finset.univ.filter (fun ξ => PhiFp A V ξ ≤ t)
  let R : Finset (ZMod p) := Finset.univ.filter (fun ξ => PhiFp A V ξ ≤ T)
  have hSne : S.Nonempty := by
    refine ⟨0, ?_⟩
    dsimp [S]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [PhiFp_zero hnpos]; exact le_of_lt ht0⟩
  let k : ℕ := Nat.floor (Real.sqrt (T / t))
  have hTt_pos : 0 < T / t := div_pos (lt_of_lt_of_le ht0 htT) ht0
  have hsqrt_ge_one : 1 ≤ Real.sqrt (T / t) := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt hTt_pos)]
    norm_num
    rw [one_le_div ht0]
    exact htT
  have hk1 : 1 ≤ k := by
    dsimp [k]
    have h1x : ((1 : ℕ) : ℝ) ≤ Real.sqrt (T / t) := by simpa using hsqrt_ge_one
    exact Nat.le_floor h1x
  have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt (T / t) :=
    Nat.floor_le (Real.sqrt_nonneg (T / t))
  have hk_ge_half : (1 / 2) * Real.sqrt (T / t) ≤ (k : ℝ) := by
    have h := zlog_floor_ge_half_of_one_le (x := Real.sqrt (T / t)) hsqrt_ge_one
    dsimp [k]
    have h' : Real.sqrt (T / t) / 2 = (1 / 2) * Real.sqrt (T / t) := by ring
    rwa [h'] at h
  have hsubset : zSumsetPow S k ⊆ R := by
    intro ξ hξ
    have hpsi := zSumsetPow_psi_le (P := p) (Ψ := fun ξ => PhiFp A V ξ)
      (sqrt_PhiFp_subadd A V) (fun ξ => PhiFp_nonneg A V ξ) S t (le_of_lt ht0)
      (by intro x hx; exact (Finset.mem_filter.mp hx).2) k hk1 ξ hξ
    dsimp [R]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hk2 : (k : ℝ) ^ 2 ≤ T / t := by
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      have := pow_le_pow_left₀ hk0 hk_le_sqrt 2
      rwa [Real.sq_sqrt (le_of_lt hTt_pos)] at this
    have hmul : (k : ℝ) ^ 2 * t ≤ T := by
      have := mul_le_mul_of_nonneg_right hk2 (le_of_lt ht0)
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
  have hkRpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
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


private lemma intervalIntegrable_exp_neg_half (c d : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.exp (-(1 / 2) * t))
      MeasureTheory.volume c d := by
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-(1 / 2) * t)) (Set.uIcc c d) := by
    apply Continuous.continuousOn
    fun_prop
  exact hcont.intervalIntegrable

private lemma intervalIntegrable_Iic_indicator_exp (a c d : ℝ) :
    IntervalIntegrable (fun t : ℝ => if t ≤ a then Real.exp (-(1 / 2) * t) else 0)
      MeasureTheory.volume c d := by
  have hbase := intervalIntegrable_exp_neg_half c d
  rw [intervalIntegrable_iff] at hbase ⊢
  have hind : (Set.Iic a).indicator (fun t : ℝ => Real.exp (-(1 / 2) * t)) =
      fun t : ℝ => if t ≤ a then Real.exp (-(1 / 2) * t) else 0 := by
    funext t
    simp [Set.indicator, Set.mem_Iic]
  rw [← hind]
  exact hbase.indicator measurableSet_Iic


private lemma layer_cake_bound_E {p n ℓ : ℕ} [Fact p.Prime]
    (A : Fin n → ZMod p) (V : Fin ℓ → ZMod p)
    (T : ℝ) (hT : 2 ≤ T)
    (hEt : ∀ t : ℝ, 0 < t → t ≤ T →
      (((Finset.univ.filter fun ξ => PhiFp A V ξ ≤ t).card : ℕ) : ℝ) ≤
        1 + 2 * (((Finset.univ.filter fun ξ => PhiFp A V ξ ≤ T).card : ℕ) : ℝ) *
          Real.sqrt (t / T)) :
    (1 / (p : ℝ)) * (∑ ξ ∈ Finset.univ.filter (fun ξ => PhiFp A V ξ ≤ T),
        Real.exp (-(1 / 2) * PhiFp A V ξ)) ≤
      Real.exp (-(T / 2)) *
          ((((Finset.univ.filter fun ξ => PhiFp A V ξ ≤ T).card : ℕ) : ℝ) / (p : ℝ)) +
        1 / (p : ℝ) +
        4 * ((((Finset.univ.filter fun ξ => PhiFp A V ξ ≤ T).card : ℕ) : ℝ) / (p : ℝ)) /
          Real.sqrt T := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hTpos : 0 < T := by linarith
  have hTnn : 0 ≤ T := by linarith
  let Phi : ZMod p → ℝ := fun ξ => PhiFp A V ξ
  let E : ℝ → Finset (ZMod p) := fun t => Finset.univ.filter (fun ξ => Phi ξ ≤ t)
  let EL : ℝ → Finset (ZMod p) := fun t => Finset.univ.filter (fun ξ => Phi ξ < t)
  let ET : Finset (ZMod p) := E T
  let B : ℝ := (ET.card : ℝ)
  have hB_nonneg : 0 ≤ B := Nat.cast_nonneg _
  let fxi : ZMod p → ℝ → ℝ := fun ξ t =>
    if Phi ξ < t then Real.exp (-(1 / 2) * t) else 0
  have hfxi_int : ∀ ξ : ZMod p, IntervalIntegrable (fxi ξ) MeasureTheory.volume 0 T := by
    intro ξ
    simpa [fxi] using intervalIntegrable_indicator_Ioi_exp (Phi ξ) 0 T
  -- pointwise layer-cake inequality on ET
  have hpoint : ∀ ξ ∈ ET,
      Real.exp (-(1 / 2) * Phi ξ) ≤
        Real.exp (-(T / 2)) + (1 / 2) * ∫ t in (0 : ℝ)..T, fxi ξ t := by
    intro ξ hξET
    have hx_le_T : Phi ξ ≤ T := by
      dsimp [ET, E] at hξET
      exact (Finset.mem_filter.mp hξET).2
    have hx_nonneg : 0 ≤ Phi ξ := PhiFp_nonneg A V ξ
    by_cases hxT : Phi ξ < T
    · have hxIcc : Phi ξ ∈ Set.Icc (0 : ℝ) T := ⟨hx_nonneg, le_of_lt hxT⟩
      have hf_eq : fxi ξ = fun t : ℝ => Real.exp (-(1 / 2) * t) -
          (if t ≤ Phi ξ then Real.exp (-(1 / 2) * t) else 0) := by
        funext t
        by_cases h : Phi ξ < t
        · have hnot : ¬ t ≤ Phi ξ := not_le.mpr h
          simp [fxi, h, hnot]
        · have hle : t ≤ Phi ξ := le_of_not_gt h
          simp [fxi, h, hle]
      have hind_eq : (fun t : ℝ => if t ≤ Phi ξ then Real.exp (-(1 / 2) * t) else 0) =
          {t : ℝ | t ≤ Phi ξ}.indicator (fun t : ℝ => Real.exp (-(1 / 2) * t)) := by
        funext t; simp [Set.indicator]
      have hsub := intervalIntegral.integral_sub
        (intervalIntegrable_exp_neg_half (0 : ℝ) T)
        (intervalIntegrable_Iic_indicator_exp (Phi ξ) 0 T)
      have hIntT := integral_exp_neg_half (0 : ℝ) T
      have hIntx := integral_exp_neg_half (0 : ℝ) (Phi ξ)
      have hcalc : ∫ t in (0 : ℝ)..T, fxi ξ t =
          2 * (Real.exp (-(1 / 2) * Phi ξ) - Real.exp (-(1 / 2) * T)) := by
        rw [hf_eq, hsub, hind_eq, intervalIntegral.integral_indicator hxIcc]
        rw [hIntT, hIntx]
        simp
        ring
      rw [hcalc]
      ring_nf
      rfl
    · have hxT' : T ≤ Phi ξ := le_of_not_gt hxT
      have hzero : ∫ t in (0 : ℝ)..T, fxi ξ t = 0 := by
        have hcongr : Set.EqOn (fxi ξ) (fun _ : ℝ => (0 : ℝ)) (Set.uIcc (0 : ℝ) T) := by
          intro t ht
          rw [Set.uIcc_of_le (le_of_lt hTpos)] at ht
          have hnot : ¬ Phi ξ < t := not_lt.mpr (le_trans ht.2 hxT')
          simp [fxi, hnot]
        rw [intervalIntegral.integral_congr hcongr]
        simp
      rw [hzero]
      have hle_exp : Real.exp (-(1 / 2) * Phi ξ) ≤ Real.exp (-(T / 2)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hxT']
      linarith
  -- sum over ET and swap
  have hsum_point : (∑ ξ ∈ ET, Real.exp (-(1 / 2) * Phi ξ)) ≤
      ∑ ξ ∈ ET, (Real.exp (-(T / 2)) + (1 / 2) * ∫ t in (0 : ℝ)..T, fxi ξ t) :=
    Finset.sum_le_sum hpoint
  have hswap : (∑ ξ ∈ ET, ∫ t in (0 : ℝ)..T, fxi ξ t) =
      ∫ t in (0 : ℝ)..T, ∑ ξ ∈ ET, fxi ξ t := by
    rw [intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume)]
    intro ξ hξ; exact hfxi_int ξ
  have hfilter_eq : ∀ t : ℝ, t ≤ T → ET.filter (fun ξ => Phi ξ < t) = EL t := by
    intro t ht
    ext ξ
    simp only [ET, E, EL, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨le_trans (le_of_lt h) ht, h⟩
  have hsum_ind_on : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      (∑ ξ ∈ ET, fxi ξ t) = Real.exp (-(1 / 2) * t) * ((EL t).card : ℝ) := by
    intro t ht
    rw [Set.uIcc_of_le hTnn] at ht
    have hfilter := hfilter_eq t ht.2
    have h1 : (∑ ξ ∈ ET, fxi ξ t) =
        ∑ ξ ∈ ET.filter (fun ξ => Phi ξ < t), Real.exp (-(1 / 2) * t) := by
      rw [← Finset.sum_filter]
    rw [h1, hfilter, Finset.sum_const, nsmul_eq_mul]
    ring
  -- bound on cardinality of EL t
  have hcount_bound : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ((EL t).card : ℝ) ≤ 1 + 2 * B * Real.sqrt (t / T) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      have hzero : (EL 0).card = 0 := by
        dsimp [EL]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ξ _ h
        exact not_lt.mpr (PhiFp_nonneg A V ξ) h
      rw [hzero]
      simp
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hsubset : EL t ⊆ E t := by
        intro ξ hξ
        dsimp [EL, E] at hξ ⊢
        rw [Finset.mem_filter] at hξ ⊢
        exact ⟨hξ.1, le_of_lt hξ.2⟩
      have hcard_le : ((EL t).card : ℝ) ≤ ((E t).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubset
      have hEt' := hEt t htpos ht.2
      dsimp [E, B, ET] at hEt' ⊢
      exact le_trans hcard_le hEt'
  have hintegrand_le : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Real.exp (-(1 / 2) * t) * ((EL t).card : ℝ) ≤
        Real.exp (-(1 / 2) * t) * (1 + 2 * B * Real.sqrt (t / T)) := by
    intro t ht
    apply mul_le_mul_of_nonneg_left (hcount_bound t ht) (le_of_lt (Real.exp_pos _))
  have hleft_int : IntervalIntegrable
      (fun t : ℝ => Real.exp (-(1 / 2) * t) * ((EL t).card : ℝ))
      MeasureTheory.volume 0 T := by
    have hsum_int : IntervalIntegrable (∑ ξ ∈ ET, fxi ξ)
        MeasureTheory.volume 0 T := by
      apply IntervalIntegrable.sum (μ := MeasureTheory.volume) (s := ET)
        (f := fun ξ => fxi ξ)
      intro ξ hξ; exact hfxi_int ξ
    have h1 : IntervalIntegrable (fun t : ℝ => ∑ ξ ∈ ET, fxi ξ t)
        MeasureTheory.volume 0 T :=
      IntervalIntegrable.congr (fun t ht => by rw [Finset.sum_apply]) hsum_int
    exact IntervalIntegrable.congr
      (fun t ht => hsum_ind_on t (Set.uIoc_subset_uIcc ht)) h1
  have hcont_right : ContinuousOn
      (fun t : ℝ => Real.exp (-(1 / 2) * t) * (1 + 2 * B * Real.sqrt (t / T)))
      (Set.uIcc (0 : ℝ) T) := by
    apply ContinuousOn.mul
    · apply Continuous.continuousOn; fun_prop
    · apply ContinuousOn.add continuousOn_const
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.sqrt
      apply ContinuousOn.div continuousOn_id continuousOn_const
      intro x hx
      exact ne_of_gt hTpos
  have hright_int : IntervalIntegrable
      (fun t : ℝ => Real.exp (-(1 / 2) * t) * (1 + 2 * B * Real.sqrt (t / T)))
      MeasureTheory.volume 0 T := hcont_right.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (a := (0 : ℝ)) (b := T) hTnn hleft_int hright_int hintegrand_le
  -- evaluate/upper-bound right integral
  have hInt_exp : ∫ t in (0 : ℝ)..T, Real.exp (-(1 / 2) * t) =
      2 * (1 - Real.exp (-(1 / 2) * T)) := by
    rw [integral_exp_neg_half (0 : ℝ) T]
    simp
  have hInt_exp_le : ∫ t in (0 : ℝ)..T, Real.exp (-(1 / 2) * t) ≤ 2 := by
    rw [hInt_exp]
    have hnn : 0 ≤ Real.exp (-(1 / 2) * T) := le_of_lt (Real.exp_pos _)
    nlinarith
  have hInt_sqrt : ∫ t in (0 : ℝ)..T,
        Real.exp (-(1 / 2) * t) * Real.sqrt (t / T) ≤ 4 / Real.sqrt T := by
    have hcongr : Set.EqOn
        (fun t : ℝ => Real.exp (-(1 / 2) * t) * Real.sqrt (t / T))
        (fun t : ℝ => (1 / Real.sqrt T) *
          (Real.exp (-(1 / 2) * t) * Real.sqrt t)) (Set.uIcc (0 : ℝ) T) := by
      intro t ht
      rw [Set.uIcc_of_le hTnn] at ht
      have ht0 : 0 ≤ t := ht.1
      have hsqrtT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
      dsimp only
      rw [Real.sqrt_div ht0 T]
      field_simp [ne_of_gt hsqrtT]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_const_mul]
    have hsqrtTpos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
    have hle := integral_sqrt_exp_le T hTnn
    have hnn : 0 ≤ (1 / Real.sqrt T) := by positivity
    calc (1 / Real.sqrt T) * ∫ t in (0 : ℝ)..T,
          Real.exp (-(1 / 2) * t) * Real.sqrt t
        ≤ (1 / Real.sqrt T) * 4 := mul_le_mul_of_nonneg_left hle hnn
      _ = 4 / Real.sqrt T := by field_simp [ne_of_gt hsqrtTpos]
  have hright_eval : ∫ t in (0 : ℝ)..T,
        Real.exp (-(1 / 2) * t) * (1 + 2 * B * Real.sqrt (t / T)) =
      (∫ t in (0 : ℝ)..T, Real.exp (-(1 / 2) * t)) +
        2 * B * (∫ t in (0 : ℝ)..T,
          Real.exp (-(1 / 2) * t) * Real.sqrt (t / T)) := by
    have hfun : (fun t : ℝ => Real.exp (-(1 / 2) * t) * (1 + 2 * B * Real.sqrt (t / T))) =
        fun t : ℝ => Real.exp (-(1 / 2) * t) +
          (2 * B) * (Real.exp (-(1 / 2) * t) * Real.sqrt (t / T)) := by
      funext t; ring
    rw [hfun]
    have h1 : IntervalIntegrable (fun t : ℝ => Real.exp (-(1 / 2) * t))
        MeasureTheory.volume 0 T := intervalIntegrable_exp_neg_half 0 T
    have hcont2 : ContinuousOn (fun t : ℝ => Real.exp (-(1 / 2) * t) * Real.sqrt (t / T))
        (Set.uIcc (0 : ℝ) T) := by
      apply ContinuousOn.mul
      · apply Continuous.continuousOn; fun_prop
      · apply ContinuousOn.sqrt
        apply ContinuousOn.div continuousOn_id continuousOn_const
        intro x hx
        exact ne_of_gt hTpos
    have h2 : IntervalIntegrable (fun t : ℝ => (2 * B) *
        (Real.exp (-(1 / 2) * t) * Real.sqrt (t / T)))
        MeasureTheory.volume 0 T := (hcont2.intervalIntegrable).const_mul (2 * B)
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
  have hright_le : ∫ t in (0 : ℝ)..T,
        Real.exp (-(1 / 2) * t) * (1 + 2 * B * Real.sqrt (t / T)) ≤ 2 + 8 * B / Real.sqrt T := by
    rw [hright_eval]
    have hB2 : 0 ≤ 2 * B := by positivity
    have h1 := mul_le_mul_of_nonneg_left hInt_sqrt hB2
    calc (∫ t in (0 : ℝ)..T, Real.exp (-(1 / 2) * t)) +
          2 * B * (∫ t in (0 : ℝ)..T,
            Real.exp (-(1 / 2) * t) * Real.sqrt (t / T))
        ≤ 2 + 2 * B * (4 / Real.sqrt T) := by
          have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, Real.exp (-(1 / 2) * t) :=
            intervalIntegral.integral_nonneg hTnn (fun t _ => le_of_lt (Real.exp_pos _))
          linarith [hInt_exp_le, h1]
      _ = 2 + 8 * B / Real.sqrt T := by ring
  -- combine
  have hsum_const : (∑ ξ ∈ ET, Real.exp (-(T / 2))) = B * Real.exp (-(T / 2)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_integral : (∑ ξ ∈ ET, (1 / 2) * ∫ t in (0 : ℝ)..T, fxi ξ t) =
      (1 / 2) * (∫ t in (0 : ℝ)..T, ∑ ξ ∈ ET, fxi ξ t) := by
    rw [← Finset.mul_sum, hswap]
  have h1 : (∑ ξ ∈ ET, (Real.exp (-(T / 2)) +
        (1 / 2) * ∫ t in (0 : ℝ)..T, fxi ξ t)) =
      B * Real.exp (-(T / 2)) +
        (1 / 2) * (∫ t in (0 : ℝ)..T, ∑ ξ ∈ ET, fxi ξ t) := by
    rw [Finset.sum_add_distrib, hsum_const, hsum_integral]
  rw [h1] at hsum_point
  have h2 : (∫ t in (0 : ℝ)..T, ∑ ξ ∈ ET, fxi ξ t) =
      ∫ t in (0 : ℝ)..T, Real.exp (-(1 / 2) * t) * ((EL t).card : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hsum_ind_on t ht
  rw [h2] at hsum_point
  have h3 : (∫ t in (0 : ℝ)..T, Real.exp (-(1 / 2) * t) * ((EL t).card : ℝ)) ≤
      ∫ t in (0 : ℝ)..T, Real.exp (-(1 / 2) * t) * (1 + 2 * B * Real.sqrt (t / T)) := hmono
  have h4 := le_trans h3 hright_le
  have h5 : (1 / 2) * (∫ t in (0 : ℝ)..T,
        Real.exp (-(1 / 2) * t) * ((EL t).card : ℝ)) ≤
      (1 / 2) * (2 + 8 * B / Real.sqrt T) := by
    apply mul_le_mul_of_nonneg_left h4 (by norm_num)
  have hfinal : (1 / (p : ℝ)) * (∑ ξ ∈ ET, Real.exp (-(1 / 2) * Phi ξ)) ≤
      Real.exp (-(T / 2)) * (B / (p : ℝ)) + 1 / (p : ℝ) + 4 * (B / (p : ℝ)) / Real.sqrt T := by
    let I : ℝ := ∫ t in (0 : ℝ)..T, Real.exp (-(1 / 2) * t) * ((EL t).card : ℝ)
    have h1 := mul_le_mul_of_nonneg_left hsum_point (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
    have h5' := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
    have hsum_le : (1 / (p : ℝ)) * (B * Real.exp (-(T / 2)) + (1 / 2) * I) ≤
        (1 / (p : ℝ)) * (B * Real.exp (-(T / 2)) + (1 / 2) * (2 + 8 * B / Real.sqrt T)) := by
      have hA : (1 / (p : ℝ)) * (B * Real.exp (-(T / 2)) + (1 / 2) * I) =
          (1 / (p : ℝ)) * (B * Real.exp (-(T / 2))) +
            (1 / (p : ℝ)) * ((1 / 2) * I) := by ring
      have hC : (1 / (p : ℝ)) * (B * Real.exp (-(T / 2)) +
            (1 / 2) * (2 + 8 * B / Real.sqrt T)) =
          (1 / (p : ℝ)) * (B * Real.exp (-(T / 2))) +
            (1 / (p : ℝ)) * ((1 / 2) * (2 + 8 * B / Real.sqrt T)) := by ring
      rw [hA, hC]
      linarith [h5']
    have h2 : (1 / (p : ℝ)) * (B * Real.exp (-(T / 2)) +
          (1 / 2) * (2 + 8 * B / Real.sqrt T)) =
        Real.exp (-(T / 2)) * (B / (p : ℝ)) + 1 / (p : ℝ) +
          4 * (B / (p : ℝ)) / Real.sqrt T := by
      field_simp [ne_of_gt hpR]
      ring
    linarith [h1, hsum_le, h2]
  simpa [Phi, E, ET, B] using hfinal

private lemma log_cube_le_linear {x : ℝ} (hx : (10 ^ 6 : ℝ) ≤ x) :
    (Real.log x) ^ 3 ≤ x / 72 := by
  have hexp3_gt_ten : (10 : ℝ) < Real.exp 3 := by
    have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      simp
    rw [h1]
    have h2 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by
      apply pow_lt_pow_left₀ h2 (by norm_num) (by norm_num : 3 ≠ 0)
    norm_num at h3 ⊢
    linarith
  have hlog10_lt3 : Real.log 10 < 3 := by
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 10) hexp3_gt_ten
    rwa [Real.log_exp] at this
  have hlog_ten_six_lt18 : Real.log (10 ^ 6 : ℝ) < 18 := by
    have h10 : (10 : ℝ) ^ 6 = (10 ^ 6 : ℝ) := by norm_num
    rw [← h10, Real.log_pow]
    norm_num
    nlinarith [hlog10_lt3]
  have hlog_ten_six_gt3 : 3 < Real.log (10 ^ 6 : ℝ) := by
    have hexp3_lt : Real.exp 3 < (10 ^ 6 : ℝ) := by
      have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        simp
      rw [h1]
      have h2 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have h3 : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 := by
        apply pow_lt_pow_left₀ h2 (le_of_lt (Real.exp_pos 1)) (by norm_num : 3 ≠ 0)
      norm_num at h3 ⊢
      linarith
    have := Real.log_lt_log (Real.exp_pos 3) hexp3_lt
    rwa [Real.log_exp] at this
  let f : ℝ → ℝ := fun y => y / (Real.log y) ^ 3
  have hmono : MonotoneOn f (Set.Ici (10 ^ 6 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (10 ^ 6 : ℝ))
    · -- continuousOn
      apply ContinuousOn.div continuousOn_id
      · exact (ContinuousOn.log continuousOn_id fun y hy =>
          ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 6) (Set.mem_Ici.mp hy))).pow 3
      · intro y hy
        have hypos : 0 < y := by linarith [Set.mem_Ici.mp hy]
        have hy1 : (1 : ℝ) < y := by
          have := Set.mem_Ici.mp hy
          linarith [this, show (1 : ℝ) < 10 ^ 6 by norm_num]
        have hylog : 0 < Real.log y := Real.log_pos hy1
        exact pow_ne_zero 3 (ne_of_gt hylog)
    · -- differentiableOn on interior
      intro y hy
      rw [interior_Ici] at hy
      have hypos : 0 < y := by linarith [Set.mem_Ioi.mp hy]
      have hy1 : (1 : ℝ) < y := by
        have := Set.mem_Ioi.mp hy
        linarith [this, show (1 : ℝ) < 10 ^ 6 by norm_num]
      have hylog : 0 < Real.log y := Real.log_pos hy1
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.div differentiableAt_id
      · exact (Real.differentiableAt_log (ne_of_gt hypos)).pow 3
      · exact pow_ne_zero 3 (ne_of_gt hylog)
    · -- derivative nonneg on interior
      intro y hy
      rw [interior_Ici] at hy
      have hypos : 0 < y := by linarith [Set.mem_Ioi.mp hy]
      have hlog_gt3y : 3 < Real.log y := by
        have hy0 : 10 ^ 6 ≤ y := le_of_lt (by linarith [Set.mem_Ioi.mp hy])
        exact lt_of_lt_of_le hlog_ten_six_gt3 (Real.log_le_log (by norm_num) hy0)
      have hylog : 0 < Real.log y := by linarith
      have hderiv : deriv f y = (Real.log y - 3) / (Real.log y) ^ 4 := by
        dsimp [f]
        have hlog_diff : DifferentiableAt ℝ Real.log y := Real.differentiableAt_log (ne_of_gt hypos)
        have hden_deriv : deriv (fun z : ℝ => (Real.log z) ^ 3) y =
            3 * (Real.log y) ^ 2 * y⁻¹ := by
          have h := deriv_pow hlog_diff 3
          have hfun : (Real.log ^ 3 : ℝ → ℝ) = fun z : ℝ => (Real.log z) ^ 3 := by
            funext z
            rw [Pi.pow_apply]
          rw [hfun, Real.deriv_log] at h
          norm_num at h ⊢
          exact h
        have hden_diff : DifferentiableAt ℝ (fun z : ℝ => (Real.log z) ^ 3) y :=
          hlog_diff.pow 3
        have hden_ne : (Real.log y) ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hylog)
        have hquot := deriv_div (c := fun z : ℝ => z)
          (d := fun z : ℝ => (Real.log z) ^ 3) differentiableAt_id hden_diff hden_ne
        change deriv ((fun z : ℝ => z) / (fun z : ℝ => (Real.log z) ^ 3)) y = _
        rw [hquot]
        have hderiv_id : deriv (fun z : ℝ => z) y = 1 := by
          simp
        rw [hderiv_id, hden_deriv]
        field_simp [ne_of_gt hypos, ne_of_gt hylog]
      rw [hderiv]
      apply div_nonneg
      · linarith
      · positivity
  have hle : f (10 ^ 6 : ℝ) ≤ f x :=
    hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hf10_gt72 : 72 < f (10 ^ 6 : ℝ) := by
    dsimp [f]
    have hcube_lt : (Real.log (10 ^ 6 : ℝ)) ^ 3 < 5832 := by
      have h := pow_lt_pow_left₀ hlog_ten_six_lt18 (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 10 ^ 6))) (by norm_num : 3 ≠ 0)
      norm_num at h ⊢
      exact h
    have hlogpos : 0 < Real.log (10 ^ 6 : ℝ) := by linarith
    have hdenpos : 0 < (Real.log (10 ^ 6 : ℝ)) ^ 3 := pow_pos hlogpos 3
    rw [lt_div_iff₀ hdenpos]
    nlinarith [hcube_lt]
  have hfx_gt72 : 72 < f x := lt_of_lt_of_le hf10_gt72 hle
  dsimp [f] at hfx_gt72
  have hlogx_pos : 0 < Real.log x :=
    lt_trans (by norm_num) (lt_of_lt_of_le hlog_ten_six_gt3 (Real.log_le_log (by norm_num) hx))
  have hdenpos : 0 < (Real.log x) ^ 3 := pow_pos hlogx_pos 3
  rw [lt_div_iff₀ hdenpos] at hfx_gt72
  have : (Real.log x) ^ 3 < x / 72 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 72)]
    linarith
  exact le_of_lt this


lemma level_set_subset_hitSet {p n ℓ : ℕ} [Fact p.Prime]
    (A : Fin n → ZMod p) (V : Fin ℓ → ZMod p) (hV : Function.Injective V)
    (r : ℝ) (hr : 0 < r) :
    let Vset : Finset (ZMod p) := Finset.univ.image V
    let T : ℝ := r ^ 2 * (ℓ : ℝ) / 3
    (Finset.univ.filter (fun θ : ZMod p => PhiFp A V θ ≤ T)) ⊆
      hitSetFp Vset (2 / 3) (ballFp A r) := by
  classical
  intro Vset T θ hθ
  rw [Finset.mem_filter] at hθ
  have hPhi_le : PhiFp A V θ ≤ r ^ 2 * (ℓ : ℝ) / 3 := hθ.2
  have hVset_card : Vset.card = ℓ := by
    dsimp [Vset]
    rw [Finset.card_image_of_injective _ hV]
    simp
  dsimp [hitSetFp]
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [hVset_card]
  let bad : Finset (Fin ℓ) := Finset.univ.filter (fun j => r < distFp A (V j * θ))
  have hbad_bound : ((bad.card : ℕ) : ℝ) ≤ (ℓ : ℝ) / 3 := by
    have hsum_ge : (bad.card : ℝ) * r ^ 2 ≤ PhiFp A V θ := by
      dsimp [PhiFp]
      have h1 : (∑ j ∈ bad, (distFp A (V j * θ)) ^ 2) ≤
          ∑ j : Fin ℓ, (distFp A (V j * θ)) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
        intro j _ _; positivity
      have h2 : (bad.card : ℝ) * r ^ 2 ≤ ∑ j ∈ bad, (distFp A (V j * θ)) ^ 2 := by
        calc (bad.card : ℝ) * r ^ 2 = ∑ j ∈ bad, r ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ bad, (distFp A (V j * θ)) ^ 2 := by
              apply Finset.sum_le_sum
              intro j hj
              have hjbad : r < distFp A (V j * θ) := (Finset.mem_filter.mp hj).2
              exact pow_le_pow_left₀ (le_of_lt hr) (le_of_lt hjbad) 2
      linarith [h1, h2]
    have hr2pos : 0 < r ^ 2 := by positivity
    have : (bad.card : ℝ) * r ^ 2 ≤ r ^ 2 * ((ℓ : ℝ) / 3) := by
      nlinarith [hsum_ge, hPhi_le, hr2pos]
    rw [mul_comm ((bad.card : ℕ) : ℝ) (r ^ 2)] at this
    exact le_of_mul_le_mul_left this hr2pos
  have hgood_card : (Vset.filter fun v => v * θ ∈ ballFp A r).card =
      (Finset.univ.filter fun j : Fin ℓ => V j * θ ∈ ballFp A r).card := by
    dsimp [Vset]
    rw [Finset.filter_image]
    rw [Finset.card_image_of_injective _ hV]
  have hgood_add_bad : (Finset.univ.filter fun j : Fin ℓ => V j * θ ∈ ballFp A r).card +
      bad.card = ℓ := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin ℓ)))
      (p := fun j : Fin ℓ => V j * θ ∈ ballFp A r)
    have hbad_eq : (Finset.univ.filter fun j : Fin ℓ =>
        ¬ (V j * θ ∈ ballFp A r)) = bad := by
      ext j
      simp [bad, ballFp, not_le]
    rw [hbad_eq] at h
    simpa using h
  have hgood_ge : (2 / 3) * (ℓ : ℝ) ≤
      ((Finset.univ.filter fun j : Fin ℓ => V j * θ ∈ ballFp A r).card : ℝ) := by
    have hsum : (((Finset.univ.filter fun j : Fin ℓ =>
          V j * θ ∈ ballFp A r).card : ℕ) : ℝ) + ((bad.card : ℕ) : ℝ) = (ℓ : ℝ) := by
      exact_mod_cast hgood_add_bad
    linarith [hbad_bound, hsum]
  rw [hgood_card]
  exact hgood_ge



private lemma exp_rpow_eq (a r : ℝ) :
    (Real.exp a) ^ r = Real.exp (a * r) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos a), Real.log_exp]

private lemma sum_charFp_mul_shift {p n : ℕ} [Fact p.Prime]
    (A : Fin n → ZMod p) (_hA : Function.Injective A) (v : ZMod p) (hv : v ≠ 0) :
    (∑ ξ : ZMod p, ‖charFp A (v * ξ)‖ ^ 2) =
      ∑ ξ : ZMod p, ‖charFp A ξ‖ ^ 2 := by
  let e : Equiv.Perm (ZMod p) := Equiv.mulLeft₀ v hv
  have he : ∀ ξ : ZMod p, e ξ = v * ξ := by intro ξ; rfl
  rw [← Equiv.sum_comp e (fun ξ : ZMod p => ‖charFp A ξ‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [he]

private lemma iidAtomProbFp_high_tail {p n ℓ : ℕ} [Fact p.Prime]
    (hn : 0 < n) (A : Fin n → ZMod p) (hA : Function.Injective A)
    (V : Fin ℓ → ZMod p) (hV0 : ∀ j, V j ≠ 0) (hℓ2 : 2 ≤ ℓ)
    (T : ℝ) :
    (1 / (p : ℝ)) *
        (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod p => ¬ PhiFp A V ξ ≤ T),
          ∏ j : Fin ℓ, ‖charFp A (V j * ξ)‖) ≤
      Real.exp (-(T / 2) * (1 - 2 / (ℓ : ℝ))) * (1 / (n : ℝ)) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hℓpos : 0 < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  let Phi : ZMod p → ℝ := fun ξ => PhiFp A V ξ
  let S : Finset (ZMod p) := Finset.univ.filter (fun ξ => ¬ Phi ξ ≤ T)
  let r : ℝ := 1 - 2 / (ℓ : ℝ)
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    rw [sub_nonneg]
    rw [div_le_one hℓpos]
    exact_mod_cast hℓ2
  let G : ZMod p → ℝ := fun ξ =>
    ∏ j : Fin ℓ, (‖charFp A (V j * ξ)‖ ^ 2) ^ (1 / (ℓ : ℝ))
  have hpoint : ∀ ξ ∈ S, ∏ j : Fin ℓ, ‖charFp A (V j * ξ)‖ ≤
      Real.exp (-(T / 2) * r) * G ξ := by
    intro ξ hξS
    have hPhi_gt : T < Phi ξ := by
      dsimp [S, Phi] at hξS
      have := (Finset.mem_filter.mp hξS).2
      exact lt_of_not_ge this
    have hprod_factor : ∏ j : Fin ℓ, ‖charFp A (V j * ξ)‖ =
        (∏ j : Fin ℓ, (‖charFp A (V j * ξ)‖) ^ r) * G ξ := by
      dsimp [G]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      let c : ℝ := ‖charFp A (V j * ξ)‖
      have hc_nonneg : 0 ≤ c := norm_nonneg _
      have hsumexp : r + 2 / (ℓ : ℝ) = 1 := by
        dsimp [r]; ring
      have hc : c ^ r * (c ^ 2) ^ (1 / (ℓ : ℝ)) = c := by
        by_cases hc0 : c = 0
        · rw [hc0]
          have hℓne : (1 : ℝ) / (ℓ : ℝ) ≠ 0 := by positivity
          by_cases hr0 : r = 0
          · rw [hr0]
            rw [Real.rpow_zero, one_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
              Real.zero_rpow hℓne]
          · rw [Real.zero_rpow hr0]
            simp
        · have hcpos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
          have h2eq : 2 * (1 / (ℓ : ℝ)) = 2 / (ℓ : ℝ) := by ring
          have hmul : (c ^ 2) ^ (1 / (ℓ : ℝ)) = c ^ (2 * (1 / (ℓ : ℝ))) := by
            have hpow : c ^ (2 : ℕ) = c ^ (2 : ℝ) := (Real.rpow_natCast c 2).symm
            rw [hpow]
            exact (Real.rpow_mul (le_of_lt hcpos) (2 : ℝ) (1 / (ℓ : ℝ))).symm
          rw [hmul, h2eq, ← Real.rpow_add hcpos r (2 / (ℓ : ℝ)), hsumexp, Real.rpow_one]
      exact hc.symm
    have hprod_le_rpow : ∏ j : Fin ℓ, (‖charFp A (V j * ξ)‖) ^ r ≤
        ∏ j : Fin ℓ, (Real.exp (-(1 / 2) * (distFp A (V j * ξ)) ^ 2)) ^ r := by
      apply Finset.prod_le_prod₀
      · intro j _; positivity
      · intro j _
        exact Real.rpow_le_rpow (norm_nonneg _)
          (charFp_norm_le_exp_neg_half A (V j * ξ)) hr_nonneg
    have hprod_exp : ∏ j : Fin ℓ, (Real.exp (-(1 / 2) * (distFp A (V j * ξ)) ^ 2)) ^ r =
        Real.exp (-(1 / 2) * r * Phi ξ) := by
      dsimp [Phi, PhiFp]
      rw [Finset.prod_congr rfl (fun j _ => exp_rpow_eq _ _)]
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hPhi_exp : Real.exp (-(1 / 2) * r * Phi ξ) ≤ Real.exp (-(T / 2) * r) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hPhi_gt, hr_nonneg]
    rw [hprod_factor]
    calc (∏ j : Fin ℓ, (‖charFp A (V j * ξ)‖) ^ r) * G ξ
        ≤ (∏ j : Fin ℓ, (Real.exp (-(1 / 2) * (distFp A (V j * ξ)) ^ 2)) ^ r) * G ξ := by
          apply mul_le_mul_of_nonneg_right hprod_le_rpow
          dsimp [G]
          apply Finset.prod_nonneg
          intro j _
          exact Real.rpow_nonneg (by positivity) _
      _ = Real.exp (-(1 / 2) * r * Phi ξ) * G ξ := by rw [hprod_exp]
      _ ≤ Real.exp (-(T / 2) * r) * G ξ := by
          apply mul_le_mul_of_nonneg_right hPhi_exp
          dsimp [G]
          apply Finset.prod_nonneg
          intro j _
          exact Real.rpow_nonneg (by positivity) _
  -- sum over S, extend to all ξ, and use AM-GM
  have hsum1 : (∑ ξ ∈ S, ∏ j : Fin ℓ, ‖charFp A (V j * ξ)‖) ≤
      Real.exp (-(T / 2) * r) * ∑ ξ ∈ S, G ξ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ξ hξ
    exact hpoint ξ hξ
  have hsum2 : (∑ ξ ∈ S, G ξ) ≤ ∑ ξ : ZMod p, G ξ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    intro ξ _ _
    dsimp [G]
    apply Finset.prod_nonneg
    intro j _
    exact Real.rpow_nonneg (by positivity) _
  have hG_nonneg : ∀ ξ, 0 ≤ G ξ := by
    intro ξ; dsimp [G]; apply Finset.prod_nonneg; intro j _; exact Real.rpow_nonneg (by positivity) _
  have hG_sum : ∑ ξ : ZMod p, G ξ ≤ (p : ℝ) / (n : ℝ) := by
    have hAMGM : ∀ ξ : ZMod p, G ξ ≤
        (1 / (ℓ : ℝ)) * ∑ j : Fin ℓ, (‖charFp A (V j * ξ)‖ ^ 2) := by
      intro ξ
      have hw : ∀ j ∈ (Finset.univ : Finset (Fin ℓ)), 0 ≤ (1 / (ℓ : ℝ)) := by
        intro j _; positivity
      have hw' : (∑ j : Fin ℓ, (1 / (ℓ : ℝ))) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hℓpos]
      have hz : ∀ j ∈ (Finset.univ : Finset (Fin ℓ)),
          0 ≤ (‖charFp A (V j * ξ)‖ ^ 2) := by
        intro j _; positivity
      have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin ℓ))
        (fun _ => (1 / (ℓ : ℝ))) (fun j => (‖charFp A (V j * ξ)‖ ^ 2)) hw hw' hz
      -- h : ∏ j, (z_j)^(1/ℓ) ≤ ∑ j, (1/ℓ)*z_j
      dsimp [G]
      calc ∏ j : Fin ℓ, (‖charFp A (V j * ξ)‖ ^ 2) ^ (1 / (ℓ : ℝ))
          ≤ ∑ j : Fin ℓ, (1 / (ℓ : ℝ)) * (‖charFp A (V j * ξ)‖ ^ 2) := h
        _ = (1 / (ℓ : ℝ)) * ∑ j : Fin ℓ, (‖charFp A (V j * ξ)‖ ^ 2) := by
            rw [Finset.mul_sum]
    calc ∑ ξ : ZMod p, G ξ
        ≤ ∑ ξ : ZMod p, (1 / (ℓ : ℝ)) * ∑ j : Fin ℓ, (‖charFp A (V j * ξ)‖ ^ 2) :=
          Finset.sum_le_sum (fun ξ _ => hAMGM ξ)
      _ = (1 / (ℓ : ℝ)) * ∑ j : Fin ℓ,
            ∑ ξ : ZMod p, (‖charFp A (V j * ξ)‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (1 / (ℓ : ℝ)) * ∑ j : Fin ℓ,
            ∑ ξ : ZMod p, (‖charFp A ξ‖ ^ 2) := by
          apply congrArg ((1 / (ℓ : ℝ)) * ·)
          apply Finset.sum_congr rfl
          intro j _
          exact sum_charFp_mul_shift A hA (V j) (hV0 j)
      _ = (1 / (ℓ : ℝ)) * ((ℓ : ℝ) * ((p : ℝ) / (n : ℝ))) := by
          have hparseval := parseval_charFp (p := p) (n := n) A hA
          have hsum : ∑ ξ : ZMod p, ‖charFp A ξ‖ ^ 2 = (p : ℝ) / (n : ℝ) := by
            have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR
            have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnR
            have h := hparseval
            field_simp [hpne, hnne] at h ⊢
            simpa [mul_comm] using h
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
      _ = (p : ℝ) / (n : ℝ) := by
          field_simp [ne_of_gt hℓpos]
  have hfinal : (1 / (p : ℝ)) * (∑ ξ ∈ S, ∏ j : Fin ℓ, ‖charFp A (V j * ξ)‖) ≤
      Real.exp (-(T / 2) * r) * (1 / (n : ℝ)) := by
    have h1 : (1 / (p : ℝ)) * (∑ ξ ∈ S, ∏ j : Fin ℓ, ‖charFp A (V j * ξ)‖) ≤
        Real.exp (-(T / 2) * r) * ((1 / (p : ℝ)) * ∑ ξ ∈ S, G ξ) := by
      have := mul_le_mul_of_nonneg_left hsum1 (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
      linarith
    have h2 : (1 / (p : ℝ)) * ∑ ξ ∈ S, G ξ ≤ (1 / (p : ℝ)) * ∑ ξ : ZMod p, G ξ := by
      apply mul_le_mul_of_nonneg_left hsum2 (by positivity)
    have h3 : (1 / (p : ℝ)) * ∑ ξ : ZMod p, G ξ ≤ (1 / (p : ℝ)) * ((p : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hG_sum (by positivity)
    have h4 : (1 / (p : ℝ)) * ((p : ℝ) / (n : ℝ)) = 1 / (n : ℝ) := by
      field_simp [ne_of_gt hpR, ne_of_gt hnR]
    have h5 : Real.exp (-(T / 2) * r) * ((1 / (p : ℝ)) * ∑ ξ ∈ S, G ξ) ≤
        Real.exp (-(T / 2) * r) * (1 / (n : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
      linarith [h2, h3, h4]
    linarith
  simpa [S, Phi, r] using hfinal


lemma prod_charFp_le_exp_neg_Phi {p n ℓ : ℕ} [Fact p.Prime]
    (A : Fin n → ZMod p) (V : Fin ℓ → ZMod p) (ξ : ZMod p) :
    (∏ j : Fin ℓ, ‖charFp A (V j * ξ)‖) ≤ Real.exp (-(1 / 2) * PhiFp A V ξ) := by
  have hprod : (∏ j : Fin ℓ, ‖charFp A (V j * ξ)‖) ≤
      ∏ j : Fin ℓ, Real.exp (-(1 / 2) * (distFp A (V j * ξ)) ^ 2) := by
    apply Finset.prod_le_prod₀
    · intro j _; exact norm_nonneg _
    · intro j _; exact charFp_norm_le_exp_neg_half A (V j * ξ)
  have hexp : (∏ j : Fin ℓ, Real.exp (-(1 / 2) * (distFp A (V j * ξ)) ^ 2)) =
      Real.exp (-(1 / 2) * PhiFp A V ξ) := by
    rw [← Real.exp_sum]
    congr 1
    dsimp [PhiFp]
    rw [Finset.mul_sum]
  rwa [hexp] at hprod

lemma iidAtomProbFp_le_sum_prod {p n ℓ : ℕ} [Fact p.Prime]
    (hn : 0 < n) (A : Fin n → ZMod p) (V : Fin ℓ → ZMod p) (x : ZMod p) :
    iidAtomProbFp A V x ≤
      (1 / (p : ℝ)) * ∑ ξ : ZMod p, ∏ j : Fin ℓ, ‖charFp A (V j * ξ)‖ := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnonneg : 0 ≤ iidAtomProbFp A V x := by
    unfold iidAtomProbFp
    apply div_nonneg
    · exact Nat.cast_nonneg _
    · exact pow_nonneg (le_of_lt hnR) ℓ
  have hEq := iidAtomProbFp_eq_fourier (p := p) (n := n) (ℓ := ℓ) hn A V x
  have hnorm : iidAtomProbFp A V x = ‖(iidAtomProbFp A V x : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  rw [hnorm, hEq]
  calc ‖(1 / (p : ℂ)) * ∑ ξ : ZMod p,
        ZMod.stdAddChar (-(x * ξ)) * ∏ j : Fin ℓ, charFp A (V j * ξ)‖
      ≤ ‖(1 / (p : ℂ))‖ * ‖∑ ξ : ZMod p,
          ZMod.stdAddChar (-(x * ξ)) * ∏ j : Fin ℓ, charFp A (V j * ξ)‖ :=
        norm_mul_le _ _
    _ ≤ (1 / (p : ℝ)) * ∑ ξ : ZMod p,
          ‖ZMod.stdAddChar (-(x * ξ)) * ∏ j : Fin ℓ, charFp A (V j * ξ)‖ := by
        have hcoef : ‖(1 / (p : ℂ))‖ = 1 / (p : ℝ) := by
          rw [norm_div, norm_one, Complex.norm_natCast]
        rw [hcoef]
        apply mul_le_mul_of_nonneg_left (norm_sum_le _ _)
        positivity
    _ = (1 / (p : ℝ)) * ∑ ξ : ZMod p,
          ∏ j : Fin ℓ, ‖charFp A (V j * ξ)‖ := by
        congr 1
        apply Finset.sum_congr rfl
        intro ξ _
        rw [norm_mul, Complex.norm_prod, stdAddChar_norm, one_mul]


set_option maxHeartbeats 1200000 in
lemma iidAtomProbFp_le_main
    (N0 L0 : ℕ) (Ωabs : ℝ)
    (hN0 : 3 ≤ N0) (hL0 : 10 ^ 6 ≤ L0) (hΩpos : 0 < Ωabs)
    (hN0big : Nat.ceil (16 * Ωabs) ≤ N0)
    (hscale : ∀ (n : ℕ), N0 < n → ∀ (ℓ : ℕ), L0 ≤ ℓ →
        ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → commonPmin n ℓ ≤ p →
        ∀ (A : Fin n → ZMod p), Function.Injective A →
          ∃ r_star : ℝ,
            1 / (2 * Real.sqrt 2 * Real.log (ℓ : ℝ)) < r_star ∧
            r_star ≤ 1 / (2 * Real.sqrt 2) ∧
            ∀ V : Finset (ZMod p), (0 : ZMod p) ∉ V → V.card = ℓ →
              (((hitSetFp V (2 / 3) (ballFp A r_star)).erase 0).card : ℝ) / (p : ℝ) ≤
                Ωabs * r_star / ((n : ℝ) * (ℓ : ℝ)))
    {p n ℓ : ℕ} [Fact p.Prime]
    (hn : N0 < n) (hℓ : L0 ≤ ℓ)
    (hp2 : p ≠ 2) (hpmin : commonPmin n ℓ ≤ p)
    (A : Fin n → ZMod p) (hA : Function.Injective A)
    (V : Fin ℓ → ZMod p) (hV : Function.Injective V) (hV0 : ∀ j, V j ≠ 0)
    (x : ZMod p) :
    iidAtomProbFp A V x ≤
      (((1 + 4 * Real.sqrt 3) * Ωabs + 3) /
          ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ)))) +
        (2 + 8 * Real.sqrt 6) / (p : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hn2 : 2 ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hℓ2 : 2 ≤ ℓ := by omega
  have hℓ10 : 10 ^ 6 ≤ ℓ := le_trans hL0 hℓ
  have hℓ10R : (10 ^ 6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ10
  have hℓpos : 0 < ℓ := by omega
  have hℓposR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓpos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlogℓ_gt1 : 1 < Real.log (ℓ : ℝ) := by
    have h3 : Real.exp 1 < (ℓ : ℝ) := by
      have := lt_of_lt_of_le Real.exp_one_lt_three (by norm_num : (3 : ℝ) ≤ (10 ^ 6 : ℝ))
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hlogℓ_ge1 : 1 ≤ Real.log (ℓ : ℝ) := le_of_lt hlogℓ_gt1
  have hlogℓ_pos : 0 < Real.log (ℓ : ℝ) := lt_trans zero_lt_one hlogℓ_gt1
  let Vset : Finset (ZMod p) := Finset.univ.image V
  have hVset_card : Vset.card = ℓ := by
    dsimp [Vset]
    rw [Finset.card_image_of_injective _ hV]
    simp
  have hVset_no0 : (0 : ZMod p) ∉ Vset := by
    intro hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨j, _, hj⟩
    exact hV0 j hj
  obtain ⟨r, hr_low, hr_up, hhit⟩ := hscale n hn ℓ hℓ p hp2 hpmin A hA
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) (le_of_lt hr_low)
  let T : ℝ := r ^ 2 * (ℓ : ℝ) / 3
  have hr_sq_gt : 1 / (8 * (Real.log (ℓ : ℝ)) ^ 2) < r ^ 2 := by
    have h1 := pow_lt_pow_left₀ hr_low
      (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.sqrt 2 * Real.log (ℓ : ℝ)))
      (by norm_num : 2 ≠ 0)
    have h2 : (1 / (2 * Real.sqrt 2 * Real.log (ℓ : ℝ))) ^ 2 =
        1 / (8 * (Real.log (ℓ : ℝ)) ^ 2) := by
      rw [div_pow, one_pow]
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [ne_of_gt hsqrt2pos, ne_of_gt hlogℓ_pos]
      nlinarith [hsq2]
    rwa [h2] at h1
  have hlog_cube := log_cube_le_linear hℓ10R
  have hlog2_le : (Real.log (ℓ : ℝ)) ^ 2 ≤ (ℓ : ℝ) / 72 := by
    have hsq_le_cube : (Real.log (ℓ : ℝ)) ^ 2 ≤ (Real.log (ℓ : ℝ)) ^ 3 := by
      have := pow_le_pow_right₀ hlogℓ_ge1 (by norm_num : 2 ≤ 3)
      simpa using this
    linarith
  have hT_gt3 : 3 < T := by
    have hlog2_pos : 0 < (Real.log (ℓ : ℝ)) ^ 2 := by positivity
    have h1 : (1 / (8 * (Real.log (ℓ : ℝ)) ^ 2)) * ((ℓ : ℝ) / 3) < T := by
      have := mul_lt_mul_of_pos_right hr_sq_gt (by positivity : (0 : ℝ) < (ℓ : ℝ) / 3)
      dsimp [T]
      linarith
    have h2 : 3 ≤ (1 / (8 * (Real.log (ℓ : ℝ)) ^ 2)) * ((ℓ : ℝ) / 3) := by
      have hgoal : (1 / (8 * (Real.log (ℓ : ℝ)) ^ 2)) * ((ℓ : ℝ) / 3) =
          (ℓ : ℝ) / (24 * (Real.log (ℓ : ℝ)) ^ 2) := by
        field_simp [ne_of_gt hlog2_pos]
        ring
      rw [hgoal]
      rw [le_div_iff₀ (by positivity : 0 < 24 * (Real.log (ℓ : ℝ)) ^ 2)]
      nlinarith [hlog2_le]
    linarith
  have hT_ge2 : 2 ≤ T := by linarith
  have hT_gt_3log : 3 * Real.log (ℓ : ℝ) < T := by
    have hlog2_pos : 0 < (Real.log (ℓ : ℝ)) ^ 2 := by positivity
    have h1 : (1 / (8 * (Real.log (ℓ : ℝ)) ^ 2)) * ((ℓ : ℝ) / 3) < T := by
      have := mul_lt_mul_of_pos_right hr_sq_gt (by positivity : (0 : ℝ) < (ℓ : ℝ) / 3)
      dsimp [T]
      linarith
    have h2 : 3 * Real.log (ℓ : ℝ) ≤
        (1 / (8 * (Real.log (ℓ : ℝ)) ^ 2)) * ((ℓ : ℝ) / 3) := by
      have hgoal : (1 / (8 * (Real.log (ℓ : ℝ)) ^ 2)) * ((ℓ : ℝ) / 3) =
          (ℓ : ℝ) / (24 * (Real.log (ℓ : ℝ)) ^ 2) := by
        field_simp [ne_of_gt hlog2_pos]
        ring
      rw [hgoal]
      rw [le_div_iff₀ (by positivity : 0 < 24 * (Real.log (ℓ : ℝ)) ^ 2)]
      nlinarith [hlog_cube]
    linarith
  -- E_T and hitSet bound
  let E_T : Finset (ZMod p) := Finset.univ.filter (fun θ => PhiFp A V θ ≤ T)
  let hitV : Finset (ZMod p) := hitSetFp Vset (2 / 3) (ballFp A r)
  have hsubset : E_T ⊆ hitV := by
    have := level_set_subset_hitSet A V hV r hr_pos
    simpa [E_T, hitV, Vset, T] using this
  have hhit_erase : ((hitV.erase 0).card : ℝ) / (p : ℝ) ≤
      Ωabs * r / ((n : ℝ) * (ℓ : ℝ)) := by
    have := hhit Vset hVset_no0 hVset_card
    simpa [hitV] using this
  have hcard_erase_add : hitV.card ≤ (hitV.erase 0).card + 1 := by
    by_cases h0 : (0 : ZMod p) ∈ hitV
    · have := Finset.card_erase_add_one h0
      omega
    · rw [Finset.erase_eq_self.mpr h0]
      omega
  have hB_over_p : ((E_T.card : ℕ) : ℝ) / (p : ℝ) ≤
      Ωabs * r / ((n : ℝ) * (ℓ : ℝ)) + 1 / (p : ℝ) := by
    have h1 : ((E_T.card : ℕ) : ℝ) ≤ (hitV.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset
    have h2 : (hitV.card : ℝ) ≤ ((hitV.erase 0).card : ℝ) + 1 := by
      exact_mod_cast hcard_erase_add
    have h3 : ((E_T.card : ℕ) : ℝ) / (p : ℝ) ≤
        (((hitV.erase 0).card : ℝ) + 1) / (p : ℝ) := by
      apply div_le_div_of_nonneg_right (le_trans h1 h2) (le_of_lt hpR)
    have h4 : (((hitV.erase 0).card : ℝ) + 1) / (p : ℝ) =
        ((hitV.erase 0).card : ℝ) / (p : ℝ) + 1 / (p : ℝ) := by
      field_simp [ne_of_gt hpR]
    linarith [h3, h4, hhit_erase]
  have hfrac_lt_one : ((E_T.card : ℕ) : ℝ) / (p : ℝ) < 1 := by
    have hN0ceil : Nat.ceil (16 * Ωabs) < n := lt_of_le_of_lt hN0big hn
    have h16_lt : 16 * Ωabs < (n : ℝ) := by
      have h1 := Nat.le_ceil (16 * Ωabs)
      have h2 : (Nat.ceil (16 * Ωabs) : ℝ) < (n : ℝ) := by exact_mod_cast hN0ceil
      exact lt_of_le_of_lt h1 h2
    have hΩn : Ωabs / (n : ℝ) < 1 / 16 := by
      rw [div_lt_iff₀ hnR]
      nlinarith [h16_lt, hΩpos]
    have hΩnl : Ωabs * r / ((n : ℝ) * (ℓ : ℝ)) < 1 / 16 := by
      have hℓge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ by omega)
      have hrle1 : r ≤ 1 := by
        have hsqrt2_ge1 : 1 ≤ 2 * Real.sqrt 2 := by nlinarith [Real.one_lt_sqrt_two]
        have : 1 / (2 * Real.sqrt 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        exact le_trans hr_up this
      have hden : 0 < (n : ℝ) * (ℓ : ℝ) := by positivity
      calc Ωabs * r / ((n : ℝ) * (ℓ : ℝ))
          ≤ Ωabs * 1 / ((n : ℝ) * (ℓ : ℝ)) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            nlinarith [hΩpos, hrle1]
        _ ≤ Ωabs * 1 / (n : ℝ) := by
            apply div_le_div_of_nonneg_left (by positivity) hnR
            nlinarith [hΩpos, hℓge1]
        _ = Ωabs / (n : ℝ) := by ring
        _ < 1 / 16 := hΩn
    have hp3 : 3 ≤ p := by
      have h3le : 3 ≤ commonPmin n ℓ := by
        dsimp [commonPmin]
        exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
      exact le_trans h3le hpmin
    have h1p : 1 / (p : ℝ) ≤ 1 / 3 := by
      apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3)
      exact_mod_cast hp3
    linarith [hB_over_p, hΩnl, h1p]
  have hET_lt : E_T.card < p := by
    have hltR : ((E_T.card : ℕ) : ℝ) < (p : ℝ) := (div_lt_one hpR).mp hfrac_lt_one
    exact_mod_cast hltR
  have hEt : ∀ t : ℝ, 0 < t → t ≤ T →
      (((Finset.univ.filter fun θ : ZMod p => PhiFp A V θ ≤ t).card : ℕ) : ℝ) ≤
        1 + 2 * ((E_T.card : ℕ) : ℝ) * Real.sqrt (t / T) := by
    intro t ht0 htT
    have := level_set_bound A V hn2 T t ht0 htT (by simpa [E_T] using hET_lt)
    simpa [E_T] using this
  -- split Fourier sum
  have hsum_prod := iidAtomProbFp_le_sum_prod hnpos A V x
  let Pprod : ZMod p → ℝ := fun ξ => ∏ j : Fin ℓ, ‖charFp A (V j * ξ)‖
  have hsplit : (∑ ξ : ZMod p, Pprod ξ) =
      (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod p => PhiFp A V ξ ≤ T), Pprod ξ) +
        (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod p => ¬ PhiFp A V ξ ≤ T), Pprod ξ) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ZMod p)))
      (p := fun ξ : ZMod p => PhiFp A V ξ ≤ T) (f := Pprod)
  -- low part
  have hTp : 0 ≤ T := by linarith
  have hexp_le_one : Real.exp (-(T / 2)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    linarith
  have hlow_prod : (1 / (p : ℝ)) *
        (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod p => PhiFp A V ξ ≤ T), Pprod ξ) ≤
      (1 / (p : ℝ)) *
        (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod p => PhiFp A V ξ ≤ T),
          Real.exp (-(1 / 2) * PhiFp A V ξ)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro ξ _
    exact prod_charFp_le_exp_neg_Phi A V ξ
  have hlow_layer := layer_cake_bound_E A V T hT_ge2 hEt
  have hlow_bound : (1 / (p : ℝ)) *
        (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod p => PhiFp A V ξ ≤ T), Pprod ξ) ≤
      (1 + 4 * Real.sqrt 3) * Ωabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) +
        (2 + 8 * Real.sqrt 6) / (p : ℝ) := by
    have h1 := le_trans hlow_prod hlow_layer
    have hB := hB_over_p
    -- bound 1/(r sqrt ℓ) ≤ 2√2
    have hlog_sq_le : (Real.log (ℓ : ℝ)) ^ 2 ≤ (ℓ : ℝ) := by
      have hsq_le_cube : (Real.log (ℓ : ℝ)) ^ 2 ≤ (Real.log (ℓ : ℝ)) ^ 3 := by
        have := pow_le_pow_right₀ hlogℓ_ge1 (by norm_num : 2 ≤ 3)
        simpa using this
      linarith
    have hlog_le_sqrt : Real.log (ℓ : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
      rw [Real.le_sqrt (le_of_lt hlogℓ_pos) (le_of_lt hℓposR)]
      exact hlog_sq_le
    have hrecip_le : 1 / (r * Real.sqrt (ℓ : ℝ)) ≤ 2 * Real.sqrt 2 := by
      have h1r : 1 / r ≤ 2 * Real.sqrt 2 * Real.log (ℓ : ℝ) := by
        have hden : 0 < 2 * Real.sqrt 2 * Real.log (ℓ : ℝ) := by positivity
        rw [div_le_iff₀ hr_pos]
        have := (div_lt_iff₀ hden).mp hr_low
        nlinarith [this]
      have hrpos := hr_pos
      have hsqrtℓpos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓposR
      have h2 : 1 / (r * Real.sqrt (ℓ : ℝ)) = (1 / r) / Real.sqrt (ℓ : ℝ) := by
        field_simp [ne_of_gt hrpos, ne_of_gt hsqrtℓpos]
      rw [h2]
      calc (1 / r) / Real.sqrt (ℓ : ℝ)
          ≤ (2 * Real.sqrt 2 * Real.log (ℓ : ℝ)) / Real.sqrt (ℓ : ℝ) := by
            apply div_le_div_of_nonneg_right h1r (by positivity)
        _ = 2 * Real.sqrt 2 * (Real.log (ℓ : ℝ) / Real.sqrt (ℓ : ℝ)) := by ring
        _ ≤ 2 * Real.sqrt 2 * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one hsqrtℓpos]
            exact hlog_le_sqrt
        _ = 2 * Real.sqrt 2 := by ring
    have hrle1 : r ≤ 1 := by
      have hsqrt2_ge1 : 1 ≤ 2 * Real.sqrt 2 := by nlinarith [Real.one_lt_sqrt_two]
      have : 1 / (2 * Real.sqrt 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      exact le_trans hr_up this
    have hℓ32 : (ℓ : ℝ) ^ (3 / 2 : ℝ) = (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hℓposR,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hℓ32pos : 0 < (ℓ : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hℓposR _
    have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ by omega)
    have hsqrtT : Real.sqrt T = r * Real.sqrt (ℓ : ℝ) / Real.sqrt 3 := by
      have hsq : (r * Real.sqrt (ℓ : ℝ) / Real.sqrt 3) ^ 2 = T := by
        dsimp [T]
        rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hℓposR), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [← hsq]
      exact Real.sqrt_sq (by positivity)
    have hXdiv : (Ωabs * r / ((n : ℝ) * (ℓ : ℝ))) / Real.sqrt T =
        Real.sqrt 3 * Ωabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
      rw [hsqrtT, hℓ32]
      field_simp [ne_of_gt hr_pos, ne_of_gt hℓposR, ne_of_gt hnR,
        ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)),
        ne_of_gt (Real.sqrt_pos.mpr hℓposR)]
    have hYdiv : 4 * ((1 / (p : ℝ)) / Real.sqrt T) ≤ 8 * Real.sqrt 6 / (p : ℝ) := by
      have heq : 4 * ((1 / (p : ℝ)) / Real.sqrt T) =
          4 * Real.sqrt 3 / (p : ℝ) * (1 / (r * Real.sqrt (ℓ : ℝ))) := by
        rw [hsqrtT]
        field_simp [ne_of_gt hpR, ne_of_gt hr_pos, ne_of_gt hℓposR,
          ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)),
          ne_of_gt (Real.sqrt_pos.mpr hℓposR)]
      rw [heq]
      calc 4 * Real.sqrt 3 / (p : ℝ) * (1 / (r * Real.sqrt (ℓ : ℝ)))
          ≤ 4 * Real.sqrt 3 / (p : ℝ) * (2 * Real.sqrt 2) := by
            apply mul_le_mul_of_nonneg_left hrecip_le
            positivity
        _ = 8 * Real.sqrt 6 / (p : ℝ) := by
            have hs : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
              rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
              norm_num
            field_simp [ne_of_gt hpR]
            nlinarith [hs]
    have hℓ32_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ (3 / 2 : ℝ) := by
      rw [hℓ32]
      have hsqrt_ge1 : 1 ≤ Real.sqrt (ℓ : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt hℓposR)]
        linarith
      exact one_le_mul_of_one_le_of_one_le hℓ_ge1 hsqrt_ge1
    have hexp_T_le : Real.exp (-(T / 2)) ≤ 1 / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
      have h1 : Real.exp (-(T / 2)) ≤ Real.exp (-((3 / 2) * Real.log (ℓ : ℝ))) := by
        apply Real.exp_le_exp.mpr
        linarith [hT_gt_3log]
      have h2 : Real.exp (-((3 / 2) * Real.log (ℓ : ℝ))) =
          1 / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [Real.rpow_def_of_pos hℓposR]
        have harg' : Real.log (ℓ : ℝ) * (3 / 2) = (3 / 2) * Real.log (ℓ : ℝ) := by ring
        rw [harg', Real.exp_neg, one_div]
      linarith
    have hX_le_n : Ωabs * r / ((n : ℝ) * (ℓ : ℝ)) ≤ Ωabs / (n : ℝ) := by
      have hrleℓ : r ≤ (ℓ : ℝ) := le_trans hrle1 hℓ_ge1
      calc Ωabs * r / ((n : ℝ) * (ℓ : ℝ))
          ≤ Ωabs * (ℓ : ℝ) / ((n : ℝ) * (ℓ : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrleℓ hΩpos.le) (by positivity)
        _ = Ωabs / (n : ℝ) := by
            field_simp [ne_of_gt hnR, ne_of_gt hℓposR]
    have hBstep : Real.exp (-(T / 2)) *
          (((E_T.card : ℕ) : ℝ) / (p : ℝ)) ≤
        Ωabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) + 1 / (p : ℝ) := by
      have hnn : 0 ≤ (((E_T.card : ℕ) : ℝ) / (p : ℝ)) := by positivity
      have h1 := mul_le_mul hexp_T_le hB hnn (by positivity)
      have hXterm : (Ωabs * r / ((n : ℝ) * (ℓ : ℝ))) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) ≤
          Ωabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
        calc (Ωabs * r / ((n : ℝ) * (ℓ : ℝ))) / ((ℓ : ℝ) ^ (3 / 2 : ℝ))
            ≤ (Ωabs / (n : ℝ)) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
              apply div_le_div_of_nonneg_right hX_le_n (by positivity)
          _ = Ωabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
              field_simp [ne_of_gt hnR, ne_of_gt hℓ32pos]
      have hYterm : (1 / (p : ℝ)) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) ≤ 1 / (p : ℝ) := by
        rw [div_le_iff₀ hℓ32pos]
        have : 1 / (p : ℝ) ≤ (1 / (p : ℝ)) * ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hℓ32_ge1 (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
          simpa using this
        linarith [this]
      calc Real.exp (-(T / 2)) * (((E_T.card : ℕ) : ℝ) / (p : ℝ))
          ≤ (1 / ((ℓ : ℝ) ^ (3 / 2 : ℝ))) *
              (Ωabs * r / ((n : ℝ) * (ℓ : ℝ)) + 1 / (p : ℝ)) := h1
        _ = (Ωabs * r / ((n : ℝ) * (ℓ : ℝ))) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) +
              (1 / (p : ℝ)) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := by ring
        _ ≤ Ωabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) + 1 / (p : ℝ) :=
              add_le_add hXterm hYterm
    have hIntstep : 4 * ((((E_T.card : ℕ) : ℝ) / (p : ℝ)) / Real.sqrt T) ≤
        4 * Real.sqrt 3 * Ωabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) +
          8 * Real.sqrt 6 / (p : ℝ) := by
      have h1 : 4 * ((((E_T.card : ℕ) : ℝ) / (p : ℝ)) / Real.sqrt T) ≤
          4 * ((Ωabs * r / ((n : ℝ) * (ℓ : ℝ)) + 1 / (p : ℝ)) / Real.sqrt T) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply div_le_div_of_nonneg_right hB (by positivity)
      have hsplit : (Ωabs * r / ((n : ℝ) * (ℓ : ℝ)) + 1 / (p : ℝ)) / Real.sqrt T =
          (Ωabs * r / ((n : ℝ) * (ℓ : ℝ))) / Real.sqrt T +
            (1 / (p : ℝ)) / Real.sqrt T := by ring
      have hX4 : 4 * ((Ωabs * r / ((n : ℝ) * (ℓ : ℝ))) / Real.sqrt T) =
          4 * Real.sqrt 3 * Ωabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
        rw [hXdiv]; ring
      calc 4 * ((((E_T.card : ℕ) : ℝ) / (p : ℝ)) / Real.sqrt T)
          ≤ 4 * ((Ωabs * r / ((n : ℝ) * (ℓ : ℝ)) + 1 / (p : ℝ)) / Real.sqrt T) := h1
        _ = 4 * ((Ωabs * r / ((n : ℝ) * (ℓ : ℝ))) / Real.sqrt T) +
              4 * ((1 / (p : ℝ)) / Real.sqrt T) := by rw [hsplit]; ring
        _ ≤ 4 * Real.sqrt 3 * Ωabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) +
              8 * Real.sqrt 6 / (p : ℝ) := by linarith [hX4, hYdiv]
    have hlow_rhs : Real.exp (-(T / 2)) *
          (((E_T.card : ℕ) : ℝ) / (p : ℝ)) + 1 / (p : ℝ) +
          4 * (((E_T.card : ℕ) : ℝ) / (p : ℝ)) / Real.sqrt T ≤
        (1 + 4 * Real.sqrt 3) * Ωabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) +
          (2 + 8 * Real.sqrt 6) / (p : ℝ) := by
      have hEq : (1 + 4 * Real.sqrt 3) * Ωabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) +
          (2 + 8 * Real.sqrt 6) / (p : ℝ) =
          Ωabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) +
            4 * Real.sqrt 3 * Ωabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) +
              2 * (1 / (p : ℝ)) + 8 * Real.sqrt 6 / (p : ℝ) := by
        field_simp [ne_of_gt hpR, ne_of_gt (Real.rpow_pos_of_pos hℓposR _), ne_of_gt hnR]
        ring
      have hIntstep' : 4 * (((E_T.card : ℕ) : ℝ) / (p : ℝ)) / Real.sqrt T ≤
          4 * Real.sqrt 3 * Ωabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) +
            8 * Real.sqrt 6 / (p : ℝ) := by
        convert hIntstep using 1
        ring
      linarith [hBstep, hIntstep', hEq]
    linarith [h1, hlow_rhs]
  -- high part
  have hhigh := iidAtomProbFp_high_tail hnpos A hA V hV0 hℓ2 T
  have hlog_div_le : 3 * Real.log (ℓ : ℝ) / (ℓ : ℝ) ≤ 1 := by
    have hlog_le_lin : Real.log (ℓ : ℝ) ≤ (ℓ : ℝ) / 1 := by
      have : Real.log (ℓ : ℝ) ≤ (Real.log (ℓ : ℝ)) ^ 3 := by
        have := pow_le_pow_right₀ hlogℓ_ge1 (by norm_num : 1 ≤ 3)
        simpa using this
      have h72 : (Real.log (ℓ : ℝ)) ^ 3 ≤ (ℓ : ℝ) / 72 := hlog_cube
      linarith
    have h1 : 3 * Real.log (ℓ : ℝ) ≤ (ℓ : ℝ) := by
      have hlog_le : Real.log (ℓ : ℝ) ≤ (ℓ : ℝ) / 72 := by
        have : Real.log (ℓ : ℝ) ≤ (Real.log (ℓ : ℝ)) ^ 3 := by
          have := pow_le_pow_right₀ hlogℓ_ge1 (by norm_num : 1 ≤ 3)
          simpa using this
        linarith [hlog_cube]
      linarith
    rw [div_le_one hℓposR]
    exact h1
  have hhigh_shift : Real.exp (-(T / 2) * (1 - 2 / (ℓ : ℝ))) ≤
      3 / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
    have hT_half : (3 / 2) * Real.log (ℓ : ℝ) ≤ T / 2 := by linarith
    have hr_nonneg : 0 ≤ 1 - 2 / (ℓ : ℝ) := by
      rw [sub_nonneg]
      rw [div_le_one hℓposR]
      exact_mod_cast hℓ2
    have hexp_le1 : Real.exp (-(T / 2) * (1 - 2 / (ℓ : ℝ))) ≤
        Real.exp (-((3 / 2) * Real.log (ℓ : ℝ) * (1 - 2 / (ℓ : ℝ)))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hT_half, hr_nonneg]
    have harg : ((3 / 2) * Real.log (ℓ : ℝ)) * (1 - 2 / (ℓ : ℝ)) =
        (3 / 2) * Real.log (ℓ : ℝ) - 3 * Real.log (ℓ : ℝ) / (ℓ : ℝ) := by
      field_simp [ne_of_gt hℓposR]
    have hexp_eq : Real.exp (-((3 / 2) * Real.log (ℓ : ℝ))) =
        1 / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hℓposR]
      have harg' : Real.log (ℓ : ℝ) * (3 / 2) = (3 / 2) * Real.log (ℓ : ℝ) := by ring
      rw [harg', Real.exp_neg, one_div]
    have hratio : Real.exp (3 * Real.log (ℓ : ℝ) / (ℓ : ℝ)) ≤ 3 := by
      calc Real.exp (3 * Real.log (ℓ : ℝ) / (ℓ : ℝ)) ≤ Real.exp 1 :=
            Real.exp_le_exp.mpr hlog_div_le
        _ ≤ 3 := le_of_lt Real.exp_one_lt_three
    have h2 : Real.exp (-((3 / 2) * Real.log (ℓ : ℝ) * (1 - 2 / (ℓ : ℝ)))) =
        (1 / ((ℓ : ℝ) ^ (3 / 2 : ℝ))) *
          Real.exp (3 * Real.log (ℓ : ℝ) / (ℓ : ℝ)) := by
      rw [harg]
      have hneg : -((3 / 2) * Real.log (ℓ : ℝ) - 3 * Real.log (ℓ : ℝ) / (ℓ : ℝ)) =
          -((3 / 2) * Real.log (ℓ : ℝ)) + 3 * Real.log (ℓ : ℝ) / (ℓ : ℝ) := by ring
      rw [hneg, Real.exp_add, hexp_eq]
    calc Real.exp (-(T / 2) * (1 - 2 / (ℓ : ℝ)))
        ≤ Real.exp (-((3 / 2) * Real.log (ℓ : ℝ) * (1 - 2 / (ℓ : ℝ)))) := hexp_le1
      _ = (1 / ((ℓ : ℝ) ^ (3 / 2 : ℝ))) *
          Real.exp (3 * Real.log (ℓ : ℝ) / (ℓ : ℝ)) := h2
      _ ≤ (1 / ((ℓ : ℝ) ^ (3 / 2 : ℝ))) * 3 := by
          apply mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 3 / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := by ring
  have hhigh_bound : (1 / (p : ℝ)) *
        (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod p => ¬ PhiFp A V ξ ≤ T), Pprod ξ) ≤
      3 / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
    have h1 : (1 / (p : ℝ)) *
        (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod p => ¬ PhiFp A V ξ ≤ T),
          ∏ j : Fin ℓ, ‖charFp A (V j * ξ)‖) ≤
        Real.exp (-(T / 2) * (1 - 2 / (ℓ : ℝ))) * (1 / (n : ℝ)) := by
      simpa [Pprod] using hhigh
    have h2 : Real.exp (-(T / 2) * (1 - 2 / (ℓ : ℝ))) * (1 / (n : ℝ)) ≤
        (3 / ((ℓ : ℝ) ^ (3 / 2 : ℝ))) * (1 / (n : ℝ)) := by
      apply mul_le_mul_of_nonneg_right hhigh_shift (by positivity)
    have h3 : (3 / ((ℓ : ℝ) ^ (3 / 2 : ℝ))) * (1 / (n : ℝ)) =
        3 / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
      field_simp [ne_of_gt hnR, ne_of_gt (Real.rpow_pos_of_pos hℓposR _)]
    linarith [h1, h2, h3]
  -- combine
  have hsplit_eq : (1 / (p : ℝ)) * (∑ ξ : ZMod p, Pprod ξ) =
      (1 / (p : ℝ)) * (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod p => PhiFp A V ξ ≤ T), Pprod ξ) +
        (1 / (p : ℝ)) * (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod p => ¬ PhiFp A V ξ ≤ T), Pprod ξ) := by
    rw [hsplit, mul_add]
  calc iidAtomProbFp A V x
      ≤ (1 / (p : ℝ)) * (∑ ξ : ZMod p, Pprod ξ) := hsum_prod
    _ = (1 / (p : ℝ)) * (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod p => PhiFp A V ξ ≤ T), Pprod ξ) +
        (1 / (p : ℝ)) * (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod p => ¬ PhiFp A V ξ ≤ T), Pprod ξ) := hsplit_eq
    _ ≤ ((1 + 4 * Real.sqrt 3) * Ωabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) +
          (2 + 8 * Real.sqrt 6) / (p : ℝ)) +
        3 / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := add_le_add hlow_bound hhigh_bound
    _ = (((1 + 4 * Real.sqrt 3) * Ωabs + 3) /
          ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ)))) +
        (2 + 8 * Real.sqrt 6) / (p : ℝ) := by
        field_simp [ne_of_gt hpR, ne_of_gt hnR,
          ne_of_gt (Real.rpow_pos_of_pos hℓposR (3 / 2))]
        ring


lemma card_val_le (p m : ℕ) [NeZero p] (hm : m < p) :
    ((Finset.univ.filter fun y : ZMod p => y.val ≤ m).card) = m + 1 := by
  classical
  let S : Finset (ZMod p) := Finset.univ.filter fun y : ZMod p => y.val ≤ m
  have hS : S = (Finset.range (m + 1)).image (fun k : ℕ => (k : ZMod p)) := by
    ext y
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_range]
    constructor
    · intro hy
      refine ⟨y.val, ?_, ZMod.natCast_zmod_val y⟩
      omega
    · rintro ⟨k, hk, rfl⟩
      have hklt : k < p := by omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hklt]
      omega
  change S.card = m + 1
  rw [hS, Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb h
    have ha' : a < p := by
      have := Finset.mem_range.mp (Finset.mem_coe.mp ha); omega
    have hb' : b < p := by
      have := Finset.mem_range.mp (Finset.mem_coe.mp hb); omega
    have hval := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using hval

lemma card_val_ge (p m : ℕ) [NeZero p] (hm : m < p) :
    ((Finset.univ.filter fun y : ZMod p => m ≤ y.val).card) = p - m := by
  classical
  let T : Finset (ZMod p) := Finset.univ.filter fun y : ZMod p => m ≤ y.val
  have hTcompl : T = Finset.univ \ (Finset.univ.filter fun y : ZMod p => y.val < m) := by
    ext y
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    omega
  have hlt_card : ((Finset.univ.filter fun y : ZMod p => y.val < m).card) = m := by
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · have hmeq : (Finset.univ.filter fun y : ZMod p => y.val < m) =
          Finset.univ.filter fun y : ZMod p => y.val ≤ m - 1 := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hmeq, card_val_le p (m - 1) (by omega)]
      omega
  change T.card = p - m
  rw [hTcompl, Finset.card_sdiff_of_subset]
  · rw [Finset.card_univ, ZMod.card, hlt_card]
  · intro y hy
    simp only [Finset.mem_univ]


private noncomputable def sinDistFp (p : ℕ) [NeZero p] (z : ZMod p) : ℝ :=
  ‖ZMod.stdAddChar z - 1‖ / 2

private lemma stdAddChar_norm' {p : ℕ} [NeZero p] (z : ZMod p) :
    ‖ZMod.stdAddChar z‖ = 1 := by
  rw [← zExp_val_div_eq_stdAddChar p z]
  exact zExp_norm _

private lemma sinDistFp_eq {p : ℕ} [NeZero p] (z : ZMod p) :
    sinDistFp p z = |Real.sin (Real.pi * ((z.val : ℝ) / (p : ℝ)))| := by
  unfold sinDistFp
  rw [← zExp_val_div_eq_stdAddChar p z]
  rw [zlog_exp_sub_one_norm_sin ((z.val : ℝ) / (p : ℝ))]
  ring

private lemma sinDistFp_zero {p : ℕ} [NeZero p] : sinDistFp p 0 = 0 := by
  unfold sinDistFp
  simp

private lemma sinDistFp_nonneg {p : ℕ} [NeZero p] (z : ZMod p) : 0 ≤ sinDistFp p z := by
  unfold sinDistFp
  positivity

private lemma sinDistFp_add_le {p : ℕ} [NeZero p] (z1 z2 : ZMod p) :
    sinDistFp p (z1 + z2) ≤ sinDistFp p z1 + sinDistFp p z2 := by
  unfold sinDistFp
  have hmap : ZMod.stdAddChar (z1 + z2) =
      ZMod.stdAddChar z1 * ZMod.stdAddChar z2 := AddChar.map_add_eq_mul _ z1 z2
  have h2 : ‖ZMod.stdAddChar z2‖ = 1 := stdAddChar_norm' z2
  have hdecomp : ZMod.stdAddChar (z1 + z2) - 1 =
      (ZMod.stdAddChar z1 - 1) * ZMod.stdAddChar z2 + (ZMod.stdAddChar z2 - 1) := by
    rw [hmap]; ring
  calc ‖ZMod.stdAddChar (z1 + z2) - 1‖ / 2
      = ‖(ZMod.stdAddChar z1 - 1) * ZMod.stdAddChar z2 + (ZMod.stdAddChar z2 - 1)‖ / 2 := by rw [hdecomp]
    _ ≤ (‖(ZMod.stdAddChar z1 - 1) * ZMod.stdAddChar z2‖ + ‖ZMod.stdAddChar z2 - 1‖) / 2 := by
        apply div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ = (‖ZMod.stdAddChar z1 - 1‖ * 1 + ‖ZMod.stdAddChar z2 - 1‖) / 2 := by
        rw [norm_mul, h2]
    _ = ‖ZMod.stdAddChar z1 - 1‖ / 2 + ‖ZMod.stdAddChar z2 - 1‖ / 2 := by ring

private lemma norm_stdAddChar_sub {p : ℕ} [NeZero p] (a b : ZMod p) :
    ‖ZMod.stdAddChar a - ZMod.stdAddChar b‖ = 2 * sinDistFp p (a - b) := by
  have hadd : ZMod.stdAddChar b * ZMod.stdAddChar (a - b) = ZMod.stdAddChar a := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    abel
  have hdecomp : ZMod.stdAddChar a - ZMod.stdAddChar b =
      ZMod.stdAddChar b * (ZMod.stdAddChar (a - b) - 1) := by
    rw [← hadd]; ring
  rw [hdecomp, norm_mul, stdAddChar_norm']
  unfold sinDistFp
  ring

private def twoPointA {p : ℕ} (δ : ZMod p) : Fin 2 → ZMod p :=
  fun i => if i.val = 0 then 0 else δ

private lemma twoPointA_injective {p : ℕ} {δ : ZMod p} (hδ : δ ≠ 0) :
    Function.Injective (twoPointA (p := p) δ) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [twoPointA]

private lemma distFp_twoPointA {p : ℕ} [Fact p.Prime] {δ : ZMod p} (y : ZMod p) :
    distFp (twoPointA (p := p) δ) y = sinDistFp p (δ * y) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hchar' : charFp (twoPointA (p := p) δ) y =
      (1 / (2 : ℂ)) * (1 + ZMod.stdAddChar (δ * y)) := by
    rw [charFp_eq_stdAddChar]
    have hsum : (∑ i : Fin 2, ZMod.stdAddChar (twoPointA (p := p) δ i * y)) =
        1 + ZMod.stdAddChar (δ * y) := by
      rw [Fin.sum_univ_two]
      have h0 : twoPointA (p := p) δ 0 = 0 := by simp [twoPointA]
      have h1 : twoPointA (p := p) δ 1 = δ := by simp [twoPointA]
      rw [h0, h1]
      have hz : (0 : ZMod p) * y = 0 := zero_mul _
      rw [hz]
      simp [AddChar.map_zero_eq_one]
    rw [hsum]
    norm_num
  let w : Fin 2 → ℂ := fun i => ZMod.stdAddChar (twoPointA (p := p) δ i * y)
  have hw : ∀ i, ‖w i‖ = 1 := by
    intro i; dsimp [w]; exact stdAddChar_norm' _
  have hid := one_sub_normSq_avg_eq (ι := Fin 2) (by decide) w hw
  have hchar_w : charFp (twoPointA (p := p) δ) y =
      (1 / (Fintype.card (Fin 2) : ℂ)) * ∑ i, w i := by
    rw [hchar']
    rw [Fintype.card_fin]
    norm_num
    dsimp [w]
    simp [twoPointA, AddChar.map_zero_eq_one]
  have hsq : (distFp (twoPointA (p := p) δ) y) ^ 2 = (sinDistFp p (δ * y)) ^ 2 := by
    rw [distFp_sq]
    have hsq1 : 1 - ‖charFp (twoPointA (p := p) δ) y‖ ^ 2 =
        1 - ‖(1 / (Fintype.card (Fin 2) : ℂ)) * ∑ i, w i‖ ^ 2 := by
      rw [hchar_w]
    rw [hsq1, hid]
    have hpairs : (∑ i : Fin 2, ∑ j : Fin 2, ‖w i - w j‖ ^ 2) =
        2 * ‖w 0 - w 1‖ ^ 2 := by
      simp only [Fin.sum_univ_two]
      have h1 : ‖w 1 - w 0‖ = ‖w 0 - w 1‖ := norm_sub_rev _ _
      rw [h1]
      simp
      ring
    rw [hpairs]
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    rw [hcard]
    have hw01 : ‖w 0 - w 1‖ = 2 * sinDistFp p (δ * y) := by
      dsimp [w]
      have h0 : twoPointA (p := p) δ 0 * y = 0 := by simp [twoPointA]
      have h1 : twoPointA (p := p) δ 1 * y = δ * y := by simp [twoPointA]
      rw [h0, h1]
      have hz0 : ZMod.stdAddChar (0 : ZMod p) = 1 := AddChar.map_zero_eq_one _
      rw [hz0]
      have hsub : ‖(1 : ℂ) - ZMod.stdAddChar (δ * y)‖ =
          ‖ZMod.stdAddChar (δ * y) - 1‖ := by
        rw [show (1 : ℂ) - ZMod.stdAddChar (δ * y) =
            -(ZMod.stdAddChar (δ * y) - 1) by ring, norm_neg]
      rw [hsub]
      unfold sinDistFp
      ring
    rw [hw01]
    ring
  have hnonneg1 : 0 ≤ distFp (twoPointA (p := p) δ) y := distFp_nonneg _ _
  have hnonneg2 : 0 ≤ sinDistFp p (δ * y) := sinDistFp_nonneg _
  have h := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  rcases h with h | h
  · exact h
  · linarith

private lemma distFp_ge_two_over_n_sinDist {p n : ℕ} [Fact p.Prime]
    (A : Fin n → ZMod p) (i0 i1 : Fin n) (hn : 0 < n) (y : ZMod p) :
    (2 / (n : ℝ)) * sinDistFp p ((A i0 - A i1) * y) ≤ distFp A y := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let w : Fin n → ℂ := fun i => ZMod.stdAddChar (A i * y)
  have hw : ∀ i, ‖w i‖ = 1 := by
    intro i; dsimp [w]; exact stdAddChar_norm' _
  have hid := one_sub_normSq_avg_eq (ι := Fin n) (by simpa using hn) w hw
  have hchar : charFp A y = (1 / (Fintype.card (Fin n) : ℂ)) * ∑ i, w i := by
    rw [charFp_eq_stdAddChar]
    dsimp [w]
    rw [Fintype.card_fin]
  have hdist_sq : (distFp A y) ^ 2 =
      1 / (2 * (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ‖w i - w j‖ ^ 2 := by
    rw [distFp_sq, hchar]
    have := hid
    simpa [Fintype.card_fin] using this
  have hpair : 2 * ‖w i0 - w i1‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖w i - w j‖ ^ 2 := by
    by_cases hne : i0 = i1
    · subst hne
      simp only [sub_self, norm_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        mul_zero]
      exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
    · have hrow0 : ‖w i0 - w i1‖ ^ 2 ≤ ∑ j : Fin n, ‖w i0 - w j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin n => ‖w i0 - w j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i1)
      have hrow1 : ‖w i1 - w i0‖ ^ 2 ≤ ∑ j : Fin n, ‖w i1 - w j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin n => ‖w i1 - w j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i0)
      have hsym : ‖w i1 - w i0‖ ^ 2 = ‖w i0 - w i1‖ ^ 2 := by
        rw [show w i1 - w i0 = -(w i0 - w i1) by ring, norm_neg]
      have hpairsum : (∑ i : Fin n, ∑ j : Fin n, ‖w i - w j‖ ^ 2) =
          (∑ j : Fin n, ‖w i0 - w j‖ ^ 2) +
            ∑ i ∈ Finset.univ.erase i0, ∑ j : Fin n, ‖w i - w j‖ ^ 2 := by
        rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin n))
          (fun i : Fin n => ∑ j : Fin n, ‖w i - w j‖ ^ 2) (Finset.mem_univ i0)]
      have hrow1' : (∑ j : Fin n, ‖w i1 - w j‖ ^ 2) ≤
          ∑ i ∈ Finset.univ.erase i0, ∑ j : Fin n, ‖w i - w j‖ ^ 2 := by
        apply Finset.single_le_sum (f := fun i : Fin n => ∑ j : Fin n, ‖w i - w j‖ ^ 2)
          (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
        exact Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i1⟩
      have herase_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase i0, ∑ j : Fin n, ‖w i - w j‖ ^ 2 :=
        Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
      linarith
  have hw01 : ‖w i0 - w i1‖ = 2 * sinDistFp p ((A i0 - A i1) * y) := by
    dsimp [w]
    rw [norm_stdAddChar_sub]
    congr 2
    ring
  have hsum_lower : 2 * ‖w i0 - w i1‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖w i - w j‖ ^ 2 := hpair
  have hsq_lower : (2 / (n : ℝ) * sinDistFp p ((A i0 - A i1) * y)) ^ 2 ≤
      (distFp A y) ^ 2 := by
    rw [hdist_sq]
    have hbig : 8 * (sinDistFp p ((A i0 - A i1) * y)) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, ‖w i - w j‖ ^ 2 := by
      have := hsum_lower
      rw [hw01] at this
      nlinarith
    have hcoef : 0 ≤ 1 / (2 * (n : ℝ) ^ 2) := by positivity
    calc (2 / (n : ℝ) * sinDistFp p ((A i0 - A i1) * y)) ^ 2
        = 1 / (2 * (n : ℝ) ^ 2) * (8 * (sinDistFp p ((A i0 - A i1) * y)) ^ 2) := by
          field_simp [ne_of_gt hnR]
          ring
      _ ≤ 1 / (2 * (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ‖w i - w j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hbig hcoef
  have hleft_nonneg : 0 ≤ 2 / (n : ℝ) * sinDistFp p ((A i0 - A i1) * y) := by
    apply mul_nonneg (by positivity) (sinDistFp_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsq_lower
  rwa [Real.sqrt_sq hleft_nonneg, Real.sqrt_sq (distFp_nonneg A y)] at hsqrt

-- New cardinality machinery
private lemma sin_pi_mul_ge_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ Real.sin (Real.pi * x) := by
  have h := Real.le_sin_mul (x := 2 * x) (by linarith) (by linarith)
  have harg : Real.pi / 2 * (2 * x) = Real.pi * x := by ring
  rwa [harg] at h

private lemma sin_pi_div_ge_two_min (p k : ℕ) [NeZero p] (hk : k < p) :
    2 * ((min k (p - k) : ℕ) : ℝ) / (p : ℝ) ≤
      |Real.sin (Real.pi * ((k : ℝ) / (p : ℝ)))| := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  by_cases h : 2 * k ≤ p
  · have hmin : min k (p - k) = k := by omega
    rw [hmin]
    have hx0 : 0 ≤ (k : ℝ) / (p : ℝ) := by positivity
    have hx1 : (k : ℝ) / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hpR]
      have h2 : (2 * k : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
      linarith
    have hsin_ge := sin_pi_mul_ge_two_mul hx0 hx1
    have hsin_nn : 0 ≤ Real.sin (Real.pi * ((k : ℝ) / (p : ℝ))) := le_trans (by positivity) hsin_ge
    rw [abs_of_nonneg hsin_nn]
    calc 2 * (k : ℝ) / (p : ℝ) = 2 * ((k : ℝ) / (p : ℝ)) := by ring
      _ ≤ Real.sin (Real.pi * ((k : ℝ) / (p : ℝ))) := hsin_ge
  · have hmin : min k (p - k) = p - k := by omega
    rw [hmin]
    have hk_cast : ((p - k : ℕ) : ℝ) = (p : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hk)]
    have hsym : Real.sin (Real.pi * ((k : ℝ) / (p : ℝ))) =
        Real.sin (Real.pi * (((p - k : ℕ) : ℝ) / (p : ℝ))) := by
      have harg : Real.pi * ((k : ℝ) / (p : ℝ)) =
          Real.pi - Real.pi * (((p - k : ℕ) : ℝ) / (p : ℝ)) := by
        rw [hk_cast]
        field_simp [ne_of_gt hpR]
        ring
      rw [harg, Real.sin_pi_sub]
    rw [hsym]
    have hx0 : 0 ≤ ((p - k : ℕ) : ℝ) / (p : ℝ) := by positivity
    have hx1 : ((p - k : ℕ) : ℝ) / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hpR]
      have h2 : p < 2 * k := by omega
      have hcast : (p : ℝ) < 2 * (k : ℝ) := by exact_mod_cast h2
      rw [hk_cast]
      linarith
    have hsin_ge := sin_pi_mul_ge_two_mul hx0 hx1
    have hsin_nn : 0 ≤ Real.sin (Real.pi * (((p - k : ℕ) : ℝ) / (p : ℝ))) :=
      le_trans (by positivity) hsin_ge
    rw [abs_of_nonneg hsin_nn]
    calc 2 * ((p - k : ℕ) : ℝ) / (p : ℝ)
        = 2 * (((p - k : ℕ) : ℝ) / (p : ℝ)) := by ring
      _ ≤ Real.sin (Real.pi * (((p - k : ℕ) : ℝ) / (p : ℝ))) := hsin_ge

private noncomputable def sinBall (p : ℕ) [NeZero p] (s : ℝ) : Finset (ZMod p) :=
  Finset.univ.filter fun z : ZMod p => sinDistFp p z ≤ s

private lemma ball_twoPointA_card_eq_sinBall {p : ℕ} [Fact p.Prime] {δ : ZMod p} (hδ : δ ≠ 0)
    (s : ℝ) :
    (ballFp (twoPointA (p := p) δ) s).card = (sinBall p s).card := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine Finset.card_bij (fun y _ => δ * y) ?_ ?_ ?_
  · intro y hy
    dsimp [sinBall]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hb : distFp (twoPointA (p := p) δ) y ≤ s := by
      dsimp [ballFp] at hy
      exact (Finset.mem_filter.mp hy).2
    rwa [distFp_twoPointA] at hb
  · intro y1 _ y2 _ h
    exact mul_left_cancel₀ hδ h
  · intro z hz
    let y : ZMod p := (Equiv.mulLeft₀ δ hδ).symm z
    refine ⟨y, ?_, ?_⟩
    · dsimp [ballFp]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [distFp_twoPointA]
      have hyz : δ * y = z := by
        dsimp [y]
        rw [Equiv.mulLeft₀_symm_apply]
        field_simp [hδ]
      rw [hyz]
      dsimp [sinBall] at hz
      exact (Finset.mem_filter.mp hz).2
    · dsimp [y]
      rw [Equiv.mulLeft₀_symm_apply]
      field_simp [hδ]

private lemma sinBall_card_le {p : ℕ} [NeZero p] {s : ℝ} (hs0 : 0 < s)
    (_hs_half : s ≤ 1 / 2)
    (hMpos : 1 ≤ Nat.floor (s * (p : ℝ) / 2))
    (hMlt : Nat.floor (s * (p : ℝ) / 2) < p) :
    ((sinBall p s).card : ℝ) ≤ s * (p : ℝ) + 1 := by
  classical
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  let M : ℕ := Nat.floor (s * (p : ℝ) / 2)
  let A : Finset (ZMod p) := Finset.univ.filter fun y : ZMod p => y.val ≤ M
  let B : Finset (ZMod p) := Finset.univ.filter fun y : ZMod p => p - M ≤ y.val
  have hsub : sinBall p s ⊆ A ∪ B := by
    intro z hz
    dsimp [sinBall] at hz
    have hdist : sinDistFp p z ≤ s := (Finset.mem_filter.mp hz).2
    have hval := sinDistFp_eq z
    rw [hval] at hdist
    have hmin := sin_pi_div_ge_two_min p z.val (ZMod.val_lt z)
    have hmin_le : ((min z.val (p - z.val) : ℕ) : ℝ) ≤ s * (p : ℝ) / 2 := by
      have hpRne : (p : ℝ) ≠ 0 := ne_of_gt hpR
      have h2 : 2 * ((min z.val (p - z.val) : ℕ) : ℝ) / (p : ℝ) ≤ s := le_trans hmin hdist
      rw [div_le_iff₀ hpR] at h2
      linarith
    have hmin_nat : min z.val (p - z.val) ≤ M := Nat.le_floor hmin_le
    have hvalcase : z.val ≤ M ∨ p - M ≤ z.val := by
      rcases le_total z.val (p - z.val) with hle | hge
      · have hmin_eq : min z.val (p - z.val) = z.val := min_eq_left hle
        rw [hmin_eq] at hmin_nat
        exact Or.inl hmin_nat
      · have hmin_eq : min z.val (p - z.val) = p - z.val := min_eq_right hge
        rw [hmin_eq] at hmin_nat
        exact Or.inr (by omega)
    rw [Finset.mem_union]
    rcases hvalcase with hc | hc
    · left
      dsimp [A]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hc⟩
    · right
      dsimp [B]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hc⟩
  have hA : A.card = M + 1 := by
    dsimp [A]
    exact card_val_le p M hMlt
  have hB : B.card = M := by
    dsimp [B]
    have h1 : p - M < p := by omega
    have h2 : p - (p - M) = M := by omega
    have := card_val_ge p (p - M) h1
    rwa [h2] at this
  have hcard : (sinBall p s).card ≤ M + 1 + M := by
    calc (sinBall p s).card ≤ (A ∪ B).card := Finset.card_le_card hsub
      _ ≤ A.card + B.card := Finset.card_union_le A B
      _ = M + 1 + M := by rw [hA, hB]
  have hMle : (M : ℝ) ≤ s * (p : ℝ) / 2 := Nat.floor_le (by positivity)
  have hcardR : ((sinBall p s).card : ℝ) ≤ 2 * (M : ℝ) + 1 := by
    have hcast : ((sinBall p s).card : ℝ) ≤ ((M + 1 + M : ℕ) : ℝ) := by exact_mod_cast hcard
    push_cast at hcast
    linarith
  nlinarith [hMle]

private lemma div_pi_le_half {s p : ℝ} (hs : s ≤ 1 / 2) (hp : 0 < p) :
    s * p / Real.pi ≤ p / 2 := by
  rw [div_le_iff₀ Real.pi_pos]
  have hpi2 : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hsp : s * p ≤ (1 / 2) * p := mul_le_mul_of_nonneg_right hs (le_of_lt hp)
  have hp2 : p * 2 ≤ p * Real.pi := mul_le_mul_of_nonneg_left hpi2 (le_of_lt hp)
  nlinarith [hsp, hp2]

private lemma div_pi_lt_half {s p : ℝ} (hs : s ≤ 1 / 2) (hp : 0 < p) :
    s * p / Real.pi < p / 2 := by
  have h1 : s * p ≤ (1 / 2) * p := mul_le_mul_of_nonneg_right hs (le_of_lt hp)
  have h2 : s * p / Real.pi ≤ ((1 / 2) * p) / Real.pi :=
    div_le_div_of_nonneg_right h1 (le_of_lt Real.pi_pos)
  have h3 : ((1 / 2) * p) / Real.pi < p / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three, hp]
  linarith

private lemma sinBall_card_ge {p : ℕ} [NeZero p] {s : ℝ} (hs0 : 0 < s)
    (hs_half : s ≤ 1 / 2)
    (hx : 1 ≤ s * (p : ℝ) / Real.pi) :
    s * (p : ℝ) / Real.pi ≤ ((sinBall p s).card : ℝ) := by
  classical
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hpi : 0 < Real.pi := Real.pi_pos
  let N : ℕ := Nat.floor (s * (p : ℝ) / Real.pi)
  let A : Finset (ZMod p) := Finset.univ.filter fun y : ZMod p => y.val ≤ N
  let B : Finset (ZMod p) := Finset.univ.filter fun y : ZMod p => p - N ≤ y.val
  have hNpos : 1 ≤ N := by
    dsimp [N]
    exact Nat.le_floor (by exact_mod_cast hx)
  have hNlt : N < p := by
    have hNle : (N : ℝ) ≤ s * (p : ℝ) / Real.pi := Nat.floor_le (by positivity)
    have hs_le : s * (p : ℝ) / Real.pi ≤ (p : ℝ) / (2 * Real.pi) := by
      have := mul_le_mul_of_nonneg_right hs_half (le_of_lt hpR)
      have h2 : s * (p : ℝ) ≤ (1 / 2) * (p : ℝ) := by simpa using this
      rw [div_le_div_iff₀ hpi (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith
    have hltR : (N : ℝ) < (p : ℝ) := by
      have h1 : s * (p : ℝ) / Real.pi ≤ (p : ℝ) / 2 := div_pi_le_half hs_half hpR
      have h2 : (p : ℝ) / 2 < (p : ℝ) := by linarith
      linarith [hNle, h1, h2]
    exact_mod_cast hltR
  have hA_sub : A ⊆ sinBall p s := by
    intro z hz
    dsimp [sinBall]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [sinDistFp_eq]
    have hzval : z.val ≤ N := (Finset.mem_filter.mp hz).2
    have hk_le : (z.val : ℝ) ≤ N := by exact_mod_cast hzval
    have hNle : (N : ℝ) ≤ s * (p : ℝ) / Real.pi := Nat.floor_le (by positivity)
    have hsin_le : |Real.sin (Real.pi * ((z.val : ℝ) / (p : ℝ)))| ≤
        Real.pi * ((z.val : ℝ) / (p : ℝ)) := by
      have h := Real.abs_sin_le_abs (x := Real.pi * ((z.val : ℝ) / (p : ℝ)))
      have harg : |Real.pi * ((z.val : ℝ) / (p : ℝ))| =
          Real.pi * ((z.val : ℝ) / (p : ℝ)) := by
        rw [abs_of_nonneg]; positivity
      rwa [harg] at h
    calc |Real.sin (Real.pi * ((z.val : ℝ) / (p : ℝ)))|
        ≤ Real.pi * ((z.val : ℝ) / (p : ℝ)) := hsin_le
      _ ≤ Real.pi * ((N : ℝ) / (p : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hpi)
          exact div_le_div_of_nonneg_right hk_le (le_of_lt hpR)
      _ = Real.pi * (N : ℝ) / (p : ℝ) := by ring
      _ ≤ s := by
          have hNle' : (N : ℝ) * Real.pi ≤ s * (p : ℝ) := (le_div_iff₀ hpi).mp hNle
          rw [div_le_iff₀ hpR]
          nlinarith [hNle']
  have hB_sub : B ⊆ sinBall p s := by
    intro z hz
    dsimp [sinBall]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [sinDistFp_eq]
    have hzval : p - N ≤ z.val := (Finset.mem_filter.mp hz).2
    have hklt : z.val < p := ZMod.val_lt z
    have hk'_le : p - z.val ≤ N := by omega
    have hsym : Real.sin (Real.pi * ((z.val : ℝ) / (p : ℝ))) =
        Real.sin (Real.pi * (((p - z.val : ℕ) : ℝ) / (p : ℝ))) := by
      have hk_cast : ((p - z.val : ℕ) : ℝ) = (p : ℝ) - (z.val : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hklt)]
      have harg : Real.pi * ((z.val : ℝ) / (p : ℝ)) =
          Real.pi - Real.pi * (((p - z.val : ℕ) : ℝ) / (p : ℝ)) := by
        rw [hk_cast]
        field_simp [ne_of_gt hpR]
        ring
      rw [harg, Real.sin_pi_sub]
    rw [hsym, abs_of_nonneg]
    · have hNle : (N : ℝ) ≤ s * (p : ℝ) / Real.pi := Nat.floor_le (by positivity)
      have hk'_leR : ((p - z.val : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk'_le
      have hsin_le : Real.sin (Real.pi * (((p - z.val : ℕ) : ℝ) / (p : ℝ))) ≤
          Real.pi * (((p - z.val : ℕ) : ℝ) / (p : ℝ)) := by
        have hx0 : 0 ≤ Real.pi * (((p - z.val : ℕ) : ℝ) / (p : ℝ)) := by positivity
        have h := Real.abs_sin_le_abs (x := Real.pi * (((p - z.val : ℕ) : ℝ) / (p : ℝ)))
        rw [abs_of_nonneg hx0] at h
        exact le_trans (le_abs_self _) h
      calc Real.sin (Real.pi * (((p - z.val : ℕ) : ℝ) / (p : ℝ)))
          ≤ Real.pi * (((p - z.val : ℕ) : ℝ) / (p : ℝ)) := hsin_le
        _ ≤ Real.pi * ((N : ℝ) / (p : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hpi)
            exact div_le_div_of_nonneg_right hk'_leR (le_of_lt hpR)
        _ = Real.pi * (N : ℝ) / (p : ℝ) := by ring
        _ ≤ s := by
            have hNle' : (N : ℝ) * Real.pi ≤ s * (p : ℝ) := (le_div_iff₀ hpi).mp hNle
            rw [div_le_iff₀ hpR]
            nlinarith [hNle']
    · -- sin nonneg since angle in [0,pi/2]
      have hk'_le_nat : p - z.val ≤ N := hk'_le
      have hx1 : ((p - z.val : ℕ) : ℝ) / (p : ℝ) ≤ 1 / 2 := by
        have hNle : (N : ℝ) ≤ s * (p : ℝ) / Real.pi := Nat.floor_le (by positivity)
        have hle : ((p - z.val : ℕ) : ℝ) ≤ (p : ℝ) / 2 := by
          have hkN : ((p - z.val : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk'_le
          have hNlt2 : (N : ℝ) < (p : ℝ) / 2 := lt_of_le_of_lt hNle (div_pi_lt_half hs_half hpR)
          linarith
        rw [div_le_iff₀ hpR]
        linarith
      have hge := sin_pi_mul_ge_two_mul (by positivity : (0 : ℝ) ≤
        ((p - z.val : ℕ) : ℝ) / (p : ℝ)) hx1
      exact le_trans (by positivity) hge
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    have h1 : z.val ≤ N := (Finset.mem_filter.mp hzA).2
    have h2 : p - N ≤ z.val := (Finset.mem_filter.mp hzB).2
    have h2Nlt : 2 * N < p := by
      have hNle : (N : ℝ) ≤ s * (p : ℝ) / Real.pi := Nat.floor_le (by positivity)
      have hNlt2 : (N : ℝ) < (p : ℝ) / 2 := lt_of_le_of_lt hNle (div_pi_lt_half hs_half hpR)
      have hNR : (2 * (N : ℝ)) < (p : ℝ) := by linarith
      exact_mod_cast hNR
    omega
  have hsub : A ∪ B ⊆ sinBall p s := Finset.union_subset hA_sub hB_sub
  have hcard_ge : A.card + B.card ≤ (sinBall p s).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hA : A.card = N + 1 := card_val_le p N hNlt
  have hB : B.card = N := by
    have h1 : p - N < p := by omega
    have h2 : p - (p - N) = N := by omega
    have := card_val_ge p (p - N) h1
    rwa [h2] at this
  have hcardR : ((sinBall p s).card : ℝ) ≥ 2 * (N : ℝ) + 1 := by
    have hcast : ((N + 1 + N : ℕ) : ℝ) ≤ ((sinBall p s).card : ℝ) := by
      have h1 : N + 1 + N ≤ (sinBall p s).card := by
        rw [← hA, ← hB]
        exact hcard_ge
      exact_mod_cast h1
    push_cast at hcast
    linarith
  have hNge : s * (p : ℝ) / Real.pi - 1 ≤ (N : ℝ) := by
    have hlt : s * (p : ℝ) / Real.pi < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  nlinarith [hcardR, hNge, hx]


private lemma iidAtomProbFp_le_twoPointA_exp {p n ℓ : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (A : Fin n → ZMod p) (hA : Function.Injective A)
    (V : Fin ℓ → ZMod p) (x : ZMod p) :
    iidAtomProbFp A V x ≤
      (1 / (p : ℝ)) * ∑ ξ : ZMod p,
        Real.exp (-((2 : ℝ) / (n : ℝ) ^ 2) *
          PhiFp (twoPointA (p := p) (A ⟨0, by omega⟩ - A ⟨1, by omega⟩)) V ξ) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let δ : ZMod p := A i0 - A i1
  have hδ : δ ≠ 0 := by
    intro h
    have hEq : A i0 = A i1 := sub_eq_zero.mp h
    have hij := hA hEq
    have : i0.val = i1.val := congrArg Fin.val hij
    simp [i0, i1] at this
  have hstep1 := iidAtomProbFp_le_sum_prod hnpos A V x
  refine le_trans hstep1 ?_
  apply mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply Finset.sum_le_sum
  intro ξ _
  calc (∏ j : Fin ℓ, ‖charFp A (V j * ξ)‖)
      ≤ Real.exp (-(1 / 2) * PhiFp A V ξ) := prod_charFp_le_exp_neg_Phi A V ξ
    _ ≤ Real.exp (-((2 : ℝ) / (n : ℝ) ^ 2) *
          PhiFp (twoPointA (p := p) δ) V ξ) := by
        apply Real.exp_le_exp.mpr
        have hlower : (4 / (n : ℝ) ^ 2) * PhiFp (twoPointA (p := p) δ) V ξ ≤
            PhiFp A V ξ := by
          dsimp [PhiFp]
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro j _
          have hdist := distFp_ge_two_over_n_sinDist A i0 i1 hnpos (V j * ξ)
          have hident : sinDistFp p ((A i0 - A i1) * (V j * ξ)) =
              distFp (twoPointA (p := p) δ) (V j * ξ) := by
            rw [distFp_twoPointA]
          rw [hident] at hdist
          have hnonneg : 0 ≤ (2 / (n : ℝ)) *
              distFp (twoPointA (p := p) δ) (V j * ξ) := by
            apply mul_nonneg (by positivity) (distFp_nonneg _ _)
          have hsq := pow_le_pow_left₀ hnonneg hdist 2
          calc (4 / (n : ℝ) ^ 2) * (distFp (twoPointA (p := p) δ) (V j * ξ)) ^ 2
              = ((2 / (n : ℝ)) * distFp (twoPointA (p := p) δ) (V j * ξ)) ^ 2 := by
                field_simp [ne_of_gt hnR]
                ring
            _ ≤ (distFp A (V j * ξ)) ^ 2 := hsq
        have hhalf : ((2 : ℝ) / (n : ℝ) ^ 2) *
              PhiFp (twoPointA (p := p) δ) V ξ ≤ (1 / 2) * PhiFp A V ξ := by
          have hEq : ((2 : ℝ) / (n : ℝ) ^ 2) * PhiFp (twoPointA (p := p) δ) V ξ =
              (1 / 2) * ((4 / (n : ℝ) ^ 2) * PhiFp (twoPointA (p := p) δ) V ξ) := by ring
          rw [hEq]
          exact mul_le_mul_of_nonneg_left hlower (by norm_num)
        linarith


private noncomputable def r2 : ℝ := c_2 (2 / 3) / 8

private lemma c2_pos' : 0 < c_2 (2 / 3) := c_2_pos (by norm_num)

private lemma c2_le_half : c_2 (2 / 3) ≤ 1 / 2 := by
  have h := c_2_sq_le_left (α := (2 / 3 : ℝ)) (by norm_num)
  have hcp := rudnevCp'_le_three_quarters
  have hc2nn : 0 ≤ c_2 (2 / 3) := le_of_lt c2_pos'
  have hsq : (c_2 (2 / 3)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    nlinarith [h, hcp, hc2nn]
  nlinarith [hc2nn, hsq]

private lemma r2_pos : 0 < r2 := by
  unfold r2
  exact div_pos c2_pos' (by norm_num)

private lemma r2_le_half : r2 ≤ 1 / 2 := by
  unfold r2
  nlinarith [c2_le_half]

private lemma r2_le_sqrt : r2 ≤ 1 / (2 * Real.sqrt 2) := by
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have h16 : r2 ≤ 1 / 16 := by
    unfold r2
    nlinarith [c2_le_half]
  have hle : (1 / 16 : ℝ) ≤ 1 / (2 * Real.sqrt 2) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)]
    nlinarith [hsqrt2_le, hsqrt2pos]
  linarith

private lemma ball_twoPointA_two_r_card_le {p : ℕ} [Fact p.Prime] {δ : ZMod p}
    (hδ : δ ≠ 0)
    (hp_large : 8 * Real.pi / c_2 (2 / 3) ≤ (p : ℝ)) :
    ((ballFp (twoPointA (p := p) δ) (2 * r2)).card : ℝ) ≤
      c_2 (2 / 3) * (p : ℝ) / 4 + 1 := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc := c2_pos'
  have hc_le := c2_le_half
  have hcard := ball_twoPointA_card_eq_sinBall hδ (2 * r2)
  have hs0 : 0 < 2 * r2 := by linarith [r2_pos]
  have hs_half : 2 * r2 ≤ 1 / 2 := by
    unfold r2; nlinarith [hc_le]
  have hMpos : 1 ≤ Nat.floor (2 * r2 * (p : ℝ) / 2) := by
    have hx1 : (1 : ℝ) ≤ 2 * r2 * (p : ℝ) / 2 := by
      unfold r2
      have h1 : (8 * Real.pi / c_2 (2 / 3)) * c_2 (2 / 3) ≤ (p : ℝ) * c_2 (2 / 3) :=
        mul_le_mul_of_nonneg_right hp_large (le_of_lt hc)
      have h2 : (8 * Real.pi / c_2 (2 / 3)) * c_2 (2 / 3) = 8 * Real.pi := by
        field_simp [ne_of_gt hc]
      have h3 : 1 ≤ (p : ℝ) * c_2 (2 / 3) / (8 * Real.pi) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi)]
        nlinarith [h1, h2, hpi]
      have heq : 2 * (c_2 (2 / 3) / 8) * (p : ℝ) / 2 =
          (p : ℝ) * c_2 (2 / 3) / 8 := by ring
      have h4 : 1 ≤ (p : ℝ) * c_2 (2 / 3) / 8 := by
        have h3' : 1 * Real.pi ≤ ((p : ℝ) * c_2 (2 / 3) / (8 * Real.pi)) * Real.pi :=
          mul_le_mul_of_nonneg_right h3 (le_of_lt hpi)
        have h3'' : ((p : ℝ) * c_2 (2 / 3) / (8 * Real.pi)) * Real.pi =
            (p : ℝ) * c_2 (2 / 3) / 8 := by
          field_simp [ne_of_gt hpi]
        have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        linarith [h3', h3'', hpi1]
      linarith
    exact Nat.le_floor (by exact_mod_cast hx1)
  have hMlt : Nat.floor (2 * r2 * (p : ℝ) / 2) < p := by
    have hMle : (Nat.floor (2 * r2 * (p : ℝ) / 2) : ℝ) ≤ 2 * r2 * (p : ℝ) / 2 :=
      Nat.floor_le (by positivity)
    have hle' : 2 * r2 * (p : ℝ) / 2 ≤ (p : ℝ) / 2 := by
      unfold r2
      nlinarith [hc_le, hpR]
    have hlt : (p : ℝ) / 2 < (p : ℝ) := by linarith
    have hltR : (Nat.floor (2 * r2 * (p : ℝ) / 2) : ℝ) < (p : ℝ) := by linarith
    exact_mod_cast hltR
  have hbound := sinBall_card_le hs0 hs_half hMpos hMlt
  rw [hcard]
  have h2r_eq : 2 * r2 = c_2 (2 / 3) / 4 := by unfold r2; ring
  rw [h2r_eq] at hbound ⊢
  have hEq : c_2 (2 / 3) / 4 * (p : ℝ) = c_2 (2 / 3) * (p : ℝ) / 4 := by ring
  rw [hEq] at hbound
  exact hbound

private lemma ball_twoPointA_r_card_ge {p : ℕ} [Fact p.Prime] {δ : ZMod p}
    (hδ : δ ≠ 0)
    (hp_large : 8 * Real.pi / c_2 (2 / 3) ≤ (p : ℝ)) :
    c_2 (2 / 3) * (p : ℝ) / (8 * Real.pi) ≤
      ((ballFp (twoPointA (p := p) δ) r2).card : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc := c2_pos'
  have hcard := ball_twoPointA_card_eq_sinBall hδ r2
  have hs0 : 0 < r2 := r2_pos
  have hs_half : r2 ≤ 1 / 2 := r2_le_half
  have hx : 1 ≤ r2 * (p : ℝ) / Real.pi := by
    unfold r2
    have h1 : (8 * Real.pi / c_2 (2 / 3)) * c_2 (2 / 3) ≤ (p : ℝ) * c_2 (2 / 3) :=
      mul_le_mul_of_nonneg_right hp_large (le_of_lt hc)
    have h2 : (8 * Real.pi / c_2 (2 / 3)) * c_2 (2 / 3) = 8 * Real.pi := by
      field_simp [ne_of_gt hc]
    have h3 : 8 * Real.pi ≤ (p : ℝ) * c_2 (2 / 3) := by linarith [h1, h2]
    have h4 : 1 ≤ (p : ℝ) * c_2 (2 / 3) / (8 * Real.pi) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi)]
      nlinarith [h3, hpi]
    have heq : (c_2 (2 / 3) / 8) * (p : ℝ) / Real.pi =
        (p : ℝ) * c_2 (2 / 3) / (8 * Real.pi) := by
      field_simp [ne_of_gt hpi]
    rw [heq]
    exact h4
  have hbound := sinBall_card_ge hs0 hs_half hx
  rw [hcard]
  have heq : r2 * (p : ℝ) / Real.pi = c_2 (2 / 3) * (p : ℝ) / (8 * Real.pi) := by
    unfold r2; field_simp [ne_of_gt hpi]
  linarith [hbound, heq]

private lemma hitSet_twoPointA_bound {p ℓ : ℕ} [Fact p.Prime] {δ : ZMod p}
    (hp2 : p ≠ 2) (hδ : δ ≠ 0) (hℓpos : 0 < ℓ)
    (Vset : Finset (ZMod p)) (hV0 : (0 : ZMod p) ∉ Vset) (hVcard : Vset.card = ℓ)
    (hp_large : 8 * Real.pi / c_2 (2 / 3) ≤ (p : ℝ)) :
    (((hitSetFp Vset (2 / 3) (ballFp (twoPointA (p := p) δ) r2)).erase 0).card : ℝ) ≤
      (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) * ((p : ℝ) / (ℓ : ℝ)) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc := c2_pos'
  have hc_le := c2_le_half
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓpos
  have hVpos : 0 < Vset.card := by rw [hVcard]; exact hℓpos
  have hB2_ub := ball_twoPointA_two_r_card_le (p := p) hδ hp_large
  have hB1ge := ball_twoPointA_r_card_ge (p := p) hδ hp_large
  have hB1pos : 0 < ((ballFp (twoPointA (p := p) δ) r2).card : ℝ) := by
    have hpos : 0 < c_2 (2 / 3) * (p : ℝ) / (8 * Real.pi) := by positivity
    linarith
  have hB2nn : 0 ≤ ((ballFp (twoPointA (p := p) δ) (2 * r2)).card : ℝ) := by positivity
  have h1le : (1 : ℝ) ≤ c_2 (2 / 3) * (p : ℝ) / 8 := by
    have h1 : (8 * Real.pi / c_2 (2 / 3)) * c_2 (2 / 3) ≤ (p : ℝ) * c_2 (2 / 3) :=
      mul_le_mul_of_nonneg_right hp_large (le_of_lt hc)
    have h2 : (8 * Real.pi / c_2 (2 / 3)) * c_2 (2 / 3) = 8 * Real.pi := by
      field_simp [ne_of_gt hc]
    have h3 : 8 * Real.pi ≤ (p : ℝ) * c_2 (2 / 3) := by linarith [h1, h2]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [h3, hpi1]
  have hG : ((ballFp (twoPointA (p := p) δ) (2 * r2)).card : ℝ) <
      c_2 (2 / 3) * (p : ℝ) := by
    have hcp_pos : 0 < c_2 (2 / 3) * (p : ℝ) := mul_pos hc hpR
    nlinarith [hB2_ub, h1le, hcp_pos]
  have hhit := hitSet_rudnev_bound (p := p) hp2 (twoPointA (p := p) δ) (by norm_num : 0 < 2)
    Vset hV0 hVpos r2 r2_pos r2_le_sqrt hG
  have hB2_le : ((ballFp (twoPointA (p := p) δ) (2 * r2)).card : ℝ) ≤
      3 * (c_2 (2 / 3) * (p : ℝ)) / 8 := by
    have h1 : c_2 (2 / 3) * (p : ℝ) / 4 + 1 ≤
        c_2 (2 / 3) * (p : ℝ) / 4 + c_2 (2 / 3) * (p : ℝ) / 8 := by linarith
    nlinarith [hB2_ub, h1]
  have hratio : (((ballFp (twoPointA (p := p) δ) (2 * r2)).card : ℝ) ^ 2) /
        ((ballFp (twoPointA (p := p) δ) r2).card : ℝ) ≤
      9 * Real.pi * c_2 (2 / 3) * (p : ℝ) / 8 := by
    rw [div_le_iff₀ hB1pos]
    have hsq : (((ballFp (twoPointA (p := p) δ) (2 * r2)).card : ℝ) ^ 2) ≤
        (3 * (c_2 (2 / 3) * (p : ℝ)) / 8) ^ 2 :=
      pow_le_pow_left₀ hB2nn hB2_le 2
    have hB1ge' := hB1ge
    have hprod : (9 * Real.pi * c_2 (2 / 3) * (p : ℝ) / 8) *
          (c_2 (2 / 3) * (p : ℝ) / (8 * Real.pi)) =
        (3 * (c_2 (2 / 3) * (p : ℝ)) / 8) ^ 2 := by
      field_simp [ne_of_gt hpi]
      norm_num
    have hApos : 0 ≤ 9 * Real.pi * c_2 (2 / 3) * (p : ℝ) / 8 := by positivity
    have hmult := mul_le_mul_of_nonneg_left hB1ge' hApos
    linarith [hsq, hprod, hmult]
  have hhit' : (((hitSetFp Vset (2 / 3) (ballFp (twoPointA (p := p) δ) r2)).erase 0).card : ℝ) ≤
      (commonC1 / (ℓ : ℝ)) *
        ((((ballFp (twoPointA (p := p) δ) (2 * r2)).card : ℝ) ^ 2) /
          ((ballFp (twoPointA (p := p) δ) r2).card : ℝ)) := by
    simpa [hVcard] using hhit
  have hcommon : 0 ≤ commonC1 / (ℓ : ℝ) := by
    have := commonC1_pos
    positivity
  calc (((hitSetFp Vset (2 / 3) (ballFp (twoPointA (p := p) δ) r2)).erase 0).card : ℝ)
      ≤ (commonC1 / (ℓ : ℝ)) *
        ((((ballFp (twoPointA (p := p) δ) (2 * r2)).card : ℝ) ^ 2) /
          ((ballFp (twoPointA (p := p) δ) r2).card : ℝ)) := hhit'
    _ ≤ (commonC1 / (ℓ : ℝ)) * (9 * Real.pi * c_2 (2 / 3) * (p : ℝ) / 8) :=
        mul_le_mul_of_nonneg_left hratio hcommon
    _ = (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) * ((p : ℝ) / (ℓ : ℝ)) := by
        field_simp [ne_of_gt hℓR]


private lemma small_n_ET_card_le {p ℓ : ℕ} [Fact p.Prime] {δ : ZMod p}
    (hp2 : p ≠ 2) (hδ : δ ≠ 0) (hℓpos : 0 < ℓ)
    (V : Fin ℓ → ZMod p) (hV : Function.Injective V) (hV0 : ∀ j, V j ≠ 0)
    (hp_large : 8 * Real.pi / c_2 (2 / 3) ≤ (p : ℝ)) :
    ((Finset.univ.filter fun ξ : ZMod p =>
        PhiFp (twoPointA (p := p) δ) V ξ ≤ r2 ^ 2 * (ℓ : ℝ) / 3).card : ℝ) ≤
      1 + (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) * ((p : ℝ) / (ℓ : ℝ)) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓpos
  let A2 : Fin 2 → ZMod p := twoPointA (p := p) δ
  let Vset : Finset (ZMod p) := Finset.univ.image V
  have hVcard : Vset.card = ℓ := by
    dsimp [Vset]
    rw [Finset.card_image_of_injective _ hV]
    simp
  have hV0set : (0 : ZMod p) ∉ Vset := by
    intro hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨j, _, hj⟩
    exact hV0 j hj
  have hsubset : (Finset.univ.filter fun ξ : ZMod p =>
        PhiFp A2 V ξ ≤ r2 ^ 2 * (ℓ : ℝ) / 3) ⊆
      hitSetFp Vset (2 / 3) (ballFp A2 r2) := by
    simpa [A2, Vset] using
      (level_set_subset_hitSet (p := p) (n := 2) (ℓ := ℓ) A2 V hV r2 r2_pos)
  have h0ball : (0 : ZMod p) ∈ ballFp A2 r2 := by
    dsimp [ballFp]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [distFp_zero (by norm_num : 0 < 2)]
    exact le_of_lt r2_pos
  have h0hit : (0 : ZMod p) ∈ hitSetFp Vset (2 / 3) (ballFp A2 r2) := by
    dsimp [hitSetFp]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hfilter : Vset.filter (fun v => v * 0 ∈ ballFp A2 r2) = Vset := by
      apply Finset.filter_true_of_mem
      intro v _
      simpa using h0ball
    rw [hfilter, hVcard]
    have hℓnn : (0 : ℝ) ≤ (ℓ : ℝ) := le_of_lt hℓR
    nlinarith
  have hcard_erase := hitSet_twoPointA_bound (p := p) (ℓ := ℓ) hp2 hδ hℓpos
    Vset hV0set hVcard hp_large
  have hE_le : ((Finset.univ.filter fun ξ : ZMod p =>
        PhiFp A2 V ξ ≤ r2 ^ 2 * (ℓ : ℝ) / 3).card : ℝ) ≤
      ((hitSetFp Vset (2 / 3) (ballFp A2 r2)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  have heq_card : ((hitSetFp Vset (2 / 3) (ballFp A2 r2)).card : ℝ) =
      (((hitSetFp Vset (2 / 3) (ballFp A2 r2)).erase 0).card : ℝ) + 1 := by
    have h := Finset.card_erase_add_one h0hit
    have hcast : (((hitSetFp Vset (2 / 3) (ballFp A2 r2)).erase 0).card : ℝ) + 1 =
        ((hitSetFp Vset (2 / 3) (ballFp A2 r2)).card : ℝ) := by exact_mod_cast h
    linarith
  have hbound : ((Finset.univ.filter fun ξ : ZMod p =>
        PhiFp A2 V ξ ≤ r2 ^ 2 * (ℓ : ℝ) / 3).card : ℝ) ≤
      1 + (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) * ((p : ℝ) / (ℓ : ℝ)) := by
    linarith [hE_le, heq_card, hcard_erase]
  simpa [A2] using hbound


private lemma geom_half_sum_le_two (J : ℕ) :
    (∑ j ∈ Finset.range J, ((1 / 2 : ℝ) ^ j)) ≤ 2 := by
  have h := geom_sum_eq (x := (1 / 2 : ℝ)) (by norm_num) J
  rw [h]
  have hqpos : 0 < (1 / 2 : ℝ) ^ J := by positivity
  have heq : (((1 / 2 : ℝ) ^ J - 1) / ((1 / 2 : ℝ) - 1)) = 2 * (1 - (1 / 2 : ℝ) ^ J) := by
    field_simp
    ring
  rw [heq]
  nlinarith [hqpos]

private lemma exp_neg_le_inv_self {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ 1 / y := by
  have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hpos : 0 < 1 + y := by linarith
  have h2 : (Real.exp y)⁻¹ ≤ (1 + y)⁻¹ := inv_anti₀ hpos h1
  have h3 : (1 + y)⁻¹ ≤ y⁻¹ := inv_anti₀ hy (by linarith)
  rw [Real.exp_neg, one_div]
  exact le_trans h2 h3

private lemma dyadic_exp_sum_le {x : ℝ} (hx : 0 < x) (J : ℕ) :
    (∑ j ∈ Finset.range J,
      ((1 / 2 : ℝ) ^ j) * Real.exp (- x / (4 : ℝ) ^ (j + 1))) ≤ 8 / Real.sqrt x := by
  have hsqrtpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  by_cases hxle : x ≤ 1
  · have hsum_le : (∑ j ∈ Finset.range J,
        ((1 / 2 : ℝ) ^ j) * Real.exp (- x / (4 : ℝ) ^ (j + 1))) ≤
        ∑ j ∈ Finset.range J, ((1 / 2 : ℝ) ^ j) := by
      apply Finset.sum_le_sum
      intro j _
      have hexp_le1 : Real.exp (- x / (4 : ℝ) ^ (j + 1)) ≤ 1 := by
        have hdivnn : 0 ≤ x / (4 : ℝ) ^ (j + 1) := by positivity
        have hle0 : - x / (4 : ℝ) ^ (j + 1) ≤ 0 := by
          have heq : - x / (4 : ℝ) ^ (j + 1) = -(x / (4 : ℝ) ^ (j + 1)) := by ring
          rw [heq]; linarith
        have := Real.exp_le_exp.mpr hle0
        rwa [Real.exp_zero] at this
      have hmul := mul_le_mul_of_nonneg_left hexp_le1
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j)
      simpa using hmul
    have hgeom := geom_half_sum_le_two J
    have hsqrt_le1 : Real.sqrt x ≤ 1 := by
      have h := Real.sqrt_le_sqrt hxle
      rwa [Real.sqrt_one] at h
    have htwo : 2 ≤ 8 / Real.sqrt x := by
      rw [le_div_iff₀ hsqrtpos]
      nlinarith [hsqrt_le1, hsqrtpos]
    linarith
  · have hxgt : 1 < x := lt_of_not_ge hxle
    have hlog4pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    let j0 : ℕ := Nat.ceil (Real.log x / Real.log 4)
    have ha_pos : 0 < Real.log x / Real.log 4 :=
      div_pos (Real.log_pos hxgt) hlog4pos
    have hj0_ne : j0 ≠ 0 := by
      intro h
      have hle : Nat.ceil (Real.log x / Real.log 4) ≤ 0 := by omega
      rw [Nat.ceil_le] at hle
      linarith
    have hj0_pos : 1 ≤ j0 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hj0_ne)
    have hx_upper : x ≤ (4 : ℝ) ^ j0 := by
      have ha_le : Real.log x / Real.log 4 ≤ (j0 : ℝ) := Nat.le_ceil _
      have hlog_le : Real.log x ≤ (j0 : ℝ) * Real.log 4 := (div_le_iff₀ hlog4pos).mp ha_le
      calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
        _ ≤ Real.exp ((j0 : ℝ) * Real.log 4) := Real.exp_le_exp.mpr hlog_le
        _ = (Real.exp (Real.log 4)) ^ j0 := by rw [← Real.exp_nat_mul]
        _ = (4 : ℝ) ^ j0 := by rw [Real.exp_log (by norm_num)]
    have hx_lower : (4 : ℝ) ^ (j0 - 1) < x := by
      have ha_lt : (j0 : ℝ) < Real.log x / Real.log 4 + 1 :=
        Nat.ceil_lt_add_one (le_of_lt ha_pos)
      have hlt_a : (j0 : ℝ) - 1 < Real.log x / Real.log 4 := by linarith
      have hcast : ((j0 - 1 : ℕ) : ℝ) = (j0 : ℝ) - 1 := by
        rw [Nat.cast_sub hj0_pos]; norm_num
      have hlog_lower : ((j0 - 1 : ℕ) : ℝ) * Real.log 4 < Real.log x := by
        rw [hcast]
        have hm := mul_lt_mul_of_pos_right hlt_a hlog4pos
        rwa [div_mul_cancel₀ (Real.log x) (ne_of_gt hlog4pos)] at hm
      calc (4 : ℝ) ^ (j0 - 1) = (Real.exp (Real.log 4)) ^ (j0 - 1) := by
            rw [Real.exp_log (by norm_num)]
        _ = Real.exp (((j0 - 1 : ℕ) : ℝ) * Real.log 4) := by
            rw [← Real.exp_nat_mul]
        _ < Real.exp (Real.log x) := Real.exp_lt_exp.mpr hlog_lower
        _ = x := Real.exp_log hx
    let K : ℕ := j0 - 1
    have hpoint : ∀ j : ℕ,
        ((1 / 2 : ℝ) ^ j) * Real.exp (- x / (4 : ℝ) ^ (j + 1)) ≤
          if j < K then 4 * (2 : ℝ) ^ j / x else (1 / 2 : ℝ) ^ j := by
      intro j
      by_cases hj : j < K
      · rw [if_pos hj]
        have hj1 : j + 1 ≤ j0 - 1 := by omega
        have h4pos : 0 < (4 : ℝ) ^ (j + 1) := by positivity
        have hy_pos : 0 < x / (4 : ℝ) ^ (j + 1) := by positivity
        have hexp := exp_neg_le_inv_self hy_pos
        have hexp' : Real.exp (- x / (4 : ℝ) ^ (j + 1)) ≤ 1 / (x / (4 : ℝ) ^ (j + 1)) := by
          simpa [neg_div] using hexp
        have hmul := mul_le_mul_of_nonneg_left hexp'
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j)
        have hpow : ((1 / 2 : ℝ) ^ j) * ((4 : ℝ) ^ (j + 1)) = 4 * (2 : ℝ) ^ j := by
          rw [pow_succ, ← mul_assoc, ← mul_pow]
          norm_num
          ring
        have hEq : ((1 / 2 : ℝ) ^ j) * (1 / (x / (4 : ℝ) ^ (j + 1))) =
            4 * (2 : ℝ) ^ j / x := by
          have hrecip : (1 / (x / (4 : ℝ) ^ (j + 1))) = (4 : ℝ) ^ (j + 1) / x := by
            field_simp [ne_of_gt hx, ne_of_gt h4pos]
          rw [hrecip]
          have hmul2 : ((1 / 2 : ℝ) ^ j) * ((4 : ℝ) ^ (j + 1) / x) =
              (((1 / 2 : ℝ) ^ j) * ((4 : ℝ) ^ (j + 1))) / x := by ring
          rw [hmul2, hpow]
        calc ((1 / 2 : ℝ) ^ j) * Real.exp (- x / (4 : ℝ) ^ (j + 1))
            ≤ ((1 / 2 : ℝ) ^ j) * (1 / (x / (4 : ℝ) ^ (j + 1))) := hmul
          _ = 4 * (2 : ℝ) ^ j / x := hEq
      · rw [if_neg hj]
        have hexp_le1 : Real.exp (- x / (4 : ℝ) ^ (j + 1)) ≤ 1 := by
          have hdivnn : 0 ≤ x / (4 : ℝ) ^ (j + 1) := by positivity
          have hle0 : - x / (4 : ℝ) ^ (j + 1) ≤ 0 := by
            have heq : - x / (4 : ℝ) ^ (j + 1) = -(x / (4 : ℝ) ^ (j + 1)) := by ring
            rw [heq]; linarith
          have := Real.exp_le_exp.mpr hle0
          rwa [Real.exp_zero] at this
        have hmul := mul_le_mul_of_nonneg_left hexp_le1
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j)
        simpa using hmul
    have hsum_le : (∑ j ∈ Finset.range J,
          ((1 / 2 : ℝ) ^ j) * Real.exp (- x / (4 : ℝ) ^ (j + 1))) ≤
        ∑ j ∈ Finset.range J, (if j < K then 4 * (2 : ℝ) ^ j / x else (1 / 2 : ℝ) ^ j) :=
      Finset.sum_le_sum (fun j _ => hpoint j)
    have hpow2K : (2 : ℝ) ^ K < Real.sqrt x := by
      have hsq : ((2 : ℝ) ^ K) ^ 2 = (4 : ℝ) ^ K := by
        calc ((2 : ℝ) ^ K) ^ 2 = (2 : ℝ) ^ (K * 2) := by rw [pow_mul]
          _ = (2 : ℝ) ^ (2 * K) := by rw [show K * 2 = 2 * K by omega]
          _ = ((2 : ℝ) ^ 2) ^ K := by rw [pow_mul]
          _ = (4 : ℝ) ^ K := by norm_num
      have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx)
      have hKx : (4 : ℝ) ^ K < x := hx_lower
      nlinarith [sq_nonneg ((2 : ℝ) ^ K), hsqrtpos, hsqx, hsq, hKx]
    have hpow2j0 : Real.sqrt x ≤ (2 : ℝ) ^ j0 := by
      have hsq : ((2 : ℝ) ^ j0) ^ 2 = (4 : ℝ) ^ j0 := by
        calc ((2 : ℝ) ^ j0) ^ 2 = (2 : ℝ) ^ (j0 * 2) := by rw [pow_mul]
          _ = (2 : ℝ) ^ (2 * j0) := by rw [show j0 * 2 = 2 * j0 by omega]
          _ = ((2 : ℝ) ^ 2) ^ j0 := by rw [pow_mul]
          _ = (4 : ℝ) ^ j0 := by norm_num
      have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx)
      nlinarith [hsqrtpos, pow_pos (by norm_num : (0 : ℝ) < 2) j0, hx_upper, hsqx, hsq]
    have hgeom : ∀ n : ℕ, (∑ i ∈ Finset.range n, ((1 / 2 : ℝ) ^ i)) ≤ 2 :=
      fun n => geom_half_sum_le_two n
    have hif_le : (∑ j ∈ Finset.range J,
          (if j < K then 4 * (2 : ℝ) ^ j / x else (1 / 2 : ℝ) ^ j)) ≤ 8 / Real.sqrt x := by
      rcases le_total K J with hKJ | hJK
      · have hJeq : K + (J - K) = J := Nat.add_sub_cancel' hKJ
        rw [← hJeq, Finset.sum_range_add]
        have hfirst : (∑ i ∈ Finset.range K,
              (if i < K then 4 * (2 : ℝ) ^ i / x else (1 / 2 : ℝ) ^ i)) =
            ∑ i ∈ Finset.range K, 4 * (2 : ℝ) ^ i / x := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [if_pos (Finset.mem_range.mp hi)]
        have hsecond : (∑ i ∈ Finset.range (J - K),
              (if K + i < K then 4 * (2 : ℝ) ^ (K + i) / x else (1 / 2 : ℝ) ^ (K + i))) =
            ∑ i ∈ Finset.range (J - K), ((1 / 2 : ℝ) ^ K) * ((1 / 2 : ℝ) ^ i) := by
          apply Finset.sum_congr rfl
          intro i _
          have hnot : ¬ K + i < K := by omega
          rw [if_neg hnot, pow_add]
        rw [hfirst, hsecond]
        have hsum2 : (∑ i ∈ Finset.range K, (2 : ℝ) ^ i) = (2 : ℝ) ^ K - 1 := by
          have h := geom_sum_eq (x := (2 : ℝ)) (by norm_num) K
          norm_num at h
          exact h
        have hfirst_bound : (∑ i ∈ Finset.range K, 4 * (2 : ℝ) ^ i / x) ≤ 4 / Real.sqrt x := by
          have hval : (∑ i ∈ Finset.range K, 4 * (2 : ℝ) ^ i / x) =
              4 * ((2 : ℝ) ^ K - 1) / x := by
            rw [← Finset.sum_div, ← Finset.mul_sum, hsum2]
          rw [hval]
          have hnum : 4 * ((2 : ℝ) ^ K - 1) ≤ 4 * (2 : ℝ) ^ K := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
            nlinarith
          have hdiv : 4 * ((2 : ℝ) ^ K - 1) / x ≤ 4 * (2 : ℝ) ^ K / x :=
            div_le_div_of_nonneg_right hnum (le_of_lt hx)
          have hdiv2 : 4 * (2 : ℝ) ^ K / x ≤ 4 / Real.sqrt x := by
            rw [div_le_div_iff₀ hx hsqrtpos]
            have h1 : (2 : ℝ) ^ K * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
              mul_le_mul_of_nonneg_right (le_of_lt hpow2K) (le_of_lt hsqrtpos)
            have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx)
            nlinarith [h1, hsqx]
          exact le_trans hdiv hdiv2
        have hsecond_bound : (∑ i ∈ Finset.range (J - K),
              ((1 / 2 : ℝ) ^ K) * ((1 / 2 : ℝ) ^ i)) ≤ 4 / Real.sqrt x := by
          rw [← Finset.mul_sum]
          have hg := hgeom (J - K)
          have hqK_nonneg : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
          have h1 := mul_le_mul_of_nonneg_left hg hqK_nonneg
          have hK_eq : ((1 / 2 : ℝ) ^ K) = 2 / (2 : ℝ) ^ j0 := by
            have hpow : (2 : ℝ) ^ j0 = (2 : ℝ) ^ K * 2 := by
              dsimp [K]
              conv_lhs => rw [show j0 = (j0 - 1) + 1 by omega]
              rw [pow_succ]
            have hhalf : ((1 / 2 : ℝ) ^ K) * ((2 : ℝ) ^ K) = 1 := by
              rw [← mul_pow]; norm_num
            rw [hpow]
            have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
            field_simp [h2K]
            exact hhalf
          have hbound : ((1 / 2 : ℝ) ^ K) * 2 ≤ 4 / Real.sqrt x := by
            rw [hK_eq]
            have hle : (1 / (2 : ℝ) ^ j0) ≤ 1 / Real.sqrt x :=
              one_div_le_one_div_of_le hsqrtpos hpow2j0
            calc (2 / (2 : ℝ) ^ j0) * 2 = 4 * (1 / (2 : ℝ) ^ j0) := by field_simp; ring
              _ ≤ 4 * (1 / Real.sqrt x) := by
                  apply mul_le_mul_of_nonneg_left hle (by norm_num)
              _ = 4 / Real.sqrt x := by ring
          linarith [h1, hbound]
        have hsum_bound := add_le_add hfirst_bound hsecond_bound
        have hsum_eq2 : (4 : ℝ) / Real.sqrt x + 4 / Real.sqrt x = 8 / Real.sqrt x := by ring
        linarith [hsum_bound, hsum_eq2]
      · have hsum_eq : (∑ j ∈ Finset.range J,
            (if j < K then 4 * (2 : ℝ) ^ j / x else (1 / 2 : ℝ) ^ j)) =
            ∑ j ∈ Finset.range J, 4 * (2 : ℝ) ^ j / x := by
          apply Finset.sum_congr rfl
          intro j hj
          have hlt : j < K := lt_of_lt_of_le (Finset.mem_range.mp hj) hJK
          rw [if_pos hlt]
        rw [hsum_eq]
        have hsum2 : (∑ j ∈ Finset.range J, (2 : ℝ) ^ j) = (2 : ℝ) ^ J - 1 := by
          have h := geom_sum_eq (x := (2 : ℝ)) (by norm_num) J
          norm_num at h
          exact h
        have hval : (∑ j ∈ Finset.range J, 4 * (2 : ℝ) ^ j / x) =
            4 * ((2 : ℝ) ^ J - 1) / x := by
          rw [← Finset.sum_div, ← Finset.mul_sum, hsum2]
        rw [hval]
        have hpow2J : (2 : ℝ) ^ J < Real.sqrt x := by
          have hleK : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ K :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hJK
          linarith [hpow2K]
        have hnum : 4 * ((2 : ℝ) ^ J - 1) ≤ 4 * (2 : ℝ) ^ J := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
          nlinarith
        have hdiv : 4 * ((2 : ℝ) ^ J - 1) / x ≤ 4 * (2 : ℝ) ^ J / x :=
          div_le_div_of_nonneg_right hnum (le_of_lt hx)
        have hdiv2 : 4 * (2 : ℝ) ^ J / x ≤ 4 / Real.sqrt x := by
          rw [div_le_div_iff₀ hx hsqrtpos]
          have h1 : (2 : ℝ) ^ J * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
            mul_le_mul_of_nonneg_right (le_of_lt hpow2J) (le_of_lt hsqrtpos)
          have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx)
          nlinarith [h1, hsqx]
        have h4 : 4 / Real.sqrt x ≤ 8 / Real.sqrt x := by
          rw [div_le_div_iff₀ hsqrtpos hsqrtpos]
          nlinarith [hsqrtpos]
        exact le_trans (le_trans hdiv hdiv2) h4
    exact le_trans hsum_le hif_le


private lemma two_mul_le_two_pow_two_mul (m : ℕ) (hm : 1 ≤ m) :
    (2 * (m : ℝ)) ≤ (2 : ℝ) ^ (2 * m) := by
  have h2m : ∀ n : ℕ, (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        have hpow_nonneg : 0 ≤ (2 : ℝ) ^ n := by positivity
        have hn : (n : ℝ) + 2 ≤ ((n : ℝ) + 1) * 2 := by
          have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        calc ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
          _ ≤ ((n : ℝ) + 1) * 2 := hn
          _ ≤ (2 : ℝ) ^ n * 2 := by nlinarith
          _ = (2 : ℝ) ^ (n + 1) := by rw [pow_succ]
  have hle := h2m m
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsq : ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (2 * m) := by
    calc ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (m * 2) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ (2 * m) := by rw [show m * 2 = 2 * m by omega]
  have hpowpos : 0 < (2 : ℝ) ^ m := by positivity
  have hsq_le : ((m : ℝ) + 1) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith) hle
  have hmquad : 2 * (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [hmR]
  linarith [hmquad, hsq_le, hsq]

private lemma exp_sum_bound_of_level {p : ℕ} [Fact p.Prime]
    (Φ : ZMod p → ℝ) (hΦ0 : Φ 0 = 0) (hΦnn : ∀ x, 0 ≤ Φ x)
    {T α : ℝ} (hT : 0 < T) (hα : 0 < α)
    (hlevel : ∀ t : ℝ, 0 < t → t ≤ T →
      (((Finset.univ.filter fun ξ : ZMod p => Φ ξ ≤ t).card : ℕ) : ℝ) ≤
        1 + 2 * ((Finset.univ.filter fun ξ : ZMod p => Φ ξ ≤ T).card : ℝ) *
          Real.sqrt (t / T)) :
    (1 / (p : ℝ)) * (∑ ξ : ZMod p, Real.exp (-α * Φ ξ)) ≤
      Real.exp (-α * T) + 2 / (p : ℝ) +
        16 * ((Finset.univ.filter fun ξ : ZMod p => Φ ξ ≤ T).card : ℝ) /
          ((p : ℝ) * Real.sqrt (α * T)) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hαTpos : 0 < α * T := mul_pos hα hT
  have hsqrtαTpos : 0 < Real.sqrt (α * T) := Real.sqrt_pos.mpr hαTpos
  let ET : Finset (ZMod p) := Finset.univ.filter fun ξ : ZMod p => Φ ξ ≤ T
  let m : ℕ := ET.card
  let B : ℝ := (m : ℝ)
  have h0ET : (0 : ZMod p) ∈ ET := by
    dsimp [ET]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hΦ0]
    exact le_of_lt hT
  have hmpos : 1 ≤ m := by
    dsimp [m]
    exact Finset.card_pos.mpr ⟨0, h0ET⟩
  have hBpos : 0 < B := by
    dsimp [B]
    exact_mod_cast hmpos
  let J : ℕ := 2 * m
  have hJpow : (2 * B) / (2 : ℝ) ^ J ≤ 1 := by
    have hpow := two_mul_le_two_pow_two_mul m hmpos
    have hJ : (2 : ℝ) ^ J = (2 : ℝ) ^ (2 * m) := by dsimp [J]
    have hB : B = (m : ℝ) := rfl
    rw [hJ, hB]
    rw [div_le_one (by positivity)]
    exact hpow
  let tLow : ℝ := T / (4 : ℝ) ^ J
  have htLow_pos : 0 < tLow := by dsimp [tLow]; positivity
  have htLow_leT : tLow ≤ T := by
    dsimp [tLow]
    have hpow1 : (1 : ℝ) ≤ (4 : ℝ) ^ J := one_le_pow₀ (by norm_num)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ J)]
    nlinarith [hT]
  let tailH : Finset (ZMod p) := Finset.univ.filter fun ξ : ZMod p => Φ ξ ≤ tLow
  let shellH : ℕ → Finset (ZMod p) := fun j =>
    Finset.univ.filter fun ξ : ZMod p =>
      T / (4 : ℝ) ^ (j + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ j
  let f : ZMod p → ℝ := fun ξ => Real.exp (-α * Φ ξ)
  let gHigh : ℝ := Real.exp (-α * T)
  have hpoint : ∀ ξ : ZMod p,
      f ξ ≤ gHigh +
        (if Φ ξ ≤ tLow then (1 : ℝ) else 0) +
        ∑ j ∈ Finset.range J,
          (if T / (4 : ℝ) ^ (j + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ j
            then Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) else 0) := by
    intro ξ
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range J,
          (if T / (4 : ℝ) ^ (j + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ j
            then Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) else 0) := by
      apply Finset.sum_nonneg
      intro j _
      by_cases hc : T / (4 : ℝ) ^ (j + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ j
      · rw [if_pos hc]; positivity
      · rw [if_neg hc]
    by_cases hlow : Φ ξ ≤ tLow
    · have hf_le1 : f ξ ≤ 1 := by
        dsimp [f]
        have harg : -α * Φ ξ ≤ 0 := by
          have := hΦnn ξ
          nlinarith [hα]
        have := Real.exp_le_exp.mpr harg
        rwa [Real.exp_zero] at this
      rw [if_pos hlow]
      have hhigh_pos : 0 ≤ gHigh := le_of_lt (Real.exp_pos _)
      linarith
    · rw [if_neg hlow]
      by_cases hhigh : Φ ξ ≤ T
      · -- find shell j
        have hex : ∃ j : ℕ, ¬ (Φ ξ ≤ T / (4 : ℝ) ^ j) := ⟨J, by
          dsimp [tLow] at hlow; exact hlow⟩
        let j0 : ℕ := Nat.find hex
        have hnotQ : ¬ (Φ ξ ≤ T / (4 : ℝ) ^ j0) := Nat.find_spec hex
        have hj0_le : j0 ≤ J := Nat.find_min' hex (by dsimp [tLow] at hlow; exact hlow)
        have hj0_ne : j0 ≠ 0 := by
          intro h0
          rw [h0] at hnotQ
          have h4 : (4 : ℝ) ^ 0 = 1 := by norm_num
          rw [h4] at hnotQ
          have : T / 1 = T := by ring
          rw [this] at hnotQ
          exact hnotQ hhigh
        have hj0_pos : 1 ≤ j0 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hj0_ne)
        let j : ℕ := j0 - 1
        have hj_lt : j < J := by dsimp [j]; omega
        have hj_mem : j ∈ Finset.range J := Finset.mem_range.mpr hj_lt
        have hprev : Φ ξ ≤ T / (4 : ℝ) ^ j := by
          have hmin : j < j0 := by dsimp [j]; omega
          have hnotp := Nat.find_min hex hmin
          by_contra hcon
          exact hnotp hcon
        have hlow_shell : T / (4 : ℝ) ^ (j + 1) < Φ ξ := by
          have h1 : j + 1 = j0 := by dsimp [j]; omega
          rw [h1]
          exact not_le.mp hnotQ
        have hcond : T / (4 : ℝ) ^ (j + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ j := ⟨hlow_shell, hprev⟩
        have hterm : Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) ≤
            ∑ i ∈ Finset.range J,
              (if T / (4 : ℝ) ^ (i + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ i
                then Real.exp (-α * (T / (4 : ℝ) ^ (i + 1))) else 0) := by
          have hsingle : (if T / (4 : ℝ) ^ (j + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ j
                then Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) else 0) =
              Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) := if_pos hcond
          rw [← hsingle]
          apply Finset.single_le_sum
            (f := fun i : ℕ => if T / (4 : ℝ) ^ (i + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ i
                then Real.exp (-α * (T / (4 : ℝ) ^ (i + 1))) else 0)
            (fun i _ => by
              by_cases hc : T / (4 : ℝ) ^ (i + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ i
              · rw [if_pos hc]; positivity
              · rw [if_neg hc])
            hj_mem
        have hf_le : f ξ ≤ Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) := by
          dsimp [f]
          apply Real.exp_le_exp.mpr
          have hargpos : T / (4 : ℝ) ^ (j + 1) < Φ ξ := hlow_shell
          nlinarith [hα]
        calc f ξ ≤ Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) := hf_le
          _ ≤ ∑ i ∈ Finset.range J, (if T / (4 : ℝ) ^ (i + 1) < Φ ξ ∧
                Φ ξ ≤ T / (4 : ℝ) ^ i
                then Real.exp (-α * (T / (4 : ℝ) ^ (i + 1))) else 0) := hterm
          _ ≤ gHigh + 0 + ∑ i ∈ Finset.range J, (if T / (4 : ℝ) ^ (i + 1) < Φ ξ ∧
                Φ ξ ≤ T / (4 : ℝ) ^ i
                then Real.exp (-α * (T / (4 : ℝ) ^ (i + 1))) else 0) := by
              have hhigh_pos : 0 ≤ gHigh := le_of_lt (Real.exp_pos _)
              linarith
      · have hTlt : T < Φ ξ := lt_of_not_ge hhigh
        have hf_le_high : f ξ ≤ gHigh := by
          dsimp [f, gHigh]
          apply Real.exp_le_exp.mpr
          nlinarith [hα]
        have hsum_zero : (∑ i ∈ Finset.range J,
              (if T / (4 : ℝ) ^ (i + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ i
                then Real.exp (-α * (T / (4 : ℝ) ^ (i + 1))) else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have hnot : ¬ (T / (4 : ℝ) ^ (i + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ i) := by
            intro hc
            have hleT : T / (4 : ℝ) ^ i ≤ T := by
              have hpow1 : (1 : ℝ) ≤ (4 : ℝ) ^ i := one_le_pow₀ (by norm_num)
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ i)]
              nlinarith [hT]
            linarith [hc.2, hTlt, hleT]
          rw [if_neg hnot]
        rw [hsum_zero]
        have hg : gHigh + 0 + 0 = gHigh := by ring
        rw [hg]
        exact hf_le_high
  -- sum the pointwise bound
  have hsum_le := Finset.sum_le_sum (fun ξ (_ : ξ ∈ Finset.univ) => hpoint ξ)
  -- evaluate the three sums
  have hsum_high : (∑ ξ : ZMod p, gHigh) = (p : ℝ) * gHigh := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card]
  have hsum_tail : (∑ ξ : ZMod p, (if Φ ξ ≤ tLow then (1 : ℝ) else 0)) =
      (tailH.card : ℝ) := by
    simp [tailH, Finset.sum_boole]
  have hsum_shell : (∑ ξ : ZMod p, ∑ j ∈ Finset.range J,
        (if T / (4 : ℝ) ^ (j + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ j
          then Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) else 0)) =
      ∑ j ∈ Finset.range J,
        Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) * (shellH j).card := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hboole : (∑ ξ : ZMod p,
          (if T / (4 : ℝ) ^ (j + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ j
            then Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) else 0)) =
        Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) *
          ∑ ξ : ZMod p, (if T / (4 : ℝ) ^ (j + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ j
            then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ξ _
      by_cases hc : T / (4 : ℝ) ^ (j + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ j
      · simp [hc]
      · simp [hc]
    rw [hboole]
    have hcard : (∑ ξ : ZMod p,
          (if T / (4 : ℝ) ^ (j + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ j
            then (1 : ℝ) else 0)) = ((shellH j).card : ℝ) := by
      simp [shellH, Finset.sum_boole]
    rw [hcard]
  -- bounds on tail and shell counts
  have htail_card_le : (tailH.card : ℝ) ≤ 2 := by
    have hlev := hlevel tLow htLow_pos htLow_leT
    dsimp [tailH, ET, m, B] at hlev ⊢
    have hsqrt_low : Real.sqrt (tLow / T) = 1 / (2 : ℝ) ^ J := by
      dsimp [tLow]
      have hTne : T ≠ 0 := ne_of_gt hT
      have h4pos : 0 < (4 : ℝ) ^ J := by positivity
      have h2pos : 0 < (2 : ℝ) ^ J := by positivity
      have hratio : (T / (4 : ℝ) ^ J) / T = 1 / (4 : ℝ) ^ J := by
        field_simp [hTne]
      have h4eq : (4 : ℝ) ^ J = ((2 : ℝ) ^ J) ^ 2 := by
        calc (4 : ℝ) ^ J = ((2 : ℝ) ^ 2) ^ J := by norm_num
          _ = (2 : ℝ) ^ (2 * J) := by rw [← pow_mul]
          _ = (2 : ℝ) ^ (J * 2) := by rw [show 2 * J = J * 2 by omega]
          _ = ((2 : ℝ) ^ J) ^ 2 := by rw [pow_mul]
      rw [hratio]
      have hsq_eq : (1 / (2 : ℝ) ^ J) ^ 2 = 1 / (4 : ℝ) ^ J := by
        rw [h4eq]
        field_simp [ne_of_gt h2pos]
      have hnonneg : 0 ≤ 1 / (2 : ℝ) ^ J := by positivity
      have hsq : (Real.sqrt (1 / (4 : ℝ) ^ J)) ^ 2 = (1 / (2 : ℝ) ^ J) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), hsq_eq]
      have hsqrt_nonneg : 0 ≤ Real.sqrt (1 / (4 : ℝ) ^ J) := Real.sqrt_nonneg _
      have hs := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      rcases hs with h | h
      · exact h
      · have hneg : 0 ≤ 1 / (2 : ℝ) ^ J := by positivity
        linarith
    rw [hsqrt_low] at hlev
    have hB2 : 2 * ((Finset.univ.filter fun ξ : ZMod p => Φ ξ ≤ T).card : ℝ) *
        (1 / (2 : ℝ) ^ J) ≤ 1 := by
      have hcard_eq : ((Finset.univ.filter fun ξ : ZMod p => Φ ξ ≤ T).card : ℝ) = B := by rfl
      rw [hcard_eq]
      have h1 : 2 * B * (1 / (2 : ℝ) ^ J) = (2 * B) / (2 : ℝ) ^ J := by ring
      rw [h1]
      exact hJpow
    linarith
  have hshell_card_le : ∀ j ∈ Finset.range J,
      ((shellH j).card : ℝ) ≤ 2 * B / (2 : ℝ) ^ j := by
    intro j hj
    have hjlt : j < J := Finset.mem_range.mp hj
    let tj : ℝ := T / (4 : ℝ) ^ j
    have htj_pos : 0 < tj := by dsimp [tj]; positivity
    have htj_leT : tj ≤ T := by
      dsimp [tj]
      have hpow1 : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ j)]
      nlinarith [hT]
    have hlev := hlevel tj htj_pos htj_leT
    have h0Et : (0 : ZMod p) ∈ Finset.univ.filter (fun ξ : ZMod p => Φ ξ ≤ tj) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hΦ0]
      exact le_of_lt htj_pos
    have hsub : shellH j ⊆ (Finset.univ.filter fun ξ : ZMod p => Φ ξ ≤ tj).erase 0 := by
      intro ξ hξ
      dsimp [shellH] at hξ
      rw [Finset.mem_filter] at hξ
      rcases hξ with ⟨_, hlow, hup⟩
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hzero
        have hPhi0 : Φ ξ = 0 := by rw [hzero, hΦ0]
        have hlow' : 0 < T / (4 : ℝ) ^ (j + 1) := by positivity
        linarith
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hup⟩
    have hcard_le : (shellH j).card ≤ ((Finset.univ.filter fun ξ : ZMod p => Φ ξ ≤ tj).erase 0).card :=
      Finset.card_le_card hsub
    have herase_card : (((Finset.univ.filter fun ξ : ZMod p => Φ ξ ≤ tj).erase 0).card : ℝ) =
        ((Finset.univ.filter fun ξ : ZMod p => Φ ξ ≤ tj).card : ℝ) - 1 := by
      have h := Finset.card_erase_add_one h0Et
      have hcast : (((Finset.univ.filter fun ξ : ZMod p => Φ ξ ≤ tj).erase 0).card : ℝ) + 1 =
          ((Finset.univ.filter fun ξ : ZMod p => Φ ξ ≤ tj).card : ℝ) := by exact_mod_cast h
      linarith
    have hcard_leR : ((shellH j).card : ℝ) ≤
        ((Finset.univ.filter fun ξ : ZMod p => Φ ξ ≤ tj).erase 0).card := by exact_mod_cast hcard_le
    have hsqrt_j : Real.sqrt (tj / T) = 1 / (2 : ℝ) ^ j := by
      dsimp [tj]
      have hTne : T ≠ 0 := ne_of_gt hT
      have h2pos : 0 < (2 : ℝ) ^ j := by positivity
      have hratio : (T / (4 : ℝ) ^ j) / T = 1 / (4 : ℝ) ^ j := by field_simp [hTne]
      have h4eq : (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
        calc (4 : ℝ) ^ j = ((2 : ℝ) ^ 2) ^ j := by norm_num
          _ = (2 : ℝ) ^ (2 * j) := by rw [← pow_mul]
          _ = (2 : ℝ) ^ (j * 2) := by rw [show 2 * j = j * 2 by omega]
          _ = ((2 : ℝ) ^ j) ^ 2 := by rw [pow_mul]
      rw [hratio]
      have hsq_eq : (1 / (2 : ℝ) ^ j) ^ 2 = 1 / (4 : ℝ) ^ j := by
        rw [h4eq]; field_simp [ne_of_gt h2pos]
      have hsq : (Real.sqrt (1 / (4 : ℝ) ^ j)) ^ 2 = (1 / (2 : ℝ) ^ j) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), hsq_eq]
      have hsqrt_nonneg : 0 ≤ Real.sqrt (1 / (4 : ℝ) ^ j) := Real.sqrt_nonneg _
      have hs := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      rcases hs with h | h
      · exact h
      · have hneg : 0 ≤ 1 / (2 : ℝ) ^ j := by positivity
        linarith
    rw [hsqrt_j] at hlev
    have hB' : ((Finset.univ.filter fun ξ : ZMod p => Φ ξ ≤ T).card : ℝ) = B := by rfl
    rw [hB'] at hlev
    have hcomb : ((Finset.univ.filter fun ξ : ZMod p => Φ ξ ≤ tj).card : ℝ) - 1 ≤
        2 * B * (1 / (2 : ℝ) ^ j) := by linarith [hlev]
    have hfinal : 2 * B * (1 / (2 : ℝ) ^ j) = 2 * B / (2 : ℝ) ^ j := by ring
    rw [hfinal] at hcomb
    linarith [hcard_leR, herase_card, hcomb]
  -- weighted shell sum
  have hshell_sum_le : (∑ j ∈ Finset.range J,
        Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) * (shellH j).card) ≤
      16 * B / Real.sqrt (α * T) := by
    have h1 : (∑ j ∈ Finset.range J,
          Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) * (shellH j).card) ≤
        ∑ j ∈ Finset.range J,
          Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) * (2 * B / (2 : ℝ) ^ j) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left (hshell_card_le j hj) (le_of_lt (Real.exp_pos _))
    have h2 : (∑ j ∈ Finset.range J,
          Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) * (2 * B / (2 : ℝ) ^ j)) =
        2 * B * (∑ j ∈ Finset.range J,
          ((1 / 2 : ℝ) ^ j) * Real.exp (- (α * T) / (4 : ℝ) ^ (j + 1))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hexp_arg : Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) =
          Real.exp (- (α * T) / (4 : ℝ) ^ (j + 1)) := by
        congr 1
        ring
      rw [hexp_arg]
      have hinv : (2 * B / (2 : ℝ) ^ j) = (2 * B) * ((1 / 2 : ℝ) ^ j) := by
        rw [div_eq_mul_inv]
        have hpowinv : ((2 : ℝ) ^ j)⁻¹ = (1 / 2 : ℝ) ^ j := by
          rw [← inv_pow]; norm_num
        rw [hpowinv]
      rw [hinv]
      ring
    have hdyad := dyadic_exp_sum_le hαTpos J
    have hmul := mul_le_mul_of_nonneg_left hdyad (by positivity : 0 ≤ 2 * B)
    have h3 : 2 * B * (∑ j ∈ Finset.range J,
          ((1 / 2 : ℝ) ^ j) * Real.exp (- (α * T) / (4 : ℝ) ^ (j + 1))) ≤
        2 * B * (8 / Real.sqrt (α * T)) := hmul
    have h4 : 2 * B * (8 / Real.sqrt (α * T)) = 16 * B / Real.sqrt (α * T) := by ring
    exact le_trans h1 (le_trans (le_of_eq h2) (le_trans h3 (le_of_eq h4)))
  -- assemble
  have hsum_upper1 : (∑ ξ : ZMod p, f ξ) ≤
      (∑ ξ : ZMod p, gHigh) +
        (∑ ξ : ZMod p, (if Φ ξ ≤ tLow then (1 : ℝ) else 0)) +
        (∑ ξ : ZMod p, ∑ j ∈ Finset.range J,
          (if T / (4 : ℝ) ^ (j + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ j
            then Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) else 0)) := by
    have h := hsum_le
    have hsplit : (∑ ξ : ZMod p, (gHigh +
          (if Φ ξ ≤ tLow then (1 : ℝ) else 0) +
          ∑ j ∈ Finset.range J,
            (if T / (4 : ℝ) ^ (j + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ j
              then Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) else 0))) =
        (∑ ξ : ZMod p, gHigh) +
          (∑ ξ : ZMod p, (if Φ ξ ≤ tLow then (1 : ℝ) else 0)) +
          (∑ ξ : ZMod p, ∑ j ∈ Finset.range J,
            (if T / (4 : ℝ) ^ (j + 1) < Φ ξ ∧ Φ ξ ≤ T / (4 : ℝ) ^ j
              then Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) else 0)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith [h, hsplit]
  have hsum_upper2 : (∑ ξ : ZMod p, f ξ) ≤
      (p : ℝ) * gHigh + (tailH.card : ℝ) +
        ∑ j ∈ Finset.range J,
          Real.exp (-α * (T / (4 : ℝ) ^ (j + 1))) * (shellH j).card := by
    rw [hsum_high, hsum_tail, hsum_shell] at hsum_upper1
    exact hsum_upper1
  have hsum_bound' : (∑ ξ : ZMod p, f ξ) ≤
      (p : ℝ) * gHigh + 2 + 16 * B / Real.sqrt (α * T) := by
    have h1 : (tailH.card : ℝ) + 16 * B / Real.sqrt (α * T) ≤
        2 + 16 * B / Real.sqrt (α * T) := by linarith [htail_card_le]
    linarith [hsum_upper2, hshell_sum_le, h1]
  have hfinal : (1 / (p : ℝ)) * (∑ ξ : ZMod p, f ξ) ≤
      Real.exp (-α * T) + 2 / (p : ℝ) +
        16 * B / ((p : ℝ) * Real.sqrt (α * T)) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_bound' (by positivity : 0 ≤ 1 / (p : ℝ))
    have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR
    have hg_eq : (1 / (p : ℝ)) * ((p : ℝ) * gHigh) = gHigh := by field_simp [hpne]
    have h2_eq : (1 / (p : ℝ)) * 2 = 2 / (p : ℝ) := by ring
    have h3_eq : (1 / (p : ℝ)) * (16 * B / Real.sqrt (α * T)) =
        16 * B / ((p : ℝ) * Real.sqrt (α * T)) := by field_simp [hpne]
    have hexpand : (1 / (p : ℝ)) * ((p : ℝ) * gHigh + 2 + 16 * B / Real.sqrt (α * T)) =
        gHigh + 2 / (p : ℝ) + 16 * B / ((p : ℝ) * Real.sqrt (α * T)) := by
      rw [mul_add, mul_add, hg_eq, h2_eq, h3_eq]
    rwa [hexpand] at h1
  simpa [f, gHigh, B, m, ET] using hfinal


private lemma exp_neg_le_inv_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 4 / x ^ 2 := by
  have h := Real.add_one_le_exp (x / 2)
  have hbase : 0 ≤ x / 2 + 1 := by linarith
  have hsq := pow_le_pow_left₀ hbase h 2
  have hexp_sq : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hexp_sq] at hsq
  have hquart : x ^ 2 / 4 ≤ (x / 2 + 1) ^ 2 := by
    have hxnn : 0 ≤ x := le_of_lt hx
    nlinarith [sq_nonneg x, hxnn]
  have hposq : 0 < x ^ 2 / 4 := by positivity
  have hle : x ^ 2 / 4 ≤ Real.exp x := le_trans hquart hsq
  have hinv : (Real.exp x)⁻¹ ≤ (x ^ 2 / 4)⁻¹ := inv_anti₀ hposq hle
  rw [Real.exp_neg]
  calc (Real.exp x)⁻¹ ≤ (x ^ 2 / 4)⁻¹ := hinv
    _ = 4 / x ^ 2 := by field_simp

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  rw [Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma iidAtomProbFp_small_n_bound {p n ℓ N0 : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hn : 2 ≤ n) (hnN0 : n ≤ N0)
    (A : Fin n → ZMod p) (hA : Function.Injective A)
    (V : Fin ℓ → ZMod p) (hV : Function.Injective V) (hV0 : ∀ j, V j ≠ 0) (x : ZMod p)
    (hℓpos : 0 < ℓ)
    (hp_large : 8 * Real.pi / c_2 (2 / 3) ≤ (p : ℝ))
    (hℓ_large : 4 * (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) ≤ (ℓ : ℝ)) :
    iidAtomProbFp A V x ≤
      (300 * Real.pi * commonC1 + 9 * (N0 : ℝ) ^ 3 / r2 ^ 4) *
          (n : ℝ) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) +
        (2 + 32 * (n : ℝ) / (r2 * Real.sqrt (ℓ : ℝ))) / (p : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓpos
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by
    have h2 : 2 ≤ p := hp.two_le
    exact_mod_cast h2
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓpos
  have hr2 := r2_pos
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let δ : ZMod p := A i0 - A i1
  have hδ : δ ≠ 0 := by
    intro h
    have hEq : A i0 = A i1 := sub_eq_zero.mp h
    have hij := hA hEq
    have : i0.val = i1.val := congrArg Fin.val hij
    simp [i0, i1] at this
  let A2 : Fin 2 → ZMod p := twoPointA (p := p) δ
  have hred := iidAtomProbFp_le_twoPointA_exp (p := p) (n := n) (ℓ := ℓ) hn A hA V x
  let α : ℝ := 2 / (n : ℝ) ^ 2
  let T : ℝ := r2 ^ 2 * (ℓ : ℝ) / 3
  have hα : 0 < α := by dsimp [α]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  -- bound on E_T
  have hET_le := small_n_ET_card_le (p := p) (ℓ := ℓ) hp2 hδ hℓpos V hV hV0 hp_large
  have hET_le' : ((Finset.univ.filter fun ξ : ZMod p => PhiFp A2 V ξ ≤ T).card : ℝ) ≤
      1 + (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) * ((p : ℝ) / (ℓ : ℝ)) := by
    simpa [A2, T] using hET_le
  have hγdiv : (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) / (ℓ : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hℓR]
    linarith [hℓ_large]
  have hET_lt : ((Finset.univ.filter fun ξ : ZMod p => PhiFp A2 V ξ ≤ T).card : ℕ) < p := by
    have hreal : ((Finset.univ.filter fun ξ : ZMod p => PhiFp A2 V ξ ≤ T).card : ℝ) < (p : ℝ) := by
      have hterm : (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) * ((p : ℝ) / (ℓ : ℝ)) ≤
          (1 / 4) * (p : ℝ) := by
        have heq : (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) * ((p : ℝ) / (ℓ : ℝ)) =
            ((9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) / (ℓ : ℝ)) * (p : ℝ) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hγdiv (le_of_lt hpR)
      linarith [hET_le', hterm, hpR, hp_ge2]
    exact_mod_cast hreal
  have hlevel : ∀ t : ℝ, 0 < t → t ≤ T →
      (((Finset.univ.filter fun ξ : ZMod p => PhiFp A2 V ξ ≤ t).card : ℕ) : ℝ) ≤
        1 + 2 * ((Finset.univ.filter fun ξ : ZMod p => PhiFp A2 V ξ ≤ T).card : ℝ) *
          Real.sqrt (t / T) := by
    intro t ht0 htT
    simpa [A2, T] using
      (level_set_bound (p := p) (n := 2) (ℓ := ℓ) A2 V (by norm_num : 2 ≤ 2) T t ht0 htT hET_lt)
  have hΦ0 : PhiFp A2 V 0 = 0 := by
    dsimp [PhiFp]
    apply Finset.sum_eq_zero
    intro j _
    rw [mul_zero, distFp_zero (by norm_num : 0 < 2)]
    norm_num
  have hΦnn : ∀ ξ : ZMod p, 0 ≤ PhiFp A2 V ξ := by
    intro ξ
    dsimp [PhiFp]
    apply Finset.sum_nonneg
    intro j _
    positivity
  have hexp := exp_sum_bound_of_level (p := p) (Φ := fun ξ : ZMod p => PhiFp A2 V ξ)
    hΦ0 hΦnn hT hα hlevel
  have hred' : iidAtomProbFp A V x ≤
      (1 / (p : ℝ)) * ∑ ξ : ZMod p, Real.exp (-α * PhiFp A2 V ξ) := by
    simpa [α, A2, i0, i1, δ] using hred
  -- sqrt lower bound
  have hsqrt_lower : r2 * Real.sqrt (ℓ : ℝ) / (2 * (n : ℝ)) ≤ Real.sqrt (α * T) := by
    have hrhs_pos : 0 ≤ r2 * Real.sqrt (ℓ : ℝ) / (2 * (n : ℝ)) := by positivity
    have hsq : (r2 * Real.sqrt (ℓ : ℝ) / (2 * (n : ℝ))) ^ 2 ≤ (Real.sqrt (α * T)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      dsimp [α, T]
      have hsqrt_sq : (Real.sqrt (ℓ : ℝ)) ^ 2 = (ℓ : ℝ) := Real.sq_sqrt (le_of_lt hℓR)
      have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnR
      have hℓne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓR
      field_simp [hnne, hℓne, ne_of_gt hr2]
      rw [hsqrt_sq]
      nlinarith [hℓR]
    have h := Real.sqrt_le_sqrt hsq
    have hleft : Real.sqrt ((r2 * Real.sqrt (ℓ : ℝ) / (2 * (n : ℝ))) ^ 2) =
        r2 * Real.sqrt (ℓ : ℝ) / (2 * (n : ℝ)) := Real.sqrt_sq hrhs_pos
    have hright : Real.sqrt ((Real.sqrt (α * T)) ^ 2) = Real.sqrt (α * T) :=
      Real.sqrt_sq (Real.sqrt_nonneg _)
    rw [hleft, hright] at h
    exact h
  have hsqrt_pos : 0 < Real.sqrt (α * T) := Real.sqrt_pos.mpr (mul_pos hα hT)
  have hγeq : (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) / r2 =
      9 * Real.pi * commonC1 := by
    unfold r2
    have hc := c2_pos'
    field_simp [ne_of_gt hc]
  -- bounds
  have hB := hET_le'
  have hsqrt_alphaT_pos : 0 < Real.sqrt (α * T) := hsqrt_pos
  -- bound the term 16 B / (p sqrt)
  have hBterm : 16 * ((Finset.univ.filter fun ξ : ZMod p => PhiFp A2 V ξ ≤ T).card : ℝ) /
        ((p : ℝ) * Real.sqrt (α * T)) ≤
      16 / ((p : ℝ) * Real.sqrt (α * T)) +
        16 * ((9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) / (ℓ : ℝ)) /
          Real.sqrt (α * T) := by
    let B : ℝ := ((Finset.univ.filter fun ξ : ZMod p => PhiFp A2 V ξ ≤ T).card : ℝ)
    have hden : 0 < (p : ℝ) * Real.sqrt (α * T) := by positivity
    have hdiv : B / ((p : ℝ) * Real.sqrt (α * T)) ≤
        1 / ((p : ℝ) * Real.sqrt (α * T)) +
          (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) / ((ℓ : ℝ) * Real.sqrt (α * T)) := by
      rw [div_le_iff₀ hden]
      have hright : (1 / ((p : ℝ) * Real.sqrt (α * T)) +
            (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) / ((ℓ : ℝ) * Real.sqrt (α * T))) *
            ((p : ℝ) * Real.sqrt (α * T)) =
          1 + (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) * ((p : ℝ) / (ℓ : ℝ)) := by
        field_simp [ne_of_gt hpR, ne_of_gt hℓR, ne_of_gt hsqrt_alphaT_pos]
      rw [hright]
      exact hB
    have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 16)
    have heq1 : 16 * (B / ((p : ℝ) * Real.sqrt (α * T))) =
        16 * B / ((p : ℝ) * Real.sqrt (α * T)) := by ring
    have heq2 : 16 * (1 / ((p : ℝ) * Real.sqrt (α * T)) +
          (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) / ((ℓ : ℝ) * Real.sqrt (α * T))) =
        16 / ((p : ℝ) * Real.sqrt (α * T)) +
          16 * ((9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) / (ℓ : ℝ)) /
            Real.sqrt (α * T) := by ring
    rw [heq1, heq2] at hmul
    exact hmul
  -- bound 16/(p sqrt)
  have hterm_p : 16 / ((p : ℝ) * Real.sqrt (α * T)) ≤
      32 * (n : ℝ) / ((p : ℝ) * (r2 * Real.sqrt (ℓ : ℝ))) := by
    have hrec : 1 / Real.sqrt (α * T) ≤ 2 * (n : ℝ) / (r2 * Real.sqrt (ℓ : ℝ)) := by
      rw [div_le_div_iff₀ hsqrt_pos (by positivity : (0 : ℝ) < r2 * Real.sqrt (ℓ : ℝ))]
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp hsqrt_lower
      nlinarith [hmul]
    have h1 : 16 / ((p : ℝ) * Real.sqrt (α * T)) =
        (16 / (p : ℝ)) * (1 / Real.sqrt (α * T)) := by ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hrec (by positivity : 0 ≤ 16 / (p : ℝ))
    have h3 : (16 / (p : ℝ)) * (2 * (n : ℝ) / (r2 * Real.sqrt (ℓ : ℝ))) =
        32 * (n : ℝ) / ((p : ℝ) * (r2 * Real.sqrt (ℓ : ℝ))) := by ring
    rw [h3] at h2
    exact h2
  -- bound main term
  have hmain_term : 16 * ((9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) / (ℓ : ℝ)) /
        Real.sqrt (α * T) ≤ 300 * Real.pi * commonC1 * (n : ℝ) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
    have hineq : (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) / Real.sqrt (α * T) ≤
        (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) *
          (2 * (n : ℝ) / (r2 * Real.sqrt (ℓ : ℝ))) := by
      have hrec : 1 / Real.sqrt (α * T) ≤ 2 * (n : ℝ) / (r2 * Real.sqrt (ℓ : ℝ)) := by
        rw [div_le_div_iff₀ hsqrt_pos (by positivity : (0 : ℝ) < r2 * Real.sqrt (ℓ : ℝ))]
        have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp hsqrt_lower
        nlinarith [hmul]
      calc (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) / Real.sqrt (α * T)
          = (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) * (1 / Real.sqrt (α * T)) := by ring
        _ ≤ (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) *
              (2 * (n : ℝ) / (r2 * Real.sqrt (ℓ : ℝ))) := by
            apply mul_le_mul_of_nonneg_left hrec
            apply div_nonneg
            · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                (le_of_lt Real.pi_pos)) (le_of_lt c2_pos')) (le_of_lt commonC1_pos)
            · norm_num
    have hcalc : 16 * ((9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) / (ℓ : ℝ)) /
          Real.sqrt (α * T) =
        (16 / (ℓ : ℝ)) * ((9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) / Real.sqrt (α * T)) := by
      field_simp [ne_of_gt hℓR]
    rw [hcalc]
    have h1 := mul_le_mul_of_nonneg_left hineq (by positivity : 0 ≤ 16 / (ℓ : ℝ))
    have hsqrtℓ_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓR
    have h1' : (16 / (ℓ : ℝ)) * ((9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) *
          (2 * (n : ℝ) / (r2 * Real.sqrt (ℓ : ℝ)))) =
        288 * Real.pi * commonC1 * (n : ℝ) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [rpow_three_halves_eq hℓR]
      have hc := c2_pos'
      field_simp [ne_of_gt hℓR, ne_of_gt hsqrtℓ_pos, ne_of_gt r2_pos]
      unfold r2
      field_simp [ne_of_gt hc]
      ring
    have h1'' : (16 / (ℓ : ℝ)) * ((9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) / Real.sqrt (α * T)) ≤
        288 * Real.pi * commonC1 * (n : ℝ) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [← h1']
      exact h1
    clear h1 h1'
    have h2 : 288 * Real.pi * commonC1 * (n : ℝ) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) ≤
        300 * Real.pi * commonC1 * (n : ℝ) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (ℓ : ℝ) ^ (3 / 2 : ℝ))
      have hpi := Real.pi_pos
      have hc1 := commonC1_pos
      have hcoef : 288 * Real.pi * commonC1 ≤ 300 * Real.pi * commonC1 := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hc1)
        apply mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hpi)
      exact mul_le_mul_of_nonneg_right hcoef (le_of_lt hnR)
    exact le_trans h1'' h2
  -- exponential bound
  have hexp_bound : Real.exp (-α * T) ≤
      9 * (N0 : ℝ) ^ 3 / r2 ^ 4 * (n : ℝ) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
    have hx : 0 < α * T := mul_pos hα hT
    have h1 : Real.exp (-α * T) ≤ 4 / (α * T) ^ 2 := by
      have h := exp_neg_le_inv_sq hx
      have harg : -(α * T) = -α * T := by ring
      rwa [harg] at h
    have hval : 4 / (α * T) ^ 2 = 9 * (n : ℝ) ^ 4 / (r2 ^ 4 * (ℓ : ℝ) ^ 2) := by
      dsimp [α, T]
      have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnR
      have hℓne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓR
      field_simp [hnne, hℓne, ne_of_gt hr2]
      ring
    rw [hval] at h1
    rw [rpow_three_halves_eq hℓR]
    have hsqrt_le : Real.sqrt (ℓ : ℝ) ≤ (ℓ : ℝ) := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · have hℓnn : 0 ≤ (ℓ : ℝ) := le_of_lt hℓR
        nlinarith [hℓ_ge1]
    have hnN : (n : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hnN0
    have hnpow3 : (n : ℝ) ^ 3 ≤ (N0 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt hnR) hnN 3
    have hnum_le : 9 * (n : ℝ) ^ 4 ≤ 9 * ((N0 : ℝ) ^ 3 * (n : ℝ)) := by
      have h4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 3 * (n : ℝ) := by ring
      rw [h4]
      nlinarith [hnpow3, hnR]
    have hden_pos : 0 < r2 ^ 4 * ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) := by positivity
    have hden_le : r2 ^ 4 * ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) ≤ r2 ^ 4 * (ℓ : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ r2 ^ 4)
      have hℓnn : 0 ≤ (ℓ : ℝ) := le_of_lt hℓR
      nlinarith [hℓnn, hsqrt_le]
    have hnum_nn : 0 ≤ 9 * (n : ℝ) ^ 4 := by positivity
    have h2 : 9 * (n : ℝ) ^ 4 / (r2 ^ 4 * (ℓ : ℝ) ^ 2)
        ≤ 9 * ((N0 : ℝ) ^ 3 * (n : ℝ)) / (r2 ^ 4 * ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ))) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have hposden : 0 ≤ r2 ^ 4 * ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) := le_of_lt hden_pos
      nlinarith [hnum_le, hden_pos, hden_le, hnum_nn]
    have h3 : 9 * ((N0 : ℝ) ^ 3 * (n : ℝ)) / (r2 ^ 4 * ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ))) =
        9 * (N0 : ℝ) ^ 3 / r2 ^ 4 * (n : ℝ) / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) := by
      field_simp [ne_of_gt hr2, ne_of_gt hℓR, ne_of_gt (Real.sqrt_pos.mpr hℓR)]
    calc Real.exp (-α * T) ≤ 9 * (n : ℝ) ^ 4 / (r2 ^ 4 * (ℓ : ℝ) ^ 2) := h1
      _ = 9 * (n : ℝ) ^ 4 / (r2 ^ 4 * (ℓ : ℝ) ^ 2) := rfl
      _ ≤ 9 * ((N0 : ℝ) ^ 3 * (n : ℝ)) / (r2 ^ 4 * ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ))) := h2
      _ = 9 * (N0 : ℝ) ^ 3 / r2 ^ 4 * (n : ℝ) / ((ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) := h3
  -- combine all
  have htot := le_trans hred' hexp
  have hcombine : Real.exp (-α * T) + 2 / (p : ℝ) +
        16 * ((Finset.univ.filter fun ξ : ZMod p => PhiFp A2 V ξ ≤ T).card : ℝ) /
          ((p : ℝ) * Real.sqrt (α * T)) ≤
      (300 * Real.pi * commonC1 + 9 * (N0 : ℝ) ^ 3 / r2 ^ 4) *
          (n : ℝ) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) +
        (2 + 32 * (n : ℝ) / (r2 * Real.sqrt (ℓ : ℝ))) / (p : ℝ) := by
    have hsum_all : Real.exp (-α * T) + 2 / (p : ℝ) +
          16 * ((Finset.univ.filter fun ξ : ZMod p => PhiFp A2 V ξ ≤ T).card : ℝ) /
            ((p : ℝ) * Real.sqrt (α * T)) ≤
        9 * (N0 : ℝ) ^ 3 / r2 ^ 4 * (n : ℝ) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) +
          2 / (p : ℝ) +
          (32 * (n : ℝ) / ((p : ℝ) * (r2 * Real.sqrt (ℓ : ℝ))) +
            300 * Real.pi * commonC1 * (n : ℝ) / ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
      linarith [hBterm, hterm_p, hmain_term, hexp_bound]
    have htarget : (300 * Real.pi * commonC1 + 9 * (N0 : ℝ) ^ 3 / r2 ^ 4) *
          (n : ℝ) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) +
        (2 + 32 * (n : ℝ) / (r2 * Real.sqrt (ℓ : ℝ))) / (p : ℝ) =
        9 * (N0 : ℝ) ^ 3 / r2 ^ 4 * (n : ℝ) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) +
          2 / (p : ℝ) +
          (32 * (n : ℝ) / ((p : ℝ) * (r2 * Real.sqrt (ℓ : ℝ))) +
            300 * Real.pi * commonC1 * (n : ℝ) / ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
      have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR
      field_simp [hpne]
      ring
    linarith [hsum_all, htarget]
  exact le_trans htot hcombine


private lemma iidAtomProbFp_le_one_over_n {p n ℓ : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ)
    (A : Fin n → ZMod p) (hA : Function.Injective A)
    (V : Fin ℓ → ZMod p) (hV0 : ∀ j, V j ≠ 0) (x : ZMod p) :
    iidAtomProbFp A V x ≤ 1 / (n : ℝ) := by
  classical
  let j0 : Fin ℓ := ⟨0, by omega⟩
  let U : Finset (Fin ℓ → Fin n) :=
    Finset.univ.filter fun f : Fin ℓ → Fin n => (∑ j : Fin ℓ, V j * A (f j)) = x
  let proj : (Fin ℓ → Fin n) → ({j : Fin ℓ // j ≠ j0} → Fin n) :=
    fun f j => f j.1
  have hinj : Set.InjOn proj (U : Set (Fin ℓ → Fin n)) := by
    intro f1 hf1 f2 hf2 hproj
    have hsum1 : (∑ j : Fin ℓ, V j * A (f1 j)) = x := by
      simpa [U] using (Finset.mem_filter.mp hf1).2
    have hsum2 : (∑ j : Fin ℓ, V j * A (f2 j)) = x := by
      simpa [U] using (Finset.mem_filter.mp hf2).2
    have hsum_eq : (∑ j : Fin ℓ, V j * A (f1 j)) =
        ∑ j : Fin ℓ, V j * A (f2 j) := by rw [hsum1, hsum2]
    have hrest : ∀ j : Fin ℓ, j ≠ j0 → f1 j = f2 j := by
      intro j hj
      have h := congrFun hproj ⟨j, hj⟩
      simpa [proj] using h
    have hsplit1 : (∑ j : Fin ℓ, V j * A (f1 j)) =
        V j0 * A (f1 j0) +
          ∑ j ∈ (Finset.univ : Finset (Fin ℓ)).erase j0, V j * A (f1 j) := by
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin ℓ))
        (fun j : Fin ℓ => V j * A (f1 j)) (Finset.mem_univ j0)]
    have hsplit2 : (∑ j : Fin ℓ, V j * A (f2 j)) =
        V j0 * A (f2 j0) +
          ∑ j ∈ (Finset.univ : Finset (Fin ℓ)).erase j0, V j * A (f2 j) := by
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin ℓ))
        (fun j : Fin ℓ => V j * A (f2 j)) (Finset.mem_univ j0)]
    have hrest_sum :
        (∑ j ∈ (Finset.univ : Finset (Fin ℓ)).erase j0, V j * A (f1 j)) =
          ∑ j ∈ (Finset.univ : Finset (Fin ℓ)).erase j0, V j * A (f2 j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjne : j ≠ j0 := (Finset.mem_erase.mp hj).1
      rw [hrest j hjne]
    rw [hsplit1, hsplit2, hrest_sum] at hsum_eq
    have hterm : V j0 * A (f1 j0) = V j0 * A (f2 j0) := add_right_cancel hsum_eq
    have hAeq : A (f1 j0) = A (f2 j0) := mul_left_cancel₀ (hV0 j0) hterm
    have hf0 : f1 j0 = f2 j0 := hA hAeq
    funext j
    by_cases hj : j = j0
    · subst hj; exact hf0
    · exact hrest j hj
  have hcard_le : U.card ≤ Fintype.card ({j : Fin ℓ // j ≠ j0} → Fin n) := by
    have hmaps : Set.MapsTo proj (U : Set (Fin ℓ → Fin n))
        ↑(Finset.univ : Finset ({j : Fin ℓ // j ≠ j0} → Fin n)) := by
      intro f _; simp
    have h := Finset.card_le_card_of_injOn proj hmaps hinj
    simpa using h
  have hsubcard : Fintype.card {j : Fin ℓ // j ≠ j0} = ℓ - 1 := by
    rw [Fintype.card_subtype_compl (p := fun j : Fin ℓ => j = j0)]
    simp
  have hcard_space : Fintype.card ({j : Fin ℓ // j ≠ j0} → Fin n) = n ^ (ℓ - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, hsubcard]
  have hU_le_nat : U.card ≤ n ^ (ℓ - 1) := by
    rw [← hcard_space]
    exact hcard_le
  unfold iidAtomProbFp
  change (U.card : ℝ) / (n : ℝ) ^ ℓ ≤ 1 / (n : ℝ)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hU_leR : (U.card : ℝ) ≤ (n : ℝ) ^ (ℓ - 1) := by exact_mod_cast hU_le_nat
  have hpown : (n : ℝ) ^ ℓ = (n : ℝ) ^ (ℓ - 1) * (n : ℝ) := by
    have hℓ' : ℓ = (ℓ - 1) + 1 := by omega
    conv_lhs => rw [hℓ']
    rw [pow_succ]
  calc (U.card : ℝ) / (n : ℝ) ^ ℓ
      ≤ (n : ℝ) ^ (ℓ - 1) / (n : ℝ) ^ ℓ :=
        div_le_div_of_nonneg_right hU_leR (by positivity)
    _ = 1 / (n : ℝ) := by
        rw [hpown]
        field_simp [ne_of_gt hnR]


private lemma rpow_three_halves_eq_one_le {x : ℝ} (hx : 1 ≤ x) :
    (1 : ℝ) ≤ x ^ (3 / 2 : ℝ) := by
  have hxpos : 0 < x := by linarith
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hxpos, Real.rpow_one]
  have hsqrt : 1 ≤ x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h := Real.sqrt_le_sqrt hx
    rwa [Real.sqrt_one] at h
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ x * x ^ (1 / 2 : ℝ) := mul_le_mul hx hsqrt (by norm_num) (by linarith)

private lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · have hx0 : 0 ≤ x := by linarith
    nlinarith

theorem theorem_zero_log_conjectureA1_fp :
    ∃ C_abs : ℝ, 0 < C_abs ∧
      ∀ (n ℓ : ℕ), 2 ≤ n → 1 ≤ ℓ →
        ∃ (C_err : ℝ) (P_min : ℕ), 0 < C_err ∧
          ∀ (p : ℕ) [Fact p.Prime], P_min ≤ p → p ≠ 2 →
            ∀ (A : Fin n → ZMod p), Function.Injective A →
            ∀ (V : Fin ℓ → ZMod p), Function.Injective V → (∀ j, V j ≠ 0) →
            ∀ (x : ZMod p),
              iidAtomProbFp A V x ≤
                C_abs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) + C_err / (p : ℝ) := by
  classical
  obtain ⟨N0, L0, Ωabs, hN0, hL0, hΩpos, hscale⟩ := common_good_scale_fp
  let N0' : ℕ := max N0 (Nat.ceil (16 * Ωabs))
  have hN0'_ge : 3 ≤ N0' := le_trans hN0 (le_max_left _ _)
  have hN0'_big : Nat.ceil (16 * Ωabs) ≤ N0' := le_max_right _ _
  let γ : ℝ := 9 * Real.pi * c_2 (2 / 3) * commonC1 / 8
  let Lbig : ℕ := max L0 (Nat.ceil (4 * γ))
  let Cmain : ℝ := (1 + 4 * Real.sqrt 3) * Ωabs + 3
  let Csmall : ℝ := 300 * Real.pi * commonC1 + 9 * (N0' : ℝ) ^ 3 / r2 ^ 4
  let Cabs : ℝ := max (max ((Lbig : ℝ) ^ 2) Cmain) (max (Csmall * (N0' : ℝ) ^ 2) 1)
  have hCmain_pos : 0 < Cmain := by
    dsimp [Cmain]
    have hsqrt3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hcoef : 0 < 1 + 4 * Real.sqrt 3 := by linarith
    have hmul : 0 < (1 + 4 * Real.sqrt 3) * Ωabs := mul_pos hcoef hΩpos
    linarith
  have hCabs_pos : 0 < Cabs := by
    have hle : Cmain ≤ Cabs :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  refine ⟨Cabs, hCabs_pos, ?_⟩
  intro n ℓ hn hℓ1
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hℓpos : 0 < ℓ := by omega
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓpos
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hCabs_ge_Lbig : ((Lbig : ℝ) ^ 2) ≤ Cabs :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hCabs_ge_Cmain : Cmain ≤ Cabs :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hCabs_ge_small : Csmall * (N0' : ℝ) ^ 2 ≤ Cabs :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  by_cases hℓsmall : ℓ < Lbig
  · refine ⟨1, 0, by norm_num, ?_⟩
    intro p hpinst hp0 hp2 A hA V hV hV0 x
    have hbase := iidAtomProbFp_le_one_over_n (p := p) hn hℓ1 A hA V hV0 x
    have hLbig_ge1 : (1 : ℝ) ≤ (Lbig : ℝ) := by
      have h10 : (10 ^ 6 : ℕ) ≤ Lbig := le_trans hL0 (le_max_left _ _)
      exact_mod_cast (le_trans (by norm_num : 1 ≤ 10 ^ 6) h10)
    have hℓL : (ℓ : ℝ) < (Lbig : ℝ) := by exact_mod_cast hℓsmall
    have hℓpow_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ (3 / 2 : ℝ) :=
      rpow_three_halves_eq_one_le hℓ_ge1
    have hpow_le_L : (ℓ : ℝ) ^ (3 / 2 : ℝ) ≤ ((Lbig : ℝ) ^ 2) := by
      have hmono : (ℓ : ℝ) ^ (3 / 2 : ℝ) ≤ (Lbig : ℝ) ^ (3 / 2 : ℝ) := by
        apply Real.rpow_le_rpow (le_of_lt hℓR) (le_of_lt hℓL) (by norm_num)
      have hLB : (Lbig : ℝ) ^ (3 / 2 : ℝ) ≤ (Lbig : ℝ) ^ 2 := by
        rw [rpow_three_halves_eq (by linarith [hLbig_ge1])]
        have hsq : Real.sqrt (Lbig : ℝ) ≤ (Lbig : ℝ) := sqrt_le_self_of_one_le hLbig_ge1
        have hLB0 : 0 ≤ (Lbig : ℝ) := by linarith
        simpa [sq] using mul_le_mul_of_nonneg_left hsq hLB0
      linarith
    have hpow_le_C : (ℓ : ℝ) ^ (3 / 2 : ℝ) ≤ Cabs := le_trans hpow_le_L hCabs_ge_Lbig
    have hfrac : (1 : ℝ) / (n : ℝ) ≤ Cabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
      rw [div_le_div_iff₀ hnR (by positivity : (0 : ℝ) < (n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ)))]
      have : (1 : ℝ) * ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) ≤ Cabs * (n : ℝ) := by
        rw [one_mul, mul_comm Cabs (n : ℝ)]
        exact mul_le_mul_of_nonneg_left hpow_le_C (le_of_lt hnR)
      linarith
    have hnonneg_err : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith [hbase, hfrac, hnonneg_err]
  · have hℓLbig : Lbig ≤ ℓ := le_of_not_gt hℓsmall
    have hℓL0 : L0 ≤ ℓ := le_trans (le_max_left _ _) hℓLbig
    have hℓ_large : 4 * γ ≤ (ℓ : ℝ) := by
      have hceil_le : Nat.ceil (4 * γ) ≤ Lbig := le_max_right _ _
      have hreal : (Nat.ceil (4 * γ) : ℝ) ≤ (ℓ : ℝ) := by
        exact_mod_cast (le_trans hceil_le hℓLbig)
      have hleceil : 4 * γ ≤ (Nat.ceil (4 * γ) : ℝ) := Nat.le_ceil _
      linarith
    by_cases hnN0 : n ≤ N0'
    · refine ⟨2 + 32 * (n : ℝ) / (r2 * Real.sqrt (ℓ : ℝ)),
        Nat.ceil (8 * Real.pi / c_2 (2 / 3)), ?_, ?_⟩
      · have hsqrtℓ_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓR
        have hdenpos : 0 < r2 * Real.sqrt (ℓ : ℝ) := mul_pos r2_pos hsqrtℓ_pos
        have hterm_pos : 0 < 32 * (n : ℝ) / (r2 * Real.sqrt (ℓ : ℝ)) := by
          apply div_pos (mul_pos (by norm_num) hnR) hdenpos
        linarith
      · intro p hpinst hp0 hp2 A hA V hV hV0 x
        have hPsmall_ge : 8 * Real.pi / c_2 (2 / 3) ≤ (p : ℝ) := by
          have hpge : Nat.ceil (8 * Real.pi / c_2 (2 / 3)) ≤ p := hp0
          have hleceil : 8 * Real.pi / c_2 (2 / 3) ≤
              (Nat.ceil (8 * Real.pi / c_2 (2 / 3)) : ℝ) := Nat.le_ceil _
          have hcast : (Nat.ceil (8 * Real.pi / c_2 (2 / 3)) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpge
          linarith
        have hℓ_large' : 4 * (9 * Real.pi * c_2 (2 / 3) * commonC1 / 8) ≤ (ℓ : ℝ) := by
          simpa [γ] using hℓ_large
        have hsmall := iidAtomProbFp_small_n_bound (p := p) (n := n) (ℓ := ℓ) (N0 := N0')
          hp2 hn hnN0 A hA V hV hV0 x hℓpos hPsmall_ge hℓ_large'
        have hN0'R : (0 : ℝ) < (N0' : ℝ) := by
          exact_mod_cast (show 0 < N0' by omega)
        have hCsmall_nonneg : 0 ≤ Csmall := by
          dsimp [Csmall]
          apply add_nonneg
          · exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt Real.pi_pos))
              (le_of_lt commonC1_pos)
          · apply div_nonneg
            · exact mul_nonneg (by norm_num) (le_of_lt (pow_pos hN0'R 3))
            · exact le_of_lt (pow_pos r2_pos 4)
        have hn_leN0 : (n : ℝ) ≤ (N0' : ℝ) := by exact_mod_cast hnN0
        have hn2_le : (n : ℝ) ^ 2 ≤ (N0' : ℝ) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hnR) hn_leN0 2
        have hnum_le : Csmall * (n : ℝ) ≤ Cabs / (n : ℝ) := by
          rw [le_div_iff₀ hnR]
          have hCs_le : Csmall * (n : ℝ) ^ 2 ≤ Cabs := by
            have h := mul_le_mul_of_nonneg_left hn2_le hCsmall_nonneg
            exact le_trans h hCabs_ge_small
          nlinarith [hCs_le]
        have hℓpow_pos : 0 < (ℓ : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hℓR _
        have hmain_le : Csmall * (n : ℝ) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) ≤
            Cabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
          have h1 := div_le_div_of_nonneg_right hnum_le (le_of_lt hℓpow_pos)
          calc Csmall * (n : ℝ) / ((ℓ : ℝ) ^ (3 / 2 : ℝ))
              ≤ (Cabs / (n : ℝ)) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := h1
            _ = Cabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
                field_simp [ne_of_gt hnR]
        linarith [hsmall, hmain_le]
    · have hN0lt : N0' < n := lt_of_not_ge hnN0
      refine ⟨2 + 8 * Real.sqrt 6, commonPmin n ℓ, ?_, ?_⟩
      · have hsqrt6 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
        linarith
      · intro p hpinst hpmin hp2 A hA V hV hV0 x
        have hscale' : ∀ (n' : ℕ), N0' < n' → ∀ (ℓ' : ℕ), L0 ≤ ℓ' →
            ∀ (p' : ℕ) [Fact p'.Prime], p' ≠ 2 → commonPmin n' ℓ' ≤ p' →
              ∀ (A' : Fin n' → ZMod p'), Function.Injective A' →
                ∃ r_star : ℝ,
                  1 / (2 * Real.sqrt 2 * Real.log (ℓ' : ℝ)) < r_star ∧
                  r_star ≤ 1 / (2 * Real.sqrt 2) ∧
                  ∀ V' : Finset (ZMod p'), (0 : ZMod p') ∉ V' → V'.card = ℓ' →
                    (((hitSetFp V' (2 / 3) (ballFp A' r_star)).erase 0).card : ℝ) / (p' : ℝ) ≤
                      Ωabs * r_star / ((n' : ℝ) * (ℓ' : ℝ)) := by
          intro n' hn' ℓ' hℓ' p' hp' hp2' hpmin' A' hA'
          exact hscale n' (by omega) ℓ' hℓ' p' hp2' hpmin' A' hA'
        have hmain := iidAtomProbFp_le_main N0' L0 Ωabs hN0'_ge hL0 hΩpos hN0'_big hscale'
          hN0lt hℓL0 hp2 hpmin A hA V hV hV0 x
        have hCmain_le : Cmain / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) ≤
            Cabs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
          apply div_le_div_of_nonneg_right hCabs_ge_Cmain (by positivity)
        have hmain' : iidAtomProbFp A V x ≤
            Cmain / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) + (2 + 8 * Real.sqrt 6) / (p : ℝ) := by
          simpa [Cmain] using hmain
        exact le_trans hmain' (by linarith [hCmain_le])


theorem theorem_zero_log_conjectureA1_real :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n ℓ : ℕ), 2 ≤ n → 1 ≤ ℓ →
        ∀ (a : Fin n → ℝ), Function.Injective a →
        ∀ (v : Fin ℓ → ℝ), Function.Injective v → (∀ j, v j ≠ 0) →
        ∀ (x : ℝ),
          iidAtomProb a v x ≤ C / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
  classical
  obtain ⟨C_abs, hCabs_pos, hfp⟩ := theorem_zero_log_conjectureA1_fp
  refine ⟨C_abs, hCabs_pos, ?_⟩
  intro n ℓ hn hℓ a ha v hv hv0 x
  have hnpos : 0 < n := by omega
  have hℓpos : 0 < ℓ := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓpos
  let S : Finset ℝ := (Finset.univ.image a) ∪ (Finset.univ.image v)
  have ha_mem : ∀ i : Fin n, a i ∈ Subring.closure (S : Set ℝ) := by
    intro i
    apply Subring.subset_closure
    simp [S]
  have hv_mem : ∀ j : Fin ℓ, v j ∈ Subring.closure (S : Set ℝ) := by
    intro j
    apply Subring.subset_closure
    simp [S]
  have hsum_mem : ∀ f : Fin ℓ → Fin n,
      (∑ j : Fin ℓ, v j * a (f j)) ∈ Subring.closure (S : Set ℝ) := by
    intro f
    apply Subring.sum_mem
    intro j _
    exact Subring.mul_mem _ (hv_mem j) (ha_mem (f j))
  by_cases hx : x ∈ Subring.closure (S : Set ℝ)
  · obtain ⟨C_err, P_min, hCerr_pos, hfp_bound⟩ := hfp n ℓ hn hℓ
    let Δ : Finset ℝ :=
      (((Finset.univ.filter fun pair : Fin n × Fin n => pair.1 ≠ pair.2).image
          fun pair => a pair.1 - a pair.2) ∪
        (Finset.univ.image v)) ∪
        ((Finset.univ.filter fun pair : Fin ℓ × Fin ℓ => pair.1 ≠ pair.2).image
          fun pair => v pair.1 - v pair.2)
    have hΔ_sub : ∀ δ ∈ Δ, δ ∈ Subring.closure (S : Set ℝ) := by
      intro δ hδ
      simp only [Δ, Finset.mem_union] at hδ
      rcases hδ with (hA | hV) | hV2
      · rcases Finset.mem_image.mp hA with ⟨⟨i, j⟩, _, hδeq⟩
        rw [← hδeq]
        exact Subring.sub_mem _ (ha_mem i) (ha_mem j)
      · rcases Finset.mem_image.mp hV with ⟨j, _, hδeq⟩
        rw [← hδeq]
        exact hv_mem j
      · rcases Finset.mem_image.mp hV2 with ⟨⟨i, j⟩, _, hδeq⟩
        rw [← hδeq]
        exact Subring.sub_mem _ (hv_mem i) (hv_mem j)
    have hΔ_ne : ∀ δ ∈ Δ, δ ≠ 0 := by
      intro δ hδ
      simp only [Δ, Finset.mem_union] at hδ
      rcases hδ with (hA | hV) | hV2
      · rcases Finset.mem_image.mp hA with ⟨⟨i, j⟩, hp, hδeq⟩
        rw [← hδeq]
        have hij : i ≠ j := (Finset.mem_filter.mp hp).2
        intro hzero
        exact hij (ha (sub_eq_zero.mp hzero))
      · rcases Finset.mem_image.mp hV with ⟨j, _, hδeq⟩
        rw [← hδeq]
        exact hv0 j
      · rcases Finset.mem_image.mp hV2 with ⟨⟨i, j⟩, hp, hδeq⟩
        rw [← hδeq]
        have hij : i ≠ j := (Finset.mem_filter.mp hp).2
        intro hzero
        exact hij (hv (sub_eq_zero.mp hzero))
    refine le_of_forall_pos_le_add ?_
    intro ε hεpos
    let P₀ : ℕ := max P_min (max 1 (Nat.ceil (C_err / ε)))
    have hP0_ge_pmin : P_min ≤ P₀ := le_max_left _ _
    have hP0_ge_one : 1 ≤ P₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hP0_ge_ceil : Nat.ceil (C_err / ε) ≤ P₀ :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    obtain ⟨p, hp, hpge, hp2, φ, hφ⟩ :=
      exists_splitting_prime_ringHom S Δ hΔ_sub hΔ_ne P₀
    have hpP0 : P₀ ≤ p := hpge
    have hpPmin : P_min ≤ p := le_trans hP0_ge_pmin hpP0
    let φa : Fin n → ZMod p := fun i => φ ⟨a i, ha_mem i⟩
    let φv : Fin ℓ → ZMod p := fun j => φ ⟨v j, hv_mem j⟩
    let φx : ZMod p := φ ⟨x, hx⟩
    have hφa_inj : Function.Injective φa := by
      intro i j hij
      by_contra hne
      have hmemΔ : a i - a j ∈ Δ := by
        simp only [Δ, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inl ⟨(i, j), hne, rfl⟩)
      have hneδ : a i - a j ≠ 0 := sub_ne_zero.mpr (fun h => hne (ha h))
      have hval := hφ (a i - a j) hmemΔ
      apply hval
      have hxy : (⟨a i, ha_mem i⟩ : Subring.closure (S : Set ℝ)) - ⟨a j, ha_mem j⟩ =
          ⟨a i - a j, hΔ_sub (a i - a j) hmemΔ⟩ := by
        ext
        rfl
      rw [← hxy, map_sub]
      change φa i - φa j = 0
      rw [hij, sub_self]
    have hφv_inj : Function.Injective φv := by
      intro i j hij
      by_contra hne
      have hmemΔ : v i - v j ∈ Δ := by
        simp only [Δ, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨(i, j), hne, rfl⟩
      have hneδ : v i - v j ≠ 0 := sub_ne_zero.mpr (fun h => hne (hv h))
      have hval := hφ (v i - v j) hmemΔ
      apply hval
      have hxy : (⟨v i, hv_mem i⟩ : Subring.closure (S : Set ℝ)) - ⟨v j, hv_mem j⟩ =
          ⟨v i - v j, hΔ_sub (v i - v j) hmemΔ⟩ := by
        ext
        rfl
      rw [← hxy, map_sub]
      change φv i - φv j = 0
      rw [hij, sub_self]
    have hφv_ne : ∀ j, φv j ≠ 0 := by
      intro j hzero
      have hmemΔ : v j ∈ Δ := by
        simp only [Δ, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨j, rfl⟩)
      have hval := hφ (v j) hmemΔ
      exact hval hzero
    have hprob_le : iidAtomProb a v x ≤ iidAtomProbFp φa φv φx := by
      unfold iidAtomProb iidAtomProbFp
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Nat.cast_le.mpr
      apply Finset.card_le_card_of_injOn (fun f : Fin ℓ → Fin n => f)
      · intro f hf
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        have harg : (⟨∑ j : Fin ℓ, v j * a (f j), hsum_mem f⟩ :
              Subring.closure (S : Set ℝ)) =
            ∑ j : Fin ℓ,
              (⟨v j * a (f j), Subring.mul_mem _ (hv_mem j) (ha_mem (f j))⟩ :
                Subring.closure (S : Set ℝ)) := by
          ext
          simp
        have hsum_map : (∑ j : Fin ℓ, φv j * φa (f j)) =
            φ ⟨∑ j : Fin ℓ, v j * a (f j), hsum_mem f⟩ := by
          symm
          rw [harg, map_sum]
          apply Finset.sum_congr rfl
          intro j _
          have hmul : (⟨v j * a (f j), Subring.mul_mem _ (hv_mem j) (ha_mem (f j))⟩ :
              Subring.closure (S : Set ℝ)) =
              (⟨v j, hv_mem j⟩ : Subring.closure (S : Set ℝ)) *
              (⟨a (f j), ha_mem (f j)⟩ : Subring.closure (S : Set ℝ)) := by
            ext
            rfl
          rw [hmul, map_mul]
        rw [hsum_map]
        apply congrArg φ
        exact Subtype.ext hf
      · intro f1 _ f2 _ h
        exact h
    haveI : Fact p.Prime := ⟨hp⟩
    have hmod_bound := hfp_bound p hpPmin hp2 φa hφa_inj φv hφv_inj hφv_ne φx
    have hmod' : iidAtomProbFp φa φv φx ≤
        C_abs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) + C_err / (p : ℝ) := hmod_bound
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hCerr_div_le : C_err / (p : ℝ) ≤ ε := by
      have hceil_real : C_err / ε ≤ (Nat.ceil (C_err / ε) : ℝ) := Nat.le_ceil _
      have hP0_real : (Nat.ceil (C_err / ε) : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hP0_ge_ceil
      have hp0_le : (P₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP0
      have hdiv_le : C_err / ε ≤ (p : ℝ) := le_trans (le_trans hceil_real hP0_real) hp0_le
      have h1 : C_err ≤ (p : ℝ) * ε := (div_le_iff₀ hεpos).mp hdiv_le
      rw [mul_comm (p : ℝ) ε] at h1
      rw [div_le_iff₀ hp_pos]
      linarith
    linarith [hprob_le, hmod', hCerr_div_le]
  · have hzero : iidAtomProb a v x = 0 := by
      unfold iidAtomProb
      have hempty : (Finset.univ.filter fun f : Fin ℓ → Fin n =>
          (∑ j : Fin ℓ, v j * a (f j)) = x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro f _ hfx
        have hmem := hsum_mem f
        rw [hfx] at hmem
        exact hx hmem
      rw [hempty]
      simp
    rw [hzero]
    have hden_pos : 0 < (n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ)) :=
      mul_pos hnR (Real.rpow_pos_of_pos hℓR _)
    have hCpos : 0 < C_abs / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) :=
      div_pos hCabs_pos hden_pos
    exact le_of_lt hCpos

private lemma sum_fin_indicator_sq_zero {n L : ℕ} (hL : L ≤ n) :
    (∑ i : Fin n, if i.val < L then ((i.val : ℝ) ^ 2) else 0) =
      ∑ i ∈ Finset.range (L - 1), (((i + 1 : ℕ) : ℝ) ^ 2) := by
  classical
  have hfilt : (∑ i : Fin n, if i.val < L then ((i.val : ℝ) ^ 2) else 0) =
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < L),
        ((i.val : ℝ) ^ 2) := by
    symm
    rw [Finset.sum_filter]
  rw [hfilt]
  let emb : Fin L → Fin n := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hL⟩
  have hbij : (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < L),
        ((i.val : ℝ) ^ 2)) =
      ∑ j : Fin L, ((j.val : ℝ) ^ 2) := by
    symm
    apply Finset.sum_bij (fun j _ => emb j)
    · intro j _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [emb, j.isLt]⟩
    · intro j1 _ j2 _ h
      have hv : (emb j1).val = (emb j2).val := congrArg Fin.val h
      apply Fin.ext
      simpa [emb] using hv
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨⟨i.val, hi.2⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      rfl
    · intro j _
      rfl
  rw [hbij]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℝ) ^ 2) L]
  cases L with
  | zero => simp
  | succ m =>
      rw [Nat.succ_sub_one, Finset.sum_range_succ']
      simp

private lemma multisetM_eq_sum_layer_sq {n : ℕ} (w : Fin n → ℝ) :
    multisetM w = ∑ r ∈ Finset.range n,
      ∑ i ∈ Finset.range (layerSize w (r + 1) - 1), (((i + 1 : ℕ) : ℝ) ^ 2) := by
  classical
  unfold multisetM
  have hterm : ∀ i : Fin (sortedMult w).length,
      (((sortedMult w).get i : ℕ) : ℝ) =
        ∑ r ∈ Finset.range n,
          (if r + 1 ≤ (sortedMult w).get i then (1 : ℝ) else 0) := by
    intro i
    have hle : (sortedMult w).get i ≤ n := sortedMult_get_le_card w i
    exact nat_cast_eq_sum_range_ite hle
  have hstep : (∑ i : Fin (sortedMult w).length,
      ((i.val : ℕ) : ℝ) ^ 2 * ((sortedMult w).get i : ℝ)) =
      ∑ i : Fin (sortedMult w).length,
        ∑ r ∈ Finset.range n,
          ((i.val : ℕ) : ℝ) ^ 2 *
            (if r + 1 ≤ (sortedMult w).get i then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hterm i, Finset.mul_sum]
  rw [hstep]
  have hswap : (∑ i : Fin (sortedMult w).length,
        ∑ r ∈ Finset.range n,
          ((i.val : ℕ) : ℝ) ^ 2 *
            (if r + 1 ≤ (sortedMult w).get i then (1 : ℝ) else 0)) =
      ∑ r ∈ Finset.range n,
        ∑ i : Fin (sortedMult w).length,
          (if r + 1 ≤ (sortedMult w).get i then
            ((i.val : ℕ) : ℝ) ^ 2 else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [hswap]
  apply Finset.sum_congr rfl
  intro r hr
  have hr1 : 1 ≤ r + 1 := by omega
  have hrew : (∑ i : Fin (sortedMult w).length,
      (if r + 1 ≤ (sortedMult w).get i then ((i.val : ℕ) : ℝ) ^ 2 else 0)) =
      ∑ i : Fin (sortedMult w).length,
        if i.val < layerSize w (r + 1) then ((i.val : ℕ) : ℝ) ^ 2 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    have hiff := layerSize_eq_iff w hr1 i
    exact if_congr hiff rfl rfl
  rw [hrew]
  exact sum_fin_indicator_sq_zero (layerSize_le_length w (r + 1))

private lemma activeM_eq_sum_layer_sq {k : ℕ} (b : Fin k → ℝ) :
    activeM b = ∑ r ∈ Finset.range k,
      ∑ i ∈ Finset.range (layerSize b (r + 1)), (((i + 1 : ℕ) : ℝ) ^ 2) := by
  classical
  unfold activeM
  have hterm : ∀ i : Fin (sortedMult b).length,
      (((sortedMult b).get i : ℕ) : ℝ) =
        ∑ r ∈ Finset.range k,
          (if r + 1 ≤ (sortedMult b).get i then (1 : ℝ) else 0) := by
    intro i
    have hle : (sortedMult b).get i ≤ k := sortedMult_get_le_card b i
    exact nat_cast_eq_sum_range_ite hle
  have hstep : (∑ i : Fin (sortedMult b).length,
      ((i.val + 1 : ℕ) : ℝ) ^ 2 * ((sortedMult b).get i : ℝ)) =
      ∑ i : Fin (sortedMult b).length,
        ∑ r ∈ Finset.range k,
          ((i.val + 1 : ℕ) : ℝ) ^ 2 *
            (if r + 1 ≤ (sortedMult b).get i then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hterm i, Finset.mul_sum]
  rw [hstep]
  have hswap : (∑ i : Fin (sortedMult b).length,
        ∑ r ∈ Finset.range k,
          ((i.val + 1 : ℕ) : ℝ) ^ 2 *
            (if r + 1 ≤ (sortedMult b).get i then (1 : ℝ) else 0)) =
      ∑ r ∈ Finset.range k,
        ∑ i : Fin (sortedMult b).length,
          (if r + 1 ≤ (sortedMult b).get i then
            ((i.val + 1 : ℕ) : ℝ) ^ 2 else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [hswap]
  apply Finset.sum_congr rfl
  intro r hr
  have hr1 : 1 ≤ r + 1 := by omega
  have hrew : (∑ i : Fin (sortedMult b).length,
      (if r + 1 ≤ (sortedMult b).get i then
        ((i.val + 1 : ℕ) : ℝ) ^ 2 else 0)) =
      ∑ i : Fin (sortedMult b).length,
        if i.val < layerSize b (r + 1) then
          ((i.val + 1 : ℕ) : ℝ) ^ 2 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    have hiff := layerSize_eq_iff b hr1 i
    exact if_congr hiff rfl rfl
  rw [hrew]
  exact (sum_fin_indicator_sq (layerSize_le_length b (r + 1))).trans (sum_range_sq_succ (layerSize b (r + 1))).symm

private lemma exists_sparse_tuple_data {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) :
    ∃ (c0 : ℝ) (eFin : Fin (n - maxMult w) → Fin n)
      (b : Fin (n - maxMult w) → ℝ),
      (Finset.univ.filter fun j : Fin n => w j = c0).card = maxMult w ∧
      Function.Injective eFin ∧
      (∀ r, w (eFin r) ≠ c0) ∧
      (∀ r, b r = w (eFin r) - c0) ∧
      (∀ r, b r ≠ 0) ∧
      activeM b = multisetM w := by
  classical
  let m := maxMult w
  let k := n - m
  have hm_pos : 1 ≤ m := maxMult_pos hn w
  have hm_le : m ≤ n := maxMult_le w
  obtain ⟨c0, hc0⟩ := exists_fiber_card_eq_maxMult hn w
  let Z : Finset (Fin n) := Finset.univ.filter fun i => w i = c0
  have hZcard : Z.card = m := by simpa [Z, m] using hc0
  let U : Finset (Fin n) := Finset.univ \ Z
  have hUcard : U.card = k := by
    dsimp only [U, k]
    rw [Finset.card_sdiff]
    simp [hZcard]
  have hcard_subtype : Fintype.card {i : Fin n // i ∈ U} = k := by
    rw [Fintype.card_coe, hUcard]
  let eEquiv : {i : Fin n // i ∈ U} ≃ Fin k :=
    Fintype.equivFinOfCardEq hcard_subtype
  let eFin : Fin k → Fin n := fun r => (eEquiv.symm r).1
  have heFin : Function.Injective eFin := by
    intro r1 r2 h
    exact eEquiv.symm.injective (Subtype.ext h)
  let b : Fin k → ℝ := fun r => w (eFin r) - c0
  have hb : ∀ r, b r ≠ 0 := by
    intro r hzero
    dsimp only [b] at hzero
    have hw : w (eFin r) = c0 := by linarith
    have hmemZ : eFin r ∈ Z := by simp [Z, hw]
    have hmemU : eFin r ∈ U := (eEquiv.symm r).2
    simp only [U, Finset.mem_sdiff] at hmemU
    exact hmemU.2 hmemZ
  have hmult_b : ∀ v : ℝ, v ≠ 0 → multOf b v = multOf w (v + c0) := by
    intro v hv
    have h1 : multOf b v = Fintype.card {r : Fin k // b r = v} := by
      unfold multOf
      exact FinDist.card_filter_eq_subtype (p := fun r : Fin k => b r = v)
    have h2 : multOf w (v + c0) = Fintype.card {j : Fin n // w j = v + c0} := by
      unfold multOf
      exact FinDist.card_filter_eq_subtype (p := fun j : Fin n => w j = v + c0)
    rw [h1, h2]
    let T : {r : Fin k // b r = v} → {j : Fin n // w j = v + c0} :=
      fun r => ⟨eFin r.1, by
        have h := r.2
        dsimp [b] at h
        linarith⟩
    have hT_inj : Function.Injective T := by
      intro r1 r2 h
      apply Subtype.ext
      apply heFin
      exact congrArg (fun x : {j : Fin n // w j = v + c0} => x.1) h
    have hT_surj : Function.Surjective T := by
      intro j
      have hjU : j.1 ∈ U := by
        simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        intro hmemZ
        have hwc : w j.1 = c0 := by simpa [Z] using hmemZ
        have hvc : v + c0 = c0 := by linarith [j.2]
        exact hv (by linarith)
      let r0 : Fin k := eEquiv ⟨j.1, hjU⟩
      have he0 : eFin r0 = j.1 := by
        dsimp [eFin, r0]
        rw [eEquiv.symm_apply_apply]
      have hb0 : b r0 = v := by
        dsimp [b]
        rw [he0]
        linarith [j.2]
      refine ⟨⟨r0, hb0⟩, ?_⟩
      apply Subtype.ext
      dsimp [T]
      exact he0
    exact Fintype.card_congr (Equiv.ofBijective T ⟨hT_inj, hT_surj⟩)
  have hlayer_b_eq : ∀ r, 1 ≤ r →
      layerSize b r =
        (((Finset.univ.image w).erase c0).filter fun u => r ≤ multOf w u).card := by
    intro r hr
    rw [layerSize_eq_distinct_filter b hr]
    let Fb : Finset ℝ :=
      (Finset.univ.image b).filter fun v => r ≤ multOf b v
    let Fw : Finset ℝ :=
      ((Finset.univ.image w).erase c0).filter fun u => r ≤ multOf w u
    have hbij : Fb.card = Fw.card := by
      apply Finset.card_bij (fun v _ => v + c0)
      · intro v hv
        have hv_filt := Finset.mem_filter.mp hv
        obtain ⟨hv_img, hvr⟩ := hv_filt
        rcases Finset.mem_image.mp hv_img with ⟨r0, _, rfl⟩
        have hv0 : b r0 ≠ 0 := hb r0
        simp only [Fw, Finset.mem_filter, Finset.mem_erase]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro hc
          exact hv0 (by linarith : b r0 = 0)
        · exact Finset.mem_image.mpr ⟨eFin r0, Finset.mem_univ _, by
            dsimp [b]
            ring⟩
        · rw [← hmult_b (b r0) hv0]
          exact hvr
      · intro v1 _ v2 _ h
        linarith
      · intro u hu
        simp only [Fw, Finset.mem_filter, Finset.mem_erase] at hu
        obtain ⟨⟨hune, huimg⟩, hur⟩ := hu
        rcases Finset.mem_image.mp huimg with ⟨j, _, hwj⟩
        have hjU : j ∈ U := by
          simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro hmemZ
          have hwc : w j = c0 := by simpa [Z] using hmemZ
          apply hune
          rw [← hwj, hwc]
        let r0 : Fin k := eEquiv ⟨j, hjU⟩
        have he0 : eFin r0 = j := by
          dsimp [eFin, r0]
          rw [eEquiv.symm_apply_apply]
        let v : ℝ := b r0
        have hv0 : v ≠ 0 := hb r0
        have hvc : v + c0 = u := by
          dsimp [v, b]
          rw [he0]
          linarith [hwj]
        have hvFb : v ∈ Fb := by
          simp only [Fb, Finset.mem_filter]
          refine ⟨Finset.mem_image.mpr ⟨r0, Finset.mem_univ _, rfl⟩, ?_⟩
          rw [hmult_b v hv0, hvc]
          exact hur
        exact ⟨v, hvFb, hvc⟩
    simpa [Fb, Fw] using hbij
  have hc0img : c0 ∈ Finset.univ.image w := by
    have hZpos : 0 < Z.card := by omega
    obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hZpos
    refine Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, ?_⟩
    exact (Finset.mem_filter.mp hj0).2
  have hmult_c0 : multOf w c0 = m := by
    simpa [multOf, Z, m] using hZcard
  have hlayer_add : ∀ r, 1 ≤ r → r ≤ m → layerSize w r = layerSize b r + 1 := by
    intro r hr hrm
    rw [layerSize_eq_distinct_filter w hr, hlayer_b_eq r hr]
    let Fw : Finset ℝ :=
      ((Finset.univ.image w).erase c0).filter fun u => r ≤ multOf w u
    have hPc0 : r ≤ multOf w c0 := by omega
    have hset : (Finset.univ.image w).filter (fun u => r ≤ multOf w u) =
        insert c0 Fw := by
      ext u
      constructor
      · intro hu
        rw [Finset.mem_filter] at hu
        obtain ⟨huimg, hPu⟩ := hu
        by_cases huc : u = c0
        · rw [huc]
          exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          simp only [Fw, Finset.mem_filter, Finset.mem_erase]
          exact ⟨⟨huc, huimg⟩, hPu⟩
      · intro hu
        rw [Finset.mem_insert] at hu
        rcases hu with rfl | hu'
        · rw [Finset.mem_filter]
          exact ⟨hc0img, hPc0⟩
        · simp only [Fw, Finset.mem_filter, Finset.mem_erase] at hu'
          rw [Finset.mem_filter]
          exact ⟨hu'.1.2, hu'.2⟩
    rw [hset, Finset.card_insert_of_notMem (by simp [Fw])]
  have hlayer_b_zero : ∀ r, m < r → layerSize b r = 0 := by
    intro r hrm
    have hr1 : 1 ≤ r := le_trans hm_pos (le_of_lt hrm)
    rw [hlayer_b_eq r hr1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u huERase hPu
    rw [Finset.mem_erase] at huERase
    have huimg : u ∈ Finset.univ.image w := huERase.2
    have hle : multOf w u ≤ m := by
      simpa [multOf, m] using fiber_card_le_maxMult w u
    omega
  have hactive_ext : activeM b = ∑ r ∈ Finset.range n,
      ∑ i ∈ Finset.range (layerSize b (r + 1)), (((i + 1 : ℕ) : ℝ) ^ 2) := by
    rw [activeM_eq_sum_layer_sq b]
    have hsub : Finset.range k ⊆ Finset.range n := by
      rw [Finset.range_subset_range]
      omega
    rw [Finset.sum_subset hsub ?_]
    intro r hr hrnot
    have hkr : k ≤ r := by
      rw [Finset.mem_range] at hr hrnot
      omega
    have hmax : maxMult b < r + 1 := by
      have := maxMult_le b
      omega
    have hzero := layerSize_eq_zero_of_gt_maxMult b hmax
    rw [hzero]
    simp
  have heFin_ne : ∀ r, w (eFin r) ≠ c0 := by
    intro r hwc
    apply hb r
    dsimp [b]
    rw [hwc]
    ring
  refine ⟨c0, eFin, b, ?_, heFin, heFin_ne, (fun r => rfl), hb, ?_⟩
  · simpa [Z] using hZcard
  rw [hactive_ext, multisetM_eq_sum_layer_sq w]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hrm : r < m
  · have hr1 : 1 ≤ r + 1 := by omega
    have hle_m : r + 1 ≤ m := by omega
    rw [hlayer_add (r + 1) hr1 hle_m, Nat.add_sub_cancel]
  · have hmr : m ≤ r := by omega
    have hLw : layerSize w (r + 1) = 0 :=
      layerSize_eq_zero_of_gt_maxMult w (by omega)
    have hLb : layerSize b (r + 1) = 0 := hlayer_b_zero (r + 1) (by omega)
    rw [hLw, hLb]


private lemma card_perm_fiber_le {n k : ℕ} (e : Fin k → Fin n)
    (he : Function.Injective e) (g : Fin k → Fin n → ℝ) (y : ℝ) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        (∑ r : Fin k, g r (π (e r))) = y).card ≤
      (Finset.univ.filter fun f : Fin k → Fin n =>
        Function.Injective f ∧ (∑ r : Fin k, g r (f r)) = y).card *
        Nat.factorial (n - k) := by
  classical
  let P : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      (∑ r : Fin k, g r (π (e r))) = y
  let I : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun f : Fin k → Fin n =>
      Function.Injective f ∧ (∑ r : Fin k, g r (f r)) = y
  let rfun : Equiv.Perm (Fin n) → (Fin k → Fin n) := fun π r => π (e r)
  let img : Finset (Fin k → Fin n) := P.image rfun
  have himg_sub : img ⊆ I := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨π, hπ, rfl⟩
    simp only [P, I, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    refine ⟨?_, hπ⟩
    intro r₁ r₂ h
    exact he (π.injective h)
  have hpart : P.card = ∑ f ∈ img, (P.filter fun π => rfun π = f).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := rfun) (s := P) (t := img) ?_
    intro π hπ
    exact Finset.mem_image.mpr ⟨π, hπ, rfl⟩
  have hfiber : ∀ f ∈ img, (P.filter fun π => rfun π = f).card ≤
      Nat.factorial (n - k) := by
    intro f hf
    have hfI : f ∈ I := himg_sub hf
    have hf_inj : Function.Injective f := (Finset.mem_filter.mp hfI).2.1
    let Uset : Finset (Fin n) := Finset.univ.image e
    have hUcard : Uset.card = k := by
      dsimp only [Uset]
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a _ b _ h
        exact he h
    let Z : Finset (Fin n) := Finset.univ \ Uset
    let imf : Finset (Fin n) := Finset.univ.image f
    have himcard : imf.card = k := by
      dsimp only [imf]
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a _ b _ h
        exact hf_inj h
    let Y : Finset (Fin n) := Finset.univ \ imf
    have hZcard : Z.card = n - k := by
      dsimp only [Z]
      rw [Finset.card_sdiff]
      simp [hUcard]
    have hYcard : Y.card = n - k := by
      dsimp only [Y]
      rw [Finset.card_sdiff]
      simp [himcard]
    let eZ : {z // z ∈ Z} ≃ Fin (n - k) :=
      Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hZcard)
    let eY : {y // y ∈ Y} ≃ Fin (n - k) :=
      Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hYcard)
    let β : {z // z ∈ Z} ≃ {y // y ∈ Y} := eZ.trans eY.symm
    let eπOf : (π : Equiv.Perm (Fin n)) → rfun π = f →
        ({z // z ∈ Z} ≃ {y // y ∈ Y}) := fun π h =>
      { toFun := fun z =>
          ⟨π z.1, by
            have hyY : π z.1 ∈ Y := by
              simp only [Y, Finset.mem_sdiff, Finset.mem_univ, true_and]
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨r, -, hfr⟩
              have hznot : z.1 ∉ Uset := by
                have hz := z.2
                simp only [Z, Finset.mem_sdiff, Finset.mem_univ, true_and] at hz
                exact hz
              apply hznot
              simp only [Uset, Finset.mem_image]
              refine ⟨r, Finset.mem_univ _, ?_⟩
              apply π.injective
              have hrfun : π (e r) = f r := by
                simpa [rfun] using congrFun h r
              rw [hrfun, hfr]
            exact hyY⟩
        invFun := fun yy =>
          ⟨π.symm yy.1, by
            have hzZ : π.symm yy.1 ∈ Z := by
              simp only [Z, Finset.mem_sdiff, Finset.mem_univ, true_and]
              intro hmemU
              simp only [Uset, Finset.mem_image] at hmemU
              rcases hmemU with ⟨r, -, hr⟩
              have hyNot : yy.1 ∉ imf := by
                have h := yy.2
                simp only [Y, Finset.mem_sdiff, Finset.mem_univ, true_and] at h
                exact h
              exact hyNot (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by
                have hrfun : π (e r) = f r := by
                  simpa [rfun] using congrFun h r
                calc f r = π (e r) := hrfun.symm
                  _ = π (π.symm yy.1) := by rw [hr]
                  _ = yy.1 := by simp⟩)
            exact hzZ⟩
        left_inv := by
          intro z
          apply Subtype.ext
          simp
        right_inv := by
          intro yy
          apply Subtype.ext
          simp }
    let mapσ : Equiv.Perm (Fin n) → Equiv.Perm {z // z ∈ Z} := fun π =>
      if h : rfun π = f then (eπOf π h).trans β.symm else Equiv.refl _
    have hmap_inj : Set.InjOn mapσ ↑(P.filter fun π => rfun π = f) := by
      intro π1 hπ1 π2 hπ2 hEq
      have hπ1' : π1 ∈ P.filter fun π => rfun π = f := by simpa using hπ1
      have hπ2' : π2 ∈ P.filter fun π => rfun π = f := by simpa using hπ2
      have hπ1f : rfun π1 = f := (Finset.mem_filter.mp hπ1').2
      have hπ2f : rfun π2 = f := (Finset.mem_filter.mp hπ2').2
      have hσ1 : mapσ π1 = (eπOf π1 hπ1f).trans β.symm := by simp [mapσ, hπ1f]
      have hσ2 : mapσ π2 = (eπOf π2 hπ2f).trans β.symm := by simp [mapσ, hπ2f]
      rw [hσ1, hσ2] at hEq
      apply Equiv.ext
      intro i
      by_cases hi : i ∈ Uset
      · rcases (Finset.mem_image.mp hi) with ⟨r, -, hr⟩
        calc
          π1 i = π1 (e r) := by rw [← hr]
          _ = f r := congrFun hπ1f r
          _ = π2 (e r) := (congrFun hπ2f r).symm
          _ = π2 i := by rw [← hr]
      · have hiZ : i ∈ Z := by
          simp only [Z, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact hi
        let z : {z // z ∈ Z} := ⟨i, hiZ⟩
        have hzEq := congrArg (fun σ : Equiv.Perm {z // z ∈ Z} => σ z) hEq
        have hzEq2 := congrArg β hzEq
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at hzEq2
        have hval := congrArg Subtype.val hzEq2
        simpa [eπOf, z] using hval
    have hcard_fiber : (P.filter fun π => rfun π = f).card ≤ Nat.factorial (n - k) := by
      have hmaps : Set.MapsTo mapσ ↑(P.filter fun π => rfun π = f)
          ↑(Finset.univ : Finset (Equiv.Perm {z // z ∈ Z})) := by
        intro π _
        simp
      have hle := Finset.card_le_card_of_injOn mapσ hmaps hmap_inj
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_coe, hZcard] at hle
      exact hle
    exact hcard_fiber
  calc
    P.card = ∑ f ∈ img, (P.filter fun π => rfun π = f).card := hpart
    _ ≤ ∑ f ∈ img, Nat.factorial (n - k) := Finset.sum_le_sum hfiber
    _ = img.card * Nat.factorial (n - k) := by
          rw [Finset.sum_const]
          simp
    _ ≤ I.card * Nat.factorial (n - k) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card himg_sub)

private lemma descFactorial_ge_half_pow {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hk2 : (k : ℝ) ≤ Real.sqrt (n : ℝ)) :
    ((n : ℝ) ^ k) / (Nat.descFactorial n k : ℝ) ≤ 2 := by
  have hkn : k ≤ n := by
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    have hkR : (k : ℝ) ≤ (n : ℝ) := le_trans hk2 hsqrt_le
    exact_mod_cast hkR
  let f : ℕ → ℝ := fun j => (j : ℝ) / (n : ℝ)
  have hnonneg : ∀ j ∈ Finset.range k, 0 ≤ f j := by
    intro j _
    dsimp only [f]
    positivity
  have hle1 : ∀ j ∈ Finset.range k, f j ≤ 1 := by
    intro j hj
    have hjlt : j < k := Finset.mem_range.mp hj
    dsimp only [f]
    rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ))]
    have : j ≤ n := le_trans (le_of_lt hjlt) hkn
    exact_mod_cast this
  have hprod_ge : (∏ j ∈ Finset.range k, (1 - f j)) ≥ 1 - ∑ j ∈ Finset.range k, f j := by
    have hgen : ∀ s : Finset ℕ, (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ 1) →
        1 - ∑ j ∈ s, f j ≤ ∏ j ∈ s, (1 - f j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        intro hnn hleS
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ih' := ih
          (fun j hj => hnn j (Finset.mem_insert_of_mem hj))
          (fun j hj => hleS j (Finset.mem_insert_of_mem hj))
        have hga : 0 ≤ f a := hnn a (Finset.mem_insert_self a s)
        have hle : f a ≤ 1 := hleS a (Finset.mem_insert_self a s)
        have hs_nonneg : 0 ≤ ∑ j ∈ s, f j :=
          Finset.sum_nonneg (fun j hj => hnn j (Finset.mem_insert_of_mem hj))
        have hstep1 : 1 - (f a + ∑ j ∈ s, f j) ≤
            (1 - ∑ j ∈ s, f j) * (1 - f a) := by
          nlinarith [mul_nonneg hs_nonneg hga]
        have hstep2 : (1 - ∑ j ∈ s, f j) * (1 - f a) ≤
            (∏ j ∈ s, (1 - f j)) * (1 - f a) :=
          mul_le_mul_of_nonneg_right ih' (by linarith)
        have hswap : (∏ j ∈ s, (1 - f j)) * (1 - f a) =
            (1 - f a) * ∏ j ∈ s, (1 - f j) := mul_comm _ _
        rw [hswap] at hstep2
        exact le_trans hstep1 hstep2
    exact hgen (Finset.range k) hnonneg hle1
  have hsum_f : (∑ j ∈ Finset.range k, f j) =
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
    dsimp only [f]
    rw [← Finset.sum_div]
    have hsum_two : (∑ j ∈ Finset.range k, (j : ℝ)) * 2 =
        (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      have h := Finset.sum_range_id_mul_two k
      have hcast := congrArg (fun x : ℕ => (x : ℝ)) h
      push_cast at hcast
      simpa using hcast
    have hsum_half : (∑ j ∈ Finset.range k, (j : ℝ)) =
        (k : ℝ) * ((k - 1 : ℕ) : ℝ) / 2 := by
      linarith
    rw [hsum_half]
    field_simp
  have hsum_le : (∑ j ∈ Finset.range k, f j) ≤ 1 / 2 := by
    rw [hsum_f]
    have hkk : ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ (n : ℝ) := by
      have hk2R : (k : ℝ) ^ 2 ≤ (n : ℝ) := by
        have hsq : ((Real.sqrt (n : ℝ)) ^ 2) = (n : ℝ) := Real.sq_sqrt (by positivity)
        have hk2' := hk2
        nlinarith [hk2', Real.sqrt_nonneg (n : ℝ), hsq]
      have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk]
        norm_num
      rw [hkm]
      nlinarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    nlinarith
  have hcast_prod : (Nat.descFactorial n k : ℝ) =
      ∏ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range]
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro j hj
    have hjle : j ≤ n := le_trans (le_of_lt (Finset.mem_range.mp hj)) hkn
    exact Nat.cast_sub hjle
  have hprod_rw : (∏ j ∈ Finset.range k, (1 - f j)) =
      (Nat.descFactorial n k : ℝ) / (n : ℝ) ^ k := by
    rw [hcast_prod]
    have hden : (n : ℝ) ^ k = ∏ j ∈ Finset.range k, (n : ℝ) := by
      simp [Finset.prod_const, Finset.card_range]
    rw [hden, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    dsimp only [f]
    field_simp
  have hprod_ge_half : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range k, (1 - f j) := by
    have := hprod_ge
    linarith
  have hdesc_ge : (n : ℝ) ^ k / 2 ≤ (Nat.descFactorial n k : ℝ) := by
    rw [hprod_rw] at hprod_ge_half
    have hnpow : 0 < (n : ℝ) ^ k := by positivity
    have h2 := mul_le_mul_of_nonneg_right hprod_ge_half (le_of_lt hnpow)
    rw [div_mul_cancel₀ _ (ne_of_gt hnpow)] at h2
    linarith
  have hdesc_pos : 0 < (Nat.descFactorial n k : ℝ) := by
    have hnpow : 0 < (n : ℝ) ^ k := by positivity
    linarith
  rw [div_le_iff₀ hdesc_pos]
  linarith


theorem theorem_zero_log_hpz12_sparse_real :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n →
        ∀ (a : Fin n → ℝ), Function.Injective a →
        ∀ (w : Fin n → ℝ), 1 ≤ n - maxMult w →
          ((n - maxMult w : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) →
        ∀ (x : ℝ),
          permAtomProb w a x ≤ C / ((n : ℝ) * Real.sqrt (multisetM w)) := by
  classical
  obtain ⟨C₁, hC₁pos, hdist⟩ := theorem_zero_log_conjectureA1_real
  let C0 : ℝ := 2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2))
  have hC0pos : 0 < C0 := by
    dsimp [C0]
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h32 : 0 ≤ Real.sqrt (3 / 2) := Real.sqrt_nonneg _
    positivity
  refine ⟨2 * (C0 * C₁), ?_, ?_⟩
  · exact mul_pos (by norm_num) (mul_pos hC0pos hC₁pos)
  intro n hn a ha w hk1 hk2 x
  let k : ℕ := n - maxMult w
  have hkpos : 1 ≤ k := by simpa [k] using hk1
  have hk_le_n : k ≤ n := by
    dsimp [k]
    have := maxMult_le w
    omega
  have hk2' : (k : ℝ) ≤ Real.sqrt (n : ℝ) := by simpa [k] using hk2
  obtain ⟨c0, eFin, b, hZcard, heFin, heFin_ne, hbdef, hb, hactive⟩ :=
    exists_sparse_tuple_data (by omega : 1 ≤ n) w
  let Z : Finset (Fin n) := Finset.univ.filter fun i => w i = c0
  have hZcard' : Z.card = maxMult w := by simpa [Z] using hZcard
  let U : Finset (Fin n) := Finset.univ \ Z
  have hUcard : U.card = k := by
    dsimp only [U, k]
    rw [Finset.card_sdiff]
    simp [hZcard']
  have hb_def : ∀ r : Fin k, b r = w (eFin r) - c0 := hbdef
  let S : ℝ := ∑ i : Fin n, a i
  let y : ℝ := x - c0 * S
  have hpermSum : ∀ π : Equiv.Perm (Fin n),
      permSum w a π = c0 * S + ∑ r : Fin k, b r * a (π (eFin r)) := by
    intro π
    unfold permSum
    have hsplit : (∑ i : Fin n, w i * a (π i)) =
        ∑ i : Fin n, (c0 * a (π i) + (w i - c0) * a (π i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsplit, Finset.sum_add_distrib]
    have hc0sum : (∑ i : Fin n, c0 * a (π i)) = c0 * S := by
      dsimp only [S]
      rw [← Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp π (fun i : Fin n => a i)
    have hsumZ : (∑ i ∈ Z, (w i - c0) * a (π i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hwi : w i = c0 := (Finset.mem_filter.mp hi).2
      simp [hwi]
    have hsum_split : (∑ i : Fin n, (w i - c0) * a (π i)) =
        ∑ i ∈ Z, (w i - c0) * a (π i) + ∑ i ∈ U, (w i - c0) * a (π i) := by
      have h := Finset.sum_sdiff (s₁ := Z) (s₂ := (Finset.univ : Finset (Fin n)))
        (f := fun i : Fin n => (w i - c0) * a (π i)) (Finset.subset_univ Z)
      rw [← h, add_comm]
    have hsumU : (∑ i ∈ U, (w i - c0) * a (π i)) =
        ∑ r : Fin k, b r * a (π (eFin r)) := by
      rw [Finset.sum_subtype (p := fun i : Fin n => i ∈ U) U (by intro i; rfl)
        (fun i => (w i - c0) * a (π i))]
      let eTo : Fin k → {i : Fin n // i ∈ U} := fun r =>
        ⟨eFin r, by
          simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro hmemZ
          have hwc : w (eFin r) = c0 := by simpa [Z] using hmemZ
          exact heFin_ne r hwc⟩
      have hcardU : Fintype.card {i : Fin n // i ∈ U} = k := by
        rw [Fintype.card_coe, hUcard]
      have hbij : Function.Bijective eTo := by
        rw [Fintype.bijective_iff_injective_and_card]
        constructor
        · intro r1 r2 h
          apply heFin
          exact congrArg (fun x : {i : Fin n // i ∈ U} => x.1) h
        · simp [hcardU]
      let eUEquiv : Fin k ≃ {i : Fin n // i ∈ U} := Equiv.ofBijective eTo hbij
      calc
        (∑ i : {i : Fin n // i ∈ U}, (w i.1 - c0) * a (π i.1))
            = ∑ r : Fin k, (w (eFin r) - c0) * a (π (eFin r)) := by
              rw [← Equiv.sum_comp eUEquiv
                (fun i : {i : Fin n // i ∈ U} => (w i.1 - c0) * a (π i.1))]
              apply Finset.sum_congr rfl
              intro r _
              dsimp [eUEquiv, eTo]
        _ = ∑ r : Fin k, b r * a (π (eFin r)) := by
              apply Finset.sum_congr rfl
              intro r _
              rw [hb_def r]
    rw [hc0sum]
    congr 1
    rw [hsum_split, hsumZ, zero_add, hsumU]
  let P : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      (∑ r : Fin k, b r * a (π (eFin r))) = y
  have hpermAtom : permAtomProb w a x = (P.card : ℝ) / (Nat.factorial n : ℝ) := by
    unfold permAtomProb
    have hfilter : (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        permSum w a π = x) = P := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
      rw [hpermSum π]
      constructor
      · intro h
        dsimp only [y]
        linarith
      · intro h
        linarith
    rw [hfilter]
  let A : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun f : Fin k → Fin n =>
      (∑ r : Fin k, b r * a (f r)) = y
  let I : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun f : Fin k → Fin n =>
      Function.Injective f ∧ (∑ r : Fin k, b r * a (f r)) = y
  have hcard_perm := card_perm_fiber_le eFin heFin
    (fun r i => b r * a i) y
  have hP_le : P.card ≤ I.card * Nat.factorial (n - k) := by
    simpa [P, I] using hcard_perm
  have hIA : I ⊆ A := by
    intro f hf
    simp only [I, A, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact hf.2
  have hP_A : (P.card : ℝ) ≤
      (A.card : ℝ) * (Nat.factorial (n - k) : ℝ) := by
    calc
      (P.card : ℝ) ≤ ((I.card * Nat.factorial (n - k) : ℕ) : ℝ) := by
        exact_mod_cast hP_le
      _ = (I.card : ℝ) * (Nat.factorial (n - k) : ℝ) := by push_cast; ring
      _ ≤ (A.card : ℝ) * (Nat.factorial (n - k) : ℝ) := by
        have hIA' : (I.card : ℝ) ≤ (A.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hIA
        exact mul_le_mul_of_nonneg_right hIA' (by positivity)
  have hfactR : ((Nat.factorial (n - k) : ℕ) : ℝ) * (Nat.descFactorial n k : ℝ) =
      (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk_le_n
  have hdesc_pos : 0 < (Nat.descFactorial n k : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hk_le_n
  have hperm_le_A : permAtomProb w a x ≤
      (A.card : ℝ) / (Nat.descFactorial n k : ℝ) := by
    rw [hpermAtom]
    calc
      (P.card : ℝ) / (Nat.factorial n : ℝ)
          ≤ ((A.card : ℝ) * (Nat.factorial (n - k) : ℝ)) /
              (Nat.factorial n : ℝ) := by
            apply div_le_div_of_nonneg_right hP_A (by positivity)
      _ = (A.card : ℝ) / (Nat.descFactorial n k : ℝ) := by
            rw [← hfactR]
            have hfacnk : ((Nat.factorial (n - k) : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hfacnk, hdesc_pos.ne']
  have hA_le : (A.card : ℝ) / (Nat.descFactorial n k : ℝ) ≤
      2 * iidAtomProb a b y := by
    have hnpow_pos : 0 < (n : ℝ) ^ k := by positivity
    have hratio := descFactorial_ge_half_pow hn hkpos hk2'
    have hiidA : iidAtomProb a b y = (A.card : ℝ) / (n : ℝ) ^ k := rfl
    rw [hiidA]
    calc
      (A.card : ℝ) / (Nat.descFactorial n k : ℝ)
          = ((A.card : ℝ) / (n : ℝ) ^ k) *
              ((n : ℝ) ^ k / (Nat.descFactorial n k : ℝ)) := by
            field_simp [hdesc_pos.ne', hnpow_pos.ne']
      _ ≤ ((A.card : ℝ) / (n : ℝ) ^ k) * 2 := by
            apply mul_le_mul_of_nonneg_left hratio
            positivity
      _ = 2 * ((A.card : ℝ) / (n : ℝ) ^ k) := by ring
  have hdist' : ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ k → ∀ (v : Fin ℓ → ℝ),
      Function.Injective v → (∀ i, v i ≠ 0) → ∀ (x : ℝ),
        iidAtomProb a v x ≤ C₁ / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
    intro ℓ hℓ1 _ v hv hv0 x
    exact hdist n ℓ hn hℓ1 a ha v hv hv0 x
  have hiid_bound := theorem_target1_local_multiset_reduction hn hkpos a ha C₁ hC₁pos hdist' b hb y
  have hiid_bound' : iidAtomProb a b y ≤ C0 * C₁ / ((n : ℝ) * Real.sqrt (activeM b)) := by
    simpa [C0] using hiid_bound
  calc
    permAtomProb w a x
        ≤ (A.card : ℝ) / (Nat.descFactorial n k : ℝ) := hperm_le_A
    _ ≤ 2 * iidAtomProb a b y := hA_le
    _ ≤ 2 * (C0 * C₁ / ((n : ℝ) * Real.sqrt (activeM b))) :=
          mul_le_mul_of_nonneg_left hiid_bound' (by norm_num)
    _ = (2 * (C0 * C₁)) / ((n : ℝ) * Real.sqrt (multisetM w)) := by
          rw [hactive]
          ring

end
end PermAnticoncentration
