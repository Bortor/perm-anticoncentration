module

public import PermAnticoncentration.RoosElementary
public import PermAnticoncentration.SubgroupMDL_Finite
public import PermAnticoncentration.DyadicBlocking
public import PermAnticoncentration.Target1_Renyi_ConjW

@[expose] public section

open scoped BigOperators
open scoped Classical
open scoped Topology
open scoped Pointwise

namespace PermAnticoncentration


/-! ## Relay 4: zero-log arithmetic progression theorem (pure 3 axioms) -/

open scoped Topology

noncomputable section

/-- Complex exponential `e(a) = exp(2 * π * I * a)`. -/
def zExp (a : ℝ) : ℂ := Complex.exp (((2 * Real.pi * a : ℝ) : ℂ) * Complex.I)

lemma zExp_norm (a : ℝ) : ‖zExp a‖ = 1 := by
  unfold zExp
  rw [Complex.norm_exp_ofReal_mul_I]

lemma zExp_add (a b : ℝ) : zExp (a + b) = zExp a * zExp b := by
  unfold zExp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma zExp_add_int (a : ℝ) (m : ℤ) : zExp (a + m) = zExp a := by
  unfold zExp
  have h : (((2 * Real.pi * (a + m) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * a : ℝ) : ℂ) * Complex.I) +
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma zExp_conj (a : ℝ) : (starRingEnd ℂ) (zExp a) = zExp (-a) := by
  unfold zExp
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma zExp_sub (a b : ℝ) : zExp (a - b) = zExp a * (starRingEnd ℂ) (zExp b) := by
  rw [sub_eq_add_neg, zExp_add, zExp_conj]

lemma zExp_zero : zExp 0 = 1 := by
  simp [zExp]

lemma zlog_sin_pi_ge_two_dist (t : ℝ) :
    2 * distToInt t ≤ |Real.sin (Real.pi * t)| := by
  set m : ℤ := round t with hm
  set d : ℝ := t - (m : ℝ) with hd
  have hdabs : |d| = distToInt t := by
    rw [distToInt]
  have hdle : |d| ≤ 1 / 2 :=
    le_trans (le_of_eq hdabs.symm) (distToInt_le_half t)
  have hsin : Real.sin (Real.pi * t) = (-1 : ℝ) ^ m * Real.sin (Real.pi * d) := by
    have ht : t = d + (m : ℝ) := by rw [hd]; ring
    rw [ht]
    have harg : Real.pi * (d + (m : ℝ)) = Real.pi * d + (m : ℝ) * Real.pi := by ring
    rw [harg, Real.sin_add_int_mul_pi]
  rw [hsin, abs_mul, abs_neg_one_zpow, one_mul]
  have hpi : |Real.pi * d| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos, hdle]
  have h1 : |Real.sin (Real.pi * d)| = Real.sin |Real.pi * d| :=
    Real.abs_sin_eq_sin_abs_of_abs_le_pi hpi
  rw [h1, abs_mul, abs_of_pos Real.pi_pos, ← hdabs]
  have hpos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 2 * x ≤ Real.sin (Real.pi * x) := by
    intro x hx0 hx1
    have := Real.le_sin_mul (x := 2 * x) (by linarith) (by linarith)
    have harg : Real.pi / 2 * (2 * x) = Real.pi * x := by ring
    rwa [harg] at this
  exact hpos |d| (abs_nonneg d) hdle

lemma zlog_abs_sin_pi_le_pi_dist (t : ℝ) :
    |Real.sin (Real.pi * t)| ≤ Real.pi * distToInt t := by
  set m : ℤ := round t with hm
  set d : ℝ := t - (m : ℝ) with hd
  have hdabs : |d| = distToInt t := by
    rw [distToInt]
  have hsin : |Real.sin (Real.pi * t)| = |Real.sin (Real.pi * d)| := by
    have ht : t = d + (m : ℝ) := by rw [hd]; ring
    rw [ht]
    have harg : Real.pi * (d + (m : ℝ)) = Real.pi * d + (m : ℝ) * Real.pi := by ring
    rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  rw [hsin, ← hdabs]
  have h := Real.abs_sin_le_abs (x := Real.pi * d)
  have habs : |Real.pi * d| = Real.pi * |d| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
  rwa [habs] at h

lemma zlog_exp_sub_le (x y : ℝ) :
    ‖zExp x - zExp y‖ ≤ |2 * Real.pi * (x - y)| := by
  have hfac : zExp x - zExp y =
      zExp y * (Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) - 1) := by
    unfold zExp
    have hxy : (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) +
          Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hxy, Complex.exp_add]
    ring
  rw [hfac, norm_mul, zExp_norm, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x - y))
  have hnorm : ‖Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)‖ =
      |2 * Real.pi * (x - y)| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa [hnorm] using h

noncomputable def zPhi {n : ℕ} (I : Finset (Fin n)) (ξ : ℝ) : ℂ :=
  ((I.card : ℝ) : ℂ)⁻¹ * ∑ x ∈ I, zExp ((x.val : ℝ) * ξ)

lemma zlog_sum_subseqU {n : ℕ} (X : Fin n → ℝ) {u : ℕ} (I : Finset (Fin n))
    (hI : I.card = u) {M : Type*} [AddCommMonoid M] (f : ℝ → M) :
    (∑ k : Fin u, f (subseqU X u I k)) = ∑ x ∈ I, f (X x) := by
  classical
  let e : Fin u ≃ {x : Fin n // x ∈ I} := (Finset.equivFinOfCardEq hI).symm
  have hsub : ∀ k : Fin u, subseqU X u I k = X (e k).1 := by
    intro k
    simp [subseqU, hI, e]
  calc (∑ k : Fin u, f (subseqU X u I k))
      = ∑ k : Fin u, f (X (e k).1) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hsub k]
    _ = ∑ x : {x : Fin n // x ∈ I}, f (X x.1) := by
        exact Equiv.sum_comp e (fun x : {x : Fin n // x ∈ I} => f (X x.1))
    _ = ∑ x ∈ I, f (X x) := by
        rw [Finset.sum_coe_sort I (fun x => f (X x))]

lemma zlog_subseqU_index_eq {n : ℕ} {u : ℕ} (I : Finset (Fin n)) (hI : I.card = u)
    (k : Fin u) :
    subseqU (fun i : Fin n => (i.val : ℝ)) u I k =
      ((((Finset.equivFinOfCardEq hI).symm k).1).val : ℝ) := by
  simp [subseqU, hI]

lemma zlog_subseqU_index_int {n : ℕ} {u : ℕ} (I : Finset (Fin n)) (hI : I.card = u)
    (k : Fin u) :
    ∃ a : ℕ, a < n ∧ subseqU (fun i : Fin n => (i.val : ℝ)) u I k = (a : ℝ) := by
  refine ⟨(((Finset.equivFinOfCardEq hI).symm k).1).val, ?_, ?_⟩
  · exact (((Finset.equivFinOfCardEq hI).symm k).1).isLt
  · exact zlog_subseqU_index_eq I hI k

lemma zPhi_zero_of_pos {n : ℕ} (I : Finset (Fin n)) (hI : 0 < I.card) :
    zPhi I 0 = 1 := by
  classical
  unfold zPhi
  have hsum : (∑ x ∈ I, zExp ((x.val : ℝ) * 0)) = ((I.card : ℝ) : ℂ) := by
    have h1 : ∀ x ∈ I, zExp ((x.val : ℝ) * 0) = (1 : ℂ) := by
      intro x _
      have : (x.val : ℝ) * 0 = 0 := by ring
      rw [this, zExp_zero]
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  rw [hsum]
  have hcardR : (I.card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hI)
  have hcardC : ((I.card : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hcardR
  field_simp [hcardC]

lemma zPhi_norm_le_one {n : ℕ} (I : Finset (Fin n)) (hI : 0 < I.card) (ξ : ℝ) :
    ‖zPhi I ξ‖ ≤ 1 := by
  classical
  unfold zPhi
  have hsum_le : ‖∑ x ∈ I, zExp ((x.val : ℝ) * ξ)‖ ≤ (I.card : ℝ) := by
    calc ‖∑ x ∈ I, zExp ((x.val : ℝ) * ξ)‖
        ≤ ∑ x ∈ I, ‖zExp ((x.val : ℝ) * ξ)‖ := norm_sum_le _ _
      _ = ∑ x ∈ I, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro x _
          exact zExp_norm _
      _ = (I.card : ℝ) := by simp
  have hcardposR : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast hI
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcardposR]
  calc (I.card : ℝ)⁻¹ * ‖∑ x ∈ I, zExp ((x.val : ℝ) * ξ)‖
      ≤ (I.card : ℝ)⁻¹ * (I.card : ℝ) := by
        apply mul_le_mul_of_nonneg_left hsum_le
        positivity
    _ = 1 := by field_simp [hcardposR.ne']

lemma zPhi_add_int {n : ℕ} (I : Finset (Fin n)) (ξ : ℝ) (m : ℤ) :
    zPhi I (ξ + m) = zPhi I ξ := by
  unfold zPhi
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have harg : (x.val : ℝ) * (ξ + m) = (x.val : ℝ) * ξ + ((x.val : ℤ) * m : ℤ) := by
    push_cast
    ring
  rw [harg, zExp_add_int]



lemma zExp_normSq (a : ℝ) : Complex.normSq (zExp a) = 1 := by
  rw [Complex.normSq_eq_norm_sq, zExp_norm]
  norm_num

lemma zExp_sub_one_norm_sq (a : ℝ) :
    ‖zExp a - 1‖ ^ 2 = 2 - 2 * (zExp a).re := by
  rw [← Complex.normSq_eq_norm_sq]
  have h := Complex.normSq_sub (zExp a) 1
  rw [h]
  have hz := zExp_normSq a
  rw [hz, Complex.normSq_one]
  simp only [map_one, mul_one]
  ring

lemma zExp_re (a : ℝ) : (zExp a).re = Real.cos (2 * Real.pi * a) := by
  unfold zExp
  rw [Complex.exp_ofReal_mul_I_re]

lemma zExp_sub_one_norm_sq_trig (a : ℝ) :
    ‖zExp a - 1‖ ^ 2 = 4 * Real.sin (Real.pi * a) ^ 2 := by
  rw [zExp_sub_one_norm_sq, zExp_re]
  have h := Real.cos_two_mul_eq_one_sub (Real.pi * a)
  have harg : 2 * (Real.pi * a) = 2 * Real.pi * a := by ring
  rw [harg] at h
  rw [h]
  ring

lemma zlog_sum_subseqU₂ {n : ℕ} (X : Fin n → ℝ) {u : ℕ} (I : Finset (Fin n))
    (hI : I.card = u) (F : ℝ → ℝ → ℝ) :
    (∑ i : Fin u, ∑ j : Fin u, F (subseqU X u I i) (subseqU X u I j)) =
      ∑ x ∈ I, ∑ y ∈ I, F (X x) (X y) := by
  classical
  calc (∑ i : Fin u, ∑ j : Fin u, F (subseqU X u I i) (subseqU X u I j))
      = ∑ i : Fin u, ∑ y ∈ I, F (subseqU X u I i) (X y) := by
        apply Finset.sum_congr rfl
        intro i _
        exact zlog_sum_subseqU X I hI (fun t => F (subseqU X u I i) t)
    _ = ∑ x ∈ I, ∑ y ∈ I, F (X x) (X y) := by
        exact zlog_sum_subseqU X I hI (fun t => ∑ y ∈ I, F t (X y))

lemma zPhi_normSq_identity {n : ℕ} (I : Finset (Fin n)) (hI : 0 < I.card)
    (ξ : ℝ) :
    1 - ‖zPhi I ξ‖ ^ 2 =
      (1 / (2 * (I.card : ℝ) ^ 2)) *
        ∑ x ∈ I, ∑ y ∈ I,
          ‖zExp (((x.val : ℝ) - (y.val : ℝ)) * ξ) - 1‖ ^ 2 := by
  classical
  set u : ℝ := (I.card : ℝ) with hu
  have hu0 : 0 < u := by dsimp [u]; exact_mod_cast hI
  set S : ℂ := ∑ x ∈ I, zExp ((x.val : ℝ) * ξ) with hS
  have hphi : zPhi I ξ = ((u : ℂ))⁻¹ * S := by
    rw [zPhi, ← hS]
  have hnorm : ‖zPhi I ξ‖ ^ 2 = u⁻¹ ^ 2 * ‖S‖ ^ 2 := by
    rw [hphi, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hu0]
  have hSconj : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * (starRingEnd ℂ) S := by
    rw [← Complex.normSq_eq_norm_sq]
    exact (Complex.mul_conj S).symm
  have hSS : S * (starRingEnd ℂ) S =
      ∑ x ∈ I, ∑ y ∈ I, zExp (((x.val : ℝ) - (y.val : ℝ)) * ξ) := by
    rw [hS, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [zExp_conj, ← zExp_add]
    congr 1
    ring
  have hnormS : ((‖S‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ I, ∑ y ∈ I, zExp (((x.val : ℝ) - (y.val : ℝ)) * ξ) := by
    rw [hSconj, hSS]
  have hre : ‖S‖ ^ 2 =
      ∑ x ∈ I, ∑ y ∈ I, (zExp (((x.val : ℝ) - (y.val : ℝ)) * ξ)).re := by
    have htake := congrArg Complex.re hnormS
    rw [Complex.re_sum] at htake
    rw [Complex.ofReal_re] at htake
    simpa [Complex.re_sum] using htake
  have hsum_re : (∑ x ∈ I, ∑ y ∈ I, (zExp (((x.val : ℝ) - (y.val : ℝ)) * ξ)).re) =
      (I.card : ℝ) ^ 2 -
        (1 / 2) * ∑ x ∈ I, ∑ y ∈ I,
          ‖zExp (((x.val : ℝ) - (y.val : ℝ)) * ξ) - 1‖ ^ 2 := by
    have hterm : ∀ x ∈ I, ∀ y ∈ I,
        (zExp (((x.val : ℝ) - (y.val : ℝ)) * ξ)).re =
          1 - (1 / 2) * ‖zExp (((x.val : ℝ) - (y.val : ℝ)) * ξ) - 1‖ ^ 2 := by
      intro x _ y _
      have h := zExp_sub_one_norm_sq (((x.val : ℝ) - (y.val : ℝ)) * ξ)
      linarith
    calc (∑ x ∈ I, ∑ y ∈ I, (zExp (((x.val : ℝ) - (y.val : ℝ)) * ξ)).re)
        = ∑ x ∈ I, ∑ y ∈ I,
            (1 - (1 / 2) * ‖zExp (((x.val : ℝ) - (y.val : ℝ)) * ξ) - 1‖ ^ 2) := by
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          exact hterm x hx y hy
      _ = ∑ x ∈ I, ((I.card : ℝ) -
            ∑ y ∈ I, (1 / 2) * ‖zExp (((x.val : ℝ) - (y.val : ℝ)) * ξ) - 1‖ ^ 2) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_sub_distrib]
          simp
      _ = (I.card : ℝ) * (I.card : ℝ) -
            (1 / 2) * ∑ x ∈ I, ∑ y ∈ I,
              ‖zExp (((x.val : ℝ) - (y.val : ℝ)) * ξ) - 1‖ ^ 2 := by
          rw [Finset.sum_sub_distrib]
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
      _ = (I.card : ℝ) ^ 2 -
            (1 / 2) * ∑ x ∈ I, ∑ y ∈ I,
              ‖zExp (((x.val : ℝ) - (y.val : ℝ)) * ξ) - 1‖ ^ 2 := by ring
  set T : ℝ := ∑ x ∈ I, ∑ y ∈ I,
      ‖zExp (((x.val : ℝ) - (y.val : ℝ)) * ξ) - 1‖ ^ 2 with hT
  rw [hnorm, hre, hsum_re]
  change 1 - ((I.card : ℝ)⁻¹ ^ 2 * ((I.card : ℝ) ^ 2 - (1 / 2) * T)) =
    (1 / (2 * (I.card : ℝ) ^ 2)) * T
  have hcpos : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast hI
  field_simp [hcpos.ne']
  ring

lemma zlog_one_sub_normSq_subseqU {n u : ℕ} (I : Finset (Fin n)) (hI : I.card = u)
    (hu : 0 < u) (ζ : ℝ) :
    1 - ‖zPhi I ζ‖ ^ 2 =
      (1 / (2 * (u : ℝ) ^ 2)) *
        ∑ i : Fin u, ∑ j : Fin u,
          ‖zExp ((subseqU (fun i : Fin n => (i.val : ℝ)) u I i -
            subseqU (fun i : Fin n => (i.val : ℝ)) u I j) * ζ) - 1‖ ^ 2 := by
  have hcard : 0 < I.card := by rw [hI]; exact hu
  have h := zPhi_normSq_identity I hcard ζ
  rw [h]
  have h2 := zlog_sum_subseqU₂ (fun i : Fin n => (i.val : ℝ)) I hI
    (fun x y : ℝ => ‖zExp ((x - y) * ζ) - 1‖ ^ 2)
  rw [← h2]
  rw [hI]

lemma zlog_sin_sq_sum_identity {n u : ℕ} (I : Finset (Fin n)) (hI : I.card = u)
    (hu : 0 < u) (ζ : ℝ) :
    (1 / (u : ℝ) ^ 2) *
        ∑ i : Fin u, ∑ j : Fin u,
          Real.sin (Real.pi * ((subseqU (fun i : Fin n => (i.val : ℝ)) u I i -
            subseqU (fun i : Fin n => (i.val : ℝ)) u I j) * ζ)) ^ 2 =
      (1 / 2) * (1 - ‖zPhi I ζ‖ ^ 2) := by
  have h := zlog_one_sub_normSq_subseqU I hI hu ζ
  set S2 : ℝ := ∑ i : Fin u, ∑ j : Fin u,
    Real.sin (Real.pi * ((subseqU (fun i : Fin n => (i.val : ℝ)) u I i -
      subseqU (fun i : Fin n => (i.val : ℝ)) u I j) * ζ)) ^ 2 with hS2
  have htrig : (∑ i : Fin u, ∑ j : Fin u,
        ‖zExp ((subseqU (fun i : Fin n => (i.val : ℝ)) u I i -
          subseqU (fun i : Fin n => (i.val : ℝ)) u I j) * ζ) - 1‖ ^ 2) =
      4 * S2 := by
    rw [hS2, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    exact zExp_sub_one_norm_sq_trig _
  rw [h, htrig]
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  field_simp [huR.ne']
  ring

lemma zlog_fiber_sum {u r m : ℕ} (proj : Fin u → Fin r)
    (hproj : ∀ b : Fin r, ((Finset.univ : Finset (Fin u)).filter
      fun k => proj k = b).card = m)
    (f : Fin r → ℝ) :
    (∑ k : Fin u, f (proj k)) = (m : ℝ) * ∑ b : Fin r, f b := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin u))) (t := (Finset.univ : Finset (Fin r)))
    (g := proj) (fun k _ => Finset.mem_univ (proj k))
    (f := fun k => f (proj k))
  rw [← h]
  have hterm : ∀ b : Fin r,
      (∑ k ∈ (Finset.univ : Finset (Fin u)).filter (fun k => proj k = b),
        f (proj k)) = (m : ℝ) * f b := by
    intro b
    have hconst : (∑ k ∈ (Finset.univ : Finset (Fin u)).filter (fun k => proj k = b),
        f (proj k)) =
        ∑ k ∈ (Finset.univ : Finset (Fin u)).filter (fun k => proj k = b), f b := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [(Finset.mem_filter.mp hk).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hproj b]
  rw [Finset.sum_congr rfl (fun b _ => hterm b), ← Finset.mul_sum]

lemma zlog_fiber_sum₂ {u r m : ℕ} (proj : Fin u → Fin r)
    (hproj : ∀ b : Fin r, ((Finset.univ : Finset (Fin u)).filter
      fun k => proj k = b).card = m)
    (F : Fin r → Fin r → ℝ) :
    (∑ k : Fin u, ∑ l : Fin u, F (proj k) (proj l)) =
      (m : ℝ) ^ 2 * ∑ a : Fin r, ∑ b : Fin r, F a b := by
  classical
  have hinner : ∀ k : Fin u,
      (∑ l : Fin u, F (proj k) (proj l)) = (m : ℝ) * ∑ b : Fin r, F (proj k) b := by
    intro k
    exact zlog_fiber_sum proj hproj (fun b => F (proj k) b)
  calc (∑ k : Fin u, ∑ l : Fin u, F (proj k) (proj l))
      = ∑ k : Fin u, (m : ℝ) * ∑ b : Fin r, F (proj k) b := by
        apply Finset.sum_congr rfl; intro k _; exact hinner k
    _ = (m : ℝ) * ∑ k : Fin u, ∑ b : Fin r, F (proj k) b := by
        rw [Finset.mul_sum]
    _ = (m : ℝ) * ((m : ℝ) * ∑ a : Fin r, ∑ b : Fin r, F a b) := by
        congr 1
        have h := zlog_fiber_sum proj hproj (fun a => ∑ b : Fin r, F a b)
        exact h
    _ = (m : ℝ) ^ 2 * ∑ a : Fin r, ∑ b : Fin r, F a b := by ring

lemma zlog_perm_sum_apply_eq {n : ℕ} (_hn : 1 ≤ n) (g : Fin n → ℝ) (i : Fin n) :
    (∑ σ : Equiv.Perm (Fin n), g (σ i)) =
      ((Nat.factorial n : ℝ) / (n : ℝ)) * ∑ x : Fin n, g x := by
  classical
  have h1 := sum_perm_symm_apply i g
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (Nat.factorial n : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [hcard] at h1
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun τ => τ.symm
      invFun := fun τ => τ.symm
      left_inv := fun τ => by simp
      right_inv := fun τ => by simp }
  have h2 : (∑ τ : Equiv.Perm (Fin n), g (τ.symm i)) =
      ∑ σ : Equiv.Perm (Fin n), g (σ i) := by
    have h := Equiv.sum_comp e (fun σ : Equiv.Perm (Fin n) => g (σ i))
    simpa [e] using h
  rw [h2] at h1
  exact h1

lemma zlog_filter_lt_card {n u : ℕ} (hun : u ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun i => i.val < u).card = u := by
  classical
  let f : Fin u → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hun⟩
  have hinj : Function.Injective f := by
    intro a b h
    apply Fin.ext
    simpa [f] using congrArg Fin.val h
  have himage : (Finset.univ : Finset (Fin u)).image f =
      (Finset.univ : Finset (Fin n)).filter (fun i => i.val < u) := by
    ext i
    constructor
    · intro hi
      rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, a.isLt⟩
    · intro hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_image.mpr ⟨⟨i.val, hi.2⟩, Finset.mem_univ _, by ext; simp [f]⟩
  rw [← himage, Finset.card_image_of_injective _ hinj]
  simp

lemma zlog_swap_sum_diff {n : ℕ} (g : Fin n → ℝ) (J0 : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (∑ t ∈ J0, g (σ t)) - (∑ t ∈ J0, g ((σ * Equiv.swap i j) t)) =
      (((if i ∈ J0 then (1 : ℝ) else 0) - (if j ∈ J0 then (1 : ℝ) else 0)) *
        (g (σ i) - g (σ j))) := by
  classical
  let s : Equiv.Perm (Fin n) := Equiv.swap i j
  have hs_inv : ∀ t, s (s t) = t := fun t => by simp [s]
  have hF : (∑ t ∈ J0, g (σ t)) =
      ∑ u : Fin n, (if u ∈ J0 then (1 : ℝ) else 0) * g (σ u) := by
    calc (∑ t ∈ J0, g (σ t))
        = ∑ t ∈ (Finset.univ : Finset (Fin n)).filter (fun t => t ∈ J0),
            g (σ t) := by
            congr 1; ext t; simp
      _ = ∑ u : Fin n, if u ∈ J0 then g (σ u) else 0 :=
            Finset.sum_filter _ _
      _ = ∑ u : Fin n, (if u ∈ J0 then (1 : ℝ) else 0) * g (σ u) := by
            apply Finset.sum_congr rfl
            intro u _
            split_ifs <;> ring
  have hG : (∑ t ∈ J0, g ((σ * s) t)) =
      ∑ u : Fin n, (if s u ∈ J0 then (1 : ℝ) else 0) * g (σ u) := by
    calc (∑ t ∈ J0, g ((σ * s) t))
        = ∑ t ∈ J0, g (σ (s t)) := by
          apply Finset.sum_congr rfl
          intro t _; simp [Equiv.Perm.mul_apply, s]
      _ = ∑ t : Fin n, if t ∈ J0 then g (σ (s t)) else 0 := by
          rw [← Finset.sum_filter (s := (Finset.univ : Finset (Fin n)))
            (p := fun t => t ∈ J0) (f := fun t => g (σ (s t)))]
          congr 1; ext t; simp
      _ = ∑ t : Fin n, if t ∈ J0 then (1 : ℝ) * g (σ (s t)) else 0 := by
          apply Finset.sum_congr rfl; intro t _; split_ifs <;> ring
      _ = ∑ t : Fin n, (if t ∈ J0 then (1 : ℝ) else 0) * g (σ (s t)) := by
          apply Finset.sum_congr rfl; intro t _; split_ifs <;> ring
      _ = ∑ t : Fin n, (fun u : Fin n =>
            (if s u ∈ J0 then (1 : ℝ) else 0) * g (σ u)) (s t) := by
          apply Finset.sum_congr rfl
          intro t _
          change (if t ∈ J0 then (1 : ℝ) else 0) * g (σ (s t)) =
            (if s (s t) ∈ J0 then (1 : ℝ) else 0) * g (σ (s t))
          rw [hs_inv t]
      _ = ∑ u : Fin n, (if s u ∈ J0 then (1 : ℝ) else 0) * g (σ u) := by
          exact Equiv.sum_comp s (fun u : Fin n =>
            (if s u ∈ J0 then (1 : ℝ) else 0) * g (σ u))
  have hdiff : (∑ t ∈ J0, g (σ t)) - (∑ t ∈ J0, g ((σ * s) t)) =
      ∑ u : Fin n, ((if u ∈ J0 then (1 : ℝ) else 0) -
        (if s u ∈ J0 then (1 : ℝ) else 0)) * g (σ u) := by
    rw [hF, hG, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [hdiff]
  by_cases hij : i = j
  · subst j
    have hzero : ∀ u : Fin n, ((if u ∈ J0 then (1 : ℝ) else 0) -
        (if s u ∈ J0 then (1 : ℝ) else 0)) = 0 := by
      intro u
      have : s u = u := by simp [s]
      rw [this, sub_self]
    simp [hzero]
  · have hzero : ∀ u : Fin n, u ∉ ({i, j} : Finset (Fin n)) →
        ((if u ∈ J0 then (1 : ℝ) else 0) -
          (if s u ∈ J0 then (1 : ℝ) else 0)) * g (σ u) = 0 := by
      intro u hu
      have hui : u ≠ i := by intro h; apply hu; simp [h]
      have huj : u ≠ j := by intro h; apply hu; simp [h]
      have hsu : s u = u := Equiv.swap_apply_of_ne_of_ne hui huj
      rw [hsu, sub_self, zero_mul]
    rw [← Finset.sum_subset (s₁ := ({i, j} : Finset (Fin n)))
      (s₂ := (Finset.univ : Finset (Fin n)))
      (by intro u _; exact Finset.mem_univ u) ?_]
    · rw [Finset.sum_pair hij]
      have hci : (if s i ∈ J0 then (1 : ℝ) else 0) = (if j ∈ J0 then 1 else 0) := by
        simp [s]
      have hcj : (if s j ∈ J0 then (1 : ℝ) else 0) = (if i ∈ J0 then 1 else 0) := by
        simp [s]
      rw [hci, hcj]
      ring
    · intro u _ hu
      exact hzero u hu

lemma zlog_hoeffding_perm {n u : ℕ} (hn : 2 ≤ n) (hu1 : 1 ≤ u) (hun : u ≤ n)
    (g : Fin n → ℝ) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (η : ℝ) (hη0 : 0 < η) (hη : η ≤ 1 / 2) :
    (1 / (Nat.factorial n : ℝ)) *
      (∑ σ : Equiv.Perm (Fin n),
        if (∑ i ∈ (Finset.univ.filter fun i : Fin n => i.val < u), g (σ i)) ≤
            (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, g x) - η * (u : ℝ)
          then (1 : ℝ) else 0) ≤
      Real.exp (-(η ^ 2 / 16) * (u : ℝ)) := by
  classical
  let J0 : Finset (Fin n) := (Finset.univ.filter fun i : Fin n => i.val < u)
  have hJ0card : J0.card = u := zlog_filter_lt_card hun
  let f : Equiv.Perm (Fin n) → ℝ := fun σ => ∑ i ∈ J0, g (σ i)
  let μ : ℝ := (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, g x)
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
  have hfacpos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hmean : (1 / (Nat.factorial n : ℝ)) * (∑ σ, f σ) = μ := by
    have hsum : (∑ σ, f σ) =
        (u : ℝ) * (((Nat.factorial n : ℝ) / (n : ℝ)) * ∑ x : Fin n, g x) := by
      dsimp only [f]
      rw [Finset.sum_comm]
      have hinner : ∀ i ∈ J0,
          (∑ σ : Equiv.Perm (Fin n), g (σ i)) =
            ((Nat.factorial n : ℝ) / (n : ℝ)) * ∑ x : Fin n, g x := by
        intro i _
        exact zlog_perm_sum_apply_eq (by omega : 1 ≤ n) g i
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hJ0card]
    rw [hsum]
    dsimp only [μ]
    field_simp [hfacpos.ne', hnR.ne']
  have hf0 : ∀ σ, 0 ≤ f σ := by
    intro σ
    exact Finset.sum_nonneg (fun i _ => hg0 (σ i))
  let w : Equiv.Perm (Fin n) → Fin n → ℝ :=
    fun σ t => if t ∈ J0 then g (σ t) else 0
  have hw0 : ∀ σ t, 0 ≤ w σ t := by
    intro σ t
    dsimp only [w]
    split_ifs
    · exact hg0 _
    · norm_num
  have hjump : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n),
      f σ - f (σ * Equiv.swap i j) ≤ 1 := by
    intro σ i j
    have hdiff := zlog_swap_sum_diff g J0 σ i j
    dsimp only [f]
    rw [hdiff]
    have hcabs : |(if i ∈ J0 then (1 : ℝ) else 0) -
        (if j ∈ J0 then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    have hgdiff : |g (σ i) - g (σ j)| ≤ 1 := by
      have h1 := hg0 (σ i)
      have h2 := hg1 (σ i)
      have h3 := hg0 (σ j)
      have h4 := hg1 (σ j)
      rw [abs_le]
      constructor <;> linarith
    calc ((if i ∈ J0 then (1 : ℝ) else 0) - (if j ∈ J0 then (1 : ℝ) else 0)) *
          (g (σ i) - g (σ j))
        ≤ |((if i ∈ J0 then (1 : ℝ) else 0) - (if j ∈ J0 then (1 : ℝ) else 0)) *
            (g (σ i) - g (σ j))| := le_abs_self _
      _ = |(if i ∈ J0 then (1 : ℝ) else 0) - (if j ∈ J0 then (1 : ℝ) else 0)| *
            |g (σ i) - g (σ j)| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hcabs hgdiff (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hw_sum_eq : ∀ σ, (∑ t : Fin n, w σ t) = f σ := by
    intro σ
    dsimp only [w, f]
    calc (∑ t : Fin n, if t ∈ J0 then g (σ t) else 0)
        = ∑ t ∈ (Finset.univ : Finset (Fin n)).filter (fun t => t ∈ J0),
            g (σ t) := by
            rw [Finset.sum_filter]
        _ = ∑ t ∈ J0, g (σ t) := by
            congr 1; ext t; simp
  have hw_jump : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n),
      max 0 (f σ - f (σ * Equiv.swap i j)) ≤ w σ i + w σ j := by
    intro σ i j
    rw [max_le_iff]
    constructor
    · have hi := hw0 σ i
      have hj := hw0 σ j
      linarith
    · have hdiff := zlog_swap_sum_diff g J0 σ i j
      dsimp only [f]
      rw [hdiff]
      have hgi := hg0 (σ i)
      have hgj := hg0 (σ j)
      by_cases hi : i ∈ J0 <;> by_cases hj : j ∈ J0
      · simp [w, hi, hj]
        exact add_nonneg hgi hgj
      · simp only [w, hi, hj, if_true, if_false]
        linarith
      · simp only [w, hi, hj, if_true, if_false]
        linarith
      · simp [w, hi, hj]
  let lam : ℝ := η / 8
  have hlam0 : 0 < lam := by dsimp only [lam]; positivity
  have hlam_le : lam ≤ 1 / 2 := by dsimp only [lam]; linarith
  have hmgf := theorem_3_1_perm_self_bounded_mgf hn f hf0 1 1 one_pos one_pos
    hjump w hw0 (fun σ => by rw [hw_sum_eq σ]; linarith) hw_jump lam hlam0
  have hμeq : (∑ σ : Equiv.Perm (Fin n), f σ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = μ := by
    rw [Fintype.card_perm, Fintype.card_fin]
    rw [div_eq_inv_mul]
    simpa [one_div, mul_comm] using hmean
  have hμnn : 0 ≤ μ := by
    dsimp only [μ]
    have hsum0 : 0 ≤ ∑ x : Fin n, g x :=
      Finset.sum_nonneg (fun x _ => hg0 x)
    have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ x : Fin n, g x :=
      mul_nonneg (by positivity) hsum0
    exact mul_nonneg (le_of_lt huR) h1
  have hμ_le_u : μ ≤ (u : ℝ) := by
    dsimp only [μ]
    have hsum_le : (∑ x : Fin n, g x) ≤ (n : ℝ) := by
      calc (∑ x : Fin n, g x) ≤ ∑ x : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum (fun x _ => hg1 x)
        _ = (n : ℝ) := by simp
    have h1 : (1 / (n : ℝ)) * ∑ x : Fin n, g x ≤ 1 := by
      rw [one_div, inv_mul_eq_div]
      exact (div_le_one hnR).mpr hsum_le
    nlinarith [le_of_lt huR, h1]
  have hexp_lam : Real.exp lam - 1 ≤ 2 * lam := by
    have habs := Real.abs_exp_sub_one_le (x := lam) (by
      rw [abs_of_pos hlam0]; linarith)
    have hpos : 0 ≤ Real.exp lam - 1 := by
      linarith [Real.add_one_le_exp lam]
    rw [abs_of_pos hlam0] at habs
    rw [abs_of_nonneg hpos] at habs
    exact habs
  have hexp_decay : 1 - 4 * lam ≤ Real.exp (-(2 * (Real.exp lam - 1))) := by
    have h1 := Real.add_one_le_exp (-(2 * (Real.exp lam - 1)))
    nlinarith
  have havgExp : (1 / (Nat.factorial n : ℝ)) *
      (∑ σ : Equiv.Perm (Fin n), Real.exp (-lam * f σ)) ≤
      Real.exp (-(lam * (1 - 4 * lam) * μ)) := by
    have hmgf' : (∑ σ : Equiv.Perm (Fin n), Real.exp (-lam * f σ)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        Real.exp (-(lam * Real.exp (-(2 * (Real.exp lam - 1))) * μ)) := by
      simpa [hμeq] using hmgf
    have hleft : (1 / (Nat.factorial n : ℝ)) *
        (∑ σ : Equiv.Perm (Fin n), Real.exp (-lam * f σ)) =
        (∑ σ : Equiv.Perm (Fin n), Real.exp (-lam * f σ)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      rw [Fintype.card_perm, Fintype.card_fin]
      ring
    rw [hleft]
    calc (∑ σ : Equiv.Perm (Fin n), Real.exp (-lam * f σ)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
        ≤ Real.exp (-(lam * Real.exp (-(2 * (Real.exp lam - 1))) * μ)) := hmgf'
      _ ≤ Real.exp (-(lam * (1 - 4 * lam) * μ)) := by
          apply Real.exp_le_exp.mpr
          have hcoef : lam * (1 - 4 * lam) ≤
              lam * Real.exp (-(2 * (Real.exp lam - 1))) :=
            mul_le_mul_of_nonneg_left hexp_decay (le_of_lt hlam0)
          have := mul_le_mul_of_nonneg_right hcoef hμnn
          linarith
  have hpoint : ∀ σ : Equiv.Perm (Fin n),
      (if f σ ≤ μ - η * (u : ℝ) then (1 : ℝ) else 0) ≤
        Real.exp (lam * (μ - η * (u : ℝ))) * Real.exp (-lam * f σ) := by
    intro σ
    split_ifs with h
    · rw [← Real.exp_add]
      have harg : lam * (μ - η * (u : ℝ)) + -lam * f σ =
          lam * (μ - η * (u : ℝ) - f σ) := by ring
      rw [harg]
      have hnonneg : 0 ≤ lam * (μ - η * (u : ℝ) - f σ) :=
        mul_nonneg (le_of_lt hlam0) (by linarith)
      have h1 : (1 : ℝ) ≤ Real.exp (lam * (μ - η * (u : ℝ) - f σ)) := by
        have := Real.exp_le_exp.mpr hnonneg
        simpa using this
      exact h1
    · positivity
  have hsum_ind : (1 / (Nat.factorial n : ℝ)) *
      (∑ σ : Equiv.Perm (Fin n),
        if f σ ≤ μ - η * (u : ℝ) then (1 : ℝ) else 0) ≤
      Real.exp (lam * (μ - η * (u : ℝ))) *
        ((1 / (Nat.factorial n : ℝ)) *
          ∑ σ : Equiv.Perm (Fin n), Real.exp (-lam * f σ)) := by
    have hsumle : (∑ σ : Equiv.Perm (Fin n),
        if f σ ≤ μ - η * (u : ℝ) then (1 : ℝ) else 0) ≤
        Real.exp (lam * (μ - η * (u : ℝ))) *
          ∑ σ : Equiv.Perm (Fin n), Real.exp (-lam * f σ) := by
      calc (∑ σ : Equiv.Perm (Fin n),
            if f σ ≤ μ - η * (u : ℝ) then (1 : ℝ) else 0)
          ≤ ∑ σ : Equiv.Perm (Fin n),
              (Real.exp (lam * (μ - η * (u : ℝ))) * Real.exp (-lam * f σ)) :=
              Finset.sum_le_sum (fun σ _ => hpoint σ)
        _ = Real.exp (lam * (μ - η * (u : ℝ))) *
              ∑ σ : Equiv.Perm (Fin n), Real.exp (-lam * f σ) := by
              rw [Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hsumle
      (by positivity : (0 : ℝ) ≤ 1 / (Nat.factorial n : ℝ))
    calc (1 / (Nat.factorial n : ℝ)) *
          (∑ σ : Equiv.Perm (Fin n),
            if f σ ≤ μ - η * (u : ℝ) then (1 : ℝ) else 0)
        ≤ (1 / (Nat.factorial n : ℝ)) *
            (Real.exp (lam * (μ - η * (u : ℝ))) *
              ∑ σ : Equiv.Perm (Fin n), Real.exp (-lam * f σ)) := this
      _ = Real.exp (lam * (μ - η * (u : ℝ))) *
            ((1 / (Nat.factorial n : ℝ)) *
              ∑ σ : Equiv.Perm (Fin n), Real.exp (-lam * f σ)) := by ring
  calc (1 / (Nat.factorial n : ℝ)) *
        (∑ σ : Equiv.Perm (Fin n),
          if (∑ i ∈ (Finset.univ.filter fun i : Fin n => i.val < u), g (σ i)) ≤
              (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, g x) - η * (u : ℝ)
            then (1 : ℝ) else 0)
      = (1 / (Nat.factorial n : ℝ)) *
        (∑ σ : Equiv.Perm (Fin n),
          if f σ ≤ μ - η * (u : ℝ) then (1 : ℝ) else 0) := rfl
    _ ≤ Real.exp (lam * (μ - η * (u : ℝ))) *
          ((1 / (Nat.factorial n : ℝ)) *
            ∑ σ : Equiv.Perm (Fin n), Real.exp (-lam * f σ)) := hsum_ind
    _ ≤ Real.exp (lam * (μ - η * (u : ℝ))) *
          Real.exp (-(lam * (1 - 4 * lam) * μ)) := by
        apply mul_le_mul_of_nonneg_left havgExp
        exact le_of_lt (Real.exp_pos _)
    _ = Real.exp (lam * (μ - η * (u : ℝ)) - lam * (1 - 4 * lam) * μ) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (-(η ^ 2 / 16) * (u : ℝ)) := by
        apply Real.exp_le_exp.mpr
        dsimp only [lam]
        have hstep : (η / 8) * (μ - η * (u : ℝ)) -
            (η / 8) * (1 - 4 * (η / 8)) * μ =
            -(η / 8) * η * (u : ℝ) + 4 * (η / 8) ^ 2 * μ := by ring
        rw [hstep]
        have h1 : 4 * (η / 8) ^ 2 * μ ≤ 4 * (η / 8) ^ 2 * (u : ℝ) :=
          mul_le_mul_of_nonneg_left hμ_le_u (by positivity)
        nlinarith [h1, sq_nonneg η]

lemma zlog_hoeffding_subset {n u : ℕ} (hn : 2 ≤ n) (hu1 : 1 ≤ u) (hun : u ≤ n)
    (g : Fin n → ℝ) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (η : ℝ) (hη0 : 0 < η) (hη : η ≤ 1 / 2) :
    (1 / (Nat.choose n u : ℝ)) *
      (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
        if (∑ x ∈ I, g x) ≤
            (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, g x) - η * (u : ℝ)
          then (1 : ℝ) else 0) ≤
      Real.exp (-(η ^ 2 / 16) * (u : ℝ)) := by
  classical
  let J0 : Finset (Fin n) := (Finset.univ.filter fun i : Fin n => i.val < u)
  have hJ0card : J0.card = u := zlog_filter_lt_card hun
  let F : Finset (Fin n) → ℝ := fun I =>
    if (∑ x ∈ I, g x) ≤
        (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, g x) - η * (u : ℝ)
      then (1 : ℝ) else 0
  have havg := avg_perm_image_eq_avg_subset J0 hJ0card F
  have hperm := zlog_hoeffding_perm hn hu1 hun g hg0 hg1 η hη0 hη
  have hleft : (1 / (Nat.factorial n : ℝ)) *
      (∑ σ : Equiv.Perm (Fin n), F (J0.image σ)) =
      (1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u, F I) := havg
  have hsum_eq : (∑ σ : Equiv.Perm (Fin n), F (J0.image σ)) =
      ∑ σ : Equiv.Perm (Fin n),
        if (∑ i ∈ J0, g (σ i)) ≤
            (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, g x) - η * (u : ℝ)
          then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro σ _
    dsimp only [F]
    have hsum_image : (∑ x ∈ J0.image σ, g x) = ∑ i ∈ J0, g (σ i) := by
      rw [Finset.sum_image (fun a _ b _ h => σ.injective h)]
    rw [hsum_image]
  rw [← hleft, hsum_eq]
  exact hperm


lemma zExp_im (a : ℝ) : (zExp a).im = Real.sin (2 * Real.pi * a) := by
  unfold zExp
  rw [Complex.exp_ofReal_mul_I_im]

noncomputable def zPhiAll (n : ℕ) (ξ : ℝ) : ℂ :=
  zPhi (Finset.univ : Finset (Fin n)) ξ

lemma zPhi_re {n : ℕ} (I : Finset (Fin n)) (ξ : ℝ) :
    (zPhi I ξ).re =
      ((I.card : ℝ)⁻¹) * ∑ x ∈ I, Real.cos (2 * Real.pi * (x.val : ℝ) * ξ) := by
  classical
  unfold zPhi
  have hinv : (((I.card : ℝ) : ℂ))⁻¹ = (((I.card : ℝ)⁻¹ : ℝ) : ℂ) := by
    by_cases h : (I.card : ℝ) = 0
    · simp [h]
    · rw [← Complex.ofReal_inv]
  rw [hinv, Complex.re_ofReal_mul]
  congr 1
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [zExp_re]
  ring_nf

lemma zPhi_im {n : ℕ} (I : Finset (Fin n)) (ξ : ℝ) :
    (zPhi I ξ).im =
      ((I.card : ℝ)⁻¹) * ∑ x ∈ I, Real.sin (2 * Real.pi * (x.val : ℝ) * ξ) := by
  classical
  unfold zPhi
  have hinv : (((I.card : ℝ) : ℂ))⁻¹ = (((I.card : ℝ)⁻¹ : ℝ) : ℂ) := by
    by_cases h : (I.card : ℝ) = 0
    · simp [h]
    · rw [← Complex.ofReal_inv]
  rw [hinv, Complex.im_ofReal_mul]
  congr 1
  rw [Complex.im_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [zExp_im]
  ring_nf

def zGoodSubset (n : ℕ) (I : Finset (Fin n)) : Prop :=
  ∀ ξ : ℝ, ‖zPhi I ξ - zPhiAll n ξ‖ ≤ 0.15

lemma zlog_subset_concentration {n u : ℕ} (hn : 2 ≤ n) (hu1 : 1 ≤ u) (hun : u ≤ n)
    (h : Fin n → ℝ) (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    (1 / (Nat.choose n u : ℝ)) *
      (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
        if (∑ x ∈ I, h x) ≤
            (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h x) - (49 / 1000) * (u : ℝ)
          then (1 : ℝ) else 0) ≤
      Real.exp (-(u : ℝ) / 7000) := by
  have hη0 : (0 : ℝ) < 49 / 1000 := by norm_num
  have hη : (49 / 1000 : ℝ) ≤ 1 / 2 := by norm_num
  have hbase := zlog_hoeffding_subset hn hu1 hun h hh0 hh1 (49 / 1000) hη0 hη
  refine le_trans hbase (Real.exp_le_exp.mpr ?_)
  have hcoef : (1 / 7000 : ℝ) ≤ (49 / 1000 : ℝ) ^ 2 / 16 := by norm_num
  have huR : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
  nlinarith

lemma zlog_if01_nonneg (P : Prop) [Decidable P] :
    0 ≤ (if P then (1 : ℝ) else 0) := by
  split_ifs <;> norm_num

set_option maxHeartbeats 4000000 in
lemma zlog_complex_point_bound {n u : ℕ} (hn : 2 ≤ n) (hu1 : 1 ≤ u) (hun : u ≤ n)
    (ξ : ℝ) :
    (1 / (Nat.choose n u : ℝ)) *
      (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
        if ‖zPhi I ξ - zPhiAll n ξ‖ ≥ 0.14 then (1 : ℝ) else 0) ≤
      4 * Real.exp (-(u : ℝ) / 7000) := by
  classical
  have hnpos : 0 < n := by omega
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  let c : Fin n → ℝ := fun x => Real.cos (2 * Real.pi * (x.val : ℝ) * ξ)
  let s : Fin n → ℝ := fun x => Real.sin (2 * Real.pi * (x.val : ℝ) * ξ)
  let h1 : Fin n → ℝ := fun x => (1 + c x) / 2
  let h2 : Fin n → ℝ := fun x => (1 - c x) / 2
  let h3 : Fin n → ℝ := fun x => (1 + s x) / 2
  let h4 : Fin n → ℝ := fun x => (1 - s x) / 2
  have hc_low : ∀ x : Fin n, -1 ≤ c x := fun x => by
    dsimp [c]; exact Real.neg_one_le_cos _
  have hc_up : ∀ x : Fin n, c x ≤ 1 := fun x => by
    dsimp [c]; exact Real.cos_le_one _
  have hs_low : ∀ x : Fin n, -1 ≤ s x := fun x => by
    dsimp [s]; exact Real.neg_one_le_sin _
  have hs_up : ∀ x : Fin n, s x ≤ 1 := fun x => by
    dsimp [s]; exact Real.sin_le_one _
  have hh10 : ∀ x : Fin n, 0 ≤ h1 x := fun x => by
    dsimp [h1]; linarith [hc_low x]
  have hh11 : ∀ x : Fin n, h1 x ≤ 1 := fun x => by
    dsimp [h1]; linarith [hc_up x]
  have hh20 : ∀ x : Fin n, 0 ≤ h2 x := fun x => by
    dsimp [h2]; linarith [hc_up x]
  have hh21 : ∀ x : Fin n, h2 x ≤ 1 := fun x => by
    dsimp [h2]; linarith [hc_low x]
  have hh30 : ∀ x : Fin n, 0 ≤ h3 x := fun x => by
    dsimp [h3]; linarith [hs_low x]
  have hh31 : ∀ x : Fin n, h3 x ≤ 1 := fun x => by
    dsimp [h3]; linarith [hs_up x]
  have hh40 : ∀ x : Fin n, 0 ≤ h4 x := fun x => by
    dsimp [h4]; linarith [hs_up x]
  have hh41 : ∀ x : Fin n, h4 x ≤ 1 := fun x => by
    dsimp [h4]; linarith [hs_low x]
  let ind1 : Finset (Fin n) → ℝ := fun I =>
    if (∑ x ∈ I, h1 x) ≤
        (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h1 x) - (49 / 1000) * (u : ℝ)
      then 1 else 0
  let ind2 : Finset (Fin n) → ℝ := fun I =>
    if (∑ x ∈ I, h2 x) ≤
        (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h2 x) - (49 / 1000) * (u : ℝ)
      then 1 else 0
  let ind3 : Finset (Fin n) → ℝ := fun I =>
    if (∑ x ∈ I, h3 x) ≤
        (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h3 x) - (49 / 1000) * (u : ℝ)
      then 1 else 0
  let ind4 : Finset (Fin n) → ℝ := fun I =>
    if (∑ x ∈ I, h4 x) ≤
        (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h4 x) - (49 / 1000) * (u : ℝ)
      then 1 else 0
  have hc1b := zlog_subset_concentration hn hu1 hun h1 hh10 hh11
  have hc2b := zlog_subset_concentration hn hu1 hun h2 hh20 hh21
  have hc3b := zlog_subset_concentration hn hu1 hun h3 hh30 hh31
  have hc4b := zlog_subset_concentration hn hu1 hun h4 hh40 hh41
  -- pointwise union bound
  have hsum_h1_I : ∀ I : Finset (Fin n), I.card = u →
      (∑ x ∈ I, h1 x) = (u : ℝ) / 2 + (1 / 2) * ∑ x ∈ I, c x := by
    intro I hI
    have hterm : ∀ x ∈ I, h1 x = (1 : ℝ) / 2 + (1 / 2) * c x := by
      intro x _; dsimp [h1]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, hI]
    rw [Finset.mul_sum]
    ring
  have hsum_h1_all : (∑ x : Fin n, h1 x) = (n : ℝ) / 2 + (1 / 2) * ∑ x : Fin n, c x := by
    have hterm : ∀ x ∈ (Finset.univ : Finset (Fin n)),
        h1 x = (1 : ℝ) / 2 + (1 / 2) * c x := by
      intro x _; dsimp [h1]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [Finset.mul_sum]
    ring
  have hsum_h2_I : ∀ I : Finset (Fin n), I.card = u →
      (∑ x ∈ I, h2 x) = (u : ℝ) / 2 - (1 / 2) * ∑ x ∈ I, c x := by
    intro I hI
    have hterm : ∀ x ∈ I, h2 x = (1 : ℝ) / 2 - (1 / 2) * c x := by
      intro x _; dsimp [h2]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, hI]
    rw [Finset.mul_sum]
    ring
  have hsum_h2_all : (∑ x : Fin n, h2 x) = (n : ℝ) / 2 - (1 / 2) * ∑ x : Fin n, c x := by
    have hterm : ∀ x ∈ (Finset.univ : Finset (Fin n)),
        h2 x = (1 : ℝ) / 2 - (1 / 2) * c x := by
      intro x _; dsimp [h2]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [Finset.mul_sum]
    ring
  have hsum_h3_I : ∀ I : Finset (Fin n), I.card = u →
      (∑ x ∈ I, h3 x) = (u : ℝ) / 2 + (1 / 2) * ∑ x ∈ I, s x := by
    intro I hI
    have hterm : ∀ x ∈ I, h3 x = (1 : ℝ) / 2 + (1 / 2) * s x := by
      intro x _; dsimp [h3]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, hI]
    rw [Finset.mul_sum]
    ring
  have hsum_h3_all : (∑ x : Fin n, h3 x) = (n : ℝ) / 2 + (1 / 2) * ∑ x : Fin n, s x := by
    have hterm : ∀ x ∈ (Finset.univ : Finset (Fin n)),
        h3 x = (1 : ℝ) / 2 + (1 / 2) * s x := by
      intro x _; dsimp [h3]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [Finset.mul_sum]
    ring
  have hsum_h4_I : ∀ I : Finset (Fin n), I.card = u →
      (∑ x ∈ I, h4 x) = (u : ℝ) / 2 - (1 / 2) * ∑ x ∈ I, s x := by
    intro I hI
    have hterm : ∀ x ∈ I, h4 x = (1 : ℝ) / 2 - (1 / 2) * s x := by
      intro x _; dsimp [h4]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, hI]
    rw [Finset.mul_sum]
    ring
  have hsum_h4_all : (∑ x : Fin n, h4 x) = (n : ℝ) / 2 - (1 / 2) * ∑ x : Fin n, s x := by
    have hterm : ∀ x ∈ (Finset.univ : Finset (Fin n)),
        h4 x = (1 : ℝ) / 2 - (1 / 2) * s x := by
      intro x _; dsimp [h4]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [Finset.mul_sum]
    ring
  have hreI : ∀ I : Finset (Fin n), I.card = u →
      (zPhi I ξ).re = (u : ℝ)⁻¹ * ∑ x ∈ I, c x := by
    intro I hI
    rw [zPhi_re, hI]
  have hreAll : (zPhiAll n ξ).re = (n : ℝ)⁻¹ * ∑ x : Fin n, c x := by
    unfold zPhiAll
    rw [zPhi_re]
    simp only [Finset.card_univ, Fintype.card_fin, c]
  have himI : ∀ I : Finset (Fin n), I.card = u →
      (zPhi I ξ).im = (u : ℝ)⁻¹ * ∑ x ∈ I, s x := by
    intro I hI
    rw [zPhi_im, hI]
  have himAll : (zPhiAll n ξ).im = (n : ℝ)⁻¹ * ∑ x : Fin n, s x := by
    unfold zPhiAll
    rw [zPhi_im]
    simp only [Finset.card_univ, Fintype.card_fin, s]
  have hpoint : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
      (if ‖zPhi I ξ - zPhiAll n ξ‖ ≥ 0.14 then (1 : ℝ) else 0) ≤
        ind1 I + ind2 I + ind3 I + ind4 I := by
    intro I hIpow
    have hI : I.card = u := (Finset.mem_powersetCard.mp hIpow).2
    split_ifs with hbad
    · let z : ℂ := zPhi I ξ - zPhiAll n ξ
      have hznorm : (0.14 : ℝ) ≤ ‖z‖ := hbad
      have hzsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have hdir : z.re ≤ -(49 / 500) ∨ (49 / 500) ≤ z.re ∨
          z.im ≤ -(49 / 500) ∨ (49 / 500) ≤ z.im := by
        by_contra h
        push Not at h
        obtain ⟨hx1, hx2, hy1, hy2⟩ := h
        have hx2' : z.re ^ 2 < (49 / 500 : ℝ) ^ 2 := by
          nlinarith
        have hy2' : z.im ^ 2 < (49 / 500 : ℝ) ^ 2 := by
          nlinarith
        have hnorm2 : (0.14 : ℝ) ^ 2 ≤ ‖z‖ ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.14) hznorm 2
          nlinarith
        norm_num at hnorm2
        nlinarith
      have hdr : z.re = (zPhi I ξ).re - (zPhiAll n ξ).re := Complex.sub_re _ _
      have hdi : z.im = (zPhi I ξ).im - (zPhiAll n ξ).im := Complex.sub_im _ _
      have hside1 : (∑ x ∈ I, h1 x) -
          (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h1 x) =
          ((u : ℝ) / 2) * ((zPhi I ξ).re - (zPhiAll n ξ).re) := by
        rw [hsum_h1_I I hI, hsum_h1_all, hreI I hI, hreAll]
        field_simp [huR.ne', hnR.ne']
        ring
      have hside2 : (∑ x ∈ I, h2 x) -
          (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h2 x) =
          -(((u : ℝ) / 2) * ((zPhi I ξ).re - (zPhiAll n ξ).re)) := by
        rw [hsum_h2_I I hI, hsum_h2_all, hreI I hI, hreAll]
        field_simp [huR.ne', hnR.ne']
        ring
      have hside3 : (∑ x ∈ I, h3 x) -
          (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h3 x) =
          ((u : ℝ) / 2) * ((zPhi I ξ).im - (zPhiAll n ξ).im) := by
        rw [hsum_h3_I I hI, hsum_h3_all, himI I hI, himAll]
        field_simp [huR.ne', hnR.ne']
        ring
      have hside4 : (∑ x ∈ I, h4 x) -
          (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h4 x) =
          -(((u : ℝ) / 2) * ((zPhi I ξ).im - (zPhiAll n ξ).im)) := by
        rw [hsum_h4_I I hI, hsum_h4_all, himI I hI, himAll]
        field_simp [huR.ne', hnR.ne']
        ring
      have hone : (1 : ℝ) ≤ ind1 I + ind2 I + ind3 I + ind4 I := by
        rcases hdir with hx | hx | hy | hy
        · have hev : (∑ x ∈ I, h1 x) ≤
              (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h1 x) - (49 / 1000) * (u : ℝ) := by
            have h1' : (∑ x ∈ I, h1 x) -
                (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h1 x) ≤ -(49 / 1000) * (u : ℝ) := by
              rw [hside1]
              have hz' : (zPhi I ξ).re - (zPhiAll n ξ).re ≤ -(49 / 500) := by
                rw [← hdr]; exact hx
              nlinarith [huR]
            linarith
          have hi1 : ind1 I = 1 := by dsimp [ind1]; rw [if_pos hev]
          have hi2 : 0 ≤ ind2 I := by dsimp only [ind2]; exact zlog_if01_nonneg _
          have hi3 : 0 ≤ ind3 I := by dsimp only [ind3]; exact zlog_if01_nonneg _
          have hi4 : 0 ≤ ind4 I := by dsimp only [ind4]; exact zlog_if01_nonneg _
          linarith
        · have hev : (∑ x ∈ I, h2 x) ≤
              (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h2 x) - (49 / 1000) * (u : ℝ) := by
            have h1' : (∑ x ∈ I, h2 x) -
                (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h2 x) ≤ -(49 / 1000) * (u : ℝ) := by
              rw [hside2]
              have hz' : (49 / 500) ≤ (zPhi I ξ).re - (zPhiAll n ξ).re := by
                rw [← hdr]; exact hx
              nlinarith [huR]
            linarith
          have hi2 : ind2 I = 1 := by dsimp [ind2]; rw [if_pos hev]
          have hi1 : 0 ≤ ind1 I := by dsimp only [ind1]; exact zlog_if01_nonneg _
          have hi3 : 0 ≤ ind3 I := by dsimp only [ind3]; exact zlog_if01_nonneg _
          have hi4 : 0 ≤ ind4 I := by dsimp only [ind4]; exact zlog_if01_nonneg _
          linarith
        · have hev : (∑ x ∈ I, h3 x) ≤
              (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h3 x) - (49 / 1000) * (u : ℝ) := by
            have h1' : (∑ x ∈ I, h3 x) -
                (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h3 x) ≤ -(49 / 1000) * (u : ℝ) := by
              rw [hside3]
              have hz' : (zPhi I ξ).im - (zPhiAll n ξ).im ≤ -(49 / 500) := by
                rw [← hdi]; exact hy
              nlinarith [huR]
            linarith
          have hi3 : ind3 I = 1 := by dsimp [ind3]; rw [if_pos hev]
          have hi1 : 0 ≤ ind1 I := by dsimp only [ind1]; exact zlog_if01_nonneg _
          have hi2 : 0 ≤ ind2 I := by dsimp only [ind2]; exact zlog_if01_nonneg _
          have hi4 : 0 ≤ ind4 I := by dsimp only [ind4]; exact zlog_if01_nonneg _
          linarith
        · have hev : (∑ x ∈ I, h4 x) ≤
              (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h4 x) - (49 / 1000) * (u : ℝ) := by
            have h1' : (∑ x ∈ I, h4 x) -
                (u : ℝ) * ((1 / (n : ℝ)) * ∑ x : Fin n, h4 x) ≤ -(49 / 1000) * (u : ℝ) := by
              rw [hside4]
              have hz' : (49 / 500) ≤ (zPhi I ξ).im - (zPhiAll n ξ).im := by
                rw [← hdi]; exact hy
              nlinarith [huR]
            linarith
          have hi4 : ind4 I = 1 := by dsimp [ind4]; rw [if_pos hev]
          have hi1 : 0 ≤ ind1 I := by dsimp only [ind1]; exact zlog_if01_nonneg _
          have hi2 : 0 ≤ ind2 I := by dsimp only [ind2]; exact zlog_if01_nonneg _
          have hi3 : 0 ≤ ind3 I := by dsimp only [ind3]; exact zlog_if01_nonneg _
          linarith
      linarith
    · have hi1 : 0 ≤ ind1 I := by dsimp only [ind1]; exact zlog_if01_nonneg _
      have hi2 : 0 ≤ ind2 I := by dsimp only [ind2]; exact zlog_if01_nonneg _
      have hi3 : 0 ≤ ind3 I := by dsimp only [ind3]; exact zlog_if01_nonneg _
      have hi4 : 0 ≤ ind4 I := by dsimp only [ind4]; exact zlog_if01_nonneg _
      linarith
  -- average
  let S := (Finset.univ : Finset (Fin n)).powersetCard u
  have hchoose_pos : (0 : ℝ) < (Nat.choose n u : ℝ) := by
    have hle : u ≤ n := hun
    exact_mod_cast Nat.choose_pos hle
  have h1avg : (1 / (Nat.choose n u : ℝ)) * ∑ I ∈ S, ind1 I ≤
      Real.exp (-(u : ℝ) / 7000) := by
    simpa [S, ind1] using hc1b
  have h2avg : (1 / (Nat.choose n u : ℝ)) * ∑ I ∈ S, ind2 I ≤
      Real.exp (-(u : ℝ) / 7000) := by
    simpa [S, ind2] using hc2b
  have h3avg : (1 / (Nat.choose n u : ℝ)) * ∑ I ∈ S, ind3 I ≤
      Real.exp (-(u : ℝ) / 7000) := by
    simpa [S, ind3] using hc3b
  have h4avg : (1 / (Nat.choose n u : ℝ)) * ∑ I ∈ S, ind4 I ≤
      Real.exp (-(u : ℝ) / 7000) := by
    simpa [S, ind4] using hc4b
  have hsum_avg : (1 / (Nat.choose n u : ℝ)) *
      ∑ I ∈ S, (ind1 I + ind2 I + ind3 I + ind4 I) ≤
      4 * Real.exp (-(u : ℝ) / 7000) := by
    have hsum_split : ∑ I ∈ S, (ind1 I + ind2 I + ind3 I + ind4 I) =
        (∑ I ∈ S, ind1 I) + (∑ I ∈ S, ind2 I) +
          (∑ I ∈ S, ind3 I) + (∑ I ∈ S, ind4 I) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsum_split, mul_add, mul_add, mul_add]
    linarith
  calc (1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ S,
          if ‖zPhi I ξ - zPhiAll n ξ‖ ≥ 0.14 then (1 : ℝ) else 0)
      ≤ (1 / (Nat.choose n u : ℝ)) *
          ∑ I ∈ S, (ind1 I + ind2 I + ind3 I + ind4 I) := by
        apply mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun I hI => hpoint I hI))
          (by positivity : (0 : ℝ) ≤ 1 / (Nat.choose n u : ℝ))
    _ ≤ 4 * Real.exp (-(u : ℝ) / 7000) := hsum_avg


lemma zExp_nat_mul (a : ℝ) (k : ℕ) : zExp ((k : ℝ) * a) = (zExp a) ^ k := by
  induction k with
  | zero => simp [zExp_zero]
  | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, zExp_add, ih, pow_succ]

noncomputable def zNet (n : ℕ) (j : Fin (630 * n)) : ℝ :=
  (j.val : ℝ) / (630 * (n : ℝ))

lemma zlog_net_approx {n : ℕ} (hn : 1 ≤ n) (ξ : ℝ) :
    ∃ (j : Fin (630 * n)) (m : ℤ),
      |ξ - zNet n j - (m : ℝ)| ≤ 1 / (1260 * (n : ℝ)) := by
  classical
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let M : ℕ := 630 * n
  have hMpos : 0 < M := by dsimp [M]; omega
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hMcast : (630 : ℝ) * (n : ℝ) = (M : ℝ) := by dsimp [M]; push_cast; ring
  have h2M : (2 : ℝ) * (M : ℝ) = 1260 * (n : ℝ) := by
    dsimp [M]; push_cast; ring
  let m0 : ℤ := Int.floor ξ
  let t : ℝ := ξ - (m0 : ℝ)
  have ht0 : 0 ≤ t := by dsimp [t, m0]; exact Int.fract_nonneg ξ
  have ht1 : t < 1 := by
    dsimp [t, m0]
    exact Int.fract_lt_one ξ
  let kZ : ℤ := round (t * (M : ℝ))
  have hkbd : |t * (M : ℝ) - (kZ : ℝ)| ≤ 1 / 2 := by
    dsimp [kZ]; exact abs_sub_round (t * (M : ℝ))
  have hk_nonneg : (0 : ℤ) ≤ kZ := by
    by_contra h
    have hle : kZ ≤ -1 := by omega
    have hcast : ((kZ : ℝ)) ≤ -1 := by exact_mod_cast hle
    have htm : 0 ≤ t * (M : ℝ) := mul_nonneg ht0 (le_of_lt hMR)
    rw [abs_le] at hkbd
    linarith [hkbd.2]
  have hk_le : kZ ≤ (M : ℤ) := by
    by_contra h
    have hge : (M : ℤ) + 1 ≤ kZ := by omega
    have hcast : ((M : ℝ) + 1) ≤ (kZ : ℝ) := by exact_mod_cast hge
    have htm : t * (M : ℝ) < (M : ℝ) := by
      have := mul_lt_mul_of_pos_right ht1 hMR
      simpa using this
    rw [abs_le] at hkbd
    linarith [hkbd.2]
  have hbound : (1 / 2) / (M : ℝ) = 1 / (1260 * (n : ℝ)) := by
    rw [← h2M]; field_simp [hMR.ne']
  by_cases hkM : kZ = (M : ℤ)
  · refine ⟨⟨0, hMpos⟩, m0 + 1, ?_⟩
    have hkabs : |t * (M : ℝ) - (M : ℝ)| ≤ 1 / 2 := by
      have hkM' : ((kZ : ℝ)) = (M : ℝ) := by exact_mod_cast hkM
      rwa [hkM'] at hkbd
    have hdiff : ξ - zNet n ⟨0, hMpos⟩ - (((m0 + 1 : ℤ) : ℝ)) = t - 1 := by
      dsimp [zNet, t]
      simp
      ring
    have ht1' : t - 1 = (t * (M : ℝ) - (M : ℝ)) / (M : ℝ) := by
      field_simp [hMR.ne']
    rw [hdiff, ht1', abs_div, abs_of_pos hMR]
    calc |t * (M : ℝ) - (M : ℝ)| / (M : ℝ)
        ≤ (1 / 2) / (M : ℝ) :=
          div_le_div_of_nonneg_right hkabs (le_of_lt hMR)
      _ = 1 / (1260 * (n : ℝ)) := hbound
  · have hklt : kZ < (M : ℤ) := lt_of_le_of_ne hk_le hkM
    let jn : ℕ := kZ.toNat
    have hjn_le : jn < M := by
      dsimp [jn]
      omega
    have hjn_cast : (jn : ℤ) = kZ := by
      dsimp [jn]
      exact Int.toNat_of_nonneg hk_nonneg
    refine ⟨⟨jn, hjn_le⟩, m0, ?_⟩
    have hjnR : (jn : ℝ) = (kZ : ℝ) := by exact_mod_cast hjn_cast
    have hdiff : ξ - zNet n ⟨jn, hjn_le⟩ - (m0 : ℝ) =
        (t * (M : ℝ) - (kZ : ℝ)) / (M : ℝ) := by
      dsimp [zNet, t]
      rw [hjnR, hMcast]
      field_simp [hMR.ne']
      ring
    rw [hdiff, abs_div, abs_of_pos hMR]
    calc |t * (M : ℝ) - (kZ : ℝ)| / (M : ℝ)
        ≤ (1 / 2) / (M : ℝ) :=
          div_le_div_of_nonneg_right hkbd (le_of_lt hMR)
      _ = 1 / (1260 * (n : ℝ)) := hbound

lemma zlog_phi_lipschitz {n : ℕ} (I : Finset (Fin n)) (ξ ξ' δ : ℝ)
    (hδ : |ξ - ξ'| ≤ δ) :
    ‖zPhi I ξ - zPhi I ξ'‖ ≤ 2 * Real.pi * (n : ℝ) * δ := by
  classical
  by_cases hI0 : I.card = 0
  · have hIempty : I = ∅ := Finset.card_eq_zero.mp hI0
    subst hIempty
    have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) hδ
    simp [zPhi]
    positivity
  · have hIpos : 0 < I.card := Nat.pos_of_ne_zero hI0
    have hIR : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast hIpos
    have hnpos : 0 < n := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hIpos
      exact lt_of_le_of_lt (Nat.zero_le _) x.isLt
    have hnR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt hnpos)
    have hdiff : zPhi I ξ - zPhi I ξ' =
        (((I.card : ℝ) : ℂ))⁻¹ *
          ∑ x ∈ I, (zExp ((x.val : ℝ) * ξ) - zExp ((x.val : ℝ) * ξ')) := by
      unfold zPhi
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hIR]
    have hterm : ∀ x ∈ I,
        ‖zExp ((x.val : ℝ) * ξ) - zExp ((x.val : ℝ) * ξ')‖ ≤
          2 * Real.pi * (n : ℝ) * δ := by
      intro x _
      have h1 := zlog_exp_sub_le ((x.val : ℝ) * ξ) ((x.val : ℝ) * ξ')
      have harg : (x.val : ℝ) * ξ - (x.val : ℝ) * ξ' =
          (x.val : ℝ) * (ξ - ξ') := by ring
      rw [harg] at h1
      have hxnn : 0 ≤ (x.val : ℝ) := Nat.cast_nonneg _
      have hxle : (x.val : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_of_lt x.isLt)
      have hxabs : |(x.val : ℝ)| = (x.val : ℝ) := abs_of_nonneg hxnn
      have hpi : 0 ≤ 2 * Real.pi := by positivity
      calc ‖zExp ((x.val : ℝ) * ξ) - zExp ((x.val : ℝ) * ξ')‖
          ≤ |2 * Real.pi * ((x.val : ℝ) * (ξ - ξ'))| := h1
        _ = 2 * Real.pi * (x.val : ℝ) * |ξ - ξ'| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, hxabs,
              Nat.abs_ofNat]
            ring
        _ = 2 * Real.pi * ((x.val : ℝ) * |ξ - ξ'|) := by ring
        _ ≤ 2 * Real.pi * ((n : ℝ) * δ) := by
            apply mul_le_mul_of_nonneg_left _ hpi
            exact mul_le_mul hxle hδ (abs_nonneg _) hnR
        _ = 2 * Real.pi * (n : ℝ) * δ := by ring
    have hsum_le : ‖∑ x ∈ I, (zExp ((x.val : ℝ) * ξ) - zExp ((x.val : ℝ) * ξ'))‖ ≤
        (I.card : ℝ) * (2 * Real.pi * (n : ℝ) * δ) := by
      calc ‖∑ x ∈ I, (zExp ((x.val : ℝ) * ξ) - zExp ((x.val : ℝ) * ξ'))‖
          ≤ ∑ x ∈ I, ‖zExp ((x.val : ℝ) * ξ) - zExp ((x.val : ℝ) * ξ')‖ :=
            norm_sum_le _ _
        _ ≤ ∑ x ∈ I, (2 * Real.pi * (n : ℝ) * δ) :=
            Finset.sum_le_sum hterm
        _ = (I.card : ℝ) * (2 * Real.pi * (n : ℝ) * δ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc (I.card : ℝ)⁻¹ *
          ‖∑ x ∈ I, (zExp ((x.val : ℝ) * ξ) - zExp ((x.val : ℝ) * ξ'))‖
        ≤ (I.card : ℝ)⁻¹ * ((I.card : ℝ) * (2 * Real.pi * (n : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * Real.pi * (n : ℝ) * δ := by
          field_simp [hIR.ne']

lemma zlog_not_good_net {n u : ℕ} (hn : 2 ≤ n) (_hun : u ≤ n)
    (I : Finset (Fin n)) (_hI : I.card = u) (hbad : ¬ zGoodSubset n I) :
    ∃ j : Fin (630 * n),
      ‖zPhi I (zNet n j) - zPhiAll n (zNet n j)‖ ≥ 0.14 := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  unfold zGoodSubset at hbad
  push Not at hbad
  obtain ⟨ξ, hξ⟩ := hbad
  obtain ⟨j, m, hm⟩ := zlog_net_approx hn1 ξ
  let ξ' : ℝ := zNet n j
  let δ : ℝ := ξ - ξ' - (m : ℝ)
  have hδabs : |δ| ≤ 1 / (1260 * (n : ℝ)) := by simpa [δ, ξ'] using hm
  have hperI : zPhi I ξ = zPhi I (ξ' + δ) := by
    have harg : ξ = (ξ' + δ) + (m : ℝ) := by dsimp [δ]; ring
    rw [harg, zPhi_add_int]
  have hperA : zPhiAll n ξ = zPhiAll n (ξ' + δ) := by
    unfold zPhiAll
    have harg : ξ = (ξ' + δ) + (m : ℝ) := by dsimp [δ]; ring
    rw [harg, zPhi_add_int]
  have hlipI : ‖zPhi I (ξ' + δ) - zPhi I ξ'‖ ≤ Real.pi / 630 := by
    have h := zlog_phi_lipschitz I (ξ' + δ) ξ' |δ| (by
      rw [show (ξ' + δ) - ξ' = δ by ring])
    have hbound : 2 * Real.pi * (n : ℝ) * |δ| ≤ Real.pi / 630 := by
      have h1 : 2 * Real.pi * (n : ℝ) * |δ| ≤
          2 * Real.pi * (n : ℝ) * (1 / (1260 * (n : ℝ))) := by
        apply mul_le_mul_of_nonneg_left hδabs
        positivity
      have h2 : 2 * Real.pi * (n : ℝ) * (1 / (1260 * (n : ℝ))) =
          Real.pi / 630 := by
        field_simp [hnR.ne']
        ring
      rwa [h2] at h1
    exact le_trans h hbound
  have hlipA : ‖zPhiAll n (ξ' + δ) - zPhiAll n ξ'‖ ≤ Real.pi / 630 := by
    have h := zlog_phi_lipschitz (Finset.univ : Finset (Fin n)) (ξ' + δ) ξ' |δ| (by
      rw [show (ξ' + δ) - ξ' = δ by ring])
    have hncard : (Finset.univ : Finset (Fin n)).card = n := by simp
    have hbound : 2 * Real.pi * (n : ℝ) * |δ| ≤ Real.pi / 630 := by
      have h1 : 2 * Real.pi * (n : ℝ) * |δ| ≤
          2 * Real.pi * (n : ℝ) * (1 / (1260 * (n : ℝ))) := by
        apply mul_le_mul_of_nonneg_left hδabs
        positivity
      have h2 : 2 * Real.pi * (n : ℝ) * (1 / (1260 * (n : ℝ))) =
          Real.pi / 630 := by
        field_simp [hnR.ne']
        ring
      rwa [h2] at h1
    exact le_trans h hbound
  have htri : ‖zPhi I ξ - zPhiAll n ξ‖ ≤
      ‖zPhi I ξ' - zPhiAll n ξ'‖ + Real.pi / 315 := by
    have hlipA' : ‖zPhiAll n ξ' - zPhiAll n (ξ' + δ)‖ ≤ Real.pi / 630 := by
      rw [norm_sub_rev]
      exact hlipA
    rw [hperI, hperA]
    calc ‖zPhi I (ξ' + δ) - zPhiAll n (ξ' + δ)‖
        = ‖(zPhi I (ξ' + δ) - zPhi I ξ') +
              (zPhi I ξ' - zPhiAll n ξ') +
              (zPhiAll n ξ' - zPhiAll n (ξ' + δ))‖ := by
            congr 1; ring
      _ ≤ ‖(zPhi I (ξ' + δ) - zPhi I ξ') +
              (zPhi I ξ' - zPhiAll n ξ')‖ +
            ‖zPhiAll n ξ' - zPhiAll n (ξ' + δ)‖ := norm_add_le _ _
      _ ≤ (‖zPhi I (ξ' + δ) - zPhi I ξ'‖ +
              ‖zPhi I ξ' - zPhiAll n ξ'‖) +
            ‖zPhiAll n ξ' - zPhiAll n (ξ' + δ)‖ := by
            have h := norm_add_le (zPhi I (ξ' + δ) - zPhi I ξ')
              (zPhi I ξ' - zPhiAll n ξ')
            linarith
      _ ≤ Real.pi / 630 + ‖zPhi I ξ' - zPhiAll n ξ'‖ + Real.pi / 630 := by
            linarith [hlipI, hlipA']
      _ = ‖zPhi I ξ' - zPhiAll n ξ'‖ + Real.pi / 315 := by ring
  have hnet_small : Real.pi / 315 < 0.01 := by
    have hp := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  refine ⟨j, ?_⟩
  have hcr : 0.15 < ‖zPhi I ξ' - zPhiAll n ξ'‖ + Real.pi / 315 := by linarith
  have : 0.14 < ‖zPhi I ξ' - zPhiAll n ξ'‖ := by linarith
  exact le_of_lt this

set_option maxHeartbeats 2000000 in
lemma zlog_good_failure_avg {n u : ℕ} (hn : 2 ≤ n) (hu1 : 1 ≤ u) (hun : u ≤ n) :
    (1 / (Nat.choose n u : ℝ)) *
      (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
        if ¬ zGoodSubset n I then (1 : ℝ) else 0) ≤
      2520 * (n : ℝ) * Real.exp (-(u : ℝ) / 7000) := by
  classical
  let S := (Finset.univ : Finset (Fin n)).powersetCard u
  have hchoose_pos : (0 : ℝ) < (Nat.choose n u : ℝ) := by
    exact_mod_cast Nat.choose_pos hun
  have hpoint : ∀ I ∈ S,
      (if ¬ zGoodSubset n I then (1 : ℝ) else 0) ≤
        ∑ j : Fin (630 * n),
          if ‖zPhi I (zNet n j) - zPhiAll n (zNet n j)‖ ≥ 0.14 then (1 : ℝ) else 0 := by
    intro I hIS
    by_cases hgood : zGoodSubset n I
    · simp only [hgood, not_true, if_false]
      exact Finset.sum_nonneg (fun j _ => zlog_if01_nonneg _)
    · have hI : I.card = u := (Finset.mem_powersetCard.mp hIS).2
      have hbad : ¬ zGoodSubset n I := hgood
      simp only [hbad, not_false_eq_true, if_true]
      obtain ⟨j0, hj0⟩ := zlog_not_good_net hn hun I hI hbad
      have hsingle : (if ‖zPhi I (zNet n j0) - zPhiAll n (zNet n j0)‖ ≥ 0.14
          then (1 : ℝ) else 0) = 1 := if_pos hj0
      calc (1 : ℝ) = (if ‖zPhi I (zNet n j0) - zPhiAll n (zNet n j0)‖ ≥ 0.14
            then (1 : ℝ) else 0) := hsingle.symm
        _ ≤ ∑ j : Fin (630 * n),
              if ‖zPhi I (zNet n j) - zPhiAll n (zNet n j)‖ ≥ 0.14
                then (1 : ℝ) else 0 :=
              Finset.single_le_sum (f := fun j : Fin (630 * n) =>
                if ‖zPhi I (zNet n j) - zPhiAll n (zNet n j)‖ ≥ 0.14
                  then (1 : ℝ) else 0)
                (fun j _ => zlog_if01_nonneg _) (Finset.mem_univ j0)
  have hswap : (∑ I ∈ S, ∑ j : Fin (630 * n),
        if ‖zPhi I (zNet n j) - zPhiAll n (zNet n j)‖ ≥ 0.14 then (1 : ℝ) else 0) =
      ∑ j : Fin (630 * n), ∑ I ∈ S,
        if ‖zPhi I (zNet n j) - zPhiAll n (zNet n j)‖ ≥ 0.14 then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]
  calc (1 / (Nat.choose n u : ℝ)) *
        (∑ I ∈ S, if ¬ zGoodSubset n I then (1 : ℝ) else 0)
      ≤ (1 / (Nat.choose n u : ℝ)) *
          (∑ I ∈ S, ∑ j : Fin (630 * n),
            if ‖zPhi I (zNet n j) - zPhiAll n (zNet n j)‖ ≥ 0.14
              then (1 : ℝ) else 0) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum hpoint
    _ = ∑ j : Fin (630 * n), (1 / (Nat.choose n u : ℝ)) *
          (∑ I ∈ S, if ‖zPhi I (zNet n j) - zPhiAll n (zNet n j)‖ ≥ 0.14
            then (1 : ℝ) else 0) := by
        rw [hswap, Finset.mul_sum]
    _ ≤ ∑ j : Fin (630 * n), 4 * Real.exp (-(u : ℝ) / 7000) := by
        apply Finset.sum_le_sum
        intro j _
        exact zlog_complex_point_bound hn hu1 hun (zNet n j)
    _ = 2520 * (n : ℝ) * Real.exp (-(u : ℝ) / 7000) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp only [Finset.card_univ, Fintype.card_fin]
        push_cast
        ring

lemma zlog_exp_sub_one_norm_sin (ξ : ℝ) :
    ‖zExp ξ - 1‖ = 2 * |Real.sin (Real.pi * ξ)| := by
  unfold zExp
  have harg : (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) =
      Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) := by ring
  rw [harg]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  have hsin : Real.sin (2 * Real.pi * ξ / 2) = Real.sin (Real.pi * ξ) := by
    congr 1; ring
  rw [hsin]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma zlog_dirichlet_bound {n : ℕ} (hn : 2 ≤ n) (ξ : ℝ)
    (hξ : 5 / (8 * (n : ℝ)) ≤ distToInt ξ) :
    ‖zPhiAll n ξ‖ ≤ 4 / 5 := by
  classical
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  let z : ℂ := zExp ξ
  let Ssum : ℂ := ∑ x : Fin n, zExp ((x.val : ℝ) * ξ)
  have hSsum_eq : Ssum = ∑ k ∈ Finset.range n, z ^ k := by
    dsimp [Ssum, z]
    calc (∑ x : Fin n, zExp ((x.val : ℝ) * ξ))
        = ∑ k ∈ Finset.range n, zExp ((k : ℝ) * ξ) := by
          rw [Fin.sum_univ_eq_sum_range (fun k => zExp ((k : ℝ) * ξ)) n]
      _ = ∑ k ∈ Finset.range n, (zExp ξ) ^ k := by
          apply Finset.sum_congr rfl
          intro k _
          exact zExp_nat_mul ξ k
  have hgeom := mul_geom_sum z n
  have hgeom' : (z - 1) * Ssum = z ^ n - 1 := by
    rw [hSsum_eq]
    exact hgeom
  have hzn : z ^ n = zExp ((n : ℝ) * ξ) := by
    dsimp [z]; rw [zExp_nat_mul]
  have hnum : ‖z ^ n - 1‖ ≤ 2 := by
    calc ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖zExp ((n : ℝ) * ξ)‖ + 1 := by rw [hzn]; norm_num
      _ = 2 := by rw [zExp_norm]; norm_num
  have hden_eq : ‖z - 1‖ = 2 * |Real.sin (Real.pi * ξ)| :=
    zlog_exp_sub_one_norm_sin ξ
  have hdist_pos : 0 < distToInt ξ :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 5 / (8 * (n : ℝ))) hξ
  have hden_ge : 4 * distToInt ξ ≤ ‖z - 1‖ := by
    rw [hden_eq]
    have h := zlog_sin_pi_ge_two_dist ξ
    linarith
  have hden_pos : 0 < ‖z - 1‖ := lt_of_lt_of_le (by positivity) hden_ge
  have hz1 : z - 1 ≠ 0 := norm_pos_iff.mp hden_pos
  have hsum_norm : ‖Ssum‖ ≤ 1 / (2 * distToInt ξ) := by
    have hmul : ‖z - 1‖ * ‖Ssum‖ ≤ 2 := by
      have := congrArg norm hgeom'
      rw [norm_mul] at this
      rw [this]
      exact hnum
    have h1 : ‖Ssum‖ ≤ 2 / ‖z - 1‖ := by
      rw [le_div_iff₀ hden_pos]
      linarith
    have h2 : 2 / ‖z - 1‖ ≤ 2 / (4 * distToInt ξ) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
    have h3 : 2 / (4 * distToInt ξ) = 1 / (2 * distToInt ξ) := by
      field_simp [hdist_pos.ne']
      ring
    linarith
  have hphi_eq : zPhiAll n ξ = (((n : ℝ) : ℂ))⁻¹ * Ssum := by
    unfold zPhiAll zPhi
    simp only [Finset.card_univ, Fintype.card_fin, Ssum]
  have hnor : ‖zPhiAll n ξ‖ ≤ (n : ℝ)⁻¹ * ‖Ssum‖ := by
    rw [hphi_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hnR]
  calc ‖zPhiAll n ξ‖
      ≤ (n : ℝ)⁻¹ * ‖Ssum‖ := hnor
    _ ≤ (n : ℝ)⁻¹ * (1 / (2 * distToInt ξ)) := by
        apply mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = 1 / (2 * (n : ℝ) * distToInt ξ) := by
        field_simp [hnR.ne', hdist_pos.ne']
    _ ≤ 4 / 5 := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) * distToInt ξ)
          (by norm_num : (0 : ℝ) < 5)]
        have hmul' : (5 : ℝ) ≤ 8 * (n : ℝ) * distToInt ξ := by
          have h := mul_le_mul_of_nonneg_left hξ
            (by positivity : (0 : ℝ) ≤ 8 * (n : ℝ))
          have hleft : 8 * (n : ℝ) * (5 / (8 * (n : ℝ))) = 5 := by
            field_simp [hnR.ne']
          rw [hleft] at h
          simpa [mul_assoc] using h
        nlinarith [hmul']

lemma zlog_level_dist_small {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin n))
    (hgood : zGoodSubset n I) (ξ : ℝ)
    (hlevel : 1 - ‖zPhi I ξ‖ ^ 2 ≤ 0.05) :
    distToInt ξ < 5 / (8 * (n : ℝ)) := by
  classical
  by_contra h
  have hξ : 5 / (8 * (n : ℝ)) ≤ distToInt ξ := le_of_not_gt h
  have hdir := zlog_dirichlet_bound hn ξ hξ
  have hIpos : 0 < I.card := by
    by_contra h0
    have hcard0 : I.card = 0 := by omega
    have hempty : I = ∅ := Finset.card_eq_zero.mp hcard0
    subst hempty
    have hz0 : zPhi (∅ : Finset (Fin n)) ξ = 0 := by simp [zPhi]
    rw [hz0] at hlevel
    norm_num at hlevel
  have hxi_gt : (0.95 : ℝ) < ‖zPhi I ξ‖ := by
    by_contra hle
    push Not at hle
    have hsq : ‖zPhi I ξ‖ ^ 2 ≤ (0.95 : ℝ) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    norm_num at hsq
    linarith
  have hgood' : ‖zPhi I ξ - zPhiAll n ξ‖ ≤ 0.15 := hgood ξ
  have htri : ‖zPhi I ξ‖ ≤ ‖zPhiAll n ξ‖ + ‖zPhi I ξ - zPhiAll n ξ‖ := by
    calc ‖zPhi I ξ‖ = ‖zPhiAll n ξ + (zPhi I ξ - zPhiAll n ξ)‖ := by
          congr 1; ring
      _ ≤ ‖zPhiAll n ξ‖ + ‖zPhi I ξ - zPhiAll n ξ‖ := norm_add_le _ _
  linarith


lemma zlog_multiset_map_finset_sum {ι α β : Type*} (f : α → β)
    (s : Finset ι) (m : ι → Multiset α) :
    Multiset.map f (∑ i ∈ s, m i) = ∑ i ∈ s, Multiset.map f (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]

lemma zlog_freiman_integerize {n u r m : ℕ} (I : Finset (Fin n))
    (hI : I.card = u)
    (B0 : Fin r → ℝ) (hB0 : Function.Injective B0)
    (proj : Fin u → Fin r)
    (_hproj : ∀ b : Fin r, ((Finset.univ : Finset (Fin u)).filter
      fun k => proj k = b).card = m)
    (B : Fin u → ℝ) (hB : ∀ k, B k = B0 (proj k)) :
    ∃ v : Fin r → ℤ, Function.Injective v ∧
      (let X : Fin u → ℝ := subseqU (fun i : Fin n => (i.val : ℝ)) u I
       let Yint : Fin u → ℝ := fun k => (v (proj k) : ℝ)
       ∀ σ1 σ2 : Equiv.Perm (Fin u),
         permSum X B σ1 = permSum X B σ2 ↔ permSum X Yint σ1 = permSum X Yint σ2) := by
  classical
  let X : Fin u → ℝ := subseqU (fun i : Fin n => (i.val : ℝ)) u I
  let nval : Fin u → ℕ :=
    fun k => (((Finset.equivFinOfCardEq hI).symm k).1).val
  have hX : ∀ k : Fin u, X k = (nval k : ℝ) := by
    intro k
    exact zlog_subseqU_index_eq I hI k
  let V : Finset ℝ := (Finset.univ : Finset (Fin r)).image B0
  have hVmem : ∀ a : Fin r, B0 a ∈ V := fun a =>
    Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  obtain ⟨φ, hφ0, hφ⟩ := tao_vu_freiman_iso_Z V (n * u + 1)
  refine ⟨fun a => φ (B0 a), ?_, ?_⟩
  · intro a b hab
    have hmem_a : ∀ x ∈ ({B0 a} : Multiset ℝ), x ∈ V := by
      intro x hx
      rw [Multiset.mem_singleton] at hx
      rw [hx]; exact hVmem a
    have hmem_b : ∀ x ∈ ({B0 b} : Multiset ℝ), x ∈ V := by
      intro x hx
      rw [Multiset.mem_singleton] at hx
      rw [hx]; exact hVmem b
    have hcard_a : ({B0 a} : Multiset ℝ).card ≤ n * u + 1 := by simp
    have hcard_b : ({B0 b} : Multiset ℝ).card ≤ n * u + 1 := by simp
    have hiff := hφ ({B0 a} : Multiset ℝ) ({B0 b} : Multiset ℝ)
      hmem_a hmem_b hcard_a hcard_b
    have hmapped : (Multiset.map φ ({B0 a} : Multiset ℝ)).sum =
        (Multiset.map φ ({B0 b} : Multiset ℝ)).sum := by
      simp [hab]
    have hsum_eq : B0 a = B0 b := by
      have h := hiff.mpr hmapped
      simpa using h
    exact hB0 hsum_eq
  · dsimp only
    intro σ1 σ2
    let expn : Equiv.Perm (Fin u) → Multiset ℝ := fun σ =>
      ∑ k : Fin u, Multiset.replicate (nval k) (B (σ k))
    have hexpn_mem : ∀ σ : Equiv.Perm (Fin u), ∀ x ∈ expn σ, x ∈ V := by
      intro σ x hx
      dsimp only [expn] at hx
      rw [Multiset.mem_sum] at hx
      obtain ⟨k, _, hk⟩ := hx
      rw [Multiset.mem_replicate] at hk
      obtain ⟨_, rfl⟩ := hk
      rw [hB (σ k)]
      exact hVmem (proj (σ k))
    have hexpn_card : ∀ σ : Equiv.Perm (Fin u), (expn σ).card ≤ n * u + 1 := by
      intro σ
      have hcardeq : (expn σ).card = ∑ k : Fin u, nval k := by
        dsimp only [expn]
        rw [Multiset.card_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [Multiset.card_replicate]
      have hle : (∑ k : Fin u, nval k) ≤ n * u := by
        calc (∑ k : Fin u, nval k) ≤ ∑ _k : Fin u, n := by
              apply Finset.sum_le_sum
              intro k _
              exact Nat.le_of_lt ((Finset.equivFinOfCardEq hI).symm k).1.isLt
          _ = n * u := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
              exact Nat.mul_comm u n
      omega
    have hexpn_sum : ∀ σ : Equiv.Perm (Fin u), (expn σ).sum = permSum X B σ := by
      intro σ
      calc (expn σ).sum
          = ∑ k : Fin u, (Multiset.replicate (nval k) (B (σ k))).sum := by
              dsimp only [expn]
              rw [Multiset.sum_sum]
        _ = ∑ k : Fin u, (nval k : ℝ) * B (σ k) := by
              apply Finset.sum_congr rfl
              intro k _
              rw [Multiset.sum_replicate, nsmul_eq_mul]
        _ = ∑ k : Fin u, X k * B (σ k) := by
              apply Finset.sum_congr rfl
              intro k _
              rw [hX k]
        _ = permSum X B σ := rfl
    have hexpn_map_sum : ∀ σ : Equiv.Perm (Fin u),
        ((((expn σ).map φ).sum : ℤ) : ℝ) =
          permSum X (fun k : Fin u => (φ (B0 (proj k)) : ℝ)) σ := by
      intro σ
      have h1 : ((expn σ).map φ).sum =
          ∑ k : Fin u, nval k • φ (B (σ k)) := by
        dsimp only [expn]
        rw [zlog_multiset_map_finset_sum φ]
        rw [Multiset.sum_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [Multiset.map_replicate, Multiset.sum_replicate]
      calc ((((expn σ).map φ).sum : ℤ) : ℝ)
          = ((∑ k : Fin u, nval k • φ (B (σ k)) : ℤ) : ℝ) := by rw [h1]
        _ = ∑ k : Fin u, (nval k : ℝ) * (φ (B (σ k)) : ℝ) := by
              push_cast
              apply Finset.sum_congr rfl
              intro k _
              rw [nsmul_eq_mul]
              push_cast
              ring
        _ = ∑ k : Fin u, X k * (φ (B0 (proj (σ k))) : ℝ) := by
              apply Finset.sum_congr rfl
              intro k _
              rw [hX k, hB (σ k)]
        _ = permSum X (fun k : Fin u => (φ (B0 (proj k)) : ℝ)) σ := rfl
    have hmap_eq : (((expn σ1).map φ).sum = ((expn σ2).map φ).sum) ↔
        permSum X (fun k : Fin u => (φ (B0 (proj k)) : ℝ)) σ1 =
          permSum X (fun k : Fin u => (φ (B0 (proj k)) : ℝ)) σ2 := by
      constructor
      · intro h
        rw [← hexpn_map_sum σ1, ← hexpn_map_sum σ2, h]
      · intro h
        have hcast : ((((expn σ1).map φ).sum : ℤ) : ℝ) =
            ((((expn σ2).map φ).sum : ℤ) : ℝ) := by
          rw [hexpn_map_sum σ1, hexpn_map_sum σ2, h]
        exact_mod_cast hcast
    have hiff := hφ (expn σ1) (expn σ2) (hexpn_mem σ1) (hexpn_mem σ2)
      (hexpn_card σ1) (hexpn_card σ2)
    rw [← hexpn_sum σ1, ← hexpn_sum σ2, hiff]
    exact hmap_eq


lemma zlog_sum_zmod_eq_fin (P : ℕ) [NeZero P] (f : ZMod P → ℂ) :
    (∑ ξ : ZMod P, f ξ) = ∑ j : Fin P, f ((j.val : ℕ) : ZMod P) := by
  symm
  refine Finset.sum_bij (fun (j : Fin P) _ => ((j.val : ℕ) : ZMod P)) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_univ _
  · intro j1 _ j2 _ h
    apply Fin.ext
    have hval := congrArg ZMod.val h
    simpa [ZMod.val_cast_of_lt j1.isLt, ZMod.val_cast_of_lt j2.isLt] using hval
  · intro ξ _
    refine ⟨⟨ξ.val, ZMod.val_lt ξ⟩, Finset.mem_univ _, ?_⟩
    exact ZMod.natCast_zmod_val ξ
  · intro j _; rfl

lemma zlog_zmod_orthogonality (P : ℕ) [NeZero P] (a : ℤ) :
    (∑ ξ : ZMod P, zExp ((ξ.val : ℝ) / (P : ℝ) * (a : ℝ))) =
      if (P : ℤ) ∣ a then (P : ℂ) else 0 := by
  rw [zlog_sum_zmod_eq_fin P (fun ξ : ZMod P =>
    zExp ((ξ.val : ℝ) / (P : ℝ) * (a : ℝ)))]
  have h : ∀ j : Fin P,
      zExp (((((j.val : ℕ) : ZMod P)).val : ℝ) / (P : ℝ) * (a : ℝ)) =
        Complex.exp (((2 * Real.pi * (a : ℝ) * (j.val : ℝ) / (P : ℝ) : ℝ)) * Complex.I) := by
    intro j
    rw [ZMod.val_cast_of_lt j.isLt]
    unfold zExp
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ => h j)]
  exact sum_complex_exp_int_mul P (NeZero.pos P) a

noncomputable def zCharInt (u : ℕ) (xi yi : Fin u → ℤ) (P : ℕ) [NeZero P]
    (ξ : ZMod P) : ℂ :=
  (1 / (((Nat.factorial u : ℝ) : ℂ))) *
    ∑ σ : Equiv.Perm (Fin u),
      zExp (((ξ.val : ℝ) / (P : ℝ)) *
        ((∑ k : Fin u, xi k * yi (σ k) : ℤ) : ℝ))

lemma zlog_fourier_inversion_bound {u P : ℕ} [NeZero P]
    (xi yi : Fin u → ℤ) (t : ℤ)
    (hsmall : ∀ σ : Equiv.Perm (Fin u),
      |((∑ k : Fin u, xi k * yi (σ k) : ℤ) : ℝ) - (t : ℝ)| < (P : ℝ)) :
    permAtomProb (fun k : Fin u => (xi k : ℝ)) (fun k : Fin u => (yi k : ℝ)) (t : ℝ) ≤
      (1 / (P : ℝ)) * ∑ ξ : ZMod P, ‖zCharInt u xi yi P ξ‖ := by
  classical
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast NeZero.pos P
  have hfacpos : (0 : ℝ) < (Nat.factorial u : ℝ) := by
    exact_mod_cast Nat.factorial_pos u
  have hfacC : (((Nat.factorial u : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast hfacpos.ne'
  let S : Equiv.Perm (Fin u) → ℤ := fun σ => ∑ k : Fin u, xi k * yi (σ k)
  have hterm : ∀ σ : Equiv.Perm (Fin u),
      (if S σ = t then (1 : ℂ) else 0) =
        (1 / (P : ℂ)) * ∑ ξ : ZMod P,
          zExp (-(((ξ.val : ℝ) / (P : ℝ)) * (t : ℝ))) *
            zExp (((ξ.val : ℝ) / (P : ℝ)) * ((S σ : ℤ) : ℝ)) := by
    intro σ
    have hprod : ∀ ξ : ZMod P,
        zExp (-(((ξ.val : ℝ) / (P : ℝ)) * (t : ℝ))) *
          zExp (((ξ.val : ℝ) / (P : ℝ)) * ((S σ : ℤ) : ℝ)) =
        zExp (((ξ.val : ℝ) / (P : ℝ)) * (((S σ - t : ℤ)) : ℝ)) := by
      intro ξ
      rw [← zExp_add]
      congr 1
      push_cast
      ring
    have hsum : (∑ ξ : ZMod P,
        zExp (-(((ξ.val : ℝ) / (P : ℝ)) * (t : ℝ))) *
          zExp (((ξ.val : ℝ) / (P : ℝ)) * ((S σ : ℤ) : ℝ))) =
        if (P : ℤ) ∣ (S σ - t) then (P : ℂ) else 0 := by
      rw [Finset.sum_congr rfl (fun ξ _ => hprod ξ)]
      exact zlog_zmod_orthogonality P (S σ - t)
    rw [hsum]
    have hiff : ((P : ℤ) ∣ (S σ - t)) ↔ S σ = t := by
      constructor
      · intro hdvd
        have habs_real : |((S σ - t : ℤ) : ℝ)| < (P : ℝ) := by
          have h1 := hsmall σ
          have hcast : ((S σ : ℤ) : ℝ) - (t : ℝ) = ((S σ - t : ℤ) : ℝ) := by
            push_cast; ring
          rwa [hcast] at h1
        have habs : (S σ - t).natAbs < P := by
          have hcast : (((S σ - t).natAbs : ℝ)) = |((S σ - t : ℤ) : ℝ)| := by
            rw [Nat.cast_natAbs, Int.cast_abs]
          have hltR : (((S σ - t).natAbs : ℝ)) < (P : ℝ) := by
            rw [hcast]; exact habs_real
          exact_mod_cast hltR
        have hzero : S σ - t = 0 := int_eq_zero_of_dvd_natAbs_lt hdvd habs
        omega
      · intro hst
        rw [hst, sub_self]
        exact dvd_zero _
    rw [if_congr hiff rfl rfl]
    split_ifs with hst
    · field_simp [hPpos.ne']
      have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne P)
      exact (div_self hPC).symm
    · ring
  have hperm_eq : permAtomProb (fun k : Fin u => (xi k : ℝ))
      (fun k : Fin u => (yi k : ℝ)) (t : ℝ) =
      (1 / (Nat.factorial u : ℝ)) *
        ∑ σ : Equiv.Perm (Fin u), (if S σ = t then (1 : ℝ) else 0) := by
    classical
    unfold permAtomProb
    have hfilter : (Finset.univ.filter fun π : Equiv.Perm (Fin u) =>
        permSum (fun k : Fin u => (xi k : ℝ)) (fun k : Fin u => (yi k : ℝ)) π =
          (t : ℝ)) =
        Finset.univ.filter fun π : Equiv.Perm (Fin u) => S π = t := by
      apply Finset.filter_congr
      intro π _
      have hcast : permSum (fun k : Fin u => (xi k : ℝ))
          (fun k : Fin u => (yi k : ℝ)) π = ((S π : ℤ) : ℝ) := by
        unfold permSum
        dsimp only [S]
        push_cast
        rfl
      rw [hcast]
      constructor
      · intro h
        have h' : (S π : ℤ) = t := by exact_mod_cast h
        exact h'
      · intro h
        rw [h]
    rw [hfilter, ← Finset.sum_boole (R := ℝ)
      (p := fun σ : Equiv.Perm (Fin u) => S σ = t) (Finset.univ),
      div_eq_mul_inv, one_div]
    ring
  have hcomplex : (((permAtomProb (fun k : Fin u => (xi k : ℝ))
      (fun k : Fin u => (yi k : ℝ)) (t : ℝ)) : ℝ) : ℂ) =
      (1 / (P : ℂ)) * ∑ ξ : ZMod P,
        zExp (-(((ξ.val : ℝ) / (P : ℝ)) * (t : ℝ))) *
          zCharInt u xi yi P ξ := by
    rw [hperm_eq]
    have hcast1 : (((1 / (Nat.factorial u : ℝ)) *
        ∑ σ : Equiv.Perm (Fin u), (if S σ = t then (1 : ℝ) else 0) : ℝ) : ℂ) =
        (1 / ((Nat.factorial u : ℝ) : ℂ)) *
          ∑ σ : Equiv.Perm (Fin u), (if S σ = t then (1 : ℂ) else 0) := by
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      split_ifs <;> simp
    rw [hcast1]
    have hstep2 : (∑ σ : Equiv.Perm (Fin u), (if S σ = t then (1 : ℂ) else 0)) =
        (1 / (P : ℂ)) * ∑ σ : Equiv.Perm (Fin u), ∑ ξ : ZMod P,
          zExp (-(((ξ.val : ℝ) / (P : ℝ)) * (t : ℝ))) *
            zExp (((ξ.val : ℝ) / (P : ℝ)) * ((S σ : ℤ) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      exact hterm σ
    rw [hstep2]
    rw [Finset.sum_comm]
    have hc : (∑ ξ : ZMod P, ∑ σ : Equiv.Perm (Fin u),
        zExp (-(((ξ.val : ℝ) / (P : ℝ)) * (t : ℝ))) *
          zExp (((ξ.val : ℝ) / (P : ℝ)) * ((S σ : ℤ) : ℝ))) =
        ∑ ξ : ZMod P, zExp (-(((ξ.val : ℝ) / (P : ℝ)) * (t : ℝ))) *
          (∑ σ : Equiv.Perm (Fin u),
            zExp (((ξ.val : ℝ) / (P : ℝ)) * ((S σ : ℤ) : ℝ))) := by
      apply Finset.sum_congr rfl
      intro ξ _
      rw [Finset.mul_sum]
    rw [hc]
    simp only [zCharInt]
    calc (1 / ((Nat.factorial u : ℝ) : ℂ)) *
          ((1 / (P : ℂ)) * ∑ ξ : ZMod P,
            zExp (-(((ξ.val : ℝ) / (P : ℝ)) * (t : ℝ))) *
              (∑ σ : Equiv.Perm (Fin u),
                zExp (((ξ.val : ℝ) / (P : ℝ)) * ((S σ : ℤ) : ℝ))))
        = (1 / (P : ℂ)) * ((1 / ((Nat.factorial u : ℝ) : ℂ)) *
            ∑ ξ : ZMod P,
              zExp (-(((ξ.val : ℝ) / (P : ℝ)) * (t : ℝ))) *
                (∑ σ : Equiv.Perm (Fin u),
                  zExp (((ξ.val : ℝ) / (P : ℝ)) * ((S σ : ℤ) : ℝ)))) := by ring
      _ = (1 / (P : ℂ)) * ∑ ξ : ZMod P,
            (1 / ((Nat.factorial u : ℝ) : ℂ)) *
              (zExp (-(((ξ.val : ℝ) / (P : ℝ)) * (t : ℝ))) *
                (∑ σ : Equiv.Perm (Fin u),
                  zExp (((ξ.val : ℝ) / (P : ℝ)) * ((S σ : ℤ) : ℝ)))) := by
          congr 1
          rw [Finset.mul_sum]
      _ = (1 / (P : ℂ)) * ∑ ξ : ZMod P,
            zExp (-(((ξ.val : ℝ) / (P : ℝ)) * (t : ℝ))) *
              (1 / ((Nat.factorial u : ℝ) : ℂ)) *
                (∑ σ : Equiv.Perm (Fin u),
                  zExp (((ξ.val : ℝ) / (P : ℝ)) * ((S σ : ℤ) : ℝ))) := by
          congr 1
          apply Finset.sum_congr rfl
          intro ξ _
          ring
      _ = (1 / (P : ℂ)) * ∑ ξ : ZMod P,
            zExp (-(((ξ.val : ℝ) / (P : ℝ)) * (t : ℝ))) *
              ((1 / ((Nat.factorial u : ℝ) : ℂ)) *
                (∑ σ : Equiv.Perm (Fin u),
                  zExp (((ξ.val : ℝ) / (P : ℝ)) * ((S σ : ℤ) : ℝ)))) := by
          congr 1
          apply Finset.sum_congr rfl
          intro ξ _
          ring
  have hnormL : ‖(((permAtomProb (fun k : Fin u => (xi k : ℝ))
      (fun k : Fin u => (yi k : ℝ)) (t : ℝ)) : ℝ) : ℂ)‖ =
      permAtomProb (fun k : Fin u => (xi k : ℝ)) (fun k : Fin u => (yi k : ℝ)) (t : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (permAtomProb_nonneg _ _ _)]
  rw [← hnormL, hcomplex]
  have hPnorm : ‖(1 / (P : ℂ))‖ = 1 / (P : ℝ) := by
    rw [one_div, norm_inv, Complex.norm_natCast]
    norm_num
  rw [norm_mul, hPnorm]
  calc (1 / (P : ℝ)) *
        ‖∑ ξ : ZMod P, zExp (-(((ξ.val : ℝ) / (P : ℝ)) * (t : ℝ))) *
          zCharInt u xi yi P ξ‖
      ≤ (1 / (P : ℝ)) *
          ∑ ξ : ZMod P,
            ‖zExp (-(((ξ.val : ℝ) / (P : ℝ)) * (t : ℝ))) *
              zCharInt u xi yi P ξ‖ := by
        apply mul_le_mul_of_nonneg_left (norm_sum_le _ _)
        positivity
    _ = (1 / (P : ℝ)) * ∑ ξ : ZMod P, ‖zCharInt u xi yi P ξ‖ := by
        congr 1
        apply Finset.sum_congr rfl
        intro ξ _
        rw [norm_mul, zExp_norm, one_mul]


noncomputable def zIdxInt {n u : ℕ} (I : Finset (Fin n)) (hI : I.card = u) : Fin u → ℤ :=
  fun k => ((((Finset.equivFinOfCardEq hI).symm k).1).val : ℤ)

lemma zlog_subseqU_index_cast {n u : ℕ} (I : Finset (Fin n)) (hI : I.card = u)
    (k : Fin u) :
    subseqU (fun i : Fin n => (i.val : ℝ)) u I k = ((zIdxInt I hI k : ℤ) : ℝ) := by
  rw [zlog_subseqU_index_eq I hI k]
  simp [zIdxInt]

lemma zlog_idx_int_bounds {n u : ℕ} (I : Finset (Fin n)) (hI : I.card = u) (k : Fin u) :
    0 ≤ zIdxInt I hI k ∧ zIdxInt I hI k < (n : ℤ) ∧
      (((zIdxInt I hI k).natAbs : ℕ) : ℤ) = zIdxInt I hI k := by
  classical
  have hlt : ((((Finset.equivFinOfCardEq hI).symm k).1).val) < n :=
    (((Finset.equivFinOfCardEq hI).symm k).1).isLt
  have hnon : (0 : ℤ) ≤ zIdxInt I hI k := by
    dsimp [zIdxInt]; exact_mod_cast (Nat.zero_le _)
  refine ⟨hnon, ?_, ?_⟩
  · dsimp [zIdxInt]; exact_mod_cast hlt
  · have : (zIdxInt I hI k).natAbs = ((((Finset.equivFinOfCardEq hI).symm k).1).val) := by
      rw [show zIdxInt I hI k =
        (((((Finset.equivFinOfCardEq hI).symm k).1).val : ℕ) : ℤ) from rfl,
        Int.natAbs_natCast]
    rw [this]
    rfl

lemma zlog_roos_exponent_ge {n u r m P : ℕ} [NeZero P]
    (I : Finset (Fin n)) (hI : I.card = u) (hu : 0 < u)
    (v : Fin r → ℤ)
    (proj : Fin u → Fin r)
    (hproj : ∀ b : Fin r, ((Finset.univ : Finset (Fin u)).filter
      fun k => proj k = b).card = m)
    (hur : u = m * r)
    (c_R : ℝ) (hcR : 0 < c_R)
    (ξ : ZMod P) :
    let θ : ℝ := (ξ.val : ℝ) / (P : ℝ)
    let X : Fin u → ℝ := subseqU (fun i : Fin n => (i.val : ℝ)) u I
    let Y : Fin u → ℝ := fun k => (v (proj k) : ℝ)
    c_R / (u : ℝ) ^ 3 *
      ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
        (distToInt (θ * (X i - X j) * (Y k - Y l))) ^ 2 ≥
      (c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (r : ℝ))) *
        ∑ a : Fin r, ∑ b : Fin r,
          (1 - ‖zPhi I (θ * ((v a - v b : ℤ) : ℝ))‖ ^ 2) := by
  classical
  intro θ X Y
  change (c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (r : ℝ))) *
        ∑ a : Fin r, ∑ b : Fin r,
          (1 - ‖zPhi I (θ * ((v a - v b : ℤ) : ℝ))‖ ^ 2) ≤
      c_R / (u : ℝ) ^ 3 *
        ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
          (distToInt (θ * (X i - X j) * (Y k - Y l))) ^ 2
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hrR : (0 : ℝ) < (r : ℝ) := by
    have : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0
      have hm0 : m = 0 := by
        have := hur
        omega
      have : u = 0 := by rw [hur]; omega
      omega
    exact_mod_cast this
  have hpi2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hY : ∀ k l : Fin u, Y k - Y l = ((v (proj k) - v (proj l) : ℤ) : ℝ) := by
    intro k l
    dsimp only [Y]
    push_cast
    ring
  have hkl : ∀ i j : Fin u,
      (∑ k : Fin u, ∑ l : Fin u,
        (distToInt (θ * (X i - X j) * (Y k - Y l))) ^ 2) =
      (m : ℝ) ^ 2 * ∑ a : Fin r, ∑ b : Fin r,
        (distToInt (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ))) ^ 2 := by
    intro i j
    rw [← zlog_fiber_sum₂ proj hproj
      (fun a b : Fin r => (distToInt (θ * (X i - X j) *
        ((v a - v b : ℤ) : ℝ))) ^ 2)]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [hY k l]
  have hfactor : c_R / (u : ℝ) ^ 3 *
      ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
        (distToInt (θ * (X i - X j) * (Y k - Y l))) ^ 2 =
      (c_R * (m : ℝ) ^ 2 / (u : ℝ) ^ 3) *
        ∑ i : Fin u, ∑ j : Fin u, ∑ a : Fin r, ∑ b : Fin r,
          (distToInt (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ))) ^ 2 := by
    have h1 : (∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
        (distToInt (θ * (X i - X j) * (Y k - Y l))) ^ 2) =
        (m : ℝ) ^ 2 * ∑ i : Fin u, ∑ j : Fin u, ∑ a : Fin r, ∑ b : Fin r,
          (distToInt (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ))) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      exact hkl i j
    rw [h1]
    ring
  -- lower bound dist^2 >= sin^2 / pi^2
  have hsinle : ∀ i j a b : Fin _,
      (1 / Real.pi ^ 2) *
        (Real.sin (Real.pi * (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ)))) ^ 2 ≤
      (distToInt (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ))) ^ 2 := by
    intro i j a b
    have h := zlog_abs_sin_pi_le_pi_dist (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ))
    have hsin0 : 0 ≤ |Real.sin (Real.pi * (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ)))| :=
      abs_nonneg _
    have hsq : (Real.sin (Real.pi * (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ)))) ^ 2 ≤
        (Real.pi * distToInt (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ))) ^ 2 := by
      have h1 := pow_le_pow_left₀ hsin0 h 2
      simpa [sq_abs] using h1
    rw [pow_two (Real.pi * _)] at hsq
    have hdist0 : 0 ≤ distToInt (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ)) :=
      distToInt_nonneg _
    have hthis : (1 / Real.pi ^ 2) *
        (Real.sin (Real.pi * (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ)))) ^ 2 ≤
        (1 / Real.pi ^ 2) * ((Real.pi ^ 2) *
          (distToInt (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ))) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [hsq]
    have hrhs : (1 / Real.pi ^ 2) * ((Real.pi ^ 2) *
        (distToInt (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ))) ^ 2) =
        (distToInt (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ))) ^ 2 := by
      field_simp [hpi2.ne']
    linarith
  -- sum bound
  have hsum_le : (c_R * (m : ℝ) ^ 2 / (u : ℝ) ^ 3) *
        ((1 / Real.pi ^ 2) *
          ∑ i : Fin u, ∑ j : Fin u, ∑ a : Fin r, ∑ b : Fin r,
            (Real.sin (Real.pi * (θ * (X i - X j) *
              ((v a - v b : ℤ) : ℝ)))) ^ 2) ≤
      (c_R * (m : ℝ) ^ 2 / (u : ℝ) ^ 3) *
        ∑ i : Fin u, ∑ j : Fin u, ∑ a : Fin r, ∑ b : Fin r,
          (distToInt (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ))) ^ 2 := by
    apply mul_le_mul_of_nonneg_left
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b _
      exact hsinle i j a b
    · positivity
  -- swap sums and apply sin identity
  have hquad_swap :
      (∑ i : Fin u, ∑ j : Fin u, ∑ a : Fin r, ∑ b : Fin r,
        (Real.sin (Real.pi * (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ)))) ^ 2) =
      ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin u, ∑ j : Fin u,
        (Real.sin (Real.pi * (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ)))) ^ 2 := by
    calc (∑ i : Fin u, ∑ j : Fin u, ∑ a : Fin r, ∑ b : Fin r,
          (Real.sin (Real.pi * (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ)))) ^ 2)
        = ∑ i : Fin u, ∑ a : Fin r, ∑ j : Fin u, ∑ b : Fin r,
            (Real.sin (Real.pi * (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ)))) ^ 2 := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
      _ = ∑ a : Fin r, ∑ i : Fin u, ∑ j : Fin u, ∑ b : Fin r,
            (Real.sin (Real.pi * (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ)))) ^ 2 := by
          rw [Finset.sum_comm]
      _ = ∑ a : Fin r, ∑ i : Fin u, ∑ b : Fin r, ∑ j : Fin u,
            (Real.sin (Real.pi * (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ)))) ^ 2 := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
      _ = ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin u, ∑ j : Fin u,
            (Real.sin (Real.pi * (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ)))) ^ 2 := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_comm]
  have hsin_identity : ∀ a b : Fin r,
      (∑ i : Fin u, ∑ j : Fin u,
        (Real.sin (Real.pi * (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ)))) ^ 2) =
      ((u : ℝ) ^ 2 / 2) *
        (1 - ‖zPhi I (θ * ((v a - v b : ℤ) : ℝ))‖ ^ 2) := by
    intro a b
    have hid := zlog_sin_sq_sum_identity I hI hu (θ * ((v a - v b : ℤ) : ℝ))
    let Ssin : ℝ := ∑ i : Fin u, ∑ j : Fin u,
      (Real.sin (Real.pi * ((subseqU (fun i : Fin n => (i.val : ℝ)) u I i -
        subseqU (fun i : Fin n => (i.val : ℝ)) u I j) *
          (θ * ((v a - v b : ℤ) : ℝ))))) ^ 2
    have hSsin2 : Ssin = ((u : ℝ) ^ 2) * ((1 / (u : ℝ) ^ 2) * Ssin) := by
      field_simp [huR.ne']
    have hrewrite : ∀ i j : Fin u,
        Real.sin (Real.pi * ((subseqU (fun i : Fin n => (i.val : ℝ)) u I i -
          subseqU (fun i : Fin n => (i.val : ℝ)) u I j) *
            (θ * ((v a - v b : ℤ) : ℝ)))) =
        Real.sin (Real.pi * (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ))) := by
      intro i j
      dsimp only [X]
      congr 1
      ring
    calc (∑ i : Fin u, ∑ j : Fin u,
          (Real.sin (Real.pi * (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ)))) ^ 2)
        = Ssin := by
          dsimp only [Ssin]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [hrewrite i j]
      _ = ((u : ℝ) ^ 2) * ((1 / (u : ℝ) ^ 2) * Ssin) := hSsin2
      _ = ((u : ℝ) ^ 2) * ((1 / 2) * (1 - ‖zPhi I (θ * ((v a - v b : ℤ) : ℝ))‖ ^ 2)) := by
          rw [show (1 / (u : ℝ) ^ 2) * Ssin =
            (1 / 2) * (1 - ‖zPhi I (θ * ((v a - v b : ℤ) : ℝ))‖ ^ 2) from hid]
      _ = ((u : ℝ) ^ 2 / 2) *
            (1 - ‖zPhi I (θ * ((v a - v b : ℤ) : ℝ))‖ ^ 2) := by ring
  have hmpos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have : u = 0 := by rw [hur, hm0]; exact Nat.zero_mul r
    omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hS_eq : (∑ i : Fin u, ∑ j : Fin u, ∑ a : Fin r, ∑ b : Fin r,
        (Real.sin (Real.pi * (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ)))) ^ 2) =
      ((u : ℝ) ^ 2 / 2) *
        ∑ a : Fin r, ∑ b : Fin r,
          (1 - ‖zPhi I (θ * ((v a - v b : ℤ) : ℝ))‖ ^ 2) := by
    rw [hquad_swap]
    calc (∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin u, ∑ j : Fin u,
          (Real.sin (Real.pi * (θ * (X i - X j) * ((v a - v b : ℤ) : ℝ)))) ^ 2)
        = ∑ a : Fin r, ∑ b : Fin r, (((u : ℝ) ^ 2 / 2) *
            (1 - ‖zPhi I (θ * ((v a - v b : ℤ) : ℝ))‖ ^ 2)) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          exact hsin_identity a b
      _ = ((u : ℝ) ^ 2 / 2) *
            ∑ a : Fin r, ∑ b : Fin r,
              (1 - ‖zPhi I (θ * ((v a - v b : ℤ) : ℝ))‖ ^ 2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]
  have hcoef : (c_R * (m : ℝ) ^ 2 / (u : ℝ) ^ 3) * (1 / Real.pi ^ 2) *
        ((u : ℝ) ^ 2 / 2) =
      c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (r : ℝ)) := by
    have hu_eq : (u : ℝ) = (m : ℝ) * (r : ℝ) := by exact_mod_cast hur
    have hu2 : (u : ℝ) ^ 3 = (m : ℝ) ^ 3 * (r : ℝ) ^ 3 := by
      rw [hu_eq]; ring
    have hu2' : (u : ℝ) ^ 2 = (m : ℝ) ^ 2 * (r : ℝ) ^ 2 := by
      rw [hu_eq]; ring
    rw [hu2, hu2']
    field_simp [hmR.ne', hrR.ne', Real.pi_pos.ne']
  rw [hS_eq] at hsum_le
  have hgoalR : (c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (r : ℝ))) *
        ∑ a : Fin r, ∑ b : Fin r,
          (1 - ‖zPhi I (θ * ((v a - v b : ℤ) : ℝ))‖ ^ 2) =
      (c_R * (m : ℝ) ^ 2 / (u : ℝ) ^ 3) *
        ((1 / Real.pi ^ 2) * ((u : ℝ) ^ 2 / 2 *
          ∑ a : Fin r, ∑ b : Fin r,
            (1 - ‖zPhi I (θ * ((v a - v b : ℤ) : ℝ))‖ ^ 2))) := by
    rw [← hcoef]; ring
  rw [hgoalR]
  rw [hfactor]
  exact hsum_le

noncomputable def zPsi {n r : ℕ} (I : Finset (Fin n)) (v : Fin r → ℤ)
    (P : ℕ) [NeZero P] (m : ℕ) (c_R : ℝ) (ξ : ZMod P) : ℝ :=
  (c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (r : ℝ))) *
    ∑ a : Fin r, ∑ b : Fin r,
      (1 - ‖zPhi I (((ξ.val : ℝ) / (P : ℝ)) * ((v a - v b : ℤ) : ℝ))‖ ^ 2)

lemma zlog_char_le_exp_psi {n u r m P : ℕ} [NeZero P]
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
    (I : Finset (Fin n)) (hI : I.card = u) (hu : 2 ≤ u)
    (v : Fin r → ℤ)
    (proj : Fin u → Fin r)
    (hproj : ∀ b : Fin r, ((Finset.univ : Finset (Fin u)).filter
      fun k => proj k = b).card = m)
    (hur : u = m * r)
    (ξ : ZMod P) :
    ‖zCharInt u (zIdxInt I hI) (fun k => v (proj k)) P ξ‖ ≤
      Real.exp (- zPsi I v P m c_R ξ) := by
  classical
  let xi : Fin u → ℤ := zIdxInt I hI
  let yi : Fin u → ℤ := fun k => v (proj k)
  let θ : ℝ := (ξ.val : ℝ) / (P : ℝ)
  let X : Fin u → ℝ := subseqU (fun i : Fin n => (i.val : ℝ)) u I
  let Y : Fin u → ℝ := fun k => (v (proj k) : ℝ)
  have hX : ∀ k : Fin u, X k = ((xi k : ℤ) : ℝ) := by
    intro k; dsimp only [X, xi]; exact zlog_subseqU_index_cast I hI k
  have hY : ∀ k : Fin u, Y k = ((yi k : ℤ) : ℝ) := by
    intro k; rfl
  have hchar_eq : zCharInt u xi yi P ξ =
      (∑ σ : Equiv.Perm (Fin u),
          Complex.exp (2 * Real.pi * Complex.I *
            (θ * ∑ k : Fin u, X k * Y (σ k)))) /
        (Fintype.card (Equiv.Perm (Fin u)) : ℂ) := by
    unfold zCharInt
    have hsum_eq : (∑ σ : Equiv.Perm (Fin u),
          zExp (θ * ((∑ k : Fin u, xi k * yi (σ k) : ℤ) : ℝ))) =
        ∑ σ : Equiv.Perm (Fin u),
          Complex.exp (2 * Real.pi * Complex.I *
            (θ * ∑ k : Fin u, X k * Y (σ k))) := by
      apply Finset.sum_congr rfl
      intro σ _
      unfold zExp
      congr 1
      have hcast : ((∑ k : Fin u, xi k * yi (σ k) : ℤ) : ℝ) =
          ∑ k : Fin u, ((xi k : ℤ) : ℝ) * ((yi (σ k) : ℤ) : ℝ) := by
        push_cast
        rfl
      have hterms : (∑ k : Fin u, ((xi k : ℤ) : ℝ) * ((yi (σ k) : ℤ) : ℝ)) =
          ∑ k : Fin u, X k * Y (σ k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hX k, hY (σ k)]
      rw [hcast, hterms]
      push_cast
      ring
    rw [hsum_eq]
    have hfac : (Fintype.card (Equiv.Perm (Fin u)) : ℂ) =
        ((Nat.factorial u : ℝ) : ℂ) := by
      rw [Fintype.card_perm, Fintype.card_fin]
      push_cast
      rfl
    rw [hfac]
    have hne : ((Nat.factorial u : ℝ) : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < (Nat.factorial u : ℝ) := by
        exact_mod_cast Nat.factorial_pos u
      exact_mod_cast hpos.ne'
    field_simp [hne]
  have hroos_app := hroos u hu X Y θ
  have hbound : ‖zCharInt u xi yi P ξ‖ ≤
      Real.exp (-c_R / (u : ℝ) ^ 3 *
        ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
          (distToInt (θ * (X i - X j) * (Y k - Y l))) ^ 2) := by
    rw [hchar_eq]
    exact hroos_app
  set S : ℝ := ∑ i : Fin u, ∑ j : Fin u, ∑ k : Fin u, ∑ l : Fin u,
      (distToInt (θ * (X i - X j) * (Y k - Y l))) ^ 2 with hS
  have hboundS : ‖zCharInt u xi yi P ξ‖ ≤ Real.exp (-c_R / (u : ℝ) ^ 3 * S) := by
    simpa only [hS] using hbound
  have hge := zlog_roos_exponent_ge (P := P) I hI (by omega : 0 < u)
    v proj hproj hur c_R hcR ξ
  dsimp only at hge
  have hle : zPsi I v P m c_R ξ ≤ c_R / (u : ℝ) ^ 3 * S := by
    rw [hS]
    simpa only [zPsi, X, Y, θ] using hge
  refine le_trans hboundS (Real.exp_le_exp.mpr ?_)
  have hneg := neg_le_neg hle
  rw [show -(c_R / (u : ℝ) ^ 3 * S) = -c_R / (u : ℝ) ^ 3 * S by ring] at hneg
  exact hneg

lemma zlog_zExp_int_theta_add {P : ℕ} [NeZero P] (z : ℤ) (ξ η : ZMod P) :
    zExp ((z : ℝ) * (((ξ + η).val : ℝ) / (P : ℝ))) =
      zExp ((z : ℝ) * ((ξ.val : ℝ) / (P : ℝ))) *
        zExp ((z : ℝ) * ((η.val : ℝ) / (P : ℝ))) := by
  classical
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast NeZero.pos P
  let q : ℕ := (ξ.val + η.val) / P
  have hmod : (ξ.val + η.val) % P + q * P = ξ.val + η.val := by
    dsimp only [q]
    rw [Nat.mul_comm]
    exact Nat.mod_add_div (ξ.val + η.val) P
  have hval_add : (ξ + η).val = (ξ.val + η.val) % P := by
    have hsum : ξ + η = ((ξ.val + η.val : ℕ) : ZMod P) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hsum, ZMod.val_natCast]
  have hNat : ((ξ + η).val : ℕ) + q * P = ξ.val + η.val := by
    rw [hval_add]
    exact hmod
  have hReal : (((ξ + η).val : ℕ) : ℝ) + (q : ℝ) * (P : ℝ) =
      (ξ.val : ℝ) + (η.val : ℝ) := by
    exact_mod_cast hNat
  have htheta : ((ξ + η).val : ℝ) / (P : ℝ) =
      (ξ.val : ℝ) / (P : ℝ) + (η.val : ℝ) / (P : ℝ) - (q : ℝ) := by
    field_simp [hPpos.ne']
    linarith [hReal]
  have harg : (z : ℝ) * (((ξ + η).val : ℝ) / (P : ℝ)) =
      ((z : ℝ) * ((ξ.val : ℝ) / (P : ℝ)) +
        (z : ℝ) * ((η.val : ℝ) / (P : ℝ))) + (-(z * (q : ℤ)) : ℤ) := by
    rw [htheta]
    push_cast
    ring
  rw [harg, zExp_add_int]
  rw [zExp_add]

lemma zlog_sqrt_sum_sq_add_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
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
    calc (∑ i ∈ s, (x i + y i) ^ 2)
        = ∑ i ∈ s, (x i ^ 2 + 2 * (x i * y i) + y i ^ 2) := by
          apply Finset.sum_congr rfl; intro i _; ring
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

lemma zlog_psi_eq_const_sum {n u r m P : ℕ} [NeZero P]
    (I : Finset (Fin n)) (hI : I.card = u) (hu : 0 < u)
    (v : Fin r → ℤ) (c_R : ℝ)
    (ξ : ZMod P) :
    let θ : ℝ := (ξ.val : ℝ) / (P : ℝ)
    let X : Fin u → ℝ := subseqU (fun i : Fin n => (i.val : ℝ)) u I
    zPsi I v P m c_R ξ =
      (c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (r : ℝ)) * (1 / (2 * (u : ℝ) ^ 2))) *
        ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin u, ∑ j : Fin u,
          ‖zExp (θ * ((X i - X j) * ((v a - v b : ℤ) : ℝ))) - 1‖ ^ 2 := by
  classical
  intro θ X
  have htheta : ∀ a b : Fin r,
      1 - ‖zPhi I (θ * ((v a - v b : ℤ) : ℝ))‖ ^ 2 =
        (1 / (2 * (u : ℝ) ^ 2)) *
          ∑ i : Fin u, ∑ j : Fin u,
            ‖zExp (θ * ((X i - X j) * ((v a - v b : ℤ) : ℝ))) - 1‖ ^ 2 := by
    intro a b
    have hrew : ∀ i j : Fin u,
        (subseqU (fun i : Fin n => (i.val : ℝ)) u I i -
          subseqU (fun i : Fin n => (i.val : ℝ)) u I j) *
            (θ * ((v a - v b : ℤ) : ℝ)) =
        θ * ((X i - X j) * ((v a - v b : ℤ) : ℝ)) := by
      intro i j
      dsimp only [X]
      ring
    rw [zlog_one_sub_normSq_subseqU I hI hu (θ * ((v a - v b : ℤ) : ℝ))]
    apply congrArg ((1 / (2 * (u : ℝ) ^ 2)) * ·)
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hrew i j]
  unfold zPsi
  dsimp only [θ] at htheta
  have hpull : (∑ a : Fin r, ∑ b : Fin r,
        (1 / (2 * (u : ℝ) ^ 2)) *
          ∑ i : Fin u, ∑ j : Fin u,
            ‖zExp (((ξ.val : ℝ) / (P : ℝ)) *
              ((X i - X j) * ((v a - v b : ℤ) : ℝ))) - 1‖ ^ 2) =
      (1 / (2 * (u : ℝ) ^ 2)) *
        ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin u, ∑ j : Fin u,
          ‖zExp (((ξ.val : ℝ) / (P : ℝ)) *
            ((X i - X j) * ((v a - v b : ℤ) : ℝ))) - 1‖ ^ 2 := by
    simp only [Finset.mul_sum]
  simp_rw [htheta]
  rw [hpull]
  ring

lemma zlog_sum_four_eq_prod {u r : ℕ}
    (f : Fin u → Fin u → Fin r → Fin r → ℝ) :
    (∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin u, ∑ j : Fin u, f i j a b) =
      ∑ q : Fin r × Fin r × Fin u × Fin u,
        f q.2.2.1 q.2.2.2 q.1 q.2.1 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro j _
  rw [Fintype.sum_prod_type]

set_option maxHeartbeats 2000000 in
lemma zlog_sqrt_Psi_add_le {n u r P : ℕ} [NeZero P]
    (I : Finset (Fin n)) (hI : I.card = u) (hu : 0 < u)
    (v : Fin r → ℤ) (m : ℕ) (_hur : u = m * r) (hr : 0 < r)
    (c_R : ℝ) (hcR : 0 < c_R)
    (ξ η : ZMod P) :
    Real.sqrt (zPsi I v P m c_R (ξ + η)) ≤
      Real.sqrt (zPsi I v P m c_R ξ) + Real.sqrt (zPsi I v P m c_R η) := by
  classical
  let X : Fin u → ℝ := subseqU (fun i : Fin n => (i.val : ℝ)) u I
  let c : Fin u → Fin u → Fin r → Fin r → ℝ := fun i j a b =>
    (X i - X j) * ((v a - v b : ℤ) : ℝ)
  let z : Fin u → Fin u → Fin r → Fin r → ℤ := fun i j a b =>
    (zIdxInt I hI i - zIdxInt I hI j) * (v a - v b)
  have hc_z : ∀ i j a b, c i j a b = ((z i j a b : ℤ) : ℝ) := by
    intro i j a b
    dsimp only [c, z, X]
    rw [zlog_subseqU_index_cast I hI i, zlog_subseqU_index_cast I hI j]
    push_cast
    ring
  let G : ZMod P → ℝ := fun ζ =>
    ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin u, ∑ j : Fin u,
      ‖zExp (((ζ.val : ℝ) / (P : ℝ)) * c i j a b) - 1‖ ^ 2
  have hA_nonneg : 0 ≤ c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (r : ℝ)) *
      (1 / (2 * (u : ℝ) ^ 2)) := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    positivity
  have hpsi_eq : ∀ ζ : ZMod P,
      zPsi I v P m c_R ζ =
        (c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (r : ℝ)) *
          (1 / (2 * (u : ℝ) ^ 2))) * G ζ := by
    intro ζ
    simpa only [G, c, X] using zlog_psi_eq_const_sum I hI hu v c_R ζ
  -- termwise triangle
  have hterm : ∀ q : Fin r × Fin r × Fin u × Fin u,
      ‖zExp ((((ξ + η).val : ℝ) / (P : ℝ)) *
          c q.2.2.1 q.2.2.2 q.1 q.2.1) - 1‖ ≤
        ‖zExp (((ξ.val : ℝ) / (P : ℝ)) * c q.2.2.1 q.2.2.2 q.1 q.2.1) - 1‖ +
        ‖zExp (((η.val : ℝ) / (P : ℝ)) * c q.2.2.1 q.2.2.2 q.1 q.2.1) - 1‖ := by
    rintro ⟨a, b, i, j⟩
    dsimp only
    rw [hc_z i j a b]
    set zz : ℤ := z i j a b
    have h1 : ((((ξ + η).val : ℝ) / (P : ℝ)) * ((zz : ℤ) : ℝ)) =
        (zz : ℝ) * (((ξ + η).val : ℝ) / (P : ℝ)) := by ring
    have h2 : (((ξ.val : ℝ) / (P : ℝ)) * ((zz : ℤ) : ℝ)) =
        (zz : ℝ) * ((ξ.val : ℝ) / (P : ℝ)) := by ring
    have h3 : (((η.val : ℝ) / (P : ℝ)) * ((zz : ℤ) : ℝ)) =
        (zz : ℝ) * ((η.val : ℝ) / (P : ℝ)) := by ring
    rw [h1, h2, h3]
    set A : ℂ := zExp ((zz : ℝ) * ((ξ.val : ℝ) / (P : ℝ))) with hA
    set B : ℂ := zExp ((zz : ℝ) * ((η.val : ℝ) / (P : ℝ))) with hB
    have hAB : zExp ((zz : ℝ) * (((ξ + η).val : ℝ) / (P : ℝ))) = A * B :=
      zlog_zExp_int_theta_add zz ξ η
    rw [hAB]
    have hdecomp : A * B - 1 = (A - 1) * B + (B - 1) := by ring
    rw [hdecomp]
    calc ‖(A - 1) * B + (B - 1)‖ ≤ ‖(A - 1) * B‖ + ‖B - 1‖ := norm_add_le _ _
      _ = ‖A - 1‖ * ‖B‖ + ‖B - 1‖ := by rw [norm_mul]
      _ = ‖A - 1‖ + ‖B - 1‖ := by
          rw [hB, zExp_norm, mul_one]
  -- sum comparison
  let x : Fin r × Fin r × Fin u × Fin u → ℝ := fun q =>
    ‖zExp (((ξ.val : ℝ) / (P : ℝ)) * c q.2.2.1 q.2.2.2 q.1 q.2.1) - 1‖
  let y : Fin r × Fin r × Fin u × Fin u → ℝ := fun q =>
    ‖zExp (((η.val : ℝ) / (P : ℝ)) * c q.2.2.1 q.2.2.2 q.1 q.2.1) - 1‖
  have hG_sum : G (ξ + η) ≤
      ∑ q : Fin r × Fin r × Fin u × Fin u, (x q + y q) ^ 2 := by
    dsimp only [G]
    rw [zlog_sum_four_eq_prod]
    apply Finset.sum_le_sum
    intro q _
    exact pow_le_pow_left₀ (norm_nonneg _) (hterm q) 2
  have hGξ_eq : G ξ = ∑ q : Fin r × Fin r × Fin u × Fin u, (x q) ^ 2 := by
    dsimp only [G, x]
    rw [zlog_sum_four_eq_prod]
  have hGη_eq : G η = ∑ q : Fin r × Fin r × Fin u × Fin u, (y q) ^ 2 := by
    dsimp only [G, y]
    rw [zlog_sum_four_eq_prod]
  have hGξ_nn : 0 ≤ G ξ := by
    rw [hGξ_eq]
    exact Finset.sum_nonneg (fun q _ => sq_nonneg _)
  have hGη_nn : 0 ≤ G η := by
    rw [hGη_eq]
    exact Finset.sum_nonneg (fun q _ => sq_nonneg _)
  have hGsum_nn : 0 ≤ G (ξ + η) := by
    dsimp only [G]
    apply Finset.sum_nonneg; intro a _
    apply Finset.sum_nonneg; intro b _
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    positivity
  have hMink := zlog_sqrt_sum_sq_add_le
    (Finset.univ : Finset (Fin r × Fin r × Fin u × Fin u)) x y
  have hG_le_sq : G (ξ + η) ≤
      (Real.sqrt (G ξ) + Real.sqrt (G η)) ^ 2 := by
    rw [hGξ_eq, hGη_eq]
    have h1 : Real.sqrt (G (ξ + η)) ≤
        Real.sqrt (∑ q : Fin r × Fin r × Fin u × Fin u, (x q + y q) ^ 2) :=
      Real.sqrt_le_sqrt hG_sum
    have h2 := le_trans h1 hMink
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rwa [Real.sq_sqrt hGsum_nn] at h3
  have hsqrtG : Real.sqrt (G (ξ + η)) ≤
      Real.sqrt (G ξ) + Real.sqrt (G η) := by
    rw [Real.sqrt_le_iff]
    refine ⟨?_, ?_⟩
    · positivity
    · exact hG_le_sq
  have hsqrt_psi : ∀ ζ : ZMod P,
      Real.sqrt (zPsi I v P m c_R ζ) =
        Real.sqrt (c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (r : ℝ)) *
          (1 / (2 * (u : ℝ) ^ 2))) * Real.sqrt (G ζ) := by
    intro ζ
    rw [hpsi_eq ζ, Real.sqrt_mul hA_nonneg]
  rw [hsqrt_psi (ξ + η), hsqrt_psi ξ, hsqrt_psi η]
  have hsqrtA_nn : 0 ≤ Real.sqrt (c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (r : ℝ)) *
      (1 / (2 * (u : ℝ) ^ 2))) := Real.sqrt_nonneg _
  calc Real.sqrt (c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (r : ℝ)) *
          (1 / (2 * (u : ℝ) ^ 2))) * Real.sqrt (G (ξ + η))
      ≤ Real.sqrt (c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (r : ℝ)) *
          (1 / (2 * (u : ℝ) ^ 2))) *
          (Real.sqrt (G ξ) + Real.sqrt (G η)) := by
        apply mul_le_mul_of_nonneg_left hsqrtG hsqrtA_nn
    _ = Real.sqrt (c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (r : ℝ)) *
          (1 / (2 * (u : ℝ) ^ 2))) * Real.sqrt (G ξ) +
        Real.sqrt (c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (r : ℝ)) *
          (1 / (2 * (u : ℝ) ^ 2))) * Real.sqrt (G η) := by ring


noncomputable def zSumsetPow {P : ℕ} [DecidableEq (ZMod P)]
    (S : Finset (ZMod P)) : ℕ → Finset (ZMod P)
  | 0 => {0}
  | k + 1 => S + zSumsetPow S k

lemma zSumsetPow_one {P : ℕ} [DecidableEq (ZMod P)] (S : Finset (ZMod P)) :
    zSumsetPow S 1 = S := by
  show S + ({0} : Finset (ZMod P)) = S
  ext x
  rw [Finset.mem_add]
  constructor
  · rintro ⟨s, hs, z, hz, rfl⟩
    simp only [Finset.mem_singleton] at hz
    subst hz
    simpa using hs
  · intro hx
    exact ⟨x, hx, 0, Finset.mem_singleton_self 0, add_zero x⟩

lemma zSumsetPow_nonempty {P : ℕ} [DecidableEq (ZMod P)] {S : Finset (ZMod P)}
    (hS : S.Nonempty) : ∀ k, (zSumsetPow S k).Nonempty := by
  intro k
  induction k with
  | zero =>
      exact ⟨0, by simp [zSumsetPow]⟩
  | succ k ih =>
      obtain ⟨s, hs⟩ := hS
      obtain ⟨x, hx⟩ := ih
      refine ⟨s + x, ?_⟩
      exact Finset.mem_add.mpr ⟨s, hs, x, hx, rfl⟩

lemma zSumsetPow_sqrt_le {P : ℕ} [DecidableEq (ZMod P)] (Ψ : ZMod P → ℝ)
    (hsub : ∀ ξ η : ZMod P,
      Real.sqrt (Ψ (ξ + η)) ≤ Real.sqrt (Ψ ξ) + Real.sqrt (Ψ η))
    (_hΨnn : ∀ ξ, 0 ≤ Ψ ξ)
    (S : Finset (ZMod P)) (t0 : ℝ) (_ht0 : 0 ≤ t0)
    (hS : ∀ ξ ∈ S, Ψ ξ ≤ t0) :
    ∀ k : ℕ, 1 ≤ k → ∀ ξ ∈ zSumsetPow S k,
      Real.sqrt (Ψ ξ) ≤ (k : ℝ) * Real.sqrt t0 := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
      intro hk ξ hξ
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hξS : ξ ∈ S := by
          have h1 : zSumsetPow S (0 + 1) = zSumsetPow S 1 := rfl
          rw [h1, zSumsetPow_one] at hξ
          exact hξ
        have hle := hS ξ hξS
        have hsq := Real.sqrt_le_sqrt hle
        simpa using hsq
      · rcases Finset.mem_add.mp hξ with ⟨a, haS, b, hb, rfl⟩
        have h1 : Real.sqrt (Ψ (a + b)) ≤ Real.sqrt (Ψ a) + Real.sqrt (Ψ b) :=
          hsub a b
        have ha_le : Real.sqrt (Ψ a) ≤ Real.sqrt t0 := by
          apply Real.sqrt_le_sqrt (hS a haS)
        have hb_le : Real.sqrt (Ψ b) ≤ (k : ℝ) * Real.sqrt t0 :=
          ih hkpos b hb
        have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        calc Real.sqrt (Ψ (a + b))
            ≤ Real.sqrt (Ψ a) + Real.sqrt (Ψ b) := h1
          _ ≤ Real.sqrt t0 + (k : ℝ) * Real.sqrt t0 := add_le_add ha_le hb_le
          _ = ((k + 1 : ℕ) : ℝ) * Real.sqrt t0 := by push_cast; ring

lemma zSumsetPow_psi_le {P : ℕ} [DecidableEq (ZMod P)] (Ψ : ZMod P → ℝ)
    (hsub : ∀ ξ η : ZMod P,
      Real.sqrt (Ψ (ξ + η)) ≤ Real.sqrt (Ψ ξ) + Real.sqrt (Ψ η))
    (hΨnn : ∀ ξ, 0 ≤ Ψ ξ)
    (S : Finset (ZMod P)) (t0 : ℝ) (ht0 : 0 ≤ t0)
    (hS : ∀ ξ ∈ S, Ψ ξ ≤ t0) :
    ∀ k : ℕ, 1 ≤ k → ∀ ξ ∈ zSumsetPow S k, Ψ ξ ≤ (k : ℝ) ^ 2 * t0 := by
  intro k hk ξ hξ
  have hsqrt := zSumsetPow_sqrt_le Ψ hsub hΨnn S t0 ht0 hS k hk ξ hξ
  have hnn := hΨnn ξ
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  rw [Real.sq_sqrt hnn] at hsq
  have hRHS : ((k : ℝ) * Real.sqrt t0) ^ 2 = (k : ℝ) ^ 2 * t0 := by
    rw [mul_pow, Real.sq_sqrt ht0]
  rwa [hRHS] at hsq

lemma zlog_floor_ge_half_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    x / 2 ≤ (Nat.floor x : ℝ) := by
  rcases le_total 2 x with h2 | h2
  · have h := Nat.lt_floor_add_one x
    linarith
  · have hfloor : 1 ≤ Nat.floor x :=
      Nat.le_floor (by exact_mod_cast hx)
    have h1 : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hfloor
    linarith

lemma zlog_card_sumsetPow_ge {P : ℕ} (hP : Nat.Prime P) (S : Finset (ZMod P))
    (hS : S.Nonempty) :
    ∀ k : ℕ, 1 ≤ k →
      min P (k * S.card - (k - 1)) ≤ (zSumsetPow S k).card := by
  haveI : NeZero P := ⟨hP.ne_zero⟩
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have h1 : zSumsetPow S 1 = S := zSumsetPow_one S
        rw [h1]
        have hcardle : S.card ≤ P := by
          calc S.card ≤ (Finset.univ : Finset (ZMod P)).card := Finset.card_le_univ _
            _ = P := by rw [Finset.card_univ, ZMod.card]
        have hmin : min P (1 * S.card - (1 - 1)) = S.card := by
          simp only [one_mul, Nat.sub_zero, Nat.sub_self]
          exact Nat.min_eq_right hcardle
        rw [hmin]
      · have hSne := zSumsetPow_nonempty hS k
        let T := zSumsetPow S k
        have hcd := ZMod.cauchy_davenport hP hS hSne
        change min P (S.card + T.card - 1) ≤ (S + T).card at hcd
        change min P ((k + 1) * S.card - (k + 1 - 1)) ≤ (S + T).card
        by_cases hTp : T.card = P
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
        · have hTlt : T.card < P := by
            have hle : T.card ≤ P := by
              calc T.card ≤ (Finset.univ : Finset (ZMod P)).card := Finset.card_le_univ _
                _ = P := by rw [Finset.card_univ, ZMod.card]
            omega
          have hIH : min P (k * S.card - (k - 1)) ≤ T.card := ih hkpos
          have hXle : k * S.card - (k - 1) ≤ T.card := by
            by_cases hle : k * S.card - (k - 1) ≤ P
            · rw [Nat.min_eq_right hle] at hIH
              exact hIH
            · have hge : P ≤ k * S.card - (k - 1) := le_of_not_ge hle
              rw [Nat.min_eq_left hge] at hIH
              omega
          have hSpos : 1 ≤ S.card := Nat.succ_le_of_lt (Finset.card_pos.mpr hS)
          have harith : (k + 1) * S.card - (k + 1 - 1) ≤ S.card + T.card - 1 := by
            have hmul : (k + 1) * S.card = S.card + k * S.card := by ring
            have hm1 : k + 1 - 1 = k := by omega
            rw [hmul, hm1]
            omega
          have hmono : min P ((k + 1) * S.card - (k + 1 - 1)) ≤
              min P (S.card + T.card - 1) := by
            by_cases hca : P ≤ (k + 1) * S.card - (k + 1 - 1)
            · rw [Nat.min_eq_left hca]
              have hPb : P ≤ S.card + T.card - 1 := le_trans hca harith
              rw [Nat.min_eq_left hPb]
            · have hca' : (k + 1) * S.card - (k + 1 - 1) ≤ P := le_of_not_ge hca
              rw [Nat.min_eq_right hca']
              exact le_min hca' harith
          exact le_trans hmono hcd

lemma zlog_exp_neg_one_le_half : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have h := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ -Real.log 2 by linarith)
  have h2 : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rwa [h2] at h

lemma zlog_weighted_geom_sum_le (N : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * r ^ k) ≤ 4 := by
  have hident : ∀ N : ℕ,
      (1 - r) ^ 2 * (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * r ^ k) =
        1 - ((N : ℝ) + 1) * r ^ N + (N : ℝ) * r ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        push_cast
        ring
  have hle1 : (1 - r) ^ 2 *
      (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * r ^ k) ≤ 1 := by
    rw [hident N]
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
    have hnonneg : 0 ≤ ((N : ℝ) + 1) * r ^ N - (N : ℝ) * r ^ (N + 1) := by
      have : (N : ℝ) * r ^ (N + 1) ≤ (N : ℝ) * r ^ N := by
        apply mul_le_mul_of_nonneg_left _ hN0
        rw [pow_succ]
        nlinarith [hr0, hrN]
      nlinarith [hrN, hN0]
    linarith
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * r ^ k := by
    apply Finset.sum_nonneg
    intro k _
    positivity
  have hden : (1 / 4 : ℝ) ≤ (1 - r) ^ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - r := by linarith
    nlinarith
  nlinarith

lemma zlog_shell_sum_le_four (N : ℕ) :
    (∑ k ∈ Finset.range N, Real.exp (-(k : ℝ)) * Real.sqrt ((k : ℝ) + 1)) ≤ 4 := by
  have hr0 : 0 ≤ Real.exp (-1) := le_of_lt (Real.exp_pos _)
  have hr : Real.exp (-1) ≤ (1 / 2 : ℝ) := zlog_exp_neg_one_le_half
  have hpow : ∀ k : ℕ, Real.exp (-(k : ℝ)) = (Real.exp (-1)) ^ k := by
    intro k
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hstep : ∀ k ∈ Finset.range N,
      Real.exp (-(k : ℝ)) * Real.sqrt ((k : ℝ) + 1) ≤
        ((k : ℝ) + 1) * (Real.exp (-1)) ^ k := by
    intro k _
    rw [hpow k]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hsqrt : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
      have h := Real.sqrt_le_sqrt (show (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at h
    have hexp_nn : 0 ≤ (Real.exp (-1)) ^ k := pow_nonneg hr0 k
    nlinarith
  calc (∑ k ∈ Finset.range N, Real.exp (-(k : ℝ)) * Real.sqrt ((k : ℝ) + 1))
      ≤ ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * (Real.exp (-1)) ^ k :=
        Finset.sum_le_sum hstep
    _ ≤ 4 := zlog_weighted_geom_sum_le N (Real.exp (-1)) hr0 hr

set_option maxHeartbeats 4000000 in
lemma zlog_cd_shell_bound {P : ℕ} [NeZero P] (hP : Nat.Prime P)
    (Ψ : ZMod P → ℝ) (hΨnn : ∀ ξ, 0 ≤ Ψ ξ) (hΨ0 : Ψ 0 = 0)
    (hsub : ∀ ξ η : ZMod P,
      Real.sqrt (Ψ (ξ + η)) ≤ Real.sqrt (Ψ ξ) + Real.sqrt (Ψ η))
    (T : ℝ) (hT : 0 < T)
    (κ : ℝ) (hκ1 : κ < 1)
    (hlevel : ((Finset.univ.filter fun ξ : ZMod P => Ψ ξ ≤ T).card : ℝ) /
      (P : ℝ) ≤ κ) :
    (1 / (P : ℝ)) * ∑ ξ : ZMod P, Real.exp (-Ψ ξ) ≤
      8 * κ / Real.sqrt T + T / (P : ℝ) + Real.exp (-(T - 1)) := by
  classical
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast NeZero.pos P
  have hTnn : 0 ≤ T := le_of_lt hT
  let E : Finset (ZMod P) :=
    Finset.univ.filter fun ξ : ZMod P => Ψ ξ ≤ T
  have hE_nonempty : E.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hΨ0]
    exact hTnn
  have hE_card_lt_P : E.card < P := by
    have h1 : (E.card : ℝ) / (P : ℝ) ≤ κ := hlevel
    have h2 : (E.card : ℝ) / (P : ℝ) < 1 := lt_of_le_of_lt h1 hκ1
    rw [div_lt_one hPpos] at h2
    exact_mod_cast h2
  let N : ℕ := Nat.floor T
  have hNleT : (N : ℝ) ≤ T := by
    dsimp only [N]
    exact Nat.floor_le hTnn
  have hTleN : T < (N : ℝ) + 1 := by
    dsimp only [N]
    exact Nat.lt_floor_add_one T
  have hN_ge : T - 1 ≤ (N : ℝ) := by
    linarith
  -- level set bound for each k
  have hlevel_k : ∀ k : ℕ, k < N →
      ((Finset.univ.filter fun ξ : ZMod P => Ψ ξ ≤ (k : ℝ) + 1).card : ℝ) /
        (P : ℝ) ≤
        2 * Real.sqrt ((k : ℝ) + 1) / Real.sqrt T * κ + 1 / (P : ℝ) := by
    intro k hk
    let S : Finset (ZMod P) :=
      Finset.univ.filter fun ξ : ZMod P => Ψ ξ ≤ (k : ℝ) + 1
    have hS_nonempty : S.Nonempty := by
      refine ⟨0, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hΨ0]
      have : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      exact this
    have hk_le_T : (k : ℝ) + 1 ≤ T := by
      have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by
        have : k + 1 ≤ N := Nat.succ_le_of_lt hk
        exact_mod_cast this
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let mk : ℕ := Nat.floor (Real.sqrt (T / ((k : ℝ) + 1)))
    have h1 : (1 : ℝ) ≤ T / ((k : ℝ) + 1) := by
      rw [le_div_iff₀ hk_pos]
      linarith
    have hm_pos : 1 ≤ mk := by
      have hsqrt : ((1 : ℕ) : ℝ) ≤ Real.sqrt (T / ((k : ℝ) + 1)) := by
        have h := Real.sqrt_le_sqrt h1
        simpa only [Nat.cast_one, Real.sqrt_one] using h
      exact Nat.le_floor hsqrt
    have hm_half : (1 / 2 : ℝ) * Real.sqrt (T / ((k : ℝ) + 1)) ≤ (mk : ℝ) := by
      have hx1 : (1 : ℝ) ≤ Real.sqrt (T / ((k : ℝ) + 1)) := by
        have h := Real.sqrt_le_sqrt h1
        simpa only [Real.sqrt_one] using h
      have hhalf := zlog_floor_ge_half_of_one_le hx1
      dsimp only [mk]
      rw [one_div, inv_mul_eq_div]
      exact hhalf
    have hm_le_sqrt : (mk : ℝ) ≤ Real.sqrt (T / ((k : ℝ) + 1)) := by
      dsimp only [mk]
      exact Nat.floor_le (Real.sqrt_nonneg _)
    have hm_sq_le : (mk : ℝ) ^ 2 * ((k : ℝ) + 1) ≤ T := by
      have h1 : ((mk : ℝ) ^ 2) ≤ (Real.sqrt (T / ((k : ℝ) + 1))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg mk) hm_le_sqrt 2
      rw [Real.sq_sqrt (div_pos hT hk_pos).le] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hk_pos)
      have h3 : T / ((k : ℝ) + 1) * ((k : ℝ) + 1) = T := by
        field_simp [hk_pos.ne']
      linarith
    have hsubset : zSumsetPow S mk ⊆ E := by
      intro ξ hξ
      have hψ := zSumsetPow_psi_le Ψ hsub hΨnn S ((k : ℝ) + 1) (le_of_lt hk_pos)
        (by intro x hx; exact (Finset.mem_filter.mp hx).2) mk hm_pos ξ hξ
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      linarith [hm_sq_le]
    have hCD := zlog_card_sumsetPow_ge hP S hS_nonempty mk hm_pos
    have hSne := zSumsetPow_nonempty hS_nonempty mk
    have hCardLe := Finset.card_le_card hsubset
    have hmin_le : min P (mk * S.card - (mk - 1)) ≤ E.card := le_trans hCD hCardLe
    have harith : mk * S.card - (mk - 1) ≤ E.card := by
      by_cases hle : mk * S.card - (mk - 1) ≤ P
      · rw [Nat.min_eq_right hle] at hmin_le
        exact hmin_le
      · have hge : P ≤ mk * S.card - (mk - 1) := le_of_not_ge hle
        rw [Nat.min_eq_left hge] at hmin_le
        omega
    have hmk_pos : (0 : ℝ) < (mk : ℝ) := by exact_mod_cast hm_pos
    have hmk_ne : (mk : ℝ) ≠ 0 := hmk_pos.ne'
    have hmk_inv : (1 : ℝ) / (mk : ℝ) ≤
        2 * Real.sqrt ((k : ℝ) + 1) / Real.sqrt T := by
      have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
      have hsqrt_k_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk_pos
      have h1 : (1 : ℝ) / (mk : ℝ) ≤
          1 / ((1 / 2 : ℝ) * Real.sqrt (T / ((k : ℝ) + 1))) := by
        apply one_div_le_one_div_of_le (by positivity) hm_half
      have h2 : (1 / 2 : ℝ) * Real.sqrt (T / ((k : ℝ) + 1)) =
          Real.sqrt T / (2 * Real.sqrt ((k : ℝ) + 1)) := by
        rw [Real.sqrt_div hTnn]
        field_simp [hsqrt_k_pos.ne']
      rw [h2] at h1
      have h3 : (1 : ℝ) / (Real.sqrt T / (2 * Real.sqrt ((k : ℝ) + 1))) =
          2 * Real.sqrt ((k : ℝ) + 1) / Real.sqrt T := by
        field_simp [hsqrtT_pos.ne']
      rwa [h3] at h1
    have hS_card_le : (S.card : ℝ) / (P : ℝ) ≤
        2 * Real.sqrt ((k : ℝ) + 1) / Real.sqrt T * κ + 1 / (P : ℝ) := by
      have h1 : (mk : ℝ) * (S.card : ℝ) - ((mk : ℝ) - 1) ≤ (E.card : ℝ) := by
        have hle_sub : mk - 1 ≤ mk * S.card := by
          have hS1 : 1 ≤ S.card := Nat.succ_le_of_lt (Finset.card_pos.mpr hS_nonempty)
          calc mk - 1 ≤ mk := Nat.sub_le _ _
            _ = mk * 1 := (Nat.mul_one mk).symm
            _ ≤ mk * S.card := Nat.mul_le_mul_left mk hS1
        have hcast : (((mk * S.card - (mk - 1) : ℕ)) : ℝ) =
            (mk : ℝ) * (S.card : ℝ) - ((mk : ℝ) - 1) := by
          rw [Nat.cast_sub hle_sub, Nat.cast_sub (by omega : 1 ≤ mk)]
          push_cast
          ring
        rw [← hcast]
        exact_mod_cast harith
      have h2 : (S.card : ℝ) ≤ (E.card : ℝ) / (mk : ℝ) + 1 := by
        have : (mk : ℝ) * (S.card : ℝ) ≤ (E.card : ℝ) + ((mk : ℝ) - 1) := by
          linarith
        have h3 : (S.card : ℝ) ≤ ((E.card : ℝ) + ((mk : ℝ) - 1)) / (mk : ℝ) := by
          rw [le_div_iff₀ hmk_pos]
          rw [mul_comm]
          exact this
        have h4 : ((E.card : ℝ) + ((mk : ℝ) - 1)) / (mk : ℝ) =
            (E.card : ℝ) / (mk : ℝ) + 1 - 1 / (mk : ℝ) := by
          field_simp [hmk_ne]
          ring
        have h5 : (0 : ℝ) ≤ 1 / (mk : ℝ) := by positivity
        linarith
      have h4 : (E.card : ℝ) / (P : ℝ) ≤ κ := by
        simpa [E] using hlevel
      have hκnn : 0 ≤ κ := le_trans (by positivity) h4
      have h2' : (S.card : ℝ) / (P : ℝ) ≤
          ((E.card : ℝ) / (mk : ℝ) + 1) / (P : ℝ) :=
        div_le_div_of_nonneg_right h2 (le_of_lt hPpos)
      have hsplit : ((E.card : ℝ) / (mk : ℝ) + 1) / (P : ℝ) =
          ((E.card : ℝ) / (P : ℝ)) * (1 / (mk : ℝ)) + 1 / (P : ℝ) := by
        field_simp [hPpos.ne', hmk_ne]
      rw [hsplit] at h2'
      have h6 : ((E.card : ℝ) / (P : ℝ)) * (1 / (mk : ℝ)) ≤
          κ * (1 / (mk : ℝ)) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      have h7 : κ * (1 / (mk : ℝ)) ≤
          κ * (2 * Real.sqrt ((k : ℝ) + 1) / Real.sqrt T) :=
        mul_le_mul_of_nonneg_left hmk_inv hκnn
      linarith
    simpa [S] using hS_card_le
  -- pointwise shell majorant
  have hpoint : ∀ ξ : ZMod P, Real.exp (-Ψ ξ) ≤
      (∑ k ∈ Finset.range N,
          if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0) +
        (if (N : ℝ) ≤ Ψ ξ then Real.exp (-(N : ℝ)) else 0) := by
    intro ξ
    by_cases hNle : (N : ℝ) ≤ Ψ ξ
    · rw [if_pos hNle]
      have hexp_le : Real.exp (-Ψ ξ) ≤ Real.exp (-(N : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N,
          if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0 := by
        apply Finset.sum_nonneg
        intro k _
        split_ifs <;> positivity
      linarith
    · have hlt : Ψ ξ < (N : ℝ) := lt_of_not_ge hNle
      rw [if_neg hNle, add_zero]
      have hNpos : 0 < N := by
        by_contra h0
        have hN0 : N = 0 := by omega
        have : Ψ ξ < 0 := by simpa [hN0] using hlt
        linarith [hΨnn ξ]
      let k : ℕ := Nat.floor (Ψ ξ)
      have hk_psi : (k : ℝ) ≤ Ψ ξ := Nat.floor_le (hΨnn ξ)
      have hpsi_k : Ψ ξ < (k : ℝ) + 1 := by
        dsimp only [k]
        exact Nat.lt_floor_add_one (Ψ ξ)
      have hk_lt : k < N := by
        by_contra hge
        have hgeN : N ≤ k := by omega
        have hNR : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgeN
        linarith
      have hmem : k ∈ Finset.range N := Finset.mem_range.mpr hk_lt
      have hcond : Ψ ξ ≤ (k : ℝ) + 1 := le_of_lt hpsi_k
      have hterm : (if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0) =
          Real.exp (-(k : ℝ)) := if_pos hcond
      have hsingle : Real.exp (-(k : ℝ)) ≤ ∑ j ∈ Finset.range N,
          if Ψ ξ ≤ (j : ℝ) + 1 then Real.exp (-(j : ℝ)) else 0 := by
        rw [← hterm]
        exact Finset.single_le_sum
          (f := fun j : ℕ => if Ψ ξ ≤ (j : ℝ) + 1 then Real.exp (-(j : ℝ)) else 0)
          (fun j _ => by split_ifs <;> positivity) hmem
      have hexp_le : Real.exp (-Ψ ξ) ≤ Real.exp (-(k : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
  have hsum_point : (∑ ξ : ZMod P, Real.exp (-Ψ ξ)) ≤
      (∑ ξ : ZMod P,
        ((∑ k ∈ Finset.range N,
            if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0) +
          (if (N : ℝ) ≤ Ψ ξ then Real.exp (-(N : ℝ)) else 0))) :=
    Finset.sum_le_sum (fun ξ _ => hpoint ξ)
  have hsum_split : (∑ ξ : ZMod P,
        ((∑ k ∈ Finset.range N,
            if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0) +
          (if (N : ℝ) ≤ Ψ ξ then Real.exp (-(N : ℝ)) else 0))) =
      (∑ k ∈ Finset.range N,
        ∑ ξ : ZMod P,
          if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0) +
      (∑ ξ : ZMod P,
        if (N : ℝ) ≤ Ψ ξ then Real.exp (-(N : ℝ)) else 0) := by
    rw [Finset.sum_add_distrib]
    exact congrArg (· + ∑ ξ : ZMod P, if (N : ℝ) ≤ Ψ ξ then Real.exp (-(N : ℝ)) else 0)
      Finset.sum_comm
  -- bound each shell
  have hshell : ∀ k ∈ Finset.range N,
      (1 / (P : ℝ)) * (∑ ξ : ZMod P,
          if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0) ≤
        Real.exp (-(k : ℝ)) *
          (2 * Real.sqrt ((k : ℝ) + 1) / Real.sqrt T * κ + 1 / (P : ℝ)) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hsum_ite : (∑ ξ : ZMod P,
          if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0) =
        Real.exp (-(k : ℝ)) *
          ((Finset.univ.filter fun ξ : ZMod P => Ψ ξ ≤ (k : ℝ) + 1).card : ℝ) := by
      calc (∑ ξ : ZMod P,
            if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0)
          = ∑ ξ : ZMod P, Real.exp (-(k : ℝ)) *
              (if Ψ ξ ≤ (k : ℝ) + 1 then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro ξ _
              split_ifs <;> ring
        _ = Real.exp (-(k : ℝ)) * ∑ ξ : ZMod P,
              (if Ψ ξ ≤ (k : ℝ) + 1 then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
        _ = Real.exp (-(k : ℝ)) *
              ((Finset.univ.filter fun ξ : ZMod P =>
                Ψ ξ ≤ (k : ℝ) + 1).card : ℝ) := by
              rw [Finset.sum_boole]
    rw [hsum_ite]
    have hlevel' := hlevel_k k hkN
    calc (1 / (P : ℝ)) * (Real.exp (-(k : ℝ)) *
          ((Finset.univ.filter fun ξ : ZMod P => Ψ ξ ≤ (k : ℝ) + 1).card : ℝ))
        = Real.exp (-(k : ℝ)) *
            (((Finset.univ.filter fun ξ : ZMod P => Ψ ξ ≤ (k : ℝ) + 1).card : ℝ) /
              (P : ℝ)) := by ring
      _ ≤ Real.exp (-(k : ℝ)) *
            (2 * Real.sqrt ((k : ℝ) + 1) / Real.sqrt T * κ + 1 / (P : ℝ)) :=
          mul_le_mul_of_nonneg_left hlevel' (le_of_lt (Real.exp_pos _))
  have htail : (1 / (P : ℝ)) * (∑ ξ : ZMod P,
        if (N : ℝ) ≤ Ψ ξ then Real.exp (-(N : ℝ)) else 0) ≤
      Real.exp (-(N : ℝ)) := by
    have hsum_ite : (∑ ξ : ZMod P,
          if (N : ℝ) ≤ Ψ ξ then Real.exp (-(N : ℝ)) else 0) =
        Real.exp (-(N : ℝ)) *
          ((Finset.univ.filter fun ξ : ZMod P => (N : ℝ) ≤ Ψ ξ).card : ℝ) := by
      calc (∑ ξ : ZMod P,
            if (N : ℝ) ≤ Ψ ξ then Real.exp (-(N : ℝ)) else 0)
          = ∑ ξ : ZMod P, Real.exp (-(N : ℝ)) *
              (if (N : ℝ) ≤ Ψ ξ then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro ξ _
              split_ifs <;> ring
        _ = Real.exp (-(N : ℝ)) * ∑ ξ : ZMod P,
              (if (N : ℝ) ≤ Ψ ξ then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
        _ = Real.exp (-(N : ℝ)) *
              ((Finset.univ.filter fun ξ : ZMod P =>
                (N : ℝ) ≤ Ψ ξ).card : ℝ) := by
              rw [Finset.sum_boole]
    rw [hsum_ite]
    have hcard_le : ((Finset.univ.filter fun ξ : ZMod P =>
        (N : ℝ) ≤ Ψ ξ).card : ℝ) ≤ (P : ℝ) := by
      have h1 : (Finset.univ.filter fun ξ : ZMod P =>
          (N : ℝ) ≤ Ψ ξ).card ≤ (Finset.univ : Finset (ZMod P)).card :=
        Finset.card_le_univ _
      have h2 : ((Finset.univ : Finset (ZMod P)).card : ℝ) = (P : ℝ) := by
        rw [Finset.card_univ, ZMod.card]
      exact_mod_cast le_trans h1 (le_of_eq (by exact_mod_cast h2))
    have hfac_le : (1 / (P : ℝ)) *
        ((Finset.univ.filter fun ξ : ZMod P => (N : ℝ) ≤ Ψ ξ).card : ℝ) ≤ 1 := by
      rw [one_div, inv_mul_eq_div]
      exact (div_le_one hPpos).mpr hcard_le
    calc (1 / (P : ℝ)) * (Real.exp (-(N : ℝ)) *
          ((Finset.univ.filter fun ξ : ZMod P => (N : ℝ) ≤ Ψ ξ).card : ℝ))
        = Real.exp (-(N : ℝ)) * ((1 / (P : ℝ)) *
            ((Finset.univ.filter fun ξ : ZMod P => (N : ℝ) ≤ Ψ ξ).card : ℝ)) := by ring
      _ ≤ Real.exp (-(N : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hfac_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(N : ℝ)) := mul_one _
  have hκnn : 0 ≤ κ := by
    have h4 : ((Finset.univ.filter fun ξ : ZMod P => Ψ ξ ≤ T).card : ℝ) /
        (P : ℝ) ≤ κ := hlevel
    exact le_trans (by positivity) h4
  have hshell_sum_bound :
      (1 / (P : ℝ)) * (∑ k ∈ Finset.range N,
        ∑ ξ : ZMod P,
          if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0) ≤
      (8 * κ / Real.sqrt T) + (N : ℝ) / (P : ℝ) := by
    have h1 : (1 / (P : ℝ)) * (∑ k ∈ Finset.range N,
          ∑ ξ : ZMod P,
            if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0) =
        ∑ k ∈ Finset.range N, (1 / (P : ℝ)) * (∑ ξ : ZMod P,
          if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0) := by
      rw [Finset.mul_sum]
    rw [h1]
    calc (∑ k ∈ Finset.range N, (1 / (P : ℝ)) * (∑ ξ : ZMod P,
            if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0))
        ≤ ∑ k ∈ Finset.range N, Real.exp (-(k : ℝ)) *
            (2 * Real.sqrt ((k : ℝ) + 1) / Real.sqrt T * κ + 1 / (P : ℝ)) :=
          Finset.sum_le_sum hshell
      _ = (2 * κ / Real.sqrt T) *
            (∑ k ∈ Finset.range N, Real.exp (-(k : ℝ)) * Real.sqrt ((k : ℝ) + 1)) +
          (∑ k ∈ Finset.range N, Real.exp (-(k : ℝ))) / (P : ℝ) := by
          have hterm : ∀ k : ℕ,
              Real.exp (-(k : ℝ)) *
                (2 * Real.sqrt ((k : ℝ) + 1) / Real.sqrt T * κ + 1 / (P : ℝ)) =
              (2 * κ / Real.sqrt T) *
                (Real.exp (-(k : ℝ)) * Real.sqrt ((k : ℝ) + 1)) +
              Real.exp (-(k : ℝ)) * (1 / (P : ℝ)) := by
            intro k; ring
          rw [Finset.sum_congr rfl (fun k _ => hterm k)]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [div_eq_mul_inv, one_div]
          ring
      _ ≤ (2 * κ / Real.sqrt T) * 4 + (N : ℝ) / (P : ℝ) := by
          have hsh := zlog_shell_sum_le_four N
          have hcoef : 0 ≤ 2 * κ / Real.sqrt T := by
            have hTpos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
            positivity
          have h1' := mul_le_mul_of_nonneg_left hsh hcoef
          have h2' : (∑ k ∈ Finset.range N, Real.exp (-(k : ℝ))) ≤ (N : ℝ) := by
            calc (∑ k ∈ Finset.range N, Real.exp (-(k : ℝ)))
                ≤ ∑ k ∈ Finset.range N, (1 : ℝ) := by
                  apply Finset.sum_le_sum
                  intro k _
                  have : -(k : ℝ) ≤ 0 := by
                    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                    linarith
                  rw [← Real.exp_zero]
                  exact Real.exp_le_exp.mpr this
              _ = (N : ℝ) := by simp
          have h3' : (∑ k ∈ Finset.range N, Real.exp (-(k : ℝ))) / (P : ℝ) ≤
              (N : ℝ) / (P : ℝ) :=
            div_le_div_of_nonneg_right h2' (le_of_lt hPpos)
          linarith [h1', h3']
      _ = 8 * κ / Real.sqrt T + (N : ℝ) / (P : ℝ) := by ring
  have hmain_split : (1 / (P : ℝ)) * (∑ ξ : ZMod P, Real.exp (-Ψ ξ)) ≤
      (1 / (P : ℝ)) * (∑ k ∈ Finset.range N,
        ∑ ξ : ZMod P,
          if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0) +
      Real.exp (-(N : ℝ)) := by
    calc (1 / (P : ℝ)) * (∑ ξ : ZMod P, Real.exp (-Ψ ξ))
        ≤ (1 / (P : ℝ)) * (∑ ξ : ZMod P,
            ((∑ k ∈ Finset.range N,
                if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0) +
              (if (N : ℝ) ≤ Ψ ξ then Real.exp (-(N : ℝ)) else 0))) :=
          mul_le_mul_of_nonneg_left hsum_point (by positivity)
      _ = (1 / (P : ℝ)) * ((∑ k ∈ Finset.range N,
            ∑ ξ : ZMod P,
              if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0) +
          (∑ ξ : ZMod P,
            if (N : ℝ) ≤ Ψ ξ then Real.exp (-(N : ℝ)) else 0)) := by rw [hsum_split]
      _ = (1 / (P : ℝ)) * (∑ k ∈ Finset.range N,
            ∑ ξ : ZMod P,
              if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0) +
          (1 / (P : ℝ)) * (∑ ξ : ZMod P,
            if (N : ℝ) ≤ Ψ ξ then Real.exp (-(N : ℝ)) else 0) := by ring
      _ ≤ (1 / (P : ℝ)) * (∑ k ∈ Finset.range N,
            ∑ ξ : ZMod P,
              if Ψ ξ ≤ (k : ℝ) + 1 then Real.exp (-(k : ℝ)) else 0) +
          Real.exp (-(N : ℝ)) := by linarith [htail]
  calc (1 / (P : ℝ)) * (∑ ξ : ZMod P, Real.exp (-Ψ ξ))
      ≤ (8 * κ / Real.sqrt T) + (N : ℝ) / (P : ℝ) + Real.exp (-(N : ℝ)) := by
        linarith [hmain_split, hshell_sum_bound]
    _ ≤ 8 * κ / Real.sqrt T + T / (P : ℝ) + Real.exp (-(T - 1)) := by
        have hNP : (N : ℝ) / (P : ℝ) ≤ T / (P : ℝ) :=
          div_le_div_of_nonneg_right hNleT (le_of_lt hPpos)
        have hexp_le : Real.exp (-(N : ℝ)) ≤ Real.exp (-(T - 1)) :=
          Real.exp_le_exp.mpr (by linarith [hN_ge])
        calc 8 * κ / Real.sqrt T + (N : ℝ) / (P : ℝ) + Real.exp (-(N : ℝ))
            = 8 * κ / Real.sqrt T + ((N : ℝ) / (P : ℝ) + Real.exp (-(N : ℝ))) := by ring
          _ ≤ 8 * κ / Real.sqrt T + ((T : ℝ) / (P : ℝ) + Real.exp (-(T - 1))) :=
              add_le_add (le_refl _) (add_le_add hNP hexp_le)
          _ = 8 * κ / Real.sqrt T + T / (P : ℝ) + Real.exp (-(T - 1)) := by ring


lemma zPhi_norm_neg {n : ℕ} (I : Finset (Fin n)) (ζ : ℝ) :
    ‖zPhi I (-ζ)‖ = ‖zPhi I ζ‖ := by
  classical
  have hconj : zPhi I (-ζ) = starRingEnd ℂ (zPhi I ζ) := by
    unfold zPhi
    rw [map_mul, map_sum, map_inv₀, Complex.conj_ofReal]
    apply congrArg (((I.card : ℂ)⁻¹) * ·)
    apply Finset.sum_congr rfl
    intro x _
    have harg : (x.val : ℝ) * (-ζ) = -((x.val : ℝ) * ζ) := by ring
    rw [harg, ← zExp_conj]
  rw [hconj, Complex.norm_conj]

lemma zlog_int_natAbs_cast (m : ℤ) : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

lemma zlog_zmod_card_eq_fin_card {P : ℕ} [NeZero P]
    (p : ZMod P → Prop) [DecidablePred p] :
    ((Finset.univ.filter fun ξ : ZMod P => p ξ).card) =
      ((Finset.univ.filter fun j : Fin P => p ((j.val : ℕ) : ZMod P)).card) := by
  classical
  symm
  refine Finset.card_bij
    (fun (j : Fin P) _ => (((j.val : ℕ) : ZMod P))) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, hj.2⟩
  · intro j1 _ j2 _ h
    apply Fin.ext
    have hval := congrArg ZMod.val h
    simpa [ZMod.val_cast_of_lt j1.isLt, ZMod.val_cast_of_lt j2.isLt] using hval
  · intro ξ hξ
    rw [Finset.mem_filter] at hξ
    refine ⟨⟨ξ.val, ZMod.val_lt ξ⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcast : (((ξ.val : ℕ) : ZMod P)) = ξ := ZMod.natCast_zmod_val ξ
      simpa [hcast] using hξ.2
    · exact ZMod.natCast_zmod_val ξ

lemma zlog_subgroup_mdl_zmod {P : ℕ} [NeZero P]
    (n : ℕ) (hn : 2 ≤ n)
    (V : Finset ℤ) (hV_ne : V.Nonempty) (hV_nz : ∀ v ∈ V, v ≠ 0)
    (hV_card : V.card ≤ n)
    (_hP_pos : 0 < P)
    (hP_large : ∀ v ∈ V, 24 * n * v.natAbs < P) :
    ((Finset.univ.filter fun ξ : ZMod P =>
        (2 : ℝ) * (V.card : ℝ) ≤
          (3 : ℝ) * ((V.filter fun v : ℤ =>
            distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤
              5 / (8 * (n : ℝ))).card : ℝ)).card : ℝ) /
      (P : ℝ) ≤ (200000000 : ℝ) / ((n : ℝ) * (V.card : ℝ)) := by
  classical
  have hFin := subgroup_mdl_zmod_prime_bridge n hn V hV_ne hV_nz hV_card P
    _hP_pos hP_large
  have hcard := zlog_zmod_card_eq_fin_card
    (P := P) (fun ξ : ZMod P =>
      (2 : ℝ) * (V.card : ℝ) ≤
        (3 : ℝ) * ((V.filter fun v : ℤ =>
          distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤
            5 / (8 * (n : ℝ))).card : ℝ))
  have hfilt_eq : ∀ ξ : Fin P,
      ((Finset.filter (fun v : ℝ =>
          distToInt (v * (ξ.val : ℝ) / (P : ℝ)) ≤ 5 / (8 * (n : ℝ)))
            (bind V (fun a : ℤ => (pure (a : ℝ) : Finset ℝ)))).card) =
        ((V.filter fun v : ℤ =>
          distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤
            5 / (8 * (n : ℝ))).card) := by
    intro ξ
    have himg : (bind V (fun a : ℤ => (pure (a : ℝ) : Finset ℝ))) =
        V.image (fun a : ℤ => (a : ℝ)) := by
      ext w
      simp [Finset.bind_def, Finset.mem_image]
    rw [himg, Finset.filter_image]
    rw [Finset.card_image_of_injective _ (fun (a b : ℤ) (h : (a : ℝ) = (b : ℝ)) => by
      exact_mod_cast h)]
  have hFin' : ((Finset.univ.filter fun ξ : Fin P =>
      (2 : ℝ) * (V.card : ℝ) ≤
        (3 : ℝ) * ((V.filter fun v : ℤ =>
          distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤
            5 / (8 * (n : ℝ))).card : ℝ)).card : ℝ) / (P : ℝ) ≤
      (200000000 : ℝ) / ((n : ℝ) * (V.card : ℝ)) := by
    have houter : (Finset.univ.filter fun ξ : Fin P =>
        (2 : ℝ) * (V.card : ℝ) ≤
          (3 : ℝ) * ((Finset.filter (fun v : ℝ =>
            distToInt (v * (ξ.val : ℝ) / (P : ℝ)) ≤
              5 / (8 * (n : ℝ)))
              (bind V (fun a : ℤ => (pure (a : ℝ) : Finset ℝ)))).card : ℝ)) =
      (Finset.univ.filter fun ξ : Fin P =>
        (2 : ℝ) * (V.card : ℝ) ≤
          (3 : ℝ) * ((V.filter fun v : ℤ =>
            distToInt ((v : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤
              5 / (8 * (n : ℝ))).card : ℝ)) := by
      apply Finset.filter_congr
      intro ξ _
      rw [hfilt_eq ξ]
    rw [← houter]
    exact hFin
  rw [hcard]
  have houter2 : (Finset.univ.filter fun j : Fin P =>
      (2 : ℝ) * (V.card : ℝ) ≤
        (3 : ℝ) * ((V.filter fun v : ℤ =>
          distToInt ((v : ℝ) * (((((j.val : ℕ) : ZMod P)).val : ℕ) : ℝ) /
            (P : ℝ)) ≤ 5 / (8 * (n : ℝ))).card : ℝ)) =
      (Finset.univ.filter fun j : Fin P =>
        (2 : ℝ) * (V.card : ℝ) ≤
          (3 : ℝ) * ((V.filter fun v : ℤ =>
            distToInt ((v : ℝ) * (j.val : ℝ) / (P : ℝ)) ≤
              5 / (8 * (n : ℝ))).card : ℝ)) := by
    apply Finset.filter_congr
    intro j _
    have hv : (((((j.val : ℕ) : ZMod P)).val : ℕ) : ℝ) = (j.val : ℝ) := by
      rw [ZMod.val_cast_of_lt j.isLt]
    rw [hv]
  rw [houter2]
  exact hFin'


lemma zlog_int_sub_natAbs_le_two (v0 v1 : ℤ) (Bmax : ℕ)
    (h0 : |(v0 : ℝ)| ≤ (Bmax : ℝ)) (h1 : |(v1 : ℝ)| ≤ (Bmax : ℝ)) :
    (v0 - v1).natAbs ≤ 2 * Bmax := by
  have hcast : (((v0 - v1).natAbs : ℕ) : ℝ) = |((v0 - v1 : ℤ) : ℝ)| := by
    rw [zlog_int_natAbs_cast]
  have hcast2 : ((v0 - v1 : ℤ) : ℝ) = (v0 : ℝ) - (v1 : ℝ) := by push_cast; ring
  have hle : |(v0 : ℝ) - (v1 : ℝ)| ≤ 2 * (Bmax : ℝ) := by
    calc |(v0 : ℝ) - (v1 : ℝ)| ≤ |(v0 : ℝ)| + |(v1 : ℝ)| := abs_sub _ _
      _ ≤ (Bmax : ℝ) + (Bmax : ℝ) := add_le_add h0 h1
      _ = 2 * (Bmax : ℝ) := by ring
  have hreal : (((v0 - v1).natAbs : ℕ) : ℝ) ≤ ((2 * Bmax : ℕ) : ℝ) := by
    rw [hcast, hcast2]
    push_cast
    exact hle
  exact_mod_cast hreal

set_option maxHeartbeats 4000000 in
lemma zlog_level_set_bound_rge4 {n u r m P : ℕ} [NeZero P]
    (hnBig : 1600000000 ≤ n)
    (hr2 : 2 ≤ r) (hr4 : 4 ≤ r)
    (hm : 1 ≤ m) (hur : u = m * r)
    (I : Finset (Fin n)) (hI : I.card = u)
    (hgood : zGoodSubset n I)
    (v : Fin r → ℤ) (hv : Function.Injective v)
    (proj : Fin u → Fin r)
    (_hproj : ∀ b : Fin r, ((Finset.univ : Finset (Fin u)).filter
      fun k => proj k = b).card = m)
    (Bmax : ℕ) (hBmax : ∀ a : Fin r, |(v a : ℝ)| ≤ (Bmax : ℝ))
    (hPbig : 48 * (n : ℝ) * (Bmax : ℝ) < (P : ℝ))
    (c_R : ℝ) (hcR : 0 < c_R) :
    ((Finset.univ.filter fun ξ : ZMod P =>
        zPsi I v P m c_R ξ ≤ c_R * (u : ℝ) / (500 * Real.pi ^ 2)).card : ℝ) /
      (P : ℝ) ≤ 800000000 / ((n : ℝ) * (r : ℝ)) := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast NeZero.pos P
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hu_pos : 0 < u := by
    have : 2 ≤ u := by
      rw [hur]
      calc 2 ≤ 2 * m := by omega
        _ ≤ r * m := Nat.mul_le_mul_right m hr2
        _ = m * r := Nat.mul_comm _ _
    omega
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
  have hIcard_pos : 0 < I.card := by omega
  have hu_le_n : u ≤ n := by
    rw [← hI]
    calc I.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  have hr_le_u : r ≤ u := by
    rw [hur]
    exact Nat.le_mul_of_pos_left r (by omega : 0 < m)
  have hr_le_n : r ≤ n := le_trans hr_le_u hu_le_n
  have hpi2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
  -- definitions
  let θ : ZMod P → ℝ := fun ξ => (ξ.val : ℝ) / (P : ℝ)
  let g : ZMod P → Fin r → Fin r → ℝ := fun ξ a b =>
    1 - ‖zPhi I (θ ξ * ((v a - v b : ℤ) : ℝ))‖ ^ 2
  have hgz : ∀ (ξ : ZMod P) (a b : Fin r),
      g ξ a b =
        1 - ‖zPhi I (θ ξ * ((v b - v a : ℤ) : ℝ))‖ ^ 2 := by
    intro ξ a b
    dsimp only [g]
    have harg : θ ξ * ((v a - v b : ℤ) : ℝ) =
        -(θ ξ * ((v b - v a : ℤ) : ℝ)) := by
      dsimp only [θ]
      push_cast
      ring
    rw [harg, zPhi_norm_neg]
  have hg_nonneg : ∀ (ξ : ZMod P) (a b : Fin r), 0 ≤ g ξ a b := by
    intro ξ a b
    dsimp only [g]
    have hnorm := zPhi_norm_le_one I hIcard_pos (θ ξ * ((v a - v b : ℤ) : ℝ))
    have hsq : ‖zPhi I (θ ξ * ((v a - v b : ℤ) : ℝ))‖ ^ 2 ≤ 1 := by
      have hn0 := norm_nonneg (zPhi I (θ ξ * ((v a - v b : ℤ) : ℝ)))
      nlinarith
    linarith
  let Cpsi : ℝ := c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (r : ℝ))
  have hCpsi_pos : 0 < Cpsi := by
    dsimp only [Cpsi]
    positivity
  have hTcoef : c_R * (u : ℝ) / (500 * Real.pi ^ 2) =
      Cpsi * ((r : ℝ) ^ 2 / 250) := by
    dsimp only [Cpsi]
    have hu_eq : (u : ℝ) = (m : ℝ) * (r : ℝ) := by exact_mod_cast hur
    rw [hu_eq]
    field_simp [Real.pi_pos.ne', hcR.ne', hmR.ne', hrR.ne']
    ring
  have hS_le : ∀ ξ : ZMod P,
      zPsi I v P m c_R ξ ≤ c_R * (u : ℝ) / (500 * Real.pi ^ 2) →
        (∑ a : Fin r, ∑ b : Fin r, g ξ a b) ≤ (r : ℝ) ^ 2 / 250 := by
    intro ξ hξ
    rw [hTcoef] at hξ
    dsimp only [zPsi, Cpsi, g] at hξ
    exact le_of_mul_le_mul_left hξ hCpsi_pos
  -- level dist contrapositive
  have hfar_bad : ∀ (ξ : ZMod P) (a b : Fin r),
      ¬ distToInt (θ ξ * ((v b - v a : ℤ) : ℝ)) ≤ 5 / (8 * (n : ℝ)) →
        (1 / 20 : ℝ) < g ξ a b := by
    intro ξ a b hfar
    by_contra hle
    push Not at hle
    have hg_le : 1 - ‖zPhi I (θ ξ * ((v b - v a : ℤ) : ℝ))‖ ^ 2 ≤ 0.05 := by
      rw [← hgz ξ a b]
      linarith
    have hdist := zlog_level_dist_small hn2 I hgood (θ ξ * ((v b - v a : ℤ) : ℝ)) hg_le
    exact hfar (le_of_lt hdist)
  -- Bad pairs
  let Bad : ZMod P → Finset (Fin r × Fin r) := fun ξ =>
    (Finset.univ : Finset (Fin r × Fin r)).filter fun q =>
      (1 / 20 : ℝ) < g ξ q.1 q.2
  have hS_pair_eq : ∀ ξ : ZMod P,
      (∑ a : Fin r, ∑ b : Fin r, g ξ a b) =
        ∑ q : Fin r × Fin r, g ξ q.1 q.2 := by
    intro ξ
    rw [Fintype.sum_prod_type]
  have hBad_lt : ∀ ξ : ZMod P,
      (∑ a : Fin r, ∑ b : Fin r, g ξ a b) ≤ (r : ℝ) ^ 2 / 250 →
        ((Bad ξ).card : ℝ) < (r : ℝ) ^ 2 / 8 := by
    intro ξ hS
    by_cases hBadne : (Bad ξ).Nonempty
    · have hsum_gt : (Bad ξ).card * (1 / 20 : ℝ) <
          ∑ q ∈ Bad ξ, g ξ q.1 q.2 := by
        have hconst : (Bad ξ).card * (1 / 20 : ℝ) =
            ∑ q ∈ Bad ξ, (1 / 20 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        apply Finset.sum_lt_sum
        · intro q hq
          exact le_of_lt (Finset.mem_filter.mp hq).2
        · exact ⟨Classical.choose hBadne,
            Classical.choose_spec hBadne,
            (Finset.mem_filter.mp (Classical.choose_spec hBadne)).2⟩
      have hsum_le : (∑ q ∈ Bad ξ, g ξ q.1 q.2) ≤
          ∑ q : Fin r × Fin r, g ξ q.1 q.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro q _ _
        exact hg_nonneg ξ q.1 q.2
      have hSarg : (∑ q : Fin r × Fin r, g ξ q.1 q.2) ≤ (r : ℝ) ^ 2 / 250 := by
        rwa [← hS_pair_eq ξ]
      have h1 : (Bad ξ).card * (1 / 20 : ℝ) < (r : ℝ) ^ 2 / 250 :=
        lt_of_lt_of_le hsum_gt (le_trans hsum_le hSarg)
      have hr4 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      nlinarith [h1, hr4]
    · have hBadempty : Bad ξ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBadne
      rw [hBadempty, Finset.card_empty]
      norm_num
      have hr4 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      nlinarith
  -- near counts, far counts, good vertices
  let Ncnt : ZMod P → Fin r → ℕ := fun ξ a =>
    ((Finset.univ.erase a).filter fun b : Fin r =>
      distToInt (θ ξ * ((v b - v a : ℤ) : ℝ)) ≤ 5 / (8 * (n : ℝ))).card
  let Far : ZMod P → Fin r → Finset (Fin r) := fun ξ a =>
    (Finset.univ.erase a).filter fun b : Fin r =>
      ¬ distToInt (θ ξ * ((v b - v a : ℤ) : ℝ)) ≤ 5 / (8 * (n : ℝ))
  let Good : ZMod P → Finset (Fin r) := fun ξ =>
    (Finset.univ : Finset (Fin r)).filter fun a =>
      2 * (r - 1) ≤ 3 * Ncnt ξ a
  have herase_card : ∀ a : Fin r, (Finset.univ.erase a).card = r - 1 := by
    intro a
    rw [Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp [Fintype.card_fin]
  have hNfar : ∀ (ξ : ZMod P) (a : Fin r),
      Ncnt ξ a + (Far ξ a).card = r - 1 := by
    intro ξ a
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ.erase a)) (p := fun b : Fin r =>
        distToInt (θ ξ * ((v b - v a : ℤ) : ℝ)) ≤ 5 / (8 * (n : ℝ)))
    rw [herase_card a] at h
    exact h
  have hfar_gt : ∀ (ξ : ZMod P) (a : Fin r),
      a ∉ Good ξ → ((r : ℝ) - 1) / 3 < ((Far ξ a).card : ℝ) := by
    intro ξ a ha
    have haNot : ¬ (2 * (r - 1) ≤ 3 * Ncnt ξ a) := by
      have hbad : ¬ (2 * (r - 1) ≤ 3 * Ncnt ξ a) := by
        intro hcond
        apply ha
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ a, hcond⟩
      exact hbad
    have hltNat : 3 * Ncnt ξ a < 2 * (r - 1) := by omega
    have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]
      norm_num
    have h1 : ((3 * Ncnt ξ a : ℕ) : ℝ) < ((2 * (r - 1) : ℕ) : ℝ) := by
      exact_mod_cast hltNat
    push_cast at h1
    rw [hr1] at h1
    have hNfarR : (Ncnt ξ a : ℝ) + ((Far ξ a).card : ℝ) = (r : ℝ) - 1 := by
      have h := congrArg (fun k : ℕ => (k : ℝ)) (hNfar ξ a)
      simpa [hr1] using h
    nlinarith [h1, hNfarR]
  -- Good vertices lower bound
  have hGood_ge : ∀ ξ : ZMod P,
      (∑ a : Fin r, ∑ b : Fin r, g ξ a b) ≤ (r : ℝ) ^ 2 / 250 →
        (r : ℝ) / 2 ≤ ((Good ξ).card : ℝ) := by
    intro ξ hS
    by_contra hnot
    have hcardlt : ((Good ξ).card : ℝ) < (r : ℝ) / 2 := lt_of_not_ge hnot
    let NG : Finset (Fin r) := (Finset.univ : Finset (Fin r)) \ Good ξ
    have hGood_le_r : (Good ξ).card ≤ r := by
      calc (Good ξ).card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
        _ = r := by simp
    have hNGnat : NG.card = r - (Good ξ).card := by
      dsimp only [NG]
      rw [Finset.card_sdiff]
      simp
    have hNGcardR : (NG.card : ℝ) = (r : ℝ) - ((Good ξ).card : ℝ) := by
      have h := congrArg (fun k : ℕ => (k : ℝ)) hNGnat
      rw [Nat.cast_sub hGood_le_r] at h
      simpa using h
    have hNGgt : (r : ℝ) / 2 < (NG.card : ℝ) := by linarith
    have hsum_ge : (NG.card : ℝ) * (((r : ℝ) - 1) / 3) ≤
        ∑ a ∈ NG, ((Far ξ a).card : ℝ) := by
      calc (NG.card : ℝ) * (((r : ℝ) - 1) / 3)
          = ∑ _a ∈ NG, (((r : ℝ) - 1) / 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ NG, ((Far ξ a).card : ℝ) := by
              apply Finset.sum_le_sum
              intro a ha
              have haNotGood : a ∉ Good ξ := (Finset.mem_sdiff.mp ha).2
              exact le_of_lt (hfar_gt ξ a haNotGood)
    let FarPairs : Finset (Fin r × Fin r) :=
      NG.biUnion fun a => (Far ξ a).image (fun b : Fin r => (a, b))
    have hFarPairs_sub : FarPairs ⊆ Bad ξ := by
      intro q hq
      dsimp only [FarPairs] at hq
      rcases Finset.mem_biUnion.mp hq with ⟨a, haNG, hq⟩
      rcases Finset.mem_image.mp hq with ⟨b, hbFar, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hbFar' := Finset.mem_filter.mp hbFar
      exact hfar_bad ξ a b hbFar'.2
    have hFarPairs_card : FarPairs.card =
        ∑ a ∈ NG, (Far ξ a).card := by
      dsimp only [FarPairs]
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro a _
        rw [Finset.card_image_of_injective _
          (fun (b1 b2 : Fin r) (h : (a, b1) = (a, b2)) => by
            simpa using congrArg Prod.snd h)]
      · intro a1 _ a2 _ hne
        change Disjoint ((Far ξ a1).image (fun b : Fin r => (a1, b)))
          ((Far ξ a2).image (fun b : Fin r => (a2, b)))
        rw [Finset.disjoint_left]
        intro q h1q h2q
        rcases Finset.mem_image.mp h1q with ⟨b1, _, rfl⟩
        rcases Finset.mem_image.mp h2q with ⟨b2, _, hq⟩
        have hfst : a1 = a2 := by
          have := congrArg Prod.fst hq
          simpa using this.symm
        exact hne hfst
    have hBad_ge : ∑ a ∈ NG, ((Far ξ a).card : ℝ) ≤ ((Bad ξ).card : ℝ) := by
      have h1 : ((∑ a ∈ NG, (Far ξ a).card : ℕ) : ℝ) =
          ∑ a ∈ NG, ((Far ξ a).card : ℝ) := by
        push_cast
        rfl
      rw [← h1, ← hFarPairs_card]
      exact_mod_cast Finset.card_le_card hFarPairs_sub
    have hNGpos : (0 : ℝ) < (NG.card : ℝ) := by linarith [hNGgt, hrR]
    have hcoef_pos : 0 < ((r : ℝ) - 1) / 3 := by
      have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      linarith
    have hchain : (r : ℝ) / 2 * (((r : ℝ) - 1) / 3) < ((Bad ξ).card : ℝ) := by
      have h1 : (r : ℝ) / 2 * (((r : ℝ) - 1) / 3) <
          (NG.card : ℝ) * (((r : ℝ) - 1) / 3) :=
        mul_lt_mul_of_pos_right hNGgt hcoef_pos
      linarith [h1, hsum_ge, hBad_ge]
    have hBadlt := hBad_lt ξ hS
    have hr4R : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
    nlinarith [hBadlt, hchain, hr4R]
  -- double counting over E_T
  let E_T : Finset (ZMod P) := Finset.univ.filter fun ξ : ZMod P =>
    zPsi I v P m c_R ξ ≤ c_R * (u : ℝ) / (500 * Real.pi ^ 2)
  let Ea : Fin r → Finset (ZMod P) := fun a =>
    (Finset.univ : Finset (ZMod P)).filter fun ξ : ZMod P =>
      2 * (r - 1) ≤ 3 * Ncnt ξ a
  have hcard_Good : ∀ ξ : ZMod P,
      ((Good ξ).card : ℝ) =
        ∑ a : Fin r,
          (if 2 * (r - 1) ≤ 3 * Ncnt ξ a then (1 : ℝ) else 0) := by
    intro ξ
    dsimp only [Good]
    have h := Finset.sum_boole (R := ℝ)
      (p := fun a : Fin r => 2 * (r - 1) ≤ 3 * Ncnt ξ a) Finset.univ
    exact h.symm
  have hdouble : (E_T.card : ℝ) * ((r : ℝ) / 2) ≤
      ∑ a : Fin r, ((Ea a).card : ℝ) := by
    have hstep1 : (E_T.card : ℝ) * ((r : ℝ) / 2) ≤
        ∑ ξ ∈ E_T, ((Good ξ).card : ℝ) := by
      calc (E_T.card : ℝ) * ((r : ℝ) / 2)
          = ∑ _ξ ∈ E_T, ((r : ℝ) / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ξ ∈ E_T, ((Good ξ).card : ℝ) := by
              apply Finset.sum_le_sum
              intro ξ hξ
              have hE := (Finset.mem_filter.mp hξ).2
              exact hGood_ge ξ (hS_le ξ hE)
    have hstep2 : (∑ ξ ∈ E_T, ((Good ξ).card : ℝ)) =
        ∑ a : Fin r, ∑ ξ ∈ E_T,
          (if 2 * (r - 1) ≤ 3 * Ncnt ξ a then (1 : ℝ) else 0) := by
      calc (∑ ξ ∈ E_T, ((Good ξ).card : ℝ))
          = ∑ ξ ∈ E_T, ∑ a : Fin r,
              (if 2 * (r - 1) ≤ 3 * Ncnt ξ a then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro ξ _
              exact hcard_Good ξ
        _ = ∑ a : Fin r, ∑ ξ ∈ E_T,
              (if 2 * (r - 1) ≤ 3 * Ncnt ξ a then (1 : ℝ) else 0) := by
              rw [Finset.sum_comm]
    have hstep3 : ∀ a : Fin r,
        (∑ ξ ∈ E_T,
          (if 2 * (r - 1) ≤ 3 * Ncnt ξ a then (1 : ℝ) else 0)) ≤
          ((Ea a).card : ℝ) := by
      intro a
      rw [Finset.sum_boole (R := ℝ)
        (p := fun ξ : ZMod P => 2 * (r - 1) ≤ 3 * Ncnt ξ a) (s := E_T)]
      have hsub : E_T.filter (fun ξ : ZMod P => 2 * (r - 1) ≤ 3 * Ncnt ξ a) ⊆ Ea a := by
        intro ξ hξ
        rw [Finset.mem_filter] at hξ
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hξ.2⟩
      exact_mod_cast Finset.card_le_card hsub
    calc (E_T.card : ℝ) * ((r : ℝ) / 2)
        ≤ ∑ ξ ∈ E_T, ((Good ξ).card : ℝ) := hstep1
      _ = ∑ a : Fin r, ∑ ξ ∈ E_T,
            (if 2 * (r - 1) ≤ 3 * Ncnt ξ a then (1 : ℝ) else 0) := hstep2
      _ ≤ ∑ a : Fin r, ((Ea a).card : ℝ) :=
            Finset.sum_le_sum (fun a _ => hstep3 a)
  -- bridge bound each Ea
  have hEa_bound : ∀ a : Fin r,
      ((Ea a).card : ℝ) / (P : ℝ) ≤
        (200000000 : ℝ) / ((n : ℝ) * ((r : ℝ) - 1)) := by
    intro a
    let Va : Finset ℤ :=
      ((Finset.univ : Finset (Fin r)).erase a).image (fun b : Fin r => v b - v a)
    have herase_ne : (Finset.univ.erase a).Nonempty := by
      apply Finset.card_pos.mp
      rw [herase_card a]
      omega
    have hVa_ne : Va.Nonempty := herase_ne.image _
    have hv_inj_sub : Function.Injective (fun b : Fin r => v b - v a) := by
      intro b1 b2 h
      have h' : v b1 = v b2 := by
        have := congrArg (fun z : ℤ => z + v a) h
        simpa using this
      exact hv h'
    have hVa_nz : ∀ w ∈ Va, w ≠ 0 := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
      have hbne : b ≠ a := (Finset.mem_erase.mp hb).1
      intro hzero
      have hEq : v b = v a := by
        have := congrArg (fun z : ℤ => z + v a) hzero
        simpa using this
      exact hbne (hv hEq)
    have hVa_card_eq : Va.card = r - 1 := by
      dsimp only [Va]
      rw [Finset.card_image_of_injective _ hv_inj_sub, herase_card a]
    have hVa_card : Va.card ≤ n := by
      rw [hVa_card_eq]
      omega
    have hP_large : ∀ w ∈ Va, 24 * n * w.natAbs < P := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
      have hnat : (v b - v a).natAbs ≤ 2 * Bmax :=
        zlog_int_sub_natAbs_le_two (v b) (v a) Bmax (hBmax b) (hBmax a)
      have hbigN : 24 * n * (2 * Bmax) < P := by
        have hEq : ((24 * n * (2 * Bmax) : ℕ) : ℝ) =
            48 * (n : ℝ) * (Bmax : ℝ) := by
          push_cast
          ring
        have hltR : ((24 * n * (2 * Bmax) : ℕ) : ℝ) < (P : ℝ) := by
          rw [hEq]
          exact hPbig
        exact_mod_cast hltR
      exact lt_of_le_of_lt (Nat.mul_le_mul_left (24 * n) hnat) hbigN
    have hbr := zlog_subgroup_mdl_zmod n hn2 Va hVa_ne hVa_nz hVa_card
      (NeZero.pos P) hP_large
    have hcount : ∀ ξ : ZMod P,
        ((Va.filter fun w : ℤ =>
            distToInt ((w : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤
              5 / (8 * (n : ℝ))).card) = Ncnt ξ a := by
      intro ξ
      dsimp only [Va, Ncnt, θ]
      rw [Finset.filter_image]
      rw [Finset.card_image_of_injective _
        (fun (b1 b2 : Fin r) (h : v b1 - v a = v b2 - v a) => hv_inj_sub h)]
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro b _
      have harg : (((v b - v a : ℤ) : ℝ) * (ξ.val : ℝ) / (P : ℝ)) =
          ((ξ.val : ℝ) / (P : ℝ)) * ((v b - v a : ℤ) : ℝ) := by ring
      rw [harg]
    have hcond_eq : ∀ ξ : ZMod P,
        ((2 : ℝ) * (Va.card : ℝ) ≤
          (3 : ℝ) * ((Va.filter fun w : ℤ =>
            distToInt ((w : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤
              5 / (8 * (n : ℝ))).card : ℝ)) ↔
        (2 * (r - 1) ≤ 3 * Ncnt ξ a) := by
      intro ξ
      rw [hVa_card_eq, hcount ξ]
      have hNatcast : ((2 * (r - 1) : ℕ) : ℝ) = 2 * ((r - 1 : ℕ) : ℝ) := by
        push_cast
        ring
      have hNcast : ((3 * Ncnt ξ a : ℕ) : ℝ) = 3 * (Ncnt ξ a : ℝ) := by
        push_cast
        ring
      rw [← hNatcast, ← hNcast]
      exact Nat.cast_le
    have hEa_filter_eq : (Finset.univ.filter fun ξ : ZMod P =>
        (2 : ℝ) * (Va.card : ℝ) ≤
          (3 : ℝ) * ((Va.filter fun w : ℤ =>
            distToInt ((w : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤
              5 / (8 * (n : ℝ))).card : ℝ)) = Ea a := by
      apply Finset.filter_congr
      intro ξ _
      exact hcond_eq ξ
    rw [hEa_filter_eq] at hbr
    have hVa_cast : (Va.card : ℝ) = (r : ℝ) - 1 := by
      rw [hVa_card_eq]
      rw [Nat.cast_sub (by omega : 1 ≤ r)]
      norm_num
    rw [hVa_cast] at hbr
    exact hbr
  -- combine
  have hdiv : ((E_T.card : ℝ) / (P : ℝ)) * ((r : ℝ) / 2) ≤
      ∑ a : Fin r, (((Ea a).card : ℝ) / (P : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hdouble
      (by positivity : (0 : ℝ) ≤ 1 / (P : ℝ))
    calc ((E_T.card : ℝ) / (P : ℝ)) * ((r : ℝ) / 2)
        = ((E_T.card : ℝ) * ((r : ℝ) / 2)) * (1 / (P : ℝ)) := by ring
      _ ≤ (∑ a : Fin r, ((Ea a).card : ℝ)) * (1 / (P : ℝ)) := h1
      _ = ∑ a : Fin r, (((Ea a).card : ℝ) / (P : ℝ)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          ring
  have hsum_bound : (∑ a : Fin r, (((Ea a).card : ℝ) / (P : ℝ))) ≤
      (r : ℝ) * ((200000000 : ℝ) / ((n : ℝ) * ((r : ℝ) - 1))) := by
    calc (∑ a : Fin r, (((Ea a).card : ℝ) / (P : ℝ)))
        ≤ ∑ _a : Fin r, ((200000000 : ℝ) / ((n : ℝ) * ((r : ℝ) - 1))) :=
          Finset.sum_le_sum (fun a _ => hEa_bound a)
      _ = (r : ℝ) * ((200000000 : ℝ) / ((n : ℝ) * ((r : ℝ) - 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hmain : ((E_T.card : ℝ) / (P : ℝ)) * ((r : ℝ) / 2) ≤
      (r : ℝ) * ((200000000 : ℝ) / ((n : ℝ) * ((r : ℝ) - 1))) :=
    le_trans hdiv hsum_bound
  have hr_half_pos : (0 : ℝ) < (r : ℝ) / 2 := by positivity
  have hres : (E_T.card : ℝ) / (P : ℝ) ≤
      ((r : ℝ) * ((200000000 : ℝ) / ((n : ℝ) * ((r : ℝ) - 1)))) / ((r : ℝ) / 2) :=
    (le_div_iff₀ hr_half_pos).mpr hmain
  have hfinal : (E_T.card : ℝ) / (P : ℝ) ≤
      (800000000 : ℝ) / ((n : ℝ) * (r : ℝ)) := by
    calc (E_T.card : ℝ) / (P : ℝ)
        ≤ ((r : ℝ) * ((200000000 : ℝ) / ((n : ℝ) * ((r : ℝ) - 1)))) /
            ((r : ℝ) / 2) := hres
      _ = 400000000 / ((n : ℝ) * ((r : ℝ) - 1)) := by
          field_simp [hrR.ne']
          ring
      _ ≤ 800000000 / ((n : ℝ) * (r : ℝ)) := by
          have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          have hden1 : (0 : ℝ) < (n : ℝ) * ((r : ℝ) - 1) := by
            apply mul_pos hnR; linarith
          have hden2 : (0 : ℝ) < (n : ℝ) * (r : ℝ) := by positivity
          rw [div_le_div_iff₀ hden1 hden2]
          nlinarith [hnR, hrR, hr2R]
  exact hfinal

set_option maxHeartbeats 2000000 in
lemma zlog_level_set_bound_r2 {n u m P : ℕ} [NeZero P]
    (hnBig : 1600000000 ≤ n)
    (hm : 1 ≤ m) (hur : u = m * 2)
    (I : Finset (Fin n)) (hI : I.card = u)
    (hgood : zGoodSubset n I)
    (v : Fin 2 → ℤ) (hv : Function.Injective v)
    (proj : Fin u → Fin 2)
    (_hproj : ∀ b : Fin 2, ((Finset.univ : Finset (Fin u)).filter
      fun k => proj k = b).card = m)
    (Bmax : ℕ) (hBmax : ∀ a : Fin 2, |(v a : ℝ)| ≤ (Bmax : ℝ))
    (hPbig : 48 * (n : ℝ) * (Bmax : ℝ) < (P : ℝ))
    (c_R : ℝ) (hcR : 0 < c_R) :
    ((Finset.univ.filter fun ξ : ZMod P =>
        zPsi I v P m c_R ξ ≤ c_R * (u : ℝ) / (500 * Real.pi ^ 2)).card : ℝ) /
      (P : ℝ) ≤ 800000000 / ((n : ℝ) * (2 : ℝ)) := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast NeZero.pos P
  have hmpos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hu_pos : 0 < u := by
    rw [hur]; omega
  have hIcard_pos : 0 < I.card := by omega
  have hpi2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
  let θ : ZMod P → ℝ := fun ξ => (ξ.val : ℝ) / (P : ℝ)
  let g : ZMod P → Fin 2 → Fin 2 → ℝ := fun ξ a b =>
    1 - ‖zPhi I (θ ξ * ((v a - v b : ℤ) : ℝ))‖ ^ 2
  have hgz : ∀ (ξ : ZMod P) (a b : Fin 2),
      g ξ a b = 1 - ‖zPhi I (θ ξ * ((v b - v a : ℤ) : ℝ))‖ ^ 2 := by
    intro ξ a b
    dsimp only [g]
    have harg : θ ξ * ((v a - v b : ℤ) : ℝ) =
        -(θ ξ * ((v b - v a : ℤ) : ℝ)) := by
      dsimp only [θ]
      push_cast
      ring
    rw [harg, zPhi_norm_neg]
  let Cpsi : ℝ := c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (2 : ℝ))
  have hCpsi_pos : 0 < Cpsi := by
    dsimp only [Cpsi]
    positivity
  have hTcoef : c_R * (u : ℝ) / (500 * Real.pi ^ 2) =
      Cpsi * ((2 : ℝ) ^ 2 / 250) := by
    dsimp only [Cpsi]
    have hu_eq : (u : ℝ) = (m : ℝ) * 2 := by exact_mod_cast hur
    rw [hu_eq]
    field_simp [Real.pi_pos.ne', hcR.ne', hmR.ne']
    ring
  have hS_le : ∀ ξ : ZMod P,
      zPsi I v P m c_R ξ ≤ c_R * (u : ℝ) / (500 * Real.pi ^ 2) →
        (∑ a : Fin 2, ∑ b : Fin 2, g ξ a b) ≤ (2 : ℝ) ^ 2 / 250 := by
    intro ξ hξ
    rw [hTcoef] at hξ
    dsimp only [zPsi, Cpsi, g] at hξ
    exact le_of_mul_le_mul_left hξ hCpsi_pos
  have hg00 : ∀ ξ : ZMod P, g ξ 0 0 = 0 := by
    intro ξ
    dsimp only [g]
    have harg : θ ξ * ((v 0 - v 0 : ℤ) : ℝ) = 0 := by
      have : ((v 0 - v 0 : ℤ) : ℝ) = 0 := by push_cast; ring
      rw [this, mul_zero]
    rw [harg, zPhi_zero_of_pos I hIcard_pos]
    norm_num
  have hg11 : ∀ ξ : ZMod P, g ξ 1 1 = 0 := by
    intro ξ
    dsimp only [g]
    have harg : θ ξ * ((v 1 - v 1 : ℤ) : ℝ) = 0 := by
      have : ((v 1 - v 1 : ℤ) : ℝ) = 0 := by push_cast; ring
      rw [this, mul_zero]
    rw [harg, zPhi_zero_of_pos I hIcard_pos]
    norm_num
  have hg10 : ∀ ξ : ZMod P, g ξ 1 0 = g ξ 0 1 := by
    intro ξ
    dsimp only [g]
    have harg : θ ξ * ((v 1 - v 0 : ℤ) : ℝ) =
        -(θ ξ * ((v 0 - v 1 : ℤ) : ℝ)) := by
      dsimp only [θ]
      push_cast
      ring
    rw [harg, zPhi_norm_neg]
  have hsum2 : ∀ ξ : ZMod P,
      (∑ a : Fin 2, ∑ b : Fin 2, g ξ a b) = 2 * g ξ 0 1 := by
    intro ξ
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    rw [hg00 ξ, hg10 ξ, hg11 ξ]
    ring
  let E_T : Finset (ZMod P) := Finset.univ.filter fun ξ : ZMod P =>
    zPsi I v P m c_R ξ ≤ c_R * (u : ℝ) / (500 * Real.pi ^ 2)
  have hE_dist : ∀ ξ : ZMod P, ξ ∈ E_T →
      distToInt (((v 1 - v 0 : ℤ) : ℝ) * (ξ.val : ℝ) / (P : ℝ)) <
        5 / (8 * (n : ℝ)) := by
    intro ξ hξ
    have hψ := (Finset.mem_filter.mp hξ).2
    have hS := hS_le ξ hψ
    have hsum := hsum2 ξ
    have h01 : g ξ 0 1 ≤ 1 / 125 := by nlinarith [hS, hsum]
    have hle : 1 - ‖zPhi I (θ ξ * ((v 1 - v 0 : ℤ) : ℝ))‖ ^ 2 ≤ 0.05 := by
      rw [← hgz ξ 0 1]
      linarith
    have hdist := zlog_level_dist_small hn2 I hgood
      (θ ξ * ((v 1 - v 0 : ℤ) : ℝ)) hle
    have harg : θ ξ * ((v 1 - v 0 : ℤ) : ℝ) =
        ((v 1 - v 0 : ℤ) : ℝ) * (ξ.val : ℝ) / (P : ℝ) := by
      dsimp only [θ]
      ring
    rwa [harg] at hdist
  let V2 : Finset ℤ := {v 1 - v 0}
  have h10ne : (1 : Fin 2) ≠ 0 := by decide
  have hv10ne : v 1 - v 0 ≠ 0 := by
    intro h0
    have hEq : v 1 = v 0 := by
      have := congrArg (fun z : ℤ => z + v 0) h0
      simpa using this
    exact h10ne (hv hEq)
  have hV2_ne : V2.Nonempty := ⟨v 1 - v 0, by simp [V2]⟩
  have hV2_nz : ∀ w ∈ V2, w ≠ 0 := by
    intro w hw
    rw [Finset.mem_singleton] at hw
    subst hw
    exact hv10ne
  have hV2_card : V2.card ≤ n := by
    have h1 : V2.card = 1 := by simp [V2]
    omega
  have hP_large2 : ∀ w ∈ V2, 24 * n * w.natAbs < P := by
    intro w hw
    rw [Finset.mem_singleton] at hw
    subst hw
    have hnat : (v 1 - v 0).natAbs ≤ 2 * Bmax :=
      zlog_int_sub_natAbs_le_two (v 1) (v 0) Bmax (hBmax 1) (hBmax 0)
    have hbigN : 24 * n * (2 * Bmax) < P := by
      have hEq : ((24 * n * (2 * Bmax) : ℕ) : ℝ) =
          48 * (n : ℝ) * (Bmax : ℝ) := by
        push_cast
        ring
      have hltR : ((24 * n * (2 * Bmax) : ℕ) : ℝ) < (P : ℝ) := by
        rw [hEq]
        exact hPbig
      exact_mod_cast hltR
    exact lt_of_le_of_lt (Nat.mul_le_mul_left (24 * n) hnat) hbigN
  have hbr := zlog_subgroup_mdl_zmod n hn2 V2 hV2_ne hV2_nz hV2_card
    (NeZero.pos P) hP_large2
  let EB : Finset (ZMod P) := Finset.univ.filter fun ξ : ZMod P =>
    (2 : ℝ) * (V2.card : ℝ) ≤
      (3 : ℝ) * ((V2.filter fun w : ℤ =>
        distToInt ((w : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤
          5 / (8 * (n : ℝ))).card : ℝ)
  have hsubset : E_T ⊆ EB := by
    intro ξ hξ
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hmem : v 1 - v 0 ∈ V2.filter (fun w : ℤ =>
        distToInt ((w : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤
          5 / (8 * (n : ℝ))) := by
      rw [Finset.mem_filter]
      exact ⟨by simp [V2], le_of_lt (hE_dist ξ hξ)⟩
    have hcardpos : 1 ≤ (V2.filter (fun w : ℤ =>
        distToInt ((w : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤
          5 / (8 * (n : ℝ)))).card :=
      Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨v 1 - v 0, hmem⟩)
    have hV2card : (V2.card : ℝ) = 1 := by
      have h1 : V2.card = 1 := by simp [V2]
      rw [h1]; norm_num
    have hc : (1 : ℝ) ≤ ((V2.filter (fun w : ℤ =>
        distToInt ((w : ℝ) * (ξ.val : ℝ) / (P : ℝ)) ≤
          5 / (8 * (n : ℝ)))).card : ℝ) := by exact_mod_cast hcardpos
    rw [hV2card]
    nlinarith
  have hcardle : E_T.card ≤ EB.card := Finset.card_le_card hsubset
  have hbr' : (EB.card : ℝ) / (P : ℝ) ≤
      (200000000 : ℝ) / ((n : ℝ) * (V2.card : ℝ)) := hbr
  have hV2cast : (V2.card : ℝ) = 1 := by
    have h1 : V2.card = 1 := by simp [V2]
    rw [h1]; norm_num
  calc (E_T.card : ℝ) / (P : ℝ)
      ≤ (EB.card : ℝ) / (P : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcardle) (le_of_lt hPpos)
    _ ≤ (200000000 : ℝ) / ((n : ℝ) * (V2.card : ℝ)) := hbr'
    _ = (200000000 : ℝ) / (n : ℝ) := by rw [hV2cast]; ring
    _ ≤ (800000000 : ℝ) / ((n : ℝ) * (2 : ℝ)) := by
        have hden_pos : (0 : ℝ) < (n : ℝ) * 2 := by positivity
        rw [div_le_div_iff₀ hnR hden_pos]
        nlinarith [hnR]

set_option maxHeartbeats 4000000 in
lemma zlog_level_set_bound {n u r m P : ℕ} [NeZero P]
    (hnBig : 1600000000 ≤ n)
    (hr2 : 2 ≤ r) (hrcase : r = 2 ∨ 4 ≤ r)
    (hm : 1 ≤ m) (hur : u = m * r)
    (I : Finset (Fin n)) (hI : I.card = u)
    (hgood : zGoodSubset n I)
    (v : Fin r → ℤ) (hv : Function.Injective v)
    (proj : Fin u → Fin r)
    (hproj : ∀ b : Fin r, ((Finset.univ : Finset (Fin u)).filter
      fun k => proj k = b).card = m)
    (Bmax : ℕ) (hBmax : ∀ a : Fin r, |(v a : ℝ)| ≤ (Bmax : ℝ))
    (hPbig : 48 * (n : ℝ) * (Bmax : ℝ) < (P : ℝ))
    (c_R : ℝ) (hcR : 0 < c_R) :
    ((Finset.univ.filter fun ξ : ZMod P =>
        zPsi I v P m c_R ξ ≤ c_R * (u : ℝ) / (500 * Real.pi ^ 2)).card : ℝ) /
      (P : ℝ) ≤ 800000000 / ((n : ℝ) * (r : ℝ)) := by
  rcases hrcase with h2 | h4
  · subst r
    exact zlog_level_set_bound_r2 (P := P) hnBig hm hur I hI hgood
      v hv proj hproj Bmax hBmax hPbig c_R hcR
  · exact zlog_level_set_bound_rge4 (P := P) hnBig hr2 h4 hm hur I hI hgood
      v hv proj hproj Bmax hBmax hPbig c_R hcR


lemma zlog_exp_tail_le {n : ℕ} (hn : 1 ≤ n) {T : ℝ}
    (hT : 10 * Real.log (n : ℝ) + Real.log 2 ≤ T - 1) :
    Real.exp (-(T - 1)) ≤ 1 / (2 * (n : ℝ) ^ 10) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 : -(T - 1) ≤ -(10 * Real.log (n : ℝ) + Real.log 2) := by linarith [hT]
  have h2 := Real.exp_le_exp.mpr h1
  have hlog2 : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have h10 : Real.exp (-(10 * Real.log (n : ℝ))) =
      (Real.exp (-Real.log (n : ℝ))) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hlogn : Real.exp (-Real.log (n : ℝ)) = (n : ℝ)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hnR]
  have harg : -(10 * Real.log (n : ℝ) + Real.log 2) =
      -(10 * Real.log (n : ℝ)) + (-Real.log 2) := by ring
  have heq : Real.exp (-(10 * Real.log (n : ℝ) + Real.log 2)) =
      1 / (2 * (n : ℝ) ^ 10) := by
    rw [harg, Real.exp_add, h10, hlogn, hlog2]
    field_simp [hnR.ne']
  rwa [heq] at h2

lemma zlog_sqrt_mr3 (m r : ℕ) (hr : 0 < r) :
    Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3) =
      (r : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ)) := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have harg : (m : ℝ) * (r : ℝ) ^ 3 =
      (r : ℝ) ^ 2 * ((m : ℝ) * (r : ℝ)) := by ring
  rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrR.le]

set_option maxHeartbeats 4000000 in
lemma zlog_single_block_bound {n u r m : ℕ}
    (hnBig : 1600000000 ≤ n)
    (hr2 : 2 ≤ r) (hrcase : r = 2 ∨ 4 ≤ r)
    (hm : 1 ≤ m) (hur : u = m * r)
    (_huHuge : (n : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (u : ℝ))
    (c_R : ℝ) (hcR : 0 < c_R)
    (hTailLarge : 10 * Real.log (n : ℝ) + Real.log 2 ≤
      c_R * (u : ℝ) / (500 * Real.pi ^ 2) - 1)
    (hroos : ∀ (u' : ℕ), 2 ≤ u' →
      ∀ (x b : Fin u' → ℝ) (θ : ℝ),
        ‖(∑ σ : Equiv.Perm (Fin u'),
            Complex.exp (2 * Real.pi * Complex.I *
              (θ * ∑ k : Fin u', x k * b (σ k)))) /
          (Fintype.card (Equiv.Perm (Fin u')) : ℂ)‖ ≤
          Real.exp (-c_R / ((u' : ℝ) ^ 3) *
            ∑ i : Fin u', ∑ j : Fin u', ∑ k : Fin u', ∑ l : Fin u',
              (distToInt (θ * (x i - x j) * (b k - b l))) ^ 2))
    (I : Finset (Fin n)) (hI : I.card = u)
    (hgood : zGoodSubset n I)
    (B0 : Fin r → ℝ) (hB0 : Function.Injective B0)
    (proj : Fin u → Fin r)
    (hproj : ∀ b : Fin r, ((Finset.univ : Finset (Fin u)).filter
      fun k => proj k = b).card = m)
    (B : Fin u → ℝ) (hB : ∀ k, B k = B0 (proj k)) :
    (permSumDist u (subseqU (fun i : Fin n => (i.val : ℝ)) u I) B).Q ≤
      (6400000000 / Real.sqrt (c_R / (500 * Real.pi ^ 2)) + 2) /
        ((n : ℝ) * Real.sqrt ((m : ℝ) * ((r : ℝ) ^ 3))) := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hrpos : 0 < r := by omega
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
  have hmpos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hu_pos : 0 < u := by
    have hu2 : 2 ≤ u := by
      rw [hur]
      calc 2 ≤ 2 * m := by omega
        _ ≤ r * m := Nat.mul_le_mul_right m hr2
        _ = m * r := Nat.mul_comm _ _
    omega
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
  have hIcard_pos : 0 < I.card := by omega
  have hpi2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
  let c0 : ℝ := c_R / (500 * Real.pi ^ 2)
  have hc0_pos : 0 < c0 := by
    dsimp only [c0]
    positivity
  let T : ℝ := c0 * (u : ℝ)
  have hT_pos : 0 < T := mul_pos hc0_pos huR
  have hT_def : T = c_R * (u : ℝ) / (500 * Real.pi ^ 2) := by
    dsimp only [T, c0]
    field_simp [Real.pi_pos.ne']
  -- integerization
  let X : Fin u → ℝ := subseqU (fun i : Fin n => (i.val : ℝ)) u I
  obtain ⟨v, hv, hveq⟩ := zlog_freiman_integerize I hI B0 hB0 proj hproj B hB
  let xi : Fin u → ℤ := zIdxInt I hI
  let yi : Fin u → ℤ := fun k => v (proj k)
  have hXeq : ∀ k : Fin u, X k = ((xi k : ℤ) : ℝ) := by
    intro k
    exact zlog_subseqU_index_cast I hI k
  have hXsub : ∀ (σ : Equiv.Perm (Fin u)),
      permSum X B σ = permSum (fun k : Fin u => ((xi k : ℤ) : ℝ)) B σ := by
    intro σ; unfold permSum
    apply Finset.sum_congr rfl; intro k _; rw [hXeq k]
  have hXsubY : ∀ (σ : Equiv.Perm (Fin u)),
      permSum X (fun k : Fin u => ((yi k : ℤ) : ℝ)) σ =
      permSum (fun k : Fin u => ((xi k : ℤ) : ℝ))
        (fun k : Fin u => ((yi k : ℤ) : ℝ)) σ := by
    intro σ; unfold permSum
    apply Finset.sum_congr rfl; intro k _; rw [hXeq k]
  have hveq' : ∀ σ1 σ2 : Equiv.Perm (Fin u),
      permSum (fun k : Fin u => ((xi k : ℤ) : ℝ)) B σ1 =
        permSum (fun k : Fin u => ((xi k : ℤ) : ℝ)) B σ2 ↔
      permSum (fun k : Fin u => ((xi k : ℤ) : ℝ))
          (fun k : Fin u => ((yi k : ℤ) : ℝ)) σ1 =
        permSum (fun k : Fin u => ((xi k : ℤ) : ℝ))
          (fun k : Fin u => ((yi k : ℤ) : ℝ)) σ2 := by
    intro σ1 σ2
    dsimp only at hveq
    have hYfun : (fun k : Fin u => (v (proj k) : ℝ)) =
        (fun k : Fin u => ((yi k : ℤ) : ℝ)) := by
      funext k; simp [yi]
    rw [hYfun] at hveq
    rw [← hXsub σ1, ← hXsub σ2, hveq, hXsubY σ1, hXsubY σ2]
  -- Bmax
  let Bmax : ℕ := (Finset.univ : Finset (Fin r)).sup (fun a => (v a).natAbs)
  have hBmax_le : ∀ a : Fin r, |(v a : ℝ)| ≤ (Bmax : ℝ) := by
    intro a
    have h := Finset.le_sup (f := fun a : Fin r => (v a).natAbs)
      (Finset.mem_univ a)
    have hcast : (((v a).natAbs : ℕ) : ℝ) ≤ (Bmax : ℝ) := by exact_mod_cast h
    rwa [zlog_int_natAbs_cast] at hcast
  -- prime P
  let Nbound : ℕ := 2 * n * u * Bmax + 48 * n * Bmax +
    2 * n ^ 10 * (Nat.ceil T + 1) + 10
  obtain ⟨P, hPge, hPprime⟩ := Nat.exists_infinite_primes (Nbound + 1)
  have hPgt : Nbound < P := by omega
  haveI : NeZero P := ⟨hPprime.ne_zero⟩
  have hPposN : 0 < P := hPprime.pos
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPposN
  -- consequences of prime bound
  have hN1 : 2 * n * u * Bmax ≤ Nbound := by
    dsimp only [Nbound]
    omega
  have hN2 : 48 * n * Bmax ≤ Nbound := by
    dsimp only [Nbound]
    omega
  have hN3 : 2 * n ^ 10 * (Nat.ceil T + 1) ≤ Nbound := by
    dsimp only [Nbound]
    omega
  have hPsum : 2 * (n : ℝ) * (u : ℝ) * (Bmax : ℝ) < (P : ℝ) := by
    have hc : ((2 * n * u * Bmax : ℕ) : ℝ) < (P : ℝ) := by
      exact_mod_cast lt_of_le_of_lt hN1 hPgt
    push_cast at hc
    linarith
  have hP48 : 48 * (n : ℝ) * (Bmax : ℝ) < (P : ℝ) := by
    have hc : ((48 * n * Bmax : ℕ) : ℝ) < (P : ℝ) := by
      exact_mod_cast lt_of_le_of_lt hN2 hPgt
    push_cast at hc
    linarith
  have hPT : 2 * (n : ℝ) ^ 10 * ((Nat.ceil T : ℝ) + 1) < (P : ℝ) := by
    have hc : ((2 * n ^ 10 * (Nat.ceil T + 1) : ℕ) : ℝ) < (P : ℝ) := by
      exact_mod_cast lt_of_le_of_lt hN3 hPgt
    push_cast at hc
    linarith
  have hT_le_ceil : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
  have hTP : T / (P : ℝ) < 1 / (2 * (n : ℝ) ^ 10) := by
    have hden : (0 : ℝ) < 2 * (n : ℝ) ^ 10 := by positivity
    have hP' : 2 * (n : ℝ) ^ 10 * (T + 1) < (P : ℝ) := by
      have h1 : 2 * (n : ℝ) ^ 10 * (T + 1) ≤
          2 * (n : ℝ) ^ 10 * ((Nat.ceil T : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      linarith
    rw [div_lt_iff₀ hPpos]
    have hR : (1 / (2 * (n : ℝ) ^ 10)) * (P : ℝ) =
        (P : ℝ) / (2 * (n : ℝ) ^ 10) := by
      field_simp [hden.ne']
    rw [hR, lt_div_iff₀ hden]
    nlinarith [hP', hden]
  have hExpTail : Real.exp (-(T - 1)) ≤ 1 / (2 * (n : ℝ) ^ 10) := by
    apply zlog_exp_tail_le (by omega)
    rw [hT_def]
    exact hTailLarge
  have hTailSmall : T / (P : ℝ) + Real.exp (-(T - 1)) ≤
      1 / (n : ℝ) ^ 10 := by
    have h1 : 1 / (2 * (n : ℝ) ^ 10) + 1 / (2 * (n : ℝ) ^ 10) =
        1 / (n : ℝ) ^ 10 := by
      field_simp [hnR.ne']
      ring
    linarith [hTP, hExpTail]
  -- Psi properties
  let θ : ZMod P → ℝ := fun ξ => (ξ.val : ℝ) / (P : ℝ)
  let Cpsi : ℝ := c_R * (m : ℝ) / (2 * Real.pi ^ 2 * (r : ℝ))
  have hCpsi_pos : 0 < Cpsi := by
    dsimp only [Cpsi]
    positivity
  have hPsi_nonneg : ∀ ξ : ZMod P, 0 ≤ zPsi I v P m c_R ξ := by
    intro ξ
    have hnorm : ∀ a b : Fin r,
        0 ≤ 1 - ‖zPhi I (((ξ.val : ℝ) / (P : ℝ)) *
          ((v a - v b : ℤ) : ℝ))‖ ^ 2 := by
      intro a b
      have hn := zPhi_norm_le_one I hIcard_pos
        (((ξ.val : ℝ) / (P : ℝ)) * ((v a - v b : ℤ) : ℝ))
      have hsq : ‖zPhi I (((ξ.val : ℝ) / (P : ℝ)) *
          ((v a - v b : ℤ) : ℝ))‖ ^ 2 ≤ 1 := by
        have h0 := norm_nonneg (zPhi I (((ξ.val : ℝ) / (P : ℝ)) *
          ((v a - v b : ℤ) : ℝ)))
        nlinarith
      linarith
    dsimp only [zPsi]
    apply mul_nonneg (le_of_lt hCpsi_pos)
    apply Finset.sum_nonneg; intro a _
    apply Finset.sum_nonneg; intro b _
    exact hnorm a b
  have hPsi0 : zPsi I v P m c_R 0 = 0 := by
    dsimp only [zPsi]
    have hterm : ∀ a b : Fin r,
        1 - ‖zPhi I (((0 : ZMod P).val : ℝ) / (P : ℝ) *
          ((v a - v b : ℤ) : ℝ))‖ ^ 2 = 0 := by
      intro a b
      have hval0 : (0 : ZMod P).val = 0 := by simp
      rw [hval0]
      have hz : (((0 : ℕ) : ℝ) / (P : ℝ) * ((v a - v b : ℤ) : ℝ)) = 0 := by
        norm_num
      rw [hz, zPhi_zero_of_pos I hIcard_pos]
      norm_num
    simp only [hterm, Finset.sum_const_zero, mul_zero]
  have hsub : ∀ ξ η : ZMod P,
      Real.sqrt (zPsi I v P m c_R (ξ + η)) ≤
        Real.sqrt (zPsi I v P m c_R ξ) + Real.sqrt (zPsi I v P m c_R η) := by
    intro ξ η
    exact zlog_sqrt_Psi_add_le (P := P) I hI hu_pos v m hur hrpos c_R hcR ξ η
  -- Fourier/char bound
  have hchar_le : ∀ ξ : ZMod P,
      ‖zCharInt u xi yi P ξ‖ ≤ Real.exp (- zPsi I v P m c_R ξ) := by
    intro ξ
    have hu2 : 2 ≤ u := by
      rw [hur]
      calc 2 ≤ 2 * m := by omega
        _ ≤ r * m := Nat.mul_le_mul_right m hr2
        _ = m * r := Nat.mul_comm _ _
    exact zlog_char_le_exp_psi c_R hcR hroos I hI hu2
      v proj hproj hur ξ
  -- sum bound on integer permutation sums
  have hsum_bound : ∀ σ : Equiv.Perm (Fin u),
      |((∑ k : Fin u, xi k * yi (σ k) : ℤ) : ℝ)| ≤
        (u : ℝ) * (n : ℝ) * (Bmax : ℝ) := by
    intro σ
    have hcast : ((∑ k : Fin u, xi k * yi (σ k) : ℤ) : ℝ) =
        ∑ k : Fin u, ((xi k : ℤ) : ℝ) * ((yi (σ k) : ℤ) : ℝ) := by
      push_cast
      rfl
    rw [hcast]
    calc |∑ k : Fin u, ((xi k : ℤ) : ℝ) * ((yi (σ k) : ℤ) : ℝ)|
        ≤ ∑ k : Fin u, |((xi k : ℤ) : ℝ) * ((yi (σ k) : ℤ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin u, (n : ℝ) * (Bmax : ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul]
          have hxi : |((xi k : ℤ) : ℝ)| ≤ (n : ℝ) := by
            have hb := (zlog_idx_int_bounds I hI k).1
            have hb2 := (zlog_idx_int_bounds I hI k).2.1
            have hnon : (0 : ℝ) ≤ ((xi k : ℤ) : ℝ) := by exact_mod_cast hb
            have hlt : ((xi k : ℤ) : ℝ) ≤ (n : ℝ) := by
              have : xi k < (n : ℤ) := hb2
              exact_mod_cast (le_of_lt this)
            rw [abs_of_nonneg hnon]
            exact hlt
          have hyi : |((yi (σ k) : ℤ) : ℝ)| ≤ (Bmax : ℝ) := hBmax_le (proj (σ k))
          exact mul_le_mul hxi hyi (abs_nonneg _) (by positivity)
      _ = (u : ℝ) * ((n : ℝ) * (Bmax : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      _ = (u : ℝ) * (n : ℝ) * (Bmax : ℝ) := by ring
  -- atom bound via Fourier inversion
  let Qbound : ℝ := (1 / (P : ℝ)) * ∑ ξ : ZMod P, Real.exp (- zPsi I v P m c_R ξ)
  have hatom_le : ∀ x : ℝ,
      permAtomProb X B x ≤ Qbound := by
    intro x
    by_cases hzero : permAtomProb X B x = 0
    · rw [hzero]
      have hQnn : 0 ≤ Qbound := by
        dsimp only [Qbound]
        apply mul_nonneg (by positivity)
        apply Finset.sum_nonneg
        intro ξ _
        exact le_of_lt (Real.exp_pos _)
      exact hQnn
    · have hcard_pos : 0 < ((Finset.univ : Finset (Equiv.Perm (Fin u))).filter
          fun σ : Equiv.Perm (Fin u) => permSum X B σ = x).card := by
        by_contra h0
        have hc0 : ((Finset.univ : Finset (Equiv.Perm (Fin u))).filter
            fun σ : Equiv.Perm (Fin u) => permSum X B σ = x).card = 0 := by omega
        apply hzero
        unfold permAtomProb
        rw [hc0]
        simp
      obtain ⟨σ0, hσ0⟩ := Finset.card_pos.mp hcard_pos
      have hσ0eq : permSum X B σ0 = x := (Finset.mem_filter.mp hσ0).2
      let t : ℤ := ∑ k : Fin u, xi k * yi (σ0 k)
      have ht_eq : permSum (fun k : Fin u => ((xi k : ℤ) : ℝ))
          (fun k : Fin u => ((yi k : ℤ) : ℝ)) σ0 = (t : ℝ) := by
        unfold permSum
        dsimp only [t]
        push_cast
        rfl
      have hXσ0 : permSum (fun k : Fin u => ((xi k : ℤ) : ℝ)) B σ0 = x := by
        have h1 : permSum X B σ0 =
            permSum (fun k : Fin u => ((xi k : ℤ) : ℝ)) B σ0 := by
          unfold permSum
          apply Finset.sum_congr rfl; intro k _; rw [hXeq k]
        rw [← h1, hσ0eq]
      have hset_eq : (Finset.univ.filter fun σ : Equiv.Perm (Fin u) =>
            permSum X B σ = x) =
          (Finset.univ.filter fun σ : Equiv.Perm (Fin u) =>
            permSum (fun k : Fin u => ((xi k : ℤ) : ℝ))
              (fun k : Fin u => ((yi k : ℤ) : ℝ)) σ = (t : ℝ)) := by
        apply Finset.filter_congr
        intro σ _
        rw [hXsub σ, ← hXσ0, hveq' σ σ0, ht_eq]
      have hperm_eq_x : permAtomProb X B x =
          permAtomProb (fun k : Fin u => ((xi k : ℤ) : ℝ))
            (fun k : Fin u => ((yi k : ℤ) : ℝ)) (t : ℝ) := by
        unfold permAtomProb
        rw [hset_eq]
      have hsmall : ∀ σ : Equiv.Perm (Fin u),
          |((∑ k : Fin u, xi k * yi (σ k) : ℤ) : ℝ) - (t : ℝ)| < (P : ℝ) := by
        intro σ
        have h1 := hsum_bound σ
        have ht_abs : |(t : ℝ)| ≤ (u : ℝ) * (n : ℝ) * (Bmax : ℝ) := by
          have hcast : (t : ℝ) =
              ((∑ k : Fin u, xi k * yi (σ0 k) : ℤ) : ℝ) := by
            simp [t]
          rw [hcast]
          exact hsum_bound σ0
        have hdiff : |((∑ k : Fin u, xi k * yi (σ k) : ℤ) : ℝ) - (t : ℝ)| ≤
            |((∑ k : Fin u, xi k * yi (σ k) : ℤ) : ℝ)| + |(t : ℝ)| :=
          abs_sub _ _
        have h2 : 2 * ((u : ℝ) * (n : ℝ) * (Bmax : ℝ)) < (P : ℝ) := by
          have hP' := hPsum
          nlinarith [hP']
        linarith
      have hfourier := zlog_fourier_inversion_bound xi yi t hsmall
      calc permAtomProb X B x
          = permAtomProb (fun k : Fin u => ((xi k : ℤ) : ℝ))
              (fun k : Fin u => ((yi k : ℤ) : ℝ)) (t : ℝ) := hperm_eq_x
        _ ≤ (1 / (P : ℝ)) * ∑ ξ : ZMod P, ‖zCharInt u xi yi P ξ‖ := hfourier
        _ ≤ (1 / (P : ℝ)) * ∑ ξ : ZMod P, Real.exp (- zPsi I v P m c_R ξ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum
            intro ξ _
            exact hchar_le ξ
        _ = Qbound := rfl
  have hQ_le : (permSumDist u X B).Q ≤ Qbound :=
    permSumDist_Q_le u X B Qbound hatom_le
  -- level set bound and CD shell bound
  let E_T : Finset (ZMod P) := Finset.univ.filter fun ξ : ZMod P =>
    zPsi I v P m c_R ξ ≤ c_R * (u : ℝ) / (500 * Real.pi ^ 2)
  let κ : ℝ := (E_T.card : ℝ) / (P : ℝ)
  have hlevel_ET : E_T = Finset.univ.filter fun ξ : ZMod P =>
      zPsi I v P m c_R ξ ≤ T := by
    apply Finset.filter_congr
    intro ξ _
    rw [hT_def]
  have hlevel : ((Finset.univ.filter fun ξ : ZMod P =>
      zPsi I v P m c_R ξ ≤ T).card : ℝ) / (P : ℝ) ≤ κ := by
    rw [← hlevel_ET]
  have hlevel_bound := zlog_level_set_bound hnBig hr2 hrcase hm hur I hI hgood
    v hv proj hproj Bmax hBmax_le hP48 c_R hcR
  have hκ_le : κ ≤ 800000000 / ((n : ℝ) * (r : ℝ)) := by
    simpa only [κ, E_T] using hlevel_bound
  have hκ1 : κ < 1 := by
    have hposn : (0 : ℝ) < (n : ℝ) * (r : ℝ) := by positivity
    have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have hnBigR : (1600000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnBig
    have hbound_lt : (800000000 : ℝ) / ((n : ℝ) * (r : ℝ)) < 1 := by
      rw [div_lt_one hposn]
      nlinarith [hnBigR, hr2R]
    linarith
  have hcd := zlog_cd_shell_bound hPprime (zPsi I v P m c_R) hPsi_nonneg hPsi0
    hsub T hT_pos κ hκ1 hlevel
  have hQ_cd : (permSumDist u X B).Q ≤
      8 * κ / Real.sqrt T + T / (P : ℝ) + Real.exp (-(T - 1)) :=
    le_trans hQ_le hcd
  -- bound main term
  have hsqrtT : Real.sqrt T =
      Real.sqrt c0 * Real.sqrt ((m : ℝ) * (r : ℝ)) := by
    dsimp only [T]
    have hu_eq : (u : ℝ) = (m : ℝ) * (r : ℝ) := by exact_mod_cast hur
    rw [hu_eq, Real.sqrt_mul (le_of_lt hc0_pos)]
  have hκ_term : 8 * κ / Real.sqrt T ≤
      (6400000000 / Real.sqrt c0) /
        ((n : ℝ) * Real.sqrt ((m : ℝ) * ((r : ℝ) ^ 3))) := by
    have hsqrtc0_pos : 0 < Real.sqrt c0 := Real.sqrt_pos.mpr hc0_pos
    have hsqrtmr_pos : 0 < Real.sqrt ((m : ℝ) * (r : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    rw [hsqrtT]
    have h1 : 8 * κ / (Real.sqrt c0 * Real.sqrt ((m : ℝ) * (r : ℝ))) ≤
        8 * ((800000000 : ℝ) / ((n : ℝ) * (r : ℝ))) /
          (Real.sqrt c0 * Real.sqrt ((m : ℝ) * (r : ℝ))) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h := mul_le_mul_of_nonneg_left hκ_le (by norm_num : (0 : ℝ) ≤ 8)
      linarith
    have h2 : 8 * ((800000000 : ℝ) / ((n : ℝ) * (r : ℝ))) /
          (Real.sqrt c0 * Real.sqrt ((m : ℝ) * (r : ℝ))) =
        (6400000000 / Real.sqrt c0) /
          ((n : ℝ) * ((r : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ)))) := by
      field_simp [hnR.ne', hrR.ne', hsqrtc0_pos.ne', hsqrtmr_pos.ne']
      ring
    have h3 : (n : ℝ) * ((r : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ))) =
        (n : ℝ) * Real.sqrt ((m : ℝ) * ((r : ℝ) ^ 3)) := by
      rw [zlog_sqrt_mr3 m r hrpos]
    rw [h3] at h2
    linarith
  -- tail bound
  have hu_le_n : u ≤ n := by
    rw [← hI]
    calc I.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  have hr_le_u : r ≤ u := by
    rw [hur]
    exact Nat.le_mul_of_pos_left r (by omega : 0 < m)
  have hle_mr3 : (m : ℝ) * (r : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
    have huR' : (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast hu_le_n
    have hrle : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hr_le_u hu_le_n)
    have h1 : (m : ℝ) * (r : ℝ) ^ 3 = (u : ℝ) * (r : ℝ) ^ 2 := by
      have hu_eq : (u : ℝ) = (m : ℝ) * (r : ℝ) := by exact_mod_cast hur
      rw [hu_eq]; ring
    rw [h1]
    have hsq : (r : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ hrR.le hrle 2
    have h2 : (u : ℝ) * (r : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
      mul_le_mul huR' hsq (sq_nonneg _) (le_of_lt hnR)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h3 : (n : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
      rw [show (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 by ring]
      exact pow_le_pow_right₀ hn1 (by norm_num)
    linarith
  have hsqrt_le : Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3) ≤ (n : ℝ) ^ 2 := by
    have h := Real.sqrt_le_sqrt hle_mr3
    have hsq : Real.sqrt ((n : ℝ) ^ 4) = (n : ℝ) ^ 2 := by
      rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)]
    rwa [hsq] at h
  have htail_le : 1 / (n : ℝ) ^ 10 ≤
      1 / ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) := by
    have hden_pos : (0 : ℝ) < (n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3) := by
      apply mul_pos hnR
      exact Real.sqrt_pos.mpr (by positivity)
    apply one_div_le_one_div_of_le hden_pos
    calc (n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)
        ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hnR)
      _ = (n : ℝ) ^ 3 := by ring
      _ ≤ (n : ℝ) ^ 10 := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          exact pow_le_pow_right₀ hn1 (by norm_num)
  have hQ_bound : (permSumDist u X B).Q ≤
      (6400000000 / Real.sqrt c0) /
          ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) + 1 / (n : ℝ) ^ 10 := by
    linarith [hQ_cd, hκ_term, hTailSmall]
  have hden_pos : (0 : ℝ) < (n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3) := by
    apply mul_pos hnR
    exact Real.sqrt_pos.mpr (by positivity)
  have hfinal : (permSumDist u X B).Q ≤
      (6400000000 / Real.sqrt c0 + 2) /
        ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) := by
    let A : ℝ := 6400000000 / Real.sqrt c0
    let D : ℝ := (n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)
    have hDA : 0 < D := hden_pos
    have h1 : A / D + 1 / (n : ℝ) ^ 10 ≤ A / D + 1 / D := by
      linarith [htail_le]
    have h2 : A / D + 1 / D ≤ (A + 2) / D := by
      have hAeq : A / D + 1 / D = (A + 1) / D := by
        field_simp [ne_of_gt hDA]
      rw [hAeq]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hDA)
    have h3 : (A + 2) / D =
        (6400000000 / Real.sqrt c0 + 2) /
          ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) := rfl
    calc (permSumDist u X B).Q
        ≤ A / D + 1 / (n : ℝ) ^ 10 := hQ_bound
      _ ≤ A / D + 1 / D := h1
      _ ≤ (A + 2) / D := h2
      _ = (6400000000 / Real.sqrt c0 + 2) /
            ((n : ℝ) * Real.sqrt ((m : ℝ) * (r : ℝ) ^ 3)) := h3
  simpa only [c0] using hfinal


lemma zlog_exp_decay_dominates (A d : ℝ) (hA : 0 ≤ A) (hd : 0 < d) (k : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      A * (n : ℝ) ^ k * Real.exp (-(d * (n : ℝ) ^ (1 / 10 : ℝ))) ≤ 1 := by
  by_cases hA0 : A = 0
  · subst A
    exact ⟨1, by omega, fun n _ => by simp⟩
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    let m : ℕ := 10 * k
    have hlim0 : Filter.Tendsto (fun x : ℝ => x ^ m * Real.exp (-x)) Filter.atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
    have hlim : Filter.Tendsto
        (fun x : ℝ => (A / d ^ m) * (x ^ m * Real.exp (-x)))
        Filter.atTop (nhds 0) := by
      simpa using hlim0.const_mul (A / d ^ m)
    have hev0 : ∀ᶠ x : ℝ in Filter.atTop,
        (A / d ^ m) * (x ^ m * Real.exp (-x)) < 1 :=
      hlim.eventually (Iio_mem_nhds zero_lt_one)
    rcases Filter.eventually_atTop.1 hev0 with ⟨X, hX⟩
    let A0 : ℝ := max 0 (X / d)
    obtain ⟨N1, hN1, hN1prop⟩ := exists_nat_rpow_ge_const
      (δ := (1 / 10 : ℝ)) (by norm_num) (le_max_left 0 (X / d))
    refine ⟨max N1 1, by omega, ?_⟩
    intro n hn
    have hnN1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hpow_ge : A0 ≤ (n : ℝ) ^ (1 / 10 : ℝ) := hN1prop n hnN1
    have hXle : X ≤ d * ((n : ℝ) ^ (1 / 10 : ℝ)) := by
      by_cases hX0 : X ≤ 0
      · have hdpos : 0 ≤ d * ((n : ℝ) ^ (1 / 10 : ℝ)) := by positivity
        linarith
      · have hXd : X / d ≤ (n : ℝ) ^ (1 / 10 : ℝ) :=
          le_trans (le_max_right 0 (X / d)) hpow_ge
        have hmul := mul_le_mul_of_nonneg_left hXd (le_of_lt hd)
        have hdiv : d * (X / d) = X := by field_simp [hd.ne']
        rwa [hdiv] at hmul
    have hlt := hX (d * ((n : ℝ) ^ (1 / 10 : ℝ))) hXle
    have hpow_eq : (d * ((n : ℝ) ^ (1 / 10 : ℝ))) ^ m =
        d ^ m * (n : ℝ) ^ k := by
      rw [← Real.rpow_natCast (d * ((n : ℝ) ^ (1 / 10 : ℝ))) m]
      rw [Real.mul_rpow (le_of_lt hd) (Real.rpow_nonneg hnR.le _)]
      rw [Real.rpow_natCast d m]
      congr 1
      dsimp only [m]
      rw [← Real.rpow_mul hnR.le]
      rw [show (1 / 10 : ℝ) * ((10 * k : ℕ) : ℝ) = (k : ℝ) by push_cast; ring]
      rw [Real.rpow_natCast]
    have hEq2 : (A / d ^ m) *
          ((d * ((n : ℝ) ^ (1 / 10 : ℝ))) ^ m *
            Real.exp (-(d * ((n : ℝ) ^ (1 / 10 : ℝ))))) =
        A * (n : ℝ) ^ k * Real.exp (-(d * ((n : ℝ) ^ (1 / 10 : ℝ)))) := by
      rw [hpow_eq]
      field_simp [pow_ne_zero m hd.ne']
    rw [← hEq2]
    exact le_of_lt hlt

lemma zlog_exists_N0 (c_R : ℝ) (hcR : 0 < c_R) :
    ∃ N0 : ℕ, 140000 ≤ N0 ∧ 1600000000 ≤ N0 ∧ 48 ^ 10 ≤ N0 ∧
      ∀ n : ℕ, N0 ≤ n →
        ∀ u : ℕ, (n : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (u : ℝ) →
          (2520 * (n : ℝ) * Real.exp (-(u : ℝ) / 7000) ≤ 1 / (n : ℝ) ^ 10) ∧
          (10 * Real.log (n : ℝ) + Real.log 2 ≤
            c_R * (u : ℝ) / (500 * Real.pi ^ 2) - 1) := by
  have hc0_pos : 0 < c_R / (500 * Real.pi ^ 2) := by positivity
  obtain ⟨Nexp, hNexp1, hNexp⟩ := zlog_exp_decay_dominates 2520 (1 / 14000 : ℝ)
    (by norm_num) (by norm_num) 11
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Clog : ℝ := (1000 * Real.pi ^ 2 / c_R) *
    (10 + (Real.log 2 + 1) / Real.log 2)
  have hClog_pos : 0 < Clog := by
    dsimp only [Clog]
    have h1 : 0 < 1000 * Real.pi ^ 2 / c_R := by positivity
    have h2 : 0 < 10 + (Real.log 2 + 1) / Real.log 2 := by positivity
    positivity
  obtain ⟨Nlog, hNlog1, hNlog⟩ := exists_nat_rpow_ge_mul_log
    (δ := (1 / 10 : ℝ)) (by norm_num) hClog_pos
  let Mbase : ℕ := max (max 140000 1600000000) (48 ^ 10)
  let N0 : ℕ := max Mbase (max Nexp Nlog)
  have h140N0 : 140000 ≤ N0 := by
    apply le_trans _ (le_max_left Mbase (max Nexp Nlog))
    apply le_trans _ (le_max_left (max 140000 1600000000) (48 ^ 10))
    exact le_max_left 140000 1600000000
  have h160N0 : 1600000000 ≤ N0 := by
    apply le_trans _ (le_max_left Mbase (max Nexp Nlog))
    apply le_trans _ (le_max_left (max 140000 1600000000) (48 ^ 10))
    exact le_max_right 140000 1600000000
  have h48N0 : 48 ^ 10 ≤ N0 := by
    apply le_trans _ (le_max_left Mbase (max Nexp Nlog))
    exact le_max_right (max 140000 1600000000) (48 ^ 10)
  refine ⟨N0, h140N0, h160N0, h48N0, ?_⟩
  · intro n hn u hu
    have hn140 : 140000 ≤ n := le_trans h140N0 hn
    have hn160 : 1600000000 ≤ n := le_trans h160N0 hn
    have hn48 : 48 ^ 10 ≤ n := le_trans h48N0 hn
    have hnExp : Nexp ≤ n := by
      apply le_trans _ hn
      apply le_trans _ (le_max_right Mbase (max Nexp Nlog))
      exact le_max_left Nexp Nlog
    have hnLog : Nlog ≤ n := by
      apply le_trans _ hn
      apply le_trans _ (le_max_right Mbase (max Nexp Nlog))
      exact le_max_right Nexp Nlog
    have hn2 : 2 ≤ n := by omega
    have hnpos : 0 < n := by omega
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    constructor
    · -- good event failure decay
      have hu_ge : (n : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (u : ℝ) := hu
      have h_exp_le : Real.exp (-(u : ℝ) / 7000) ≤
          Real.exp (-((1 / 14000 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hhalf : (n : ℝ) ^ (1 / 10 : ℝ) / 2 / 7000 =
            (1 / 14000 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) := by ring
        linarith [hu_ge]
      have hdec := hNexp n hnExp
      have hnpow_pos : (0 : ℝ) < (n : ℝ) ^ 10 := by positivity
      rw [le_div_iff₀ hnpow_pos]
      calc 2520 * (n : ℝ) * Real.exp (-(u : ℝ) / 7000) * (n : ℝ) ^ 10
          = 2520 * (n : ℝ) ^ 11 * Real.exp (-(u : ℝ) / 7000) := by ring
        _ ≤ 2520 * (n : ℝ) ^ 11 *
              Real.exp (-((1 / 14000 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ))) := by
            apply mul_le_mul_of_nonneg_left h_exp_le (by positivity)
        _ ≤ 1 := hdec
    · -- tail log bound
      have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      have hstep1 : 10 * Real.log (n : ℝ) + Real.log 2 + 1 ≤
          (10 + (Real.log 2 + 1) / Real.log 2) * Real.log (n : ℝ) := by
        have hcoef : 0 ≤ (Real.log 2 + 1) / Real.log 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hlog_ge hcoef
        have hlog2pos := hlog2_pos
        have hEq : ((Real.log 2 + 1) / Real.log 2) * Real.log 2 = Real.log 2 + 1 := by
          field_simp [hlog2pos.ne']
        rw [hEq] at hmul
        linarith [hmul]
      have hlog_le : Clog * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := hNlog n hnLog
      let K : ℝ := 10 + (Real.log 2 + 1) / Real.log 2
      have hCoeff : (c_R / (1000 * Real.pi ^ 2)) * Clog = K := by
        dsimp only [Clog, K]
        field_simp [hcR.ne', Real.pi_pos.ne']
      have hKlog : K * Real.log (n : ℝ) ≤
          (c_R / (1000 * Real.pi ^ 2)) * (n : ℝ) ^ (1 / 10 : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hlog_le
          (by positivity : 0 ≤ c_R / (1000 * Real.pi ^ 2))
        have hleft : (c_R / (1000 * Real.pi ^ 2)) * (Clog * Real.log (n : ℝ)) =
            ((c_R / (1000 * Real.pi ^ 2)) * Clog) * Real.log (n : ℝ) := by ring
        rwa [hleft, hCoeff] at h
      have hbig : 10 * Real.log (n : ℝ) + Real.log 2 + 1 ≤
          (c_R / (1000 * Real.pi ^ 2)) * (n : ℝ) ^ (1 / 10 : ℝ) := by
        have hstep1' : 10 * Real.log (n : ℝ) + Real.log 2 + 1 ≤
            K * Real.log (n : ℝ) := hstep1
        linarith [hstep1', hKlog]
      have hcoef2 : c_R * (u : ℝ) / (500 * Real.pi ^ 2) - 1 ≥
          c_R / (1000 * Real.pi ^ 2) * (n : ℝ) ^ (1 / 10 : ℝ) - 1 := by
        have hmul := mul_le_mul_of_nonneg_left hu
          (by positivity : 0 ≤ c_R / (500 * Real.pi ^ 2))
        have hEq : c_R / (500 * Real.pi ^ 2) * ((n : ℝ) ^ (1 / 10 : ℝ) / 2) =
            c_R / (1000 * Real.pi ^ 2) * (n : ℝ) ^ (1 / 10 : ℝ) := by ring
        have hEq2 : c_R / (500 * Real.pi ^ 2) * (u : ℝ) =
            c_R * (u : ℝ) / (500 * Real.pi ^ 2) := by ring
        rw [hEq, hEq2] at hmul
        linarith [hmul]
      linarith [hbig, hcoef2]


lemma zlog_permSumDist_Q_comm (u : ℕ) (A B : Fin u → ℝ) :
    (permSumDist u A B).Q = (permSumDist u B A).Q := by
  classical
  apply le_antisymm
  · apply permSumDist_Q_le
    intro x
    have hcomm : permAtomProb A B x = permAtomProb B A x := permAtomProb_comm A B x
    rw [hcomm, ← permSumDist_prob u B A x]
    exact FinDist.prob_le_Q _ x
  · apply permSumDist_Q_le
    intro x
    have hcomm : permAtomProb B A x = permAtomProb A B x := permAtomProb_comm B A x
    rw [hcomm, ← permSumDist_prob u A B x]
    exact FinDist.prob_le_Q _ x

set_option maxHeartbeats 8000000 in
lemma zlog_dense_zero_log {n : ℕ} (hn140 : 140000 ≤ n) (hnBig : 1600000000 ≤ n)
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
    (hTailU : ∀ u : ℕ, (n : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (u : ℝ) →
      10 * Real.log (n : ℝ) + Real.log 2 ≤
        c_R * (u : ℝ) / (500 * Real.pi ^ 2) - 1)
    (hGoodFailU : ∀ u : ℕ, (n : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (u : ℝ) →
      2520 * (n : ℝ) * Real.exp (-(u : ℝ) / 7000) ≤ 1 / (n : ℝ) ^ 10)
    (w : Fin n → ℝ) (hM : 0 < multisetM w)
    (hk : Real.sqrt (n : ℝ) < (n : ℝ) - (maxMult w : ℝ)) (x : ℝ) :
    permAtomProb w (fun i : Fin n => (i.val : ℝ)) x ≤
      (2 * (2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2))) *
        (6400000000 / Real.sqrt (c_R / (500 * Real.pi ^ 2)) + 3)) /
        ((n : ℝ) * Real.sqrt (multisetM w)) := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hc0_pos : 0 < c_R / (500 * Real.pi ^ 2) := by positivity
  let C0 : ℝ := 2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2))
  have hC0pos : 0 < C0 := by
    dsimp only [C0]
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h32 : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  let A1 : ℝ := 6400000000 / Real.sqrt (c_R / (500 * Real.pi ^ 2)) + 2
  have hA1pos : 0 < A1 := by
    dsimp only [A1]
    have hroot : 0 < Real.sqrt (c_R / (500 * Real.pi ^ 2)) :=
      Real.sqrt_pos.mpr hc0_pos
    positivity
  let A2 : ℝ := A1 + 1
  have hA2pos : 0 < A2 := by dsimp only [A2]; linarith
  let a : Fin n → ℝ := fun i => (i.val : ℝ)
  have ha : Function.Injective a := by
    intro i j h
    apply Fin.ext
    dsimp only [a] at h
    exact_mod_cast h
  -- dyadic trimmed weight bound
  let x0 : ℝ := (n : ℝ) ^ (1 / 10 : ℝ)
  let T0 : ℕ := Nat.floor x0
  let S : Finset ℕ := (dyadicD w).filter fun d => T0 ≤ (dyadicJ w d).card
  have htrim := dyadic_trimmed_weight_bound w hn140 hM hk
  dsimp only at htrim
  obtain ⟨hSne, hSweight⟩ := htrim
  -- x0 ≥ 2 and floor bound
  have hx0_ge2 : (2 : ℝ) ≤ x0 := by
    have hpow : (2 : ℝ) ^ 10 ≤ (n : ℝ) := by
      have hnat : 1024 ≤ n := by omega
      have h : ((1024 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
      have h1024 : ((2 : ℝ) ^ 10) = 1024 := by norm_num
      rw [h1024]
      exact h
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 10) hpow
      (by norm_num : (0 : ℝ) ≤ (1 / 10 : ℝ))
    have hleft : ((2 : ℝ) ^ 10) ^ (1 / 10 : ℝ) = 2 :=
      pow_ten_rpow_one_tenth 2 (by norm_num)
    rwa [hleft] at h
  have hT0_ge2 : 2 ≤ T0 := by
    apply Nat.le_floor
    exact hx0_ge2
  have hT0_half : x0 / 2 ≤ (T0 : ℝ) := floor_ge_half_of_two_le hx0_ge2
  let m : ℕ := S.card
  have hmpos : 0 < m := by
    dsimp only [m]
    exact Finset.card_pos.mpr hSne
  haveI : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
  let eS : Fin m ≃ {d : ℕ // d ∈ S} := (Finset.equivFin S).symm
  let dOf : Fin m → ℕ := fun i => (eS i).val
  have hdS : ∀ i, dOf i ∈ S := fun i => (eS i).property
  have hdD : ∀ i, dOf i ∈ dyadicD w := fun i =>
    (Finset.mem_filter.mp (hdS i)).1
  have hT_le : ∀ i, T0 ≤ (dyadicJ w (dOf i)).card := fun i =>
    (Finset.mem_filter.mp (hdS i)).2
  let u : Fin m → ℕ := fun i => (dyadicJ w (dOf i)).card
  let J : Fin m → Finset (Fin n) := fun i => dyadicJ w (dOf i)
  have hJcard : ∀ i, (J i).card = u i := fun i => rfl
  have hu2 : ∀ i, 2 ≤ u i := by
    intro i
    have h1 : T0 ≤ u i := hT_le i
    omega
  have hu_pos : ∀ i, 0 < u i := by
    intro i; have := hu2 i; omega
  have hJdisj : ∀ i j : Fin m, i ≠ j → Disjoint (J i) (J j) := by
    intro i j hij
    have hvalne : dOf i ≠ dOf j := by
      intro heq
      apply hij
      apply eS.injective
      exact Subtype.ext heq
    dsimp only [J]
    exact dyadicJ_disjoint w (hdD i) (hdD j) hvalne
  have hjuge : ∀ i, x0 / 2 ≤ (u i : ℝ) := by
    intro i
    have h1 : (T0 : ℝ) ≤ (u i : ℝ) := by
      dsimp only [u]
      exact_mod_cast hT_le i
    linarith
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
  -- block bound for each i
  have hQleZ : ∀ (i : Fin m) (I : Finset (Fin n)), I.card = u i →
      (permSumDist (u i) (subseqU w (u i) (J i)) (subseqU a (u i) I)).Q ≤
        (if zGoodSubset n I then A1 / ((n : ℝ) * Real.sqrt (Wi i)) else 1) := by
    intro i I hI
    let d := dOf i
    let r := 2 ^ d
    let mi := dyadicM w d
    have hdD' : d ∈ dyadicD w := hdD i
    have hdDinfo := (mem_dyadicD w d).mp hdD'
    have hd1 : 1 ≤ d := hdDinfo.2.1
    have hmi1 : 1 ≤ mi := hdDinfo.2.2
    have hucard : u i = mi * r := by
      dsimp only [u, J]
      exact dyadicJ_card w hdD'
    have hr2 : 2 ≤ r := by
      have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) hd1
      simpa using h
    have hrcase : r = 2 ∨ 4 ≤ r := by
      by_cases hd1eq : d = 1
      · left; dsimp only [r]; rw [hd1eq]; norm_num
      · right
        have hd2 : 2 ≤ d := by omega
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num : 0 < 2) hd2
    obtain ⟨B0, proj, hproj, hB, hB0inj⟩ :=
      exists_dyadic_proj w hdD' (hJcard i)
    have hWi_eq : Wi i = (mi : ℝ) * (r : ℝ) ^ 3 := by
      rfl
    by_cases hgood : zGoodSubset n I
    · rw [if_pos hgood]
      have hsbl := zlog_single_block_bound hnBig hr2 hrcase hmi1 hucard
        (hjuge i) c_R hcR (hTailU (u i) (hjuge i)) hroos
        I hI hgood B0 hB0inj proj hproj (subseqU w (u i) (J i)) hB
      have hcomm := zlog_permSumDist_Q_comm (u i)
        (subseqU w (u i) (J i)) (subseqU a (u i) I)
      rw [hcomm]
      simpa [A1, hWi_eq] using hsbl
    · rw [if_neg hgood]
      apply permSumDist_Q_le
      intro y
      exact permAtomProb_le_one _ _ y
  have hQhalf : ∀ (i : Fin m) (I : Finset (Fin n)), I.card = u i →
      (permSumDist (u i) (subseqU w (u i) (J i)) (subseqU a (u i) I)).Q ≤ 1 / 2 := by
    intro i I hI
    have hYtwo : ∃ k l : Fin (u i),
        subseqU w (u i) (J i) k ≠ subseqU w (u i) (J i) l :=
      dyadic_subseqU_two_values w (hdD i) (hJcard i)
    have hXinj : Function.Injective (subseqU a (u i) I) :=
      subseqU_injective_of_injective a ha I hI
    apply permSumDist_Q_le
    intro y
    exact permAtomProb_le_half_of_injective _ _ hXinj hYtwo y
  have hZpos : ∀ (i : Fin m) (I : Finset (Fin n)), I.card = u i →
      0 < (if zGoodSubset n I then A1 / ((n : ℝ) * Real.sqrt (Wi i)) else 1) := by
    intro i I hI
    split_ifs with hgood
    · have hDpos : (0 : ℝ) < (n : ℝ) * Real.sqrt (Wi i) := by
        apply mul_pos hnR (Real.sqrt_pos.mpr (hWi_pos i))
      exact div_pos hA1pos hDpos
    · norm_num
  -- average of Fi over I
  have hFi_avg : ∀ i : Fin m,
      (1 / (Nat.choose n (u i) : ℝ)) *
        (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (u i),
          (if zGoodSubset n I then A1 / ((n : ℝ) * Real.sqrt (Wi i)) else 1)) ≤
        A2 / ((n : ℝ) * Real.sqrt (Wi i)) := by
    intro i
    let Sall := (Finset.univ : Finset (Fin n)).powersetCard (u i)
    let D : ℝ := (n : ℝ) * Real.sqrt (Wi i)
    have hDpos : 0 < D := mul_pos hnR (Real.sqrt_pos.mpr (hWi_pos i))
    have hchoose_pos : (0 : ℝ) < (Nat.choose n (u i) : ℝ) := by
      have hu_le_n : u i ≤ n := by
        rw [← hJcard i]
        calc (J i).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := by simp
      exact_mod_cast Nat.choose_pos hu_le_n
    have hpoint : ∀ I ∈ Sall,
        (if zGoodSubset n I then A1 / D else 1) ≤
          A1 / D + (if ¬ zGoodSubset n I then (1 : ℝ) else 0) := by
      intro I _
      by_cases hg : zGoodSubset n I
      · simp [hg]
      · have hpos : 0 < A1 / D := div_pos hA1pos hDpos
        simp [hg]
        linarith
    have hsum1 : (1 / (Nat.choose n (u i) : ℝ)) *
        (∑ I ∈ Sall, (A1 / D + (if ¬ zGoodSubset n I then (1 : ℝ) else 0))) =
        A1 / D + (1 / (Nat.choose n (u i) : ℝ)) *
          (∑ I ∈ Sall, (if ¬ zGoodSubset n I then (1 : ℝ) else 0)) := by
      rw [Finset.sum_add_distrib, mul_add]
      apply congrArg (· + (1 / (Nat.choose n (u i) : ℝ)) *
          (∑ I ∈ Sall, (if ¬ zGoodSubset n I then (1 : ℝ) else 0)))
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hchoose_pos.ne']
    have hstep : (1 / (Nat.choose n (u i) : ℝ)) *
          (∑ I ∈ Sall, (if ¬ zGoodSubset n I then (1 : ℝ) else 0)) ≤
        1 / (n : ℝ) ^ 10 := by
      have hn2 := hn2
      have hu1 : 1 ≤ u i := by have := hu2 i; omega
      have hu_le_n : u i ≤ n := by
        rw [← hJcard i]
        calc (J i).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := by simp
      have hgfa := zlog_good_failure_avg (n := n) (u := u i) hn2 hu1 hu_le_n
      exact le_trans hgfa (hGoodFailU (u i) (hjuge i))
    have hpow_le : 1 / (n : ℝ) ^ 10 ≤ 1 / D := by
      apply one_div_le_one_div_of_le hDpos
      dsimp only [D]
      have hple : Real.sqrt (Wi i) ≤ (n : ℝ) ^ 9 := by
        -- Wi ≤ n^3, sqrt ≤ n^2 ≤ n^9
        have hule : (u i : ℝ) ≤ (n : ℝ) := by
          have hnat : u i ≤ n := by
            rw [← hJcard i]
            calc (J i).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
              _ = n := by simp
          exact_mod_cast hnat
        have hWi_le : Wi i ≤ (n : ℝ) ^ 3 := by
          let d := dOf i
          let r := 2 ^ d
          let mi := dyadicM w d
          have hdDinfo := (mem_dyadicD w d).mp (hdD i)
          have hmi1 : 1 ≤ mi := hdDinfo.2.2
          have hucard_local : u i = mi * r := by
            dsimp only [u, J, mi, r, d]; exact dyadicJ_card w (hdD i)
          have hWi_eq : Wi i = (mi : ℝ) * (r : ℝ) ^ 3 := rfl
          rw [hWi_eq]
          -- mi ≤ n, r ≤ n so mi*r^3 ≤? use u=mi*r ≤ n and r≤u? Actually r≤u via mi≥1
          have hucard : u i = mi * r := hucard_local
          have hmiR : (1 : ℝ) ≤ (mi : ℝ) := by exact_mod_cast hmi1
          have hrpos : 0 < r := Nat.two_pow_pos d
          have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
          have hnat_le : u i ≤ n := by exact_mod_cast hule
          have hmi_le : (mi : ℝ) ≤ (n : ℝ) := by
            have : mi ≤ n := by
              calc mi = mi * 1 := (Nat.mul_one mi).symm
                _ ≤ mi * r := Nat.mul_le_mul_left mi hrpos
                _ = u i := hucard.symm
                _ ≤ n := hnat_le
            exact_mod_cast this
          have hr_le : (r : ℝ) ≤ (n : ℝ) := by
            have : r ≤ n := by
              calc r = 1 * r := (Nat.one_mul r).symm
                _ ≤ mi * r := Nat.mul_le_mul_right r hmi1
                _ = u i := hucard.symm
                _ ≤ n := hnat_le
            exact_mod_cast this
          have hr2R : (r : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hrR) hr_le 2
          have h1 : (mi : ℝ) * (r : ℝ) ^ 3 = (mi * r : ℝ) * (r : ℝ) ^ 2 := by
            ring
          rw [h1]
          have h2 : (mi * r : ℝ) * (r : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 := by
            have hmr : (mi * r : ℝ) ≤ (n : ℝ) := by
              have hcast : (mi : ℝ) * (r : ℝ) = (u i : ℝ) := by
                rw [← Nat.cast_mul, hucard_local]
              rwa [hcast]
            exact mul_le_mul hmr hr2R (sq_nonneg _) (le_of_lt hnR)
          have h3 : (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 := by ring
          linarith [h2, h3]
        have hsqrt_le : Real.sqrt (Wi i) ≤ (n : ℝ) ^ 2 := by
          have h := Real.sqrt_le_sqrt hWi_le
          have hsq : Real.sqrt ((n : ℝ) ^ 3) ≤ (n : ℝ) ^ 2 := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            have h3 : (n : ℝ) ^ 3 ≤ ((n : ℝ) ^ 2) ^ 2 := by
              rw [show ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 by ring]
              exact pow_le_pow_right₀ hn1 (by norm_num)
            have hsq2 : Real.sqrt (((n : ℝ) ^ 2) ^ 2) = (n : ℝ) ^ 2 :=
              Real.sqrt_sq (sq_nonneg _)
            have hle := Real.sqrt_le_sqrt h3
            rwa [hsq2] at hle
          linarith
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        calc Real.sqrt (Wi i) ≤ (n : ℝ) ^ 2 := hsqrt_le
          _ ≤ (n : ℝ) ^ 9 := pow_le_pow_right₀ hn1 (by norm_num)
      calc (n : ℝ) * Real.sqrt (Wi i) ≤ (n : ℝ) * (n : ℝ) ^ 9 :=
            mul_le_mul_of_nonneg_left hple (le_of_lt hnR)
        _ = (n : ℝ) ^ 10 := by ring
    calc (1 / (Nat.choose n (u i) : ℝ)) *
          (∑ I ∈ Sall,
            (if zGoodSubset n I then A1 / D else 1))
        ≤ (1 / (Nat.choose n (u i) : ℝ)) *
            (∑ I ∈ Sall,
              (A1 / D + (if ¬ zGoodSubset n I then (1 : ℝ) else 0))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum hpoint
      _ = A1 / D + (1 / (Nat.choose n (u i) : ℝ)) *
            (∑ I ∈ Sall, (if ¬ zGoodSubset n I then (1 : ℝ) else 0)) := hsum1
      _ ≤ A1 / D + 1 / (n : ℝ) ^ 10 := by linarith [hstep]
      _ ≤ A1 / D + 1 / D := by linarith [hpow_le]
      _ = A2 / D := by
          dsimp only [A2]
          field_simp [ne_of_gt hDpos]
  -- now the dyadic skeleton
  have hcond := permAtomProb_le_avg_sumDistQ (n := n) (m := m) hmpos u J
    hJdisj hJcard w a x
  let qPi : Equiv.Perm (Fin n) → ℝ := fun π =>
    (FinDist.sumDist (fun i : Fin m =>
      permSumDist (u i) (subseqU w (u i) (J i))
        (subseqU a (u i) ((J i).image π)))).Q
  have hcond' : permAtomProb w a x ≤
      (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), qPi π := by
    simpa [qPi, J, u] using hcond
  let Fi : Fin m → Finset (Fin n) → ℝ := fun i I =>
    if zGoodSubset n I then A1 / ((n : ℝ) * Real.sqrt (Wi i)) else 1
  have hQleFi : ∀ (π : Equiv.Perm (Fin n)) (i : Fin m),
      (permSumDist (u i) (subseqU w (u i) (J i))
        (subseqU a (u i) ((J i).image π))).Q ≤ Fi i ((J i).image π) := by
    intro π i
    have hIcard : ((J i).image π).card = u i := by
      rw [Finset.card_image_of_injective _ π.injective, hJcard i]
    exact hQleZ i ((J i).image π) hIcard
  have hQhalf' : ∀ (π : Equiv.Perm (Fin n)) (i : Fin m),
      (permSumDist (u i) (subseqU w (u i) (J i))
        (subseqU a (u i) ((J i).image π))).Q ≤ 1 / 2 := by
    intro π i
    have hIcard : ((J i).image π).card = u i := by
      rw [Finset.card_image_of_injective _ π.injective, hJcard i]
    exact hQhalf i ((J i).image π) hIcard
  have hFipos : ∀ (π : Equiv.Perm (Fin n)) (i : Fin m),
      0 < Fi i ((J i).image π) := by
    intro π i
    have hIcard : ((J i).image π).card = u i := by
      rw [Finset.card_image_of_injective _ π.injective, hJcard i]
    exact hZpos i ((J i).image π) hIcard
  have hq_le_agg : ∀ π : Equiv.Perm (Fin n),
      qPi π ≤ C0 * aggFun (Finset.univ : Finset (Fin m))
        (fun i => Fi i ((J i).image π)) := by
    intro π
    let Yd : Fin m → FinDist := fun i =>
      permSumDist (u i) (subseqU w (u i) (J i))
        (subseqU a (u i) ((J i).image π))
    have hagg := sumDist_Q_le_C0_aggFun (m := m) (by omega : 1 ≤ m) Yd
      (fun i => hQhalf' π i) (fun i => Fi i ((J i).image π))
      (fun i => hFipos π i) (fun i => hQleFi π i)
    simpa [qPi, Yd, C0] using hagg
  let p : Equiv.Perm (Fin n) → ℝ := fun _ => 1 / (Nat.factorial n : ℝ)
  have hp0 : ∀ π, 0 ≤ p π := by intro π; dsimp only [p]; positivity
  have hfacpos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hpsum : ∑ π : Equiv.Perm (Fin n), p π = 1 := by
    dsimp only [p]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
    field_simp [hfacpos.ne']
  let L : ℝ := A2 / (n : ℝ)
  have hLpos : 0 < L := by
    dsimp only [L]
    exact div_pos hA2pos hnR
  let Zenv : (Fin m → Finset (Fin n)) → Fin m → ℝ := fun I i => Fi i (I i)
  let img : Equiv.Perm (Fin n) → (Fin m → Finset (Fin n)) := fun π i => (J i).image π
  have hZenvpos : ∀ (π : Equiv.Perm (Fin n)) (i : Fin m), 0 < Zenv (img π) i := by
    intro π i
    exact hFipos π i
  have havg_eq : ∀ i : Fin m,
      (∑ π : Equiv.Perm (Fin n), p π * Zenv (img π) i) =
      (1 / (Nat.choose n (u i) : ℝ)) *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (u i), Fi i I := by
    intro i
    have hp_fact : (∑ π : Equiv.Perm (Fin n), p π * Zenv (img π) i) =
        (1 / (Nat.factorial n : ℝ)) *
          ∑ π : Equiv.Perm (Fin n), Zenv (img π) i := by
      dsimp only [p]
      rw [← Finset.mul_sum]
    rw [hp_fact]
    have hZeq : ∀ π : Equiv.Perm (Fin n),
        Zenv (img π) i = Fi i ((J i).image π) := fun π => rfl
    simp_rw [hZeq]
    exact avg_perm_image_eq_avg_subset (J i) (hJcard i) (Fi i)
  have havgZi_le : ∀ i : Fin m,
      (∑ π : Equiv.Perm (Fin n), p π * Zenv (img π) i) ≤
        A2 / ((n : ℝ) * Real.sqrt (Wi i)) := by
    intro i
    rw [havg_eq i]
    exact hFi_avg i
  have havgZi_pos : ∀ i : Fin m,
      0 < ∑ π : Equiv.Perm (Fin n), p π * Zenv (img π) i := by
    intro i
    rw [havg_eq i]
    have hsum_pos : 0 <
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (u i), Fi i I := by
      apply Finset.sum_pos
      · intro I hI
        have hIcard : I.card = u i := (Finset.mem_powersetCard.mp hI).2
        exact hZpos i I hIcard
      · have hu_le_n : u i ≤ n := by
          rw [← hJcard i]
          calc (J i).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := by simp
        have hchoose_pos_nat : 0 < Nat.choose n (u i) := Nat.choose_pos hu_le_n
        have hcard_pos : 0 < ((Finset.univ : Finset (Fin n)).powersetCard (u i)).card := by
          rw [Finset.card_powersetCard]
          simpa [Fintype.card_fin] using hchoose_pos_nat
        exact Finset.card_pos.mp hcard_pos
    have hchoose_pos : (0 : ℝ) < (Nat.choose n (u i) : ℝ) := by
      have hu_le_n : u i ≤ n := by
        rw [← hJcard i]
        calc (J i).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := by simp
      exact_mod_cast Nat.choose_pos hu_le_n
    exact mul_pos (by positivity) hsum_pos
  have hzi_le : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (∑ π : Equiv.Perm (Fin n), p π * Zenv (img π) i) ≤
        L / Real.sqrt (Wi i) := by
    intro i _
    have h1 := havgZi_le i
    have h2 : A2 / ((n : ℝ) * Real.sqrt (Wi i)) = L / Real.sqrt (Wi i) := by
      dsimp only [L]
      field_simp [hnR.ne', (Real.sqrt_pos.mpr (hWi_pos i)).ne']
    rw [h2] at h1
    exact h1
  have hmono := aggFun_mono (Finset.univ : Finset (Fin m))
    (fun i => ∑ π : Equiv.Perm (Fin n), p π * Zenv (img π) i)
    (fun i => L / Real.sqrt (Wi i)) Finset.univ_nonempty
    (fun i _ => havgZi_pos i) hzi_le
  have hzi_pos_high : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      0 < L / Real.sqrt (Wi i) := by
    intro i _
    have hsqrtpos : 0 < Real.sqrt (Wi i) := Real.sqrt_pos.mpr (hWi_pos i)
    positivity
  have hjensen := aggFun_jensen (S := (Finset.univ : Finset (Fin m)))
    Finset.univ_nonempty p hp0 hpsum (fun π i => Zenv (img π) i)
    (fun π i _ => hZenvpos π i)
  have hLHS_j : (∑ π : Equiv.Perm (Fin n),
      p π * aggFun (Finset.univ : Finset (Fin m)) (Zenv (img π))) =
      (1 / (Nat.factorial n : ℝ)) *
        ∑ π : Equiv.Perm (Fin n),
          aggFun (Finset.univ : Finset (Fin m)) (Zenv (img π)) := by
    dsimp only [p]
    rw [← Finset.mul_sum]
  have hjensen' : (1 / (Nat.factorial n : ℝ)) *
      ∑ π : Equiv.Perm (Fin n),
        aggFun (Finset.univ : Finset (Fin m)) (Zenv (img π)) ≤
      aggFun (Finset.univ : Finset (Fin m))
        (fun i => ∑ π : Equiv.Perm (Fin n), p π * Zenv (img π) i) := by
    rw [← hLHS_j]
    exact hjensen
  have haggEq := aggFun_const_div_sqrt_sum hmpos Wi hWi_pos L hLpos
  let fW : ℕ → ℝ := fun d =>
    (dyadicM w d : ℝ) * ((((2 ^ d : ℕ) : ℝ) ^ 3))
  have hsumWi : (∑ i : Fin m, Wi i) = ∑ d ∈ S, fW d := by
    have h1 : (∑ i : Fin m, Wi i) = ∑ i : Fin m, fW (eS i).val := by
      apply Finset.sum_congr rfl
      intro i _
      rfl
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
  have hsqrtM_pos : 0 < Real.sqrt (multisetM w) := Real.sqrt_pos.mpr hM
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
  calc permAtomProb w a x
      ≤ (1 / (Nat.factorial n : ℝ)) * ∑ π : Equiv.Perm (Fin n), qPi π := hcond'
    _ ≤ (1 / (Nat.factorial n : ℝ)) *
          ∑ π : Equiv.Perm (Fin n),
            (C0 * aggFun (Finset.univ : Finset (Fin m)) (Zenv (img π))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun π _ => hq_le_agg π)
    _ = C0 * ((1 / (Nat.factorial n : ℝ)) *
          ∑ π : Equiv.Perm (Fin n),
            aggFun (Finset.univ : Finset (Fin m)) (Zenv (img π))) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ C0 * aggFun (Finset.univ : Finset (Fin m))
          (fun i => ∑ π : Equiv.Perm (Fin n), p π * Zenv (img π) i) :=
        mul_le_mul_of_nonneg_left hjensen' (le_of_lt hC0pos)
    _ ≤ C0 * aggFun (Finset.univ : Finset (Fin m))
          (fun i => L / Real.sqrt (Wi i)) :=
        mul_le_mul_of_nonneg_left hmono (le_of_lt hC0pos)
    _ = C0 * (L / Real.sqrt (∑ i : Fin m, Wi i)) := by
        rw [haggEq]
    _ ≤ C0 * ((2 * L) / Real.sqrt (multisetM w)) :=
        mul_le_mul_of_nonneg_left hagg_bound (le_of_lt hC0pos)
    _ = (2 * C0 * A2) / ((n : ℝ) * Real.sqrt (multisetM w)) := by
        dsimp only [L]
        field_simp [hnR.ne', hsqrtM_pos.ne']
    _ = (2 * (2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2))) *
          (6400000000 / Real.sqrt (c_R / (500 * Real.pi ^ 2)) + 3)) /
          ((n : ℝ) * Real.sqrt (multisetM w)) := by
        dsimp only [A2, A1, C0]
        ring


lemma zlog_permAtomProb_affine_eq {n : ℕ} (a₀ d : ℝ) (hd : d ≠ 0)
    (w : Fin n → ℝ) (y : ℝ) :
    permAtomProb w (fun i : Fin n => a₀ + d * (i.val : ℝ)) y =
      permAtomProb w (fun i : Fin n => (i.val : ℝ))
        ((y - a₀ * ∑ i : Fin n, w i) / d) := by
  classical
  unfold permAtomProb
  have hsum_eq : ∀ π : Equiv.Perm (Fin n),
      permSum w (fun i : Fin n => a₀ + d * (i.val : ℝ)) π =
        a₀ * (∑ i : Fin n, w i) +
          d * permSum w (fun i : Fin n => (i.val : ℝ)) π := by
    intro π
    unfold permSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hcard :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        permSum w (fun i : Fin n => a₀ + d * (i.val : ℝ)) π = y).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        permSum w (fun i : Fin n => (i.val : ℝ)) π =
          (y - a₀ * ∑ i : Fin n, w i) / d).card := by
    apply congrArg Finset.card
    apply Finset.ext
    intro π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsum_eq π]
    constructor
    · intro h
      rw [eq_div_iff hd]
      linarith
    · intro h
      have h' : d * permSum w (fun i : Fin n => (i.val : ℝ)) π =
          y - a₀ * ∑ i : Fin n, w i := by
        have h2 := (eq_div_iff hd).mp h
        linarith
      linarith
  rw [hcard]

set_option maxHeartbeats 4000000 in
theorem theorem_target1_AP_zero_log_hpz12_pure3 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n →
        ∀ (a₀ d : ℝ), d ≠ 0 →
          ∀ (w : Fin n → ℝ), 0 < multisetM w →
            ∀ (x : ℝ),
              permAtomProb w (fun i : Fin n => a₀ + d * (i.val : ℝ)) x ≤
                C / ((n : ℝ) * Real.sqrt (multisetM w)) := by
  classical
  obtain ⟨c_R, hcR, hroos⟩ := roos_weak_rank1_zero_axiom
  obtain ⟨N0, hN140, hN160, _hN48, hNprop⟩ := zlog_exists_N0 c_R hcR
  obtain ⟨Cs, hCspos, hsparse⟩ := theorem_target1_sparse_AP_hpz
  let C0 : ℝ := 2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2))
  let Cdense : ℝ := 2 * C0 *
    (6400000000 / Real.sqrt (c_R / (500 * Real.pi ^ 2)) + 3)
  let Csmall : ℝ := (N0 : ℝ) ^ 3
  let C : ℝ := max Cs (max Csmall Cdense)
  have hCpos : 0 < C := lt_of_lt_of_le hCspos (le_max_left _ _)
  refine ⟨C, hCpos, ?_⟩
  intro n hn a₀ d hd w hM x
  rw [zlog_permAtomProb_affine_eq a₀ d hd w x]
  let a : Fin n → ℝ := fun i => (i.val : ℝ)
  let x' : ℝ := (x - a₀ * ∑ i : Fin n, w i) / d
  have hnpos : 0 < n := by omega
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hsqrtM_pos : 0 < Real.sqrt (multisetM w) := Real.sqrt_pos.mpr hM
  have hden_pos : 0 < (n : ℝ) * Real.sqrt (multisetM w) :=
    mul_pos hnRpos hsqrtM_pos
  by_cases hnN : n < N0
  · have hQ : permAtomProb w a x' ≤ 1 := permAtomProb_le_one w a x'
    have hMle : multisetM w ≤ (n : ℝ) ^ 3 := multisetM_le_cube w
    have hsqrt_le : Real.sqrt (multisetM w) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by
      have h0 := Real.sqrt_le_sqrt hMle
      have hsqrt_n3 : Real.sqrt ((n : ℝ) ^ 3) = (n : ℝ) * Real.sqrt (n : ℝ) := by
        have hpoweq : (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * (n : ℝ) := by ring
        rw [hpoweq, Real.sqrt_mul (sq_nonneg (n : ℝ)),
          Real.sqrt_sq (le_of_lt hnRpos)]
      rwa [hsqrt_n3] at h0
    have hden_le : (n : ℝ) * Real.sqrt (multisetM w) ≤
        (n : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hnRpos)
    have hnN_le : (n : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast (le_of_lt hnN)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have h0 := Real.sqrt_le_sqrt hn_le_sq
      rwa [Real.sqrt_sq (le_of_lt hnRpos)] at h0
    have hden_le_N3 : (n : ℝ) * Real.sqrt (multisetM w) ≤ (N0 : ℝ) ^ 3 := by
      calc (n : ℝ) * Real.sqrt (multisetM w)
          ≤ (n : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) := hden_le
        _ = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by ring
        _ ≤ (N0 : ℝ) ^ 2 * (N0 : ℝ) := by
            have hsq_le : (n : ℝ) ^ 2 ≤ (N0 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (le_of_lt hnRpos) hnN_le 2
            have hnN_nonneg : (0 : ℝ) ≤ (N0 : ℝ) := by positivity
            exact mul_le_mul hsq_le (le_trans hsqrt_le_n hnN_le)
              (Real.sqrt_nonneg _) (by positivity)
        _ = (N0 : ℝ) ^ 3 := by ring
    have hCsmall_le : Csmall ≤ C := by
      dsimp only [Csmall, C]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hbound : 1 ≤ C / ((n : ℝ) * Real.sqrt (multisetM w)) := by
      have hN3_div : 1 ≤ (N0 : ℝ) ^ 3 /
          ((n : ℝ) * Real.sqrt (multisetM w)) := by
        rw [le_div_iff₀ hden_pos]
        rw [one_mul]
        exact hden_le_N3
      have hmono : (N0 : ℝ) ^ 3 / ((n : ℝ) * Real.sqrt (multisetM w)) ≤
          C / ((n : ℝ) * Real.sqrt (multisetM w)) :=
        div_le_div_of_nonneg_right hCsmall_le hden_pos.le
      exact le_trans hN3_div hmono
    exact le_trans hQ hbound
  · have hNge : N0 ≤ n := le_of_not_gt hnN
    have hn140 : 140000 ≤ n := le_trans hN140 hNge
    have hnBig : 1600000000 ≤ n := le_trans hN160 hNge
    have hmaxlt : maxMult w < n := maxMult_lt_of_multisetM_pos w hM
    have hsubcast : ((n - maxMult w : ℕ) : ℝ) =
        (n : ℝ) - (maxMult w : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hmaxlt)]
    by_cases hsp : ((n - maxMult w : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ)
    · have hk1 : 1 ≤ n - maxMult w := by omega
      have h := hsparse n hn (0 : ℝ) 1 one_ne_zero w hk1 hsp x'
      have h' : permAtomProb w a x' ≤
          Cs / ((n : ℝ) * Real.sqrt (multisetM w)) := by
        simpa [a] using h
      have hCs_le : Cs ≤ C := by
        dsimp only [C]
        exact le_max_left _ _
      exact le_trans h' (div_le_div_of_nonneg_right hCs_le hden_pos.le)
    · have hk : Real.sqrt (n : ℝ) < (n : ℝ) - (maxMult w : ℝ) := by
        simpa [hsubcast] using lt_of_not_ge hsp
      have hTailU : ∀ u : ℕ, (n : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (u : ℝ) →
          10 * Real.log (n : ℝ) + Real.log 2 ≤
            c_R * (u : ℝ) / (500 * Real.pi ^ 2) - 1 :=
        fun u hu => (hNprop n hNge u hu).2
      have hGoodFailU : ∀ u : ℕ, (n : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (u : ℝ) →
          2520 * (n : ℝ) * Real.exp (-(u : ℝ) / 7000) ≤ 1 / (n : ℝ) ^ 10 :=
        fun u hu => (hNprop n hNge u hu).1
      have hdense := zlog_dense_zero_log hn140 hnBig c_R hcR hroos
        hTailU hGoodFailU w hM hk x'
      have hCdense_le : Cdense ≤ C := by
        dsimp only [C]
        exact le_trans (le_max_right Csmall Cdense) (le_max_right Cs _)
      exact le_trans hdense (div_le_div_of_nonneg_right hCdense_le hden_pos.le)

end

end PermAnticoncentration
