module

public import PermAnticoncentration.Defs
public import PaperLib.Combinatorics.Additive.Bohr
public import PaperLib.Combinatorics.Additive.GeneralizedProgression.Basic
public import PaperLib.Combinatorics.Additive.GeneralizedProgression.BohrProgression
public import PaperLib.Combinatorics.Additive.GeneralizedProgression.Freiman
public import PaperLib.Combinatorics.Additive.GeneralizedProgression.ProperEmbedding
public import PaperLib.Combinatorics.Additive.GeneralizedProgression.RuzsaModel
public import PaperLib.Probability.ArakInequality.GapGeometry
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.Algebra.Order.BigOperators.Factorial
public import TauCeti.Analysis.Convex.Body
public import TauCeti.Analysis.Convex.Gauge.Basic
public import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
public import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
public import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

@[expose] public section

open Finset
open scoped BigOperators
open scoped Classical
open scoped Pointwise

set_option maxHeartbeats 4000000

namespace PermAnticoncentration

noncomputable section

open AddCommGroup (CenteredProgression GeneralizedProgression freimanSpectrumBound
  freimanCoverBound freimanDimBound freimanCenteredVolBound)

/-! ## Step 0: Bridge Between `Finset.iterSum`, `CenteredProgression`, and `ProperSymGAP` -/

/-- Bridges `Finset.iterSum` to any recursively defined iterated sumset `f` using `biUnion`/`image`
(such as `iterSumset` in `DNPTV_Inverse.lean`). -/
theorem iterSum_eq_rec {G : Type*} [AddCommGroup G] [DecidableEq G]
    (f : ℕ → Finset G → Finset G)
    (h0 : ∀ X, f 0 X = {0})
    (hs : ∀ k X, f (k + 1) X = (f k X).biUnion fun s => X.image fun x => s + x)
    (k : ℕ) (X : Finset G) :
    Finset.iterSum k X = f k X := by
  induction k with
  | zero => rw [Finset.iterSum_zero, h0]
  | succ k ih =>
    rw [Finset.iterSum_succ, ih, hs]
    ext y
    simp only [Finset.mem_add, Finset.mem_biUnion, Finset.mem_image]

/-- `Finset.iterSum k A` equals the pointwise `ℕ`-scalar multiple `k • A`. -/
lemma iterSum_eq_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G]
    (k : ℕ) (A : Finset G) :
    Finset.iterSum k A = k • A := by
  induction k with
  | zero =>
    rw [Finset.iterSum_zero, zero_nsmul]
    ext x
    simp [Finset.mem_singleton, Finset.mem_zero]
  | succ k ih =>
    rw [Finset.iterSum_succ, ih, succ_nsmul]

/-- The `k`-fold iterated sumset of a centered progression equals its `k`-dilate. -/
lemma iterSum_toFinset_eq_dilate {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P : CenteredProgression G) (k : ℕ) :
    Finset.iterSum k P.toFinset = (P.dilate k).toFinset := by
  induction k with
  | zero =>
    rw [Finset.iterSum_zero, CenteredProgression.toFinset_eq_image,
      CenteredProgression.box_dilate_zero, Finset.image_singleton]
    congr 1
    exact (CenteredProgression.eval_zero (P.dilate 0)).symm
  | succ k ih =>
    rw [Finset.iterSum_succ, ih]
    have h1 : P.toFinset = (P.dilate 1).toFinset := by
      rw [CenteredProgression.dilate_one]
    rw [h1, CenteredProgression.dilate_toFinset_add_dilate_toFinset]

/-- Converts a proper `CenteredProgression ℝ` into a `ProperSymGAP Q.dim` with identical
underlying `Finset ℝ`. -/
def toProperSymGAP (Q : CenteredProgression ℝ) (hQ : Q.IsProper) :
    ProperSymGAP Q.dim where
  gen := Q.step
  lim := Q.length
  toFinset := Q.toFinset
  mem_iff y := by
    rw [CenteredProgression.mem_toFinset]
    constructor
    · rintro ⟨m, hm, rfl⟩
      refine ⟨m, hm, ?_⟩
      rw [CenteredProgression.eval_def]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [zsmul_eq_mul]
    · rintro ⟨m, hm, rfl⟩
      refine ⟨m, hm, ?_⟩
      rw [CenteredProgression.eval_def]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [zsmul_eq_mul]
  card_eq := by
    rw [hQ.card_toFinset_eq_volume, CenteredProgression.volume_def]

lemma toProperSymGAP_toFinset (Q : CenteredProgression ℝ) (hQ : Q.IsProper) :
    (toProperSymGAP Q hQ).toFinset = Q.toFinset := rfl

private lemma iterSum_mono_base {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hAB : A ⊆ B) :
    ∀ k : ℕ, Finset.iterSum k A ⊆ Finset.iterSum k B
  | 0 => by simp
  | k + 1 => by
    rw [Finset.iterSum_succ, Finset.iterSum_succ]
    exact Finset.add_subset_add (iterSum_mono_base hAB k) hAB

private lemma iterSum_shift_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {x₀ : G} (hAB : ∀ a ∈ A, x₀ + a ∈ B) :
    ∀ k : ℕ, ∀ a ∈ Finset.iterSum k A, k • x₀ + a ∈ Finset.iterSum k B
  | 0, a, ha => by
    simp only [Finset.iterSum_zero, Finset.mem_singleton] at ha
    subst ha
    simp
  | k + 1, a, ha => by
    rw [Finset.iterSum_succ, Finset.mem_add] at ha
    obtain ⟨u, hu, v, hv, rfl⟩ := ha
    rw [Finset.iterSum_succ, succ_nsmul]
    have heq : (k • x₀ + x₀) + (u + v) = (k • x₀ + u) + (x₀ + v) := by abel
    rw [heq]
    exact Finset.mem_add.mpr ⟨k • x₀ + u, iterSum_shift_subset hAB k u hu, x₀ + v, hAB v hv, rfl⟩

private lemma iterSum_exists_shift_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {x₀ : G} (hAB : ∀ a ∈ A, ∃ b ∈ B, a = x₀ + b) :
    ∀ k : ℕ, ∀ a ∈ Finset.iterSum k A, ∃ b ∈ Finset.iterSum k B, a = k • x₀ + b
  | 0, a, ha => by
    simp only [Finset.iterSum_zero, Finset.mem_singleton] at ha
    subst ha
    exact ⟨0, by simp, by simp⟩
  | k + 1, a, ha => by
    rw [Finset.iterSum_succ, Finset.mem_add] at ha
    obtain ⟨u, hu, v, hv, rfl⟩ := ha
    obtain ⟨b₁, hb₁, rfl⟩ := iterSum_exists_shift_add hAB k u hu
    obtain ⟨b₂, hb₂, rfl⟩ := hAB v hv
    refine ⟨b₁ + b₂, by rw [Finset.iterSum_succ]; exact Finset.mem_add.mpr ⟨b₁, hb₁, b₂, hb₂, rfl⟩, ?_⟩
    rw [succ_nsmul]
    abel

private lemma cp_dilate_dilate {G : Type*} (P : CenteredProgression G) (a b : ℕ) :
    (P.dilate a).dilate b = P.dilate (b * a) := by
  cases P
  simp [CenteredProgression.dilate, mul_assoc]

private lemma cp_dilate_volume_le {G : Type*} (P : CenteredProgression G) {s : ℕ} (hs : 1 ≤ s) :
    (P.dilate s).volume ≤ s ^ P.dim * P.volume := by
  rw [CenteredProgression.volume_def, CenteredProgression.volume_def]
  have hpow : s ^ P.dim = ∏ _j : Fin P.dim, s := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun j _ => ?_
  change 2 * (s * P.length j) + 1 ≤ s * (2 * P.length j + 1)
  nlinarith

/-! ## Step 1: Two-Sided Single-Step Dimension Drop -/

/-- Quantitative single-step dilation bound `(d - 1)^2 * ((d - 1)!)^2 + 1`. -/
def singleStepDilationBound (d : ℕ) : ℕ :=
  (d - 1) ^ 2 * (d - 1).factorial ^ 2 + 1

lemma singleStepDilationBound_def (d : ℕ) :
    singleStepDilationBound d = (d - 1) ^ 2 * (d - 1).factorial ^ 2 + 1 := rfl

lemma one_le_singleStepDilationBound (d : ℕ) : 1 ≤ singleStepDilationBound d := by
  rw [singleStepDilationBound_def]
  omega

lemma singleStepDilationBound_mono : Monotone singleStepDilationBound := by
  intro a b hab
  rw [singleStepDilationBound_def, singleStepDilationBound_def]
  have hsub : a - 1 ≤ b - 1 := Nat.sub_le_sub_right hab 1
  have hfac : (a - 1).factorial ≤ (b - 1).factorial := Nat.factorial_le hsub
  have hsq1 : (a - 1) ^ 2 ≤ (b - 1) ^ 2 := Nat.pow_le_pow_left hsub 2
  have hsq2 : (a - 1).factorial ^ 2 ≤ (b - 1).factorial ^ 2 := Nat.pow_le_pow_left hfac 2
  exact Nat.add_le_add_right (Nat.mul_le_mul hsq1 hsq2) 1

section SingleStepDrop

open Module Submodule
open scoped RealInnerProductSpace

private lemma cp_zsmul_eq_zero {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {n : ℤ} (hn : n ≠ 0) {g : G} (hg : n • g = 0) : g = 0 := by
  have hnat : n.natAbs • g = 0 := by
    rcases Int.natAbs_eq n with h | h
    · rwa [← natCast_zsmul, ← h]
    · rwa [h, neg_smul, natCast_zsmul, neg_eq_zero] at hg
  exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (Int.natAbs_ne_zero.mpr hn)
    (AddCommute.all g 0) (by simpa using hnat)

private lemma cp_isProper_of_dim_zero {G : Type*} [AddCommGroup G]
    {Q : CenteredProgression G} (_hdim : Q.dim = 0) : Q.IsProper := by
  rw [CenteredProgression.isProper_def]
  intro ℓ₁ _ ℓ₂ _ _
  ext j
  exact absurd j.isLt (by omega)

private lemma cp_drop_length_zero_twoSided {G : Type*} [AddCommGroup G]
    (Q : CenteredProgression G) (hpos : 0 < Q.dim) (j₀ : Fin Q.dim) (hj₀ : Q.length j₀ = 0) :
    ∃ Q' : CenteredProgression G,
      Q.toFinset ⊆ Q'.toFinset ∧ Q'.toFinset ⊆ Q.toFinset ∧ Q'.dim < Q.dim := by
  cases Q with
  | mk dim step length =>
    dsimp only at hpos hj₀
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    let Q' : CenteredProgression G :=
      ⟨n, fun i => step (j₀.succAbove i), fun i => length (j₀.succAbove i)⟩
    refine ⟨Q', fun x hx => ?_, fun x hx => ?_, Nat.lt_succ_self n⟩
    · obtain ⟨ℓ, hℓ, rfl⟩ := CenteredProgression.mem_toFinset.mp hx
      have hev : Q'.eval (fun i => ℓ (j₀.succAbove i)) =
          (⟨n.succ, step, length⟩ : CenteredProgression G).eval ℓ := by
        rw [CenteredProgression.eval_def, CenteredProgression.eval_def,
          Fin.sum_univ_succAbove _ j₀]
        simp [Q', abs_nonpos_iff.mp ((hℓ j₀).trans (by simp [hj₀]))]
      exact hev ▸ CenteredProgression.eval_mem_toFinset (P := Q') fun i => hℓ (j₀.succAbove i)
    · obtain ⟨ℓ', hℓ', rfl⟩ := CenteredProgression.mem_toFinset.mp hx
      let ℓ : Fin n.succ → ℤ := Fin.insertNth j₀ 0 ℓ'
      have hℓ_bd : ∀ j : Fin n.succ, |ℓ j| ≤ (length j : ℤ) := fun j => by
        rcases eq_or_ne j j₀ with rfl | hne
        · simp [ℓ]
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
          simpa [ℓ] using hℓ' i
      have hev : (⟨n.succ, step, length⟩ : CenteredProgression G).eval ℓ = Q'.eval ℓ' := by
        rw [CenteredProgression.eval_def, CenteredProgression.eval_def,
          Fin.sum_univ_succAbove _ j₀]
        simp [ℓ, Q']
      exact hev ▸ CenteredProgression.eval_mem_toFinset
        (P := (⟨n.succ, step, length⟩ : CenteredProgression G)) hℓ_bd

private lemma cp_drop_dim_one_twoSided {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (Q : CenteredProgression G) (hdim : Q.dim = 1) (hnot : ¬ Q.IsProper) :
    ∃ Q' : CenteredProgression G,
      Q.toFinset ⊆ Q'.toFinset ∧ Q'.toFinset ⊆ Q.toFinset ∧ Q'.dim = 0 := by
  cases Q with
  | mk dim step length =>
    dsimp only at hdim
    subst hdim
    let Q₁ : CenteredProgression G := ⟨1, step, length⟩
    rw [CenteredProgression.isProper_def] at hnot
    obtain ⟨ℓ₁, _, ℓ₂, _, heval, hne⟩ :
        ∃ ℓ₁ ∈ Q₁.box, ∃ ℓ₂ ∈ Q₁.box, Q₁.eval ℓ₁ = Q₁.eval ℓ₂ ∧ ℓ₁ ≠ ℓ₂ := by
      by_contra h
      push Not at h
      exact hnot fun ℓ₁ h₁ ℓ₂ h₂ heq => h ℓ₁ h₁ ℓ₂ h₂ heq
    have hstep0 : step 0 = 0 := cp_zsmul_eq_zero
      (fun h0 => hne <| funext fun j => by rw [Fin.eq_zero j]; omega : ℓ₁ 0 - ℓ₂ 0 ≠ 0)
      (by
        rw [CenteredProgression.eval_def, CenteredProgression.eval_def,
          Fin.sum_univ_one, Fin.sum_univ_one] at heval
        rw [sub_smul, heval, sub_self])
    let Q' : CenteredProgression G := ⟨0, finZeroElim, finZeroElim⟩
    refine ⟨Q', fun x hx => ?_, fun x hx => ?_, rfl⟩
    · obtain ⟨ℓ, _, rfl⟩ := CenteredProgression.mem_toFinset.mp hx
      rw [show Q₁.eval ℓ = 0 by simp [Q₁, CenteredProgression.eval_def, hstep0]]
      exact CenteredProgression.zero_mem_toFinset Q'
    · obtain ⟨ℓ', _, rfl⟩ := CenteredProgression.mem_toFinset.mp hx
      rw [show Q'.eval ℓ' = 0 by simp [Q', CenteredProgression.eval_def]]
      exact CenteredProgression.zero_mem_toFinset Q₁

private lemma cp_exists_primitive_relation {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (m : ℕ) (step : Fin (m + 1) → G) (length : Fin (m + 1) → ℕ)
    (hnot : ¬ (⟨m + 1, step, length⟩ : CenteredProgression G).IsProper) :
    ∃ b' : Fin (m + 1) → ℤ, b' ≠ 0 ∧ Finset.univ.gcd (fun j => (b' j).natAbs) = 1 ∧
      (∀ j, |b' j| ≤ 2 * (length j : ℤ)) ∧ ∑ j : Fin (m + 1), b' j • step j = 0 := by
  let Q : CenteredProgression G := ⟨m + 1, step, length⟩
  rw [CenteredProgression.isProper_def] at hnot
  obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, heval, hne⟩ :
      ∃ ℓ₁ ∈ Q.box, ∃ ℓ₂ ∈ Q.box, Q.eval ℓ₁ = Q.eval ℓ₂ ∧ ℓ₁ ≠ ℓ₂ := by
    by_contra h
    push Not at h
    exact hnot fun ℓ₁ h₁ ℓ₂ h₂ heq => h ℓ₁ h₁ ℓ₂ h₂ heq
  rw [CenteredProgression.mem_box] at hℓ₁ hℓ₂
  let b : Fin (m + 1) → ℤ := fun j => ℓ₁ j - ℓ₂ j
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (m + 1), b j₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne (funext fun j => by have hj := h0 j; dsimp only [b] at hj; omega)
  let g := Finset.univ.gcd fun j => (b j).natAbs
  have hg_ne : g ≠ 0 :=
    Finset.gcd_ne_zero_iff.mpr ⟨j₀, Finset.mem_univ j₀, Int.natAbs_ne_zero.mpr hj₀⟩
  have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_ne
  let b' : Fin (m + 1) → ℤ := fun j => b j / (g : ℤ)
  have hb_eq : ∀ j, b j = (g : ℤ) * b' j := fun j =>
    (Int.mul_ediv_cancel' (show (g : ℤ) ∣ b j from
      Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ j)))).symm
  have hb'_natAbs : ∀ j, (b' j).natAbs = (b j).natAbs / g := fun j => by
    have hmul : (b j).natAbs = g * (b' j).natAbs := by
      have := congr_arg Int.natAbs (hb_eq j)
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    rw [hmul, Nat.mul_div_right _ hg_pos]
  have hb'_prim : Finset.univ.gcd (fun j => (b' j).natAbs) = 1 := by
    rw [Finset.gcd_congr rfl fun j _ => hb'_natAbs j]
    exact Finset.gcd_div_eq_one (Finset.mem_univ j₀) (Int.natAbs_ne_zero.mpr hj₀)
  have hb'_ne : b' ≠ 0 := fun h0 => absurd hb'_prim
    (by rw [Finset.gcd_eq_zero_iff.mpr fun j _ => by simp [h0]]; exact zero_ne_one)
  have hb'_bd : ∀ j, |b' j| ≤ 2 * (length j : ℤ) := fun j => by
    have h1 := abs_le.mp (show |ℓ₁ j| ≤ (length j : ℤ) from hℓ₁ j)
    have h2 := abs_le.mp (show |ℓ₂ j| ≤ (length j : ℤ) from hℓ₂ j)
    have hbj : |b j| ≤ 2 * (length j : ℤ) := by dsimp only [b]; rw [abs_le]; omega
    have hmul : |b j| = (g : ℤ) * |b' j| := by
      rw [hb_eq j, abs_mul, abs_of_nonneg (Nat.cast_nonneg g)]
    nlinarith [abs_nonneg (b' j), Int.ofNat_le.mpr hg_pos]
  have hb_sum : ∑ j : Fin (m + 1), b j • step j = 0 := by
    rw [CenteredProgression.eval_def, CenteredProgression.eval_def] at heval
    simp only [b, sub_smul, Finset.sum_sub_distrib]
    change ∑ j : Fin (m + 1), ℓ₁ j • step j = ∑ j : Fin (m + 1), ℓ₂ j • step j at heval
    rw [heval, sub_self]
  exact ⟨b', hb'_ne, hb'_prim, hb'_bd, cp_zsmul_eq_zero (Int.natCast_ne_zero.mpr hg_ne) (by
    rw [Finset.smul_sum]
    exact (Finset.sum_congr rfl fun j _ => by rw [smul_smul, ← hb_eq j]).trans hb_sum)⟩

private lemma cp_exists_basis_complement {m : ℕ} (b' : Fin (m + 1) → ℤ)
    (hb'_ne : b' ≠ 0) (hb'_prim : Finset.univ.gcd (fun j => (b' j).natAbs) = 1) :
    ∃ bZ : Basis (Fin (m + 1)) ℤ (Fin (m + 1) → ℤ), bZ 0 = b' := by
  let Z := Fin (m + 1) → ℤ
  let S : Submodule ℤ Z := Submodule.span ℤ {b'}
  have : Module.IsTorsionFree ℤ (Z ⧸ S) :=
    Module.IsTorsionFree.of_smul_eq_zero fun n q hnq => by
      by_cases hn0 : n = 0
      · exact Or.inl hn0
      refine Or.inr ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_span_singleton] at hnq
      obtain ⟨k, hk⟩ := hnq
      have hkj : ∀ j, k * b' j = n * x j := fun j => congr_fun hk j
      have hdvd_nat : n.natAbs ∣ k.natAbs := by
        have hdvd_each : ∀ j : Fin (m + 1), n.natAbs ∣ k.natAbs * (b' j).natAbs := fun j =>
          ⟨(x j).natAbs, by rw [← Int.natAbs_mul, ← Int.natAbs_mul, hkj j]⟩
        have hgcd := Finset.dvd_gcd (s := Finset.univ) fun j _ => hdvd_each j
        rwa [Finset.gcd_mul_left, normalize_eq, hb'_prim, mul_one] at hgcd
      obtain ⟨q', hq'⟩ := Int.natAbs_dvd_natAbs.mp hdvd_nat
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
      refine ⟨q', funext fun j => mul_left_cancel₀ hn0 ?_⟩
      have hm : n * (q' • b') j = (n * q') * b' j := by change n * (q' * b' j) = _; ring
      rw [hm, ← hq', hkj j]
  have : Module.Finite ℤ (Z ⧸ S) := Module.Finite.quotient ℤ S
  obtain ⟨r, bQ⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Z ⧸ S)
  choose w hw using fun i : Fin r => Submodule.Quotient.mk_surjective S (bQ i)
  let ψ : (ℤ × (Fin r → ℤ)) →ₗ[ℤ] Z :=
    { toFun := fun p => p.1 • b' + ∑ i : Fin r, p.2 i • w i
      map_add' := fun _ _ => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun _ _ => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          smul_add, Finset.smul_sum, smul_smul] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c₀, c⟩ hc
    have hq0 : S.mkQ (ψ (c₀, c)) = 0 := by rw [hc, map_zero]
    have hb'0 : S.mkQ b' = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span (Set.mem_singleton b'))
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_zsmul, map_sum,
      hb'0, smul_zero, zero_add] at hq0
    have hq1 : ∑ i : Fin r, c i • bQ i = 0 := by
      rw [← hq0]
      refine Finset.sum_congr rfl fun i _ => ?_
      change c i • bQ i = c i • (Submodule.Quotient.mk (w i) : Z ⧸ S)
      rw [hw i]
    have hc_zero := Fintype.linearIndependent_iff.mp bQ.linearIndependent c hq1
    have hc0 : c₀ = 0 := by
      by_contra hne
      have hc' : c₀ • b' + ∑ i, c i • w i = 0 := hc
      exact hb'_ne (cp_zsmul_eq_zero hne (by simpa [hc_zero] using hc'))
    ext <;> simp [hc0, hc_zero]
  have hψ_surj : Function.Surjective ψ := fun x => by
    let c : Fin r → ℤ := fun i => bQ.repr (S.mkQ x) i
    have hsub : x - ∑ i : Fin r, c i • w i ∈ S := by
      have hsum_eq : ∑ i : Fin r, S.mkQ (c i • w i) = ∑ i : Fin r, c i • bQ i :=
        Finset.sum_congr rfl fun i _ => by
          rw [map_zsmul]
          change c i • (Submodule.Quotient.mk (w i) : Z ⧸ S) = _
          rw [hw i]
      rw [← Submodule.Quotient.mk_eq_zero]
      change S.mkQ (x - ∑ i : Fin r, c i • w i) = 0
      rw [map_sub, map_sum, hsum_eq,
        show (∑ i : Fin r, c i • bQ i) = S.mkQ x from bQ.sum_repr (S.mkQ x), sub_self]
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hsub
    exact ⟨(c₀, c), by change c₀ • b' + ∑ i, c i • w i = x; rw [hc₀, sub_add_cancel]⟩
  let eFin : (Fin (r + 1) → ℤ) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ)) :=
    { toFun := fun f => (f 0, fun i => f i.succ)
      invFun := fun p => Fin.cases p.1 p.2
      left_inv := fun f => funext fun j => by induction j using Fin.cases <;> simp
      right_inv := fun _ => by ext <;> simp
      map_add' := fun _ _ => by ext <;> simp
      map_smul' := fun _ _ => by ext <;> simp }
  let eAll := eFin.trans (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)
  have hrank : r + 1 = m + 1 :=
    ((Module.finrank_fin_fun ℤ).symm.trans eAll.finrank_eq).trans (Module.finrank_fin_fun ℤ)
  let eFinEq : Fin (r + 1) ≃ Fin (m + 1) := finCongr (congrArg Nat.succ (Nat.succ.inj hrank))
  let eCast := LinearEquiv.funCongrLeft ℤ ℤ eFinEq
  refine ⟨(Pi.basisFun ℤ (Fin (m + 1))).map (eCast.trans eAll), ?_⟩
  let x₀ : Fin (m + 1) → ℤ := Pi.single (0 : Fin (m + 1)) 1
  rw [Basis.map_apply, Pi.basisFun_apply]
  change ψ (eFin (eCast x₀)) = b'
  have h0 : (eCast x₀) (0 : Fin (r + 1)) = 1 := by
    change x₀ (eFinEq (0 : Fin (r + 1))) = 1
    rw [show eFinEq (0 : Fin (r + 1)) = (0 : Fin (m + 1)) from Fin.ext rfl]
    simp [x₀]
  have hs : ∀ i : Fin r, (eCast x₀) i.succ = 0 := fun i => by
    change x₀ (eFinEq i.succ) = 0
    exact Pi.single_eq_of_ne
      (fun h => by have hv := congr_arg Fin.val h; simp [eFinEq] at hv) _
  simp [ψ, eFin, h0, hs]

private noncomputable def cpToEuclid (d : ℕ) : (Fin d → ℤ) →+ EuclideanSpace ℝ (Fin d) where
  toFun z := WithLp.toLp 2 (fun k => (z k : ℝ))
  map_zero' := by ext k; simp
  map_add' _ _ := by ext k; simp

private lemma cpToEuclid_sum {d : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (z : ι → (Fin d → ℤ)) :
    cpToEuclid d (∑ i ∈ s, c i • z i) = ∑ i ∈ s, (c i : ℝ) • cpToEuclid d (z i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by ext k; simp [cpToEuclid, zsmul_eq_mul]

private lemma cp_abs_det_toEuclid_basis {d : ℕ} (bZ : Basis (Fin d) ℤ (Fin d → ℤ)) :
    |(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det (fun k => cpToEuclid d (bZ k))| = 1 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let eZ := Pi.basisFun ℤ (Fin d)
  have hmat : e.toBasis.toMatrix (fun k => cpToEuclid d (bZ k)) =
      (eZ.toMatrix bZ).map (fun x : ℤ => (x : ℝ)) := by
    ext r k
    simp only [Basis.toMatrix_apply, Matrix.map_apply, e, eZ,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      Pi.basisFun_repr]
    rfl
  rw [Basis.det_apply, hmat, ← Int.cast_det]
  rcases Int.isUnit_iff.mp (eZ.isUnit_det bZ) with h | h <;> · rw [Basis.det_apply] at h; simp [h]

private lemma cp_isCompact_boxSet (d : ℕ) (bound : Fin d → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ j, |x j| ≤ bound j} := by
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ j, |x j| ≤ bound j} =
      (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹' Set.Icc (-bound) bound := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
    exact ⟨fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩, fun h j => ⟨h.1 j, h.2 j⟩⟩
  rw [hpre, (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage, ← Set.pi_univ_Icc]
  exact isCompact_univ_pi fun _ => isCompact_Icc

private noncomputable def cpBoxBody (d : ℕ) (length : Fin d → ℕ) :
    ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := {x : EuclideanSpace ℝ (Fin d) | ∀ j, |x j| ≤ (length j : ℝ)}
  convex' := fun x hx y hy a b ha hb hab j =>
    ((abs_add_le (a * x j) (b * y j)).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])).trans
      ((add_le_add (mul_le_mul_of_nonneg_left (hx j) ha)
        (mul_le_mul_of_nonneg_left (hy j) hb)).trans_eq (by rw [← add_mul, hab, one_mul]))
  isCompact' := cp_isCompact_boxSet d (fun j => (length j : ℝ))
  nonempty' := ⟨0, fun _ => by simp⟩

private lemma cp_zero_mem_interior_boxBody {d : ℕ} {length : Fin d → ℕ}
    (hlen : ∀ j, 1 ≤ length j) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (cpBoxBody d length : Set (EuclideanSpace ℝ (Fin d))) :=
  mem_interior.mpr ⟨(PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹'
      Set.pi Set.univ fun j => Set.Ioo (-(length j : ℝ)) (length j : ℝ),
    fun _ hx j => abs_le.mpr ⟨(hx j (Set.mem_univ j)).1.le, (hx j (Set.mem_univ j)).2.le⟩,
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage
      (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).continuous,
    fun j _ => ⟨neg_lt_zero.mpr (Nat.cast_pos.mpr (hlen j)), Nat.cast_pos.mpr (hlen j)⟩⟩

private lemma cp_basis_det_replace_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (U : Basis ι ℝ W) (i : ι) (y : W) (c : ι → ℤ) (hy : y = ∑ j : ι, (c j : ℝ) • U j) :
    U.det (fun j => if j = i then y else U j) = (c i : ℝ) := by
  let b : ι → W := fun j => if j = i then y else U j
  have hmat : U.toMatrix b =
      (1 : Matrix ι ι ℝ).updateCol i (fun r => ∑ j, (c j : ℝ) • (1 : Matrix ι ι ℝ) r j) := by
    ext r k
    rw [Basis.toMatrix_apply]
    by_cases hki : k = i
    · subst hki
      rw [Matrix.updateCol_self]
      simp only [b, ↓reduceIte]
      change U.repr y r = _
      rw [hy, map_sum, sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Basis.repr_self, smul_apply, smul_eq_mul, Finsupp.single_apply,
        Matrix.one_apply]
      by_cases hrj : r = j <;> simp [hrj]
    · rw [Matrix.updateCol_ne hki, show b k = U k from by simp [b, hki], Basis.repr_self]
      by_cases hrk : r = k <;> simp [Finsupp.single_eq_of_ne, Matrix.one_apply, *]
  rw [Basis.det_apply, hmat, Matrix.det_updateCol_sum, Matrix.det_one, smul_eq_mul, mul_one]

private lemma cp_minkowski_coord_bound {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (K : ConvexBody W) (hK0 : (0 : W) ∈ interior (K : Set W)) (hKs : ∀ x ∈ K, -x ∈ K)
    (u : Basis (Fin (Module.finrank ℝ W)) ℤ Λ)
    (hu : ∀ i : Fin (Module.finrank ℝ W), (u i : W) ∈
      (max 1 ((((i : ℕ) : ℝ) + 1) / 2) * ZLattice.successiveMin Λ K i) • (K : Set W))
    {y : W} (hyK : y ∈ (K : Set W)) (hyΛ : y ∈ Λ) (i : Fin (Module.finrank ℝ W)) :
    |(u.repr ⟨y, hyΛ⟩ i : ℝ)| ≤
      ((Module.finrank ℝ W).factorial : ℝ) ^ 2 / ZLattice.successiveMin Λ K i := by
  let d := Module.finrank ℝ W
  let lam := ZLattice.successiveMin Λ K
  let μ : MeasureTheory.Measure W := MeasureTheory.volume
  have hlam_pos : ∀ j, 0 < lam j := ZLattice.successiveMin_pos Λ hK0
  let c : Fin d → ℤ := fun j => u.repr ⟨y, hyΛ⟩ j
  change |(c i : ℝ)| ≤ _
  rcases eq_or_ne (c i) 0 with hci0 | hci_ne
  · rw [hci0, Int.cast_zero, abs_zero]
    exact div_nonneg (sq_nonneg _) (hlam_pos i).le
  · let U : Basis (Fin d) ℝ W := u.ofZLatticeBasis ℝ Λ
    have hU_coe : ∀ j, U j = (u j : W) := fun j => u.ofZLatticeBasis_apply ℝ Λ j
    let b : Fin d → W := fun j => if j = i then y else (u j : W)
    have hy_exp : y = ∑ j, (c j : ℝ) • U j := by
      have hsum := congr_arg Subtype.val (u.sum_repr ⟨y, hyΛ⟩).symm
      change y = (∑ j, u.repr ⟨y, hyΛ⟩ j • u j : Λ) at hsum
      rw [Submodule.coe_sum] at hsum
      rw [hsum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [coe_smul_of_tower, Int.cast_smul_eq_zsmul ℝ, hU_coe j]
    have hU_det : U.det b = (c i : ℝ) := by
      rw [show b = fun j => if j = i then y else U j from funext fun j => by simp [b, hU_coe]]
      exact cp_basis_det_replace_col U i y c hy_exp
    have hb_basis :=
      (U.is_basis_iff_det).mpr (by rw [hU_det]; exact (Int.cast_ne_zero.mpr hci_ne).isUnit)
    let B_w : Basis (Fin d) ℝ W := Basis.mk hb_basis.1 hb_basis.2.ge
    have hB_w_coe : ⇑B_w = b := Basis.coe_mk hb_basis.1 hb_basis.2.ge
    let L' : Submodule ℤ W := Submodule.span ℤ (Set.range B_w)
    have hcov_L' : ZLattice.covolume L' μ = |(c i : ℝ)| * ZLattice.covolume Λ μ := by
      have hcov_Λ_U : ZLattice.covolume Λ μ = μ.real (ZSpan.fundamentalDomain U) := by
        rw [ZLattice.covolume_eq_det_mul_measureReal Λ μ u U,
          show ((↑) ∘ u : Fin d → W) = ⇑U from funext fun j => (hU_coe j).symm,
          Basis.det_self, abs_one, one_mul]
      rw [ZLattice.covolume_eq_det_mul_measureReal L' μ (B_w.restrictScalars ℤ) U, hcov_Λ_U,
        show ((↑) ∘ (B_w.restrictScalars ℤ) : Fin d → W) = b from
          funext fun j => by rw [Function.comp_apply, Basis.restrictScalars_apply, hB_w_coe],
        hU_det]
    let M : Fin d → ℝ := fun j => max 1 ((((j : ℕ) : ℝ) + 1) / 2)
    let a : Fin d → ℝ := fun j => if j = i then 1 else M j * lam j
    have ha_nn : ∀ j, 0 ≤ a j := fun j => by
      by_cases hji : j = i <;> simp [a, M, hji, (hlam_pos j).le]
    have hB_mem : ∀ j, B_w j ∈ a j • (K : Set W) := fun j => by
      rw [hB_w_coe]
      by_cases hji : j = i
      · subst hji; simpa [b, a] using hyK
      · simpa [b, a, hji, M] using hu j
    have hmink_low_real :
        2 ^ d / (d.factorial : ℝ) * ZLattice.covolume L' μ ≤ (∏ j, a j) * μ.real (K : Set W) := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top K.isCompact.measure_lt_top.ne)
        (ZLattice.two_pow_div_factorial_mul_covolume_le_prod_mul_measure L' μ K.convex
          (interior_subset hK0) hKs B_w (fun j => Submodule.subset_span ⟨j, rfl⟩) ha_nn hB_mem)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => ha_nn j),
        ENNReal.toReal_ofReal (mul_nonneg (by positivity) (ZLattice.covolume_pos L' μ).le),
        ← MeasureTheory.measureReal_def] at h1
    have hprod_a : ∏ j, a j =
        (∏ j ∈ Finset.univ.erase i, M j) * (∏ j ∈ Finset.univ.erase i, lam j) := by
      rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i),
        show a i = 1 from by simp [a], one_mul, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j hj => by simp [a, (Finset.mem_erase.mp hj).1]
    have hprod_M : ∏ j ∈ Finset.univ.erase i, M j ≤ (d.factorial : ℝ) := by
      have hle : ∏ j ∈ Finset.univ.erase i, M j ≤ M i * ∏ j ∈ Finset.univ.erase i, M j :=
        le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity) (le_max_left _ _)
      rw [Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i),
        TauCeti.prod_max_one_add_one_div_two d] at hle
      exact hle.trans (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
    have hcomb : (2 ^ d / (d.factorial : ℝ) * (|(c i : ℝ)| * ZLattice.covolume Λ μ)) * lam i ≤
        (d.factorial : ℝ) * (2 ^ d * ZLattice.covolume Λ μ) := by
      have h1 : (2 ^ d / (d.factorial : ℝ) * (|(c i : ℝ)| * ZLattice.covolume Λ μ)) * lam i ≤
          (∏ j ∈ Finset.univ.erase i, M j) * ((∏ j, lam j) * μ.real (K : Set W)) := by
        rw [← hcov_L']
        refine (mul_le_mul_of_nonneg_right hmink_low_real (hlam_pos i).le).trans_eq ?_
        rw [hprod_a, ← Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ i)]; ring
      exact h1.trans (mul_le_mul hprod_M
        (ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume Λ μ hKs)
        (mul_nonneg (Finset.prod_nonneg fun j _ => (hlam_pos j).le)
          MeasureTheory.measureReal_nonneg) (by positivity))
    have hdiv : (2 ^ d * ZLattice.covolume Λ μ) * (|(c i : ℝ)| * lam i / (d.factorial : ℝ)) ≤
        (2 ^ d * ZLattice.covolume Λ μ) * (d.factorial : ℝ) :=
      (by ring : _ = (2 ^ d / (d.factorial : ℝ) *
        (|(c i : ℝ)| * ZLattice.covolume Λ μ)) * lam i).trans_le (hcomb.trans_eq (by ring))
    have hcancel := le_of_mul_le_mul_left hdiv (mul_pos (by positivity) (ZLattice.covolume_pos Λ μ))
    rw [le_div_iff₀ (hlam_pos i)]
    rwa [div_le_iff₀ (by positivity), ← sq] at hcancel

private lemma cp_drop_dim_succ_twoSided {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (m : ℕ) (hm1 : 1 ≤ m) (step : Fin (m + 1) → G) (length : Fin (m + 1) → ℕ)
    (hlen : ∀ j, 1 ≤ length j)
    (hnot : ¬ (⟨m + 1, step, length⟩ : CenteredProgression G).IsProper) :
    ∃ Q' : CenteredProgression G,
      (⟨m + 1, step, length⟩ : CenteredProgression G).toFinset ⊆ Q'.toFinset ∧
      Q'.toFinset ⊆
        ((⟨m + 1, step, length⟩ : CenteredProgression G).dilate
          (singleStepDilationBound (m + 1))).toFinset ∧
      Q'.dim < m + 1 := by
  let Q : CenteredProgression G := ⟨m + 1, step, length⟩
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let e := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  obtain ⟨b', hb'_ne, hb'_prim, hb'_bd, hb'_sum⟩ :=
    cp_exists_primitive_relation m step length hnot
  obtain ⟨bZ, hbZ0⟩ := cp_exists_basis_complement b' hb'_ne hb'_prim
  let b'_R : E := cpToEuclid (m + 1) b'
  have hb'_R_ne : b'_R ≠ 0 := fun h0 => hb'_ne <| funext fun j =>
    (Int.cast_eq_zero (α := ℝ)).mp (by change b'_R j = 0; rw [h0]; rfl)
  have hnb'_pos : 0 < ‖b'_R‖ := norm_pos_iff.mpr hb'_R_ne
  let u_b : E := ‖b'_R‖⁻¹ • b'_R
  have hu_b_norm : ‖u_b‖ = 1 := norm_smul_inv_norm hb'_R_ne
  have hu_b_ne : u_b ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_b_norm]; exact one_ne_zero)
  have hb'_eq_smul : b'_R = ‖b'_R‖ • u_b := by
    rw [smul_smul, mul_inv_cancel₀ hnb'_pos.ne', one_smul]
  let W : Submodule ℝ E := (ℝ ∙ u_b)ᗮ
  have : Fact (Module.finrank ℝ E = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  let o_W : OrthonormalBasis (Fin m) ℝ W := OrthonormalBasis.fromOrthogonalSpanSingleton m hu_b_ne
  have hmW : Module.finrank ℝ W = m := Submodule.finrank_orthogonal_span_singleton hu_b_ne
  let o_E_vec : Fin (m + 1) → E := Fin.cases u_b (fun i => (o_W i : E))
  have ho_E_ortho : Orthonormal ℝ o_E_vec := by
    rw [orthonormal_iff_ite]
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · simp [o_E_vec, hu_b_norm]
    · simpa [o_E_vec, (Fin.succ_ne_zero _).symm] using
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (o_W _).property
    · simpa [o_E_vec, Fin.succ_ne_zero] using
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (o_W _).property
    · simp only [o_E_vec, Fin.cases_succ, Fin.succ_inj]
      exact orthonormal_iff_ite.mp o_W.orthonormal _ _
  have ho_E_span : ⊤ ≤ Submodule.span ℝ (Set.range o_E_vec) := by
    have hcard : Fintype.card (Fin (m + 1)) = Module.finrank ℝ E := by
      rw [Fintype.card_fin, finrank_euclideanSpace_fin]
    exact (coe_basisOfLinearIndependentOfCardEqFinrank' o_E_vec ho_E_ortho.linearIndependent
      hcard) ▸ (basisOfLinearIndependentOfCardEqFinrank'
        o_E_vec ho_E_ortho.linearIndependent hcard).span_eq.ge
  let o_E := OrthonormalBasis.mk ho_E_ortho ho_E_span
  have ho_E_coe : ⇑o_E = o_E_vec := OrthonormalBasis.coe_mk ho_E_ortho ho_E_span
  let π_W : E →L[ℝ] W := W.orthogonalProjectionOnto
  have hπ_b' : π_W b'_R = 0 := by
    rw [hb'_eq_smul, map_smul]
    change ‖b'_R‖ • W.orthogonalProjectionOnto u_b = 0
    rw [Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero]
  let B_vec : Fin (m + 1) → E := fun k => cpToEuclid (m + 1) (bZ k)
  let v_W : Fin m → W := fun i => π_W (B_vec i.succ)
  have hdet_factor : o_E.toBasis.det B_vec = ‖b'_R‖ * o_W.toBasis.det v_W := by
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := o_E.toBasis.toMatrix B_vec
    have hM00 : M 0 0 = ‖b'_R‖ := by
      simp only [M, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, ho_E_coe, o_E_vec, Fin.cases_zero, B_vec, hbZ0]
      change ⟪u_b, b'_R⟫ = ‖b'_R‖
      conv_lhs => rw [hb'_eq_smul]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu_b_norm, one_pow, mul_one]
    have hM_succ0 : ∀ j : Fin m, M j.succ 0 = 0 := fun j => by
      simp only [M, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, ho_E_coe, o_E_vec, Fin.cases_succ, B_vec, hbZ0]
      change ⟪(o_W j : E), b'_R⟫ = 0
      conv_lhs => rw [hb'_eq_smul]
      rw [real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (o_W j).property, mul_zero]
    have hM_sub : M.submatrix Fin.succ Fin.succ = o_W.toBasis.toMatrix v_W := by
      ext j i
      simp only [Matrix.submatrix_apply, M, Basis.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, ho_E_coe,
        o_E_vec, Fin.cases_succ, v_W]
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (o_W j) (B_vec i.succ)).symm
    rw [Basis.det_apply]
    change M.det = _
    rw [Matrix.det_succ_column_zero M, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun j _ => by rw [hM_succ0 j, mul_zero, zero_mul], add_zero,
      Fin.val_zero, pow_zero, one_mul, hM00, Fin.succAbove_zero, hM_sub, ← Basis.det_apply]
  have hdet_E_abs : |o_E.toBasis.det B_vec| = 1 := by
    have hsq : |o_E.toBasis.det B_vec| ^ 2 = 1 := by
      have h1 := o_E.det_gram_eq_norm_det_sq B_vec
      have h2 := e.det_gram_eq_norm_det_sq B_vec
      simp only [Real.norm_eq_abs, RCLike.ofReal_real_eq_id, id_eq] at h1 h2
      rw [← h1, h2, cp_abs_det_toEuclid_basis bZ, one_pow]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [abs_nonneg (o_E.toBasis.det B_vec)])
  have hdet_W_abs : |o_W.toBasis.det v_W| = 1 / ‖b'_R‖ := eq_one_div_of_mul_eq_one_right
    (by rw [← abs_of_pos hnb'_pos, ← abs_mul, ← hdet_factor, hdet_E_abs])
  have hv_W_basis : LinearIndependent ℝ v_W ∧ Submodule.span ℝ (Set.range v_W) = ⊤ :=
    (o_W.toBasis.is_basis_iff_det).mpr (Ne.isUnit fun hz => by
      rw [hz, abs_zero] at hdet_W_abs; linarith [one_div_pos.mpr hnb'_pos])
  let bW : Basis (Fin m) ℝ W := Basis.mk hv_W_basis.1 hv_W_basis.2.ge
  have hbW_coe : ⇑bW = v_W := Basis.coe_mk hv_W_basis.1 hv_W_basis.2.ge
  let Λ : Submodule ℤ W := Submodule.span ℤ (Set.range bW)
  have hproj_mem_Λ : ∀ w : Fin (m + 1) → ℤ, π_W (cpToEuclid (m + 1) w) ∈ Λ := fun w => by
    have hsum : π_W (cpToEuclid (m + 1) w) =
        ∑ k : Fin (m + 1), (bZ.repr w k : ℝ) • π_W (B_vec k) := by
      conv_lhs => rw [(bZ.sum_repr w).symm, cpToEuclid_sum, map_sum]
      exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
    rw [hsum, Fin.sum_univ_succ,
      show (bZ.repr w 0 : ℝ) • π_W (B_vec 0) = 0 from by
        rw [show B_vec 0 = b'_R from by simp [B_vec, hbZ0, b'_R], hπ_b', smul_zero], zero_add]
    exact Submodule.sum_mem Λ fun j _ => by
      rw [Int.cast_smul_eq_zsmul ℝ]
      exact Λ.smul_mem _ (Submodule.subset_span ⟨j, by simp [hbW_coe, v_W]⟩)
  let B_R := cpBoxBody (m + 1) length
  let K : ConvexBody W := B_R.map π_W
  have hB0 : (0 : E) ∈ interior (B_R : Set E) := cp_zero_mem_interior_boxBody hlen
  have hπ_surj : Function.Surjective π_W := fun y =>
    ⟨(y : E), Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  have hK0 : (0 : W) ∈ interior (K : Set W) := by
    refine mem_interior.mpr ⟨π_W '' interior (B_R : Set E), ?_,
      (π_W.toLinearMap.isOpenMap_of_finiteDimensional hπ_surj) _ isOpen_interior,
      ⟨0, hB0, map_zero π_W⟩⟩
    rintro y ⟨x, hx, rfl⟩
    rw [ConvexBody.coe_map]
    exact ⟨x, interior_subset hx, rfl⟩
  have hKs : ∀ y ∈ K, -y ∈ K := fun y hy => by
    rw [ConvexBody.mem_map] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨-x, fun j => by rw [WithLp.ofLp_neg, Pi.neg_apply, abs_neg]; exact hx j, map_neg π_W x⟩
  let dW := Module.finrank ℝ W
  let lam := ZLattice.successiveMin Λ K
  have hlam_pos : ∀ i, 0 < lam i := ZLattice.successiveMin_pos Λ hK0
  obtain ⟨u, hu⟩ := ZLattice.exists_basis_mem_smul_successiveMin Λ hK0 hKs
  have hlift : ∀ i : Fin dW,
      ∃ z_i : Fin (m + 1) → ℤ, π_W (cpToEuclid (m + 1) z_i) = (u i : W) := fun i => by
    obtain ⟨α, hα⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (u i).property
    have hα' : ∑ j : Fin m, α j • bW j = (u i : W) :=
      (Finsupp.sum_fintype α (fun j a => a • bW j) (fun _ => zero_smul _ _)).symm.trans hα
    refine ⟨∑ j : Fin m, α j • bZ j.succ, ?_⟩
    rw [cpToEuclid_sum, map_sum, ← hα']
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Int.cast_smul_eq_zsmul ℝ, hbW_coe]
  choose z hz using hlift
  have hlift_real : ∀ i : Fin dW,
      ∃ x_i : E, π_W x_i = (u i : W) ∧
        ∀ k : Fin (m + 1), |x_i k| ≤ max 1 ((((i : ℕ) : ℝ) + 1) / 2) * lam i * (length k : ℝ) := by
    intro i
    let a_i : ℝ := max 1 ((((i : ℕ) : ℝ) + 1) / 2) * lam i
    have ha_nn : 0 ≤ a_i := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (hlam_pos i).le
    obtain ⟨k_i, hk_i_mem, hk_i_eq⟩ := Set.mem_smul_set.mp (hu i)
    obtain ⟨v_i, hv_i_mem, hv_i_eq⟩ := (ConvexBody.mem_map).mp hk_i_mem
    refine ⟨a_i • v_i, ?_, fun k => ?_⟩
    · rw [map_smul, hv_i_eq, hk_i_eq]
    · change |a_i * v_i k| ≤ a_i * (length k : ℝ)
      rw [abs_mul, abs_of_nonneg ha_nn]
      exact mul_le_mul_of_nonneg_left (hv_i_mem k) ha_nn
  choose x_vec hx_proj hx_bd using hlift_real
  let step' : Fin dW → G := fun i => ∑ k : Fin (m + 1), z i k • step k
  let L' : Fin dW → ℕ := fun i => ⌊(dW.factorial : ℝ) ^ 2 / lam i⌋₊
  let Q' : CenteredProgression G := ⟨dW, step', L'⟩
  refine ⟨Q', fun x hx => ?_, fun y hy => ?_, hmW.symm ▸ Nat.lt_succ_self m⟩
  · obtain ⟨ℓ, hℓ, rfl⟩ := CenteredProgression.mem_toFinset.mp hx
    let y : W := π_W (cpToEuclid (m + 1) ℓ)
    have hyK : y ∈ (K : Set W) := by
      rw [ConvexBody.coe_map]
      exact ⟨cpToEuclid (m + 1) ℓ, fun k => by
        change |(ℓ k : ℝ)| ≤ (length k : ℝ); exact_mod_cast hℓ k, rfl⟩
    have hyΛ : y ∈ Λ := hproj_mem_Λ ℓ
    let c : Fin dW → ℤ := fun i => u.repr ⟨y, hyΛ⟩ i
    have hc_le : ∀ i, |c i| ≤ (L' i : ℤ) := fun i => by
      have h1 : ((c i).natAbs : ℝ) ≤ (dW.factorial : ℝ) ^ 2 / lam i :=
        (by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] :
          ((c i).natAbs : ℝ) = |(c i : ℝ)|) ▸ cp_minkowski_coord_bound Λ K hK0 hKs u hu hyK hyΛ i
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_le.mpr
        ((Nat.le_floor_iff (div_nonneg (sq_nonneg _) (hlam_pos i).le)).mpr h1)
    let δ : Fin (m + 1) → ℤ := ℓ - ∑ i, c i • z i
    have hδ_proj : π_W (cpToEuclid (m + 1) δ) = 0 := by
      have hy_sum : y = ∑ i, c i • (u i : W) := by
        have hsum := congr_arg Subtype.val (u.sum_repr ⟨y, hyΛ⟩)
        rw [Submodule.coe_sum] at hsum
        exact hsum.symm
      dsimp only [δ]
      rw [map_sub, cpToEuclid_sum, map_sub, map_sum]
      rw [show ∑ i, π_W ((c i : ℝ) • cpToEuclid (m + 1) (z i)) = y from by
        rw [hy_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [map_smul, Int.cast_smul_eq_zsmul ℝ, hz i], sub_self]
    have hδ_span : ∃ d₀ : ℤ, δ = d₀ • b' := by
      have hproj_exp : ∑ j : Fin m, (bZ.repr δ j.succ : ℝ) • v_W j = 0 := by
        have h0 := hδ_proj
        conv_lhs at h0 => rw [(bZ.sum_repr δ).symm, cpToEuclid_sum, map_sum, Fin.sum_univ_succ]
        rw [show π_W ((bZ.repr δ 0 : ℝ) • cpToEuclid (m + 1) (bZ 0)) = 0 from by
          rw [hbZ0, map_smul]; change (bZ.repr δ 0 : ℝ) • π_W b'_R = 0; rw [hπ_b', smul_zero],
          zero_add] at h0
        simpa [v_W, B_vec, map_smul] using h0
      have hd_zero : ∀ j : Fin m, bZ.repr δ j.succ = 0 := fun j =>
        Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hv_W_basis.1 _ hproj_exp j)
      refine ⟨bZ.repr δ 0, ?_⟩
      conv_lhs => rw [(bZ.sum_repr δ).symm, Fin.sum_univ_succ, hbZ0]
      simp only [hd_zero, zero_smul, Finset.sum_const_zero, add_zero]
    let evalG : (Fin (m + 1) → ℤ) →+ G :=
      { toFun := fun a => ∑ k : Fin (m + 1), a k • step k
        map_zero' := by simp
        map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib] }
    have hevalG_δ : evalG δ = 0 := by
      obtain ⟨d₀, hd₀⟩ := hδ_span
      rw [hd₀]
      change ∑ k, (d₀ * b' k) • step k = 0
      simp_rw [mul_smul, ← Finset.smul_sum]
      change d₀ • evalG b' = 0
      rw [show evalG b' = 0 from hb'_sum, smul_zero]
    have heval_eq : Q.eval ℓ = Q'.eval c := by
      rw [CenteredProgression.eval_def, show (∑ k, ℓ k • step k) = evalG ℓ from rfl,
        sub_eq_zero.mp (by rw [← map_sub]; exact hevalG_δ : evalG ℓ - evalG (∑ i, c i • z i) = 0),
        map_sum, CenteredProgression.eval_def]
      exact Finset.sum_congr rfl fun i _ => by
        change ∑ k, (c i * z i k) • step k = c i • step' i
        simp_rw [mul_smul, ← Finset.smul_sum]
        rfl
    exact heval_eq ▸ CenteredProgression.eval_mem_toFinset (P := Q') hc_le
  · obtain ⟨c, hc, rfl⟩ := CenteredProgression.mem_toFinset.mp hy
    let x : E := ∑ i : Fin dW, (c i : ℝ) • x_vec i
    let w : Fin (m + 1) → ℤ := ∑ i : Fin dW, c i • z i
    let diff : E := cpToEuclid (m + 1) w - x
    have hπ_diff : π_W diff = 0 := by
      dsimp only [diff, w, x]
      rw [map_sub, cpToEuclid_sum, map_sum, map_sum]
      have hsum_eq : ∑ i : Fin dW, π_W ((c i : ℝ) • cpToEuclid (m + 1) (z i)) =
          ∑ i : Fin dW, π_W ((c i : ℝ) • x_vec i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, hz i, hx_proj i]
      rw [hsum_eq, sub_self]
    have hdiff_span : diff ∈ ℝ ∙ u_b := by
      have hsub := W.sub_starProjection_mem_orthogonal diff
      rw [Submodule.orthogonal_orthogonal] at hsub
      have hstar : W.starProjection diff = 0 := by
        change (π_W diff : E) = 0
        rw [hπ_diff]
        rfl
      simpa [hstar] using hsub
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdiff_span
    let s : ℝ := t / ‖b'_R‖
    have hdiff_s : diff = s • b'_R := by
      calc
        diff = t • u_b := ht.symm
        _ = t • (‖b'_R‖⁻¹ • b'_R) := rfl
        _ = s • b'_R := by
          dsimp only [s]
          rw [smul_smul, div_eq_mul_inv]
    let q : ℤ := round s
    let ℓ : Fin (m + 1) → ℤ := w - q • b'
    have heval_eq : Q.eval ℓ = Q'.eval c := by
      dsimp only [ℓ]
      rw [CenteredProgression.eval_sub, CenteredProgression.eval_zsmul]
      have hQb' : Q.eval b' = 0 := by rw [CenteredProgression.eval_def]; exact hb'_sum
      rw [hQb', smul_zero, sub_zero]
      rw [CenteredProgression.eval_def, CenteredProgression.eval_def]
      calc
        ∑ k : Fin (m + 1), w k • step k
            = ∑ k : Fin (m + 1), ∑ i : Fin dW, (c i * z i k) • step k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have hwk : w k = ∑ i : Fin dW, c i * z i k := by
                dsimp only [w]
                simp [Finset.sum_apply, zsmul_eq_mul]
              rw [hwk, Finset.sum_smul]
        _ = ∑ i : Fin dW, ∑ k : Fin (m + 1), (c i * z i k) • step k := Finset.sum_comm
        _ = ∑ i : Fin dW, c i • step' i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [step']
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [mul_smul]
    have hℓ_bd : ∀ k : Fin (m + 1),
        |ℓ k| ≤ ((singleStepDilationBound (m + 1) * length k : ℕ) : ℤ) := fun k => by
      have hk_diff : (w k : ℝ) - x k = s * (b' k : ℝ) := by
        have h : diff k = (s • b'_R) k := congr_fun (congr_arg WithLp.ofLp hdiff_s) k
        dsimp only [diff] at h
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h
        exact h
      have hℓ_real : (ℓ k : ℝ) = x k + (s - (q : ℝ)) * (b' k : ℝ) := by
        dsimp only [ℓ]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        linarith
      have hterm2 : |(s - (q : ℝ)) * (b' k : ℝ)| ≤ (length k : ℝ) := by
        rw [abs_mul]
        have hs1 : |s - (q : ℝ)| ≤ 1 / 2 := abs_sub_round s
        have hb1 : |(b' k : ℝ)| ≤ 2 * (length k : ℝ) := by exact_mod_cast hb'_bd k
        nlinarith [abs_nonneg (s - (q : ℝ)), abs_nonneg (b' k : ℝ)]
      have hc_real : ∀ i : Fin dW, |(c i : ℝ)| ≤ (dW.factorial : ℝ) ^ 2 / lam i := fun i => by
        have hi1 : |(c i : ℝ)| ≤ (L' i : ℝ) := by exact_mod_cast hc i
        exact hi1.trans (Nat.floor_le (div_nonneg (sq_nonneg _) (hlam_pos i).le))
      have hdW_pos : 1 ≤ dW := by
        dsimp only [dW]
        rw [hmW]
        exact hm1
      have hdW_cast : (1 : ℝ) ≤ (dW : ℝ) := by exact_mod_cast hdW_pos
      have hterm1 : |x k| ≤ (dW : ℝ) ^ 2 * (dW.factorial : ℝ) ^ 2 * (length k : ℝ) := by
        have hxk_gen : ∀ s : Finset (Fin dW),
            (∑ i ∈ s, (c i : ℝ) • x_vec i) k = ∑ i ∈ s, (c i : ℝ) * x_vec i k := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s has ih =>
            rw [Finset.sum_insert has, Finset.sum_insert has, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, ih]
        have hxk : x k = ∑ i : Fin dW, (c i : ℝ) * x_vec i k := hxk_gen Finset.univ
        rw [hxk]
        calc
          |∑ i : Fin dW, (c i : ℝ) * x_vec i k|
              ≤ ∑ i : Fin dW, |(c i : ℝ) * x_vec i k| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin dW, |(c i : ℝ)| * |x_vec i k| := by
              refine Finset.sum_congr rfl fun i _ => abs_mul _ _
          _ ≤ ∑ i : Fin dW, ((dW.factorial : ℝ) ^ 2 / lam i) *
                (max 1 ((((i : ℕ) : ℝ) + 1) / 2) * lam i * (length k : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact mul_le_mul (hc_real i) (hx_bd i k) (abs_nonneg _)
                (div_nonneg (sq_nonneg _) (hlam_pos i).le)
          _ ≤ ∑ _i : Fin dW, (dW.factorial : ℝ) ^ 2 * (dW : ℝ) * (length k : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hlam_ne : lam i ≠ 0 := (hlam_pos i).ne'
              have hsimp : ((dW.factorial : ℝ) ^ 2 / lam i) *
                  (max 1 ((((i : ℕ) : ℝ) + 1) / 2) * lam i * (length k : ℝ)) =
                  (dW.factorial : ℝ) ^ 2 * max 1 ((((i : ℕ) : ℝ) + 1) / 2) * (length k : ℝ) := by
                field_simp [hlam_ne]
              rw [hsimp]
              have himax : max 1 ((((i : ℕ) : ℝ) + 1) / 2) ≤ (dW : ℝ) := by
                refine max_le hdW_cast ?_
                have hi_le : ((i : ℕ) : ℝ) + 1 ≤ (dW : ℝ) := by exact_mod_cast i.isLt
                linarith
              gcongr
          _ = (dW : ℝ) ^ 2 * (dW.factorial : ℝ) ^ 2 * (length k : ℝ) := by
              simp [Finset.sum_const]
              ring
      have htotal_real : |(ℓ k : ℝ)| ≤ ((singleStepDilationBound (m + 1) * length k : ℕ) : ℝ) := by
        rw [hℓ_real]
        calc
          |x k + (s - (q : ℝ)) * (b' k : ℝ)|
              ≤ |x k| + |(s - (q : ℝ)) * (b' k : ℝ)| := abs_add_le _ _
          _ ≤ ((dW : ℝ) ^ 2 * (dW.factorial : ℝ) ^ 2 + 1) * (length k : ℝ) := by linarith
          _ = ((singleStepDilationBound (m + 1) * length k : ℕ) : ℝ) := by
              rw [show dW = m from hmW, singleStepDilationBound_def]
              simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      exact_mod_cast htotal_real
    have hev_dil : (Q.dilate (singleStepDilationBound (m + 1))).eval ℓ = Q.eval ℓ := by
      simp only [CenteredProgression.eval_def, CenteredProgression.dilate]
    rw [← heval_eq, ← hev_dil]
    exact CenteredProgression.eval_mem_toFinset
      (P := Q.dilate (singleStepDilationBound (m + 1))) hℓ_bd

/-- Two-sided single-step dimension reduction for centered progressions in torsion-free abelian
groups: every non-proper centered progression `Q` embeds into `Q'` with `Q'.dim < Q.dim` and
`Q'.toFinset ⊆ (Q.dilate (singleStepDilationBound Q.dim)).toFinset`. -/
theorem cp_exists_drop_dim_of_not_isProper_twoSided {G : Type*} [AddCommGroup G]
    [IsAddTorsionFree G] (Q : CenteredProgression G) (hnot : ¬ Q.IsProper) :
    ∃ Q' : CenteredProgression G,
      Q.toFinset ⊆ Q'.toFinset ∧
      Q'.toFinset ⊆ (Q.dilate (singleStepDilationBound Q.dim)).toFinset ∧
      Q'.dim < Q.dim := by
  by_cases h0 : Q.dim = 0
  · exact absurd (cp_isProper_of_dim_zero h0) hnot
  by_cases hlen0 : ∃ j : Fin Q.dim, Q.length j = 0
  · obtain ⟨j₀, hj₀⟩ := hlen0
    obtain ⟨Q', hsub, hsup, hdim⟩ := cp_drop_length_zero_twoSided Q (Nat.pos_of_ne_zero h0) j₀ hj₀
    have hdil : Q.toFinset ⊆ (Q.dilate (singleStepDilationBound Q.dim)).toFinset := by
      simpa [CenteredProgression.dilate_one] using
        Q.toFinset_dilate_mono (one_le_singleStepDilationBound Q.dim)
    exact ⟨Q', hsub, hsup.trans hdil, hdim⟩
  push Not at hlen0
  have hlen1 : ∀ j : Fin Q.dim, 1 ≤ Q.length j := fun j => Nat.pos_of_ne_zero (hlen0 j)
  by_cases h1 : Q.dim = 1
  · obtain ⟨Q', hsub, hsup, hdim0⟩ := cp_drop_dim_one_twoSided Q h1 hnot
    have hdil : Q.toFinset ⊆ (Q.dilate (singleStepDilationBound Q.dim)).toFinset := by
      simpa [CenteredProgression.dilate_one] using
        Q.toFinset_dilate_mono (one_le_singleStepDilationBound Q.dim)
    exact ⟨Q', hsub, hsup.trans hdil, by omega⟩
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hm1 : 1 ≤ m := by omega
  cases Q with
  | mk dim step length =>
    dsimp only at hm_eq hlen1 hnot ⊢
    subst hm_eq
    exact cp_drop_dim_succ_twoSided m hm1 step length hlen1 hnot

end SingleStepDrop

/-! ## Step 2: Simplified Two-Sided Coalescence -/

/-- Minimum dilation threshold `L₀(d)` required for two-sided coalescence in dimension `≤ d`. -/
def coalesceThreshold : ℕ → ℕ
  | 0 => 1
  | d + 1 => max 1 (singleStepDilationBound (d + 1) * coalesceThreshold d)

/-- Outer dilation multiplier `M(d)` in two-sided coalescence in dimension `≤ d`. -/
def coalesceDilate : ℕ → ℕ
  | 0 => 1
  | d + 1 =>
    let D := singleStepDilationBound (d + 1)
    max (2 * D * coalesceThreshold d) (2 * D * coalesceDilate d)

lemma one_le_coalesceThreshold : ∀ d : ℕ, 1 ≤ coalesceThreshold d
  | 0 => le_rfl
  | _ + 1 => le_max_left _ _

lemma one_le_coalesceDilate : ∀ d : ℕ, 1 ≤ coalesceDilate d
  | 0 => le_rfl
  | d + 1 => by
    have hD := one_le_singleStepDilationBound (d + 1)
    have hM := one_le_coalesceDilate d
    have hprod : 1 ≤ 2 * singleStepDilationBound (d + 1) * coalesceDilate d := by nlinarith
    exact hprod.trans (le_max_right _ _)

lemma coalesceThreshold_mono : Monotone coalesceThreshold := by
  refine monotone_nat_of_le_succ fun d => ?_
  have hD := one_le_singleStepDilationBound (d + 1)
  have hL : coalesceThreshold d ≤ singleStepDilationBound (d + 1) * coalesceThreshold d :=
    Nat.le_mul_of_pos_left _ hD
  exact hL.trans (le_max_right _ _)

lemma coalesceDilate_mono : Monotone coalesceDilate := by
  refine monotone_nat_of_le_succ fun d => ?_
  have hD := one_le_singleStepDilationBound (d + 1)
  have hM : coalesceDilate d ≤ 2 * singleStepDilationBound (d + 1) * coalesceDilate d := by
    nlinarith [one_le_coalesceDilate d]
  exact hM.trans (le_max_right _ _)

/-- **Simplified two-sided coalescence**: for any centered progression `P` of dimension `≤ d`
in a torsion-free abelian group and any `l ≥ coalesceThreshold d`, there exists a proper
centered progression `Q` with `Q.dim ≤ P.dim`, `Q.toFinset ⊆ (P.dilate l).toFinset`, and
`(P.dilate l).toFinset ⊆ (Q.dilate (coalesceDilate d)).toFinset`. -/
theorem coalesce_centeredProgression {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (d : ℕ) : ∀ (P : CenteredProgression G) (l : ℕ),
      P.dim ≤ d → coalesceThreshold d ≤ l →
      ∃ Q : CenteredProgression G,
        Q.dim ≤ P.dim ∧
        Q.IsProper ∧
        Q.toFinset ⊆ (P.dilate l).toFinset ∧
        (P.dilate l).toFinset ⊆ (Q.dilate (coalesceDilate d)).toFinset := by
  induction d with
  | zero =>
    intro P l hPdim _
    have hP0 : P.dim = 0 := Nat.eq_zero_of_le_zero hPdim
    have hQprop : (P.dilate l).IsProper := by
      rw [CenteredProgression.isProper_def]
      intro ℓ₁ _ ℓ₂ _ _
      ext j
      exact absurd j.isLt (by simp [hP0])
    refine ⟨P.dilate l, le_rfl, hQprop, Subset.rfl, ?_⟩
    rw [coalesceDilate, CenteredProgression.dilate_one]
  | succ d₀ ih =>
    intro P l hPdim hl
    by_cases hP_lt : P.dim ≤ d₀
    · have hl₀ : coalesceThreshold d₀ ≤ l :=
        (coalesceThreshold_mono (Nat.le_succ d₀)).trans hl
      obtain ⟨Q, hQdim, hQprop, hQsub, hQsup⟩ := ih P l hP_lt hl₀
      refine ⟨Q, hQdim, hQprop, hQsub, hQsup.trans ?_⟩
      exact Q.toFinset_dilate_mono (coalesceDilate_mono (Nat.le_succ d₀))
    have hP_eq : P.dim = d₀ + 1 := by omega
    let D := singleStepDilationBound (d₀ + 1)
    let L₀ := coalesceThreshold d₀
    let M₀ := coalesceDilate d₀
    have hD_pos : 0 < D := one_le_singleStepDilationBound (d₀ + 1)
    have hL₀_pos : 1 ≤ L₀ := one_le_coalesceThreshold d₀
    have hDL₀_le : D * L₀ ≤ l := (le_max_right 1 (D * L₀)).trans hl
    have hl_pos : 1 ≤ l := (one_le_coalesceThreshold (d₀ + 1)).trans hl
    by_cases hlen0 : ∃ j₀ : Fin P.dim, P.length j₀ = 0
    · obtain ⟨j₀, hj₀⟩ := hlen0
      obtain ⟨P₁, hsub₁, hsup₁, hdim₁⟩ :=
        cp_drop_length_zero_twoSided P (by omega) j₀ hj₀
      have hP₁_eq : P₁.toFinset = P.toFinset := Subset.antisymm hsup₁ hsub₁
      have hP₁_dil : (P₁.dilate l).toFinset = (P.dilate l).toFinset := by
        rw [← iterSum_toFinset_eq_dilate, ← iterSum_toFinset_eq_dilate, hP₁_eq]
      have hl₀ : L₀ ≤ l := (Nat.le_mul_of_pos_left L₀ hD_pos).trans hDL₀_le
      obtain ⟨Q, hQdim, hQprop, hQsub, hQsup⟩ := ih P₁ l (by omega) hl₀
      refine ⟨Q, hQdim.trans hdim₁.le, hQprop, hQsub.trans_eq hP₁_dil, ?_⟩
      refine (hP₁_dil ▸ hQsup).trans ?_
      exact Q.toFinset_dilate_mono (coalesceDilate_mono (Nat.le_succ d₀))
    · by_cases hP_prop : P.IsProper
      · by_cases hP_lprop : P.IsKProper l
        · refine ⟨P.dilate l, le_rfl, (CenteredProgression.isKProper_def P l).mp hP_lprop, Subset.rfl, ?_⟩
          simpa [CenteredProgression.dilate_one] using
            (P.dilate l).toFinset_dilate_mono (one_le_coalesceDilate (d₀ + 1))
        · let S := (Finset.Icc 1 l).filter fun m => P.IsKProper m
          have h1S : 1 ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hl_pos⟩,
              (CenteredProgression.isKProper_one_iff P).mpr hP_prop⟩
          let m := S.max' ⟨1, h1S⟩
          have hmS : m ∈ S := Finset.max'_mem S ⟨1, h1S⟩
          have hm_mem := Finset.mem_filter.mp hmS
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_mem.1).1
          have hm_le : m ≤ l := (Finset.mem_Icc.mp hm_mem.1).2
          have hm_prop : P.IsKProper m := hm_mem.2
          have hm_lt : m < l := by
            rcases lt_or_eq_of_le hm_le with hlt | heq
            · exact hlt
            · exact absurd (heq ▸ hm_prop) hP_lprop
          have hm1_not : ¬ P.IsKProper (m + 1) := by
            intro hprop
            have hmem : m + 1 ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hprop⟩
            have hle_m := Finset.le_max' S (m + 1) hmem
            omega
          by_cases hsmall : l < (m + 1) * D * L₀
          · have hm_two : m + 1 ≤ 2 * m := by omega
            have hl_le_bd : l ≤ (2 * D * L₀) * m := by
              have h1 : l ≤ (m + 1) * D * L₀ := hsmall.le
              have h2 : (m + 1) * D * L₀ ≤ (2 * m) * D * L₀ := by gcongr
              linarith
            refine ⟨P.dilate m, le_rfl, (CenteredProgression.isKProper_def P m).mp hm_prop, P.toFinset_dilate_mono hm_le, ?_⟩
            have h1 : (P.dilate l).toFinset ⊆ (P.dilate ((2 * D * L₀) * m)).toFinset :=
              P.toFinset_dilate_mono hl_le_bd
            have h2 : (P.dilate ((2 * D * L₀) * m)).toFinset =
                ((P.dilate m).dilate (2 * D * L₀)).toFinset := by
              rw [cp_dilate_dilate]
            have h3 : 2 * D * L₀ ≤ coalesceDilate (d₀ + 1) := le_max_left _ _
            exact h1.trans (h2 ▸ (P.dilate m).toFinset_dilate_mono h3)
          · push Not at hsmall
            have hPm1_not : ¬ (P.dilate (m + 1)).IsProper :=
              fun h => hm1_not ((CenteredProgression.isKProper_def P (m + 1)).mpr h)
            obtain ⟨P₁, hP₁_sub, hP₁_sup, hP₁_dim⟩ :=
              cp_exists_drop_dim_of_not_isProper_twoSided (P.dilate (m + 1)) hPm1_not
            rw [CenteredProgression.dilate_dim, hP_eq] at hP₁_dim hP₁_sup
            have hP₁_sup' : P₁.toFinset ⊆ (P.dilate (D * (m + 1))).toFinset := by
              rwa [cp_dilate_dilate] at hP₁_sup
            let B := (m + 1) * D
            have hB_pos : 0 < B := Nat.mul_pos (by omega) hD_pos
            let l₁ := l / B
            have hl₁_ge : L₀ ≤ l₁ := (Nat.le_div_iff_mul_le hB_pos).mpr
              (by linarith [show L₀ * B = (m + 1) * D * L₀ from by dsimp [B]; ring])
            have hl₁_pos : 1 ≤ l₁ := hL₀_pos.trans hl₁_ge
            obtain ⟨Q, hQdim, hQprop, hQsub, hQsup⟩ := ih P₁ l₁ (by omega) hl₁_ge
            refine ⟨Q, hQdim.trans (by omega), hQprop, ?_, ?_⟩
            · have hsub1 : (P₁.dilate l₁).toFinset ⊆ (P.dilate (l₁ * (D * (m + 1)))).toFinset := by
                calc
                  (P₁.dilate l₁).toFinset = Finset.iterSum l₁ P₁.toFinset :=
                    (iterSum_toFinset_eq_dilate P₁ l₁).symm
                  _ ⊆ Finset.iterSum l₁ (P.dilate (D * (m + 1))).toFinset :=
                    iterSum_mono_base hP₁_sup' l₁
                  _ = Finset.iterSum l₁ (Finset.iterSum (D * (m + 1)) P.toFinset) := by
                    rw [← iterSum_toFinset_eq_dilate P (D * (m + 1))]
                  _ = Finset.iterSum (l₁ * (D * (m + 1))) P.toFinset :=
                    (Finset.iterSum_mul l₁ (D * (m + 1)) P.toFinset).symm
                  _ = (P.dilate (l₁ * (D * (m + 1)))).toFinset :=
                    iterSum_toFinset_eq_dilate P (l₁ * (D * (m + 1)))
              have hmul_le : l₁ * (D * (m + 1)) ≤ l := by
                calc
                  l₁ * (D * (m + 1)) = l₁ * B := by simp [B, mul_comm]
                  _ ≤ l := Nat.div_mul_le_self l B
              exact hQsub.trans (hsub1.trans (P.toFinset_dilate_mono hmul_le))
            · have hl_lt : l < (l₁ + 1) * B := by
                simpa only [l₁, add_mul, one_mul] using Nat.lt_div_mul_add (a := l) hB_pos
              have hl_le : l ≤ (2 * D) * (l₁ * (m + 1)) := by
                have h1 : l ≤ (2 * l₁) * B :=
                  hl_lt.le.trans (Nat.mul_le_mul_right B (by omega : l₁ + 1 ≤ 2 * l₁))
                linarith [show (2 * l₁) * B = (2 * D) * (l₁ * (m + 1)) from by dsimp [B]; ring]
              have h1 : (P.dilate l).toFinset ⊆ (P.dilate ((2 * D) * (l₁ * (m + 1)))).toFinset :=
                P.toFinset_dilate_mono hl_le
              have h2 : (P.dilate ((2 * D) * (l₁ * (m + 1)))).toFinset ⊆
                  (Q.dilate (2 * D * M₀)).toFinset := by
                calc
                  (P.dilate ((2 * D) * (l₁ * (m + 1)))).toFinset
                      = Finset.iterSum ((2 * D) * (l₁ * (m + 1))) P.toFinset :=
                        (iterSum_toFinset_eq_dilate P _).symm
                  _ = Finset.iterSum (2 * D) (Finset.iterSum (l₁ * (m + 1)) P.toFinset) :=
                        Finset.iterSum_mul (2 * D) (l₁ * (m + 1)) P.toFinset
                  _ = Finset.iterSum (2 * D) (Finset.iterSum l₁ (P.dilate (m + 1)).toFinset) := by
                        rw [Finset.iterSum_mul l₁ (m + 1) P.toFinset, iterSum_toFinset_eq_dilate]
                  _ ⊆ Finset.iterSum (2 * D) (Finset.iterSum l₁ P₁.toFinset) :=
                        iterSum_mono_base (iterSum_mono_base hP₁_sub l₁) (2 * D)
                  _ = Finset.iterSum (2 * D) (P₁.dilate l₁).toFinset := by
                        rw [iterSum_toFinset_eq_dilate]
                  _ ⊆ Finset.iterSum (2 * D) (Q.dilate M₀).toFinset :=
                        iterSum_mono_base hQsup (2 * D)
                  _ = (Q.dilate (2 * D * M₀)).toFinset := by
                        rw [← iterSum_toFinset_eq_dilate Q M₀,
                          ← Finset.iterSum_mul (2 * D) M₀ Q.toFinset,
                          iterSum_toFinset_eq_dilate Q (2 * D * M₀)]
              have h3 : 2 * D * M₀ ≤ coalesceDilate (d₀ + 1) := le_max_right _ _
              exact h1.trans (h2.trans (Q.toFinset_dilate_mono h3))
      · obtain ⟨P₁, hP₁_sub, hP₁_sup, hP₁_dim⟩ := cp_exists_drop_dim_of_not_isProper_twoSided P hP_prop
        rw [hP_eq] at hP₁_dim hP₁_sup
        let l₁ := l / D
        have hl₁_ge : L₀ ≤ l₁ := (Nat.le_div_iff_mul_le hD_pos).mpr (by rwa [mul_comm])
        have hl₁_pos : 1 ≤ l₁ := hL₀_pos.trans hl₁_ge
        obtain ⟨Q, hQdim, hQprop, hQsub, hQsup⟩ := ih P₁ l₁ (by omega) hl₁_ge
        refine ⟨Q, hQdim.trans (by omega), hQprop, ?_, ?_⟩
        · have h1 : (P₁.dilate l₁).toFinset ⊆ (P.dilate (l₁ * D)).toFinset := by
            calc
              (P₁.dilate l₁).toFinset = Finset.iterSum l₁ P₁.toFinset :=
                (iterSum_toFinset_eq_dilate P₁ l₁).symm
              _ ⊆ Finset.iterSum l₁ (P.dilate D).toFinset := iterSum_mono_base hP₁_sup l₁
              _ = Finset.iterSum l₁ (Finset.iterSum D P.toFinset) := by
                rw [← iterSum_toFinset_eq_dilate P D]
              _ = (P.dilate (l₁ * D)).toFinset := by
                rw [← Finset.iterSum_mul l₁ D P.toFinset, iterSum_toFinset_eq_dilate]
          have hmul_le : l₁ * D ≤ l := Nat.div_mul_le_self l D
          exact hQsub.trans (h1.trans (P.toFinset_dilate_mono hmul_le))
        · have hl_lt : l < (l₁ + 1) * D := by
            simpa only [l₁, add_mul, one_mul] using Nat.lt_div_mul_add (a := l) hD_pos
          have hl_le : l ≤ (2 * D) * l₁ := by
            have h1 : l ≤ (2 * l₁) * D :=
              hl_lt.le.trans (Nat.mul_le_mul_right D (by omega : l₁ + 1 ≤ 2 * l₁))
            linarith [show (2 * l₁) * D = (2 * D) * l₁ from by ring]
          have h1 : (P.dilate l).toFinset ⊆ (P.dilate ((2 * D) * l₁)).toFinset :=
            P.toFinset_dilate_mono hl_le
          have h2 : (P.dilate ((2 * D) * l₁)).toFinset ⊆ (Q.dilate (2 * D * M₀)).toFinset := by
            calc
              (P.dilate ((2 * D) * l₁)).toFinset
                  = Finset.iterSum ((2 * D) * l₁) P.toFinset :=
                    (iterSum_toFinset_eq_dilate P _).symm
              _ = Finset.iterSum (2 * D) (Finset.iterSum l₁ P.toFinset) :=
                    Finset.iterSum_mul (2 * D) l₁ P.toFinset
              _ ⊆ Finset.iterSum (2 * D) (Finset.iterSum l₁ P₁.toFinset) :=
                    iterSum_mono_base (iterSum_mono_base hP₁_sub l₁) (2 * D)
              _ = Finset.iterSum (2 * D) (P₁.dilate l₁).toFinset := by
                    rw [iterSum_toFinset_eq_dilate]
              _ ⊆ Finset.iterSum (2 * D) (Q.dilate M₀).toFinset :=
                    iterSum_mono_base hQsup (2 * D)
              _ = (Q.dilate (2 * D * M₀)).toFinset := by
                    rw [← iterSum_toFinset_eq_dilate Q M₀,
                      ← Finset.iterSum_mul (2 * D) M₀ Q.toFinset,
                      iterSum_toFinset_eq_dilate Q (2 * D * M₀)]
          have h3 : 2 * D * M₀ ≤ coalesceDilate (d₀ + 1) := le_max_right _ _
          exact h1.trans (h2.trans (Q.toFinset_dilate_mono h3))

/-! ## Step 3: Bogolyubov-to-GAP in Torsion-Free Abelian Groups -/

section BogolyubovToGAP

private lemma isAddFreimanIso_fin_sum_eq {G : Type*} [AddCommGroup G] {N : ℕ}
    {A₁ : Finset G} {B₁ : Finset (ZMod N)} {φ : G → ZMod N}
    (hiso : IsAddFreimanIso 8 (A₁ : Set G) (B₁ : Set (ZMod N)) φ)
    {n : ℕ} (hn : n ≤ 8) (u v : Fin n → G) (hu : ∀ i, u i ∈ A₁) (hv : ∀ i, v i ∈ A₁) :
    ∑ i, φ (u i) = ∑ i, φ (v i) ↔ ∑ i, u i = ∑ i, v i := by
  let s : Multiset G := Finset.univ.val.map u
  let t : Multiset G := Finset.univ.val.map v
  have hs : ∀ ⦃x⦄, x ∈ s → x ∈ (A₁ : Set G) := by simpa [s] using fun i => hu i
  have ht : ∀ ⦃x⦄, x ∈ t → x ∈ (A₁ : Set G) := by simpa [t] using fun i => hv i
  have h := (hiso.mono (hmn := hn)).map_sum_eq_map_sum hs ht (by simp [s]) (by simp [t])
  have hms : (s.map φ).sum = ∑ i, φ (u i) := by dsimp only [s]; rw [Multiset.map_map]; rfl
  have hmt : (t.map φ).sum = ∑ i, φ (v i) := by dsimp only [t]; rw [Multiset.map_map]; rfl
  rwa [hms, hmt] at h

private lemma exists_rep4_of_mem_add_sub_add {G : Type*} {N : ℕ}
    {A₁ : Finset G} {φ : G → ZMod N} {x : ZMod N}
    (hx : x ∈ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ)) :
    ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₁, ∃ a₃ ∈ A₁, ∃ a₄ ∈ A₁, (φ a₁ + φ a₂) - (φ a₃ + φ a₄) = x := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hx
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_add.mp hu
  obtain ⟨b₃, hb₃, b₄, hb₄, rfl⟩ := Finset.mem_add.mp hv
  obtain ⟨a₁, ha₁, rfl⟩ := mem_image.mp hb₁
  obtain ⟨a₂, ha₂, rfl⟩ := mem_image.mp hb₂
  obtain ⟨a₃, ha₃, rfl⟩ := mem_image.mp hb₃
  obtain ⟨a₄, ha₄, rfl⟩ := mem_image.mp hb₄
  exact ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, rfl⟩

private noncomputable def liftDiff4 {G : Type*} [AddCommGroup G] {N : ℕ}
    (A₁ : Finset G) (φ : G → ZMod N) (x : ZMod N) : G :=
  if hx : x ∈ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ) then
    let h := exists_rep4_of_mem_add_sub_add hx
    (h.choose + h.choose_spec.2.choose) -
      (h.choose_spec.2.choose_spec.2.choose + h.choose_spec.2.choose_spec.2.choose_spec.2.choose)
  else 0

private lemma liftDiff4_eq_of_rep {G : Type*} [AddCommGroup G] {N : ℕ}
    {A₁ : Finset G} {φ : G → ZMod N}
    (hiso : IsAddFreimanIso 8 (A₁ : Set G) ((A₁.image φ) : Set (ZMod N)) φ)
    {a₁ a₂ a₃ a₄ : G} (ha₁ : a₁ ∈ A₁) (ha₂ : a₂ ∈ A₁) (ha₃ : a₃ ∈ A₁) (ha₄ : a₄ ∈ A₁) :
    liftDiff4 A₁ φ ((φ a₁ + φ a₂) - (φ a₃ + φ a₄)) = (a₁ + a₂) - (a₃ + a₄) := by
  have hx : (φ a₁ + φ a₂) - (φ a₃ + φ a₄) ∈
      (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ) :=
    Finset.sub_mem_sub (Finset.add_mem_add (mem_image_of_mem φ ha₁) (mem_image_of_mem φ ha₂))
      (Finset.add_mem_add (mem_image_of_mem φ ha₃) (mem_image_of_mem φ ha₄))
  simp only [liftDiff4, hx, ↓reduceDIte]
  let h1 := exists_rep4_of_mem_add_sub_add hx
  let h2 := h1.choose_spec.2
  let h3 := h2.choose_spec.2
  let h4 := h3.choose_spec.2
  have hu₁ := h1.choose_spec.1
  have hu₂ := h2.choose_spec.1
  have hu₃ := h3.choose_spec.1
  have hu₄ := h4.choose_spec.1
  have hsum_zmod : φ h1.choose + φ h2.choose + φ a₃ + φ a₄ =
      φ a₁ + φ a₂ + φ h3.choose + φ h4.choose := by
    have hrep := h4.choose_spec.2
    rw [sub_eq_sub_iff_add_eq_add] at hrep
    abel_nf at hrep ⊢
    exact hrep
  have h4eq := isAddFreimanIso_fin_sum_eq hiso (by decide : 4 ≤ 8)
    ![h1.choose, h2.choose, a₃, a₄] ![a₁, a₂, h3.choose, h4.choose]
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_assoc] at h4eq
  rw [← sub_eq_zero, show (h1.choose + h2.choose - (h3.choose + h4.choose)) -
      (a₁ + a₂ - (a₃ + a₄)) = (h1.choose + h2.choose + a₃ + a₄) -
      (a₁ + a₂ + h3.choose + h4.choose) by abel, sub_eq_zero]
  simpa [add_assoc] using h4eq.mp (by simpa [add_assoc] using hsum_zmod)

private lemma liftDiff4_injOn {G : Type*} [AddCommGroup G] {N : ℕ}
    {A₁ : Finset G} {φ : G → ZMod N}
    (hiso : IsAddFreimanIso 8 (A₁ : Set G) ((A₁.image φ) : Set (ZMod N)) φ) :
    Set.InjOn (liftDiff4 A₁ φ)
      (((A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ) : Finset (ZMod N)) :
        Set (ZMod N)) := by
  intro x hx y hy hxy
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, rfl⟩ :=
    exists_rep4_of_mem_add_sub_add (Finset.mem_coe.mp hx)
  obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, b₄, hb₄, rfl⟩ :=
    exists_rep4_of_mem_add_sub_add (Finset.mem_coe.mp hy)
  rw [liftDiff4_eq_of_rep hiso ha₁ ha₂ ha₃ ha₄,
    liftDiff4_eq_of_rep hiso hb₁ hb₂ hb₃ hb₄] at hxy
  have hG : a₁ + a₂ + b₃ + b₄ = b₁ + b₂ + a₃ + a₄ := by
    rw [← sub_eq_zero] at hxy ⊢
    rw [show (a₁ + a₂ + b₃ + b₄) - (b₁ + b₂ + a₃ + a₄) =
        (a₁ + a₂ - (a₃ + a₄)) - (b₁ + b₂ - (b₃ + b₄)) by abel]
    exact hxy
  have h4eq := isAddFreimanIso_fin_sum_eq hiso (by decide : 4 ≤ 8)
    ![a₁, a₂, b₃, b₄] ![b₁, b₂, a₃, a₄]
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_assoc] at h4eq
  have hZ := h4eq.mpr (by simpa [add_assoc] using hG)
  rw [← sub_eq_zero]
  rw [show ((φ a₁ + φ a₂ - (φ a₃ + φ a₄)) - (φ b₁ + φ b₂ - (φ b₃ + φ b₄))) =
      (φ a₁ + φ a₂ + φ b₃ + φ b₄) - (φ b₁ + φ b₂ + φ a₃ + φ a₄) by abel, sub_eq_zero]
  simpa [add_assoc] using hZ

private lemma liftDiff4_zero {G : Type*} [AddCommGroup G] {N : ℕ}
    {A₁ : Finset G} {φ : G → ZMod N} (hA₁ : A₁.Nonempty)
    (hiso : IsAddFreimanIso 8 (A₁ : Set G) ((A₁.image φ) : Set (ZMod N)) φ) :
    liftDiff4 A₁ φ 0 = 0 := by
  obtain ⟨a₀, ha₀⟩ := hA₁
  rw [← sub_self (φ a₀ + φ a₀), liftDiff4_eq_of_rep hiso ha₀ ha₀ ha₀ ha₀, sub_self]

private lemma neg_mem_add_sub_add {G : Type*} [AddCommGroup G] [DecidableEq G] {B : Finset G}
    {x : G} (hx : x ∈ (B + B) - (B + B)) : -x ∈ (B + B) - (B + B) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hx
  rw [neg_sub]
  exact Finset.sub_mem_sub hv hu

private lemma liftDiff4_neg {G : Type*} [AddCommGroup G] {N : ℕ}
    {A₁ : Finset G} {φ : G → ZMod N}
    (hiso : IsAddFreimanIso 8 (A₁ : Set G) ((A₁.image φ) : Set (ZMod N)) φ)
    {x : ZMod N} (hx : x ∈ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ)) :
    liftDiff4 A₁ φ (-x) = -liftDiff4 A₁ φ x := by
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, rfl⟩ := exists_rep4_of_mem_add_sub_add hx
  rw [neg_sub, liftDiff4_eq_of_rep hiso ha₃ ha₄ ha₁ ha₂,
    liftDiff4_eq_of_rep hiso ha₁ ha₂ ha₃ ha₄, neg_sub]

private lemma liftDiff4_add {G : Type*} [AddCommGroup G] {N : ℕ}
    {A₁ : Finset G} {φ : G → ZMod N}
    (hiso : IsAddFreimanIso 8 (A₁ : Set G) ((A₁.image φ) : Set (ZMod N)) φ)
    {x y : ZMod N} (hx : x ∈ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ))
    (hy : y ∈ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ))
    (hxy : x + y ∈ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ)) :
    liftDiff4 A₁ φ (x + y) = liftDiff4 A₁ φ x + liftDiff4 A₁ φ y := by
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, rfl⟩ := exists_rep4_of_mem_add_sub_add hx
  obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, b₄, hb₄, rfl⟩ := exists_rep4_of_mem_add_sub_add hy
  obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, hceq⟩ := exists_rep4_of_mem_add_sub_add hxy
  rw [liftDiff4_eq_of_rep hiso ha₁ ha₂ ha₃ ha₄, liftDiff4_eq_of_rep hiso hb₁ hb₂ hb₃ hb₄,
    ← hceq, liftDiff4_eq_of_rep hiso hc₁ hc₂ hc₃ hc₄]
  have h6eq := isAddFreimanIso_fin_sum_eq hiso (by decide : 6 ≤ 8)
    ![c₁, c₂, a₃, a₄, b₃, b₄] ![a₁, a₂, b₁, b₂, c₃, c₄]
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
  simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_assoc] at h6eq
  rw [← sub_eq_zero, show (c₁ + c₂ - (c₃ + c₄)) - ((a₁ + a₂ - (a₃ + a₄)) +
      (b₁ + b₂ - (b₃ + b₄))) = (c₁ + c₂ + a₃ + a₄ + b₃ + b₄) -
      (a₁ + a₂ + b₁ + b₂ + c₃ + c₄) by abel, sub_eq_zero]
  simpa [add_assoc] using h6eq.mp (by simpa [add_assoc] using (by linear_combination hceq :
    φ c₁ + φ c₂ + φ a₃ + φ a₄ + φ b₃ + φ b₄ = φ a₁ + φ a₂ + φ b₁ + φ b₂ + φ c₃ + φ c₄))

private lemma cp_eval_single {H : Type*} [AddCommGroup H]
    (P : CenteredProgression H) (j₀ : Fin P.dim) (s : ℤ) :
    P.eval (Pi.single j₀ s) = s • P.step j₀ := by
  rw [CenteredProgression.eval_def,
    Finset.sum_eq_single j₀ (fun b _ hb => by simp [hb]) (fun h => absurd (mem_univ j₀) h)]
  simp

private lemma liftDiff4_eval_centeredProgression {G : Type*} [AddCommGroup G] {N : ℕ}
    {A₁ : Finset G} {φ : G → ZMod N} (hA₁ : A₁.Nonempty)
    (hiso : IsAddFreimanIso 8 (A₁ : Set G) ((A₁.image φ) : Set (ZMod N)) φ)
    (Q : CenteredProgression (ZMod N))
    (hQsub : Q.toFinset ⊆ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ))
    {ℓ : Fin Q.dim → ℤ} (hℓ : ℓ ∈ Q.box) :
    liftDiff4 A₁ φ (Q.eval ℓ) =
      (⟨Q.dim, fun j => liftDiff4 A₁ φ (Q.step j), Q.length⟩ : CenteredProgression G).eval ℓ := by
  let Q_G : CenteredProgression G := ⟨Q.dim, fun j => liftDiff4 A₁ φ (Q.step j), Q.length⟩
  have hmain : ∀ n : ℕ, ∀ ℓ : Fin Q.dim → ℤ, ℓ ∈ Q.box →
      (∑ j : Fin Q.dim, (ℓ j).natAbs) = n → liftDiff4 A₁ φ (Q.eval ℓ) = Q_G.eval ℓ := by
    intro n
    induction n with
    | zero =>
      intro ℓ _ hsum
      have h0 : ℓ = 0 := funext fun j =>
        Int.natAbs_eq_zero.mp (Finset.sum_eq_zero_iff.mp hsum j (mem_univ j))
      rw [h0, CenteredProgression.eval_zero, CenteredProgression.eval_zero]
      exact liftDiff4_zero hA₁ hiso
    | succ n ih =>
      intro ℓ hℓ hsum
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin Q.dim, ℓ j₀ ≠ 0 := by
        by_contra h0; push Not at h0; simp [h0] at hsum
      let s : ℤ := if 0 < ℓ j₀ then 1 else -1
      let ℓ' : Fin Q.dim → ℤ := ℓ - Pi.single j₀ s
      have hℓ'_j₀ : (ℓ' j₀).natAbs + 1 = (ℓ j₀).natAbs ∧ |ℓ' j₀| ≤ (Q.length j₀ : ℤ) := by
        have hbd := abs_le.mp (CenteredProgression.mem_box.mp hℓ j₀)
        dsimp [ℓ', s]
        split_ifs with hpos
        · simp only [Pi.single_eq_same]; rw [abs_of_nonneg (by omega)]; exact ⟨by omega, by omega⟩
        · have hneg : ℓ j₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hj₀
          simp only [Pi.single_eq_same, sub_neg_eq_add]
          rw [abs_of_nonpos (by omega)]
          exact ⟨by omega, by omega⟩
      have hℓ'_box : ℓ' ∈ Q.box := CenteredProgression.mem_box.mpr fun j => by
        by_cases hj : j = j₀
        · subst hj; exact hℓ'_j₀.2
        · simpa [ℓ', hj] using CenteredProgression.mem_box.mp hℓ j
      have hsum' : ∑ j : Fin Q.dim, (ℓ' j).natAbs = n := by
        have h1 := (Finset.add_sum_erase univ (fun j => (ℓ j).natAbs) (mem_univ j₀)).symm
        have h2 := (Finset.add_sum_erase univ (fun j => (ℓ' j).natAbs) (mem_univ j₀)).symm
        have hrest : ∑ j ∈ univ.erase j₀, (ℓ' j).natAbs = ∑ j ∈ univ.erase j₀, (ℓ j).natAbs :=
          Finset.sum_congr rfl fun j hj => by simp [ℓ', (mem_erase.mp hj).1]
        omega
      have h1_mem : Q.step j₀ ∈ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ) := by
        have hj0_len : (1 : ℤ) ≤ (Q.length j₀ : ℤ) := by
          have := abs_le.mp (CenteredProgression.mem_box.mp hℓ j₀); omega
        have hev : Q.eval (Pi.single j₀ 1) = Q.step j₀ := by simpa using cp_eval_single Q j₀ 1
        exact hQsub (hev ▸ CenteredProgression.eval_mem_toFinset fun j => by
          by_cases hj : j = j₀ <;> simp [hj, hj0_len])
      have hs_mem : s • Q.step j₀ ∈ (A₁.image φ + A₁.image φ) - (A₁.image φ + A₁.image φ) := by
        dsimp [s]; split_ifs <;> [simpa using h1_mem; simpa using neg_mem_add_sub_add h1_mem]
      have hlifts : liftDiff4 A₁ φ (s • Q.step j₀) = s • Q_G.step j₀ := by
        dsimp [s]; split_ifs <;> [simp [Q_G]; simpa [Q_G] using liftDiff4_neg hiso h1_mem]
      have hℓ_split : ℓ = ℓ' + Pi.single j₀ s := by simp [ℓ']
      have hℓ_mem := hQsub (CenteredProgression.eval_mem_toFinset
        (CenteredProgression.mem_box.mp hℓ))
      have hℓ'_mem := hQsub (CenteredProgression.eval_mem_toFinset
        (CenteredProgression.mem_box.mp hℓ'_box))
      rw [show Q.eval ℓ = Q.eval ℓ' + s • Q.step j₀ by
        conv_lhs => rw [hℓ_split, CenteredProgression.eval_add, cp_eval_single]] at hℓ_mem ⊢
      rw [liftDiff4_add hiso hℓ'_mem hs_mem hℓ_mem, ih ℓ' hℓ'_box hsum', hlifts,
        show Q_G.eval ℓ = Q_G.eval ℓ' + s • Q_G.step j₀ by
          conv_lhs => rw [hℓ_split, CenteredProgression.eval_add, cp_eval_single]]
  exact hmain _ ℓ hℓ rfl

private lemma bohr_prod_lower_bound (r₀ g : ℕ) (hr₀ : 1 ≤ r₀) (hg : g + 1 ≤ r₀) :
    (1 / (3 * (r₀ : ℝ))) * (1 / (8 * (r₀ : ℝ))) ^ r₀ ≤
      (1 / (3 * ((g : ℝ) + 1))) *
        (min (1 / (3 * ((g : ℝ) + 1))) (Real.sqrt 2 / (2 * Real.pi * ((g : ℝ) + 1)))) ^ g := by
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr hr₀
  have hg_le : (g : ℝ) + 1 ≤ (r₀ : ℝ) := by exact_mod_cast hg
  have h3g_pos : 0 < 3 * ((g : ℝ) + 1) := by positivity
  have h8r_pos : 0 < 8 * (r₀ : ℝ) := by linarith
  have h2pig_pos : 0 < 2 * Real.pi * ((g : ℝ) + 1) := by positivity
  have hδ : 1 / (3 * (r₀ : ℝ)) ≤ 1 / (3 * ((g : ℝ) + 1)) :=
    div_le_div_of_nonneg_left zero_le_one h3g_pos (by linarith)
  have hη_left : 1 / (8 * (r₀ : ℝ)) ≤ 1 / (3 * ((g : ℝ) + 1)) :=
    div_le_div_of_nonneg_left zero_le_one h3g_pos (by linarith)
  have hη_right : 1 / (8 * (r₀ : ℝ)) ≤ Real.sqrt 2 / (2 * Real.pi * ((g : ℝ) + 1)) := by
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have h2pi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    rw [div_le_div_iff₀ h8r_pos h2pig_pos]
    nlinarith [Real.pi_pos]
  have h8r_inv_nn : 0 ≤ 1 / (8 * (r₀ : ℝ)) := div_nonneg zero_le_one h8r_pos.le
  have hη_pow := (pow_le_pow_of_le_one h8r_inv_nn (by rw [div_le_one h8r_pos]; linarith)
    (Nat.le_of_succ_le hg)).trans (pow_le_pow_left₀ h8r_inv_nn (le_min hη_left hη_right) g)
  exact mul_le_mul hδ hη_pow (pow_nonneg h8r_inv_nn r₀) (div_nonneg zero_le_one h3g_pos.le)

/-- Bogolyubov-to-GAP lemma in torsion-free abelian groups: for any nonempty `F : Finset G`
with `#(F + F) ≤ K * #F` (`1 ≤ K`), there is a proper centered progression `P` with
`P.dim ≤ freimanSpectrumBound K`, `P.toFinset ⊆ (F + F) - (F + F)`, and
`(#F : ℝ) / (8 * freimanCoverBound K) ≤ #P.toFinset`. -/
theorem exists_proper_centeredProgression_subset_add_sub_add
    {G : Type*} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G]
    {F : Finset G} (hF : F.Nonempty) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : (#(F + F) : ℝ) ≤ K * (#F : ℝ)) :
    ∃ P : CenteredProgression G,
      P.dim ≤ freimanSpectrumBound K ∧
      P.IsProper ∧
      P.toFinset ⊆ (F + F) - (F + F) ∧
      (#F : ℝ) / (8 * (freimanCoverBound K : ℝ)) ≤ (#P.toFinset : ℝ) := by
  have hPR_real : (#(8 • F - 8 • F) : ℝ) ≤ K ^ 16 * (#F : ℝ) := by
    have h1 : ((#(8 • F - 8 • F) : ℕ) : ℝ) ≤
        (((#(F + F) / #F : ℚ≥0) ^ 16 * (#F : ℚ≥0) : ℚ≥0) : ℝ) := by
      exact_mod_cast pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hF F 8 8
    have hF_pos : (0 : ℝ) < (#F : ℝ) := Nat.cast_pos.mpr hF.card_pos
    push_cast at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hF_pos).mpr hK) 16) (by positivity))
  let N : ℕ := 2 * #(8 • F - 8 • F)
  have hN_ne : NeZero N := ⟨by
    have := ((hF.nsmul (n := 8)).sub (hF.nsmul (n := 8))).card_pos
    omega⟩
  have hN_ub : (N : ℝ) ≤ 2 * K ^ 16 * (#F : ℝ) := by
    dsimp only [N]
    push_cast
    linarith
  obtain ⟨A₁, φ, hA₁_sub, hF_card, hiso⟩ :=
    Finset.exists_isAddFreimanIso_zmod hF (by decide : 1 ≤ 8) (Nat.le_succ N)
  let B₁ := A₁.image φ
  have hA₁_ne : A₁.Nonempty := card_pos.mp (by have := hF.card_pos; omega)
  have hB₁_ne : B₁.Nonempty := hA₁_ne.image φ
  have hB₁_card : #B₁ = #A₁ := card_image_of_injOn hiso.bijOn.injOn
  have hα_lb : 1 / (16 * K ^ 16) ≤ (#B₁ : ℝ) / (Fintype.card (ZMod N) : ℝ) := by
    rw [ZMod.card N, div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (NeZero.pos N)), one_mul]
    exact hN_ub.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hB₁_card ▸ hF_card :
      (#F : ℝ) ≤ 8 * (#B₁ : ℝ)) (by positivity)).trans_eq (by ring))
  let Γ := AddChar.bogolyubovSpectrum B₁
  obtain ⟨hΓ_card, _, hbohr_sub⟩ := AddChar.bogolyubov hB₁_ne
  let r₀ := freimanSpectrumBound K
  have hr₀_ge : (#Γ : ℝ) + 1 ≤ (r₀ : ℝ) := by
    have h16_pos : (0 : ℝ) < 1 / (16 * K ^ 16) := by positivity
    have h1 : (#Γ : ℝ) + 1 ≤ 2 / (1 / (16 * K ^ 16)) ^ 2 := hΓ_card.trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos h16_pos)
        (pow_le_pow_left₀ h16_pos.le hα_lb 2))
    rw [show (2 : ℝ) / (1 / (16 * K ^ 16)) ^ 2 = 512 * K ^ 32 by
      rw [one_div, inv_pow, div_inv_eq_mul, mul_pow]; ring] at h1
    rw [show r₀ = Nat.ceil (512 * (max 1 K) ^ 32) from
      AddCommGroup.freimanSpectrumBound_def K, max_eq_right hK1]
    exact h1.trans (Nat.le_ceil _)
  have hΓ_add1_le : #Γ + 1 ≤ r₀ := by exact_mod_cast hr₀_ge
  have hr₀_pos : 1 ≤ r₀ := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hΓ_add1_le
  obtain ⟨Q, hQ_dim, hQ_prop, hQ_bohr, hQ_card_vol, hQ_lb⟩ :=
    AddChar.exists_centeredProgression_subset_bohrFinset Γ (Real.sqrt_pos.mpr two_pos)
  have hQ_sub : Q.toFinset ⊆ (B₁ + B₁) - (B₁ + B₁) := hQ_bohr.trans hbohr_sub
  let c₁ := freimanCoverBound K
  have hc₁_real : (c₁ : ℝ) = 3 * (r₀ : ℝ) * (8 * (r₀ : ℝ)) ^ r₀ := by
    dsimp only [c₁, r₀]
    rw [AddCommGroup.freimanCoverBound_def]
    push_cast
    ring
  have hN_le_Q : (N : ℝ) ≤ (c₁ : ℝ) * (#Q.toFinset : ℝ) := by
    have hr₀_real : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr hr₀_pos
    have hprod_lb : (N : ℝ) * ((1 / (3 * (r₀ : ℝ))) * (1 / (8 * (r₀ : ℝ))) ^ r₀) ≤
        (#Q.toFinset : ℝ) :=
      ((mul_le_mul_of_nonneg_left (bohr_prod_lower_bound r₀ #Γ hr₀_pos hΓ_add1_le)
        (Nat.cast_nonneg N)).trans_eq (by ring)).trans hQ_lb
    rw [show (N : ℝ) = (c₁ : ℝ) * ((N : ℝ) * ((1 / (3 * (r₀ : ℝ))) *
        (1 / (8 * (r₀ : ℝ))) ^ r₀)) by rw [hc₁_real, div_pow, one_pow, mul_pow]; field_simp]
    exact mul_le_mul_of_nonneg_left hprod_lb (by rw [hc₁_real]; positivity)
  let P : CenteredProgression G := ⟨Q.dim, fun j => liftDiff4 A₁ φ (Q.step j), Q.length⟩
  have hP_prop : P.IsProper := by
    rw [CenteredProgression.isProper_def]
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heval
    have hℓ₁' : ℓ₁ ∈ Q.box := by
      simpa [CenteredProgression.mem_box] using Finset.mem_coe.mp hℓ₁
    have hℓ₂' : ℓ₂ ∈ Q.box := by
      simpa [CenteredProgression.mem_box] using Finset.mem_coe.mp hℓ₂
    have h1 : liftDiff4 A₁ φ (Q.eval ℓ₁) = P.eval ℓ₁ :=
      liftDiff4_eval_centeredProgression hA₁_ne hiso Q hQ_sub hℓ₁'
    have h2 : liftDiff4 A₁ φ (Q.eval ℓ₂) = P.eval ℓ₂ :=
      liftDiff4_eval_centeredProgression hA₁_ne hiso Q hQ_sub hℓ₂'
    have hQ1 : Q.eval ℓ₁ ∈ (B₁ + B₁) - (B₁ + B₁) :=
      hQ_sub (CenteredProgression.eval_mem_toFinset (CenteredProgression.mem_box.mp hℓ₁'))
    have hQ2 : Q.eval ℓ₂ ∈ (B₁ + B₁) - (B₁ + B₁) :=
      hQ_sub (CenteredProgression.eval_mem_toFinset (CenteredProgression.mem_box.mp hℓ₂'))
    have heq_Z : Q.eval ℓ₁ = Q.eval ℓ₂ :=
      liftDiff4_injOn hiso (Finset.mem_coe.mpr hQ1) (Finset.mem_coe.mpr hQ2)
        (h1.trans (heval.trans h2.symm))
    rw [CenteredProgression.isProper_def] at hQ_prop
    exact hQ_prop (Finset.mem_coe.mpr hℓ₁') (Finset.mem_coe.mpr hℓ₂') heq_Z
  have hP_sub : P.toFinset ⊆ (F + F) - (F + F) := by
    intro y hy
    obtain ⟨ℓ, hℓ, rfl⟩ := CenteredProgression.mem_toFinset.mp hy
    have hℓ' : ℓ ∈ Q.box := CenteredProgression.mem_box.mpr hℓ
    rw [← liftDiff4_eval_centeredProgression hA₁_ne hiso Q hQ_sub hℓ']
    have hQmem : Q.eval ℓ ∈ (B₁ + B₁) - (B₁ + B₁) :=
      hQ_sub (CenteredProgression.eval_mem_toFinset hℓ)
    obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, hrep⟩ := exists_rep4_of_mem_add_sub_add hQmem
    rw [← hrep, liftDiff4_eq_of_rep hiso ha₁ ha₂ ha₃ ha₄]
    exact Finset.sub_mem_sub
      (Finset.add_mem_add (hA₁_sub ha₁) (hA₁_sub ha₂))
      (Finset.add_mem_add (hA₁_sub ha₃) (hA₁_sub ha₄))
  have hP_card_eq : #P.toFinset = #Q.toFinset := by
    rw [hP_prop.card_toFinset_eq_volume, hQ_card_vol,
      CenteredProgression.volume_def, CenteredProgression.volume_def]
  have hB₁_le_N : (#B₁ : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_univ B₁).trans_eq (ZMod.card N)
  have hc₁_pos : (0 : ℝ) < 8 * (c₁ : ℝ) := by
    rw [hc₁_real]
    have hr₀_real : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr hr₀_pos
    positivity
  have hF_lb : (#F : ℝ) / (8 * (c₁ : ℝ)) ≤ (#P.toFinset : ℝ) := by
    rw [div_le_iff₀ hc₁_pos, hP_card_eq]
    calc
      (#F : ℝ) ≤ 8 * (#A₁ : ℝ) := by exact_mod_cast hF_card
      _ = 8 * (#B₁ : ℝ) := by rw [hB₁_card]
      _ ≤ 8 * (N : ℝ) := mul_le_mul_of_nonneg_left hB₁_le_N (by norm_num)
      _ ≤ 8 * ((c₁ : ℝ) * (#Q.toFinset : ℝ)) := mul_le_mul_of_nonneg_left hN_le_Q (by norm_num)
      _ = (#Q.toFinset : ℝ) * (8 * (c₁ : ℝ)) := by ring
  exact ⟨P, hQ_dim ▸ hΓ_add1_le, hP_prop, hP_sub, hF_lb⟩

end BogolyubovToGAP

/-! ## Step 4: Main Long-Range Inverse Theorem -/

section MainTheorem

private lemma exists_translates_cover_dilate_two {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P : CenteredProgression G) :
    ∃ S : Finset G, S ⊆ P.toFinset ∧ #S ≤ 3 ^ P.dim ∧ (P.dilate 2).toFinset ⊆ S + P.toFinset := by
  let signs : Finset (Fin P.dim → ℤ) := Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ)
  let S : Finset G := signs.image fun s => P.eval fun j => s j * (P.length j : ℤ)
  refine ⟨S, fun y hy => ?_, Finset.card_image_le.trans (by rw [Fintype.card_piFinset]; simp),
    fun x hx => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    refine CenteredProgression.eval_mem_toFinset fun j => ?_
    have hsj := Fintype.mem_piFinset.mp hs j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsj
    rcases hsj with h | h | h <;> simp [h]
  · obtain ⟨ℓ, hℓ, rfl⟩ := CenteredProgression.mem_toFinset.mp hx
    let s : Fin P.dim → ℤ := fun j =>
      if (P.length j : ℤ) < ℓ j then 1 else if ℓ j < -(P.length j : ℤ) then -1 else 0
    let r : Fin P.dim → ℤ := fun j => ℓ j - s j * (P.length j : ℤ)
    have hs_mem : s ∈ signs := Fintype.mem_piFinset.mpr fun j => by
      dsimp only [s]; split_ifs <;> simp
    have hr_le : ∀ j : Fin P.dim, |r j| ≤ (P.length j : ℤ) := fun j => by
      have hj : |ℓ j| ≤ ((2 * P.length j : ℕ) : ℤ) := hℓ j
      push_cast at hj; rw [abs_le] at hj ⊢; dsimp only [r, s]
      split_ifs <;> constructor <;> linarith
    have heq : (P.dilate 2).eval ℓ = P.eval (fun j => s j * (P.length j : ℤ)) + P.eval r := by
      rw [CenteredProgression.dilate_eval, ← P.eval_add]
      congr 1; ext j
      change ℓ j = s j * (P.length j : ℤ) + (ℓ j - s j * (P.length j : ℤ))
      ring
    rw [heq]
    exact Finset.mem_add.mpr ⟨_, Finset.mem_image_of_mem _ hs_mem, _, P.eval_mem_toFinset hr_le, rfl⟩

private lemma exists_dyadic_doubling {J : ℕ} (hJ : 1 ≤ J) {a : ℕ → ℝ}
    (_ha0 : 0 < a 0) {K : ℝ} (hK : 0 < K) (haJ : a J ≤ K ^ J * a 0) :
    ∃ j < J, a (j + 1) ≤ K * a j := by
  by_contra hnone
  push Not at hnone
  have hgrow : ∀ t ≤ J, K ^ t * a 0 ≤ a t ∧ (1 ≤ t → K ^ t * a 0 < a t) := fun t => by
    induction t with
    | zero => intro _; exact ⟨by simp, fun h => by omega⟩
    | succ t ih =>
      intro ht
      have hlt : K ^ (t + 1) * a 0 < a (t + 1) := by
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left (ih (by omega)).1 hK.le).trans_lt (hnone t (by omega))
      exact ⟨hlt.le, fun _ => hlt⟩
  exact not_lt_of_ge haJ ((hgrow J le_rfl).2 hJ)

private lemma exists_symm_subset_of_doubling {A' : Finset ℝ} (hA' : A'.Nonempty)
    {K : ℝ} (hKpos : 0 < K) (hK : (#(A' + A') : ℝ) ≤ K * (#A' : ℝ)) :
    ∃ (s₀ : ℝ) (F : Finset ℝ),
      F ⊆ A' ∧ F.Nonempty ∧ (∀ a ∈ F, s₀ - a ∈ F) ∧
      (#A' : ℝ) / K ≤ (#F : ℝ) := by
  have hfib : #(A' ×ˢ A') = ∑ s ∈ A' + A', #((A' ×ˢ A').filter fun p => p.1 + p.2 = s) :=
    Finset.card_eq_sum_card_fiberwise fun p hp =>
      Finset.mem_add.mpr ⟨p.1, (Finset.mem_product.mp hp).1, p.2, (Finset.mem_product.mp hp).2, rfl⟩
  obtain ⟨s₀, _, hs₀_max⟩ := Finset.exists_max_image (A' + A')
    (fun s => #((A' ×ˢ A').filter fun p => p.1 + p.2 = s)) (hA'.add hA')
  let F : Finset ℝ := A'.filter fun a => s₀ - a ∈ A'
  have hF_card : #F = #((A' ×ˢ A').filter fun p => p.1 + p.2 = s₀) := by
    refine Finset.card_bij (fun a _ => (a, s₀ - a)) ?_ ?_ ?_
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha'.1, ha'.2⟩, by ring⟩
    · intro a₁ _ a₂ _ heq
      exact (Prod.ext_iff.mp heq).1
    · rintro ⟨a₁, a₂⟩ hp
      have hp' := Finset.mem_filter.mp hp
      have hprod := Finset.mem_product.mp hp'.1
      have ha₂ : a₂ = s₀ - a₁ := eq_sub_of_add_eq' hp'.2
      refine ⟨a₁, Finset.mem_filter.mpr ⟨hprod.1, ha₂ ▸ hprod.2⟩, Prod.ext rfl ha₂.symm⟩
  have hprod_le : (#A' : ℝ) ^ 2 ≤ (#(A' + A') : ℝ) * (#F : ℝ) := by
    have hnat : #A' * #A' ≤ #(A' + A') * #F := by
      rw [← Finset.card_product, hfib, hF_card]
      calc
        ∑ s ∈ A' + A', #((A' ×ˢ A').filter fun p => p.1 + p.2 = s)
            ≤ ∑ _s ∈ A' + A', #((A' ×ˢ A').filter fun p => p.1 + p.2 = s₀) :=
              Finset.sum_le_sum hs₀_max
        _ = #(A' + A') * #((A' ×ˢ A').filter fun p => p.1 + p.2 = s₀) := by simp
    exact_mod_cast (by simpa [sq] using hnat : (#A') ^ 2 ≤ #(A' + A') * #F)
  have hA'_pos : (0 : ℝ) < (#A' : ℝ) := Nat.cast_pos.mpr hA'.card_pos
  have hF_lb : (#A' : ℝ) / K ≤ (#F : ℝ) := by
    rw [div_le_iff₀ hKpos]
    have hmul : (#A' : ℝ) * (#A' : ℝ) ≤ (#A' : ℝ) * (K * (#F : ℝ)) := by
      calc
        (#A' : ℝ) * (#A' : ℝ) = (#A' : ℝ) ^ 2 := by ring
        _ ≤ (#(A' + A') : ℝ) * (#F : ℝ) := hprod_le
        _ ≤ (K * (#A' : ℝ)) * (#F : ℝ) :=
            mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)
        _ = (#A' : ℝ) * (K * (#F : ℝ)) := by ring
    exact (le_of_mul_le_mul_left hmul hA'_pos).trans_eq (mul_comm K (#F : ℝ))
  have hF_ne : F.Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
    exact (div_pos hA'_pos hKpos).trans_le hF_lb
  refine ⟨s₀, F, Finset.filter_subset _ _, hF_ne, fun a ha => ?_, hF_lb⟩
  have ha' := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨ha'.2, by simpa [sub_sub_cancel] using ha'.1⟩

private lemma sum_fin_mem_iterSum {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A₂ : Finset G} : ∀ {m : ℕ} {f : Fin m → G},
      (∀ i, f i ∈ Finset.iterSum 2 A₂) → (∑ i : Fin m, f i) ∈ Finset.iterSum (2 * m) A₂
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    rw [Fin.sum_univ_succ, Nat.mul_succ, add_comm (2 * m) 2, Finset.iterSum_add]
    exact Finset.mem_add.mpr ⟨f 0, hf 0, ∑ i : Fin m, f i.succ,
      sum_fin_mem_iterSum fun i => hf i.succ, rfl⟩

private lemma adjoin_steps_centeredProgression {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P : CenteredProgression G) {m : ℕ} (b c : Fin m → G)
    {A₂ : Finset G} (hb : ∀ i, b i ∈ A₂) (hc : ∀ i, c i ∈ A₂)
    {t₀ : G} (htP : ∀ p ∈ P.toFinset, t₀ + p ∈ A₂) :
    ∃ (P' : CenteredProgression G) (x₁ : G),
      P'.dim = m + P.dim ∧
      (∀ i : Fin m, ∀ p ∈ P.toFinset, (b i - c i) + p ∈ P'.toFinset) ∧
      (∀ p ∈ P.toFinset, p ∈ P'.toFinset) ∧
      (∀ y ∈ P'.toFinset, x₁ + y ∈ Finset.iterSum (2 * m + 1) A₂) := by
  let P' : CenteredProgression G :=
    ⟨m + P.dim, Fin.append (fun i : Fin m => b i - c i) P.step,
      Fin.append (fun _ : Fin m => 1) P.length⟩
  let x₁ : G := t₀ + ∑ i : Fin m, (b i + c i)
  refine ⟨P', x₁, rfl, ?_, ?_, ?_⟩
  · intro i p hp
    obtain ⟨ℓ_p, hℓ_p, rfl⟩ := CenteredProgression.mem_toFinset.mp hp
    let ℓ : Fin (m + P.dim) → ℤ := Fin.append (fun j => if j = i then 1 else 0) ℓ_p
    refine CenteredProgression.mem_toFinset.mpr ⟨ℓ, fun k => ?_, ?_⟩
    · induction k using Fin.addCases with
      | left j => simp only [ℓ, P', Fin.append_left]; split_ifs <;> norm_num
      | right r => simpa [ℓ, P'] using hℓ_p r
    · rw [CenteredProgression.eval_def]
      change ∑ k : Fin (m + P.dim), ℓ k • P'.step k = (b i - c i) + P.eval ℓ_p
      rw [Fin.sum_univ_add]
      have hleft : ∑ j : Fin m, ℓ (Fin.castAdd P.dim j) • P'.step (Fin.castAdd P.dim j) =
          b i - c i := by
        have hterm : ∑ j : Fin m, ℓ (Fin.castAdd P.dim j) • P'.step (Fin.castAdd P.dim j) =
            ∑ j : Fin m, if j = i then (b i - c i) else 0 := Finset.sum_congr rfl fun j _ => by
          simp only [ℓ, P', Fin.append_left]
          by_cases hj : j = i <;> simp [hj]
        rw [hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h => absurd (mem_univ i) h]
      have hright : ∑ r : Fin P.dim, ℓ (Fin.natAdd m r) • P'.step (Fin.natAdd m r) =
          P.eval ℓ_p := by
        rw [CenteredProgression.eval_def]
        exact Finset.sum_congr rfl fun r _ => by simp [ℓ, P']
      rw [hleft, hright]
  · intro p hp
    obtain ⟨ℓ_p, hℓ_p, rfl⟩ := CenteredProgression.mem_toFinset.mp hp
    let ℓ : Fin (m + P.dim) → ℤ := Fin.append (fun _ => 0) ℓ_p
    refine CenteredProgression.mem_toFinset.mpr ⟨ℓ, fun k => ?_, ?_⟩
    · induction k using Fin.addCases with
      | left j => simp [ℓ, P']
      | right r => simpa [ℓ, P'] using hℓ_p r
    · rw [CenteredProgression.eval_def]
      change ∑ k : Fin (m + P.dim), ℓ k • P'.step k = P.eval ℓ_p
      rw [Fin.sum_univ_add]
      have hleft : ∑ j : Fin m, ℓ (Fin.castAdd P.dim j) • P'.step (Fin.castAdd P.dim j) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [ℓ, P']
      have hright : ∑ r : Fin P.dim, ℓ (Fin.natAdd m r) • P'.step (Fin.natAdd m r) =
          P.eval ℓ_p := by
        rw [CenteredProgression.eval_def]
        exact Finset.sum_congr rfl fun r _ => by simp [ℓ, P']
      rw [hleft, zero_add, hright]
  · intro y hy
    obtain ⟨ℓ, hℓ, rfl⟩ := CenteredProgression.mem_toFinset.mp hy
    let ε : Fin m → ℤ := fun i => ℓ (Fin.castAdd P.dim i)
    let ℓ_p : Fin P.dim → ℤ := fun r => ℓ (Fin.natAdd m r)
    have hε : ∀ i, |ε i| ≤ 1 := fun i => by
      simpa [ε, P'] using hℓ (Fin.castAdd P.dim i)
    have hℓ_p : ∀ r, |ℓ_p r| ≤ (P.length r : ℤ) := fun r => by
      simpa [ℓ_p, P'] using hℓ (Fin.natAdd m r)
    let p : G := P.eval ℓ_p
    have hp_mem : p ∈ P.toFinset := CenteredProgression.eval_mem_toFinset hℓ_p
    have hsplit : P'.eval ℓ = (∑ i : Fin m, ε i • (b i - c i)) + p := by
      rw [CenteredProgression.eval_def]
      change ∑ k : Fin (m + P.dim), ℓ k • P'.step k = _
      rw [Fin.sum_univ_add]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by simp [ε, P']
      · dsimp only [p]
        rw [CenteredProgression.eval_def]
        exact Finset.sum_congr rfl fun r _ => by simp [ℓ_p, P']
    have hx_eq : x₁ + P'.eval ℓ =
        (t₀ + p) + ∑ i : Fin m, ((b i + c i) + ε i • (b i - c i)) := by
      dsimp only [x₁]
      rw [hsplit]
      simp only [Finset.sum_add_distrib]
      abel
    rw [hx_eq, add_comm (2 * m) 1, Finset.iterSum_add, Finset.iterSum_one]
    refine Finset.mem_add.mpr ⟨t₀ + p, htP p hp_mem, ∑ i : Fin m, ((b i + c i) + ε i • (b i - c i)),
      sum_fin_mem_iterSum fun i => ?_, rfl⟩
    have hε_cases : ε i = -1 ∨ ε i = 0 ∨ ε i = 1 := by
      have := abs_le.mp (hε i); omega
    rw [Finset.iterSum_succ, Finset.iterSum_one]
    rcases hε_cases with h | h | h
    · rw [h, neg_one_zsmul]
      have heq : b i + c i + -(b i - c i) = c i + c i := by abel
      rw [heq]
      exact Finset.mem_add.mpr ⟨c i, hc i, c i, hc i, rfl⟩
    · rw [h, zero_zsmul, add_zero]
      exact Finset.mem_add.mpr ⟨b i, hb i, c i, hc i, rfl⟩
    · rw [h, one_zsmul]
      have heq : b i + c i + (b i - c i) = b i + b i := by abel
      rw [heq]
      exact Finset.mem_add.mpr ⟨b i, hb i, b i, hb i, rfl⟩

private lemma strip_small_coords {G : Type*} [AddCommGroup G]
    (Q : CenteredProgression G) (k : ℕ) (hk : 1 ≤ k) (hQ : Q.IsProper) :
    ∃ (r : ℕ) (Q' : CenteredProgression G),
      Q'.dim = r ∧
      r ≤ Q.dim ∧
      Q'.IsProper ∧
      (Q.shrinkDiv k).toFinset ⊆ Q'.toFinset ∧
      (#Q'.toFinset : ℝ) ≤ (3 : ℝ) ^ r * (k : ℝ) ^ (-(r : ℝ)) * (Q.volume : ℝ) := by
  let I : Finset (Fin Q.dim) := Finset.univ.filter fun j => k ≤ Q.length j
  let r : ℕ := #I
  let e : Fin r ≃ I := I.equivFin.symm
  let Q' : CenteredProgression G :=
    ⟨r, fun t => Q.step (e t).val, fun t => Q.length (e t).val / k⟩
  have hr_le : r ≤ Q.dim := (Finset.card_le_univ I).trans_eq (Fintype.card_fin Q.dim)
  have hQ'_prop : Q'.IsProper := by
    rw [CenteredProgression.isProper_def]
    intro m₁ hm₁ m₂ hm₂ heval
    have hm₁' := CenteredProgression.mem_box.mp hm₁
    have hm₂' := CenteredProgression.mem_box.mp hm₂
    let ℓ₁ : Fin Q.dim → ℤ := fun j => if hj : j ∈ I then m₁ (e.symm ⟨j, hj⟩) else 0
    let ℓ₂ : Fin Q.dim → ℤ := fun j => if hj : j ∈ I then m₂ (e.symm ⟨j, hj⟩) else 0
    have hℓ_bd : ∀ (m : Fin r → ℤ), (∀ t, |m t| ≤ (Q'.length t : ℤ)) →
        ∀ j : Fin Q.dim, |if hj : j ∈ I then m (e.symm ⟨j, hj⟩) else 0| ≤ (Q.length j : ℤ) := by
      intro m hm j
      by_cases hj : j ∈ I
      · simp only [hj, ↓reduceDIte]
        have h1 := hm (e.symm ⟨j, hj⟩)
        have hlen : Q'.length (e.symm ⟨j, hj⟩) = Q.length j / k := by
          dsimp only [Q']
          congr 2
          exact congr_arg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
        rw [hlen] at h1
        have hdiv : Q.length j / k ≤ Q.length j := Nat.div_le_self _ _
        exact h1.trans (by exact_mod_cast hdiv)
      · simp [hj]
    have hℓ₁_box : ℓ₁ ∈ Q.box := CenteredProgression.mem_box.mpr (hℓ_bd m₁ hm₁')
    have hℓ₂_box : ℓ₂ ∈ Q.box := CenteredProgression.mem_box.mpr (hℓ_bd m₂ hm₂')
    have hev_eq : ∀ (m : Fin r → ℤ),
        Q.eval (fun j => if hj : j ∈ I then m (e.symm ⟨j, hj⟩) else 0) = Q'.eval m := by
      intro m
      rw [CenteredProgression.eval_def, CenteredProgression.eval_def]
      calc
        ∑ j : Fin Q.dim, (if hj : j ∈ I then m (e.symm ⟨j, hj⟩) else 0) • Q.step j
            = ∑ j ∈ I, (if hj : j ∈ I then m (e.symm ⟨j, hj⟩) else 0) • Q.step j := by
              refine (Finset.sum_subset (Finset.subset_univ I) fun j _ hj => ?_).symm
              simp [hj]
        _ = ∑ j : I, m (e.symm j) • Q.step j.1 := by
              rw [← Finset.sum_coe_sort I]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [j.2]
        _ = ∑ t : Fin r, m t • Q'.step t := by
              refine Fintype.sum_equiv e.symm _ _ fun j => ?_
              dsimp only [Q']
              congr 2
              exact (congr_arg Subtype.val (e.apply_symm_apply j)).symm
    have hQ_inj : Set.InjOn Q.eval (Q.box : Set (Fin Q.dim → ℤ)) := by
      rwa [CenteredProgression.isProper_def] at hQ
    have hQ_eq := hQ_inj
      (Finset.mem_coe.mpr hℓ₁_box) (Finset.mem_coe.mpr hℓ₂_box)
      ((hev_eq m₁).trans (heval.trans (hev_eq m₂).symm))
    ext t
    have htI : (e t).val ∈ I := (e t).2
    have hcongr := congr_fun hQ_eq (e t).val
    dsimp only [ℓ₁, ℓ₂] at hcongr
    simp only [htI, ↓reduceDIte] at hcongr
    have hesymm : e.symm ⟨(e t).val, htI⟩ = t := by
      have hsub : (⟨(e t).val, htI⟩ : I) = e t := Subtype.ext rfl
      rw [hsub, e.symm_apply_apply]
    rwa [hesymm] at hcongr
  have hsub : (Q.shrinkDiv k).toFinset ⊆ Q'.toFinset := by
    intro x hx
    obtain ⟨ℓ, hℓ, rfl⟩ := CenteredProgression.mem_toFinset.mp hx
    have hℓ_zero : ∀ j ∉ I, ℓ j = 0 := fun j hj => by
      have hj_lt : Q.length j < k := by simpa [I] using hj
      have hdiv0 : Q.length j / k = 0 := Nat.div_eq_of_lt hj_lt
      have hj_le := hℓ j
      simp only [CenteredProgression.shrinkDiv_length, hdiv0, Nat.cast_zero] at hj_le
      exact abs_nonpos_iff.mp hj_le
    let m : Fin r → ℤ := fun t => ℓ (e t).val
    refine CenteredProgression.mem_toFinset.mpr ⟨m, fun t => ?_, ?_⟩
    · exact hℓ (e t).val
    · rw [CenteredProgression.eval_def, CenteredProgression.eval_def]
      calc
        ∑ t : Fin r, m t • Q'.step t
            = ∑ j : I, ℓ j.1 • Q.step j.1 :=
              Fintype.sum_equiv e (fun t => m t • Q'.step t)
                (fun j : I => ℓ j.1 • Q.step j.1) fun t => rfl
        _ = ∑ j ∈ I, ℓ j • Q.step j := Finset.sum_coe_sort I (fun j => ℓ j • Q.step j)
        _ = ∑ j : Fin Q.dim, ℓ j • Q.step j :=
              Finset.sum_subset (Finset.subset_univ I) fun j _ hj => by simp [hℓ_zero j hj]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcard_bd : (#Q'.toFinset : ℝ) ≤ (3 : ℝ) ^ r * (k : ℝ) ^ (-(r : ℝ)) * (Q.volume : ℝ) := by
    rw [hQ'_prop.card_toFinset_eq_volume, CenteredProgression.volume_def]
    push_cast
    have hterm : ∀ t : Fin r,
        (2 : ℝ) * ((Q'.length t : ℕ) : ℝ) + 1 ≤
          (3 / (k : ℝ)) * (2 * ((Q.length (e t).val : ℕ) : ℝ) + 1) := fun t => by
      have ht_ge : k ≤ Q.length (e t).val := (Finset.mem_filter.mp (e t).2).2
      have hdiv1 : 1 ≤ Q.length (e t).val / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using ht_ge)
      have hdiv1R : (1 : ℝ) ≤ ((Q.length (e t).val / k : ℕ) : ℝ) := by exact_mod_cast hdiv1
      have hdiv_le : ((Q.length (e t).val / k : ℕ) : ℝ) ≤ (Q.length (e t).val : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        have hmul : (Q.length (e t).val / k) * k ≤ Q.length (e t).val := Nat.div_mul_le_self _ _
        exact_mod_cast hmul
      have h1 : (2 : ℝ) * ((Q'.length t : ℕ) : ℝ) + 1 ≤
          3 * ((Q.length (e t).val / k : ℕ) : ℝ) := by
        change (2 : ℝ) * ((Q.length (e t).val / k : ℕ) : ℝ) + 1 ≤ _
        linarith
      have h2 : 3 * ((Q.length (e t).val : ℝ) / (k : ℝ)) ≤
          (3 / (k : ℝ)) * (2 * (Q.length (e t).val : ℝ) + 1) := by
        have hL0 : (0 : ℝ) ≤ (Q.length (e t).val : ℝ) := Nat.cast_nonneg _
        have hle : (Q.length (e t).val : ℝ) ≤ 2 * (Q.length (e t).val : ℝ) + 1 := by linarith
        calc
          3 * ((Q.length (e t).val : ℝ) / (k : ℝ))
              = (3 / (k : ℝ)) * (Q.length (e t).val : ℝ) := by ring
          _ ≤ (3 / (k : ℝ)) * (2 * (Q.length (e t).val : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
      exact h1.trans ((mul_le_mul_of_nonneg_left hdiv_le (by norm_num)).trans h2)
    have hprod_le :
        ∏ t : Fin r, ((2 : ℝ) * ((Q'.length t : ℕ) : ℝ) + 1) ≤
          (3 : ℝ) ^ r * (k : ℝ) ^ (-(r : ℝ)) *
            ∏ t : Fin r, (2 * ((Q.length (e t).val : ℕ) : ℝ) + 1) := by
      calc
        ∏ t : Fin r, ((2 : ℝ) * ((Q'.length t : ℕ) : ℝ) + 1)
            ≤ ∏ t : Fin r, ((3 / (k : ℝ)) * (2 * ((Q.length (e t).val : ℕ) : ℝ) + 1)) :=
              Finset.prod_le_prod₀ (fun _ _ => by positivity) fun t _ => hterm t
        _ = (3 / (k : ℝ)) ^ r * ∏ t : Fin r, (2 * ((Q.length (e t).val : ℕ) : ℝ) + 1) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        _ = (3 : ℝ) ^ r * (k : ℝ) ^ (-(r : ℝ)) *
              ∏ t : Fin r, (2 * ((Q.length (e t).val : ℕ) : ℝ) + 1) := by
              rw [div_pow, div_eq_mul_inv, Real.rpow_neg hk_pos.le, Real.rpow_natCast]
    have hprod_sub :
        ∏ t : Fin r, (2 * ((Q.length (e t).val : ℕ) : ℝ) + 1) ≤
          (Q.volume : ℝ) := by
      have h1 : ∏ t : Fin r, (2 * ((Q.length (e t).val : ℕ) : ℝ) + 1) =
          ∏ j ∈ I, (2 * ((Q.length j : ℕ) : ℝ) + 1) := by
        calc
          ∏ t : Fin r, (2 * ((Q.length (e t).val : ℕ) : ℝ) + 1)
              = ∏ j : I, (2 * ((Q.length j.1 : ℕ) : ℝ) + 1) :=
                Fintype.prod_equiv e _ _ fun _ => rfl
          _ = ∏ j ∈ I, (2 * ((Q.length j : ℕ) : ℝ) + 1) :=
                Finset.prod_coe_sort I (fun j => 2 * ((Q.length j : ℕ) : ℝ) + 1)
      have hsdiff : (∏ j ∈ Finset.univ \ I, (2 * ((Q.length j : ℕ) : ℝ) + 1)) *
            (∏ j ∈ I, (2 * ((Q.length j : ℕ) : ℝ) + 1)) =
          ∏ j : Fin Q.dim, (2 * ((Q.length j : ℕ) : ℝ) + 1) :=
        Finset.prod_sdiff (Finset.subset_univ I)
      have hone : (1 : ℝ) ≤ ∏ j ∈ Finset.univ \ I, (2 * ((Q.length j : ℕ) : ℝ) + 1) := by
        have hle := Finset.prod_le_prod₀ (s := Finset.univ \ I)
          (f := fun _ => (1 : ℝ)) (g := fun j => 2 * ((Q.length j : ℕ) : ℝ) + 1)
          (fun _ _ => zero_le_one) (fun j _ => by
            have : (0 : ℝ) ≤ (Q.length j : ℝ) := Nat.cast_nonneg _
            linarith)
        simpa using hle
      have hI_nn : 0 ≤ ∏ j ∈ I, (2 * ((Q.length j : ℕ) : ℝ) + 1) :=
        Finset.prod_nonneg fun _ _ => by positivity
      rw [h1, CenteredProgression.volume_def]
      push_cast
      rw [← hsdiff]
      exact le_mul_of_one_le_left hI_nn hone
    exact hprod_le.trans (mul_le_mul_of_nonneg_left hprod_sub (by positivity))
  exact ⟨r, Q', rfl, hr_le, hQ'_prop, hsub, hcard_bd⟩

/-- **Nguyen–Vu Long-Range Inverse Theorem in `ℝ`**: for every `γ > 0`, there exist `R : ℕ`
and `C > 0` such that any finite `X ⊆ ℝ` with `0 ∈ X` and `#(iterSum k X) ≤ k^γ * #X` for
some `k ≥ 2` is contained in a proper symmetric GAP `Q` of rank `r ≤ R` and cardinality
`#Q.toFinset ≤ C * k^{-r} * #(iterSum k X)`. -/
theorem nguyen_vu_long_range_inverse_proved :
    ∀ (γ : ℝ), 0 < γ →
      ∃ (R : ℕ) (C : ℝ), 0 < C ∧
        ∀ (X : Finset ℝ) (k : ℕ),
          (0 : ℝ) ∈ X → 2 ≤ k →
          ((Finset.iterSum k X).card : ℝ) ≤ (k : ℝ) ^ γ * (X.card : ℝ) →
          ∃ (r : ℕ) (Q : ProperSymGAP r),
            r ≤ R ∧
            X ⊆ Q.toFinset ∧
            (Q.toFinset.card : ℝ) ≤ C * ((k : ℝ) ^ (-(r : ℝ))) * ((Finset.iterSum k X).card : ℝ) := by
  intro γ hγ
  let d : ℕ := Nat.ceil γ + 1
  have hd_pos : 1 ≤ d := by omega
  have hγ_le_d : γ ≤ (d : ℝ) :=
    (Nat.le_ceil γ).trans (by exact_mod_cast Nat.le_succ (Nat.ceil γ))
  let K_doub : ℝ := (2 : ℝ) ^ (d + 1)
  have hK_doub_pos : 0 < K_doub := by positivity
  let K_F : ℝ := (2 : ℝ) ^ (2 * (d + 1))
  have hK_F_ge1 : 1 ≤ K_F := one_le_pow₀ (by norm_num)
  let r_bog : ℕ := freimanSpectrumBound K_F
  let C_cov : ℝ := (2 : ℝ) ^ (9 * (d + 1)) * 8 * (freimanCoverBound K_F : ℝ)
  have hC_cov_pos : 0 < C_cov := by
    have h1 : 1 ≤ freimanSpectrumBound K_F := AddCommGroup.one_le_freimanSpectrumBound K_F
    have h2 : 1 ≤ freimanCoverBound K_F := by
      rw [AddCommGroup.freimanCoverBound_def]
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) h1) (Nat.one_le_pow _ _ (by omega))
    positivity
  let m₁ : ℕ := Nat.ceil C_cov * 3 ^ r_bog
  let R₀ : ℕ := m₁ + r_bog
  let L₀ : ℕ := coalesceThreshold R₀
  let M₀ : ℕ := coalesceDilate R₀
  have hL₀_pos : 1 ≤ L₀ := one_le_coalesceThreshold R₀
  have hM₀_pos : 1 ≤ M₀ := one_le_coalesceDilate R₀
  let S : ℕ := Nat.log 2 ((2 * m₁ + 1) * L₀) + 2
  have hS_pow : (2 * m₁ + 1) * L₀ ≤ 2 ^ (S - 1) := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ((2 * m₁ + 1) * L₀)
    have hS_eq : S - 1 = Nat.log 2 ((2 * m₁ + 1) * L₀) + 1 := by omega
    rw [hS_eq]
    exact hlt.le
  let k₀ : ℕ := 2 ^ ((S + 1) * d + S + 1)
  have hk₀_pos : 1 ≤ k₀ := Nat.one_le_two_pow
  let K_small : ℝ := (k₀ : ℝ) ^ d
  have hK_small_ge1 : 1 ≤ K_small := one_le_pow₀ (by exact_mod_cast hk₀_pos)
  let M₁ : ℕ := 2 * (2 * m₁ + 1) * M₀
  let M₂ : ℕ := 2 * M₁
  have hM₂_pos : 1 ≤ M₂ := by
    dsimp only [M₂, M₁]
    nlinarith
  let R : ℕ := max R₀ (freimanDimBound K_small)
  let C_large : ℝ :=
    (3 : ℝ) ^ R₀ * (CenteredProgression.kProperCompressionBound 2 R₀ : ℝ) * (M₂ : ℝ) ^ R₀
  let C_small : ℝ :=
    freimanCenteredVolBound K_small * (k₀ : ℝ) ^ freimanDimBound K_small
  let C : ℝ := max C_large C_small
  have hC_large_pos : 0 < C_large := by
    have hcomp : 1 ≤ CenteredProgression.kProperCompressionBound 2 R₀ :=
      CenteredProgression.one_le_kProperCompressionBound 2 R₀
    positivity
  have hC_small_pos : 0 < C_small := by
    have hv := AddCommGroup.freimanCenteredVolBound_pos K_small
    have hk₀R : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀_pos
    positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hC_large_pos (le_max_left _ _)
  refine ⟨R, C, hC_pos, fun X k h0X hk2 hiter => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  by_cases hsmall_k : k < k₀
  · have hXX_sub : X + X ⊆ Finset.iterSum k X := by
      have h2 : X + X = Finset.iterSum 2 X := by
        rw [Finset.iterSum_succ, Finset.iterSum_one]
      rw [h2]
      exact Finset.iterSum_mono_of_zero_mem h0X hk2
    have hXX_doub : (#(X + X) : ℝ) ≤ K_small * (#X : ℝ) := by
      have hk_rpow : (k : ℝ) ^ γ ≤ K_small := by
        calc
          (k : ℝ) ^ γ ≤ (k : ℝ) ^ (d : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hk_ge1 hγ_le_d
          _ = (k : ℝ) ^ d := Real.rpow_natCast (k : ℝ) d
          _ ≤ (k₀ : ℝ) ^ d :=
            pow_le_pow_left₀ hk_pos.le (by exact_mod_cast hsmall_k.le) d
      calc
        (#(X + X) : ℝ) ≤ (#(Finset.iterSum k X) : ℝ) := by
            exact_mod_cast Finset.card_le_card hXX_sub
        _ ≤ (k : ℝ) ^ γ * (#X : ℝ) := hiter
        _ ≤ K_small * (#X : ℝ) := mul_le_mul_of_nonneg_right hk_rpow (Nat.cast_nonneg _)
    obtain ⟨Q, hQ_dim, hQ_prop, hXX_Q, _, hQ_card⟩ :=
      Finset.exists_proper_centeredProgression_of_doubling ⟨0, h0X⟩ hXX_doub
    have hX_Q : X ⊆ Q.toFinset := fun x hx =>
      hXX_Q (Finset.mem_sub.mpr ⟨x, hx, 0, h0X, sub_zero x⟩)
    have hX_iter : (#X : ℝ) ≤ (#(Finset.iterSum k X) : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.subset_iterSum_of_le h0X hk1)
    have hk_dim : (1 : ℝ) ≤ (k₀ : ℝ) ^ freimanDimBound K_small * (k : ℝ) ^ (-(Q.dim : ℝ)) := by
      have h1 : (k : ℝ) ^ (Q.dim : ℝ) ≤ (k₀ : ℝ) ^ freimanDimBound K_small := by
        rw [Real.rpow_natCast]
        calc
          (k : ℝ) ^ Q.dim ≤ (k₀ : ℝ) ^ Q.dim :=
            pow_le_pow_left₀ hk_pos.le (by exact_mod_cast hsmall_k.le) Q.dim
          _ ≤ (k₀ : ℝ) ^ freimanDimBound K_small :=
            pow_le_pow_right₀ (by exact_mod_cast hk₀_pos) hQ_dim
      have hkr_pos : 0 < (k : ℝ) ^ (Q.dim : ℝ) := Real.rpow_pos_of_pos hk_pos (Q.dim : ℝ)
      rw [Real.rpow_neg hk_pos.le]
      calc
        (1 : ℝ) = (k : ℝ) ^ (Q.dim : ℝ) * ((k : ℝ) ^ (Q.dim : ℝ))⁻¹ :=
          (mul_inv_cancel₀ hkr_pos.ne').symm
        _ ≤ (k₀ : ℝ) ^ freimanDimBound K_small * ((k : ℝ) ^ (Q.dim : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hkr_pos.le)
    refine ⟨Q.dim, toProperSymGAP Q hQ_prop, hQ_dim.trans (le_max_right _ _), hX_Q, ?_⟩
    rw [toProperSymGAP_toFinset]
    calc
      (#Q.toFinset : ℝ) ≤ freimanCenteredVolBound K_small * (#X : ℝ) := hQ_card
      _ ≤ freimanCenteredVolBound K_small *
            ((k₀ : ℝ) ^ freimanDimBound K_small * (k : ℝ) ^ (-(Q.dim : ℝ))) *
            (#(Finset.iterSum k X) : ℝ) := by
          have h1 : (#X : ℝ) ≤
              ((k₀ : ℝ) ^ freimanDimBound K_small * (k : ℝ) ^ (-(Q.dim : ℝ))) *
                (#(Finset.iterSum k X) : ℝ) := by
            calc
              (#X : ℝ) = 1 * (#X : ℝ) := (one_mul _).symm
              _ ≤ ((k₀ : ℝ) ^ freimanDimBound K_small * (k : ℝ) ^ (-(Q.dim : ℝ))) *
                    (#(Finset.iterSum k X) : ℝ) :=
                  mul_le_mul hk_dim hX_iter (Nat.cast_nonneg _) (by positivity)
          calc
            freimanCenteredVolBound K_small * (#X : ℝ)
                ≤ freimanCenteredVolBound K_small *
                    (((k₀ : ℝ) ^ freimanDimBound K_small * (k : ℝ) ^ (-(Q.dim : ℝ))) *
                      (#(Finset.iterSum k X) : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1 (AddCommGroup.freimanCenteredVolBound_pos K_small).le
            _ = _ := by ring
      _ = C_small * (k : ℝ) ^ (-(Q.dim : ℝ)) * (#(Finset.iterSum k X) : ℝ) := by
          dsimp only [C_small]; ring
      _ ≤ C * (k : ℝ) ^ (-(Q.dim : ℝ)) * (#(Finset.iterSum k X) : ℝ) := by
          have hC_le : C_small ≤ C := le_max_right _ _
          have hrhs_nn : 0 ≤ (k : ℝ) ^ (-(Q.dim : ℝ)) * (#(Finset.iterSum k X) : ℝ) := by
            exact mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Nat.cast_nonneg _)
          calc
            C_small * (k : ℝ) ^ (-(Q.dim : ℝ)) * (#(Finset.iterSum k X) : ℝ)
                = C_small * ((k : ℝ) ^ (-(Q.dim : ℝ)) * (#(Finset.iterSum k X) : ℝ)) := by ring
            _ ≤ C * ((k : ℝ) ^ (-(Q.dim : ℝ)) * (#(Finset.iterSum k X) : ℝ)) :=
                mul_le_mul_of_nonneg_right hC_le hrhs_nn
            _ = C * (k : ℝ) ^ (-(Q.dim : ℝ)) * (#(Finset.iterSum k X) : ℝ) := by ring
  · push Not at hsmall_k
    let J : ℕ := Nat.log 2 k
    have hJ_ge : (S + 1) * d + S + 1 ≤ J :=
      Nat.le_log_of_pow_le (by norm_num) hsmall_k
    have h2J_le : 2 ^ J ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hk_lt : k < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    let J₁ : ℕ := J - S
    have hJ₁_ge : (S + 1) * d + 1 ≤ J₁ := by omega
    have hJ₁_pos : 1 ≤ J₁ := by omega
    have hJ₁_add_S : J₁ + S = J := by omega
    have h2J₁_le_k : 2 ^ J₁ ≤ k := (Nat.pow_le_pow_right (by norm_num) (by omega : J₁ ≤ J)).trans h2J_le
    let a_seq : ℕ → ℝ := fun t => (#(Finset.iterSum (2 ^ t) X) : ℝ)
    have ha0 : 0 < a_seq 0 := by
      dsimp only [a_seq]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, Finset.zero_mem_iterSum h0X _⟩)
    have haJ₁ : a_seq J₁ ≤ K_doub ^ J₁ * a_seq 0 := by
      have ha_le_iter : a_seq J₁ ≤ (#(Finset.iterSum k X) : ℝ) := by
        dsimp only [a_seq]
        exact_mod_cast Finset.card_le_card (Finset.iterSum_mono_of_zero_mem h0X h2J₁_le_k)
      have ha0_eq : a_seq 0 = (#X : ℝ) := by
        simp [a_seq]
      have hk_rpow_le : (k : ℝ) ^ γ ≤ K_doub ^ J₁ := by
        have hk_le_nat : k ≤ 2 ^ (S + 1) * 2 ^ J₁ := by
          have h1 : k ≤ 2 ^ (J₁ + S + 1) := by rw [hJ₁_add_S]; exact hk_lt.le
          have h2 : 2 ^ (J₁ + S + 1) = 2 ^ (S + 1) * 2 ^ J₁ := by
            rw [show J₁ + S + 1 = (S + 1) + J₁ by omega, pow_add]
          exact h1.trans_eq h2
        have hk_le_real : (k : ℝ) ≤ (2 : ℝ) ^ (S + 1) * (2 : ℝ) ^ J₁ := by
          exact_mod_cast hk_le_nat
        have hpow_sd : (2 : ℝ) ^ ((S + 1) * d) ≤ (2 : ℝ) ^ J₁ := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : (S + 1) * d ≤ J₁)
        calc
          (k : ℝ) ^ γ ≤ (k : ℝ) ^ (d : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hk_ge1 hγ_le_d
          _ = (k : ℝ) ^ d := Real.rpow_natCast (k : ℝ) d
          _ ≤ ((2 : ℝ) ^ (S + 1) * (2 : ℝ) ^ J₁) ^ d :=
            pow_le_pow_left₀ hk_pos.le hk_le_real d
          _ = (2 : ℝ) ^ ((S + 1) * d) * ((2 : ℝ) ^ d) ^ J₁ := by
            rw [mul_pow, ← pow_mul]
            congr 1
            rw [← pow_mul, mul_comm J₁ d, pow_mul]
          _ ≤ (2 : ℝ) ^ J₁ * ((2 : ℝ) ^ d) ^ J₁ :=
            mul_le_mul_of_nonneg_right hpow_sd (by positivity)
          _ = K_doub ^ J₁ := by
            rw [← mul_pow, ← pow_succ']
      rw [ha0_eq]
      exact ha_le_iter.trans (hiter.trans (mul_le_mul_of_nonneg_right hk_rpow_le (Nat.cast_nonneg _)))
    obtain ⟨k', hk'_lt, hdoub_k'⟩ := exists_dyadic_doubling hJ₁_pos ha0 hK_doub_pos haJ₁
    let A' : Finset ℝ := Finset.iterSum (2 ^ k') X
    have h0A' : (0 : ℝ) ∈ A' := Finset.zero_mem_iterSum h0X (2 ^ k')
    have hA'_ne : A'.Nonempty := ⟨0, h0A'⟩
    have hA'A'_doub : (#(A' + A') : ℝ) ≤ K_doub * (#A' : ℝ) := by
      have h2k' : Finset.iterSum (2 ^ (k' + 1)) X = A' + A' := by
        rw [pow_succ, mul_two, Finset.iterSum_add]
      simpa only [a_seq, h2k'] using hdoub_k'
    obtain ⟨s₀, F, hFA', hF_ne, hF_symm, hF_lb⟩ :=
      exists_symm_subset_of_doubling hA'_ne hK_doub_pos hA'A'_doub
    have hF_doub : (#(F + F) : ℝ) ≤ K_F * (#F : ℝ) := by
      have hFF_sub : F + F ⊆ A' + A' := Finset.add_subset_add hFA' hFA'
      have hFF_le : (#(F + F) : ℝ) ≤ (#(A' + A') : ℝ) := by
        exact_mod_cast Finset.card_le_card hFF_sub
      have hA'_le : (#A' : ℝ) ≤ K_doub * (#F : ℝ) := by
        rw [mul_comm]
        exact (div_le_iff₀ hK_doub_pos).mp hF_lb
      calc
        (#(F + F) : ℝ) ≤ (#(A' + A') : ℝ) := hFF_le
        _ ≤ K_doub * (#A' : ℝ) := hA'A'_doub
        _ ≤ K_doub * (K_doub * (#F : ℝ)) := mul_le_mul_of_nonneg_left hA'_le hK_doub_pos.le
        _ = K_F * (#F : ℝ) := by
          dsimp only [K_F, K_doub]
          rw [← mul_assoc, ← pow_add, show (d + 1) + (d + 1) = 2 * (d + 1) by ring]
    obtain ⟨P, hP_dim, hP_prop, hP_sub, hP_lb⟩ :=
      exists_proper_centeredProgression_subset_add_sub_add hF_ne hK_F_ge1 hF_doub
    let t₀ : ℝ := 2 • s₀
    let A₂ : Finset ℝ := Finset.iterSum 4 A'
    have ht₀P_A₂ : ∀ p ∈ P.toFinset, t₀ + p ∈ A₂ := fun p hp => by
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp (hP_sub hp)
      obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := Finset.mem_add.mp hu
      obtain ⟨f₃, hf₃, f₄, hf₄, rfl⟩ := Finset.mem_add.mp hv
      have h1 : f₁ ∈ A' := hFA' hf₁
      have h2 : f₂ ∈ A' := hFA' hf₂
      have h3 : s₀ - f₃ ∈ A' := hFA' (hF_symm f₃ hf₃)
      have h4 : s₀ - f₄ ∈ A' := hFA' (hF_symm f₄ hf₄)
      have heq : t₀ + (f₁ + f₂ - (f₃ + f₄)) = ((f₁ + f₂) + (s₀ - f₃)) + (s₀ - f₄) := by
        dsimp only [t₀]; rw [two_nsmul]; ring
      rw [heq, show A₂ = ((A' + A') + A') + A' by
        dsimp only [A₂]
        rw [Finset.iterSum_succ, Finset.iterSum_succ, Finset.iterSum_succ, Finset.iterSum_one]]
      exact Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add h1 h2) h3) h4
    have hA₂_P_cov_bd : (#(A₂ + P.toFinset) : ℝ) ≤ C_cov * (#P.toFinset : ℝ) := by
      have h8A'_card : #(A₂ + P.toFinset) ≤ #(Finset.iterSum 8 A') := by
        have himg : (A₂ + P.toFinset).image (fun y => t₀ + y) ⊆ Finset.iterSum 8 A' := by
          intro z hz
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨a, ha, p, hp, rfl⟩ := Finset.mem_add.mp hy
          rw [show (8 : ℕ) = 4 + 4 by norm_num, Finset.iterSum_add]
          have heq : t₀ + (a + p) = a + (t₀ + p) := by ring
          rw [heq]
          exact Finset.mem_add.mpr ⟨a, ha, t₀ + p, ht₀P_A₂ p hp, rfl⟩
        rw [← Finset.card_image_of_injective (A₂ + P.toFinset) (add_right_injective t₀)]
        exact Finset.card_le_card himg
      have h8A'_PR : (#(Finset.iterSum 8 A') : ℝ) ≤ (2 : ℝ) ^ (8 * (d + 1)) * (#A' : ℝ) := by
        have h1 : ((#(8 • A' - 0 • A') : ℕ) : ℝ) ≤
            (((#(A' + A') / #A' : ℚ≥0) ^ (8 + 0) * (#A' : ℚ≥0) : ℚ≥0) : ℝ) := by
          exact_mod_cast pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA'_ne A' 8 0
        have h8eq : Finset.iterSum 8 A' = 8 • A' - 0 • A' := by
          rw [iterSum_eq_nsmul, zero_nsmul]
          ext z
          simp
        have hA'_pos : (0 : ℝ) < (#A' : ℝ) := Nat.cast_pos.mpr hA'_ne.card_pos
        rw [h8eq]
        push_cast at h1
        have h2 := h1.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hA'_pos).mpr hA'A'_doub) 8)
          (Nat.cast_nonneg _))
        refine h2.trans_eq ?_
        dsimp only [K_doub]
        rw [← pow_mul, mul_comm (d + 1) 8]
      have hc₁_pos : (0 : ℝ) < (freimanCoverBound K_F : ℝ) := by
        have h1 := AddCommGroup.one_le_freimanSpectrumBound K_F
        have h2 : 1 ≤ freimanCoverBound K_F := by
          rw [AddCommGroup.freimanCoverBound_def]
          exact Nat.mul_pos (Nat.mul_pos (by norm_num) h1) (Nat.one_le_pow _ _ (by omega))
        exact_mod_cast h2
      have hA'_P : (#A' : ℝ) ≤ K_doub * (8 * (freimanCoverBound K_F : ℝ)) * (#P.toFinset : ℝ) := by
        have h1 : (#A' : ℝ) ≤ K_doub * (#F : ℝ) := by
          rw [mul_comm]
          exact (div_le_iff₀ hK_doub_pos).mp hF_lb
        have h2 : (#F : ℝ) ≤ 8 * (freimanCoverBound K_F : ℝ) * (#P.toFinset : ℝ) := by
          rw [mul_comm]
          exact (div_le_iff₀ (by positivity)).mp hP_lb
        calc
          (#A' : ℝ) ≤ K_doub * (#F : ℝ) := h1
          _ ≤ K_doub * (8 * (freimanCoverBound K_F : ℝ) * (#P.toFinset : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 hK_doub_pos.le
          _ = K_doub * (8 * (freimanCoverBound K_F : ℝ)) * (#P.toFinset : ℝ) := by ring
      calc
        (#(A₂ + P.toFinset) : ℝ) ≤ (#(Finset.iterSum 8 A') : ℝ) := by exact_mod_cast h8A'_card
        _ ≤ (2 : ℝ) ^ (8 * (d + 1)) * (#A' : ℝ) := h8A'_PR
        _ ≤ (2 : ℝ) ^ (8 * (d + 1)) *
              (K_doub * (8 * (freimanCoverBound K_F : ℝ)) * (#P.toFinset : ℝ)) :=
            mul_le_mul_of_nonneg_left hA'_P (by positivity)
        _ = C_cov * (#P.toFinset : ℝ) := by
            dsimp only [C_cov, K_doub]
            rw [show (9 * (d + 1)) = 8 * (d + 1) + (d + 1) by ring, pow_add]
            ring
    obtain ⟨T, hT_sub, hT_card_real, hA₂_cov⟩ :=
      ruzsa_covering_add P.toFinset_nonempty hA₂_P_cov_bd
    have hT_card : #T ≤ Nat.ceil C_cov := by exact_mod_cast hT_card_real.trans (Nat.le_ceil _)
    obtain ⟨S_tr, hStr_sub, hStr_card, hP2_cov⟩ := exists_translates_cover_dilate_two P
    have hStr_le : #S_tr ≤ 3 ^ r_bog :=
      hStr_card.trans (Nat.pow_le_pow_right (by norm_num) hP_dim)
    let TS := T ×ˢ S_tr
    let m : ℕ := #TS
    have hm_le : m ≤ m₁ := by
      dsimp only [m, TS, m₁]
      rw [Finset.card_product]
      exact Nat.mul_le_mul hT_card hStr_le
    let eTS : Fin m ≃ TS := TS.equivFin.symm
    let b : Fin m → ℝ := fun i => (eTS i).1.1
    let c : Fin m → ℝ := fun i => t₀ - (eTS i).1.2
    have hb_mem : ∀ i, b i ∈ A₂ := fun i => hT_sub (Finset.mem_product.mp (eTS i).2).1
    have hc_mem : ∀ i, c i ∈ A₂ := fun i => by
      have hsP : (eTS i).1.2 ∈ P.toFinset := hStr_sub (Finset.mem_product.mp (eTS i).2).2
      have hneg : -(eTS i).1.2 ∈ P.toFinset := by
        rw [← P.neg_toFinset]
        exact Finset.mem_neg.mpr (by simpa using hsP)
      simpa [c, sub_eq_add_neg] using ht₀P_A₂ (-(eTS i).1.2) hneg
    obtain ⟨P', x₁, hP'_dim, hbc_P', _hP_P', hP'_x₁⟩ :=
      adjoin_steps_centeredProgression P b c hb_mem hc_mem ht₀P_A₂
    have hP'_dim_le : P'.dim ≤ R₀ := by
      rw [hP'_dim]
      exact Nat.add_le_add hm_le hP_dim
    have hA₂_sub_P' : ∀ a ∈ A₂, ∃ y ∈ P'.toFinset, a = t₀ + y := fun a ha => by
      obtain ⟨t, htT, d_p, hd_p, htd⟩ := Finset.mem_add.mp (hA₂_cov ha)
      rw [P.toFinset_sub_toFinset] at hd_p
      obtain ⟨s, hsS, p, hpP, rfl⟩ := Finset.mem_add.mp (hP2_cov hd_p)
      let i : Fin m := eTS.symm ⟨(t, s), Finset.mem_product.mpr ⟨htT, hsS⟩⟩
      have hi_eq : (eTS i).1 = (t, s) := congr_arg Subtype.val (eTS.apply_symm_apply _)
      have hbi : b i = t := congr_arg Prod.fst hi_eq
      have hci : c i = t₀ - s := by dsimp only [c]; rw [congr_arg Prod.snd hi_eq]
      refine ⟨(b i - c i) + p, hbc_P' i p hpP, ?_⟩
      rw [hbi, hci, ← htd]
      ring
    let B_step : ℕ := (2 * m + 1) * 2 ^ (k' + 2)
    have hB_step_pos : 0 < B_step := Nat.mul_pos (by omega) (@Nat.two_pow_pos (k' + 2))
    let l' : ℕ := k / B_step
    have hl'_ge : L₀ ≤ l' := by
      rw [Nat.le_div_iff_mul_le hB_step_pos]
      have h1 : L₀ * (2 * m + 1) ≤ (2 * m₁ + 1) * L₀ := by
        have h2m : 2 * m + 1 ≤ 2 * m₁ + 1 := by omega
        calc
          L₀ * (2 * m + 1) = (2 * m + 1) * L₀ := mul_comm _ _
          _ ≤ (2 * m₁ + 1) * L₀ := Nat.mul_le_mul_right L₀ h2m
      have h2 : L₀ * B_step ≤ 2 ^ (S - 1) * 2 ^ (k' + 2) := by
        calc
          L₀ * B_step = (L₀ * (2 * m + 1)) * 2 ^ (k' + 2) := by dsimp only [B_step]; ring
          _ ≤ ((2 * m₁ + 1) * L₀) * 2 ^ (k' + 2) := Nat.mul_le_mul_right _ h1
          _ ≤ 2 ^ (S - 1) * 2 ^ (k' + 2) := Nat.mul_le_mul_right _ hS_pow
      have h3 : 2 ^ (S - 1) * 2 ^ (k' + 2) ≤ 2 ^ J := by
        rw [← pow_add]
        apply Nat.pow_le_pow_right (by norm_num)
        have hS1 : 1 ≤ S := by omega
        have hk'1 : k' + 1 ≤ J₁ := hk'_lt
        omega
      exact h2.trans (h3.trans h2J_le)
    obtain ⟨Q, hQ_dim, hQ_prop, hQ_sub, hQ_sup⟩ :=
      coalesce_centeredProgression R₀ P' l' hP'_dim_le hl'_ge
    have hA₂_X : A₂ = Finset.iterSum (2 ^ (k' + 2)) X := by
      dsimp only [A₂, A']
      rw [← Finset.iterSum_mul, show 4 * 2 ^ k' = 2 ^ (k' + 2) by rw [pow_add]; ring]
    have h2mA₂_X : Finset.iterSum (2 * m + 1) A₂ = Finset.iterSum B_step X := by
      rw [hA₂_X, ← Finset.iterSum_mul]
    have hQ_card_le : #Q.toFinset ≤ #(Finset.iterSum k X) := by
      have hshift : ∀ y ∈ (P'.dilate l').toFinset, l' • x₁ + y ∈ Finset.iterSum k X := by
        intro y hy
        rw [← iterSum_toFinset_eq_dilate] at hy
        have h1 : l' • x₁ + y ∈ Finset.iterSum l' (Finset.iterSum (2 * m + 1) A₂) :=
          iterSum_shift_subset hP'_x₁ l' y hy
        rw [h2mA₂_X, ← Finset.iterSum_mul] at h1
        exact Finset.iterSum_mono_of_zero_mem h0X (Nat.div_mul_le_self k B_step) h1
      have himg : Q.toFinset.image (fun y => l' • x₁ + y) ⊆ Finset.iterSum k X := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        exact hshift y (hQ_sub hy)
      rw [← Finset.card_image_of_injective Q.toFinset (add_right_injective (l' • x₁))]
      exact Finset.card_le_card himg
    have hl'_pos : 1 ≤ l' := hL₀_pos.trans hl'_ge
    let N_mul : ℕ := 2 * (2 * m + 1) * l'
    have hk_le_Nmul : k ≤ N_mul * 2 ^ (k' + 2) := by
      have hlt : k < (l' + 1) * B_step := by
        simpa only [l', add_mul, one_mul] using Nat.lt_div_mul_add (a := k) hB_step_pos
      have h1 : k ≤ (2 * l') * B_step :=
        hlt.le.trans (Nat.mul_le_mul_right B_step (by omega : l' + 1 ≤ 2 * l'))
      exact h1.trans_eq (by dsimp only [N_mul, B_step]; ring)
    have hkX_sub_QM₂ : Finset.iterSum k X ⊆ (Q.dilate M₂).toFinset := by
      have hstep1 : ∀ z ∈ Finset.iterSum k X,
          ∃ u ∈ (Q.dilate M₁).toFinset, z = N_mul • t₀ + u := fun z hz => by
        have hz_mul : z ∈ Finset.iterSum N_mul A₂ := by
          rw [hA₂_X, ← Finset.iterSum_mul]
          exact Finset.iterSum_mono_of_zero_mem h0X hk_le_Nmul hz
        obtain ⟨u, hu, rfl⟩ := iterSum_exists_shift_add hA₂_sub_P' N_mul z hz_mul
        have hu' : u ∈ (Q.dilate M₁).toFinset := by
          have h1 : Finset.iterSum (2 * (2 * m + 1) * l') P'.toFinset ⊆
              (Q.dilate (2 * (2 * m + 1) * M₀)).toFinset := by
            calc
              Finset.iterSum (2 * (2 * m + 1) * l') P'.toFinset
                  = Finset.iterSum (2 * (2 * m + 1)) (Finset.iterSum l' P'.toFinset) :=
                    Finset.iterSum_mul (2 * (2 * m + 1)) l' P'.toFinset
              _ = Finset.iterSum (2 * (2 * m + 1)) (P'.dilate l').toFinset := by
                    rw [iterSum_toFinset_eq_dilate]
              _ ⊆ Finset.iterSum (2 * (2 * m + 1)) (Q.dilate M₀).toFinset :=
                    iterSum_mono_base hQ_sup (2 * (2 * m + 1))
              _ = (Q.dilate (2 * (2 * m + 1) * M₀)).toFinset := by
                    rw [← iterSum_toFinset_eq_dilate, ← Finset.iterSum_mul,
                      iterSum_toFinset_eq_dilate]
          have h2 : 2 * (2 * m + 1) * M₀ ≤ M₁ := by
            dsimp only [M₁]
            gcongr
          exact Q.toFinset_dilate_mono h2 (h1 hu)
        exact ⟨u, hu', rfl⟩
      obtain ⟨q₀, hq₀, h0eq⟩ := hstep1 0 (Finset.zero_mem_iterSum h0X k)
      have hNt₀_mem : N_mul • t₀ ∈ (Q.dilate M₁).toFinset := by
        have heq : N_mul • t₀ = -q₀ := by linarith
        rw [heq, ← (Q.dilate M₁).neg_toFinset]
        exact Finset.mem_neg.mpr (by simpa using hq₀)
      intro z hz
      obtain ⟨u, hu, rfl⟩ := hstep1 z hz
      rw [show M₂ = M₁ + M₁ by dsimp only [M₂]; ring,
        ← Q.dilate_toFinset_add_dilate_toFinset]
      exact Finset.mem_add.mpr ⟨N_mul • t₀, hNt₀_mem, u, hu, rfl⟩
    let Q₁ := Q.dilate M₂
    have hQ₁_dim : Q₁.dim ≤ R₀ := hQ_dim.trans hP'_dim_le
    have hQ₁_vol : (Q₁.volume : ℝ) ≤ (M₂ : ℝ) ^ R₀ * (#(Finset.iterSum k X) : ℝ) := by
      have h1 : Q₁.volume ≤ M₂ ^ Q.dim * Q.volume := cp_dilate_volume_le Q hM₂_pos
      have h2 : Q₁.volume ≤ M₂ ^ R₀ * #(Finset.iterSum k X) := by
        have hvol_eq : Q.volume = #Q.toFinset := hQ_prop.card_toFinset_eq_volume.symm
        rw [hvol_eq] at h1
        exact h1.trans (Nat.mul_le_mul (Nat.pow_le_pow_right hM₂_pos (hQ_dim.trans hP'_dim_le))
          hQ_card_le)
      exact_mod_cast h2
    obtain ⟨Q₂, hQ₁_Q₂, hQ₂_2prop, hQ₂_dim, hQ₂_vol⟩ :=
      CenteredProgression.exists_isKProper_subset_le_dim (s := 2) (by norm_num) Q₁
    have hkX_sub_Q₂ : Finset.iterSum k X ⊆ Q₂.toFinset := hkX_sub_QM₂.trans hQ₁_Q₂
    have hX_shrink : X ⊆ (Q₂.shrinkDiv k).toFinset := fun a ha =>
      CenteredProgression.mem_shrinkDiv_toFinset_of_isKProper_two hQ₂_2prop hk1 fun t ht1 htk =>
        hkX_sub_Q₂ (Finset.iterSum_mono_of_zero_mem h0X htk (Finset.nsmul_mem_iterSum ha t))
    obtain ⟨r, Q_final, hr_dim, hr_le_Q₂, hQ_final_prop, hshrink_sub, hQ_final_card⟩ :=
      strip_small_coords Q₂ k hk1 (hQ₂_2prop.isProper (by norm_num))
    have hr_le_R₀ : r ≤ R₀ := hr_le_Q₂.trans (hQ₂_dim.trans hQ₁_dim)
    have hQ₂_vol_real : (Q₂.volume : ℝ) ≤
        (CenteredProgression.kProperCompressionBound 2 R₀ : ℝ) * (M₂ : ℝ) ^ R₀ *
          (#(Finset.iterSum k X) : ℝ) := by
      have h1 : (Q₂.volume : ℝ) ≤
          (CenteredProgression.kProperCompressionBound 2 Q₁.dim : ℝ) * (Q₁.volume : ℝ) := by
        exact_mod_cast hQ₂_vol
      have h2 : (CenteredProgression.kProperCompressionBound 2 Q₁.dim : ℝ) ≤
          (CenteredProgression.kProperCompressionBound 2 R₀ : ℝ) := by
        have hmono : Monotone (CenteredProgression.kProperCompressionBound 2) :=
          monotone_nat_of_le_succ fun n => by
            rw [CenteredProgression.kProperCompressionBound_succ]
            exact Nat.le_mul_of_pos_left _
              (Nat.mul_pos (GeneralizedProgression.one_le_singleStepCompressionBound (n + 1))
                (Nat.one_le_pow _ _ (by norm_num)))
        exact_mod_cast hmono hQ₁_dim
      have hcomp_nn : (0 : ℝ) ≤ (CenteredProgression.kProperCompressionBound 2 R₀ : ℝ) :=
        Nat.cast_nonneg _
      calc
        (Q₂.volume : ℝ)
            ≤ (CenteredProgression.kProperCompressionBound 2 R₀ : ℝ) * (Q₁.volume : ℝ) :=
              h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
        _ ≤ (CenteredProgression.kProperCompressionBound 2 R₀ : ℝ) *
              ((M₂ : ℝ) ^ R₀ * (#(Finset.iterSum k X) : ℝ)) :=
            mul_le_mul_of_nonneg_left hQ₁_vol hcomp_nn
        _ = (CenteredProgression.kProperCompressionBound 2 R₀ : ℝ) * (M₂ : ℝ) ^ R₀ *
              (#(Finset.iterSum k X) : ℝ) := by ring
    refine ⟨Q_final.dim, toProperSymGAP Q_final hQ_final_prop,
      (hr_dim ▸ hr_le_R₀).trans (le_max_left _ _), hX_shrink.trans hshrink_sub, ?_⟩
    rw [toProperSymGAP_toFinset, hr_dim]
    have h3r : (3 : ℝ) ^ r ≤ (3 : ℝ) ^ R₀ := pow_le_pow_right₀ (by norm_num) hr_le_R₀
    have hkneg_nn : 0 ≤ (k : ℝ) ^ (-(r : ℝ)) := Real.rpow_nonneg hk_pos.le _
    calc
      (#Q_final.toFinset : ℝ)
          ≤ (3 : ℝ) ^ r * (k : ℝ) ^ (-(r : ℝ)) * (Q₂.volume : ℝ) := hQ_final_card
      _ ≤ (3 : ℝ) ^ R₀ * (k : ℝ) ^ (-(r : ℝ)) * (Q₂.volume : ℝ) := by
          gcongr
      _ ≤ (3 : ℝ) ^ R₀ * (k : ℝ) ^ (-(r : ℝ)) *
            ((CenteredProgression.kProperCompressionBound 2 R₀ : ℝ) * (M₂ : ℝ) ^ R₀ *
              (#(Finset.iterSum k X) : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hQ₂_vol_real (by positivity)
      _ = C_large * (k : ℝ) ^ (-(r : ℝ)) * (#(Finset.iterSum k X) : ℝ) := by
          dsimp only [C_large]; ring
      _ ≤ C * (k : ℝ) ^ (-(r : ℝ)) * (#(Finset.iterSum k X) : ℝ) := by
          have hC_le : C_large ≤ C := le_max_left _ _
          have hrhs_nn : 0 ≤ (k : ℝ) ^ (-(r : ℝ)) * (#(Finset.iterSum k X) : ℝ) :=
            mul_nonneg hkneg_nn (Nat.cast_nonneg _)
          calc
            C_large * (k : ℝ) ^ (-(r : ℝ)) * (#(Finset.iterSum k X) : ℝ)
                = C_large * ((k : ℝ) ^ (-(r : ℝ)) * (#(Finset.iterSum k X) : ℝ)) := by ring
            _ ≤ C * ((k : ℝ) ^ (-(r : ℝ)) * (#(Finset.iterSum k X) : ℝ)) :=
                mul_le_mul_of_nonneg_right hC_le hrhs_nn
            _ = C * (k : ℝ) ^ (-(r : ℝ)) * (#(Finset.iterSum k X) : ℝ) := by ring

end MainTheorem

#print axioms iterSum_eq_rec
#print axioms cp_exists_drop_dim_of_not_isProper_twoSided
#print axioms coalesce_centeredProgression
#print axioms exists_proper_centeredProgression_subset_add_sub_add
#print axioms nguyen_vu_long_range_inverse_proved

end

end PermAnticoncentration
