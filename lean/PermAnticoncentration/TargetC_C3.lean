module

public import PermAnticoncentration.TargetC_C1C2
public import PermAnticoncentration.HypergeometricChernoff

@[expose] public section

open scoped BigOperators
open scoped Classical

set_option maxHeartbeats 2000000

namespace PermAnticoncentration

noncomputable section

/-! ## Hypergeometric Chernoff (proved from scratch in `HypergeometricChernoff.lean`) -/

/-- Hypergeometric lower-tail Chernoff bound, proved from scratch with zero external axioms. -/
theorem hpz_fixsum_chernoff :
  ∀ {N : ℕ} (T : Finset (Fin N)) (k : ℕ) (δ : ℝ),
    0 < k → k < N → 0 < T.card → 0 < δ → δ < 1 →
    ((((Finset.univ : Finset (Fin N)).powersetCard k).filter fun S =>
      ((S ∩ T).card : ℝ) ≤ (1 - δ) * ((k : ℝ) / (N : ℝ)) * (T.card : ℝ)).card : ℝ) /
      ((Nat.choose N k : ℕ) : ℝ) ≤
      ((N : ℝ) + 1) * Real.exp (-(δ ^ 2 * ((k : ℝ) / (N : ℝ)) * (T.card : ℝ)) / 2) :=
  hpz_fixsum_chernoff_proved

/-! ## Definitions -/

/-- Core index set `I(π) = Jcl ∩ π⁻¹(Kcl)`. -/
def coreI {n : ℕ} (Jcl Kcl : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Jcl.filter fun i => π i ∈ Kcl

/-- Core image set `I'(π) = π(I(π))`. -/
def coreI' {n : ℕ} (Jcl Kcl : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (coreI Jcl Kcl π).image π

/-- Atom probability on a matched core bijection `τ : I ≃ I'`. -/
def coreIntAtomProb {n : ℕ} (I I' : Finset (Fin n)) (a b : Fin n → ℤ) (x' : ℝ) : ℝ :=
  ((Finset.univ.filter fun τ : I ≃ I' =>
    ∑ i : I, (a i.1 : ℝ) * (b (τ i).1 : ℝ) = x').card : ℝ) /
    (Nat.factorial I.card : ℝ)

/-- Good core event predicate. -/
def GoodCore {n : ℕ} (δ0 η0 : ℝ) (Jcl Kcl : Finset (Fin n)) (a b : Fin n → ℤ)
    (I I' : Finset (Fin n)) : Prop :=
  I ⊆ Jcl ∧
  I' ⊆ Kcl ∧
  I.card = I'.card ∧
  (1 - 5 * δ0) * (n : ℝ) ≤ (I.card : ℝ) ∧
  PrimeNonConcentrated I a (η0 / 2) ∧
  PrimeNonConcentrated I' b (η0 / 2)

/-! ## Small auxiliary lemmas -/

private lemma primeNonConcentrated_mono {n : ℕ} {S : Finset (Fin n)} {f : Fin n → ℤ}
    {η η' : ℝ} (h : PrimeNonConcentrated S f η) (hη' : η' ≤ η) :
    PrimeNonConcentrated S f η' := by
  intro p hp r
  have h1 := h p hp r
  have h2 : (1 - η) * (S.card : ℝ) ≤ (1 - η') * (S.card : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg (α := ℝ) _)
  linarith

private lemma coreI_card_eq_image_inter {n : ℕ} (Jcl Kcl : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) :
    (coreI Jcl Kcl π).card = (Jcl.image π ∩ Kcl).card := by
  classical
  have h : (coreI Jcl Kcl π).image π = Jcl.image π ∩ Kcl := by
    ext y
    simp only [coreI, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨i, ⟨hiJ, hiK⟩, rfl⟩
      exact ⟨⟨i, hiJ, rfl⟩, hiK⟩
    · rintro ⟨⟨i, hiJ, rfl⟩, hiK⟩
      exact ⟨i, ⟨hiJ, hiK⟩, rfl⟩
  rw [← h, Finset.card_image_of_injective _ π.injective]

private lemma coreI'_card_eq_coreI {n : ℕ} (Jcl Kcl : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) :
    (coreI' Jcl Kcl π).card = (coreI Jcl Kcl π).card := by
  dsimp [coreI']
  rw [Finset.card_image_of_injective _ π.injective]

private lemma coreI'_eq_coreI_inv {n : ℕ} (Jcl Kcl : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) :
    coreI' Jcl Kcl π = coreI Kcl Jcl π⁻¹ := by
  classical
  ext l
  simp only [coreI', coreI, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨i, ⟨hiJ, hiK⟩, rfl⟩
    refine ⟨hiK, ?_⟩
    simpa using hiJ
  · rintro ⟨hlK, hlJ⟩
    refine ⟨π⁻¹ l, ⟨hlJ, ?_⟩, ?_⟩
    · simpa using hlK
    · simp

private lemma coreI_subset {n : ℕ} (Jcl Kcl : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) :
    coreI Jcl Kcl π ⊆ Jcl := by
  classical
  intro x hx
  simp only [coreI, Finset.mem_filter] at hx
  exact hx.1

private lemma coreI'_subset {n : ℕ} (Jcl Kcl : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) :
    coreI' Jcl Kcl π ⊆ Kcl := by
  classical
  intro l hl
  simp only [coreI', Finset.mem_image] at hl
  rcases hl with ⟨i, hi, rfl⟩
  simp only [coreI, Finset.mem_filter] at hi
  exact hi.2

/-- Transporting a cardinality through an equivalence with `Fin K`. -/
private lemma card_filter_equiv_subtype
    {α : Type*} [Fintype α] [DecidableEq α] {K : ℕ}
    (J : Finset α) (e : J ≃ Fin K) (I : Finset α) (hI : I ⊆ J) :
    ((Finset.univ : Finset (Fin K)).filter fun t => (e.symm t).1 ∈ I).card = I.card := by
  classical
  refine Finset.card_bij (fun t _ => (e.symm t).1) ?_ ?_ ?_
  · intro t ht
    exact (Finset.mem_filter.mp ht).2
  · intro t1 _ t2 _ heq
    have hsub : e.symm t1 = e.symm t2 := Subtype.ext heq
    have h := congrArg e hsub
    simpa using h
  · intro x hx
    refine ⟨e ⟨x, hI hx⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub : e.symm (e ⟨x, hI hx⟩) = ⟨x, hI hx⟩ := e.symm_apply_apply _
      rw [hsub]
      exact hx
    · have hsub : e.symm (e ⟨x, hI hx⟩) = ⟨x, hI hx⟩ := e.symm_apply_apply _
      simp [hsub]

/-- There is a permutation sending one finset onto another of the same cardinality. -/
private lemma exists_perm_image_eq_of_card_eq
    {α : Type*} [Fintype α] [DecidableEq α] {S1 S2 : Finset α}
    (h : S1.card = S2.card) :
    ∃ σ : Equiv.Perm α, S1.image σ = S2 := by
  classical
  let p1 : α → Prop := fun x => x ∈ S1
  let p2 : α → Prop := fun x => x ∈ S2
  let eS : S1 ≃ S2 := Finset.equivOfCardEq h
  have hcard_compl : Fintype.card {x : α // ¬ p1 x} = Fintype.card {x : α // ¬ p2 x} := by
    have hp1 : Fintype.card {x : α // p1 x} = S1.card := by
      simp [p1]
    have hp2 : Fintype.card {x : α // p2 x} = S2.card := by
      simp [p2]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hp1, hp2, h]
  let eC : {x : α // ¬ p1 x} ≃ {x : α // ¬ p2 x} := Fintype.equivOfCardEq hcard_compl
  let f1 : ({x : α // p1 x} ⊕ {x : α // ¬ p1 x}) ≃ α := Equiv.sumCompl p1
  let f2 : ({x : α // p2 x} ⊕ {x : α // ¬ p2 x}) ≃ α := Equiv.sumCompl p2
  let σ : Equiv.Perm α := f1.symm.trans ((Equiv.sumCongr eS eC).trans f2)
  refine ⟨σ, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have h1 : f1.symm x = Sum.inl ⟨x, hx⟩ := by
      dsimp [f1]
      exact Equiv.sumCompl_symm_apply_of_pos hx
    have hσx : σ x = (eS ⟨x, hx⟩).1 := by
      dsimp [σ]
      rw [h1]
      rfl
    rw [hσx]
    exact (eS ⟨x, hx⟩).2
  · rw [Finset.card_image_of_injective _ σ.injective, h]

/-- Fibers of `π ↦ J.image π` over two subsets of equal cardinality have equal size. -/
private lemma permImageFiber_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    (J S1 S2 : Finset α)
    (h1 : S1.card = J.card) (h2 : S2.card = J.card) :
    ((Finset.univ : Finset (Equiv.Perm α)).filter fun π : Equiv.Perm α =>
        J.image π = S1).card =
    ((Finset.univ : Finset (Equiv.Perm α)).filter fun π : Equiv.Perm α =>
        J.image π = S2).card := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_image_eq_of_card_eq (S1 := S1) (S2 := S2) (h1.trans h2.symm)
  refine Finset.card_bij (fun π _ => σ * π) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    change J.image (σ ∘ π) = S2
    rw [← Finset.image_image, hπ, hσ]
  · intro π1 _ π2 _ heq
    exact mul_left_cancel heq
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    refine ⟨σ⁻¹ * π, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change J.image (⇑(σ⁻¹) ∘ ⇑π) = S1
      rw [← Finset.image_image, hπ, ← hσ, Finset.image_image]
      have hcomp : ⇑(σ⁻¹) ∘ ⇑σ = id := by
        ext x
        simp
      rw [hcomp, Finset.image_id]
    · calc σ * (σ⁻¹ * π) = (σ * σ⁻¹) * π := (mul_assoc σ σ⁻¹ π).symm
        _ = 1 * π := by rw [mul_inv_cancel]
        _ = π := one_mul π

/-! ## Term 1: bad core size via the hypergeometric Chernoff bound -/

private lemma badSize_prob_le
    {n : ℕ} (hn : 100 ≤ n)
    (δ0 : ℝ) (hδ0_pos : 0 < δ0) (hδ0_lt : δ0 < 1 / 100)
    (Jcl Kcl : Finset (Fin n))
    (hJcl : (1 - 2 * δ0) * (n : ℝ) ≤ (Jcl.card : ℝ))
    (hKcl : (1 - 2 * δ0) * (n : ℝ) ≤ (Kcl.card : ℝ)) :
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
        ¬ ((1 - 5 * δ0) * (n : ℝ) ≤ ((coreI Jcl Kcl π).card : ℝ))).card : ℝ) /
      (Nat.factorial n : ℝ) ≤
      ((n : ℝ) + 1) * Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2) := by
  classical
  let BadSize : Finset (Equiv.Perm (Fin n)) :=
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
      ¬ ((1 - 5 * δ0) * (n : ℝ) ≤ ((coreI Jcl Kcl π).card : ℝ))
  change (BadSize.card : ℝ) / (Nat.factorial n : ℝ) ≤
      ((n : ℝ) + 1) * Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2)
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2δ : (0 : ℝ) < 1 - 2 * δ0 := by linarith
  have hkpos_R : (0 : ℝ) < (Jcl.card : ℝ) := by
    have hprod : 0 < (1 - 2 * δ0) * (n : ℝ) := mul_pos h2δ hnpos
    exact lt_of_lt_of_le hprod hJcl
  have hkpos : 0 < Jcl.card := by exact_mod_cast hkpos_R
  have hKpos_R : (0 : ℝ) < (Kcl.card : ℝ) := by
    have hprod : 0 < (1 - 2 * δ0) * (n : ℝ) := mul_pos h2δ hnpos
    exact lt_of_lt_of_le hprod hKcl
  have hKpos : 0 < Kcl.card := by exact_mod_cast hKpos_R
  by_cases hkn : Jcl.card = n
  · have hJcl_univ : Jcl = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa using hkn
    have hEmpty : BadSize = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro π hπ
      have hnot : ¬ ((1 - 5 * δ0) * (n : ℝ) ≤ ((coreI Jcl Kcl π).card : ℝ)) := by
        have h := hπ
        simp only [BadSize, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h
      apply hnot
      have hcard : (coreI Jcl Kcl π).card = Kcl.card := by
        rw [coreI_card_eq_image_inter Jcl Kcl π]
        have himg : Jcl.image π = Finset.univ := by
          ext y
          constructor
          · intro _; exact Finset.mem_univ y
          · intro _
            obtain ⟨x, hx⟩ := π.surjective y
            exact Finset.mem_image.mpr ⟨x, by rw [hJcl_univ]; exact Finset.mem_univ x, hx⟩
        rw [himg, Finset.univ_inter]
      rw [hcard]
      have hcoef : (1 - 5 * δ0) ≤ 1 - 2 * δ0 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef hnpos.le
      linarith
    rw [hEmpty]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  · have hkn_le : Jcl.card ≤ n := by
      calc Jcl.card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ Jcl)
        _ = n := by simp
    have hk_lt_n : Jcl.card < n := lt_of_le_of_ne hkn_le hkn
    let cond : Finset (Fin n) → Prop := fun S =>
      ((S ∩ Kcl).card : ℝ) ≤
        (1 - δ0) * ((Jcl.card : ℝ) / (n : ℝ)) * (Kcl.card : ℝ)
    let Aset : Finset (Finset (Fin n)) :=
      ((Finset.univ : Finset (Fin n)).powersetCard Jcl.card).filter cond
    have hHPZ := hpz_fixsum_chernoff (T := Kcl) (k := Jcl.card) (δ := δ0)
      hkpos hk_lt_n hKpos hδ0_pos (by linarith)
    have hchoose_pos : (0 : ℝ) < (Nat.choose n Jcl.card : ℝ) := by
      have h : 0 < Nat.choose n Jcl.card := Nat.choose_pos (le_of_lt hk_lt_n)
      exact_mod_cast h
    have hAset_le : (Aset.card : ℝ) ≤
        ((n : ℝ) + 1) * Real.exp (-(δ0 ^ 2 * ((Jcl.card : ℝ) / (n : ℝ)) *
          (Kcl.card : ℝ)) / 2) * (Nat.choose n Jcl.card : ℝ) := by
      have h := (div_le_iff₀ hchoose_pos).mp hHPZ
      simpa [Aset, cond] using h
    have hExp_le : Real.exp (-(δ0 ^ 2 * ((Jcl.card : ℝ) / (n : ℝ)) * (Kcl.card : ℝ)) / 2) ≤
        Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2) := by
      apply Real.exp_le_exp.mpr
      have hratio : (1 - 2 * δ0) ≤ (Jcl.card : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hnpos]
        exact hJcl
      have hprod_le : (1 - 2 * δ0) * ((1 - 2 * δ0) * (n : ℝ)) ≤
          ((Jcl.card : ℝ) / (n : ℝ)) * (Kcl.card : ℝ) := by
        apply mul_le_mul hratio hKcl ?_ ?_
        · exact mul_nonneg h2δ.le hnpos.le
        · exact div_nonneg (Nat.cast_nonneg (α := ℝ) _) hnpos.le
      have hprod_eq : (1 - 2 * δ0) * ((1 - 2 * δ0) * (n : ℝ)) =
          (1 - 2 * δ0) ^ 2 * (n : ℝ) := by ring
      rw [hprod_eq] at hprod_le
      have hmul := mul_le_mul_of_nonneg_left hprod_le (sq_nonneg δ0)
      have hleft_eq : δ0 ^ 2 * ((1 - 2 * δ0) ^ 2 * (n : ℝ)) =
          δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ) := by ring
      have hright_eq : δ0 ^ 2 * (((Jcl.card : ℝ) / (n : ℝ)) * (Kcl.card : ℝ)) =
          δ0 ^ 2 * ((Jcl.card : ℝ) / (n : ℝ)) * (Kcl.card : ℝ) := by ring
      rw [hleft_eq, hright_eq] at hmul
      linarith
    have hExp_factor_le : ((n : ℝ) + 1) *
        Real.exp (-(δ0 ^ 2 * ((Jcl.card : ℝ) / (n : ℝ)) * (Kcl.card : ℝ)) / 2) ≤
        ((n : ℝ) + 1) * Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2) := by
      apply mul_le_mul_of_nonneg_left hExp_le
      linarith
    have hAset_le_final : (Aset.card : ℝ) ≤
        ((n : ℝ) + 1) * Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2) *
          (Nat.choose n Jcl.card : ℝ) := by
      calc (Aset.card : ℝ)
          ≤ ((n : ℝ) + 1) * Real.exp (-(δ0 ^ 2 * ((Jcl.card : ℝ) / (n : ℝ)) *
              (Kcl.card : ℝ)) / 2) * (Nat.choose n Jcl.card : ℝ) := hAset_le
        _ ≤ ((n : ℝ) + 1) * Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2) *
              (Nat.choose n Jcl.card : ℝ) := by
              apply mul_le_mul_of_nonneg_right hExp_factor_le (Nat.cast_nonneg (α := ℝ) _)
    let BadPerms : Finset (Equiv.Perm (Fin n)) :=
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π : Equiv.Perm (Fin n) =>
        Jcl.image π ∈ Aset
    have hBad_subset : BadSize ⊆ BadPerms := by
      intro π hπ
      have hnot : ¬ ((1 - 5 * δ0) * (n : ℝ) ≤ ((coreI Jcl Kcl π).card : ℝ)) := by
        have h := hπ
        simp only [BadSize, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h
      have hpow : Jcl.image π ∈
          (Finset.univ : Finset (Fin n)).powersetCard Jcl.card := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        exact Finset.card_image_of_injective _ π.injective
      have hcond : cond (Jcl.image π) := by
        have hcorecard : ((coreI Jcl Kcl π).card : ℝ) =
            (((Jcl.image π) ∩ Kcl).card : ℝ) := by
          exact_mod_cast (coreI_card_eq_image_inter Jcl Kcl π)
        have hlt : ((coreI Jcl Kcl π).card : ℝ) < (1 - 5 * δ0) * (n : ℝ) := not_le.mp hnot
        rw [hcorecard] at hlt
        have hratio : (1 - 2 * δ0) ≤ (Jcl.card : ℝ) / (n : ℝ) := by
          rw [le_div_iff₀ hnpos]
          exact hJcl
        have hprod1 : (1 - 2 * δ0) * ((1 - 2 * δ0) * (n : ℝ)) ≤
            ((Jcl.card : ℝ) / (n : ℝ)) * (Kcl.card : ℝ) := by
          apply mul_le_mul hratio hKcl ?_ ?_
          · exact mul_nonneg h2δ.le hnpos.le
          · exact div_nonneg (Nat.cast_nonneg (α := ℝ) _) hnpos.le
        have hprod1' : (1 - 2 * δ0) ^ 2 * (n : ℝ) ≤
            ((Jcl.card : ℝ) / (n : ℝ)) * (Kcl.card : ℝ) := by
          have hring : (1 - 2 * δ0) * ((1 - 2 * δ0) * (n : ℝ)) =
              (1 - 2 * δ0) ^ 2 * (n : ℝ) := by ring
          rwa [hring] at hprod1
        have hcoefD : 0 ≤ 1 - δ0 := by linarith
        have hprod2 : (1 - δ0) * ((1 - 2 * δ0) ^ 2 * (n : ℝ)) ≤
            (1 - δ0) * (((Jcl.card : ℝ) / (n : ℝ)) * (Kcl.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod1' hcoefD
        have hpoly : (1 - 5 * δ0) * (n : ℝ) ≤
            (1 - δ0) * ((1 - 2 * δ0) ^ 2 * (n : ℝ)) := by
          have hcoef5 : (1 - 5 * δ0) ≤ (1 - δ0) * (1 - 2 * δ0) ^ 2 := by
            have hdiff : (1 - δ0) * (1 - 2 * δ0) ^ 2 - (1 - 5 * δ0) =
                4 * δ0 ^ 2 * (2 - δ0) := by ring
            have hnonneg : 0 ≤ 4 * δ0 ^ 2 * (2 - δ0) := by
              have h2 : 0 ≤ 2 - δ0 := by linarith
              exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg δ0)) h2
            linarith
          calc (1 - 5 * δ0) * (n : ℝ)
              ≤ ((1 - δ0) * (1 - 2 * δ0) ^ 2) * (n : ℝ) :=
                  mul_le_mul_of_nonneg_right hcoef5 hnpos.le
            _ = (1 - δ0) * ((1 - 2 * δ0) ^ 2 * (n : ℝ)) := by rw [mul_assoc]
        have hright_assoc : (1 - δ0) * (((Jcl.card : ℝ) / (n : ℝ)) * (Kcl.card : ℝ)) =
            (1 - δ0) * ((Jcl.card : ℝ) / (n : ℝ)) * (Kcl.card : ℝ) := by ring
        dsimp [cond]
        linarith
      simp only [BadPerms, Aset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpow, hcond⟩
    let c : ℕ :=
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π : Equiv.Perm (Fin n) =>
        Jcl.image π = Jcl).card
    have hfiber : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard Jcl.card,
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π : Equiv.Perm (Fin n) =>
          Jcl.image π = S).card = c := by
      intro S hS
      have hScard : S.card = Jcl.card := (Finset.mem_powersetCard.mp hS).2
      exact permImageFiber_card_eq Jcl S Jcl hScard rfl
    have hBadPerms_sum : BadPerms.card =
        ∑ S ∈ Aset, ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          fun π : Equiv.Perm (Fin n) =>
          Jcl.image π = S).card := by
      have hmap : (BadPerms : Set (Equiv.Perm (Fin n))).MapsTo
          (fun π : Equiv.Perm (Fin n) => Jcl.image π) (Aset : Set (Finset (Fin n))) := by
        intro π hπ
        have h : π ∈ BadPerms := Finset.mem_coe.mp hπ
        dsimp only [BadPerms] at h
        exact Finset.mem_coe.mpr (Finset.mem_filter.mp h).2
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := fun π : Equiv.Perm (Fin n) => Jcl.image π)
        (s := BadPerms) (t := Aset) (H := hmap)
      rw [h1]
      apply Finset.sum_congr rfl
      intro S hS
      congr 1
      ext π
      simp only [BadPerms, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hEq⟩; exact hEq
      · intro hEq
        refine ⟨?_, hEq⟩
        rw [hEq]
        exact hS
    have hBadPerms_card : BadPerms.card = Aset.card * c := by
      rw [hBadPerms_sum]
      calc ∑ S ∈ Aset, ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            fun π : Equiv.Perm (Fin n) =>
            Jcl.image π = S).card
          = ∑ _S ∈ Aset, c := by
              apply Finset.sum_congr rfl
              intro S hS
              have hS' : S ∈ (Finset.univ : Finset (Fin n)).powersetCard Jcl.card := by
                have h := hS
                simp only [Aset, Finset.mem_filter] at h
                exact h.1
              exact hfiber S hS'
        _ = Aset.card * c := by simp [Finset.sum_const, smul_eq_mul]
    have hTotal_sum : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard Jcl.card,
          ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π : Equiv.Perm (Fin n) =>
            Jcl.image π = S).card := by
      exact Finset.card_eq_sum_card_fiberwise
        (f := fun π : Equiv.Perm (Fin n) => Jcl.image π)
        (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
        (t := (Finset.univ : Finset (Fin n)).powersetCard Jcl.card)
        (H := fun π _ => Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, Finset.card_image_of_injective _ π.injective⟩)
    have hTotal_card : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
        ((Finset.univ : Finset (Fin n)).powersetCard Jcl.card).card * c := by
      rw [hTotal_sum]
      calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard Jcl.card,
            ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              fun π : Equiv.Perm (Fin n) =>
              Jcl.image π = S).card
          = ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard Jcl.card, c := by
              apply Finset.sum_congr rfl
              intro S hS
              exact hfiber S hS
        _ = ((Finset.univ : Finset (Fin n)).powersetCard Jcl.card).card * c := by
              simp [Finset.sum_const, smul_eq_mul]
    have hfac_eq_nat : Nat.factorial n = Nat.choose n Jcl.card * c := by
      have hu : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = Nat.factorial n := by
        rw [Finset.card_univ, Fintype.card_perm]
        simp
      rw [← hu, hTotal_card, Finset.card_powersetCard]
      simp
    have hBad_le : (BadSize.card : ℝ) ≤
        ((n : ℝ) + 1) * Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2) *
          (Nat.factorial n : ℝ) := by
      have h1 : BadSize.card ≤ BadPerms.card := Finset.card_le_card hBad_subset
      have h2 : BadSize.card ≤ Aset.card * c := le_trans h1 (le_of_eq hBadPerms_card)
      have h2R : (BadSize.card : ℝ) ≤ (Aset.card : ℝ) * (c : ℝ) := by exact_mod_cast h2
      have h3 : (Aset.card : ℝ) * (c : ℝ) ≤
          (((n : ℝ) + 1) * Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2) *
            (Nat.choose n Jcl.card : ℝ)) * (c : ℝ) :=
        mul_le_mul_of_nonneg_right hAset_le_final (Nat.cast_nonneg (α := ℝ) c)
      have h4 : ((Nat.choose n Jcl.card : ℝ) * (c : ℝ)) = (Nat.factorial n : ℝ) := by
        have h := congrArg (fun m : ℕ => (m : ℝ)) hfac_eq_nat
        push_cast at h
        exact h.symm
      calc (BadSize.card : ℝ)
          ≤ (Aset.card : ℝ) * (c : ℝ) := h2R
        _ ≤ (((n : ℝ) + 1) * Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2) *
              (Nat.choose n Jcl.card : ℝ)) * (c : ℝ) := h3
        _ = ((n : ℝ) + 1) * Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2) *
              ((Nat.choose n Jcl.card : ℝ) * (c : ℝ)) := by
              exact mul_assoc _ _ _
        _ = ((n : ℝ) + 1) * Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2) *
              (Nat.factorial n : ℝ) := by
              rw [h4]
    rw [div_le_iff₀ (show (0 : ℝ) < (Nat.factorial n : ℝ) by
      exact_mod_cast Nat.factorial_pos n)]
    exact hBad_le

/-! ## Symmetry for core index sets -/

private lemma exists_perm_preserving_finset
    {α : Type*} [Fintype α] [DecidableEq α] (J I1 I2 : Finset α)
    (hI1 : I1 ⊆ J) (hI2 : I2 ⊆ J) (hcard : I1.card = I2.card) :
    ∃ σ : Equiv.Perm α, (∀ x, σ x ∈ J ↔ x ∈ J) ∧ I2.image σ = I1 := by
  classical
  let S2 : Finset J := Finset.univ.filter fun x : J => x.1 ∈ I2
  let S1 : Finset J := Finset.univ.filter fun x : J => x.1 ∈ I1
  have hS2card : S2.card = I2.card := by
    have himg : S2.image Subtype.val = I2 := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        have hy' : y.1 ∈ I2 := by simpa [S2] using hy
        exact hy'
      · intro hx
        refine Finset.mem_image.mpr ⟨⟨x, hI2 hx⟩, ?_, rfl⟩
        simp [S2, hx]
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hS1card : S1.card = I1.card := by
    have himg : S1.image Subtype.val = I1 := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        have hy' : y.1 ∈ I1 := by simpa [S1] using hy
        exact hy'
      · intro hx
        refine Finset.mem_image.mpr ⟨⟨x, hI1 hx⟩, ?_, rfl⟩
        simp [S1, hx]
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hS2S1 : S2.card = S1.card := hS2card.trans (hcard.symm.trans hS1card.symm)
  obtain ⟨τ, hτ⟩ := exists_perm_image_eq_of_card_eq (S1 := S2) (S2 := S1) hS2S1
  let σ : Equiv.Perm α := τ.extendDomain (p := fun x : α => x ∈ J) (Equiv.refl J)
  have hσ_mem : ∀ x, σ x ∈ J ↔ x ∈ J := by
    intro x
    by_cases hx : x ∈ J
    · have hσx : σ x = (τ ⟨x, hx⟩).1 := by
        dsimp [σ]
        rw [Equiv.Perm.extendDomain_apply_subtype τ (Equiv.refl J) hx]
        simp
      rw [hσx]
      constructor
      · intro _; exact hx
      · intro _; exact (τ ⟨x, hx⟩).2
    · have hσx : σ x = x := by
        dsimp [σ]
        exact Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl J) hx
      rw [hσx]
  refine ⟨σ, hσ_mem, ?_⟩
  ext z
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨x, hxI2, rfl⟩
    have hxJ : x ∈ J := hI2 hxI2
    have hxS2 : (⟨x, hxJ⟩ : J) ∈ S2 := by simp [S2, hxI2]
    have hτmem : τ ⟨x, hxJ⟩ ∈ S1 := by
      have h := Finset.mem_image_of_mem τ hxS2
      rwa [hτ] at h
    have hσx : σ x = (τ ⟨x, hxJ⟩).1 := by
      dsimp [σ]
      rw [Equiv.Perm.extendDomain_apply_subtype τ (Equiv.refl J) hxJ]
      simp
    rw [hσx]
    have hτmem' : (τ ⟨x, hxJ⟩).1 ∈ I1 := by
      have h := hτmem
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    exact hτmem'
  · intro hz
    have hzJ : z ∈ J := hI1 hz
    have hzS1 : (⟨z, hzJ⟩ : J) ∈ S1 := by simp [S1, hz]
    have hzImg : (⟨z, hzJ⟩ : J) ∈ S2.image τ := by
      rw [hτ]
      exact hzS1
    rcases Finset.mem_image.mp hzImg with ⟨y, hyS2, hyτ⟩
    have hyI2 : y.1 ∈ I2 := by
      have h := hyS2
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    refine Finset.mem_image.mpr ⟨y.1, hyI2, ?_⟩
    have hyJ : y.1 ∈ J := y.2
    have hσy : σ y.1 = (τ y).1 := by
      dsimp [σ]
      rw [Equiv.Perm.extendDomain_apply_subtype τ (Equiv.refl J) hyJ]
      simp
    simp [hσy, hyτ]

private lemma coreIFiber_card_eq
    {n : ℕ} (Jcl Kcl : Finset (Fin n)) {I1 I2 : Finset (Fin n)}
    (h1 : I1 ⊆ Jcl) (h2 : I2 ⊆ Jcl) (hcard : I1.card = I2.card) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
        coreI Jcl Kcl π = I1).card =
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
        coreI Jcl Kcl π = I2).card := by
  classical
  obtain ⟨σ, hσJ, hσI⟩ := exists_perm_preserving_finset Jcl I1 I2 h1 h2 hcard
  have hσJ_inv : ∀ x, σ⁻¹ x ∈ Jcl ↔ x ∈ Jcl := by
    intro x
    have h := (hσJ (σ⁻¹ x)).symm
    simpa using h
  have hσI_inv : I1.image (fun x => σ⁻¹ x) = I2 := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨x, hxI1, hxy⟩
      have hxI2 : x ∈ I2.image σ := by
        rw [hσI]
        exact hxI1
      rcases Finset.mem_image.mp hxI2 with ⟨z, hzI2, hz⟩
      have hyz : y = z := by
        calc y = σ⁻¹ x := hxy.symm
          _ = σ⁻¹ (σ z) := by rw [hz]
          _ = z := by simp
      rwa [hyz]
    · intro hy
      refine Finset.mem_image.mpr ⟨σ y, ?_, ?_⟩
      · rw [← hσI]
        exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
      · simp
  have hstep : ∀ (ρ : Equiv.Perm (Fin n)) (A B : Finset (Fin n)),
      (∀ x, ρ x ∈ Jcl ↔ x ∈ Jcl) → B.image ρ = A → B ⊆ Jcl →
      ∀ π : Equiv.Perm (Fin n), coreI Jcl Kcl π = A →
        coreI Jcl Kcl (π * ρ) = B := by
    intro ρ A B hρJ hρI hBsub π hπ
    ext x
    simp only [coreI, Finset.mem_filter]
    constructor
    · rintro ⟨hxJ, hxK⟩
      have hρxJ : ρ x ∈ Jcl := (hρJ x).mpr hxJ
      have hρxA : ρ x ∈ A := by
        have hmem : ρ x ∈ coreI Jcl Kcl π := by
          simp only [coreI, Finset.mem_filter]
          exact ⟨hρxJ, hxK⟩
        rwa [hπ] at hmem
      rw [← hρI] at hρxA
      rcases Finset.mem_image.mp hρxA with ⟨y, hyB, hy⟩
      have hxy : x = y := by
        apply ρ.injective
        exact hy.symm
      rw [hxy]
      exact hyB
    · intro hxB
      have hxJ : x ∈ Jcl := hBsub hxB
      have hρxJ : ρ x ∈ Jcl := (hρJ x).mpr hxJ
      have hρxA : ρ x ∈ A := by
        rw [← hρI]
        exact Finset.mem_image.mpr ⟨x, hxB, rfl⟩
      have hπmem : ρ x ∈ coreI Jcl Kcl π := by
        rw [hπ]
        exact hρxA
      have hρxK : π (ρ x) ∈ Kcl := by
        have h := hπmem
        simp only [coreI, Finset.mem_filter] at h
        exact h.2
      exact ⟨hxJ, hρxK⟩
  have hforward := hstep σ I1 I2 hσJ hσI h2
  have hback := hstep σ⁻¹ I2 I1 hσJ_inv hσI_inv h1
  refine Finset.card_bij (fun π _ => π * σ) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact hforward π hπ
  · intro π1 _ π2 _ heq
    exact mul_right_cancel heq
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    refine ⟨π * σ⁻¹, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hback π hπ
    · calc (π * σ⁻¹) * σ = π * (σ⁻¹ * σ) := by rw [mul_assoc]
        _ = π * 1 := by rw [inv_mul_cancel]
        _ = π := by rw [mul_one]

private lemma coreI_stratum_filter_le
    {n : ℕ} (Jcl Kcl : Finset (Fin n)) (m : ℕ)
    (P : Finset (Fin n) → Prop) [DecidablePred P] (B : ℝ)
    (hB : (((Jcl.powersetCard m).filter P).card : ℝ) ≤
      B * (Nat.choose Jcl.card m : ℝ)) :
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
        (coreI Jcl Kcl π).card = m ∧ P (coreI Jcl Kcl π)).card : ℝ) ≤
      B * (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
        (coreI Jcl Kcl π).card = m).card : ℝ) := by
  classical
  let U : Finset (Equiv.Perm (Fin n)) := Finset.univ
  let Total : Finset (Finset (Fin n)) := Jcl.powersetCard m
  let BadSubsets : Finset (Finset (Fin n)) := Total.filter P
  let Stratum : Finset (Equiv.Perm (Fin n)) :=
    U.filter fun π => (coreI Jcl Kcl π).card = m
  let BadStratum : Finset (Equiv.Perm (Fin n)) :=
    U.filter fun π => (coreI Jcl Kcl π).card = m ∧ P (coreI Jcl Kcl π)
  change (BadStratum.card : ℝ) ≤ B * (Stratum.card : ℝ)
  have hB' : (BadSubsets.card : ℝ) ≤ B * (Nat.choose Jcl.card m : ℝ) := by
    simpa [BadSubsets, Total] using hB
  have hTotalCard : Total.card = Nat.choose Jcl.card m := by
    dsimp [Total]
    exact Finset.card_powersetCard m Jcl
  by_cases hne : Total.Nonempty
  · let I0 : Finset (Fin n) := Classical.choose hne
    have hI0mem : I0 ∈ Total := Classical.choose_spec hne
    have hI0mem' : I0 ∈ Jcl.powersetCard m := by simpa [Total] using hI0mem
    have hI0sub : I0 ⊆ Jcl := (Finset.mem_powersetCard.mp hI0mem').1
    have hI0card : I0.card = m := (Finset.mem_powersetCard.mp hI0mem').2
    let c : ℕ := (U.filter fun π => coreI Jcl Kcl π = I0).card
    have hfib : ∀ I ∈ Total, (U.filter fun π => coreI Jcl Kcl π = I).card = c := by
      intro I hI
      have hItotal : I ∈ Jcl.powersetCard m := by simpa [Total] using hI
      have hIsub : I ⊆ Jcl := (Finset.mem_powersetCard.mp hItotal).1
      have hIcard : I.card = m := (Finset.mem_powersetCard.mp hItotal).2
      simpa [c] using coreIFiber_card_eq Jcl Kcl hIsub hI0sub (hIcard.trans hI0card.symm)
    have hStratum_sum : Stratum.card =
        ∑ I ∈ Total, (U.filter fun π => coreI Jcl Kcl π = I).card := by
      have hmap : (Stratum : Set (Equiv.Perm (Fin n))).MapsTo
          (fun π => coreI Jcl Kcl π) Total := by
        intro π hπ
        have hcard : (coreI Jcl Kcl π).card = m := by
          have h : π ∈ Stratum := Finset.mem_coe.mp hπ
          dsimp only [Stratum, U] at h
          exact (Finset.mem_filter.mp h).2
        dsimp [Total]
        exact Finset.mem_powersetCard.mpr ⟨coreI_subset Jcl Kcl π, hcard⟩
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := fun π : Equiv.Perm (Fin n) => coreI Jcl Kcl π)
        (s := Stratum) (t := Total) (H := hmap)
      rw [h1]
      apply Finset.sum_congr rfl
      intro I hI
      congr 1
      ext π
      simp only [Stratum, U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hEq⟩; exact hEq
      · intro hEq
        have hItotal : I ∈ Jcl.powersetCard m := by simpa [Total] using hI
        refine ⟨?_, hEq⟩
        rw [hEq]
        exact (Finset.mem_powersetCard.mp hItotal).2
    have hStratum_card : Stratum.card = Total.card * c := by
      rw [hStratum_sum]
      calc ∑ I ∈ Total, (U.filter fun π => coreI Jcl Kcl π = I).card
          = ∑ _I ∈ Total, c := by
              apply Finset.sum_congr rfl
              intro I hI
              exact hfib I hI
        _ = Total.card * c := by simp [Finset.sum_const, smul_eq_mul]
    have hBadSum : BadStratum.card =
        ∑ I ∈ BadSubsets, (U.filter fun π => coreI Jcl Kcl π = I).card := by
      have hmap : (BadStratum : Set (Equiv.Perm (Fin n))).MapsTo
          (fun π => coreI Jcl Kcl π) BadSubsets := by
        intro π hπ
        have hπ' : (coreI Jcl Kcl π).card = m ∧ P (coreI Jcl Kcl π) := by
          have h : π ∈ BadStratum := Finset.mem_coe.mp hπ
          dsimp only [BadStratum, U] at h
          exact (Finset.mem_filter.mp h).2
        dsimp [BadSubsets, Total]
        refine Finset.mem_filter.mpr ⟨?_, hπ'.2⟩
        exact Finset.mem_powersetCard.mpr ⟨coreI_subset Jcl Kcl π, hπ'.1⟩
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := fun π : Equiv.Perm (Fin n) => coreI Jcl Kcl π)
        (s := BadStratum) (t := BadSubsets) (H := hmap)
      rw [h1]
      apply Finset.sum_congr rfl
      intro I hI
      congr 1
      ext π
      have hIBad : I ∈ Jcl.powersetCard m ∧ P I := by
        have h := hI
        simp only [BadSubsets, Total, Finset.mem_filter] at h
        exact h
      have hIP : P I := hIBad.2
      have hIcard : I.card = m := (Finset.mem_powersetCard.mp hIBad.1).2
      simp only [BadStratum, U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hEq⟩; exact hEq
      · intro hEq
        refine ⟨?_, hEq⟩
        rw [hEq]
        exact ⟨hIcard, hIP⟩
    have hBad_card : BadStratum.card = BadSubsets.card * c := by
      rw [hBadSum]
      calc ∑ I ∈ BadSubsets, (U.filter fun π => coreI Jcl Kcl π = I).card
          = ∑ _I ∈ BadSubsets, c := by
              apply Finset.sum_congr rfl
              intro I hI
              have hItotal : I ∈ Jcl.powersetCard m := by
                have h := hI
                simp only [BadSubsets, Total, Finset.mem_filter] at h
                exact h.1
              exact hfib I hItotal
        _ = BadSubsets.card * c := by simp [Finset.sum_const, smul_eq_mul]
    have hStr_eq_R : (Stratum.card : ℝ) = (Nat.choose Jcl.card m : ℝ) * (c : ℝ) := by
      rw [hStratum_card, hTotalCard]
      rw [Nat.cast_mul]
    have hBad_eq_R : (BadStratum.card : ℝ) = (BadSubsets.card : ℝ) * (c : ℝ) := by
      rw [hBad_card]
      rw [Nat.cast_mul]
    calc (BadStratum.card : ℝ)
        = (BadSubsets.card : ℝ) * (c : ℝ) := hBad_eq_R
      _ ≤ (B * (Nat.choose Jcl.card m : ℝ)) * (c : ℝ) :=
            mul_le_mul_of_nonneg_right hB' (Nat.cast_nonneg (α := ℝ) c)
      _ = B * ((Nat.choose Jcl.card m : ℝ) * (c : ℝ)) := by ring
      _ = B * (Stratum.card : ℝ) := by rw [hStr_eq_R]
  · have hTotal_empty : Total = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hBadSub_empty : BadSubsets = ∅ := by
      dsimp [BadSubsets]
      rw [hTotal_empty]
      simp
    have hStratum_empty : Stratum = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro π hπ
      have hcard : (coreI Jcl Kcl π).card = m := by
        have h := hπ
        simp only [Stratum, U, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h
      have hmemTotal : coreI Jcl Kcl π ∈ Total := by
        dsimp [Total]
        exact Finset.mem_powersetCard.mpr ⟨coreI_subset Jcl Kcl π, hcard⟩
      rw [hTotal_empty] at hmemTotal
      exact Finset.notMem_empty _ hmemTotal
    have hBadStratum_empty : BadStratum = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro π hπ
      have hπ' : (coreI Jcl Kcl π).card = m ∧ P (coreI Jcl Kcl π) := by
        have h := hπ
        simp only [BadStratum, U, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h
      have hmemBad : coreI Jcl Kcl π ∈ BadSubsets :=
        by
          dsimp [BadSubsets, Total]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨coreI_subset Jcl Kcl π, hπ'.1⟩, hπ'.2⟩
      rw [hBadSub_empty] at hmemBad
      exact Finset.notMem_empty _ hmemBad
    rw [hBadStratum_empty, hStratum_empty]
    simp

private lemma failSet_card_le
    {n : ℕ} (η0 : ℝ) (hη0_pos : 0 < η0)
    (Jcl : Finset (Fin n)) (a : Fin n → ℤ)
    (ha_pnc : PrimeNonConcentrated Jcl a η0)
    (m : ℕ) (hm0 : 0 < m) (hmK : m < Jcl.card)
    (p : ℕ) (hp : Nat.Prime p) (r : ℤ) :
    (((Jcl.powersetCard m).filter fun I =>
        (1 - η0 / 2) * (m : ℝ) <
          ((I.filter fun i => a i % (p : ℤ) = r).card : ℝ)).card : ℝ) ≤
      ((Jcl.card : ℝ) + 1) * Real.exp (-(η0 * (m : ℝ)) / 8) *
        (Nat.choose Jcl.card m : ℝ) := by
  classical
  let Cr : Finset (Fin n) := Jcl.filter fun i => a i % (p : ℤ) = r
  let Tj : Finset (Fin n) := Jcl.filter fun i => ¬ (a i % (p : ℤ) = r)
  have hpart : Cr.card + Tj.card = Jcl.card := by
    dsimp [Cr, Tj]
    exact Finset.card_filter_add_card_filter_not (s := Jcl)
      (p := fun i => a i % (p : ℤ) = r)
  have hpnc : (Cr.card : ℝ) ≤ (1 - η0) * (Jcl.card : ℝ) := by
    have h := ha_pnc p hp r
    simpa [Cr] using h
  have hpartR : (Cr.card : ℝ) + (Tj.card : ℝ) = (Jcl.card : ℝ) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hpart
    push_cast at h
    exact h
  have hpnc' : (Cr.card : ℝ) ≤ (Jcl.card : ℝ) - η0 * (Jcl.card : ℝ) := by
    calc (Cr.card : ℝ) ≤ (1 - η0) * (Jcl.card : ℝ) := hpnc
      _ = (Jcl.card : ℝ) - η0 * (Jcl.card : ℝ) := by ring
  have hTj_ge : η0 * (Jcl.card : ℝ) ≤ (Tj.card : ℝ) := by linarith
  have hKpos_nat : 0 < Jcl.card := lt_trans hm0 hmK
  have hKpos : (0 : ℝ) < (Jcl.card : ℝ) := by exact_mod_cast hKpos_nat
  let e : Jcl ≃ Fin Jcl.card := Finset.equivFin Jcl
  let Tfin : Finset (Fin Jcl.card) :=
    Finset.univ.filter fun t => (e.symm t).1 ∈ Tj
  have hTj_sub : Tj ⊆ Jcl := by
    intro x hx
    have h := hx
    simp only [Tj, Finset.mem_filter] at h
    exact h.1
  have hTfin_card : Tfin.card = Tj.card := by
    simpa [Tfin] using (card_filter_equiv_subtype Jcl e Tj hTj_sub)
  have hTfin_cardR : (Tfin.card : ℝ) = (Tj.card : ℝ) := by rw [hTfin_card]
  have hTfin_ge : η0 * (Jcl.card : ℝ) ≤ (Tfin.card : ℝ) := by linarith
  have hTfin_pos_R : (0 : ℝ) < (Tfin.card : ℝ) := by
    have hprod : 0 < η0 * (Jcl.card : ℝ) := mul_pos hη0_pos hKpos
    linarith
  have hTfin_pos : 0 < Tfin.card := by exact_mod_cast hTfin_pos_R
  have hprod_ge : η0 * (m : ℝ) ≤
      ((m : ℝ) / ((Jcl.card : ℕ) : ℝ)) * (Tfin.card : ℝ) := by
    have hstep : ((m : ℝ) / ((Jcl.card : ℕ) : ℝ)) * (η0 * (Jcl.card : ℝ)) = η0 * (m : ℝ) := by
      calc ((m : ℝ) / ((Jcl.card : ℕ) : ℝ)) * (η0 * (Jcl.card : ℝ))
          = η0 * (((m : ℝ) / ((Jcl.card : ℕ) : ℝ)) * (Jcl.card : ℝ)) := by ring
        _ = η0 * (m : ℝ) := by rw [div_mul_cancel₀ _ (ne_of_gt hKpos)]
    rw [← hstep]
    apply mul_le_mul_of_nonneg_left hTfin_ge
    exact div_nonneg (Nat.cast_nonneg (α := ℝ) m) hKpos.le
  let HPZset : Finset (Finset (Fin Jcl.card)) :=
    ((Finset.univ : Finset (Fin Jcl.card)).powersetCard m).filter fun S =>
      ((S ∩ Tfin).card : ℝ) ≤
        (1 - (1 / 2 : ℝ)) * ((m : ℝ) / ((Jcl.card : ℕ) : ℝ)) * (Tfin.card : ℝ)
  have hhpz := hpz_fixsum_chernoff (T := Tfin) (k := m) (δ := (1 / 2 : ℝ))
    hm0 hmK hTfin_pos (by norm_num) (by norm_num)
  let FailSet : Finset (Finset (Fin n)) :=
    (Jcl.powersetCard m).filter fun I =>
      (1 - η0 / 2) * (m : ℝ) <
        ((I.filter fun i => a i % (p : ℤ) = r).card : ℝ)
  change (FailSet.card : ℝ) ≤
      ((Jcl.card : ℝ) + 1) * Real.exp (-(η0 * (m : ℝ)) / 8) *
        (Nat.choose Jcl.card m : ℝ)
  let toFin : Finset (Fin n) → Finset (Fin Jcl.card) := fun I =>
    (Finset.univ : Finset (Fin Jcl.card)).filter fun t => (e.symm t).1 ∈ I
  have htoFin_card : ∀ I : Finset (Fin n), I ⊆ Jcl → (toFin I).card = I.card := by
    intro I hI
    simpa [toFin] using (card_filter_equiv_subtype Jcl e I hI)
  have himg_sub : FailSet.image toFin ⊆ HPZset := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨I, hIFail, rfl⟩
    have hIFail' : I ∈ Jcl.powersetCard m ∧
        (1 - η0 / 2) * (m : ℝ) <
          ((I.filter fun i => a i % (p : ℤ) = r).card : ℝ) := by
      have h := hIFail
      simp only [FailSet, Finset.mem_filter] at h
      exact h
    have hIpow := hIFail'.1
    have hfail := hIFail'.2
    have hI_sub : I ⊆ Jcl := (Finset.mem_powersetCard.mp hIpow).1
    have hI_card : I.card = m := (Finset.mem_powersetCard.mp hIpow).2
    dsimp [HPZset]
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [htoFin_card I hI_sub, hI_card]
    · have hInter : toFin I ∩ Tfin = toFin (I ∩ Tj) := by
        ext t
        simp only [toFin, Tfin, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      have hInter_card : (toFin I ∩ Tfin).card = (I ∩ Tj).card := by
        rw [hInter, htoFin_card (I ∩ Tj) (subset_trans Finset.inter_subset_left hI_sub)]
      have hIinterTj : I ∩ Tj = I.filter fun i => ¬ (a i % (p : ℤ) = r) := by
        ext i
        simp only [Finset.mem_inter, Finset.mem_filter, Tj]
        constructor
        · rintro ⟨hiI, hiJ, hineq⟩
          exact ⟨hiI, hineq⟩
        · rintro ⟨hiI, hineq⟩
          exact ⟨hiI, hI_sub hiI, hineq⟩
      have hpartI := Finset.card_filter_add_card_filter_not (s := I)
        (p := fun i => a i % (p : ℤ) = r)
      have hpartIR : ((I.filter fun i => a i % (p : ℤ) = r).card : ℝ) +
          ((I.filter fun i => ¬ (a i % (p : ℤ) = r)).card : ℝ) = (I.card : ℝ) := by
        have h := congrArg (fun k : ℕ => (k : ℝ)) hpartI
        push_cast at h
        exact h
      have hB_lt : ((I.filter fun i => ¬ (a i % (p : ℤ) = r)).card : ℝ) <
          (η0 / 2) * (m : ℝ) := by
        have hA_gt' : (m : ℝ) - (η0 / 2) * (m : ℝ) <
            ((I.filter fun i => a i % (p : ℤ) = r).card : ℝ) := by
          have hring : (1 - η0 / 2) * (m : ℝ) = (m : ℝ) - (η0 / 2) * (m : ℝ) := by ring
          linarith
        have hsum : (m : ℝ) = ((I.filter fun i => a i % (p : ℤ) = r).card : ℝ) +
            ((I.filter fun i => ¬ (a i % (p : ℤ) = r)).card : ℝ) := by
          rw [hpartIR, hI_card]
        linarith
      have hHPZ_event : ((toFin I ∩ Tfin).card : ℝ) ≤
          (1 - (1 / 2 : ℝ)) * ((m : ℝ) / ((Jcl.card : ℕ) : ℝ)) * (Tfin.card : ℝ) := by
        rw [hInter_card, hIinterTj]
        refine le_trans hB_lt.le ?_
        have hhalf : (η0 / 2) * (m : ℝ) = (1 / 2 : ℝ) * (η0 * (m : ℝ)) := by ring
        have hrhs : (1 / 2 : ℝ) * (η0 * (m : ℝ)) ≤
            (1 / 2 : ℝ) * (((m : ℝ) / ((Jcl.card : ℕ) : ℝ)) * (Tfin.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_ge (by norm_num)
        have hrewrite : (1 - (1 / 2 : ℝ)) * ((m : ℝ) / ((Jcl.card : ℕ) : ℝ)) *
            (Tfin.card : ℝ) =
            (1 / 2 : ℝ) * (((m : ℝ) / ((Jcl.card : ℕ) : ℝ)) * (Tfin.card : ℝ)) := by ring
        rw [hrewrite]
        linarith
      exact hHPZ_event
  have htoFin_inj : ∀ I1 I2 : Finset (Fin n), I1 ⊆ Jcl → I2 ⊆ Jcl →
      toFin I1 = toFin I2 → I1 = I2 := by
    intro I1 I2 h1 h2 heq
    ext x
    constructor
    · intro hx
      have hxJ : x ∈ Jcl := h1 hx
      let t : Fin Jcl.card := e ⟨x, hxJ⟩
      have ht1 : t ∈ toFin I1 := by
        simp only [toFin, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub : e.symm t = ⟨x, hxJ⟩ := e.symm_apply_apply ⟨x, hxJ⟩
        rw [hsub]
        exact hx
      rw [heq] at ht1
      have hmem : (e.symm t).1 ∈ I2 := by
        have h := ht1
        simp only [toFin, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h
      have hsub : e.symm t = ⟨x, hxJ⟩ := e.symm_apply_apply ⟨x, hxJ⟩
      rw [hsub] at hmem
      exact hmem
    · intro hx
      have hxJ : x ∈ Jcl := h2 hx
      let t : Fin Jcl.card := e ⟨x, hxJ⟩
      have ht2 : t ∈ toFin I2 := by
        simp only [toFin, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub : e.symm t = ⟨x, hxJ⟩ := e.symm_apply_apply ⟨x, hxJ⟩
        rw [hsub]
        exact hx
      rw [← heq] at ht2
      have hmem : (e.symm t).1 ∈ I1 := by
        have h := ht2
        simp only [toFin, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact h
      have hsub : e.symm t = ⟨x, hxJ⟩ := e.symm_apply_apply ⟨x, hxJ⟩
      rw [hsub] at hmem
      exact hmem
  have hInjOn : Set.InjOn toFin (FailSet : Set (Finset (Fin n))) := by
    intro I1 hI1 I2 hI2 heq
    have hI1F : I1 ∈ FailSet := hI1
    have hI2F : I2 ∈ FailSet := hI2
    have h1 : I1 ⊆ Jcl := by
      have h := hI1F
      simp only [FailSet, Finset.mem_filter] at h
      exact (Finset.mem_powersetCard.mp h.1).1
    have h2 : I2 ⊆ Jcl := by
      have h := hI2F
      simp only [FailSet, Finset.mem_filter] at h
      exact (Finset.mem_powersetCard.mp h.1).1
    exact htoFin_inj I1 I2 h1 h2 heq
  have hcard_image : (FailSet.image toFin).card = FailSet.card :=
    Finset.card_image_of_injOn hInjOn
  have hFail_le_HPZ : FailSet.card ≤ HPZset.card := by
    calc FailSet.card = (FailSet.image toFin).card := hcard_image.symm
      _ ≤ HPZset.card := Finset.card_le_card himg_sub
  have hFailR_le : (FailSet.card : ℝ) ≤ (HPZset.card : ℝ) := by exact_mod_cast hFail_le_HPZ
  have hChoose_pos_R : (0 : ℝ) < (Nat.choose Jcl.card m : ℝ) := by
    have h : 0 < Nat.choose Jcl.card m := Nat.choose_pos (le_of_lt hmK)
    exact_mod_cast h
  have hdiv_le_HPZ : (FailSet.card : ℝ) / (Nat.choose Jcl.card m : ℝ) ≤
      ((Jcl.card : ℝ) + 1) *
        Real.exp (-((1 / 2 : ℝ) ^ 2 * ((m : ℝ) / ((Jcl.card : ℕ) : ℝ)) *
          (Tfin.card : ℝ)) / 2) := by
    have h1 : (FailSet.card : ℝ) / (Nat.choose Jcl.card m : ℝ) ≤
        (HPZset.card : ℝ) / (Nat.choose Jcl.card m : ℝ) :=
      div_le_div_of_nonneg_right hFailR_le hChoose_pos_R.le
    have h2 : (HPZset.card : ℝ) / (Nat.choose Jcl.card m : ℝ) ≤
        ((Jcl.card : ℝ) + 1) *
          Real.exp (-((1 / 2 : ℝ) ^ 2 * ((m : ℝ) / ((Jcl.card : ℕ) : ℝ)) *
            (Tfin.card : ℝ)) / 2) := by
      simpa [HPZset] using hhpz
    exact le_trans h1 h2
  have hexp_le : -((1 / 2 : ℝ) ^ 2 * ((m : ℝ) / ((Jcl.card : ℕ) : ℝ)) *
        (Tfin.card : ℝ)) / 2 ≤ -(η0 * (m : ℝ)) / 8 := by
    have hrewrite : -((1 / 2 : ℝ) ^ 2 * ((m : ℝ) / ((Jcl.card : ℕ) : ℝ)) *
          (Tfin.card : ℝ)) / 2 =
        -(1 / 8 : ℝ) * (((m : ℝ) / ((Jcl.card : ℕ) : ℝ)) * (Tfin.card : ℝ)) := by ring
    have hrhs : -(η0 * (m : ℝ)) / 8 = -(1 / 8 : ℝ) * (η0 * (m : ℝ)) := by ring
    rw [hrewrite, hrhs]
    have h := mul_le_mul_of_nonneg_left hprod_ge (by norm_num : (0 : ℝ) ≤ 1 / 8)
    linarith
  have hExp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 * ((m : ℝ) / ((Jcl.card : ℕ) : ℝ)) *
        (Tfin.card : ℝ)) / 2) ≤ Real.exp (-(η0 * (m : ℝ)) / 8) :=
    Real.exp_le_exp.mpr hexp_le
  have hFail_bound : (FailSet.card : ℝ) ≤
      ((Jcl.card : ℝ) + 1) * Real.exp (-(η0 * (m : ℝ)) / 8) *
        (Nat.choose Jcl.card m : ℝ) := by
    have h1 : (FailSet.card : ℝ) / (Nat.choose Jcl.card m : ℝ) ≤
        ((Jcl.card : ℝ) + 1) * Real.exp (-(η0 * (m : ℝ)) / 8) := by
      have hcoef : 0 ≤ (Jcl.card : ℝ) + 1 :=
        by linarith [Nat.cast_nonneg (α := ℝ) Jcl.card]
      calc (FailSet.card : ℝ) / (Nat.choose Jcl.card m : ℝ)
          ≤ ((Jcl.card : ℝ) + 1) *
              Real.exp (-((1 / 2 : ℝ) ^ 2 * ((m : ℝ) / ((Jcl.card : ℕ) : ℝ)) *
                (Tfin.card : ℝ)) / 2) := hdiv_le_HPZ
        _ ≤ ((Jcl.card : ℝ) + 1) * Real.exp (-(η0 * (m : ℝ)) / 8) :=
              mul_le_mul_of_nonneg_left hExp_le hcoef
    exact (div_le_iff₀ hChoose_pos_R).mp h1
  exact hFail_bound

private lemma badSubsets_card_le
    {n : ℕ} (hn : 100 ≤ n)
    (δ0 : ℝ) (hδ0_pos : 0 < δ0) (hδ0_lt : δ0 < 1 / 100)
    (C2 : ℝ) (hC2 : 1 ≤ C2)
    (η0 : ℝ) (hη0_pos : 0 < η0) (hη0_lt : η0 < 1)
    (Jcl : Finset (Fin n)) (a : Fin n → ℤ)
    (ha_range : ∀ j ∈ Jcl, 0 ≤ a j ∧ (a j : ℝ) ≤ C2 * (n : ℝ))
    (ha_inj : Set.InjOn a Jcl)
    (ha_pnc : PrimeNonConcentrated Jcl a η0)
    (m : ℕ)
    (hm_threshold : (1 - 5 * δ0) * (n : ℝ) ≤ (m : ℝ))
    (hm_lt : m < Jcl.card) :
    (((Jcl.powersetCard m).filter fun I =>
        ¬ PrimeNonConcentrated I a (η0 / 2)).card : ℝ) ≤
      (C2 * (n : ℝ) + 1) ^ 2 * ((Jcl.card : ℝ) + 1) *
        Real.exp (-(η0 * (m : ℝ)) / 8) *
        (Nat.choose Jcl.card m : ℝ) := by
  classical
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hC2pos : (0 : ℝ) < C2 := lt_of_lt_of_le zero_lt_one hC2
  have hm_ge2 : 2 ≤ m := by
    have hcoef : (0 : ℝ) ≤ 1 - 5 * δ0 := by linarith
    have h1 : (1 - 5 * δ0) * (100 : ℝ) ≤ (1 - 5 * δ0) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hnR hcoef
    have h2 : (95 : ℝ) < (1 - 5 * δ0) * (100 : ℝ) := by linarith
    have h3 : (95 : ℝ) < (m : ℝ) := lt_of_lt_of_le (lt_of_lt_of_le h2 h1) hm_threshold
    have h4 : (2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast h4
  have hm_pos : 0 < m := by omega
  have h_one_le : (1 : ℝ) ≤ (1 - η0 / 2) * (m : ℝ) := by
    have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    have hηcoef : (1 / 2 : ℝ) ≤ 1 - η0 / 2 := by linarith
    have hprod := mul_le_mul hηcoef hm2R (by norm_num : (0 : ℝ) ≤ 2) (by linarith)
    calc (1 : ℝ) = (1 / 2) * 2 := by norm_num
      _ ≤ (1 - η0 / 2) * (m : ℝ) := hprod
  let L : ℕ := Nat.floor (C2 * (n : ℝ))
  let Pairs : Finset (ℕ × ℕ) :=
    (((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter fun q : ℕ × ℕ => Nat.Prime q.1)
  let FailSet : ℕ × ℕ → Finset (Finset (Fin n)) := fun q =>
    (Jcl.powersetCard m).filter fun I =>
      (1 - η0 / 2) * (m : ℝ) <
        ((I.filter fun i => a i % (q.1 : ℤ) = (q.2 : ℤ)).card : ℝ)
  have hPairs_card_real : (Pairs.card : ℝ) ≤ (C2 * (n : ℝ) + 1) ^ 2 := by
    have hnat : Pairs.card ≤ (L + 1) ^ 2 := by
      calc Pairs.card ≤ ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).card := by
            apply Finset.card_le_card
            intro q hq
            have h := hq
            simp only [Pairs, Finset.mem_filter] at h
            exact h.1
        _ = (L + 1) * (L + 1) := by simp [Finset.card_product]
        _ = (L + 1) ^ 2 := by ring
    have hLle : (L : ℝ) ≤ C2 * (n : ℝ) := by
      dsimp [L]
      exact Nat.floor_le (mul_nonneg hC2pos.le hnpos.le)
    have h1 : (Pairs.card : ℝ) ≤ (((L + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    have h2 : (((L + 1) ^ 2 : ℕ) : ℝ) = ((L : ℝ) + 1) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have hbase : (L : ℝ) + 1 ≤ C2 * (n : ℝ) + 1 := by linarith
    have h3 : ((L : ℝ) + 1) ^ 2 ≤ (C2 * (n : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) hbase 2
    calc (Pairs.card : ℝ) ≤ (((L + 1) ^ 2 : ℕ) : ℝ) := h1
      _ = ((L : ℝ) + 1) ^ 2 := h2
      _ ≤ (C2 * (n : ℝ) + 1) ^ 2 := h3
  let BadSubsets : Finset (Finset (Fin n)) :=
    (Jcl.powersetCard m).filter fun I => ¬ PrimeNonConcentrated I a (η0 / 2)
  have hsub : BadSubsets ⊆ Pairs.biUnion FailSet := by
    intro I hIBad
    have hIBad' : I ∈ Jcl.powersetCard m ∧ ¬ PrimeNonConcentrated I a (η0 / 2) := by
      have h := hIBad
      simp only [BadSubsets, Finset.mem_filter] at h
      exact h
    have hIpow := hIBad'.1
    have hnot := hIBad'.2
    have hIsub : I ⊆ Jcl := (Finset.mem_powersetCard.mp hIpow).1
    have hIcard : I.card = m := (Finset.mem_powersetCard.mp hIpow).2
    have hex : ∃ p : ℕ, Nat.Prime p ∧ ∃ r : ℤ,
        (1 - η0 / 2) * (m : ℝ) <
          ((I.filter fun i => a i % (p : ℤ) = r).card : ℝ) := by
      by_contra h
      apply hnot
      intro p hp r
      by_contra hle
      have hlt : (1 - η0 / 2) * (I.card : ℝ) <
          ((I.filter fun i => a i % (p : ℤ) = r).card : ℝ) := not_le.mp hle
      refine h ⟨p, hp, r, ?_⟩
      rwa [hIcard] at hlt
    rcases hex with ⟨p, hp, r, hfail⟩
    have hpz_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hpz_ne : (p : ℤ) ≠ 0 := ne_of_gt hpz_pos
    have hp_le_L : p ≤ L := by
      by_contra hpL
      have hL_lt_p : L < p := Nat.lt_of_not_ge hpL
      have hfl : C2 * (n : ℝ) < (L : ℝ) + 1 := Nat.lt_floor_add_one (C2 * (n : ℝ))
      have hnat : L + 1 ≤ p := Nat.succ_le_of_lt hL_lt_p
      have hLp : (L : ℝ) + 1 ≤ (p : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hnat
        simpa using h
      have hC2n_lt_p : C2 * (n : ℝ) < (p : ℝ) := lt_of_lt_of_le hfl hLp
      have hcard_le_one : (I.filter fun i => a i % (p : ℤ) = r).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi j hj
        have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
        have hjI : j ∈ I := (Finset.mem_filter.mp hj).1
        have hmodi : a i % (p : ℤ) = r := (Finset.mem_filter.mp hi).2
        have hmodj : a j % (p : ℤ) = r := (Finset.mem_filter.mp hj).2
        have hiJ : i ∈ Jcl := hIsub hiI
        have hjJ : j ∈ Jcl := hIsub hjI
        have hlti : a i < (p : ℤ) := by
          have hreal : (a i : ℝ) < (p : ℝ) := lt_of_le_of_lt (ha_range i hiJ).2 hC2n_lt_p
          exact_mod_cast hreal
        have hltj : a j < (p : ℤ) := by
          have hreal : (a j : ℝ) < (p : ℝ) := lt_of_le_of_lt (ha_range j hjJ).2 hC2n_lt_p
          exact_mod_cast hreal
        have heqi : a i = a j := by
          calc a i = a i % (p : ℤ) := (Int.emod_eq_of_lt (ha_range i hiJ).1 hlti).symm
            _ = r := hmodi
            _ = a j % (p : ℤ) := hmodj.symm
            _ = a j := Int.emod_eq_of_lt (ha_range j hjJ).1 hltj
        exact ha_inj hiJ hjJ heqi
      have hlt1 : (1 - η0 / 2) * (m : ℝ) < (1 : ℝ) :=
        lt_of_lt_of_le hfail (by exact_mod_cast hcard_le_one)
      linarith
    have hr_nonneg : 0 ≤ r := by
      by_contra hneg
      have hrlt : r < 0 := lt_of_not_ge hneg
      have hemi : (I.filter fun i => a i % (p : ℤ) = r) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hmodi : a i % (p : ℤ) = r := (Finset.mem_filter.mp hi).2
        have hnonneg : (0 : ℤ) ≤ a i % (p : ℤ) := Int.emod_nonneg (a i) hpz_ne
        linarith
      rw [hemi] at hfail
      simp at hfail
      linarith
    have hr_lt_p : r < (p : ℤ) := by
      by_contra hge
      have hge' : (p : ℤ) ≤ r := le_of_not_gt hge
      have hemi : (I.filter fun i => a i % (p : ℤ) = r) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hmodi : a i % (p : ℤ) = r := (Finset.mem_filter.mp hi).2
        have hlt : a i % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos (a i) hpz_pos
        linarith
      rw [hemi] at hfail
      simp at hfail
      linarith
    have hr_cast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    have htoNat_lt : r.toNat < p := by
      have hcast : ((r.toNat : ℕ) : ℤ) < (p : ℤ) := by rwa [hr_cast]
      exact_mod_cast hcast
    have hqmem : (p, r.toNat) ∈ Pairs := by
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨?_, ?_⟩, hp⟩
      · omega
      · omega
    have hIfail : I ∈ FailSet (p, r.toNat) := by
      simp only [FailSet, Finset.mem_filter]
      refine ⟨hIpow, ?_⟩
      have hgoal : (1 - η0 / 2) * (m : ℝ) <
          ((I.filter fun i => a i % (p : ℤ) = ((r.toNat : ℕ) : ℤ)).card : ℝ) := by
        rw [hr_cast]
        exact hfail
      simpa using hgoal
    exact Finset.mem_biUnion.mpr ⟨(p, r.toNat), hqmem, hIfail⟩
  have hEach : ∀ q ∈ Pairs, ((FailSet q).card : ℝ) ≤
      ((Jcl.card : ℝ) + 1) * Real.exp (-(η0 * (m : ℝ)) / 8) *
        (Nat.choose Jcl.card m : ℝ) := by
    intro q hq
    have hq' : q ∈ ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))) ∧
        Nat.Prime q.1 := by
      have h := hq
      simp only [Pairs, Finset.mem_filter] at h
      exact h
    have hp : Nat.Prime q.1 := hq'.2
    have hbound := failSet_card_le η0 hη0_pos Jcl a ha_pnc m hm_pos hm_lt q.1 hp (q.2 : ℤ)
    simpa [FailSet] using hbound
  have hBadR_le_sum : (BadSubsets.card : ℝ) ≤
      ∑ q ∈ Pairs, ((FailSet q).card : ℝ) := by
    have h1 : BadSubsets.card ≤ ∑ q ∈ Pairs, (FailSet q).card := by
      calc BadSubsets.card ≤ (Pairs.biUnion FailSet).card := Finset.card_le_card hsub
        _ ≤ ∑ q ∈ Pairs, (FailSet q).card := Finset.card_biUnion_le
    calc (BadSubsets.card : ℝ)
        ≤ ((∑ q ∈ Pairs, (FailSet q).card : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ∑ q ∈ Pairs, ((FailSet q).card : ℝ) := by
            exact Nat.cast_sum Pairs (fun q => (FailSet q).card)
  have hSum_le : ∑ q ∈ Pairs, ((FailSet q).card : ℝ) ≤
      (Pairs.card : ℝ) * (((Jcl.card : ℝ) + 1) * Real.exp (-(η0 * (m : ℝ)) / 8) *
        (Nat.choose Jcl.card m : ℝ)) := by
    calc ∑ q ∈ Pairs, ((FailSet q).card : ℝ)
        ≤ ∑ q ∈ Pairs, (((Jcl.card : ℝ) + 1) * Real.exp (-(η0 * (m : ℝ)) / 8) *
            (Nat.choose Jcl.card m : ℝ)) := by
            apply Finset.sum_le_sum
            intro q hq
            exact hEach q hq
      _ = (Pairs.card : ℝ) * (((Jcl.card : ℝ) + 1) * Real.exp (-(η0 * (m : ℝ)) / 8) *
            (Nat.choose Jcl.card m : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hExpFactor_nonneg : 0 ≤ ((Jcl.card : ℝ) + 1) *
      Real.exp (-(η0 * (m : ℝ)) / 8) * (Nat.choose Jcl.card m : ℝ) := by
    have h1 : 0 ≤ (Jcl.card : ℝ) + 1 :=
      by linarith [Nat.cast_nonneg (α := ℝ) Jcl.card]
    have h2 : 0 ≤ Real.exp (-(η0 * (m : ℝ)) / 8) := (Real.exp_pos _).le
    have h3 : 0 ≤ (Nat.choose Jcl.card m : ℝ) := Nat.cast_nonneg (α := ℝ) _
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hFinalR : (BadSubsets.card : ℝ) ≤
      (C2 * (n : ℝ) + 1) ^ 2 * ((Jcl.card : ℝ) + 1) *
        Real.exp (-(η0 * (m : ℝ)) / 8) * (Nat.choose Jcl.card m : ℝ) := by
    calc (BadSubsets.card : ℝ)
        ≤ ∑ q ∈ Pairs, ((FailSet q).card : ℝ) := hBadR_le_sum
      _ ≤ (Pairs.card : ℝ) * (((Jcl.card : ℝ) + 1) * Real.exp (-(η0 * (m : ℝ)) / 8) *
            (Nat.choose Jcl.card m : ℝ)) := hSum_le
      _ ≤ (C2 * (n : ℝ) + 1) ^ 2 * (((Jcl.card : ℝ) + 1) *
            Real.exp (-(η0 * (m : ℝ)) / 8) * (Nat.choose Jcl.card m : ℝ)) :=
            mul_le_mul_of_nonneg_right hPairs_card_real hExpFactor_nonneg
      _ = (C2 * (n : ℝ) + 1) ^ 2 * ((Jcl.card : ℝ) + 1) *
            Real.exp (-(η0 * (m : ℝ)) / 8) * (Nat.choose Jcl.card m : ℝ) := by ring
  simpa [BadSubsets] using hFinalR

private lemma badPNC_I_prob_le
    {n : ℕ} (hn : 100 ≤ n)
    (δ0 : ℝ) (hδ0_pos : 0 < δ0) (hδ0_lt : δ0 < 1 / 100)
    (C2 : ℝ) (hC2 : 1 ≤ C2)
    (η0 : ℝ) (hη0_pos : 0 < η0) (hη0_lt : η0 < 1)
    (Jcl Kcl : Finset (Fin n))
    (a : Fin n → ℤ)
    (ha_range : ∀ j ∈ Jcl, 0 ≤ a j ∧ (a j : ℝ) ≤ C2 * (n : ℝ))
    (ha_inj : Set.InjOn a Jcl)
    (ha_pnc : PrimeNonConcentrated Jcl a η0) :
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
        (1 - 5 * δ0) * (n : ℝ) ≤ ((coreI Jcl Kcl π).card : ℝ) ∧
          ¬ PrimeNonConcentrated (coreI Jcl Kcl π) a (η0 / 2)).card : ℝ) /
      (Nat.factorial n : ℝ) ≤
      (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
        Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8) := by
  classical
  let U : Finset (Equiv.Perm (Fin n)) := Finset.univ
  let Event : Finset (Equiv.Perm (Fin n)) :=
    U.filter fun π =>
      (1 - 5 * δ0) * (n : ℝ) ≤ ((coreI Jcl Kcl π).card : ℝ) ∧
        ¬ PrimeNonConcentrated (coreI Jcl Kcl π) a (η0 / 2)
  let Bfinal : ℝ := (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
    Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8)
  change (Event.card : ℝ) / (Nat.factorial n : ℝ) ≤ Bfinal
  let Stratum : ℕ → Finset (Equiv.Perm (Fin n)) := fun m =>
    U.filter fun π => (coreI Jcl Kcl π).card = m
  let BadStratum : ℕ → Finset (Equiv.Perm (Fin n)) := fun m =>
    U.filter fun π => (coreI Jcl Kcl π).card = m ∧
      (1 - 5 * δ0) * (n : ℝ) ≤ (m : ℝ) ∧
      ¬ PrimeNonConcentrated (coreI Jcl Kcl π) a (η0 / 2)
  have hBfinal_nonneg : 0 ≤ Bfinal := by
    dsimp [Bfinal]
    have h1 : 0 ≤ (C2 * (n : ℝ) + 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h3 : 0 ≤ Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8) := (Real.exp_pos _).le
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hmapEvent : (Event : Set (Equiv.Perm (Fin n))).MapsTo
      (fun π => (coreI Jcl Kcl π).card) (Finset.range (Jcl.card + 1)) := by
    intro π _
    exact Finset.mem_coe.mpr
      (Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.card_le_card (coreI_subset Jcl Kcl π))))
  have hmapU : (U : Set (Equiv.Perm (Fin n))).MapsTo
      (fun π => (coreI Jcl Kcl π).card) (Finset.range (Jcl.card + 1)) := by
    intro π _
    exact Finset.mem_coe.mpr
      (Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.card_le_card (coreI_subset Jcl Kcl π))))
  have hEvent_sum : Event.card =
      ∑ m ∈ Finset.range (Jcl.card + 1), (BadStratum m).card := by
    calc Event.card
        = ∑ m ∈ Finset.range (Jcl.card + 1),
            (Event.filter fun π => (coreI Jcl Kcl π).card = m).card :=
          Finset.card_eq_sum_card_fiberwise
            (f := fun π : Equiv.Perm (Fin n) => (coreI Jcl Kcl π).card)
            (s := Event) (t := Finset.range (Jcl.card + 1)) (H := hmapEvent)
      _ = ∑ m ∈ Finset.range (Jcl.card + 1), (BadStratum m).card := by
            apply Finset.sum_congr rfl
            intro m hm
            congr 1
            ext π
            simp only [Event, BadStratum, U, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨hthr, hnot⟩, hcard⟩
              exact ⟨hcard, by rw [← hcard]; exact hthr, hnot⟩
            · rintro ⟨hcard, hthr, hnot⟩
              exact ⟨⟨by rw [hcard]; exact hthr, hnot⟩, hcard⟩
  have hStratum_sum : (∑ m ∈ Finset.range (Jcl.card + 1), (Stratum m).card) = U.card := by
    calc (∑ m ∈ Finset.range (Jcl.card + 1), (Stratum m).card)
        = ∑ m ∈ Finset.range (Jcl.card + 1),
            (U.filter fun π => (coreI Jcl Kcl π).card = m).card := by
            apply Finset.sum_congr rfl
            intro m _
            simp [Stratum]
      _ = U.card := by
            exact (Finset.card_eq_sum_card_fiberwise
              (f := fun π : Equiv.Perm (Fin n) => (coreI Jcl Kcl π).card)
              (s := U) (t := Finset.range (Jcl.card + 1)) (H := hmapU)).symm
  have hU_card : U.card = Nat.factorial n := by
    dsimp [U]
    rw [Fintype.card_perm]
    simp
  have hEach_m : ∀ m ∈ Finset.range (Jcl.card + 1),
      ((BadStratum m).card : ℝ) ≤ Bfinal * ((Stratum m).card : ℝ) := by
    intro m hm
    by_cases hthr : (1 - 5 * δ0) * (n : ℝ) ≤ (m : ℝ)
    · by_cases hmK : m < Jcl.card
      · have hBadSub := badSubsets_card_le hn δ0 hδ0_pos hδ0_lt C2 hC2 η0 hη0_pos hη0_lt
          Jcl a ha_range ha_inj ha_pnc m hthr hmK
        let P : Finset (Fin n) → Prop := fun I => ¬ PrimeNonConcentrated I a (η0 / 2)
        have hB : (((Jcl.powersetCard m).filter P).card : ℝ) ≤
            ((C2 * (n : ℝ) + 1) ^ 2 * ((Jcl.card : ℝ) + 1) *
              Real.exp (-(η0 * (m : ℝ)) / 8)) * (Nat.choose Jcl.card m : ℝ) := by
          simpa [P] using hBadSub
        have hStr := coreI_stratum_filter_le Jcl Kcl m P
          ((C2 * (n : ℝ) + 1) ^ 2 * ((Jcl.card : ℝ) + 1) *
            Real.exp (-(η0 * (m : ℝ)) / 8)) hB
        have hEq : BadStratum m =
            U.filter fun π => (coreI Jcl Kcl π).card = m ∧ P (coreI Jcl Kcl π) := by
          ext π
          simp only [BadStratum, P, U, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hcard, _, hnot⟩; exact ⟨hcard, hnot⟩
          · rintro ⟨hcard, hnot⟩; exact ⟨hcard, hthr, hnot⟩
        have hStr' : ((BadStratum m).card : ℝ) ≤
            ((C2 * (n : ℝ) + 1) ^ 2 * ((Jcl.card : ℝ) + 1) *
              Real.exp (-(η0 * (m : ℝ)) / 8)) * ((Stratum m).card : ℝ) := by
          rw [hEq]
          simpa [U, Stratum] using hStr
        have hBm_le : (C2 * (n : ℝ) + 1) ^ 2 * ((Jcl.card : ℝ) + 1) *
              Real.exp (-(η0 * (m : ℝ)) / 8) ≤ Bfinal := by
          dsimp [Bfinal]
          have hK1 : ((Jcl.card : ℝ) + 1) ≤ ((n : ℝ) + 1) := by
            have hcardle : Jcl.card ≤ n := by
              calc Jcl.card ≤ (Finset.univ : Finset (Fin n)).card :=
                    Finset.card_le_card (Finset.subset_univ _)
                _ = n := by simp
            have hcast : (Jcl.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcardle
            linarith
          have hExp : Real.exp (-(η0 * (m : ℝ)) / 8) ≤
              Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8) := by
            apply Real.exp_le_exp.mpr
            have hmul := mul_le_mul_of_nonneg_left hthr hη0_pos.le
            have h1 : η0 * (1 - 5 * δ0) * (n : ℝ) ≤ η0 * (m : ℝ) := by
              calc η0 * (1 - 5 * δ0) * (n : ℝ) = η0 * ((1 - 5 * δ0) * (n : ℝ)) := by ring
                _ ≤ η0 * (m : ℝ) := hmul
            linarith
          have hA_nonneg : 0 ≤ (C2 * (n : ℝ) + 1) ^ 2 := sq_nonneg _
          have hAK : (C2 * (n : ℝ) + 1) ^ 2 * ((Jcl.card : ℝ) + 1) ≤
              (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hK1 hA_nonneg
          have hExp_pos_le : 0 ≤ Real.exp (-(η0 * (m : ℝ)) / 8) := (Real.exp_pos _).le
          have hAN_nonneg : 0 ≤ (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) :=
            mul_nonneg hA_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
          calc (C2 * (n : ℝ) + 1) ^ 2 * ((Jcl.card : ℝ) + 1) *
                Real.exp (-(η0 * (m : ℝ)) / 8)
              ≤ (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
                Real.exp (-(η0 * (m : ℝ)) / 8) :=
                mul_le_mul_of_nonneg_right hAK hExp_pos_le
            _ ≤ (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
                Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8) :=
                mul_le_mul_of_nonneg_left hExp hAN_nonneg
        calc ((BadStratum m).card : ℝ)
            ≤ ((C2 * (n : ℝ) + 1) ^ 2 * ((Jcl.card : ℝ) + 1) *
                Real.exp (-(η0 * (m : ℝ)) / 8)) * ((Stratum m).card : ℝ) := hStr'
          _ ≤ Bfinal * ((Stratum m).card : ℝ) :=
                mul_le_mul_of_nonneg_right hBm_le (Nat.cast_nonneg (α := ℝ) _)
      · have hm_eq : m = Jcl.card := by
          have hlt : m < Jcl.card + 1 := Finset.mem_range.mp hm
          omega
        have hEmpty : BadStratum m = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro π hπ
          have hπ' : (coreI Jcl Kcl π).card = m ∧
              (1 - 5 * δ0) * (n : ℝ) ≤ (m : ℝ) ∧
              ¬ PrimeNonConcentrated (coreI Jcl Kcl π) a (η0 / 2) := by
            have h := hπ
            simp only [BadStratum, U, Finset.mem_filter, Finset.mem_univ, true_and] at h
            exact h
          rcases hπ' with ⟨hcard, _hthr_m, hnot⟩
          have hsub : coreI Jcl Kcl π ⊆ Jcl := coreI_subset Jcl Kcl π
          have hcardK : (coreI Jcl Kcl π).card = Jcl.card := hcard.trans hm_eq
          have heq : coreI Jcl Kcl π = Jcl :=
            Finset.eq_of_subset_of_card_le hsub (le_of_eq hcardK.symm)
          have hpnc : PrimeNonConcentrated (coreI Jcl Kcl π) a (η0 / 2) := by
            rw [heq]
            exact primeNonConcentrated_mono ha_pnc (by linarith)
          exact hnot hpnc
        rw [hEmpty]
        simp only [Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg hBfinal_nonneg (Nat.cast_nonneg (α := ℝ) _)
    · have hEmpty : BadStratum m = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro π hπ
        have hπ' : (coreI Jcl Kcl π).card = m ∧
            (1 - 5 * δ0) * (n : ℝ) ≤ (m : ℝ) ∧
            ¬ PrimeNonConcentrated (coreI Jcl Kcl π) a (η0 / 2) := by
          have h := hπ
          simp only [BadStratum, U, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h
        exact hthr hπ'.2.1
      rw [hEmpty]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hBfinal_nonneg (Nat.cast_nonneg (α := ℝ) _)
  have hEvent_le_fac : (Event.card : ℝ) ≤ Bfinal * (Nat.factorial n : ℝ) := by
    have h1 : (Event.card : ℝ) =
        ∑ m ∈ Finset.range (Jcl.card + 1), ((BadStratum m).card : ℝ) := by
      rw [hEvent_sum]
      exact Nat.cast_sum (Finset.range (Jcl.card + 1)) (fun m => (BadStratum m).card)
    have h2 : (∑ m ∈ Finset.range (Jcl.card + 1), ((BadStratum m).card : ℝ)) ≤
        ∑ m ∈ Finset.range (Jcl.card + 1), Bfinal * ((Stratum m).card : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      exact hEach_m m hm
    have h3 : ∑ m ∈ Finset.range (Jcl.card + 1), Bfinal * ((Stratum m).card : ℝ) =
        Bfinal * ∑ m ∈ Finset.range (Jcl.card + 1), ((Stratum m).card : ℝ) :=
      (Finset.mul_sum (Finset.range (Jcl.card + 1))
        (fun m => ((Stratum m).card : ℝ)) Bfinal).symm
    have h4 : ∑ m ∈ Finset.range (Jcl.card + 1), ((Stratum m).card : ℝ) =
        (Nat.factorial n : ℝ) := by
      calc ∑ m ∈ Finset.range (Jcl.card + 1), ((Stratum m).card : ℝ)
          = ((∑ m ∈ Finset.range (Jcl.card + 1), (Stratum m).card : ℕ) : ℝ) :=
              (Nat.cast_sum (Finset.range (Jcl.card + 1))
                (fun m => (Stratum m).card)).symm
        _ = (U.card : ℝ) := by rw [hStratum_sum]
        _ = (Nat.factorial n : ℝ) := by rw [hU_card]
    calc (Event.card : ℝ)
        = ∑ m ∈ Finset.range (Jcl.card + 1), ((BadStratum m).card : ℝ) := h1
      _ ≤ ∑ m ∈ Finset.range (Jcl.card + 1), Bfinal * ((Stratum m).card : ℝ) := h2
      _ = Bfinal * ∑ m ∈ Finset.range (Jcl.card + 1), ((Stratum m).card : ℝ) := h3
      _ = Bfinal * (Nat.factorial n : ℝ) := by rw [h4]
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hfac_pos]
  exact hEvent_le_fac

private lemma filter_coreI'_card_eq_swapped
    {n : ℕ} (δ0 η0 : ℝ) (Jcl Kcl : Finset (Fin n)) (b : Fin n → ℤ) :
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
        (1 - 5 * δ0) * (n : ℝ) ≤ ((coreI Jcl Kcl π).card : ℝ) ∧
          ¬ PrimeNonConcentrated (coreI' Jcl Kcl π) b (η0 / 2)).card)
    =
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun ρ =>
        (1 - 5 * δ0) * (n : ℝ) ≤ ((coreI Kcl Jcl ρ).card : ℝ) ∧
          ¬ PrimeNonConcentrated (coreI Kcl Jcl ρ) b (η0 / 2)).card) := by
  classical
  refine Finset.card_bij (fun π _ => π⁻¹) ?_ ?_ ?_
  · intro π hπ
    have hπ' : (1 - 5 * δ0) * (n : ℝ) ≤ ((coreI Jcl Kcl π).card : ℝ) ∧
        ¬ PrimeNonConcentrated (coreI' Jcl Kcl π) b (η0 / 2) := by
      have h := hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · have h1 : coreI Kcl Jcl π⁻¹ = coreI' Jcl Kcl π :=
        (coreI'_eq_coreI_inv Jcl Kcl π).symm
      have hcard : ((coreI Kcl Jcl π⁻¹).card : ℝ) = ((coreI Jcl Kcl π).card : ℝ) := by
        rw [h1, coreI'_card_eq_coreI]
      rw [hcard]
      exact hπ'.1
    · have h1 : coreI Kcl Jcl π⁻¹ = coreI' Jcl Kcl π :=
        (coreI'_eq_coreI_inv Jcl Kcl π).symm
      rw [h1]
      exact hπ'.2
  · intro π1 _ π2 _ heq
    have hinv := congrArg (fun e : Equiv.Perm (Fin n) => e⁻¹) heq
    simpa using hinv
  · intro ρ hρ
    have hρ' : (1 - 5 * δ0) * (n : ℝ) ≤ ((coreI Kcl Jcl ρ).card : ℝ) ∧
        ¬ PrimeNonConcentrated (coreI Kcl Jcl ρ) b (η0 / 2) := by
      have h := hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    refine ⟨ρ⁻¹, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · have h1 : (coreI Jcl Kcl ρ⁻¹).card = (coreI' Jcl Kcl ρ⁻¹).card :=
          (coreI'_card_eq_coreI Jcl Kcl ρ⁻¹).symm
        have h2 : coreI' Jcl Kcl ρ⁻¹ = coreI Kcl Jcl ρ := by
          rw [coreI'_eq_coreI_inv Jcl Kcl ρ⁻¹]
          simp
        have hcard : ((coreI Jcl Kcl ρ⁻¹).card : ℝ) = ((coreI Kcl Jcl ρ).card : ℝ) := by
          rw [h1]
          rw [show (coreI' Jcl Kcl ρ⁻¹).card = (coreI Kcl Jcl ρ).card by rw [h2]]
        rw [hcard]
        exact hρ'.1
      · have h2 : coreI' Jcl Kcl ρ⁻¹ = coreI Kcl Jcl ρ := by
          rw [coreI'_eq_coreI_inv Jcl Kcl ρ⁻¹]
          simp
        rw [h2]
        exact hρ'.2
    · simp

/-! ## Term 4: bijection fibers and affine invariance -/

private lemma good_fiber_atom_le
    {n : ℕ} (Jcl Kcl : Finset (Fin n))
    (w v : Fin n → ℝ) (a b : Fin n → ℤ)
    (αW αV βW βV : ℝ) (hαW : αW ≠ 0) (hαV : αV ≠ 0)
    (hw_aff : ∀ j ∈ Jcl, αW * (w j - βW) = (a j : ℝ))
    (hv_aff : ∀ l ∈ Kcl, αV * (v l - βV) = (b l : ℝ))
    (I I' : Finset (Fin n))
    (hI : I ⊆ Jcl) (hI' : I' ⊆ Kcl) (hcard : I.card = I'.card)
    (π0 : Equiv.Perm (Fin n))
    (hπ0I : coreI Jcl Kcl π0 = I) (hπ0I' : coreI' Jcl Kcl π0 = I')
    (F : Finset (Equiv.Perm (Fin n)))
    (hF : ∀ π, π ∈ F ↔
      coreI Jcl Kcl π = I ∧ coreI' Jcl Kcl π = I' ∧ ∀ i, i ∉ I → π i = π0 i)
    (x M : ℝ)
    (hcore : ∀ x' : ℝ, coreIntAtomProb I I' a b x' ≤ M) :
    ((F.filter fun π => permSum w v π = x).card : ℝ) ≤ M * (F.card : ℝ) := by
  classical
  let fτ : (I ≃ I') → Fin n → Fin n := fun τ i =>
    if h : i ∈ I then (τ ⟨i, h⟩).1 else π0 i
  have hfτ_inj : ∀ τ : I ≃ I', Function.Injective (fτ τ) := by
    intro τ i j hij
    by_cases hi : i ∈ I
    · by_cases hj : j ∈ I
      · have hval : (τ ⟨i, hi⟩).1 = (τ ⟨j, hj⟩).1 := by
          simpa [fτ, hi, hj] using hij
        have hsub : (⟨i, hi⟩ : I) = ⟨j, hj⟩ := by
          apply τ.injective
          exact Subtype.ext hval
        exact congrArg Subtype.val hsub
      · exfalso
        have hval : (τ ⟨i, hi⟩).1 = π0 j := by
          simpa [fτ, hi, hj] using hij
        have hπjI' : π0 j ∈ I' := by
          rw [← hval]
          exact (τ ⟨i, hi⟩).2
        have hπjCore : π0 j ∈ coreI' Jcl Kcl π0 := by
          rw [hπ0I']
          exact hπjI'
        dsimp [coreI'] at hπjCore
        rcases Finset.mem_image.mp hπjCore with ⟨k, hk, hkj⟩
        rw [hπ0I] at hk
        have hkj_eq : k = j := π0.injective hkj
        rw [hkj_eq] at hk
        exact hj hk
    · by_cases hj : j ∈ I
      · exfalso
        have hval : π0 i = (τ ⟨j, hj⟩).1 := by
          simpa [fτ, hi, hj] using hij
        have hπiI' : π0 i ∈ I' := by
          rw [hval]
          exact (τ ⟨j, hj⟩).2
        have hπiCore : π0 i ∈ coreI' Jcl Kcl π0 := by
          rw [hπ0I']
          exact hπiI'
        dsimp [coreI'] at hπiCore
        rcases Finset.mem_image.mp hπiCore with ⟨k, hk, hki⟩
        rw [hπ0I] at hk
        have hki_eq : k = i := π0.injective hki
        rw [hki_eq] at hk
        exact hi hk
      · have hval : π0 i = π0 j := by
          simpa [fτ, hi, hj] using hij
        exact π0.injective hval
  let recon : (I ≃ I') → Equiv.Perm (Fin n) := fun τ =>
    Equiv.ofBijective (fτ τ) (hfτ_inj τ).bijective_of_finite
  have hrecon_in : ∀ (τ : I ≃ I') (i : Fin n) (hi : i ∈ I),
      (recon τ) i = (τ ⟨i, hi⟩).1 := by
    intro τ i hi
    change (if h : i ∈ I then (τ ⟨i, h⟩).1 else π0 i) = (τ ⟨i, hi⟩).1
    rw [dif_pos hi]
  have hrecon_out : ∀ (τ : I ≃ I') (i : Fin n), i ∉ I → (recon τ) i = π0 i := by
    intro τ i hi
    change (if h : i ∈ I then (τ ⟨i, h⟩).1 else π0 i) = π0 i
    rw [dif_neg hi]
  have hreconI : ∀ τ : I ≃ I', coreI Jcl Kcl (recon τ) = I := by
    intro τ
    ext j
    simp only [coreI, Finset.mem_filter]
    constructor
    · rintro ⟨hjJ, hjK⟩
      by_contra hjnot
      have hjπ0K : π0 j ∈ Kcl := by
        have hrev : (recon τ) j = π0 j := hrecon_out τ j hjnot
        rw [← hrev]
        exact hjK
      have hcore0 : j ∈ coreI Jcl Kcl π0 := by
        simp only [coreI, Finset.mem_filter]
        exact ⟨hjJ, hjπ0K⟩
      rw [hπ0I] at hcore0
      exact hjnot hcore0
    · intro hjI
      have hjJ : j ∈ Jcl := hI hjI
      have hjK : (recon τ) j ∈ Kcl := by
        rw [hrecon_in τ j hjI]
        exact hI' (τ ⟨j, hjI⟩).2
      exact ⟨hjJ, hjK⟩
  have hreconI' : ∀ τ : I ≃ I', coreI' Jcl Kcl (recon τ) = I' := by
    intro τ
    have himg : I.image (recon τ) = I' := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, hiI, rfl⟩
        rw [hrecon_in τ i hiI]
        exact (τ ⟨i, hiI⟩).2
      · have hcard_img : (I.image (recon τ)).card = I'.card := by
          rw [Finset.card_image_of_injective _ (recon τ).injective, hcard]
        exact le_of_eq hcard_img.symm
    calc coreI' Jcl Kcl (recon τ)
        = (coreI Jcl Kcl (recon τ)).image (recon τ) := rfl
      _ = I.image (recon τ) := by rw [hreconI τ]
      _ = I' := himg
  have hreconF : ∀ τ : I ≃ I', recon τ ∈ F := by
    intro τ
    exact (hF (recon τ)).mpr ⟨hreconI τ, hreconI' τ, fun i hi => hrecon_out τ i hi⟩
  let toEquiv : ∀ π ∈ F, (I ≃ I') := fun π hπ =>
    let hspec := (hF π).mp hπ
    let hπI : coreI Jcl Kcl π = I := hspec.1
    let hπI' : coreI' Jcl Kcl π = I' := hspec.2.1
    let g : I → I' := fun i =>
      ⟨π i.1, by
        have hmem : π i.1 ∈ coreI' Jcl Kcl π := by
          dsimp [coreI']
          exact Finset.mem_image.mpr ⟨i.1, by rw [hπI]; exact i.2, rfl⟩
        rwa [hπI'] at hmem⟩
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hval : π i.1 = π j.1 := congrArg Subtype.val hij
      exact Subtype.ext (π.injective hval)
    have hg_bij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr
        ⟨hg_inj, by rw [Fintype.card_coe I, Fintype.card_coe I', hcard]⟩
    Equiv.ofBijective g hg_bij
  have htoEquiv_val : ∀ (π : Equiv.Perm (Fin n)) (hπ : π ∈ F) (i : I),
      (toEquiv π hπ i).1 = π i.1 := by
    intro π hπ i
    rfl
  have hleft : ∀ (π : Equiv.Perm (Fin n)) (hπ : π ∈ F),
      recon (toEquiv π hπ) = π := by
    intro π hπ
    have hspec := (hF π).mp hπ
    apply Equiv.Perm.ext
    intro j
    by_cases hj : j ∈ I
    · calc (recon (toEquiv π hπ)) j
          = (toEquiv π hπ ⟨j, hj⟩).1 := hrecon_in (toEquiv π hπ) j hj
        _ = π j := htoEquiv_val π hπ ⟨j, hj⟩
    · calc (recon (toEquiv π hπ)) j
          = π0 j := hrecon_out (toEquiv π hπ) j hj
        _ = π j := (hspec.2.2 j hj).symm
  have hright : ∀ (τ : I ≃ I'), toEquiv (recon τ) (hreconF τ) = τ := by
    intro τ
    apply Equiv.ext
    intro i
    apply Subtype.ext
    have hi_eta : (⟨i.1, i.2⟩ : I) = i := Subtype.ext rfl
    calc ((toEquiv (recon τ) (hreconF τ)) i).1
        = (recon τ) i.1 := htoEquiv_val (recon τ) (hreconF τ) i
      _ = (τ ⟨i.1, i.2⟩).1 := hrecon_in τ i.1 i.2
      _ = (τ i).1 := by rw [hi_eta]
  have hFcard_univ : F.card = (Finset.univ : Finset (I ≃ I')).card :=
    Finset.card_bij' (s := F) (t := (Finset.univ : Finset (I ≃ I')))
      (fun π hπ => toEquiv π hπ)
      (fun τ _ => recon τ)
      (fun π hπ => Finset.mem_univ _)
      (fun τ _ => hreconF τ)
      (fun π hπ => hleft π hπ)
      (fun τ _ => hright τ)
  have hcardTY : Fintype.card (I ≃ I') = Nat.factorial I.card := by
    have eI : I ≃ I' := Finset.equivOfCardEq hcard
    calc Fintype.card (I ≃ I') = Nat.factorial (Fintype.card I) :=
          Fintype.card_equiv eI
      _ = Nat.factorial I.card := by rw [Fintype.card_coe I]
  have hFcard : F.card = Nat.factorial I.card := by
    calc F.card = (Finset.univ : Finset (I ≃ I')).card := hFcard_univ
      _ = Fintype.card (I ≃ I') := Finset.card_univ
      _ = Nat.factorial I.card := hcardTY
  let Cout : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ I), w i * v (π0 i)
  have hperm_split : ∀ π ∈ F, permSum w v π =
      (∑ i : I, w i.1 * v (π i.1)) + Cout := by
    intro π hπ
    have hout : ∀ i : Fin n, i ∉ I → π i = π0 i := ((hF π).mp hπ).2.2
    have hsplit : permSum w v π =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ I), w i * v (π i)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ I), w i * v (π i)) := by
      dsimp [permSum]
      exact (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n => i ∈ I) (f := fun i : Fin n => w i * v (π i))).symm
    have hfirst : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ I), w i * v (π i)) =
        ∑ i : I, w i.1 * v (π i.1) := by
      have hfilt : (Finset.univ.filter fun i : Fin n => i ∈ I) = I := by
        ext i
        simp
      rw [hfilt]
      exact (Finset.sum_coe_sort I (fun i : Fin n => w i * v (π i))).symm
    have hsecond : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ I), w i * v (π i)) =
        Cout := by
      dsimp [Cout]
      apply Finset.sum_congr rfl
      intro i hi
      have hnot : i ∉ I := (Finset.mem_filter.mp hi).2
      rw [hout i hnot]
    calc permSum w v π
        = (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ I), w i * v (π i)) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ I), w i * v (π i)) := hsplit
      _ = (∑ i : I, w i.1 * v (π i.1)) + Cout := by rw [hfirst, hsecond]
  let G : Finset (Equiv.Perm (Fin n)) := F.filter fun π => permSum w v π = x
  let Tgood : Finset (I ≃ I') :=
    (Finset.univ : Finset (I ≃ I')).filter fun τ =>
      ∑ i : I, w i.1 * v ((τ i).1) = x - Cout
  have hmem_G : ∀ π, π ∈ G ↔ π ∈ F ∧ permSum w v π = x := by
    intro π
    simp [G]
  have hmem_Tgood : ∀ τ, τ ∈ Tgood ↔
      τ ∈ (Finset.univ : Finset (I ≃ I')) ∧
        (∑ i : I, w i.1 * v ((τ i).1) = x - Cout) := by
    intro τ
    exact Finset.mem_filter
  let τmap : ∀ π ∈ G, (I ≃ I') := fun π hπ => toEquiv π ((hmem_G π).mp hπ).1
  have hτmap_val : ∀ (π : Equiv.Perm (Fin n)) (hπ : π ∈ G) (i : I),
      (τmap π hπ i).1 = π i.1 := by
    intro π hπ i
    exact htoEquiv_val π ((hmem_G π).mp hπ).1 i
  have hGeq : G.card = Tgood.card := by
    refine Finset.card_bij τmap ?_ ?_ ?_
    · intro π hπ
      have hπF : π ∈ F := ((hmem_G π).mp hπ).1
      have hπx : permSum w v π = x := ((hmem_G π).mp hπ).2
      simp only [Tgood, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsum_eq : (∑ i : I, w i.1 * v (π i.1)) =
          ∑ i : I, w i.1 * v ((τmap π hπ i).1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hval : (τmap π hπ i).1 = π i.1 := hτmap_val π hπ i
        rw [hval]
      have hold : (∑ i : I, w i.1 * v (π i.1)) = x - Cout := by
        have hsplit := hperm_split π hπF
        rw [hπx] at hsplit
        linarith
      rw [← hsum_eq]
      exact hold
    · intro π1 h1 π2 h2 heq
      have h1F : π1 ∈ F := ((hmem_G π1).mp h1).1
      have h2F : π2 ∈ F := ((hmem_G π2).mp h2).1
      have heq' : toEquiv π1 h1F = toEquiv π2 h2F := by
        simpa [τmap] using heq
      have hrec := congrArg recon heq'
      rw [hleft π1 h1F, hleft π2 h2F] at hrec
      exact hrec
    · intro τ hτ
      have hτT : (∑ i : I, w i.1 * v ((τ i).1)) = x - Cout :=
        ((hmem_Tgood τ).mp hτ).2
      have hrecG : recon τ ∈ G := by
        refine (hmem_G (recon τ)).mpr ⟨hreconF τ, ?_⟩
        have hsplit := hperm_split (recon τ) (hreconF τ)
        have hsum_eq : (∑ i : I, w i.1 * v ((recon τ) i.1)) =
            ∑ i : I, w i.1 * v ((τ i).1) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi_eta : (⟨i.1, i.2⟩ : I) = i := Subtype.ext rfl
          calc w i.1 * v ((recon τ) i.1)
              = w i.1 * v ((τ ⟨i.1, i.2⟩).1) := by rw [hrecon_in τ i.1 i.2]
            _ = w i.1 * v ((τ i).1) := by rw [hi_eta]
        rw [hsplit, hsum_eq, hτT]
        ring
      refine ⟨recon τ, hrecG, ?_⟩
      have hr : τmap (recon τ) hrecG = τ := by
        simpa [τmap] using hright τ
      exact hr
  have hAff := core_bijection_affine_invariance I I' w v αW αV βW βV hαW hαV (x - Cout)
  obtain ⟨x', hx'⟩ := hAff
  have hTrans : ((Finset.univ.filter fun τ : I ≃ I' =>
        ∑ i : I, (αW * (w i.1 - βW)) * (αV * (v (τ i).1 - βV)) = x').card) =
      ((Finset.univ.filter fun τ : I ≃ I' =>
        ∑ i : I, (a i.1 : ℝ) * (b (τ i).1 : ℝ) = x').card) := by
    congr 1
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum_eq : (∑ i : I, (αW * (w i.1 - βW)) * (αV * (v (τ i).1 - βV))) =
        ∑ i : I, (a i.1 : ℝ) * (b (τ i).1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hiJ : i.1 ∈ Jcl := hI i.2
      have hτK : (τ i).1 ∈ Kcl := hI' (τ i).2
      rw [hw_aff i.1 hiJ, hv_aff (τ i).1 hτK]
    constructor
    · intro h
      rwa [hsum_eq] at h
    · intro h
      rwa [← hsum_eq] at h
  have hcount_le_M : (((Finset.univ.filter fun τ : I ≃ I' =>
        ∑ i : I, (a i.1 : ℝ) * (b (τ i).1 : ℝ) = x').card : ℝ)) ≤
      M * (Nat.factorial I.card : ℝ) := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial I.card : ℝ) := by
      exact_mod_cast Nat.factorial_pos I.card
    have hM := hcore x'
    dsimp [coreIntAtomProb] at hM
    exact (div_le_iff₀ hfac_pos).mp hM
  have hG_eq_count : G.card = (Finset.univ.filter fun τ : I ≃ I' =>
        ∑ i : I, (a i.1 : ℝ) * (b (τ i).1 : ℝ) = x').card := by
    rw [hGeq]
    simpa [Tgood] using hx'.trans hTrans
  change (G.card : ℝ) ≤ M * (F.card : ℝ)
  rw [hG_eq_count]
  calc (((Finset.univ.filter fun τ : I ≃ I' =>
          ∑ i : I, (a i.1 : ℝ) * (b (τ i).1 : ℝ) = x').card : ℕ) : ℝ)
      ≤ M * (Nat.factorial I.card : ℝ) := hcount_le_M
    _ = M * (F.card : ℝ) := by rw [hFcard]

private lemma good_part_prob_le
    {n : ℕ} (δ0 η0 : ℝ)
    (Jcl Kcl : Finset (Fin n))
    (w v : Fin n → ℝ) (a b : Fin n → ℤ)
    (αW αV βW βV : ℝ) (hαW : αW ≠ 0) (hαV : αV ≠ 0)
    (hw_aff : ∀ j ∈ Jcl, αW * (w j - βW) = (a j : ℝ))
    (hv_aff : ∀ l ∈ Kcl, αV * (v l - βV) = (b l : ℝ))
    (M : ℝ) (hM_nonneg : 0 ≤ M)
    (hcore : ∀ (I I' : Finset (Fin n)),
      GoodCore δ0 η0 Jcl Kcl a b I I' →
      ∀ (x' : ℝ), coreIntAtomProb I I' a b x' ≤ M)
    (x : ℝ) :
    ((((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
        GoodCore δ0 η0 Jcl Kcl a b (coreI Jcl Kcl π) (coreI' Jcl Kcl π) ∧
          permSum w v π = x).card : ℝ) / (Nat.factorial n : ℝ)) ≤ M := by
  classical
  let U : Finset (Equiv.Perm (Fin n)) := Finset.univ
  let Good : Finset (Equiv.Perm (Fin n)) :=
    U.filter fun π => GoodCore δ0 η0 Jcl Kcl a b (coreI Jcl Kcl π) (coreI' Jcl Kcl π)
  let GoodX : Finset (Equiv.Perm (Fin n)) :=
    U.filter fun π => GoodCore δ0 η0 Jcl Kcl a b (coreI Jcl Kcl π) (coreI' Jcl Kcl π) ∧
      permSum w v π = x
  let cls : Equiv.Perm (Fin n) → (Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n)) :=
    fun π => (coreI Jcl Kcl π, coreI' Jcl Kcl π,
      fun i => if i ∈ coreI Jcl Kcl π then i else π i)
  change (GoodX.card : ℝ) / (Nat.factorial n : ℝ) ≤ M
  have hmem_Good : ∀ π, π ∈ Good ↔
      π ∈ U ∧ GoodCore δ0 η0 Jcl Kcl a b (coreI Jcl Kcl π) (coreI' Jcl Kcl π) := by
    intro π
    simp [Good]
  have hmem_GoodX : ∀ π, π ∈ GoodX ↔
      π ∈ U ∧ (GoodCore δ0 η0 Jcl Kcl a b (coreI Jcl Kcl π) (coreI' Jcl Kcl π) ∧
        permSum w v π = x) := by
    intro π
    simp [GoodX]
  have hGood_sum : Good.card =
      ∑ v ∈ Good.image cls, (Good.filter fun π => cls π = v).card :=
    Finset.card_eq_sum_card_fiberwise
      (f := cls) (s := Good) (t := Good.image cls)
      (H := fun π hπ => Finset.mem_image.mpr ⟨π, hπ, rfl⟩)
  have hGoodX_sum : GoodX.card =
      ∑ v ∈ Good.image cls, (GoodX.filter fun π => cls π = v).card :=
    Finset.card_eq_sum_card_fiberwise
      (f := cls) (s := GoodX) (t := Good.image cls)
      (H := fun π hπ => by
        have hπ' := (hmem_GoodX π).mp hπ
        have hπGood : π ∈ Good := (hmem_Good π).mpr ⟨hπ'.1, hπ'.2.1⟩
        exact Finset.mem_image.mpr ⟨π, hπGood, rfl⟩)
  have hterm : ∀ v ∈ Good.image cls,
      ((GoodX.filter fun π => cls π = v).card : ℝ) ≤
        M * ((Good.filter fun π => cls π = v).card : ℝ) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨π0, hπ0Good, rfl⟩
    have hπ0GoodCore : GoodCore δ0 η0 Jcl Kcl a b (coreI Jcl Kcl π0) (coreI' Jcl Kcl π0) :=
      ((hmem_Good π0).mp hπ0Good).2
    have hπ0spec := hπ0GoodCore
    rcases hπ0spec with ⟨hI, hI', hcard, _hthr, _hpncI, _hpncI'⟩
    have hF_eq : (Good.filter fun π => cls π = cls π0) =
        U.filter fun π =>
          coreI Jcl Kcl π = coreI Jcl Kcl π0 ∧
          coreI' Jcl Kcl π = coreI' Jcl Kcl π0 ∧
          ∀ i, i ∉ coreI Jcl Kcl π0 → π i = π0 i := by
      ext π
      constructor
      · intro hπ
        have hπ' := Finset.mem_filter.mp hπ
        have hπGood : π ∈ Good := hπ'.1
        have hπcls : cls π = cls π0 := hπ'.2
        have hIeq : coreI Jcl Kcl π = coreI Jcl Kcl π0 := congrArg Prod.fst hπcls
        have hI'eq : coreI' Jcl Kcl π = coreI' Jcl Kcl π0 :=
          congrArg (fun t => t.2.1) hπcls
        have hfeq : (fun i : Fin n => if i ∈ coreI Jcl Kcl π then i else π i) =
            (fun i : Fin n => if i ∈ coreI Jcl Kcl π0 then i else π0 i) :=
          congrArg (fun t => t.2.2) hπcls
        have hπU : π ∈ U := by simp [U]
        refine Finset.mem_filter.mpr ⟨hπU, hIeq, hI'eq, ?_⟩
        intro i hi0
        have hiπ : i ∉ coreI Jcl Kcl π := by
          rw [hIeq]
          exact hi0
        have h := congrFun hfeq i
        simp [hiπ, hi0] at h
        exact h
      · intro hπ
        have hπ' := Finset.mem_filter.mp hπ
        have hIeq : coreI Jcl Kcl π = coreI Jcl Kcl π0 := hπ'.2.1
        have hI'eq : coreI' Jcl Kcl π = coreI' Jcl Kcl π0 := hπ'.2.2.1
        have hout : ∀ i, i ∉ coreI Jcl Kcl π0 → π i = π0 i := hπ'.2.2.2
        have hπGood : π ∈ Good := by
          have hπU : π ∈ U := by simp [U]
          exact (hmem_Good π).mpr ⟨hπU, by
            rw [hIeq, hI'eq]
            exact hπ0GoodCore⟩
        refine Finset.mem_filter.mpr ⟨hπGood, ?_⟩
        have hfun : (fun i : Fin n => if i ∈ coreI Jcl Kcl π then i else π i) =
            (fun i : Fin n => if i ∈ coreI Jcl Kcl π0 then i else π0 i) := by
          funext i
          by_cases hi : i ∈ coreI Jcl Kcl π0
          · have hiπ : i ∈ coreI Jcl Kcl π := by
              rw [hIeq]
              exact hi
            simp [hi, hiπ]
          · have hiπ : i ∉ coreI Jcl Kcl π := by
              rw [hIeq]
              exact hi
            simp [hi, hiπ, hout i hi]
        dsimp [cls]
        exact Prod.ext hIeq (Prod.ext hI'eq hfun)
    let F : Finset (Equiv.Perm (Fin n)) :=
      U.filter fun π =>
        coreI Jcl Kcl π = coreI Jcl Kcl π0 ∧
        coreI' Jcl Kcl π = coreI' Jcl Kcl π0 ∧
        ∀ i, i ∉ coreI Jcl Kcl π0 → π i = π0 i
    have hFdef : ∀ π, π ∈ F ↔
        coreI Jcl Kcl π = coreI Jcl Kcl π0 ∧
        coreI' Jcl Kcl π = coreI' Jcl Kcl π0 ∧
        ∀ i, i ∉ coreI Jcl Kcl π0 → π i = π0 i := by
      intro π
      simp [F, U]
    have hbound := good_fiber_atom_le (Jcl := Jcl) (Kcl := Kcl)
      (w := w) (v := v) (a := a) (b := b)
      (αW := αW) (αV := αV) (βW := βW) (βV := βV)
      hαW hαV hw_aff hv_aff (coreI Jcl Kcl π0) (coreI' Jcl Kcl π0)
      hI hI' hcard π0 rfl rfl F hFdef x M
      (fun x' => hcore (coreI Jcl Kcl π0) (coreI' Jcl Kcl π0) hπ0GoodCore x')
    have hF_eq' : (Good.filter fun π => cls π = cls π0) = F := by
      simpa [F] using hF_eq
    have hXfiber_eq : (GoodX.filter fun π => cls π = cls π0) =
        F.filter fun π => permSum w v π = x := by
      rw [← hF_eq']
      ext π
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hπX, hcls⟩
        have hπX' := (hmem_GoodX π).mp hπX
        exact ⟨⟨(hmem_Good π).mpr ⟨hπX'.1, hπX'.2.1⟩, hcls⟩, hπX'.2.2⟩
      · rintro ⟨⟨hπGood, hcls⟩, hsum⟩
        have hπG' := (hmem_Good π).mp hπGood
        exact ⟨(hmem_GoodX π).mpr ⟨hπG'.1, ⟨hπG'.2, hsum⟩⟩, hcls⟩
    have hfiber_bound : ((GoodX.filter fun π => cls π = cls π0).card : ℝ) ≤
        M * ((Good.filter fun π => cls π = cls π0).card : ℝ) := by
      calc ((GoodX.filter fun π => cls π = cls π0).card : ℝ)
          = ((F.filter fun π => permSum w v π = x).card : ℝ) := by rw [hXfiber_eq]
        _ ≤ M * (F.card : ℝ) := hbound
        _ = M * ((Good.filter fun π => cls π = cls π0).card : ℝ) := by rw [hF_eq']
    exact hfiber_bound
  have hcastX : (GoodX.card : ℝ) =
      ∑ v ∈ Good.image cls, ((GoodX.filter fun π => cls π = v).card : ℝ) := by
    rw [hGoodX_sum]
    exact Nat.cast_sum (Good.image cls) (fun v => (GoodX.filter fun π => cls π = v).card)
  have hcastG : (Good.card : ℝ) =
      ∑ v ∈ Good.image cls, ((Good.filter fun π => cls π = v).card : ℝ) := by
    rw [hGood_sum]
    exact Nat.cast_sum (Good.image cls) (fun v => (Good.filter fun π => cls π = v).card)
  have hGoodX_le_M : (GoodX.card : ℝ) ≤ M * (Good.card : ℝ) := by
    calc (GoodX.card : ℝ)
        = ∑ v ∈ Good.image cls, ((GoodX.filter fun π => cls π = v).card : ℝ) := hcastX
      _ ≤ ∑ v ∈ Good.image cls, M * ((Good.filter fun π => cls π = v).card : ℝ) := by
            apply Finset.sum_le_sum
            intro v hv
            exact hterm v hv
      _ = M * ∑ v ∈ Good.image cls, ((Good.filter fun π => cls π = v).card : ℝ) :=
            (Finset.mul_sum (Good.image cls)
              (fun v => ((Good.filter fun π => cls π = v).card : ℝ)) M).symm
      _ = M * (Good.card : ℝ) := by rw [hcastG]
  have hGood_card_le : (Good.card : ℝ) ≤ (Nat.factorial n : ℝ) := by
    have hsub : Good ⊆ U := fun π hπ => ((hmem_Good π).mp hπ).1
    have hle : Good.card ≤ U.card := Finset.card_le_card hsub
    have hUcard : U.card = Nat.factorial n := by
      dsimp [U]
      rw [Fintype.card_perm]
      simp
    rw [hUcard] at hle
    exact_mod_cast hle
  have hGoodX_le_Mn : (GoodX.card : ℝ) ≤ M * (Nat.factorial n : ℝ) := by
    calc (GoodX.card : ℝ) ≤ M * (Good.card : ℝ) := hGoodX_le_M
      _ ≤ M * (Nat.factorial n : ℝ) := mul_le_mul_of_nonneg_left hGood_card_le hM_nonneg
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hfac_pos]
  exact hGoodX_le_Mn

/-! ## Main theorem -/

theorem lemma_C3_hypergeometric_conditioning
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
      M := by
  classical
  let U : Finset (Equiv.Perm (Fin n)) := Finset.univ
  let threshold : ℝ := (1 - 5 * δ0) * (n : ℝ)
  let BadSize : Finset (Equiv.Perm (Fin n)) :=
    U.filter fun π => ¬ (threshold ≤ ((coreI Jcl Kcl π).card : ℝ))
  let BadPNC_I : Finset (Equiv.Perm (Fin n)) :=
    U.filter fun π =>
      threshold ≤ ((coreI Jcl Kcl π).card : ℝ) ∧
        ¬ PrimeNonConcentrated (coreI Jcl Kcl π) a (η0 / 2)
  let BadPNC_I' : Finset (Equiv.Perm (Fin n)) :=
    U.filter fun π =>
      threshold ≤ ((coreI Jcl Kcl π).card : ℝ) ∧
        ¬ PrimeNonConcentrated (coreI' Jcl Kcl π) b (η0 / 2)
  let GoodX : Finset (Equiv.Perm (Fin n)) :=
    U.filter fun π => GoodCore δ0 η0 Jcl Kcl a b (coreI Jcl Kcl π) (coreI' Jcl Kcl π) ∧
      permSum w v π = x
  let T : Finset (Equiv.Perm (Fin n)) :=
    U.filter fun π => permSum w v π = x
  change (T.card : ℝ) / (Nat.factorial n : ℝ) ≤
      ((n : ℝ) + 1) * Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2) +
      2 * (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
        Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8) +
      M
  have hcoverT : T ⊆ (BadSize ∪ BadPNC_I ∪ BadPNC_I') ∪ GoodX := by
    intro π hπT
    have hπT' : π ∈ U ∧ permSum w v π = x := by
      have h := hπT
      simp only [T, U, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact ⟨by simp [U], h⟩
    have hπU : π ∈ U := hπT'.1
    have hx : permSum w v π = x := hπT'.2
    simp only [Finset.mem_union]
    by_cases hsize : threshold ≤ ((coreI Jcl Kcl π).card : ℝ)
    · by_cases hI : PrimeNonConcentrated (coreI Jcl Kcl π) a (η0 / 2)
      · by_cases hI' : PrimeNonConcentrated (coreI' Jcl Kcl π) b (η0 / 2)
        · refine Or.inr ?_
          have hI_sub : coreI Jcl Kcl π ⊆ Jcl := coreI_subset Jcl Kcl π
          have hI'_sub : coreI' Jcl Kcl π ⊆ Kcl := coreI'_subset Jcl Kcl π
          have hcard : (coreI Jcl Kcl π).card = (coreI' Jcl Kcl π).card :=
            (coreI'_card_eq_coreI Jcl Kcl π).symm
          have hGC : GoodCore δ0 η0 Jcl Kcl a b (coreI Jcl Kcl π) (coreI' Jcl Kcl π) :=
            ⟨hI_sub, hI'_sub, hcard, hsize, hI, hI'⟩
          simp only [GoodX, Finset.mem_filter]
          exact ⟨hπU, hGC, hx⟩
        · refine Or.inl (Or.inr ?_)
          simp only [BadPNC_I', Finset.mem_filter]
          exact ⟨hπU, hsize, hI'⟩
      · refine Or.inl (Or.inl (Or.inr ?_))
        simp only [BadPNC_I, Finset.mem_filter]
        exact ⟨hπU, hsize, hI⟩
    · refine Or.inl (Or.inl (Or.inl ?_))
      simp only [BadSize, Finset.mem_filter]
      exact ⟨hπU, hsize⟩
  have hT_card_le : T.card ≤ BadSize.card + BadPNC_I.card + BadPNC_I'.card + GoodX.card := by
    have h0 : T.card ≤ (BadSize ∪ BadPNC_I ∪ BadPNC_I' ∪ GoodX).card :=
      Finset.card_le_card hcoverT
    have h1 := Finset.card_union_le (BadSize ∪ BadPNC_I ∪ BadPNC_I') GoodX
    have h2 := Finset.card_union_le (BadSize ∪ BadPNC_I) BadPNC_I'
    have h3 := Finset.card_union_le BadSize BadPNC_I
    omega
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hTcardR : (T.card : ℝ) ≤ (BadSize.card : ℝ) + (BadPNC_I.card : ℝ) +
      (BadPNC_I'.card : ℝ) + (GoodX.card : ℝ) := by
    have hcast : ((BadSize.card + BadPNC_I.card + BadPNC_I'.card + GoodX.card : ℕ) : ℝ) =
        (BadSize.card : ℝ) + (BadPNC_I.card : ℝ) + (BadPNC_I'.card : ℝ) +
          (GoodX.card : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]
    rw [← hcast]
    exact_mod_cast hT_card_le
  have hAtom_le : permAtomProb w v x ≤
      (BadSize.card : ℝ) / (Nat.factorial n : ℝ) +
      (BadPNC_I.card : ℝ) / (Nat.factorial n : ℝ) +
      (BadPNC_I'.card : ℝ) / (Nat.factorial n : ℝ) +
      (GoodX.card : ℝ) / (Nat.factorial n : ℝ) := by
    change (T.card : ℝ) / (Nat.factorial n : ℝ) ≤ _
    have hdiv := div_le_div_of_nonneg_right hTcardR hfac_pos.le
    have hsum_div : ((BadSize.card : ℝ) + (BadPNC_I.card : ℝ) +
        (BadPNC_I'.card : ℝ) + (GoodX.card : ℝ)) / (Nat.factorial n : ℝ) =
        (BadSize.card : ℝ) / (Nat.factorial n : ℝ) +
        (BadPNC_I.card : ℝ) / (Nat.factorial n : ℝ) +
        (BadPNC_I'.card : ℝ) / (Nat.factorial n : ℝ) +
        (GoodX.card : ℝ) / (Nat.factorial n : ℝ) := by
      calc ((BadSize.card : ℝ) + (BadPNC_I.card : ℝ) +
            (BadPNC_I'.card : ℝ) + (GoodX.card : ℝ)) / (Nat.factorial n : ℝ)
          = (((BadSize.card : ℝ) + (BadPNC_I.card : ℝ) +
              (BadPNC_I'.card : ℝ)) / (Nat.factorial n : ℝ)) +
              (GoodX.card : ℝ) / (Nat.factorial n : ℝ) := by rw [add_div]
        _ = ((((BadSize.card : ℝ) + (BadPNC_I.card : ℝ)) / (Nat.factorial n : ℝ)) +
              (BadPNC_I'.card : ℝ) / (Nat.factorial n : ℝ)) +
              (GoodX.card : ℝ) / (Nat.factorial n : ℝ) := by rw [add_div]
        _ = ((((BadSize.card : ℝ) / (Nat.factorial n : ℝ)) +
              (BadPNC_I.card : ℝ) / (Nat.factorial n : ℝ)) +
              (BadPNC_I'.card : ℝ) / (Nat.factorial n : ℝ)) +
              (GoodX.card : ℝ) / (Nat.factorial n : ℝ) := by rw [add_div]
        _ = (BadSize.card : ℝ) / (Nat.factorial n : ℝ) +
              (BadPNC_I.card : ℝ) / (Nat.factorial n : ℝ) +
              (BadPNC_I'.card : ℝ) / (Nat.factorial n : ℝ) +
              (GoodX.card : ℝ) / (Nat.factorial n : ℝ) := by ring
    rw [hsum_div] at hdiv
    exact hdiv
  let E1 : ℝ := ((n : ℝ) + 1) * Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2)
  let E2 : ℝ := (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
    Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8)
  have hBadSize_E : (BadSize.card : ℝ) / (Nat.factorial n : ℝ) ≤ E1 := by
    have h := badSize_prob_le hn δ0 hδ0_pos hδ0_lt Jcl Kcl hJcl hKcl
    simpa [BadSize, threshold, U, E1] using h
  have hBadI_E : (BadPNC_I.card : ℝ) / (Nat.factorial n : ℝ) ≤ E2 := by
    have h := badPNC_I_prob_le hn δ0 hδ0_pos hδ0_lt C2 hC2 η0 hη0_pos hη0_lt
      Jcl Kcl a ha_range ha_inj ha_pnc
    simpa [BadPNC_I, threshold, U, E2] using h
  have hBadI'_E : (BadPNC_I'.card : ℝ) / (Nat.factorial n : ℝ) ≤ E2 := by
    have hSwap := badPNC_I_prob_le hn δ0 hδ0_pos hδ0_lt C2 hC2 η0 hη0_pos hη0_lt
      Kcl Jcl b hb_range hb_inj hb_pnc
    have hcard_eq : BadPNC_I'.card =
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun ρ =>
          (1 - 5 * δ0) * (n : ℝ) ≤ ((coreI Kcl Jcl ρ).card : ℝ) ∧
            ¬ PrimeNonConcentrated (coreI Kcl Jcl ρ) b (η0 / 2)).card := by
      have h1 := filter_coreI'_card_eq_swapped δ0 η0 Jcl Kcl b
      simpa [BadPNC_I', threshold, U] using h1
    rw [hcard_eq]
    simpa [E2] using hSwap
  have hGoodX_E : (GoodX.card : ℝ) / (Nat.factorial n : ℝ) ≤ M := by
    have h := good_part_prob_le δ0 η0 Jcl Kcl w v a b αW αV βW βV
      hαW hαV hw_aff hv_aff M hM_nonneg hcore x
    simpa [GoodX, U] using h
  calc permAtomProb w v x
      ≤ (BadSize.card : ℝ) / (Nat.factorial n : ℝ) +
        (BadPNC_I.card : ℝ) / (Nat.factorial n : ℝ) +
        (BadPNC_I'.card : ℝ) / (Nat.factorial n : ℝ) +
        (GoodX.card : ℝ) / (Nat.factorial n : ℝ) := hAtom_le
    _ ≤ E1 + E2 + E2 + M := by
          linarith [hBadSize_E, hBadI_E, hBadI'_E, hGoodX_E]
    _ = E1 + 2 * E2 + M := by ring
    _ = ((n : ℝ) + 1) * Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2) +
          2 * (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
            Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8) +
          M := by
          dsimp [E1, E2]
          ring

#print axioms lemma_C3_hypergeometric_conditioning

end

end PermAnticoncentration
