module

public import PermAnticoncentration.TargetB
public import PermAnticoncentration.DNPTV_Inverse
public import PermAnticoncentration.TargetC_C1C2
public import PermAnticoncentration.TargetC_MinorArc
public import PermAnticoncentration.TargetC_C3
public import PermAnticoncentration.TargetC_C4Analytic
public import PermAnticoncentration.GapSzemerediTrotter

@[expose] public section

open scoped BigOperators
open scoped Classical
open Filter
open scoped Topology

set_option maxHeartbeats 4000000

namespace PermAnticoncentration

noncomputable section

/-- Normalized supremum `n^(5/2) * q_n / n!`. -/
def qNorm (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((5 : ℝ) / 2) *
    sSup { p : ℝ | ∃ (w v : Fin n → ℝ) (x : ℝ),
      Function.Injective w ∧ Function.Injective v ∧ p = permAtomProb w v x }

/-- Proved from `RoosElementary.lean` (zero custom axioms) and `nguyen_vu_long_range_inverse`
    (Nguyen–Vu 2011) in `DNPTV_Inverse.lean`. -/
theorem dnptv_inverse_prod_eps :
  ∀ (ε : ℝ), 0 < ε → ε < 1 →
    ∃ (R : ℕ) (C1 : ℝ) (N1 : ℕ), 0 < C1 ∧
      ∀ (n : ℕ), N1 ≤ n →
        ∀ (w v : Fin n → ℝ) (x : ℝ),
          (n : ℝ) ^ (-(5 : ℝ) / 2) ≤ permAtomProb w v x →
          ∃ (r : ℕ) (Q : ProperSymGAP r),
            r ≤ R ∧
            (Q.toFinset.card : ℝ) ≤ C1 * (permAtomProb w v x)⁻¹ * (n : ℝ) ^ (-(r : ℝ) / 2) ∧
            (1 - ε) * (n : ℝ) ^ 4 ≤ (quadCount w v Q.toFinset : ℝ) :=
  dnptv_inverse_prod_eps_proved

/-! ## Basic lemmas -/

private lemma permIntSum_cast_permSum {n : ℕ} (a b : Fin n → ℤ) (π : Equiv.Perm (Fin n)) :
    permSum (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ)) π =
      ((permIntSum a b π : ℤ) : ℝ) := by
  unfold permSum permIntSum
  push_cast
  rfl

private lemma permIntAtomProb_eq_permAtomProb {n : ℕ} (a b : Fin n → ℤ) (x : ℤ) :
    permIntAtomProb a b x =
      permAtomProb (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ)) (x : ℝ) := by
  classical
  unfold permIntAtomProb permAtomProb
  have hfilter :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => permIntSum a b π = x) =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        permSum (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ)) π = (x : ℝ)) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [permIntSum_cast_permSum a b π]
    constructor
    · intro h
      rw [h]
    · intro h
      exact Int.cast_injective h
  rw [hfilter]

/-- Upper bound for the number of zero-product quadruples. -/
private lemma quadCount_zero_le_asm {n : ℕ} (w v : Fin n → ℝ)
    (hw : Function.Injective w) (hv : Function.Injective v) :
    quadCount w v ({0} : Finset ℝ) ≤ 2 * n ^ 3 := by
  classical
  let T : Finset (Fin n × Fin n × Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter
      fun q => quadProd w v q ∈ ({0} : Finset ℝ)
  let A1 : Finset (Fin n × Fin n × Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n × Fin n × Fin n)).image
      fun t => (t.1, t.1, t.2.1, t.2.2))
  let A2 : Finset (Fin n × Fin n × Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n × Fin n × Fin n)).image
      fun t => (t.1, t.2.1, t.2.2, t.2.2))
  have hsub : T ⊆ A1 ∪ A2 := by
    intro q hq
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hq
    rcases q with ⟨i, j, k, l⟩
    dsimp [quadProd] at hq
    rcases mul_eq_zero.mp hq with hw0 | hv0
    · have hij : i = j := hw (sub_eq_zero.mp hw0)
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(i, k, l), Finset.mem_univ _, by simp [hij]⟩
    · have hkl : k = l := hv (sub_eq_zero.mp hv0)
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(i, j, k), Finset.mem_univ _, by simp [hkl]⟩
  have hcard3 : (Finset.univ : Finset (Fin n × Fin n × Fin n)).card = n ^ 3 := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  have hcardA1 : A1.card ≤ n ^ 3 := by
    have h := Finset.card_image_le
      (s := (Finset.univ : Finset (Fin n × Fin n × Fin n)))
      (f := fun t : Fin n × Fin n × Fin n => (t.1, t.1, t.2.1, t.2.2))
    calc A1.card ≤ (Finset.univ : Finset (Fin n × Fin n × Fin n)).card := by
          simpa [A1] using h
      _ = n ^ 3 := hcard3
  have hcardA2 : A2.card ≤ n ^ 3 := by
    have h := Finset.card_image_le
      (s := (Finset.univ : Finset (Fin n × Fin n × Fin n)))
      (f := fun t : Fin n × Fin n × Fin n => (t.1, t.2.1, t.2.2, t.2.2))
    calc A2.card ≤ (Finset.univ : Finset (Fin n × Fin n × Fin n)).card := by
          simpa [A2] using h
      _ = n ^ 3 := hcard3
  have hcard_union : (A1 ∪ A2).card ≤ 2 * n ^ 3 := by
    calc (A1 ∪ A2).card ≤ A1.card + A2.card := Finset.card_union_le A1 A2
      _ ≤ n ^ 3 + n ^ 3 := add_le_add hcardA1 hcardA2
      _ = 2 * n ^ 3 := by ring
  calc quadCount w v ({0} : Finset ℝ) = T.card := rfl
    _ ≤ (A1 ∪ A2).card := Finset.card_le_card hsub
    _ ≤ 2 * n ^ 3 := hcard_union

private lemma dense_zero_contra {n : ℕ} (hn : 5 ≤ n) (w v : Fin n → ℝ)
    (hw : Function.Injective w) (hv : Function.Injective v)
    (ε : ℝ) (_hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hd : (1 - ε) * (n : ℝ) ^ 4 ≤ (quadCount w v ({0} : Finset ℝ) : ℝ)) : False := by
  have hle := quadCount_zero_le_asm w v hw hv
  have hleR : (quadCount w v ({0} : Finset ℝ) : ℝ) ≤ 2 * (n : ℝ) ^ 3 := by
    have h : ((quadCount w v ({0} : Finset ℝ) : ℕ) : ℝ) ≤
        ((2 * n ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast hle
    push_cast at h
    exact h
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hhalf : (1 / 2 : ℝ) * (n : ℝ) ^ 4 ≤ (1 - ε) * (n : ℝ) ^ 4 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have hge : (1 / 2 : ℝ) * (n : ℝ) ^ 4 ≤ 2 * (n : ℝ) ^ 3 :=
    le_trans hhalf (le_trans hd hleR)
  have hgt : (2 : ℝ) * (n : ℝ) ^ 3 < (1 / 2 : ℝ) * (n : ℝ) ^ 4 := by
    have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcube : 0 < (n : ℝ) ^ 3 := pow_pos hnpos 3
    have hlt : (2 : ℝ) < (1 / 2 : ℝ) * (n : ℝ) := by linarith
    calc (2 : ℝ) * (n : ℝ) ^ 3
        < ((1 / 2 : ℝ) * (n : ℝ)) * (n : ℝ) ^ 3 :=
          mul_lt_mul_of_pos_right hlt hcube
      _ = (1 / 2 : ℝ) * (n : ℝ) ^ 4 := by ring
  linarith

/-- Full Lemma C4: combine minor-arc energy bound and analytic upper bound. -/
lemma lemma_C4_full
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
              (12 / Real.sqrt (2 * Real.pi) + ε) * (m : ℝ) ^ (-(5 : ℝ) / 2) := by
  have hKroos_pos : 0 < 5 / roosConst := div_pos (by norm_num) roosConst_pos
  obtain ⟨M1, hM1⟩ := lemma_C4_minor_arc_gen C3 η1 (5 / roosConst) hC3 hη1_pos hη1_lt hKroos_pos
  obtain ⟨M2, hM2ge, hM2⟩ := lemma_C4_upper_from_minor C3 hC3 ε hε
  refine ⟨max M1 M2, le_trans hM2ge (le_max_right _ _), ?_⟩
  intro m hm a b ha hb harange hbrange hanonc hbnonc x
  have hm1 : M1 ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : M2 ≤ m := le_trans (le_max_right _ _) hm
  apply hM2 m hm2 a b ha hb harange hbrange
  intro θ hθlo hθhi
  have hmin := hM1 m hm1 a b ha hb harange hbrange hanonc hbnonc θ (le_of_lt hθlo) hθhi
  simpa [roosEnergy, roosPhi, circleDist] using hmin

private lemma card_filter_mod_equiv {n m : ℕ} (I : Finset (Fin n)) (e : Fin m ≃ I)
    (a : Fin n → ℤ) (p : ℕ) (r : ℤ) :
    ((Finset.univ : Finset (Fin m)).filter fun t => a (e t).1 % (p : ℤ) = r).card =
      (I.filter fun i => a i % (p : ℤ) = r).card := by
  classical
  apply Finset.card_bij (fun t _ => (e t).1)
  · intro t ht
    have hcond : a (e t).1 % (p : ℤ) = r := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨(e t).2, hcond⟩
  · intro t1 _ t2 _ h
    exact e.injective (Subtype.ext h)
  · intro i hi
    have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
    refine ⟨e.symm ⟨i, hiI⟩, ?_, ?_⟩
    · have hcond : a i % (p : ℤ) = r := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : e (e.symm ⟨i, hiI⟩) = ⟨i, hiI⟩ := e.apply_symm_apply _
      rw [heq]
      exact hcond
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hiI⟩)

private lemma intSum_cast_eq_sum {m : ℕ} (a b : Fin m → ℤ) (σ : Equiv.Perm (Fin m)) :
    ((permIntSum a b σ : ℤ) : ℝ) = ∑ t : Fin m, (a t : ℝ) * (b (σ t) : ℝ) := by
  unfold permIntSum
  push_cast
  rfl

/-- Bridge lemma converting `coreIntAtomProb` bounds into Lemma C4 bounds. -/
private lemma coreIntAtomProb_le_of_C4
    {n : ℕ} (δ0 η0 : ℝ)
    (hδ0_lt : δ0 < 1 / 100)
    (C2 C3 ε4 : ℝ) (hC2_pos : 0 < C2) (_hC3 : 1 ≤ C3) (h2C2 : 2 * C2 ≤ C3)
    (hε4 : 0 < ε4)
    (M0 : ℕ)
    (hC4 : ∀ (m : ℕ), M0 ≤ m →
        ∀ (a b : Fin m → ℤ),
          Function.Injective a → Function.Injective b →
          (∀ i, 0 ≤ a i ∧ (a i : ℝ) ≤ C3 * (m : ℝ)) →
          (∀ k, 0 ≤ b k ∧ (b k : ℝ) ≤ C3 * (m : ℝ)) →
          (∀ (p : ℕ), Nat.Prime p → ∀ (r : ℤ),
            ((Finset.univ.filter fun i => a i % (p : ℤ) = r).card : ℝ) ≤
              (1 - η0 / 2) * (m : ℝ)) →
          (∀ (p : ℕ), Nat.Prime p → ∀ (r : ℤ),
            ((Finset.univ.filter fun k => b k % (p : ℤ) = r).card : ℝ) ≤
              (1 - η0 / 2) * (m : ℝ)) →
          ∀ x : ℤ,
            permIntAtomProb a b x ≤
              (12 / Real.sqrt (2 * Real.pi) + ε4) * (m : ℝ) ^ (-(5 : ℝ) / 2))
    (Jcl Kcl : Finset (Fin n))
    (a b : Fin n → ℤ)
    (ha_range : ∀ j ∈ Jcl, 0 ≤ a j ∧ (a j : ℝ) ≤ C2 * (n : ℝ))
    (hb_range : ∀ l ∈ Kcl, 0 ≤ b l ∧ (b l : ℝ) ≤ C2 * (n : ℝ))
    (ha_inj : Set.InjOn a Jcl) (hb_inj : Set.InjOn b Kcl)
    (I I' : Finset (Fin n))
    (hGC : GoodCore δ0 η0 Jcl Kcl a b I I')
    (hM0 : M0 ≤ I.card)
    (x' : ℝ) (M : ℝ)
    (hcmp : (12 / Real.sqrt (2 * Real.pi) + ε4) * (I.card : ℝ) ^ (-(5 : ℝ) / 2) ≤ M) :
    coreIntAtomProb I I' a b x' ≤ M := by
  classical
  rcases hGC with ⟨hI_sub, hI'_sub, hcardI, hsize, hI_pnc, hI'_pnc⟩
  let m : ℕ := I.card
  have hcardI' : Fintype.card ↥I' = m := by
    rw [Fintype.card_coe]
    dsimp [m]
    exact hcardI.symm
  let eI : Fin m ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let eI' : Fin m ≃ I' := (Fintype.equivFinOfCardEq hcardI').symm
  let a' : Fin m → ℤ := fun t => a (eI t).1
  let b' : Fin m → ℤ := fun t => b (eI' t).1
  have ha'_inj : Function.Injective a' := by
    intro t1 t2 h
    have hm1 : (eI t1).1 ∈ Jcl := hI_sub (eI t1).2
    have hm2 : (eI t2).1 ∈ Jcl := hI_sub (eI t2).2
    have hsub : eI t1 = eI t2 := Subtype.ext (ha_inj hm1 hm2 h)
    exact eI.injective hsub
  have hb'_inj : Function.Injective b' := by
    intro t1 t2 h
    have hm1 : (eI' t1).1 ∈ Kcl := hI'_sub (eI' t1).2
    have hm2 : (eI' t2).1 ∈ Kcl := hI'_sub (eI' t2).2
    have hsub : eI' t1 = eI' t2 := Subtype.ext (hb_inj hm1 hm2 h)
    exact eI'.injective hsub
  have hδ0_le_half : (1 / 2 : ℝ) ≤ 1 - 5 * δ0 := by linarith
  have hsize' : (1 - 5 * δ0) * (n : ℝ) ≤ (m : ℝ) := by
    dsimp [m]
    exact hsize
  have hn_le_2m : (n : ℝ) ≤ 2 * (m : ℝ) := by
    have hprod := mul_le_mul_of_nonneg_right hδ0_le_half (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have ha'_range : ∀ t : Fin m, 0 ≤ a' t ∧ (a' t : ℝ) ≤ C3 * (m : ℝ) := by
    intro t
    have hmem : (eI t).1 ∈ Jcl := hI_sub (eI t).2
    have h := ha_range (eI t).1 hmem
    refine ⟨h.1, ?_⟩
    have hle1 : (a' t : ℝ) ≤ C2 * (n : ℝ) := h.2
    have hle2 : C2 * (n : ℝ) ≤ C3 * (m : ℝ) := by
      calc C2 * (n : ℝ) ≤ C2 * (2 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hn_le_2m hC2_pos.le
        _ = (2 * C2) * (m : ℝ) := by ring
        _ ≤ C3 * (m : ℝ) := mul_le_mul_of_nonneg_right h2C2 hm_nonneg
    exact le_trans hle1 hle2
  have hb'_range : ∀ t : Fin m, 0 ≤ b' t ∧ (b' t : ℝ) ≤ C3 * (m : ℝ) := by
    intro t
    have hmem : (eI' t).1 ∈ Kcl := hI'_sub (eI' t).2
    have h := hb_range (eI' t).1 hmem
    refine ⟨h.1, ?_⟩
    have hle1 : (b' t : ℝ) ≤ C2 * (n : ℝ) := h.2
    have hle2 : C2 * (n : ℝ) ≤ C3 * (m : ℝ) := by
      calc C2 * (n : ℝ) ≤ C2 * (2 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hn_le_2m hC2_pos.le
        _ = (2 * C2) * (m : ℝ) := by ring
        _ ≤ C3 * (m : ℝ) := mul_le_mul_of_nonneg_right h2C2 hm_nonneg
    exact le_trans hle1 hle2
  have ha'_pnc : ∀ (p : ℕ), Nat.Prime p → ∀ (r : ℤ),
      ((Finset.univ.filter fun t : Fin m => a' t % (p : ℤ) = r).card : ℝ) ≤
        (1 - η0 / 2) * (m : ℝ) := by
    intro p hp r
    have hc : ((Finset.univ.filter fun t : Fin m => a' t % (p : ℤ) = r).card : ℝ) =
        ((I.filter fun i => a i % (p : ℤ) = r).card : ℝ) := by
      have h1 : (Finset.univ.filter fun t : Fin m => a' t % (p : ℤ) = r) =
          (Finset.univ.filter fun t : Fin m => a (eI t).1 % (p : ℤ) = r) := rfl
      rw [h1]
      exact congrArg (fun k : ℕ => (k : ℝ)) (card_filter_mod_equiv I eI a p r)
    rw [hc]
    have h := hI_pnc p hp r
    simpa [m] using h
  have hb'_pnc : ∀ (p : ℕ), Nat.Prime p → ∀ (r : ℤ),
      ((Finset.univ.filter fun t : Fin m => b' t % (p : ℤ) = r).card : ℝ) ≤
        (1 - η0 / 2) * (m : ℝ) := by
    intro p hp r
    have hc : ((Finset.univ.filter fun t : Fin m => b' t % (p : ℤ) = r).card : ℝ) =
        ((I'.filter fun i => b i % (p : ℤ) = r).card : ℝ) := by
      have h1 : (Finset.univ.filter fun t : Fin m => b' t % (p : ℤ) = r) =
          (Finset.univ.filter fun t : Fin m => b (eI' t).1 % (p : ℤ) = r) := rfl
      rw [h1]
      exact congrArg (fun k : ℕ => (k : ℝ)) (card_filter_mod_equiv I' eI' b p r)
    rw [hc]
    have h := hI'_pnc p hp r
    have hm_eq : (I'.card : ℝ) = (m : ℝ) := by
      dsimp [m]
      exact_mod_cast hcardI.symm
    rw [hm_eq] at h
    exact h
  by_cases hxint : ∃ k : ℤ, x' = (k : ℝ)
  · obtain ⟨k, rfl⟩ := hxint
    have heqval : coreIntAtomProb I I' a b (k : ℝ) = permIntAtomProb a' b' k := by
      unfold coreIntAtomProb permIntAtomProb
      have hcard : ((Finset.univ.filter fun τ : I ≃ I' =>
          ∑ i : I, (a i.1 : ℝ) * (b (τ i).1 : ℝ) = (k : ℝ)).card) =
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            permIntSum a' b' σ = k).card) := by
        have hsum_eq : ∀ τ : I ≃ I',
            ((permIntSum a' b' (eI.trans (τ.trans eI'.symm)) : ℤ) : ℝ) =
              ∑ i : I, (a i.1 : ℝ) * (b (τ i).1 : ℝ) := by
          intro τ
          rw [intSum_cast_eq_sum a' b' (eI.trans (τ.trans eI'.symm))]
          calc
            ∑ t : Fin m, (a' t : ℝ) * (b' ((eI.trans (τ.trans eI'.symm)) t) : ℝ)
                = ∑ t : Fin m, (a (eI t).1 : ℝ) * (b (τ (eI t)).1 : ℝ) := by
                  apply Finset.sum_congr rfl
                  intro t ht
                  have hval : eI' ((eI.trans (τ.trans eI'.symm)) t) = τ (eI t) := by
                    simp [Equiv.trans_apply]
                  simp [a', b']
            _ = ∑ i : I, (a i.1 : ℝ) * (b (τ i).1 : ℝ) := by
                  rw [Equiv.sum_comp eI (fun i : I => (a i.1 : ℝ) * (b (τ i).1 : ℝ))]
        apply Finset.card_bij
          (fun τ _ => eI.trans (τ.trans eI'.symm))
        · intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          have hcast : ((permIntSum a' b' (eI.trans (τ.trans eI'.symm)) : ℤ) : ℝ) =
              (k : ℝ) := by
            rw [hsum_eq τ, hτ]
          exact_mod_cast hcast
        · intro τ1 _ τ2 _ heq
          apply Equiv.ext
          intro i
          have hfun := congrArg (fun σ : Equiv.Perm (Fin m) => σ (eI.symm i)) heq
          have h1 : eI' ((eI.trans (τ1.trans eI'.symm)) (eI.symm i)) = τ1 i := by
            simp [Equiv.trans_apply]
          have h2 : eI' ((eI.trans (τ2.trans eI'.symm)) (eI.symm i)) = τ2 i := by
            simp [Equiv.trans_apply]
          rw [← h1, ← h2]
          exact congrArg eI' hfun
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          refine ⟨eI.symm.trans (σ.trans eI'), ?_, ?_⟩
          · have hφ : eI.trans ((eI.symm.trans (σ.trans eI')).trans eI'.symm) = σ := by
              apply Equiv.ext
              intro t
              simp [Equiv.trans_apply]
            have hcast := hsum_eq (eI.symm.trans (σ.trans eI'))
            rw [hφ] at hcast
            have hkR : ((permIntSum a' b' σ : ℤ) : ℝ) = (k : ℝ) := by rw [hσ]
            exact hcast.symm.trans hkR
          · apply Equiv.ext
            intro t
            simp [Equiv.trans_apply]
      rw [hcard]
    have hle := hC4 m (by dsimp [m]; exact hM0) a' b' ha'_inj hb'_inj ha'_range
      hb'_range ha'_pnc hb'_pnc k
    rw [heqval]
    exact le_trans hle hcmp
  · have hzero : coreIntAtomProb I I' a b x' = 0 := by
      unfold coreIntAtomProb
      have hempty : ¬ ∃ τ : I ≃ I',
          ∑ i : I, (a i.1 : ℝ) * (b (τ i).1 : ℝ) = x' := by
        rintro ⟨τ, hτ⟩
        refine hxint ⟨∑ i : I, a i.1 * b (τ i).1, ?_⟩
        have hcast : (((∑ i : I, a i.1 * b (τ i).1 : ℤ) : ℤ) : ℝ) =
            ∑ i : I, (a i.1 : ℝ) * (b (τ i).1 : ℝ) := by
          push_cast
          rfl
        rw [hcast, hτ]
      have hfilter : (Finset.univ.filter fun τ : I ≃ I' =>
          ∑ i : I, (a i.1 : ℝ) * (b (τ i).1 : ℝ) = x') = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro τ _ hτ
        exact hempty ⟨τ, hτ⟩
      rw [hfilter]
      simp
    rw [hzero]
    have hM_nonneg : 0 ≤ M := by
      have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) :=
        Real.sqrt_pos.mpr (by positivity)
      have hbase_pos : 0 < 12 / Real.sqrt (2 * Real.pi) + ε4 := by
        have : 0 < 12 / Real.sqrt (2 * Real.pi) := div_pos (by norm_num) hsqrt_pos
        linarith
      have hpow_nonneg : 0 ≤ (I.card : ℝ) ^ (-(5 : ℝ) / 2) :=
        Real.rpow_nonneg (Nat.cast_nonneg I.card) _
      have hprod : 0 ≤ (12 / Real.sqrt (2 * Real.pi) + ε4) *
          (I.card : ℝ) ^ (-(5 : ℝ) / 2) := mul_nonneg hbase_pos.le hpow_nonneg
      linarith
    exact hM_nonneg

/-- Rank-1 extraction from DNPTV inverse theorem plus Elekes + Szemerédi–Trotter. -/
lemma rank1_from_dnptv_rnr
    (δ0 : ℝ) (hδ0_pos : 0 < δ0) (hδ0_lt : δ0 < 1 / 100) :
    ∃ (C1 : ℝ) (N0 : ℕ), 0 < C1 ∧
      ∀ (n : ℕ), N0 ≤ n →
        ∀ (w v : Fin n → ℝ) (x : ℝ),
          Function.Injective w → Function.Injective v →
          (n : ℝ) ^ (-(5 : ℝ) / 2) ≤ permAtomProb w v x →
          ∃ (g : ℝ) (L : ℕ) (Q : Finset ℝ),
            g ≠ 0 ∧ 1 ≤ L ∧ (L : ℝ) ≤ C1 * (n : ℝ) ^ 2 ∧
            (∀ y : ℝ, y ∈ Q ↔ ∃ m : ℤ, |m| ≤ (L : ℤ) ∧ y = (m : ℝ) * g) ∧
            (1 - (δ0 / 4) ^ 2) * (n : ℝ) ^ 4 ≤ (quadCount w v Q : ℝ) := by
  classical
  let ε : ℝ := (δ0 / 4) ^ 2
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_lt1 : ε < 1 := by
    dsimp [ε]
    have h1 : δ0 / 4 < 1 := by linarith
    have hpos : 0 < δ0 / 4 := by linarith
    nlinarith [sq_nonneg (δ0 / 4 - 1)]
  have hε_le_half : ε ≤ 1 / 2 := by
    dsimp [ε]
    have h1 : δ0 / 4 ≤ 1 / 4 := by linarith
    have hpos : 0 < δ0 / 4 := by linarith
    nlinarith [sq_nonneg (δ0 / 4 - 1)]
  obtain ⟨R, C1, N1, hC1_pos, hDNPTV⟩ := dnptv_inverse_prod_eps ε hε_pos hε_lt1
  let Acoef : ℝ := 1 - ε
  have hAcoef_pos : 0 < Acoef := by dsimp [Acoef]; linarith
  let c_st : ℝ := Acoef ^ 3 / (512 * (4 : ℝ) ^ R)
  have hc_st_pos : 0 < c_st := by
    dsimp [c_st]
    positivity
  let N_st : ℝ := 2 * (4 * (2 : ℝ) ^ R + 1) / Acoef
  let T : ℝ := max (max 5 (max (N1 : ℝ) (max N_st ((C1 / c_st) ^ 2)))) 0
  obtain ⟨N0, hN0⟩ := exists_nat_gt T
  refine ⟨C1, N0, hC1_pos, ?_⟩
  intro n hn w v x hw hv hρ
  have hT_lt : T < (n : ℝ) := by
    have h1 : T < (N0 : ℝ) := hN0
    have h2 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h5_lt : (5 : ℝ) < (n : ℝ) := by
    have hle : (5 : ℝ) ≤ T := by
      dsimp [T]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have hN1_lt : (N1 : ℝ) < (n : ℝ) := by
    have hle1 : (N1 : ℝ) ≤ max (N1 : ℝ) (max N_st ((C1 / c_st) ^ 2)) := le_max_left _ _
    have hle2 : max (N1 : ℝ) (max N_st ((C1 / c_st) ^ 2)) ≤
        max 5 (max (N1 : ℝ) (max N_st ((C1 / c_st) ^ 2))) := le_max_right _ _
    have hle3 : max 5 (max (N1 : ℝ) (max N_st ((C1 / c_st) ^ 2))) ≤ T := by
      dsimp [T]
      exact le_max_left _ _
    linarith
  have hNst_lt : N_st < (n : ℝ) := by
    have hle0 : N_st ≤ max N_st ((C1 / c_st) ^ 2) := le_max_left _ _
    have hle1 : max N_st ((C1 / c_st) ^ 2) ≤
        max (N1 : ℝ) (max N_st ((C1 / c_st) ^ 2)) := le_max_right _ _
    have hle2 : max (N1 : ℝ) (max N_st ((C1 / c_st) ^ 2)) ≤
        max 5 (max (N1 : ℝ) (max N_st ((C1 / c_st) ^ 2))) := le_max_right _ _
    have hle3 : max 5 (max (N1 : ℝ) (max N_st ((C1 / c_st) ^ 2))) ≤ T := by
      dsimp [T]
      exact le_max_left _ _
    linarith
  have hCc_lt : (C1 / c_st) ^ 2 < (n : ℝ) := by
    have hle0 : (C1 / c_st) ^ 2 ≤ max N_st ((C1 / c_st) ^ 2) := le_max_right _ _
    have hle1 : max N_st ((C1 / c_st) ^ 2) ≤
        max (N1 : ℝ) (max N_st ((C1 / c_st) ^ 2)) := le_max_right _ _
    have hle2 : max (N1 : ℝ) (max N_st ((C1 / c_st) ^ 2)) ≤
        max 5 (max (N1 : ℝ) (max N_st ((C1 / c_st) ^ 2))) := le_max_right _ _
    have hle3 : max 5 (max (N1 : ℝ) (max N_st ((C1 / c_st) ^ 2))) ≤ T := by
      dsimp [T]
      exact le_max_left _ _
    linarith
  have hn5 : 5 ≤ n := by
    have : (5 : ℝ) ≤ (n : ℝ) := le_of_lt h5_lt
    exact_mod_cast this
  have hn2 : 2 ≤ n := by omega
  have hN1_le : N1 ≤ n := by
    have : (N1 : ℝ) ≤ (n : ℝ) := le_of_lt hN1_lt
    exact_mod_cast this
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hρ_pos : 0 < permAtomProb w v x :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hρ
  have hρ_inv_le : (permAtomProb w v x)⁻¹ ≤ (n : ℝ) ^ ((5 : ℝ) / 2) := by
    have hinv := (inv_le_inv₀ hρ_pos (Real.rpow_pos_of_pos hn_pos _)).mpr hρ
    have hpow_inv : ((n : ℝ) ^ (-(5 : ℝ) / 2))⁻¹ = (n : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_neg (le_of_lt hn_pos)]
      congr 1
      norm_num
    rwa [hpow_inv] at hinv
  have hC1_lt_cst : C1 * (n : ℝ) ^ ((3 : ℝ) / 2) < c_st * (n : ℝ) ^ 2 := by
    have hsqrt_gt : C1 / c_st < Real.sqrt (n : ℝ) := by
      have h1 : (C1 / c_st) ^ 2 < (Real.sqrt (n : ℝ)) ^ 2 := by
        rwa [Real.sq_sqrt hn_pos.le]
      exact (sq_lt_sq₀ (div_pos hC1_pos hc_st_pos).le (Real.sqrt_nonneg _)).mp h1
    have hmul : C1 < c_st * Real.sqrt (n : ℝ) := by
      have h := mul_lt_mul_of_pos_left hsqrt_gt hc_st_pos
      rwa [mul_div_cancel₀ _ hc_st_pos.ne'] at h
    have hn32_pos : 0 < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    have hmul2 := mul_lt_mul_of_pos_right hmul hn32_pos
    have hprod : Real.sqrt (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
      have h2 : (1 : ℝ) / 2 + (3 : ℝ) / 2 = (2 : ℝ) := by norm_num
      rw [h2, Real.rpow_two]
    calc C1 * (n : ℝ) ^ ((3 : ℝ) / 2)
        < c_st * Real.sqrt (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := hmul2
      _ = c_st * (Real.sqrt (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by ring
      _ = c_st * (n : ℝ) ^ 2 := by rw [hprod]
  obtain ⟨r, Q, hrR, hQcard, hdense⟩ := hDNPTV n hN1_le w v x hρ
  by_cases hr0 : r = 0
  · subst r
    have hQ0 : Q.toFinset = {0} := by
      ext y
      rw [Q.mem_iff y, Finset.mem_singleton]
      simp only [Fin.sum_univ_zero]
      constructor
      · rintro ⟨m, hm, hy⟩
        exact hy
      · intro hy
        refine ⟨(Fin.elim0 : Fin 0 → ℤ), ?_, ?_⟩
        · intro t
          exact Fin.elim0 t
        · exact hy
    have hd0 : (1 - ε) * (n : ℝ) ^ 4 ≤ (quadCount w v ({0} : Finset ℝ) : ℝ) := by
      simpa [hQ0] using hdense
    exact absurd hd0 (dense_zero_contra hn5 w v hw hv ε hε_pos.le hε_le_half)
  · by_cases hr1 : r = 1
    · subst r
      let g : ℝ := Q.gen 0
      let L : ℕ := Q.lim 0
      have hmem1 : ∀ y : ℝ, y ∈ Q.toFinset ↔
          ∃ m : ℤ, |m| ≤ (L : ℤ) ∧ y = (m : ℝ) * g := by
        intro y
        rw [Q.mem_iff y]
        constructor
        · rintro ⟨m, hm, hy⟩
          refine ⟨m 0, ?_, ?_⟩
          · simpa [L] using hm 0
          · simpa [Fin.sum_univ_one, g] using hy
        · rintro ⟨m, hm, hy⟩
          refine ⟨fun _ : Fin 1 => m, ?_, ?_⟩
          · intro t
            have ht : t = 0 := Fin.eq_zero t
            rw [ht]
            simpa [L] using hm
          · simpa [Fin.sum_univ_one, g] using hy
      have hcard_eq1 : Q.toFinset.card = 2 * L + 1 := by
        have h := Q.card_eq
        simpa [L, Fin.prod_univ_one] using h
      have hg_ne : g ≠ 0 := by
        intro hg0
        have hQ0 : Q.toFinset = {0} := by
          ext y
          rw [hmem1 y, Finset.mem_singleton]
          constructor
          · rintro ⟨m, hm, rfl⟩
            simp [hg0]
          · intro hy
            refine ⟨0, ?_, ?_⟩
            · rw [abs_zero]
              exact_mod_cast Nat.zero_le L
            · simp [hy, hg0]
        have hd0 : (1 - ε) * (n : ℝ) ^ 4 ≤ (quadCount w v ({0} : Finset ℝ) : ℝ) := by
          simpa [hQ0] using hdense
        exact dense_zero_contra hn5 w v hw hv ε hε_pos.le hε_le_half hd0
      have hL_ge1 : 1 ≤ L := by
        by_contra hnot
        have hL0 : L = 0 := by omega
        have hQ0 : Q.toFinset = {0} := by
          ext y
          rw [hmem1 y, Finset.mem_singleton]
          constructor
          · rintro ⟨m, hm, rfl⟩
            have hle : |m| ≤ 0 := by simpa [hL0] using hm
            have hm0 : m = 0 := by
              have h := abs_le.mp hle
              omega
            simp [hm0]
          · intro hy
            refine ⟨0, ?_, ?_⟩
            · rw [abs_zero]
              exact_mod_cast Nat.zero_le L
            · simp [hy]
        have hd0 : (1 - ε) * (n : ℝ) ^ 4 ≤ (quadCount w v ({0} : Finset ℝ) : ℝ) := by
          simpa [hQ0] using hdense
        exact dense_zero_contra hn5 w v hw hv ε hε_pos.le hε_le_half hd0
      have hpow_mul : (n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) =
          (n : ℝ) ^ 2 := by
        rw [← Real.rpow_add hn_pos]
        have h2 : (5 : ℝ) / 2 + -(1 : ℝ) / 2 = (2 : ℝ) := by norm_num
        rw [h2, Real.rpow_two]
      have hQcard_le : (Q.toFinset.card : ℝ) ≤ C1 * (n : ℝ) ^ 2 := by
        have hQcard1 : (Q.toFinset.card : ℝ) ≤
            C1 * (permAtomProb w v x)⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
          simpa using hQcard
        have h1 : (Q.toFinset.card : ℝ) ≤
            C1 * (n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
          calc (Q.toFinset.card : ℝ)
              ≤ C1 * (permAtomProb w v x)⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 2) := hQcard1
            _ ≤ C1 * (n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
                apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
                exact mul_le_mul_of_nonneg_left hρ_inv_le hC1_pos.le
        calc (Q.toFinset.card : ℝ)
            ≤ C1 * (n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) := h1
          _ = C1 * ((n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2)) := by ring
          _ = C1 * (n : ℝ) ^ 2 := by rw [hpow_mul]
      have hcard_real : (Q.toFinset.card : ℝ) = 2 * (L : ℝ) + 1 := by
        have h := congrArg (fun k : ℕ => (k : ℝ)) hcard_eq1
        push_cast at h
        exact h
      have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have hL_upper : (L : ℝ) ≤ C1 * (n : ℝ) ^ 2 := by linarith
      have hdense' : (1 - (δ0 / 4) ^ 2) * (n : ℝ) ^ 4 ≤ (quadCount w v Q.toFinset : ℝ) := by
        have hεeq : ε = (δ0 / 4) ^ 2 := rfl
        rw [hεeq] at hdense
        exact hdense
      exact ⟨g, L, Q.toFinset, hg_ne, hL_ge1, hL_upper, hmem1, hdense'⟩
    · -- rank at least 2
      have hr2 : 2 ≤ r := by omega
      have hnr_le : (n : ℝ) ^ (-(r : ℝ) / 2) ≤ (n : ℝ) ^ (-1 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hn1R
        have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        linarith
      have hpow_comb2 : (n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-1 : ℝ) =
          (n : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_add hn_pos]
        congr 1
        norm_num
      have hQ_upper : (Q.toFinset.card : ℝ) ≤ C1 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
        have hnonneg : 0 ≤ C1 * (n : ℝ) ^ ((5 : ℝ) / 2) :=
          mul_nonneg hC1_pos.le (Real.rpow_nonneg hn_pos.le _)
        calc (Q.toFinset.card : ℝ)
            ≤ C1 * (permAtomProb w v x)⁻¹ * (n : ℝ) ^ (-(r : ℝ) / 2) := hQcard
          _ ≤ C1 * (n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-(r : ℝ) / 2) := by
              apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
              exact mul_le_mul_of_nonneg_left hρ_inv_le hC1_pos.le
          _ ≤ C1 * (n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-1 : ℝ) := by
              exact mul_le_mul_of_nonneg_left hnr_le hnonneg
          _ = C1 * ((n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-1 : ℝ)) := by ring
          _ = C1 * (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [hpow_comb2]
      have hn_large_r : 2 * (4 * (2 : ℝ) ^ r + 1) / Acoef ≤ (n : ℝ) := by
        have h2pow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ R :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hrR
        have hmono : 2 * (4 * (2 : ℝ) ^ r + 1) / Acoef ≤ N_st := by
          dsimp [N_st]
          apply div_le_div_of_nonneg_right _ hAcoef_pos.le
          linarith
        exact hmono.trans hNst_lt.le
      have hst := gap_card_lower_bound_szemeredi_trotter Q w v hw hv
        hAcoef_pos hdense hn_large_r
      have h4pow : (4 : ℝ) ^ r ≤ (4 : ℝ) ^ R :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hrR
      have hlow : c_st * (n : ℝ) ^ 2 ≤ (Q.toFinset.card : ℝ) := by
        have hcoef : c_st ≤ Acoef ^ 3 / (512 * (4 : ℝ) ^ r) := by
          dsimp [c_st]
          apply div_le_div_of_nonneg_left (pow_nonneg hAcoef_pos.le 3) (by positivity)
          nlinarith
        exact (mul_le_mul_of_nonneg_right hcoef (sq_nonneg (n : ℝ))).trans hst
      linarith

/-! ## Elementary estimates for the upper bound -/

private lemma five_halves_bound {δ0 : ℝ} (hδ0_pos : 0 < δ0) (hδ0_lt : δ0 < 1 / 100) :
    (1 - 5 * δ0) ^ (-(5 : ℝ) / 2) ≤ 1 + 25 * δ0 := by
  let u : ℝ := 1 - 5 * δ0
  let t : ℝ := 25 * δ0
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht_le : t ≤ 1 / 4 := by dsimp [t]; linarith
  have h1t_pos : 0 < 1 - t := by linarith
  have hbern : 1 - t ≤ u ^ 5 := by
    have h := one_add_mul_le_pow (a := -(5 * δ0)) (n := 5)
      (by linarith : -2 ≤ -(5 * δ0))
    have h2 : 1 + ((5 : ℕ) : ℝ) * (-(5 * δ0)) = 1 - t := by
      dsimp [t]
      ring
    rw [h2] at h
    exact h
  have hexp_eq : u ^ (-(5 : ℝ) / 2) = (u ^ 5) ^ (-(1 : ℝ) / 2) := by
    calc u ^ (-(5 : ℝ) / 2)
        = u ^ (((5 : ℕ) : ℝ) * (-(1 : ℝ) / 2)) := by
            congr 1
            norm_num
      _ = (u ^ ((5 : ℕ) : ℝ)) ^ (-(1 : ℝ) / 2) :=
            Real.rpow_mul hu_pos.le _ _
      _ = (u ^ 5) ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_natCast]
  have hle1 : (u ^ 5) ^ (-(1 : ℝ) / 2) ≤ (1 - t) ^ (-(1 : ℝ) / 2) := by
    have hiff := Real.rpow_le_rpow_iff_of_neg (pow_pos hu_pos 5) h1t_pos
      (show (-(1 : ℝ) / 2) < 0 by norm_num)
    exact hiff.mpr hbern
  have hsqrt_eq : (1 - t) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (1 - t) := by
    have hneg : (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) := by norm_num
    rw [hneg, Real.rpow_neg (le_of_lt h1t_pos), ← Real.sqrt_eq_rpow, one_div]
  have hbound : 1 / Real.sqrt (1 - t) ≤ 1 + t := by
    let s : ℝ := Real.sqrt (1 - t)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1t_pos
    have hs_sq : s ^ 2 = 1 - t := Real.sq_sqrt (le_of_lt h1t_pos)
    have ht1_pos : 0 < 1 + t := by linarith
    have hpoly : 1 ≤ (1 + t) ^ 2 * (1 - t) := by
      have hsq_le : t ^ 2 ≤ 1 / 16 := by
        have hm := mul_nonneg ht0 (sub_nonneg.mpr ht_le)
        nlinarith
      have hnonneg : 0 ≤ 1 - t - t ^ 2 := by nlinarith
      have hprod : 0 ≤ t * (1 - t - t ^ 2) := mul_nonneg ht0 hnonneg
      have heq : (1 + t) ^ 2 * (1 - t) - 1 = t * (1 - t - t ^ 2) := by ring
      linarith
    have hx_nonneg : 0 ≤ 1 / (1 + t) := div_nonneg zero_le_one ht1_pos.le
    have hle_sqrt : 1 / (1 + t) ≤ s := by
      have hs_def : s = Real.sqrt (1 - t) := rfl
      rw [hs_def, Real.le_sqrt hx_nonneg (le_of_lt h1t_pos)]
      have hsq_inv : (1 / (1 + t)) ^ 2 = 1 / (1 + t) ^ 2 := by
        field_simp [ht1_pos.ne']
      rw [hsq_inv, div_le_iff₀ (pow_pos ht1_pos 2)]
      linarith
    have hmul : 1 ≤ (1 + t) * s := by
      have h := mul_le_mul_of_nonneg_left hle_sqrt ht1_pos.le
      have hleft : (1 + t) * (1 / (1 + t)) = 1 := by
        field_simp [ht1_pos.ne']
      rwa [hleft] at h
    exact (div_le_iff₀ hs_pos).mpr hmul
  have hmain : u ^ (-(5 : ℝ) / 2) ≤ 1 + t :=
    calc u ^ (-(5 : ℝ) / 2)
        = (u ^ 5) ^ (-(1 : ℝ) / 2) := hexp_eq
      _ ≤ (1 - t) ^ (-(1 : ℝ) / 2) := hle1
      _ = 1 / Real.sqrt (1 - t) := hsqrt_eq
      _ ≤ 1 + t := hbound
  simpa [u, t] using hmain

private lemma exists_delta0 (ε : ℝ) (hε : 0 < ε) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 < 1 / 100 ∧
      (12 / Real.sqrt (2 * Real.pi) + ε / 4) * (1 - 5 * δ0) ^ (-(5 : ℝ) / 2) ≤
        12 / Real.sqrt (2 * Real.pi) + 3 * ε / 4 := by
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hbase_pos : 0 < 12 / Real.sqrt (2 * Real.pi) + ε / 4 := by
    have : 0 < 12 / Real.sqrt (2 * Real.pi) := div_pos (by norm_num) hsqrt_pos
    linarith
  let B : ℝ := 12 / Real.sqrt (2 * Real.pi) + ε / 4
  let A : ℝ := B + 1
  have hBpos : 0 < B := hbase_pos
  have hA_pos : 0 < A := by dsimp [A]; linarith
  let δ0 : ℝ := min (1 / 200) (ε / (50 * A))
  have hδ0_pos : 0 < δ0 := by
    apply lt_min
    · norm_num
    · exact div_pos hε (mul_pos (by norm_num) hA_pos)
  have hδ0_lt : δ0 < 1 / 100 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨δ0, hδ0_pos, hδ0_lt, ?_⟩
  have hfive := five_halves_bound hδ0_pos hδ0_lt
  have hδ0_le : δ0 ≤ ε / (50 * A) := min_le_right _ _
  have h25δ : 25 * δ0 ≤ ε / (2 * A) := by
    have h := mul_le_mul_of_nonneg_left hδ0_le (by norm_num : (0 : ℝ) ≤ 25)
    have hEq : 25 * (ε / (50 * A)) = ε / (2 * A) := by
      field_simp [hA_pos.ne']
      ring
    linarith
  have hBnonneg : 0 ≤ B := le_of_lt hbase_pos
  have hB_le_A : B ≤ A := by dsimp [A]; linarith
  have hmul25 : B * (25 * δ0) ≤ ε / 2 := by
    have hm := mul_le_mul_of_nonneg_left h25δ hBnonneg
    have hfrac : B * (ε / (2 * A)) = (B / A) * (ε / 2) := by
      field_simp [hA_pos.ne']
    rw [hfrac] at hm
    have hBA : B / A ≤ 1 := (div_le_one hA_pos).mpr hB_le_A
    have hε2 : 0 ≤ ε / 2 := by linarith
    calc B * (25 * δ0) ≤ (B / A) * (ε / 2) := hm
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hBA hε2
      _ = ε / 2 := one_mul _
  have hprod_bound : B * (1 - 5 * δ0) ^ (-(5 : ℝ) / 2) ≤ B + ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hfive hBnonneg
    have h2 : B * (1 + 25 * δ0) ≤ B + ε / 2 := by
      have h3 : B * (1 + 25 * δ0) = B + B * (25 * δ0) := by ring
      linarith
    exact le_trans h1 h2
  have hgoal : B * (1 - 5 * δ0) ^ (-(5 : ℝ) / 2) ≤
      12 / Real.sqrt (2 * Real.pi) + 3 * ε / 4 := by
    have hEq : B + ε / 2 = 12 / Real.sqrt (2 * Real.pi) + 3 * ε / 4 := by
      dsimp [B]; ring
    linarith
  exact hgoal

private lemma exists_exp_decay_le_rpow
    (c K δ : ℝ) (hc : 0 < c) (hK : 0 ≤ K) (hδ : 0 < δ) (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      K * ((n : ℝ) + 1) ^ k * Real.exp (-(c * (n : ℝ))) ≤
        δ * (n : ℝ) ^ (-(5 : ℝ) / 2) := by
  let s : ℝ := (k : ℝ) + 3
  have hlim : Tendsto (fun x : ℝ => x ^ s * Real.exp (-(c * x))) atTop (𝓝 0) :=
    by
      simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c hc
  have hlimn : Tendsto (fun n : ℕ => (n : ℝ) ^ s * Real.exp (-(c * (n : ℝ))))
      atTop (𝓝 0) := hlim.comp tendsto_natCast_atTop_atTop
  let den : ℝ := K * (2 : ℝ) ^ k + 1
  have hden_pos : 0 < den := by
    have : 0 ≤ K * (2 : ℝ) ^ k := mul_nonneg hK (pow_nonneg (by norm_num) k)
    dsimp [den]
    linarith
  let δ' : ℝ := δ / den
  have hδ'_pos : 0 < δ' := div_pos hδ hden_pos
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ s * Real.exp (-(c * (n : ℝ))) < δ' :=
    hlimn.eventually (Iio_mem_nhds hδ'_pos)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 1 N0, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hN0n : N0 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hPpos : 0 < (n : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hPneg : (n : ℝ) ^ (-(5 : ℝ) / 2) = ((n : ℝ) ^ ((5 : ℝ) / 2))⁻¹ := by
    have hexp : -(5 : ℝ) / 2 = -((5 : ℝ) / 2) := by norm_num
    rw [hexp, Real.rpow_neg (le_of_lt hn_pos)]
  have hpoly_step : ((n : ℝ) + 1) ^ k * (n : ℝ) ^ ((5 : ℝ) / 2) ≤
      (2 : ℝ) ^ k * (n : ℝ) ^ (k + 3) := by
    have h1 : ((n : ℝ) + 1) ^ k ≤ (2 * (n : ℝ)) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have h2 : (2 * (n : ℝ)) ^ k = (2 : ℝ) ^ k * (n : ℝ) ^ k :=
      mul_pow 2 (n : ℝ) k
    have hP3 : (n : ℝ) ^ ((5 : ℝ) / 2) ≤ (n : ℝ) ^ 3 := by
      have h := Real.rpow_le_rpow_of_exponent_le hn1R
        (by norm_num : (5 : ℝ) / 2 ≤ (3 : ℝ))
      have h3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num]
        rw [Real.rpow_natCast]
      rwa [h3] at h
    have h3 : (n : ℝ) ^ k * (n : ℝ) ^ ((5 : ℝ) / 2) ≤
        (n : ℝ) ^ k * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hP3 (pow_nonneg hn_pos.le k)
    have h4 : (n : ℝ) ^ k * (n : ℝ) ^ 3 = (n : ℝ) ^ (k + 3) := by
      rw [← pow_add]
    calc ((n : ℝ) + 1) ^ k * (n : ℝ) ^ ((5 : ℝ) / 2)
        ≤ (2 * (n : ℝ)) ^ k * (n : ℝ) ^ ((5 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h1 hPpos.le
      _ = (2 : ℝ) ^ k * ((n : ℝ) ^ k * (n : ℝ) ^ ((5 : ℝ) / 2)) := by
          rw [h2]
          ring
      _ ≤ (2 : ℝ) ^ k * (n : ℝ) ^ (k + 3) :=
          mul_le_mul_of_nonneg_left (le_trans h3 (le_of_eq h4))
            (pow_nonneg (by norm_num) k)
  have hpow_eq : (n : ℝ) ^ (k + 3) = (n : ℝ) ^ s := by
    dsimp [s]
    rw [show (k : ℝ) + 3 = ((k + 3 : ℕ) : ℝ) by push_cast; ring]
    rw [Real.rpow_natCast]
  have hexp_nonneg : 0 ≤ Real.exp (-(c * (n : ℝ))) := le_of_lt (Real.exp_pos _)
  have hboundP : K * ((n : ℝ) + 1) ^ k * Real.exp (-(c * (n : ℝ))) *
      (n : ℝ) ^ ((5 : ℝ) / 2) ≤ δ := by
    have hstep : K * ((n : ℝ) + 1) ^ k * Real.exp (-(c * (n : ℝ))) *
        (n : ℝ) ^ ((5 : ℝ) / 2) =
        K * (((n : ℝ) + 1) ^ k * (n : ℝ) ^ ((5 : ℝ) / 2)) *
          Real.exp (-(c * (n : ℝ))) := by ring
    rw [hstep]
    have h1 : K * (((n : ℝ) + 1) ^ k * (n : ℝ) ^ ((5 : ℝ) / 2)) *
          Real.exp (-(c * (n : ℝ))) ≤
        K * ((2 : ℝ) ^ k * (n : ℝ) ^ (k + 3)) * Real.exp (-(c * (n : ℝ))) := by
      apply mul_le_mul_of_nonneg_right ?_ hexp_nonneg
      exact mul_le_mul_of_nonneg_left hpoly_step hK
    have h2 : K * ((2 : ℝ) ^ k * (n : ℝ) ^ (k + 3)) * Real.exp (-(c * (n : ℝ))) =
        K * (2 : ℝ) ^ k * ((n : ℝ) ^ s * Real.exp (-(c * (n : ℝ)))) := by
      rw [hpow_eq]
      ring
    have hlt : (n : ℝ) ^ s * Real.exp (-(c * (n : ℝ))) < δ' := hN0 n hN0n
    have hK2_nonneg : 0 ≤ K * (2 : ℝ) ^ k :=
      mul_nonneg hK (pow_nonneg (by norm_num) k)
    have h3 : K * (2 : ℝ) ^ k * ((n : ℝ) ^ s * Real.exp (-(c * (n : ℝ)))) ≤
        K * (2 : ℝ) ^ k * δ' :=
      mul_le_mul_of_nonneg_left (le_of_lt hlt) hK2_nonneg
    have h4 : K * (2 : ℝ) ^ k * δ' ≤ δ := by
      dsimp [δ']
      have hle : K * (2 : ℝ) ^ k ≤ den := by dsimp [den]; linarith
      calc K * (2 : ℝ) ^ k * (δ / den)
          = δ * (K * (2 : ℝ) ^ k / den) := by ring
        _ ≤ δ * 1 := by
            apply mul_le_mul_of_nonneg_left _ hδ.le
            exact (div_le_one hden_pos).mpr hle
        _ = δ := by ring
    calc K * (((n : ℝ) + 1) ^ k * (n : ℝ) ^ ((5 : ℝ) / 2)) *
          Real.exp (-(c * (n : ℝ)))
        ≤ K * ((2 : ℝ) ^ k * (n : ℝ) ^ (k + 3)) * Real.exp (-(c * (n : ℝ))) := h1
      _ = K * (2 : ℝ) ^ k * ((n : ℝ) ^ s * Real.exp (-(c * (n : ℝ)))) := h2
      _ ≤ K * (2 : ℝ) ^ k * δ' := h3
      _ ≤ δ := h4
  rw [hPneg, ← div_eq_mul_inv]
  exact (le_div_iff₀ hPpos).mpr hboundP

/-- Upper bound half of Hunter–Pohoata–Zhu Conjecture 3. -/
theorem theorem_targetC_upper :
    ∀ (ε : ℝ), 0 < ε →
      ∃ N0 : ℕ, ∀ (n : ℕ), N0 ≤ n →
        ∀ (w v : Fin n → ℝ) (x : ℝ),
          Function.Injective w → Function.Injective v →
          permAtomProb w v x ≤ (12 / Real.sqrt (2 * Real.pi) + ε) * (n : ℝ) ^ (-(5 : ℝ) / 2) := by
  intro ε hε
  obtain ⟨δ0, hδ0_pos, hδ0_lt, hδ0_bound⟩ := exists_delta0 ε hε
  obtain ⟨C1, Nrank, hC1_pos, hrank⟩ := rank1_from_dnptv_rnr δ0 hδ0_pos hδ0_lt
  let C2 : ℝ := max 1 (5 * C1)
  have hC2_ge1 : 1 ≤ C2 := le_max_left _ _
  have hC2_pos : 0 < C2 := lt_of_lt_of_le zero_lt_one hC2_ge1
  have hC2_ge_5C1 : 5 * C1 ≤ C2 := le_max_right _ _
  let C3 : ℝ := 2 * C2
  have hC3 : 1 ≤ C3 := by dsimp [C3]; linarith
  have h2C2 : 2 * C2 ≤ C3 := le_rfl
  let R0 : ℕ := Nat.ceil (Real.logb 2 (2 * C2 + 2))
  let η0 : ℝ := δ0 / (10 * (max 1 R0 : ℝ))
  have hmaxR0_ge1 : (1 : ℝ) ≤ (max 1 R0 : ℝ) := by
    have hnat : 1 ≤ max 1 R0 := le_max_left 1 R0
    exact_mod_cast hnat
  have hη0_pos : 0 < η0 := by
    apply div_pos hδ0_pos
    have hMpos : 0 < (max 1 R0 : ℝ) := lt_of_lt_of_le zero_lt_one hmaxR0_ge1
    nlinarith
  have hη0_lt : η0 < 1 := by
    have hden_ge : (10 : ℝ) ≤ 10 * (max 1 R0 : ℝ) := by nlinarith
    have hdiv : η0 ≤ δ0 / 10 := by
      dsimp [η0]
      exact div_le_div_of_nonneg_left hδ0_pos.le (by norm_num) hden_ge
    have hlt : δ0 / 10 < 1 := by linarith
    linarith
  have hη0_half_pos : 0 < η0 / 2 := by linarith
  have hη0_half_lt : η0 / 2 < 1 / 2 := by linarith
  have hε4_pos : 0 < ε / 4 := by linarith
  obtain ⟨M0, hM0_ge100, hC4⟩ :=
    lemma_C4_full C3 hC3 (η0 / 2) hη0_half_pos hη0_half_lt (ε / 4) hε4_pos
  have h1m2δ_pos : 0 < 1 - 2 * δ0 := by linarith
  have h1m5δ_pos : 0 < 1 - 5 * δ0 := by linarith
  let c1 : ℝ := δ0 ^ 2 * (1 - 2 * δ0) ^ 2 / 2
  have hc1_pos : 0 < c1 := by
    dsimp [c1]
    exact div_pos (mul_pos (pow_pos hδ0_pos 2) (pow_pos h1m2δ_pos 2)) (by norm_num)
  obtain ⟨Ntail1, hNtail1⟩ :=
    exists_exp_decay_le_rpow c1 1 (ε / 8) hc1_pos (by norm_num) (by linarith) 1
  let c2 : ℝ := η0 * (1 - 5 * δ0) / 8
  have hc2_pos : 0 < c2 := by
    dsimp [c2]
    exact div_pos (mul_pos hη0_pos h1m5δ_pos) (by norm_num)
  let K2 : ℝ := 2 * (C2 + 1) ^ 2
  have hK2_nonneg : 0 ≤ K2 := by dsimp [K2]; positivity
  obtain ⟨Ntail2, hNtail2⟩ :=
    exists_exp_decay_le_rpow c2 K2 (ε / 8) hc2_pos hK2_nonneg (by linarith) 3
  obtain ⟨Nsize, hNsize⟩ := exists_nat_gt ((M0 : ℝ) / (1 - 5 * δ0))
  let X : ℕ := max 100 (max Nsize (max Ntail1 Ntail2))
  let N0 : ℕ := max Nrank X
  refine ⟨N0, ?_⟩
  intro n hn w v x hw hv
  have hNrank_n : Nrank ≤ n := le_trans (le_max_left _ _) hn
  have hX_le : X ≤ N0 := le_max_right _ _
  have h100_X : 100 ≤ X := le_max_left _ _
  have hNsize_X : Nsize ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hNtail1_X : Ntail1 ≤ X := by
    have h1 : Ntail1 ≤ max Ntail1 Ntail2 := le_max_left _ _
    have h2 : max Ntail1 Ntail2 ≤ max Nsize (max Ntail1 Ntail2) := le_max_right _ _
    have h3 : max Nsize (max Ntail1 Ntail2) ≤
        max 100 (max Nsize (max Ntail1 Ntail2)) := le_max_right _ _
    exact le_trans (le_trans h1 h2) h3
  have hNtail2_X : Ntail2 ≤ X := by
    have h1 : Ntail2 ≤ max Ntail1 Ntail2 := le_max_right _ _
    have h2 : max Ntail1 Ntail2 ≤ max Nsize (max Ntail1 Ntail2) := le_max_right _ _
    have h3 : max Nsize (max Ntail1 Ntail2) ≤
        max 100 (max Nsize (max Ntail1 Ntail2)) := le_max_right _ _
    exact le_trans (le_trans h1 h2) h3
  have h100_n : 100 ≤ n := le_trans (le_trans h100_X hX_le) hn
  have hNsize_n : Nsize ≤ n := le_trans (le_trans hNsize_X hX_le) hn
  have hNtail1_n : Ntail1 ≤ n := le_trans (le_trans hNtail1_X hX_le) hn
  have hNtail2_n : Ntail2 ≤ n := le_trans (le_trans hNtail2_X hX_le) hn
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 12 := by
    have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi :=
      Real.sq_sqrt (by positivity)
    have hnonneg : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
    have hpi : Real.pi < 4 := Real.pi_lt_four
    nlinarith
  have hbase_ge1 : 1 ≤ 12 / Real.sqrt (2 * Real.pi) + ε := by
    have hdiv_gt1 : 1 < 12 / Real.sqrt (2 * Real.pi) := by
      rw [lt_div_iff₀ hsqrt_pos]
      linarith
    linarith
  have hbase_plus_pos : 0 < 12 / Real.sqrt (2 * Real.pi) + ε / 4 := by
    have hdiv_pos : 0 < 12 / Real.sqrt (2 * Real.pi) := div_pos (by norm_num) hsqrt_pos
    linarith
  have hsize_ge_M0 : (M0 : ℝ) ≤ (1 - 5 * δ0) * (n : ℝ) := by
    have hNsizeR : (Nsize : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNsize_n
    have hlt : (M0 : ℝ) / (1 - 5 * δ0) < (n : ℝ) := lt_of_lt_of_le hNsize hNsizeR
    have h := (div_lt_iff₀ h1m5δ_pos).mp hlt
    linarith
  by_cases hsmall : permAtomProb w v x < (n : ℝ) ^ (-(5 : ℝ) / 2)
  · have hnonneg : 0 ≤ (n : ℝ) ^ (-(5 : ℝ) / 2) := Real.rpow_nonneg hn_pos.le _
    have hge : (n : ℝ) ^ (-(5 : ℝ) / 2) ≤
        (12 / Real.sqrt (2 * Real.pi) + ε) * (n : ℝ) ^ (-(5 : ℝ) / 2) := by
      have h := mul_le_mul_of_nonneg_right hbase_ge1 hnonneg
      simpa using h
    exact le_of_lt (lt_of_lt_of_le hsmall hge)
  · have hlarge : (n : ℝ) ^ (-(5 : ℝ) / 2) ≤ permAtomProb w v x := le_of_not_gt hsmall
    obtain ⟨g, L, Q, hg, hL1, hLupper, hQmem, hdense⟩ :=
      hrank n hNrank_n w v x hw hv hlarge
    obtain ⟨J, K, αW, αV, βW, βV, wInt, vInt, hαW_pos, hαV_pos, hJcard, hKcard,
      hJprop, hKprop⟩ :=
      lemma_C1_double_embedding h100_n δ0 hδ0_pos hδ0_lt w v hw hv g hg L hL1
        C1 hC1_pos hLupper Q hQmem hdense
    have hWinj : Set.InjOn wInt J := by
      intro j1 hj1 j2 hj2 heq
      have h1 : αW * (w j1 - βW) = αW * (w j2 - βW) := by
        have hR : (wInt j1 : ℝ) = (wInt j2 : ℝ) := by rw [heq]
        rw [(hJprop j1 hj1).1, (hJprop j2 hj2).1, hR]
      have h2 : w j1 - βW = w j2 - βW := mul_left_cancel₀ hαW_pos.ne' h1
      have h3 : w j1 = w j2 := by linarith
      exact hw h3
    have hV_inj : Set.InjOn vInt K := by
      intro l1 hl1 l2 hl2 heq
      have h1 : αV * (v l1 - βV) = αV * (v l2 - βV) := by
        have hR : (vInt l1 : ℝ) = (vInt l2 : ℝ) := by rw [heq]
        rw [(hKprop l1 hl1).1, (hKprop l2 hl2).1, hR]
      have h2 : v l1 - βV = v l2 - βV := mul_left_cancel₀ hαV_pos.ne' h1
      have h3 : v l1 = v l2 := by linarith
      exact hv h3
    have hWrange : ∀ j ∈ J, 0 ≤ wInt j ∧ (wInt j : ℝ) ≤ C2 * (n : ℝ) := by
      intro j hj
      obtain ⟨h0, hle⟩ := (hJprop j hj).2
      refine ⟨h0, ?_⟩
      calc (wInt j : ℝ) ≤ 5 * C1 * (n : ℝ) := hle
        _ ≤ C2 * (n : ℝ) := mul_le_mul_of_nonneg_right hC2_ge_5C1 (Nat.cast_nonneg n)
    have hVrange : ∀ l ∈ K, 0 ≤ vInt l ∧ (vInt l : ℝ) ≤ C2 * (n : ℝ) := by
      intro l hl
      obtain ⟨h0, hle⟩ := (hKprop l hl).2
      refine ⟨h0, ?_⟩
      calc (vInt l : ℝ) ≤ 5 * C1 * (n : ℝ) := hle
        _ ≤ C2 * (n : ℝ) := mul_le_mul_of_nonneg_right hC2_ge_5C1 (Nat.cast_nonneg n)
    obtain ⟨Jcl, wcl, PW, shiftW, hJcl_sub, hPW_pos, hJcl_card, hwrel, hwcl_range,
      hwcl_inj, hwcl_pnc_raw⟩ :=
      lemma_C2_prime_stripping h100_n δ0 hδ0_pos hδ0_lt C2 hC2_ge1 J hJcard wInt hWinj hWrange
    have hwcl_pnc : PrimeNonConcentrated Jcl wcl η0 := by
      simpa [η0, R0] using hwcl_pnc_raw
    obtain ⟨Kcl, vcl, PV, shiftV, hKcl_sub, hPV_pos, hKcl_card, hvrel, hvcl_range,
      hvcl_inj, hvcl_pnc_raw⟩ :=
      lemma_C2_prime_stripping h100_n δ0 hδ0_pos hδ0_lt C2 hC2_ge1 K hKcard vInt hV_inj hVrange
    have hvcl_pnc : PrimeNonConcentrated Kcl vcl η0 := by
      simpa [η0, R0] using hvcl_pnc_raw
    have hPW_posR : (0 : ℝ) < (PW : ℝ) := by exact_mod_cast hPW_pos
    have hPV_posR : (0 : ℝ) < (PV : ℝ) := by exact_mod_cast hPV_pos
    let αW' : ℝ := αW / (PW : ℝ)
    let βW' : ℝ := βW + (shiftW : ℝ) / αW
    let αV' : ℝ := αV / (PV : ℝ)
    let βV' : ℝ := βV + (shiftV : ℝ) / αV
    have hαW'_ne : αW' ≠ 0 := div_ne_zero hαW_pos.ne' hPW_posR.ne'
    have hαV'_ne : αV' ≠ 0 := div_ne_zero hαV_pos.ne' hPV_posR.ne'
    have hw_aff : ∀ j ∈ Jcl, αW' * (w j - βW') = (wcl j : ℝ) := by
      intro j hj
      have hrel := hwrel j hj
      have horig := (hJprop j (hJcl_sub hj)).1
      have hcast : (wInt j : ℝ) = (PW : ℝ) * (wcl j : ℝ) + (shiftW : ℝ) := by
        have h := congrArg (fun k : ℤ => (k : ℝ)) hrel
        push_cast at h
        exact h
      have hkey : αW * (w j - βW) = (PW : ℝ) * (wcl j : ℝ) + (shiftW : ℝ) := by
        rw [horig, hcast]
      have hdiv : (αW * (w j - βW) - (shiftW : ℝ)) / (PW : ℝ) = (wcl j : ℝ) := by
        rw [hkey]
        field_simp [hPW_posR.ne']
        ring
      calc αW' * (w j - βW')
          = (αW * (w j - βW) - (shiftW : ℝ)) / (PW : ℝ) := by
              dsimp [αW', βW']
              field_simp [hαW_pos.ne', hPW_posR.ne']
              ring
        _ = (wcl j : ℝ) := hdiv
    have hv_aff : ∀ l ∈ Kcl, αV' * (v l - βV') = (vcl l : ℝ) := by
      intro l hl
      have hrel := hvrel l hl
      have horig := (hKprop l (hKcl_sub hl)).1
      have hcast : (vInt l : ℝ) = (PV : ℝ) * (vcl l : ℝ) + (shiftV : ℝ) := by
        have h := congrArg (fun k : ℤ => (k : ℝ)) hrel
        push_cast at h
        exact h
      have hkey : αV * (v l - βV) = (PV : ℝ) * (vcl l : ℝ) + (shiftV : ℝ) := by
        rw [horig, hcast]
      have hdiv : (αV * (v l - βV) - (shiftV : ℝ)) / (PV : ℝ) = (vcl l : ℝ) := by
        rw [hkey]
        field_simp [hPV_posR.ne']
        ring
      calc αV' * (v l - βV')
          = (αV * (v l - βV) - (shiftV : ℝ)) / (PV : ℝ) := by
              dsimp [αV', βV']
              field_simp [hαV_pos.ne', hPV_posR.ne']
              ring
        _ = (vcl l : ℝ) := hdiv
    let M : ℝ := (12 / Real.sqrt (2 * Real.pi) + ε / 4) *
      ((1 - 5 * δ0) * (n : ℝ)) ^ (-(5 : ℝ) / 2)
    have hM_nonneg : 0 ≤ M := by
      apply mul_nonneg hbase_plus_pos.le
      exact Real.rpow_nonneg (mul_nonneg h1m5δ_pos.le hn_pos.le) _
    have hcore : ∀ (I I' : Finset (Fin n)),
        GoodCore δ0 η0 Jcl Kcl wcl vcl I I' →
        ∀ (x' : ℝ), coreIntAtomProb I I' wcl vcl x' ≤ M := by
      intro I I' hGC x'
      have hsizeI : (1 - 5 * δ0) * (n : ℝ) ≤ (I.card : ℝ) := hGC.2.2.2.1
      have hM0_le_real : (M0 : ℝ) ≤ (I.card : ℝ) := le_trans hsize_ge_M0 hsizeI
      have hM0_le : M0 ≤ I.card := by exact_mod_cast hM0_le_real
      have hx_pos : 0 < (1 - 5 * δ0) * (n : ℝ) :=
        mul_pos h1m5δ_pos hn_pos
      have hy_pos : 0 < (I.card : ℝ) := lt_of_lt_of_le hx_pos hsizeI
      have hpow_le : (I.card : ℝ) ^ (-(5 : ℝ) / 2) ≤
          ((1 - 5 * δ0) * (n : ℝ)) ^ (-(5 : ℝ) / 2) :=
        (Real.rpow_le_rpow_iff_of_neg hy_pos hx_pos (by norm_num : (-(5 : ℝ) / 2) < 0)).mpr hsizeI
      have hcmp : (12 / Real.sqrt (2 * Real.pi) + ε / 4) * (I.card : ℝ) ^ (-(5 : ℝ) / 2) ≤ M := by
        exact mul_le_mul_of_nonneg_left hpow_le hbase_plus_pos.le
      exact coreIntAtomProb_le_of_C4 δ0 η0 hδ0_lt C2 C3 (ε / 4) hC2_pos hC3 h2C2 hε4_pos
        M0 hC4 Jcl Kcl wcl vcl hwcl_range hvcl_range hwcl_inj hvcl_inj I I' hGC hM0_le x' M hcmp
    have hC3bound := lemma_C3_hypergeometric_conditioning h100_n δ0 hδ0_pos hδ0_lt
      C2 hC2_ge1 η0 hη0_pos hη0_lt Jcl Kcl hJcl_card hKcl_card w v wcl vcl
      αW' αV' βW' βV' hαW'_ne hαV'_ne hw_aff hv_aff hwcl_range hvcl_range
      hwcl_inj hvcl_inj hwcl_pnc hvcl_pnc M hM_nonneg hcore x
    have hE1_le : ((n : ℝ) + 1) *
        Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2) ≤
        (ε / 8) * (n : ℝ) ^ (-(5 : ℝ) / 2) := by
      have h := hNtail1 n hNtail1_n
      have hc1n : c1 * (n : ℝ) =
          δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ) / 2 := by dsimp [c1]; ring
      have h' : ((n : ℝ) + 1) * Real.exp (-(c1 * (n : ℝ))) ≤
          (ε / 8) * (n : ℝ) ^ (-(5 : ℝ) / 2) := by
        simpa using h
      have h'' : ((n : ℝ) + 1) *
          Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ) / 2)) ≤
          (ε / 8) * (n : ℝ) ^ (-(5 : ℝ) / 2) := by
        rwa [hc1n] at h'
      have harg : -(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2 =
          -(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ) / 2) := by ring
      rw [harg]
      exact h''
    have hE2_le : 2 * (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
        Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8) ≤
        (ε / 8) * (n : ℝ) ^ (-(5 : ℝ) / 2) := by
      have htail := hNtail2 n hNtail2_n
      have hpoly : 2 * (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ≤
          K2 * ((n : ℝ) + 1) ^ 3 := by
        have hCn : C2 * (n : ℝ) + 1 ≤ (C2 + 1) * (n : ℝ) := by
          have h := mul_le_mul_of_nonneg_left hn1R hC2_pos.le
          linarith
        have hCn_nn : 0 ≤ C2 * (n : ℝ) + 1 := by
          have h : 0 ≤ C2 * (n : ℝ) := mul_nonneg hC2_pos.le (le_of_lt hn_pos)
          linarith
        have h1 : (C2 * (n : ℝ) + 1) ^ 2 ≤ ((C2 + 1) * (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hCn_nn hCn 2
        have h2 : ((C2 + 1) * (n : ℝ)) ^ 2 ≤ ((C2 + 1) * ((n : ℝ) + 1)) ^ 2 := by
          have hbase_nn : 0 ≤ (C2 + 1) * ((n : ℝ) + 1) := by
            have : 0 ≤ (C2 + 1) := by linarith
            have : 0 ≤ (n : ℝ) + 1 := by linarith
            positivity
          apply pow_le_pow_left₀ (mul_nonneg (by linarith) hn_pos.le) ?_ 2
          exact mul_le_mul_of_nonneg_left (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
            (by linarith : 0 ≤ C2 + 1)
        have h3 : 2 * (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ≤
            2 * ((C2 + 1) * ((n : ℝ) + 1)) ^ 2 * ((n : ℝ) + 1) := by
          have hcoef := mul_le_mul_of_nonneg_left (le_trans h1 h2) (by norm_num : (0 : ℝ) ≤ 2)
          exact mul_le_mul_of_nonneg_right hcoef (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
        calc 2 * (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1)
            ≤ 2 * ((C2 + 1) * ((n : ℝ) + 1)) ^ 2 * ((n : ℝ) + 1) := h3
          _ = K2 * ((n : ℝ) + 1) ^ 3 := by dsimp [K2]; ring
      have hexp_nonneg : 0 ≤ Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8) :=
        le_of_lt (Real.exp_pos _)
      have h1 : 2 * (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
            Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8) ≤
          K2 * ((n : ℝ) + 1) ^ 3 *
            Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8) :=
        mul_le_mul_of_nonneg_right hpoly hexp_nonneg
      have hexp_arg : -(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8 = -(c2 * (n : ℝ)) := by
        dsimp [c2]; ring
      have h2 : K2 * ((n : ℝ) + 1) ^ 3 *
            Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8) =
          K2 * ((n : ℝ) + 1) ^ 3 * Real.exp (-(c2 * (n : ℝ))) := by
        rw [hexp_arg]
      calc 2 * (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
            Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8)
          ≤ K2 * ((n : ℝ) + 1) ^ 3 *
              Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8) := h1
        _ = K2 * ((n : ℝ) + 1) ^ 3 * Real.exp (-(c2 * (n : ℝ))) := h2
        _ ≤ (ε / 8) * (n : ℝ) ^ (-(5 : ℝ) / 2) := htail
    have hM_le : M ≤ (12 / Real.sqrt (2 * Real.pi) + 3 * ε / 4) *
        (n : ℝ) ^ (-(5 : ℝ) / 2) := by
      have hsplit : ((1 - 5 * δ0) * (n : ℝ)) ^ (-(5 : ℝ) / 2) =
          (1 - 5 * δ0) ^ (-(5 : ℝ) / 2) * (n : ℝ) ^ (-(5 : ℝ) / 2) := by
        rw [Real.mul_rpow h1m5δ_pos.le hn_pos.le]
      have hpow_nonneg : 0 ≤ (n : ℝ) ^ (-(5 : ℝ) / 2) :=
        Real.rpow_nonneg hn_pos.le _
      calc M = (12 / Real.sqrt (2 * Real.pi) + ε / 4) *
            ((1 - 5 * δ0) ^ (-(5 : ℝ) / 2) * (n : ℝ) ^ (-(5 : ℝ) / 2)) := by
            dsimp [M]
            rw [hsplit]
        _ = ((12 / Real.sqrt (2 * Real.pi) + ε / 4) *
              (1 - 5 * δ0) ^ (-(5 : ℝ) / 2)) * (n : ℝ) ^ (-(5 : ℝ) / 2) := by ring
        _ ≤ (12 / Real.sqrt (2 * Real.pi) + 3 * ε / 4) *
              (n : ℝ) ^ (-(5 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hδ0_bound hpow_nonneg
    have hsum_eq : (ε / 8) * (n : ℝ) ^ (-(5 : ℝ) / 2) +
        (ε / 8) * (n : ℝ) ^ (-(5 : ℝ) / 2) +
        (12 / Real.sqrt (2 * Real.pi) + 3 * ε / 4) * (n : ℝ) ^ (-(5 : ℝ) / 2) =
        (12 / Real.sqrt (2 * Real.pi) + ε) * (n : ℝ) ^ (-(5 : ℝ) / 2) := by ring
    calc permAtomProb w v x
        ≤ ((n : ℝ) + 1) *
              Real.exp (-(δ0 ^ 2 * (1 - 2 * δ0) ^ 2 * (n : ℝ)) / 2) +
            2 * (C2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
              Real.exp (-(η0 * (1 - 5 * δ0) * (n : ℝ)) / 8) + M := hC3bound
      _ ≤ (ε / 8) * (n : ℝ) ^ (-(5 : ℝ) / 2) +
            (ε / 8) * (n : ℝ) ^ (-(5 : ℝ) / 2) +
            (12 / Real.sqrt (2 * Real.pi) + 3 * ε / 4) *
              (n : ℝ) ^ (-(5 : ℝ) / 2) := by
            linarith [hE1_le, hE2_le, hM_le]
      _ = (12 / Real.sqrt (2 * Real.pi) + ε) * (n : ℝ) ^ (-(5 : ℝ) / 2) := hsum_eq

/-! ## Lower bound -/

private lemma id_prime_nonconc {n : ℕ} (hn : 3 ≤ n) (p : ℕ) (hp : Nat.Prime p) (r : ℤ) :
    ((Finset.univ.filter fun i : Fin n => (i.1 : ℤ) % (p : ℤ) = r).card : ℝ) ≤
      (1 - (1 / 3 : ℝ)) * (n : ℝ) := by
  classical
  let S : Finset (Fin n) :=
    (Finset.univ.filter fun i : Fin n => (i.1 : ℤ) % (p : ℤ) = r)
  change (S.card : ℝ) ≤ (1 - (1 / 3 : ℝ)) * (n : ℝ)
  let f : Fin n → ℕ := fun i => i.1 / 2
  have hinj : Set.InjOn f S := by
    intro i hi j hj hf
    by_contra hne
    have hri : (i.1 : ℤ) % (p : ℤ) = r := (Finset.mem_filter.mp hi).2
    have hrj : (j.1 : ℤ) % (p : ℤ) = r := (Finset.mem_filter.mp hj).2
    have hmod : (i.1 : ℤ) % (p : ℤ) = (j.1 : ℤ) % (p : ℤ) := hri.trans hrj.symm
    have hdvd : (p : ℤ) ∣ ((i.1 : ℤ) - (j.1 : ℤ)) := by
      have hzero : ((i.1 : ℤ) - (j.1 : ℤ)) % (p : ℤ) = 0 :=
        (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hmod
      exact Int.dvd_iff_emod_eq_zero.mpr hzero
    have hne0 : ((i.1 : ℤ) - (j.1 : ℤ)) ≠ 0 := by
      intro hz
      apply hne
      apply Fin.ext
      have hsub : (i.1 : ℤ) = (j.1 : ℤ) := sub_eq_zero.mp hz
      exact_mod_cast hsub
    have hle_nat : p ≤ Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) := by
      have h := Int.natAbs_le_of_dvd_ne_zero hdvd hne0
      simpa using h
    have hp2 : 2 ≤ p := hp.two_le
    have hdist : j.1 ≥ i.1 + 2 ∨ i.1 ≥ j.1 + 2 := by
      rcases le_total i.1 j.1 with hij | hij
      · left
        have hnat : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) = j.1 - i.1 :=
          Int.natAbs_natCast_sub_natCast_of_le (by exact_mod_cast hij)
        have h1 : p ≤ j.1 - i.1 := by rwa [hnat] at hle_nat
        omega
      · right
        have hnat : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) = i.1 - j.1 :=
          Int.natAbs_natCast_sub_natCast_of_ge (by exact_mod_cast hij)
        have h1 : p ≤ i.1 - j.1 := by rwa [hnat] at hle_nat
        omega
    rcases hdist with hd | hd
    · have hstep : (i.1 + 2) / 2 ≤ j.1 / 2 := Nat.div_le_div_right (by omega)
      have heq : (i.1 + 2) / 2 = i.1 / 2 + 1 := by
        have h : i.1 + 2 = i.1 + 2 * 1 := by omega
        rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      have hlt : i.1 / 2 + 1 ≤ j.1 / 2 := by linarith
      dsimp [f] at hf
      omega
    · have hstep : (j.1 + 2) / 2 ≤ i.1 / 2 := Nat.div_le_div_right (by omega)
      have heq : (j.1 + 2) / 2 = j.1 / 2 + 1 := by
        have h : j.1 + 2 = j.1 + 2 * 1 := by omega
        rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      have hlt : j.1 / 2 + 1 ≤ i.1 / 2 := by linarith
      dsimp [f] at hf
      omega
  let T : Finset ℕ := S.image f
  have hTcard : T.card = S.card := Finset.card_image_of_injOn hinj
  have hsub : T ⊆ Finset.range ((n + 1) / 2) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hiS, rfl⟩
    rw [Finset.mem_range]
    have hi_lt : i.1 < n := i.2
    dsimp [f]
    omega
  have hcard_le_nat : S.card ≤ (n + 1) / 2 := by
    calc S.card = T.card := hTcard.symm
      _ ≤ (Finset.range ((n + 1) / 2)).card := Finset.card_le_card hsub
      _ = (n + 1) / 2 := Finset.card_range _
  have hcardR : (S.card : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hcard_le_nat
  have hbound_nat : 3 * ((n + 1) / 2) ≤ 2 * n := by omega
  have hboundR : (((n + 1) / 2 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ) := by
    have hcast : ((3 * ((n + 1) / 2) : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
      exact_mod_cast hbound_nat
    push_cast at hcast
    linarith
  have hgoal : (1 - (1 / 3 : ℝ)) * (n : ℝ) = (2 / 3 : ℝ) * (n : ℝ) := by ring
  rw [hgoal]
  exact le_trans hcardR hboundR

/-- Lower bound half of Hunter–Pohoata–Zhu Conjecture 3. -/
theorem theorem_targetC_lower :
    ∀ (ε : ℝ), 0 < ε →
      ∃ N0 : ℕ, ∀ (n : ℕ), N0 ≤ n →
        ∃ (w v : Fin n → ℝ) (x : ℝ),
          Function.Injective w ∧ Function.Injective v ∧
          (12 / Real.sqrt (2 * Real.pi) - ε) * (n : ℝ) ^ (-(5 : ℝ) / 2) ≤ permAtomProb w v x := by
  intro ε hε
  have hKroos_pos : 0 < 5 / roosConst := div_pos (by norm_num) roosConst_pos
  obtain ⟨M1, hM1⟩ := lemma_C4_minor_arc_gen (1 : ℝ) (1 / 3 : ℝ) (5 / roosConst)
    le_rfl (by norm_num) (by norm_num) hKroos_pos
  obtain ⟨M2, hM2ge, hM2⟩ := lemma_C4_lower_bound_from_minor ε hε
  refine ⟨max M1 M2, ?_⟩
  intro n hn
  have hM1n : M1 ≤ n := le_trans (le_max_left _ _) hn
  have hM2n : M2 ≤ n := le_trans (le_max_right _ _) hn
  have hn100 : 100 ≤ n := le_trans hM2ge hM2n
  have hn3 : 3 ≤ n := by omega
  let aid : Fin n → ℤ := fun i => (i.1 : ℤ)
  have haid_inj : Function.Injective aid := by
    intro i j h
    apply Fin.ext
    have h' : (i.1 : ℤ) = (j.1 : ℤ) := by simpa [aid] using h
    exact_mod_cast h'
  have haid_range : ∀ i : Fin n, 0 ≤ aid i ∧ (aid i : ℝ) ≤ (1 : ℝ) * (n : ℝ) := by
    intro i
    constructor
    · change (0 : ℤ) ≤ (i.1 : ℤ)
      exact_mod_cast Nat.zero_le i.1
    · have hcast : (aid i : ℝ) = (i.1 : ℝ) := by simp [aid]
      have hlt : (i.1 : ℝ) < (n : ℝ) := by exact_mod_cast i.2
      rw [hcast]
      linarith
  have hminor : ∀ θ : ℝ, 1 / (4 * (1 : ℝ) ^ 2 * (n : ℝ) ^ 2) < |θ| → |θ| ≤ 1 / 2 →
      (5 / roosConst) * Real.log (n : ℝ) < roosEnergy aid aid θ := by
    intro θ hlo hhi
    have h := hM1 n hM1n aid aid haid_inj haid_inj haid_range haid_range
      (fun p hp r => id_prime_nonconc hn3 p hp r)
      (fun p hp r => id_prime_nonconc hn3 p hp r) θ (le_of_lt hlo) hhi
    simpa [roosEnergy, roosPhi, circleDist] using h
  obtain ⟨x0, hx0⟩ := hM2 n hM2n hminor
  refine ⟨fun i : Fin n => ((i.1 : ℤ) : ℝ), fun i : Fin n => ((i.1 : ℤ) : ℝ), (x0 : ℝ), ?_, ?_, ?_⟩
  · intro i j h
    apply Fin.ext
    have h' : (i.1 : ℤ) = (j.1 : ℤ) := by
      exact Int.cast_injective h
    exact_mod_cast h'
  · intro i j h
    apply Fin.ext
    have h' : (i.1 : ℤ) = (j.1 : ℤ) := by
      exact Int.cast_injective h
    exact_mod_cast h'
  · have hfin : permAtomProb (fun i : Fin n => ((i.1 : ℤ) : ℝ))
        (fun i : Fin n => ((i.1 : ℤ) : ℝ)) (x0 : ℝ) = permIntAtomProb aid aid x0 := by
      have h := permIntAtomProb_eq_permAtomProb aid aid x0
      simpa [aid] using h.symm
    rw [hfin]
    exact hx0

/-! ## Main theorem -/

theorem theorem_targetC_conjecture3 :
    Filter.Tendsto qNorm Filter.atTop (nhds (12 / Real.sqrt (2 * Real.pi))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨Nu, hNu⟩ := theorem_targetC_upper (ε / 2) hε2
  obtain ⟨Nl, hNl⟩ := theorem_targetC_lower (ε / 2) hε2
  let N0 : ℕ := max (max Nu Nl) 1
  refine ⟨N0, ?_⟩
  intro n hn
  have hNu_n : Nu ≤ n := by
    have h1 : Nu ≤ max Nu Nl := le_max_left _ _
    have h2 : max Nu Nl ≤ max (max Nu Nl) 1 := le_max_left _ _
    exact le_trans (le_trans h1 h2) hn
  have hNl_n : Nl ≤ n := by
    have h1 : Nl ≤ max Nu Nl := le_max_right _ _
    have h2 : max Nu Nl ≤ max (max Nu Nl) 1 := le_max_left _ _
    exact le_trans (le_trans h1 h2) hn
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℕ) ≤ max (max Nu Nl) 1 := le_max_right _ _
    exact le_trans h1 hn
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow_pos : 0 < (n : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hpow_mul : (n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-(5 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hn_pos]
    have hsum : (5 : ℝ) / 2 + -(5 : ℝ) / 2 = 0 := by norm_num
    rw [hsum, Real.rpow_zero]
  let S : Set ℝ := { p : ℝ | ∃ (w v : Fin n → ℝ) (x : ℝ),
      Function.Injective w ∧ Function.Injective v ∧ p = permAtomProb w v x }
  have hne : S.Nonempty := by
    obtain ⟨w, v, x, hw, hv, hle⟩ := hNl n hNl_n
    exact ⟨permAtomProb w v x, w, v, x, hw, hv, rfl⟩
  let U : ℝ := (12 / Real.sqrt (2 * Real.pi) + ε / 2) * (n : ℝ) ^ (-(5 : ℝ) / 2)
  have hbdd : BddAbove S := by
    refine ⟨U, ?_⟩
    rintro p ⟨w, v, x, hw, hv, rfl⟩
    exact hNu n hNu_n w v x hw hv
  have hsup_le : sSup S ≤ U := csSup_le hne (fun p hp => by
    rcases hp with ⟨w, v, x, hw, hv, rfl⟩
    exact hNu n hNu_n w v x hw hv)
  have hsup_ge : (12 / Real.sqrt (2 * Real.pi) - ε / 2) * (n : ℝ) ^ (-(5 : ℝ) / 2) ≤ sSup S := by
    obtain ⟨w, v, x, hw, hv, hle⟩ := hNl n hNl_n
    have hmem : permAtomProb w v x ∈ S := ⟨w, v, x, hw, hv, rfl⟩
    exact le_trans hle (le_csSup hbdd hmem)
  have hq_le : qNorm n ≤ 12 / Real.sqrt (2 * Real.pi) + ε / 2 := by
    unfold qNorm
    have hmul := mul_le_mul_of_nonneg_left hsup_le hpow_pos.le
    have hsimp : (n : ℝ) ^ ((5 : ℝ) / 2) * U =
        12 / Real.sqrt (2 * Real.pi) + ε / 2 := by
      dsimp [U]
      calc (n : ℝ) ^ ((5 : ℝ) / 2) *
            ((12 / Real.sqrt (2 * Real.pi) + ε / 2) * (n : ℝ) ^ (-(5 : ℝ) / 2))
          = (12 / Real.sqrt (2 * Real.pi) + ε / 2) *
              ((n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-(5 : ℝ) / 2)) := by ring
        _ = 12 / Real.sqrt (2 * Real.pi) + ε / 2 := by rw [hpow_mul, mul_one]
    rwa [hsimp] at hmul
  have hq_ge : 12 / Real.sqrt (2 * Real.pi) - ε / 2 ≤ qNorm n := by
    unfold qNorm
    have hmul := mul_le_mul_of_nonneg_left hsup_ge hpow_pos.le
    have hsimp : (n : ℝ) ^ ((5 : ℝ) / 2) *
        ((12 / Real.sqrt (2 * Real.pi) - ε / 2) * (n : ℝ) ^ (-(5 : ℝ) / 2)) =
        12 / Real.sqrt (2 * Real.pi) - ε / 2 := by
      calc (n : ℝ) ^ ((5 : ℝ) / 2) *
            ((12 / Real.sqrt (2 * Real.pi) - ε / 2) * (n : ℝ) ^ (-(5 : ℝ) / 2))
          = (12 / Real.sqrt (2 * Real.pi) - ε / 2) *
              ((n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-(5 : ℝ) / 2)) := by ring
        _ = 12 / Real.sqrt (2 * Real.pi) - ε / 2 := by rw [hpow_mul, mul_one]
    rwa [hsimp] at hmul
  rw [Real.dist_eq]
  have habs : |qNorm n - 12 / Real.sqrt (2 * Real.pi)| ≤ ε / 2 := by
    apply abs_le.mpr
    constructor <;> linarith
  linarith

#print axioms theorem_targetC_upper
#print axioms theorem_targetC_lower
#print axioms theorem_targetC_conjecture3

end

end PermAnticoncentration
