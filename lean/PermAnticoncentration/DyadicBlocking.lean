module

public import PermAnticoncentration.Defs
public import PermAnticoncentration.HypergeometricChernoff
public import PermAnticoncentration.Target1_Renyi_ConjW

@[expose] public section

open scoped BigOperators
open scoped Classical

namespace PermAnticoncentration

noncomputable section

set_option maxHeartbeats 8000000

lemma permSum_comm {n : ℕ} (w v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    permSum w v π = permSum v w π.symm := by
  classical
  unfold permSum
  have h := Equiv.sum_comp π.symm (fun j : Fin n => v (π j) * w j)
  simp only [Equiv.apply_symm_apply] at h
  calc ∑ i, w i * v (π i) = ∑ i, v (π i) * w i := by
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = ∑ i, v i * w (π.symm i) := h.symm

/-- Symmetry of `permAtomProb` under interchanging the two sequences. -/

lemma permAtomProb_comm {n : ℕ} (w v : Fin n → ℝ) (x : ℝ) :
    permAtomProb w v x = permAtomProb v w x := by
  classical
  unfold permAtomProb
  have hcard :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => permSum w v π = x).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => permSum v w σ = x).card := by
    apply Finset.card_bij (fun π _ => π.symm)
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rw [← permSum_comm w v π]
      exact hπ
    · intro π₁ _ π₂ _ h
      simpa using congrArg Equiv.symm h
    · intro σ hσ
      refine ⟨σ.symm, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [permSum_comm]
      simpa using hσ
  rw [hcard]

lemma permAtomProb_nonneg {n : ℕ} (w v : Fin n → ℝ) (x : ℝ) :
    0 ≤ permAtomProb w v x := by
  unfold permAtomProb
  positivity

lemma permAtomProb_le_one {n : ℕ} (w v : Fin n → ℝ) (x : ℝ) :
    permAtomProb w v x ≤ 1 := by
  classical
  unfold permAtomProb
  have hcard : ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      permSum w v π = x).card : ℝ) ≤ (Nat.factorial n : ℝ) := by
    have h1 : ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        permSum w v π = x).card : ℝ) ≤
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      exact_mod_cast Finset.card_le_univ _
    rwa [Fintype.card_perm, Fintype.card_fin] at h1
  have hpos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  rw [div_le_one hpos]
  exact hcard

/-! ## Elementary bounds for `multisetM` -/

lemma list_sum_get {α : Type*} [AddCommMonoid α] (l : List α) :
    (∑ i : Fin l.length, l.get i) = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      change (∑ i : Fin (t.length + 1), (a :: t).get i) = (a :: t).sum
      rw [Fin.sum_univ_succ (f := fun i : Fin (t.length + 1) => (a :: t).get i)]
      have hget : (∑ i : Fin t.length, (a :: t).get i.succ) =
          ∑ i : Fin t.length, t.get i := by
        apply Finset.sum_congr rfl
        intro i _
        simp [Fin.succ]
      rw [hget, ih]
      simp [List.sum_cons]

lemma sortedMult_length_eq_card_image {n : ℕ} (w : Fin n → ℝ) :
    (sortedMult w).length = (Finset.univ.image w).card := by
  classical
  unfold sortedMult
  rw [Multiset.length_sort]
  unfold multProfile
  rw [Multiset.card_map]
  rfl

lemma sortedMult_sum_eq_card {n : ℕ} (w : Fin n → ℝ) :
    (∑ i : Fin (sortedMult w).length, (sortedMult w).get i) = n := by
  classical
  have hcoe : (↑(sortedMult w) : Multiset ℕ) = multProfile w :=
    Multiset.sort_eq (multProfile w) (fun a c : ℕ => a ≥ c)
  have h1 : (∑ i : Fin (sortedMult w).length, (sortedMult w).get i) =
      (↑(sortedMult w) : Multiset ℕ).sum := by
    rw [Multiset.sum_coe]
    exact list_sum_get (sortedMult w)
  rw [h1, hcoe]
  have h2 : (multProfile w).sum = ∑ v ∈ Finset.univ.image w, multOf w v := by
    unfold multProfile
    exact (Finset.sum_eq_multiset_sum (Finset.univ.image w) (fun v => multOf w v)).symm
  rw [h2]
  have h3 : (Finset.univ : Finset (Fin n)).card =
      ∑ v ∈ Finset.univ.image w, multOf w v := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ.image w)
      (f := w) (fun a _ => Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    rw [Finset.card_univ, Fintype.card_fin] at h
    simpa [multOf] using h
  simpa using h3.symm

lemma sortedMult_get_mem_multProfile {n : ℕ} (w : Fin n → ℝ)
    (i : Fin (sortedMult w).length) :
    (sortedMult w).get i ∈ multProfile w := by
  rw [← Multiset.mem_sort (fun a c : ℕ => a ≥ c)]
  exact List.get_mem _ _

lemma sortedMult_get_le_maxMult {n : ℕ} (w : Fin n → ℝ)
    (i : Fin (sortedMult w).length) :
    (sortedMult w).get i ≤ maxMult w := by
  classical
  have hmem := sortedMult_get_mem_multProfile w i
  rcases Multiset.mem_map.mp hmem with ⟨v, _, hv⟩
  rw [← hv]
  exact fiber_card_le_maxMult w v

lemma sum_range_succ_eq_Icc (m : ℕ) (f : ℕ → ℝ) :
    (∑ t ∈ Finset.range m, f (t + 1)) = ∑ t ∈ Finset.Icc 1 m, f t := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert]
      · ring
      · simp only [Finset.mem_Icc]
        omega

lemma sum_range_sq_zero (L : ℕ) :
    (∑ i ∈ Finset.range L, (i : ℝ) ^ 2) =
      (L : ℝ) * ((L : ℝ) - 1) * (2 * (L : ℝ) - 1) / 6 := by
  induction L with
  | zero => norm_num
  | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private lemma sum_fin_indicator_sq_zero {N L : ℕ} (hL : L ≤ N) :
    (∑ i : Fin N, if i.val < L then (i.val : ℝ) ^ 2 else 0) =
      (L : ℝ) * ((L : ℝ) - 1) * (2 * (L : ℝ) - 1) / 6 := by
  classical
  have hfilt : (∑ i : Fin N, if i.val < L then (i.val : ℝ) ^ 2 else 0) =
      ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => i.val < L),
        (i.val : ℝ) ^ 2 := by
    rw [Finset.sum_filter]
  rw [hfilt]
  let emb : Fin L → Fin N := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hL⟩
  have hbij : (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => i.val < L),
        (i.val : ℝ) ^ 2) = ∑ j : Fin L, (j.val : ℝ) ^ 2 := by
    symm
    apply Finset.sum_bij (fun j _ => emb j)
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact j.isLt
    · intro j₁ _ j₂ _ h
      have hv : (emb j₁).val = (emb j₂).val := congrArg Fin.val h
      exact Fin.ext (by simpa [emb] using hv)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.val, hi⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext rfl
    · intro j _
      rfl
  rw [hbij]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ) ^ 2) L]
  exact sum_range_sq_zero L

/-- Exact layer decomposition of `multisetM`. -/

lemma multisetM_eq_sum_layerSize {n : ℕ} (w : Fin n → ℝ) :
    multisetM w =
      ∑ t ∈ Finset.Icc 1 (maxMult w),
        ((layerSize w t : ℝ) * ((layerSize w t : ℝ) - 1) *
          (2 * (layerSize w t : ℝ) - 1) / 6) := by
  classical
  let μ : Fin (sortedMult w).length → ℕ := fun i => (sortedMult w).get i
  have hstep1 : multisetM w =
      ∑ i : Fin (sortedMult w).length, ((i.val : ℝ) ^ 2) * (μ i : ℝ) := rfl
  have hstep2 : ∀ i : Fin (sortedMult w).length,
      (μ i : ℝ) = ∑ t ∈ Finset.Icc 1 (maxMult w),
        (if t ≤ μ i then (1 : ℝ) else 0) := by
    intro i
    have hle : μ i ≤ maxMult w := sortedMult_get_le_maxMult w i
    rw [← sum_range_succ_eq_Icc (maxMult w) (fun t => if t ≤ μ i then (1 : ℝ) else 0)]
    exact nat_cast_eq_sum_range_ite (m := μ i) (k := maxMult w) hle
  have hstep3 : multisetM w =
      ∑ t ∈ Finset.Icc 1 (maxMult w),
        ∑ i : Fin (sortedMult w).length,
          ((i.val : ℝ) ^ 2) * (if t ≤ μ i then (1 : ℝ) else 0) := by
    rw [hstep1]
    calc
      (∑ i : Fin (sortedMult w).length, ((i.val : ℝ) ^ 2) * (μ i : ℝ))
          = ∑ i : Fin (sortedMult w).length, ((i.val : ℝ) ^ 2) *
              (∑ t ∈ Finset.Icc 1 (maxMult w),
                (if t ≤ μ i then (1 : ℝ) else 0)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hstep2 i]
      _ = ∑ i : Fin (sortedMult w).length, ∑ t ∈ Finset.Icc 1 (maxMult w),
              ((i.val : ℝ) ^ 2) * (if t ≤ μ i then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
      _ = ∑ t ∈ Finset.Icc 1 (maxMult w), ∑ i : Fin (sortedMult w).length,
              ((i.val : ℝ) ^ 2) * (if t ≤ μ i then (1 : ℝ) else 0) :=
            Finset.sum_comm
  rw [hstep3]
  apply Finset.sum_congr rfl
  intro t ht
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hL : layerSize w t ≤ (sortedMult w).length := layerSize_le_length w t
  have hcond : ∀ i : Fin (sortedMult w).length,
      (t ≤ μ i) ↔ i.val < layerSize w t := fun i => layerSize_eq_iff w ht1 i
  have hsum : (∑ i : Fin (sortedMult w).length,
        ((i.val : ℝ) ^ 2) * (if t ≤ μ i then (1 : ℝ) else 0)) =
      ∑ i : Fin (sortedMult w).length,
        (if i.val < layerSize w t then (i.val : ℝ) ^ 2 else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : t ≤ μ i
    · have hlt : i.val < layerSize w t := (hcond i).mp h
      rw [if_pos h, if_pos hlt, mul_one]
    · have hlt : ¬ i.val < layerSize w t := fun hh => h ((hcond i).mpr hh)
      rw [if_neg h, if_neg hlt, mul_zero]
  rw [hsum]
  exact sum_fin_indicator_sq_zero hL

lemma multisetM_le_cube {n : ℕ} (w : Fin n → ℝ) :
    multisetM w ≤ (n : ℝ) ^ 3 := by
  classical
  let s := (sortedMult w).length
  have hsum : (∑ i : Fin s, ((sortedMult w).get i : ℝ)) = (n : ℝ) := by
    exact_mod_cast sortedMult_sum_eq_card w
  have hlen : s ≤ n := by
    have h1 : s = (Finset.univ.image w).card := sortedMult_length_eq_card_image w
    calc s = (Finset.univ.image w).card := h1
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  have hle_n : ∀ i : Fin s, ((i.val : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    intro i
    have hi : i.val ≤ n := le_trans (le_of_lt i.isLt) hlen
    have hir : ((i.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hir 2
  calc multisetM w = ∑ i : Fin s, ((i.val : ℝ) ^ 2) * ((sortedMult w).get i : ℝ) := rfl
    _ ≤ ∑ i : Fin s, ((n : ℝ) ^ 2) * ((sortedMult w).get i : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_right (hle_n i) (Nat.cast_nonneg _)
    _ = (n : ℝ) ^ 2 * ∑ i : Fin s, ((sortedMult w).get i : ℝ) := by
          rw [Finset.mul_sum]
    _ = (n : ℝ) ^ 2 * (n : ℝ) := by rw [hsum]
    _ = (n : ℝ) ^ 3 := by ring

/-- The total multiplicity equals `n`. -/

lemma maxMult_lt_of_multisetM_pos {n : ℕ} (w : Fin n → ℝ)
    (hM : 0 < multisetM w) : maxMult w < n := by
  classical
  rw [multisetM_eq_sum_multiplicities] at hM
  have hnonneg : ∀ i : Fin (sortedMult w).length,
      0 ≤ ((i.val : ℕ) : ℝ) ^ 2 * (((sortedMult w).get i : ℕ) : ℝ) := by
    intro i
    exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hex : ∃ i : Fin (sortedMult w).length,
      0 < ((i.val : ℕ) : ℝ) ^ 2 * (((sortedMult w).get i : ℕ) : ℝ) := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have hzero : (∑ i : Fin (sortedMult w).length,
        ((i.val : ℕ) : ℝ) ^ 2 * (((sortedMult w).get i : ℕ) : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact le_antisymm (h i) (hnonneg i)
    linarith
  obtain ⟨i, hi⟩ := hex
  have hi_pos : 1 ≤ i.val := by
    by_contra h
    have hzero : i.val = 0 := by omega
    simp [hzero] at hi
  have hlen : 2 ≤ (sortedMult w).length := by
    have : i.val < (sortedMult w).length := i.isLt
    omega
  have hcard : 2 ≤ (Finset.univ.image w).card := by
    rwa [← sortedMult_length_eq_card_image w]
  have hn1 : 1 ≤ n := by
    calc 1 ≤ (Finset.univ.image w).card := le_trans (by norm_num) hcard
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  obtain ⟨v0, hv0⟩ := exists_fiber_card_eq_maxMult hn1 w
  have hmaxpos : 1 ≤ maxMult w := maxMult_pos hn1 w
  have hv0mem : v0 ∈ Finset.univ.image w := by
    have hpos : 0 < multOf w v0 := by
      show 0 < (Finset.univ.filter fun j : Fin n => w j = v0).card
      rw [hv0]
      exact hmaxpos
    refine Finset.mem_image.mpr ⟨fiberEmb w v0 ⟨0, hpos⟩, Finset.mem_univ _, ?_⟩
    · exact fiberEmb_mem w v0 _
  have hgt : 1 < (Finset.univ.image w).card := by omega
  have hv1ex : ∃ v1 ∈ Finset.univ.image w, v1 ≠ v0 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    by_cases ha0 : a = v0
    · exact ⟨b, hb, fun h => hab (ha0.trans h.symm)⟩
    · exact ⟨a, ha, ha0⟩
  obtain ⟨v1, hv1mem, hv1ne⟩ := hv1ex
  have hmult1 : 1 ≤ multOf w v1 := by
    rcases Finset.mem_image.mp hv1mem with ⟨j, _, hj⟩
    unfold multOf
    have hpos : 0 < (Finset.univ.filter fun j' : Fin n => w j' = v1).card := by
      apply Finset.card_pos.mpr
      exact ⟨j, by simp [hj]⟩
    omega
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => w j = v0)
      (Finset.univ.filter fun j : Fin n => w j = v1) := by
    rw [Finset.disjoint_left]
    intro j hj0 hj1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj0 hj1
    exact hv1ne (hj1.symm.trans hj0)
  have hsub : (Finset.univ.filter fun j : Fin n => w j = v0) ∪
      (Finset.univ.filter fun j : Fin n => w j = v1) ⊆ Finset.univ := by
    intro x _; exact Finset.mem_univ x
  have hle : multOf w v0 + multOf w v1 ≤ n := by
    have hcardle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hcardle
    simpa [multOf] using hcardle
  have : maxMult w + 1 ≤ n := by
    have hv0' : multOf w v0 = maxMult w := hv0
    omega
  omega

lemma sub_maxMult_le_multisetM {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) :
    (n : ℝ) - (maxMult w : ℝ) ≤ multisetM w := by
  classical
  rw [multisetM_eq_sum_layerSize]
  have hmaxpos : 1 ≤ maxMult w := maxMult_pos hn w
  have hlayer_ge : ∀ t ∈ Finset.Icc 1 (maxMult w), 1 ≤ layerSize w t := by
    intro t ht
    have htmem := Finset.mem_Icc.mp ht
    let r : Fin (maxMult w) := ⟨t - 1, by omega⟩
    have h := layerSize_pos hn w r
    simpa [r, Nat.sub_add_cancel htmem.1] using h
  have hsumℓ : (∑ t ∈ Finset.Icc 1 (maxMult w), (layerSize w t : ℝ)) = (n : ℝ) := by
    let μ : Fin (sortedMult w).length → ℕ := fun i => (sortedMult w).get i
    have h1 : ∀ t ∈ Finset.Icc 1 (maxMult w),
        (layerSize w t : ℝ) = ∑ i : Fin (sortedMult w).length,
          (if t ≤ μ i then (1 : ℝ) else 0) := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hcard : layerSize w t =
          ((Finset.univ : Finset (Fin (sortedMult w).length)).filter
            fun i => t ≤ μ i).card := by
        unfold layerSize
        rw [if_neg (by omega)]
      rw [hcard, Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : t ≤ μ i <;> simp [h]
    calc
      (∑ t ∈ Finset.Icc 1 (maxMult w), (layerSize w t : ℝ))
          = ∑ t ∈ Finset.Icc 1 (maxMult w), ∑ i : Fin (sortedMult w).length,
              (if t ≤ μ i then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl h1
      _ = ∑ i : Fin (sortedMult w).length, ∑ t ∈ Finset.Icc 1 (maxMult w),
              (if t ≤ μ i then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ i : Fin (sortedMult w).length, (μ i : ℝ) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [← sum_range_succ_eq_Icc (maxMult w)
              (fun t => if t ≤ μ i then (1 : ℝ) else 0)]
            exact (nat_cast_eq_sum_range_ite (m := μ i) (k := maxMult w)
              (sortedMult_get_le_maxMult w i)).symm
      _ = (n : ℝ) := by exact_mod_cast sortedMult_sum_eq_card w
  have hterm : ∀ t ∈ Finset.Icc 1 (maxMult w),
      (layerSize w t : ℝ) - 1 ≤
        ((layerSize w t : ℝ) * ((layerSize w t : ℝ) - 1) *
          (2 * (layerSize w t : ℝ) - 1) / 6) := by
    intro t ht
    set L : ℝ := (layerSize w t : ℝ)
    have hL1 : 1 ≤ L := by
      change (1 : ℝ) ≤ (layerSize w t : ℝ)
      exact_mod_cast hlayer_ge t ht
    have hL0 : 0 ≤ L - 1 := by linarith
    by_cases hLone : layerSize w t = 1
    · have hL : L = 1 := by simp [L, hLone]
      rw [hL]; norm_num
    · have hLge2 : 2 ≤ layerSize w t := by
        have := hlayer_ge t ht
        omega
      have hL2 : (2 : ℝ) ≤ L := by
        change (2 : ℝ) ≤ (layerSize w t : ℝ)
        exact_mod_cast hLge2
      have hfac : (6 : ℝ) ≤ L * (2 * L - 1) := by
        have hnn : 0 ≤ (L - 2) * (2 * L + 3) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      have hmul : (6 : ℝ) * (L - 1) ≤ L * (2 * L - 1) * (L - 1) :=
        mul_le_mul_of_nonneg_right hfac hL0
      nlinarith
  calc (n : ℝ) - (maxMult w : ℝ)
      = ∑ t ∈ Finset.Icc 1 (maxMult w), ((layerSize w t : ℝ) - 1) := by
        rw [Finset.sum_sub_distrib, hsumℓ]
        have hcard : (Finset.Icc 1 (maxMult w)).card = maxMult w := by
          rw [Nat.card_Icc]
          omega
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    _ ≤ ∑ t ∈ Finset.Icc 1 (maxMult w),
          ((layerSize w t : ℝ) * ((layerSize w t : ℝ) - 1) *
            (2 * (layerSize w t : ℝ) - 1) / 6) := Finset.sum_le_sum hterm

/-! ## The concave aggregator and finite multivariate Jensen -/

/-- The concave aggregator `f(z) = (∑_{i∈S} z_i^{-2})^{-1/2}`. -/

def aggFun {ι : Type*} (S : Finset ι) (z : ι → ℝ) : ℝ :=
  1 / Real.sqrt (∑ i ∈ S, 1 / (z i) ^ 2)

lemma aggFun_pos {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (z : ι → ℝ)
    (hz : ∀ i ∈ S, 0 < z i) : 0 < aggFun S z := by
  unfold aggFun
  have hsum : 0 < ∑ i ∈ S, 1 / (z i) ^ 2 := by
    apply Finset.sum_pos
    · intro i hi
      exact div_pos one_pos (pow_pos (hz i hi) 2)
    · exact hS
  have hsqrt : 0 < Real.sqrt (∑ i ∈ S, 1 / (z i) ^ 2) := Real.sqrt_pos.mpr hsum
  positivity

lemma aggFun_mono {ι : Type*} (S : Finset ι) (z z' : ι → ℝ)
    (hS : S.Nonempty) (hz : ∀ i ∈ S, 0 < z i) (hzz' : ∀ i ∈ S, z i ≤ z' i) :
    aggFun S z ≤ aggFun S z' := by
  unfold aggFun
  have hsum_le : (∑ i ∈ S, 1 / (z' i) ^ 2) ≤ ∑ i ∈ S, 1 / (z i) ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    have hzi : 0 < z i := hz i hi
    have hz'i : 0 < z' i := lt_of_lt_of_le hzi (hzz' i hi)
    have hsq : (z i) ^ 2 ≤ (z' i) ^ 2 := pow_le_pow_left₀ hzi.le (hzz' i hi) 2
    exact one_div_le_one_div_of_le (pow_pos hzi 2) hsq
  have hsqrt_le : Real.sqrt (∑ i ∈ S, 1 / (z' i) ^ 2) ≤
      Real.sqrt (∑ i ∈ S, 1 / (z i) ^ 2) := Real.sqrt_le_sqrt hsum_le
  have hpos_sum' : 0 < ∑ i ∈ S, 1 / (z' i) ^ 2 := by
    apply Finset.sum_pos
    · intro i hi
      have hzi : 0 < z i := hz i hi
      have hz'i : 0 < z' i := lt_of_lt_of_le hzi (hzz' i hi)
      exact div_pos one_pos (pow_pos hz'i 2)
    · exact hS
  have hsqrt_pos : 0 < Real.sqrt (∑ i ∈ S, 1 / (z' i) ^ 2) :=
    Real.sqrt_pos.mpr hpos_sum'
  exact one_div_le_one_div_of_le hsqrt_pos hsqrt_le

/-- Convexity of `t ↦ 1 / t^2` on `(0, ∞)`, in finite-convex-combination form. -/

lemma inv_sq_convex_comb {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    1 / (a * x + b * y) ^ 2 ≤ a * (1 / x ^ 2) + b * (1 / y ^ 2) := by
  have hz : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with h0a | hapos
    · have hb1 : b = 1 := by linarith
      have ha0 : a = 0 := h0a.symm
      rw [ha0, hb1]
      simpa using hy
    · positivity
  rw [div_le_iff₀ (pow_pos hz 2), mul_comm]
  set r : ℝ := y / x
  have hr : 0 < r := div_pos hy hx
  have hy_eq : y = r * x := by
    dsimp [r]
    field_simp [hx.ne']
    try ring
  have hidentity : (a * x + b * y) ^ 2 * (a * (1 / x ^ 2) + b * (1 / y ^ 2)) =
      (a + b) ^ 3 + a * b * (r - 1) ^ 2 * (b * r ^ 2 + 2 * r + a) / r ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    rw [hy_eq, hb_eq]
    field_simp [hx.ne', hr.ne']
    try ring
  rw [hidentity, hab]
  have hnonneg : 0 ≤ a * b * (r - 1) ^ 2 * (b * r ^ 2 + 2 * r + a) / r ^ 2 := by
    have h1 : 0 ≤ b * r ^ 2 + 2 * r + a := by
      have : 0 ≤ b * r ^ 2 := mul_nonneg hb (sq_nonneg r)
      nlinarith
    positivity
  norm_num
  linarith

lemma aggFun_add {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (x y : ι → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hy : ∀ i ∈ S, 0 < y i) :
    aggFun S x + aggFun S y ≤ aggFun S (fun i => x i + y i) := by
  classical
  set α : ℝ := aggFun S x
  set β : ℝ := aggFun S y
  have hαpos : 0 < α := aggFun_pos S hS x hx
  have hβpos : 0 < β := aggFun_pos S hS y hy
  have hαβpos : 0 < α + β := by linarith
  let Sx : ℝ := ∑ i ∈ S, 1 / (x i) ^ 2
  let Sy : ℝ := ∑ i ∈ S, 1 / (y i) ^ 2
  have hSxpos : 0 < Sx := by
    apply Finset.sum_pos
    · intro i hi; exact div_pos one_pos (pow_pos (hx i hi) 2)
    · exact hS
  have hSypos : 0 < Sy := by
    apply Finset.sum_pos
    · intro i hi; exact div_pos one_pos (pow_pos (hy i hi) 2)
    · exact hS
  have hαeq : α = 1 / Real.sqrt Sx := rfl
  have hβeq : β = 1 / Real.sqrt Sy := rfl
  have hα_sq : α ^ 2 = 1 / Sx := by
    rw [hαeq, div_pow, one_pow, Real.sq_sqrt hSxpos.le]
  have hβ_sq : β ^ 2 = 1 / Sy := by
    rw [hβeq, div_pow, one_pow, Real.sq_sqrt hSypos.le]
  have hα_mul : α ^ 2 * Sx = 1 := by
    rw [hα_sq]; field_simp [hSxpos.ne']
  have hβ_mul : β ^ 2 * Sy = 1 := by
    rw [hβ_sq]; field_simp [hSypos.ne']
  have hpoint : ∀ i ∈ S,
      1 / ((x i + y i) / (α + β)) ^ 2 ≤
        (α / (α + β)) * (1 / (x i / α) ^ 2) +
          (β / (α + β)) * (1 / (y i / β) ^ 2) := by
    intro i hi
    have h1 : 0 < x i / α := div_pos (hx i hi) hαpos
    have h2 : 0 < y i / β := div_pos (hy i hi) hβpos
    have ha : 0 ≤ α / (α + β) := by positivity
    have hb : 0 ≤ β / (α + β) := by positivity
    have hab : α / (α + β) + β / (α + β) = 1 := by
      field_simp [hαβpos.ne']
      try ring
    have hconv := inv_sq_convex_comb h1 h2 ha hb hab
    have harg : (α / (α + β)) * (x i / α) + (β / (α + β)) * (y i / β) =
        (x i + y i) / (α + β) := by
      field_simp [hαpos.ne', hβpos.ne', hαβpos.ne']
      try ring
    rwa [harg] at hconv
  have hsum_le : (∑ i ∈ S, 1 / ((x i + y i) / (α + β)) ^ 2) ≤
      ∑ i ∈ S, ((α / (α + β)) * (1 / (x i / α) ^ 2) +
        (β / (α + β)) * (1 / (y i / β) ^ 2)) :=
    Finset.sum_le_sum hpoint
  have hsum_x : (∑ i ∈ S, 1 / (x i / α) ^ 2) = α ^ 2 * Sx := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [hαpos.ne', (hx i hi).ne']
    try ring
  have hsum_y : (∑ i ∈ S, 1 / (y i / β) ^ 2) = β ^ 2 * Sy := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [hβpos.ne', (hy i hi).ne']
    try ring
  have hsum_le_one :
      (∑ i ∈ S, 1 / ((x i + y i) / (α + β)) ^ 2) ≤ 1 := by
    refine le_trans hsum_le ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_x, hsum_y, hα_mul, hβ_mul]
    have hsum_ab : α / (α + β) + β / (α + β) = 1 := by
      field_simp [hαβpos.ne']
      try ring
    rw [mul_one, mul_one]
    exact le_of_eq hsum_ab
  have hfactor : (α + β) ^ 2 * (∑ i ∈ S, 1 / (x i + y i) ^ 2) =
      ∑ i ∈ S, 1 / ((x i + y i) / (α + β)) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hxy : 0 < x i + y i := add_pos (hx i hi) (hy i hi)
    field_simp [hxy.ne', hαβpos.ne']
    try ring
  have hSxy_le : (∑ i ∈ S, 1 / (x i + y i) ^ 2) ≤ 1 / (α + β) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hαβpos 2)]
    rw [mul_comm]
    rw [hfactor]
    exact hsum_le_one
  have hsumxy_pos : 0 < ∑ i ∈ S, 1 / (x i + y i) ^ 2 := by
    apply Finset.sum_pos
    · intro i hi
      exact div_pos one_pos (pow_pos (add_pos (hx i hi) (hy i hi)) 2)
    · exact hS
  have hsqrt_pos : 0 < Real.sqrt (∑ i ∈ S, 1 / (x i + y i) ^ 2) :=
    Real.sqrt_pos.mpr hsumxy_pos
  have hsqrt_le : Real.sqrt (∑ i ∈ S, 1 / (x i + y i) ^ 2) ≤ 1 / (α + β) := by
    have hrhs : 0 ≤ 1 / (α + β) := by positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs, ?_⟩
    have hsq : (1 / (α + β)) ^ 2 = 1 / (α + β) ^ 2 := by
      field_simp [hαβpos.ne']
    rw [hsq]
    exact hSxy_le
  have hgoal : α + β ≤ aggFun S (fun i => x i + y i) := by
    unfold aggFun
    rw [le_div_iff₀ hsqrt_pos]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le hαβpos.le
    have hcancel : (α + β) * (1 / (α + β)) = 1 := by
      field_simp [hαβpos.ne']
    rw [hcancel] at hmul
    exact hmul
  simpa [α, β] using hgoal

lemma aggFun_smul {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (z : ι → ℝ)
    (hz : ∀ i ∈ S, 0 < z i) (c : ℝ) (hc : 0 < c) :
    aggFun S (fun i => c * z i) = c * aggFun S z := by
  unfold aggFun
  have hSpos : 0 < ∑ i ∈ S, 1 / (z i) ^ 2 := by
    apply Finset.sum_pos
    · intro i hi; exact div_pos one_pos (pow_pos (hz i hi) 2)
    · exact hS
  have hsum : (∑ i ∈ S, 1 / (c * z i) ^ 2) =
      (1 / c ^ 2) * ∑ i ∈ S, 1 / (z i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [hc.ne', (hz i hi).ne']
    try ring
  rw [hsum, Real.sqrt_mul (by positivity)]
  have hsqrt_inv : Real.sqrt (1 / c ^ 2) = 1 / c := by
    rw [show (1 / c ^ 2 : ℝ) = (1 / c) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsqrt_inv]
  have hsqrt_ne : Real.sqrt (∑ i ∈ S, 1 / (z i) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hSpos).ne'
  field_simp [hc.ne', hsqrt_ne]
  try ring

lemma aggFun_finset_sum_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (A : Finset Ω)
    (v : Ω → ι → ℝ) (hv : ∀ ω ∈ A, ∀ i ∈ S, 0 < v ω i) :
    ∑ ω ∈ A, aggFun S (v ω) ≤ aggFun S (fun i => ∑ ω ∈ A, v ω i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
      have hzero : aggFun S (fun _ : ι => (0 : ℝ)) = 0 := by
        unfold aggFun
        simp
      have : (fun i => ∑ ω ∈ (∅ : Finset Ω), v ω i) = fun _ : ι => (0 : ℝ) := by
        ext i; simp
      rw [this, hzero]
      simp
  | insert a A ha ih =>
      rw [Finset.sum_insert ha]
      by_cases hA : A.Nonempty
      · have hposA : ∀ i ∈ S, 0 < ∑ ω ∈ A, v ω i := by
          intro i hi
          exact Finset.sum_pos (fun ω hω => hv ω (Finset.mem_insert_of_mem hω) i hi) hA
        have hsum_eq : (fun i => ∑ ω ∈ insert a A, v ω i) =
            fun i => v a i + ∑ ω ∈ A, v ω i := by
          ext i
          rw [Finset.sum_insert ha]
        rw [hsum_eq]
        calc aggFun S (v a) + ∑ ω ∈ A, aggFun S (v ω)
            ≤ aggFun S (v a) + aggFun S (fun i => ∑ ω ∈ A, v ω i) :=
              add_le_add (le_refl (aggFun S (v a)))
                (ih (fun ω hω i hi => hv ω (Finset.mem_insert_of_mem hω) i hi))
          _ ≤ aggFun S (fun i => v a i + ∑ ω ∈ A, v ω i) :=
              aggFun_add S hS (v a) (fun i => ∑ ω ∈ A, v ω i)
                (fun i hi => hv a (Finset.mem_insert_self a A) i hi) hposA
      · have hAempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
        subst hAempty
        simp only [Finset.sum_insert ha, Finset.sum_empty, add_zero]
        rfl

lemma aggFun_jensen {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp0 : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1)
    (z : Ω → ι → ℝ) (hz : ∀ ω i, i ∈ S → 0 < z ω i) :
    ∑ ω, p ω * aggFun S (z ω) ≤
      aggFun S (fun i => ∑ ω, p ω * z ω i) := by
  classical
  let P : Finset Ω := Finset.univ.filter fun ω => 0 < p ω
  have hpzero_of_not : ∀ ω, ω ∉ P → p ω = 0 := by
    intro ω hω
    have hnot : ¬ 0 < p ω := by
      intro hpos
      exact hω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    exact le_antisymm (not_lt.mp hnot) (hp0 ω)
  have hPne : P.Nonempty := by
    by_contra h
    have hPempty : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hzero : ∀ ω, p ω = 0 := by
      intro ω
      apply hpzero_of_not
      rw [hPempty]
      exact Finset.notMem_empty ω
    have := hpsum
    simp [hzero] at this
  have hv_pos : ∀ ω ∈ P, ∀ i ∈ S, 0 < p ω * z ω i := by
    intro ω hω i hi
    have hp : 0 < p ω := (Finset.mem_filter.mp hω).2
    exact mul_pos hp (hz ω i hi)
  have hsumP_left : ∑ ω ∈ P, p ω * aggFun S (z ω) =
      ∑ ω, p ω * aggFun S (z ω) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro ω _ hω
    simp [hpzero_of_not ω hω]
  have hsumP_right : ∀ i, ∑ ω ∈ P, p ω * z ω i = ∑ ω, p ω * z ω i := by
    intro i
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro ω _ hω
    simp [hpzero_of_not ω hω]
  rw [← hsumP_left]
  calc ∑ ω ∈ P, p ω * aggFun S (z ω)
      = ∑ ω ∈ P, aggFun S (fun i => p ω * z ω i) := by
          apply Finset.sum_congr rfl
          intro ω hω
          have hp : 0 < p ω := (Finset.mem_filter.mp hω).2
          exact (aggFun_smul S hS (z ω) (fun i hi => hz ω i hi) (p ω) hp).symm
    _ ≤ aggFun S (fun i => ∑ ω ∈ P, p ω * z ω i) :=
          aggFun_finset_sum_le S hS P (fun ω i => p ω * z ω i) hv_pos
    _ = aggFun S (fun i => ∑ ω, p ω * z ω i) := by
          have hvec : (fun i => ∑ ω ∈ P, p ω * z ω i) =
              fun i => ∑ ω, p ω * z ω i := by
            ext i; exact hsumP_right i
          rw [hvec]

/-! ## Binomial peak and one-dimensional Chernoff bounds -/

def dyadicT {n : ℕ} (w : Fin n → ℝ) (d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (maxMult w)).filter fun t =>
    2 ^ d ≤ layerSize w t ∧ layerSize w t < 2 ^ (d + 1)

def dyadicM {n : ℕ} (w : Fin n → ℝ) (d : ℕ) : ℕ := (dyadicT w d).card

def dyadicD {n : ℕ} (w : Fin n → ℝ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun d => 1 ≤ d ∧ 1 ≤ dyadicM w d

lemma mem_dyadicT {n : ℕ} (w : Fin n → ℝ) (d t : ℕ) :
    t ∈ dyadicT w d ↔
      1 ≤ t ∧ t ≤ maxMult w ∧ 2 ^ d ≤ layerSize w t ∧
        layerSize w t < 2 ^ (d + 1) := by
  simp only [dyadicT, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

lemma mem_dyadicD {n : ℕ} (w : Fin n → ℝ) (d : ℕ) :
    d ∈ dyadicD w ↔ d ≤ n ∧ 1 ≤ d ∧ 1 ≤ dyadicM w d := by
  simp only [dyadicD, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h2, h3⟩

lemma dyadicT_disjoint {n : ℕ} (w : Fin n → ℝ) {d d' : ℕ} (hne : d ≠ d') :
    Disjoint (dyadicT w d) (dyadicT w d') := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  rw [mem_dyadicT] at ht ht'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 ^ (d + 1) ≤ 2 ^ d' :=
      Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
    omega
  · have hpow : 2 ^ (d' + 1) ≤ 2 ^ d :=
      Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hgt)
    omega

noncomputable def dyadicTmax {n : ℕ} (w : Fin n → ℝ) (d : ℕ) : ℕ :=
  if h : (dyadicT w d).Nonempty then (dyadicT w d).max' h else 1

lemma dyadicTmax_mem {n : ℕ} (w : Fin n → ℝ) {d : ℕ} (hd : d ∈ dyadicD w) :
    dyadicTmax w d ∈ dyadicT w d := by
  have hne : (dyadicT w d).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have h1 : 1 ≤ dyadicM w d := ((Finset.mem_filter.mp hd).2).2
    unfold dyadicM at h1
    rw [hempty] at h1
    simp at h1
  unfold dyadicTmax
  rw [dif_pos hne]
  exact Finset.max'_mem _ hne

lemma dyadicTmax_ge {n : ℕ} (w : Fin n → ℝ) {d : ℕ} (hd : d ∈ dyadicD w) :
    2 ^ d ≤ layerSize w (dyadicTmax w d) :=
  ((mem_dyadicT w d (dyadicTmax w d)).mp (dyadicTmax_mem w hd)).2.2.1

lemma dyadicTmax_one_le {n : ℕ} (w : Fin n → ℝ) {d : ℕ} (hd : d ∈ dyadicD w) :
    1 ≤ dyadicTmax w d :=
  ((mem_dyadicT w d (dyadicTmax w d)).mp (dyadicTmax_mem w hd)).1

lemma dyadicB_base_card {n : ℕ} (w : Fin n → ℝ) (d : ℕ) (hd : d ∈ dyadicD w) :
    2 ^ d ≤ ((Finset.univ.image w).filter fun v => dyadicTmax w d ≤ multOf w v).card := by
  have h1 : 1 ≤ dyadicTmax w d := dyadicTmax_one_le w hd
  have hge := dyadicTmax_ge w hd
  rw [layerSize_eq_distinct_filter w h1] at hge
  exact hge

noncomputable def dyadicB {n : ℕ} (w : Fin n → ℝ) (d : ℕ) : Finset ℝ :=
  if h : d ∈ dyadicD w then
    Classical.choose (Finset.exists_subset_card_eq (dyadicB_base_card w d h))
  else ∅

lemma dyadicB_subset {n : ℕ} (w : Fin n → ℝ) {d : ℕ} (hd : d ∈ dyadicD w) :
    dyadicB w d ⊆
      (Finset.univ.image w).filter fun v => dyadicTmax w d ≤ multOf w v := by
  unfold dyadicB
  rw [dif_pos hd]
  exact (Classical.choose_spec (Finset.exists_subset_card_eq (dyadicB_base_card w d hd))).1

lemma dyadicB_card {n : ℕ} (w : Fin n → ℝ) {d : ℕ} (hd : d ∈ dyadicD w) :
    (dyadicB w d).card = 2 ^ d := by
  unfold dyadicB
  rw [dif_pos hd]
  exact (Classical.choose_spec (Finset.exists_subset_card_eq (dyadicB_base_card w d hd))).2

noncomputable def dyadicJ {n : ℕ} (w : Fin n → ℝ) (d : ℕ) : Finset (Fin n) :=
  if d ∈ dyadicD w then
    Finset.univ.filter fun i => layerOf w i ∈ dyadicT w d ∧ w i ∈ dyadicB w d
  else ∅

lemma dyadicJ_mem {n : ℕ} (w : Fin n → ℝ) {d : ℕ} (hd : d ∈ dyadicD w)
    (i : Fin n) :
    i ∈ dyadicJ w d ↔ layerOf w i ∈ dyadicT w d ∧ w i ∈ dyadicB w d := by
  unfold dyadicJ
  rw [if_pos hd]
  simp

lemma dyadicJ_disjoint {n : ℕ} (w : Fin n → ℝ) {d d' : ℕ}
    (hd : d ∈ dyadicD w) (hd' : d' ∈ dyadicD w) (hne : d ≠ d') :
    Disjoint (dyadicJ w d) (dyadicJ w d') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  rw [dyadicJ_mem w hd] at hi
  rw [dyadicJ_mem w hd'] at hi'
  exact Finset.disjoint_left.mp (dyadicT_disjoint w hne) hi.1 hi'.1

lemma dyadicT_le_tmax {n : ℕ} (w : Fin n → ℝ) (d : ℕ)
    {t : ℕ} (ht : t ∈ dyadicT w d) : t ≤ dyadicTmax w d := by
  have hne : (dyadicT w d).Nonempty := ⟨t, ht⟩
  unfold dyadicTmax
  rw [dif_pos hne]
  exact Finset.le_max' _ t ht

lemma dyadic_fiber_card {n : ℕ} (w : Fin n → ℝ) {d : ℕ} (hd : d ∈ dyadicD w)
    {v : ℝ} (hv : v ∈ dyadicB w d) :
    ((dyadicJ w d).filter fun i => w i = v).card = dyadicM w d := by
  classical
  have hvsub := dyadicB_subset w hd hv
  rw [Finset.mem_filter] at hvsub
  obtain ⟨hvimage, hvt⟩ := hvsub
  let T := dyadicT w d
  have hTcard : T.card = dyadicM w d := rfl
  rw [← hTcard]
  symm
  refine Finset.card_bij (fun (t : ℕ) (ht : t ∈ T) =>
      fiberEmb w v ⟨t - 1, ?_⟩) ?_ ?_ ?_
  · -- well-definedness of the index
    have ht1 : 1 ≤ t := ((mem_dyadicT w d t).mp ht).1
    have hle : t ≤ dyadicTmax w d := dyadicT_le_tmax w d ht
    omega
  · -- membership
    intro t ht
    have ht1 : 1 ≤ t := ((mem_dyadicT w d t).mp ht).1
    have hle : t ≤ dyadicTmax w d := dyadicT_le_tmax w d ht
    let r : Fin (multOf w v) := ⟨t - 1, by omega⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [dyadicJ_mem w hd]
      constructor
      · have hlayer := layerOf_fiberEmb w v r
        have hrval : r.val + 1 = t := by dsimp [r]; omega
        rw [hlayer, hrval]
        exact ht
      · rw [fiberEmb_mem w v r]
        exact hv
    · exact fiberEmb_mem w v r
  · -- injectivity
    intro t1 ht1 t2 ht2 heq
    have h1 : 1 ≤ t1 := ((mem_dyadicT w d t1).mp ht1).1
    have h2 : 1 ≤ t2 := ((mem_dyadicT w d t2).mp ht2).1
    have hr : (⟨t1 - 1, by have := dyadicT_le_tmax w d ht1; omega⟩ :
        Fin (multOf w v)) =
        ⟨t2 - 1, by have := dyadicT_le_tmax w d ht2; omega⟩ :=
      (fiberEmb w v).injective heq
    have hvaleq : t1 - 1 = t2 - 1 := by simpa using congrArg Fin.val hr
    omega
  · -- surjectivity
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hiJ, hiw⟩ := hi
    have hmem := (dyadicJ_mem w hd i).mp hiJ
    let t : ℕ := layerOf w i
    have htT : t ∈ T := hmem.1
    have ht1 : 1 ≤ t := layerOf_pos w i
    have hlt : t ≤ multOf w v := by
      have h := layerOf_le_mult w i
      rw [hiw] at h
      exact h
    let r0 : Fin (multOf w v) := ⟨t - 1, by omega⟩
    have hrval : r0.val + 1 = t := by dsimp [r0]; omega
    have hiff := layerOf_eq_iff_fiber w v r0 i (by rw [hiw])
    rw [hrval] at hiff
    refine ⟨t, htT, ?_⟩
    exact (hiff.mp rfl).symm

lemma dyadicJ_card {n : ℕ} (w : Fin n → ℝ) {d : ℕ} (hd : d ∈ dyadicD w) :
    (dyadicJ w d).card = dyadicM w d * 2 ^ d := by
  classical
  have hmaps : Set.MapsTo w (dyadicJ w d) (dyadicB w d) := by
    intro i hi
    exact ((dyadicJ_mem w hd i).mp hi).2
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := dyadicJ w d) (t := dyadicB w d) (f := w) hmaps
  have hfiber : ∀ v ∈ dyadicB w d,
      ((dyadicJ w d).filter fun i => w i = v).card = dyadicM w d :=
    fun v hv => dyadic_fiber_card w hd hv
  calc (dyadicJ w d).card
      = ∑ v ∈ dyadicB w d, ((dyadicJ w d).filter fun i => w i = v).card := hcard
    _ = ∑ v ∈ dyadicB w d, dyadicM w d := Finset.sum_congr rfl hfiber
    _ = (dyadicB w d).card * dyadicM w d := by
          simp [Finset.sum_const]
    _ = 2 ^ d * dyadicM w d := by rw [dyadicB_card w hd]
    _ = dyadicM w d * 2 ^ d := Nat.mul_comm _ _

lemma sortedMult_length_le {n : ℕ} (w : Fin n → ℝ) :
    (sortedMult w).length ≤ n := by
  rw [sortedMult_length_eq_card_image]
  calc (Finset.univ.image w).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_image_le
    _ = n := by simp

lemma le_pow_two (d : ℕ) : d ≤ 2 ^ d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
      have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      calc d + 1 ≤ 2 ^ d + 1 := Nat.succ_le_succ ih
        _ ≤ 2 ^ d + 2 ^ d := by omega
        _ = 2 ^ (d + 1) := by rw [pow_succ]; ring

lemma dyadic_union_eq {n : ℕ} (w : Fin n → ℝ) :
    (dyadicD w).biUnion (dyadicT w) =
      (Finset.Icc 1 (maxMult w)).filter fun t => 2 ≤ layerSize w t := by
  ext t
  constructor
  · intro ht
    rw [Finset.mem_biUnion] at ht
    obtain ⟨d, hd, htT⟩ := ht
    rw [mem_dyadicT] at htT
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨htT.1, htT.2.1⟩, ?_⟩
    have hd1 : 1 ≤ d := ((Finset.mem_filter.mp hd).2).1
    have hpow : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
    exact le_trans hpow htT.2.2.1
  · intro ht
    rw [Finset.mem_filter] at ht
    obtain ⟨htIcc, ht2⟩ := ht
    have htIcc' := Finset.mem_Icc.mp htIcc
    have hℓpos : layerSize w t ≠ 0 := by omega
    let d := Nat.log 2 (layerSize w t)
    have hd_pow : 2 ^ d ≤ layerSize w t := Nat.pow_log_le_self 2 hℓpos
    have hd_lt : layerSize w t < 2 ^ (d + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have hd1 : 1 ≤ d := by
      have : 0 < d := by
        change 0 < Nat.log 2 (layerSize w t)
        rw [Nat.log_pos_iff]
        exact ⟨by omega, by norm_num⟩
      omega
    have hd_le_n : d ≤ n := by
      have hℓn : layerSize w t ≤ n :=
        le_trans (layerSize_le_length w t) (sortedMult_length_le w)
      exact le_trans (le_pow_two d) (le_trans hd_pow hℓn)
    have hdT : t ∈ dyadicT w d := by
      rw [mem_dyadicT]
      exact ⟨htIcc'.1, htIcc'.2, hd_pow, hd_lt⟩
    have hdM : 1 ≤ dyadicM w d := by
      unfold dyadicM
      exact Finset.card_pos.mpr ⟨t, hdT⟩
    have hdD : d ∈ dyadicD w := by
      rw [mem_dyadicD]
      exact ⟨hd_le_n, hd1, hdM⟩
    rw [Finset.mem_biUnion]
    exact ⟨d, hdD, hdT⟩

def layerS (L : ℕ) : ℝ :=
  (L : ℝ) * ((L : ℝ) - 1) * (2 * (L : ℝ) - 1) / 6

lemma layerS_eq_zero_of_le_one (L : ℕ) (hL : L ≤ 1) : layerS L = 0 := by
  interval_cases L <;> simp [layerS]

lemma layerS_lt_cube_div (L : ℕ) (hL : 2 ≤ L) :
    layerS L < (L : ℝ) ^ 3 / 3 := by
  unfold layerS
  have hLr : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hlt : (L : ℝ) * ((L : ℝ) - 1) * (2 * (L : ℝ) - 1) < 2 * (L : ℝ) ^ 3 := by
    nlinarith
  nlinarith

lemma layerS_sum_dyadic_eq {n : ℕ} (w : Fin n → ℝ) :
    multisetM w = ∑ d ∈ dyadicD w, ∑ t ∈ dyadicT w d, layerS (layerSize w t) := by
  classical
  have h0 : (∑ t ∈ Finset.Icc 1 (maxMult w), layerS (layerSize w t)) =
      ∑ t ∈ (Finset.Icc 1 (maxMult w)).filter (fun t => 2 ≤ layerSize w t),
        layerS (layerSize w t) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases h : 2 ≤ layerSize w t
    · simp [h]
    · have htIcc := Finset.mem_Icc.mp ht
      have hsize : layerSize w t ≤ 1 := by
        have hpos : 1 ≤ layerSize w t := by
          have hn : 1 ≤ n := by
            have hmax : maxMult w ≤ n := maxMult_le w
            omega
          let r : Fin (maxMult w) := ⟨t - 1, by omega⟩
          have hpos := layerSize_pos hn w r
          simpa [r, Nat.sub_add_cancel htIcc.1] using hpos
        omega
      simp [h, layerS_eq_zero_of_le_one _ hsize]
  calc multisetM w
      = ∑ t ∈ Finset.Icc 1 (maxMult w), layerS (layerSize w t) := by
          rw [multisetM_eq_sum_layerSize]
          rfl
    _ = ∑ t ∈ (Finset.Icc 1 (maxMult w)).filter (fun t => 2 ≤ layerSize w t),
          layerS (layerSize w t) := h0
    _ = ∑ t ∈ (dyadicD w).biUnion (dyadicT w), layerS (layerSize w t) := by
          rw [dyadic_union_eq w]
    _ = ∑ d ∈ dyadicD w, ∑ t ∈ dyadicT w d, layerS (layerSize w t) := by
          rw [Finset.sum_biUnion]
          intro d hd d' hd' hne
          exact dyadicT_disjoint w hne

lemma layerS_lt_dyadic {n : ℕ} (w : Fin n → ℝ) {d t : ℕ}
    (hd : d ∈ dyadicD w) (ht : t ∈ dyadicT w d) :
    layerS (layerSize w t) < (8 / 3 : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3) := by
  have htmem := (mem_dyadicT w d t).mp ht
  have hd1 : 1 ≤ d := ((Finset.mem_filter.mp hd).2).1
  have hℓ2 : 2 ≤ layerSize w t := by
    have hpow : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
    exact le_trans hpow htmem.2.2.1
  have hcube := layerS_lt_cube_div (layerSize w t) hℓ2
  have hlt : (layerSize w t : ℝ) < 2 * ((2 ^ d : ℕ) : ℝ) := by
    have hcast : ((2 ^ (d + 1) : ℕ) : ℝ) = 2 * ((2 ^ d : ℕ) : ℝ) := by
      rw [pow_succ]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast htmem.2.2.2
  have hcube_lt : ((layerSize w t : ℝ)) ^ 3 < 8 * (((2 ^ d : ℕ) : ℝ) ^ 3) := by
    have hnonneg : (0 : ℝ) ≤ (layerSize w t : ℝ) := Nat.cast_nonneg _
    have hpowlt : ((layerSize w t : ℝ)) ^ 3 < (2 * ((2 ^ d : ℕ) : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hlt hnonneg (by norm_num : (3 : ℕ) ≠ 0)
    nlinarith
  nlinarith

lemma dyadic_weight_bound {n : ℕ} (w : Fin n → ℝ) (hM : 0 < multisetM w) :
    (3 / 8 : ℝ) * multisetM w <
      ∑ d ∈ dyadicD w, (dyadicM w d : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3) := by
  classical
  have hDne : (dyadicD w).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := layerS_sum_dyadic_eq w
    rw [h] at this
    simp at this
    rw [this] at hM
    exact lt_irrefl _ hM
  have hterm : ∀ d ∈ dyadicD w,
      (∑ t ∈ dyadicT w d, layerS (layerSize w t)) <
        (dyadicM w d : ℝ) * ((8 / 3 : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3)) := by
    intro d hd
    have hTne : (dyadicT w d).Nonempty := by
      have h1 : 1 ≤ dyadicM w d := ((Finset.mem_filter.mp hd).2).2
      unfold dyadicM at h1
      exact Finset.card_pos.mp (by omega)
    calc (∑ t ∈ dyadicT w d, layerS (layerSize w t))
        < ∑ _t ∈ dyadicT w d, ((8 / 3 : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3)) := by
          apply Finset.sum_lt_sum
          · intro t ht
            exact le_of_lt (layerS_lt_dyadic w hd ht)
          · obtain ⟨t, ht⟩ := hTne
            exact ⟨t, ht, layerS_lt_dyadic w hd ht⟩
      _ = (dyadicM w d : ℝ) * ((8 / 3 : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          unfold dyadicM
          push_cast
          ring
  have hsum_lt : (∑ d ∈ dyadicD w, ∑ t ∈ dyadicT w d, layerS (layerSize w t)) <
      ∑ d ∈ dyadicD w, (dyadicM w d : ℝ) * ((8 / 3 : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3)) := by
    apply Finset.sum_lt_sum
    · intro d hd
      exact le_of_lt (hterm d hd)
    · obtain ⟨d, hd⟩ := hDne
      exact ⟨d, hd, hterm d hd⟩
  have hrewrite :
      (∑ d ∈ dyadicD w, (dyadicM w d : ℝ) * ((8 / 3 : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3))) =
      (8 / 3 : ℝ) *
        ∑ d ∈ dyadicD w, (dyadicM w d : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hMlt : multisetM w <
      (8 / 3 : ℝ) * ∑ d ∈ dyadicD w, (dyadicM w d : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3) := by
    rw [layerS_sum_dyadic_eq w, ← hrewrite]
    exact hsum_lt
  linarith

/-! ## Balanced red/blue colorings -/

noncomputable def subseqU {n : ℕ} (X : Fin n → ℝ) (U : ℕ) (I : Finset (Fin n)) : Fin U → ℝ :=
  fun k => if h : I.card = U then X (((Finset.equivFinOfCardEq h).symm k).1) else 0

lemma card_perm_pos (u : ℕ) : 0 < Fintype.card (Equiv.Perm (Fin u)) := by
  rw [Fintype.card_perm, Fintype.card_fin]
  exact Nat.factorial_pos u

noncomputable def permSumDist (u : ℕ) (Y X : Fin u → ℝ) : FinDist :=
  uniformMapDist (card_perm_pos u) (fun σ : Equiv.Perm (Fin u) => permSum Y X σ)

lemma permSumDist_prob (u : ℕ) (Y X : Fin u → ℝ) (x : ℝ) :
    (permSumDist u Y X).prob x = permAtomProb Y X x := by
  unfold permSumDist permAtomProb
  change ((Finset.univ.filter fun σ : Equiv.Perm (Fin u) =>
      permSum Y X σ = x).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin u)) : ℝ) =
    ((Finset.univ.filter fun π : Equiv.Perm (Fin u) =>
      permSum Y X π = x).card : ℝ) / (Nat.factorial u : ℝ)
  rw [Fintype.card_perm, Fintype.card_fin]

lemma permSumDist_Q_le (u : ℕ) (Y X : Fin u → ℝ) (B : ℝ)
    (h : ∀ x : ℝ, permAtomProb Y X x ≤ B) :
    (permSumDist u Y X).Q ≤ B := by
  obtain ⟨x, hx⟩ := (permSumDist u Y X).exists_atom_eq_Q
  rw [← hx, permSumDist_prob]
  exact h x

lemma sum_split_two {u : ℕ} (i j : Fin u) (hij : i ≠ j) (f : Fin u → ℝ) :
    (∑ k : Fin u, f k) = f i + f j +
      ∑ k ∈ ((Finset.univ : Finset (Fin u)) \ {i, j}), f k := by
  classical
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin u)) f (Finset.mem_univ i)]
  have hmemj : j ∈ (Finset.univ : Finset (Fin u)).erase i := by
    rw [Finset.mem_erase]
    exact ⟨fun h => hij h.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase ((Finset.univ : Finset (Fin u)).erase i) f hmemj]
  have herase : ((Finset.univ : Finset (Fin u)).erase i).erase j =
      ((Finset.univ : Finset (Fin u)) \ {i, j}) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_univ, true_and]
    tauto
  rw [herase]
  ring

lemma permAtomProb_le_half_of_injective {u : ℕ} (Y X : Fin u → ℝ)
    (hX : Function.Injective X) (hY : ∃ i j : Fin u, Y i ≠ Y j) (x : ℝ) :
    permAtomProb Y X x ≤ 1 / 2 := by
  classical
  obtain ⟨i, j, hij⟩ := hY
  have hne : i ≠ j := by
    intro h
    exact hij (by rw [h])
  let τ : Equiv.Perm (Fin u) := Equiv.swap i j
  have hτi : τ i = j := Equiv.swap_apply_left i j
  have hτj : τ j = i := Equiv.swap_apply_right i j
  have hτk : ∀ k : Fin u, k ≠ i → k ≠ j → τ k = k := by
    intro k hki hkj
    exact Equiv.swap_apply_of_ne_of_ne hki hkj
  have hdiff : ∀ σ : Equiv.Perm (Fin u),
      permSum Y X (σ * τ) = permSum Y X σ +
        (Y i - Y j) * (X (σ j) - X (σ i)) := by
    intro σ
    unfold permSum
    have hsum_swap : (∑ k : Fin u, Y k * X ((σ * τ) k)) =
        ∑ k : Fin u, Y (τ k) * X (σ k) := by
      have h := Equiv.sum_comp τ (fun k : Fin u => Y (τ k) * X (σ k))
      have hττ : ∀ k : Fin u, τ (τ k) = k := by intro k; simp [τ]
      have h' : (∑ k : Fin u, Y k * X (σ (τ k))) =
          ∑ k : Fin u, Y (τ k) * X (σ k) := by
        simpa [hττ] using h
      calc (∑ k : Fin u, Y k * X ((σ * τ) k))
          = ∑ k : Fin u, Y k * X (σ (τ k)) := by
              apply Finset.sum_congr rfl
              intro k _
              rw [Equiv.Perm.mul_apply]
        _ = ∑ k : Fin u, Y (τ k) * X (σ k) := h'
    rw [hsum_swap]
    rw [sum_split_two i j hne (fun k => Y (τ k) * X (σ k))]
    rw [sum_split_two i j hne (fun k => Y k * X (σ k))]
    have hrest : (∑ k ∈ ((Finset.univ : Finset (Fin u)) \ {i, j}),
        Y (τ k) * X (σ k)) =
        ∑ k ∈ ((Finset.univ : Finset (Fin u)) \ {i, j}),
          Y k * X (σ k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hk
      have hki : k ≠ i := fun h => hk.2 (Or.inl h)
      have hkj : k ≠ j := fun h => hk.2 (Or.inr h)
      rw [hτk k hki hkj]
    rw [hrest, hτi, hτj]
    ring
  let T : Finset (Equiv.Perm (Fin u)) :=
    (Finset.univ : Finset (Equiv.Perm (Fin u))).filter fun σ =>
      permSum Y X σ = x
  let φ : Equiv.Perm (Fin u) → Equiv.Perm (Fin u) := fun σ => σ * τ
  have hφinj : Function.Injective φ := by
    intro a b hab
    have h := congrArg (fun g : Equiv.Perm (Fin u) => g * τ⁻¹) hab
    simpa [φ, mul_assoc] using h
  have hnotmem : ∀ σ ∈ T, φ σ ∉ T := by
    intro σ hσ hφ
    have hσeq : permSum Y X σ = x := (Finset.mem_filter.mp hσ).2
    have hφeq : permSum Y X (σ * τ) = x := (Finset.mem_filter.mp hφ).2
    have hd := hdiff σ
    have hXne : X (σ j) ≠ X (σ i) := by
      apply hX.ne
      apply σ.injective.ne
      exact fun h => hne h.symm
    have hprod : (Y i - Y j) * (X (σ j) - X (σ i)) ≠ 0 := by
      apply mul_ne_zero
      · exact sub_ne_zero.mpr hij
      · exact sub_ne_zero.mpr hXne
    have hsub : permSum Y X (σ * τ) - permSum Y X σ = 0 := by
      rw [hφeq, hσeq, sub_self]
    have hzero : (Y i - Y j) * (X (σ j) - X (σ i)) = 0 := by
      rw [hd] at hsub
      linarith
    exact hprod hzero
  have hdisj : Disjoint T (T.image φ) := by
    rw [Finset.disjoint_left]
    intro σ hσT hσImage
    rcases Finset.mem_image.mp hσImage with ⟨ρ, hρT, hρ⟩
    have hφρ : φ ρ = σ := hρ
    have : φ ρ ∈ T := by rw [hφρ]; exact hσT
    exact hnotmem ρ hρT this
  have hcard_image : (T.image φ).card = T.card := Finset.card_image_of_injective T hφinj
  have hsub : T ∪ T.image φ ⊆ (Finset.univ : Finset (Equiv.Perm (Fin u))) :=
    Finset.subset_univ _
  have hle0 : (T ∪ T.image φ).card ≤ Fintype.card (Equiv.Perm (Fin u)) := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hcard_image] at hle0
  have hle1 : 2 * T.card ≤ Fintype.card (Equiv.Perm (Fin u)) := by
    omega
  have hcardper : Fintype.card (Equiv.Perm (Fin u)) = Nat.factorial u := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [hcardper] at hle1
  have hfacpos : (0 : ℝ) < (Nat.factorial u : ℝ) := by
    exact_mod_cast Nat.factorial_pos u
  unfold permAtomProb
  rw [div_le_iff₀ hfacpos]
  have hleR : (2 * (T.card : ℝ)) ≤ (Nat.factorial u : ℝ) := by exact_mod_cast hle1
  linarith

lemma subseqU_injective_of_injective {n u : ℕ} (a : Fin n → ℝ)
    (ha : Function.Injective a) (I : Finset (Fin n)) (hI : I.card = u) :
    Function.Injective (subseqU a u I) := by
  classical
  let e : Fin u ≃ {i : Fin n // i ∈ I} := (Finset.equivFinOfCardEq hI).symm
  have hsub : ∀ k : Fin u, subseqU a u I k = a (e k).val := by
    intro k
    simp [subseqU, hI, e]
  intro x y hxy
  have hval : (e x).val = (e y).val := by
    apply ha
    rw [← hsub x, ← hsub y]
    exact hxy
  exact e.injective (Subtype.ext hval)

lemma fiber_subseqU_eq {n u : ℕ} (w : Fin n → ℝ) (J : Finset (Fin n))
    (hJ : J.card = u) (v : ℝ) :
    ((Finset.univ : Finset (Fin u)).filter fun k => subseqU w u J k = v).card =
      (J.filter fun i => w i = v).card := by
  classical
  let e : Fin u ≃ {i : Fin n // i ∈ J} := (Finset.equivFinOfCardEq hJ).symm
  have hsub : ∀ k : Fin u, subseqU w u J k = w (e k).val := by
    intro k
    simp [subseqU, hJ, e]
  refine Finset.card_bij (fun k _ => (e k).val) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨(e k).property, ?_⟩
    rw [← hsub k]
    exact hk.2
  · intro k1 _ k2 _ h
    exact e.injective (Subtype.ext h)
  · intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hiJ, hiw⟩ := hi
    refine ⟨e.symm ⟨i, hiJ⟩, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := hsub (e.symm ⟨i, hiJ⟩)
    have h' : subseqU w u J (e.symm ⟨i, hiJ⟩) = w i := by
      simpa using h
    exact h'.trans hiw

lemma exists_dyadic_proj {n d u : ℕ} (w : Fin n → ℝ) (hd : d ∈ dyadicD w)
    (hJ : (dyadicJ w d).card = u) :
    ∃ (B0 : Fin (2 ^ d) → ℝ) (proj : Fin u → Fin (2 ^ d)),
      (∀ b : Fin (2 ^ d),
        ((Finset.univ : Finset (Fin u)).filter fun k => proj k = b).card = dyadicM w d) ∧
      (∀ k : Fin u, subseqU w u (dyadicJ w d) k = B0 (proj k)) ∧
      Function.Injective B0 := by
  classical
  let J := dyadicJ w d
  let eB : {v : ℝ // v ∈ dyadicB w d} ≃ Fin (2 ^ d) :=
    Finset.equivFinOfCardEq (dyadicB_card w hd)
  let B0 : Fin (2 ^ d) → ℝ := fun t => (eB.symm t).val
  have hB0inj : Function.Injective B0 := by
    intro t1 t2 h
    exact eB.symm.injective (Subtype.ext h)
  let eJ : Fin u ≃ {i : Fin n // i ∈ J} := (Finset.equivFinOfCardEq hJ).symm
  have hsub : ∀ k : Fin u, subseqU w u J k = w (eJ k).val := by
    intro k
    unfold subseqU
    rw [dif_pos hJ]
  let proj : Fin u → Fin (2 ^ d) := fun k =>
    eB ⟨w (eJ k).val, by
      have hk : (eJ k).val ∈ J := (eJ k).property
      have hmem := (dyadicJ_mem w hd (eJ k).val).mp (by exact hk)
      exact hmem.2⟩
  have hBsub : ∀ k : Fin u, subseqU w u J k = B0 (proj k) := by
    intro k
    rw [hsub]
    simp [B0, proj]
  have hproj : ∀ b : Fin (2 ^ d),
      ((Finset.univ : Finset (Fin u)).filter fun k => proj k = b).card = dyadicM w d := by
    intro b
    let v : ℝ := B0 b
    have hv : v ∈ dyadicB w d := by
      dsimp [v, B0]
      exact (eB.symm b).property
    have hfilterEq : (Finset.univ : Finset (Fin u)).filter (fun k => proj k = b) =
        (Finset.univ : Finset (Fin u)).filter (fun k => subseqU w u J k = v) := by
      apply Finset.filter_congr
      intro k _
      constructor
      · intro hk
        rw [hBsub k, hk]
      · intro hk
        have h1 : B0 (proj k) = B0 b := by
          rw [← hBsub k, hk]
        exact hB0inj h1
    rw [hfilterEq, fiber_subseqU_eq w J hJ v]
    simpa [J] using dyadic_fiber_card w hd hv
  refine ⟨B0, proj, hproj, ?_, hB0inj⟩
  intro k
  simpa [J] using hBsub k

noncomputable def biUnionEquivSigma {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
    (J : ι → Finset α) (hdisj : ∀ i j : ι, i ≠ j → Disjoint (J i) (J j)) :
    {x : α // x ∈ (Finset.univ : Finset ι).biUnion J} ≃
      Σ i : ι, {x : α // x ∈ J i} where
  toFun x :=
    let hx : ∃ i ∈ (Finset.univ : Finset ι), x.val ∈ J i :=
      (Finset.mem_biUnion.mp x.property)
    let i := Classical.choose hx
    ⟨i, ⟨x.val, (Classical.choose_spec hx).2⟩⟩
  invFun s := ⟨s.2.val, by
    rw [Finset.mem_biUnion]
    exact ⟨s.1, Finset.mem_univ _, s.2.property⟩⟩
  left_inv x := by
    rfl
  right_inv s := by
    rcases s with ⟨i, x⟩
    dsimp only
    have hmem : x.val ∈ (Finset.univ : Finset ι).biUnion J := by
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ _, x.property⟩
    let j := Classical.choose (Finset.mem_biUnion.mp hmem)
    have hspecj : j ∈ (Finset.univ : Finset ι) ∧ x.val ∈ J j :=
      Classical.choose_spec (Finset.mem_biUnion.mp hmem)
    have hji : j = i := by
      by_contra hne
      have hd := Finset.disjoint_left.mp (hdisj j i hne)
      exact hd hspecj.2 x.property
    have hheq : HEq (⟨x.val, hspecj.2⟩ : {y : α // y ∈ J j}) (x : {y : α // y ∈ J i}) := by
      refine (Subtype.heq_iff_coe_eq (p := fun y => y ∈ J j) (q := fun y => y ∈ J i)
        (fun y => ?_)).mpr rfl
      rw [hji]
    exact Sigma.ext hji hheq

lemma biUnionEquivSigma_apply {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
    (J : ι → Finset α) (hdisj : ∀ i j : ι, i ≠ j → Disjoint (J i) (J j))
    (i : ι) (x : {x : α // x ∈ J i}) :
    biUnionEquivSigma J hdisj ⟨x.val, by
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ _, x.property⟩⟩ = ⟨i, x⟩ := by
  classical
  let y := biUnionEquivSigma J hdisj ⟨x.val, by
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ _, x.property⟩⟩
  have hy_snd : y.snd.val = x.val := by
    rfl
  have hfst : y.fst = i := by
    by_contra hne
    have hy_mem : y.snd.val ∈ J y.fst := y.snd.property
    have hx_mem : y.snd.val ∈ J i := by rw [hy_snd]; exact x.property
    exact Finset.disjoint_left.mp (hdisj y.fst i hne) hy_mem hx_mem
  have hheq : HEq y.snd x := by
    refine (Subtype.heq_iff_coe_eq (p := fun z => z ∈ J y.fst) (q := fun z => z ∈ J i)
      (fun z => ?_)).mpr hy_snd
    rw [hfst]
  exact Sigma.ext hfst hheq

noncomputable def glueBlocks {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
    (J I : ι → Finset α)
    (hJdisj : ∀ i j : ι, i ≠ j → Disjoint (J i) (J j))
    (hIdisj : ∀ i j : ι, i ≠ j → Disjoint (I i) (I j))
    (loc : (i : ι) → ({x : α // x ∈ J i} ≃ {y : α // y ∈ I i}))
    (comp : {x : α // x ∉ (Finset.univ : Finset ι).biUnion J} ≃
      {y : α // y ∉ (Finset.univ : Finset ι).biUnion I}) :
    Equiv.Perm α :=
  let Jall := (Finset.univ : Finset ι).biUnion J
  let Iall := (Finset.univ : Finset ι).biUnion I
  let eJall : {x : α // x ∈ Jall} ≃ {y : α // y ∈ Iall} :=
    (biUnionEquivSigma J hJdisj).trans
      ((Equiv.sigmaCongrRight loc).trans (biUnionEquivSigma I hIdisj).symm)
  (Equiv.sumCompl (fun x : α => x ∈ Jall)).symm.trans
    ((Equiv.sumCongr eJall comp).trans (Equiv.sumCompl (fun y : α => y ∈ Iall)))

lemma glueBlocks_apply_mem {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
    (J I : ι → Finset α)
    (hJdisj : ∀ i j : ι, i ≠ j → Disjoint (J i) (J j))
    (hIdisj : ∀ i j : ι, i ≠ j → Disjoint (I i) (I j))
    (loc : (i : ι) → ({x : α // x ∈ J i} ≃ {y : α // y ∈ I i}))
    (comp : {x : α // x ∉ (Finset.univ : Finset ι).biUnion J} ≃
      {y : α // y ∉ (Finset.univ : Finset ι).biUnion I})
    (i : ι) (x : {x : α // x ∈ J i}) :
    glueBlocks J I hJdisj hIdisj loc comp x.val = (loc i x).val := by
  classical
  let Jall := (Finset.univ : Finset ι).biUnion J
  let Iall := (Finset.univ : Finset ι).biUnion I
  have hxJall : x.val ∈ Jall := by
    dsimp [Jall]
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, x.property⟩
  have hmem : (loc i x).val ∈ Iall := by
    dsimp [Iall]
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, (loc i x).property⟩
  let eJall : {x : α // x ∈ Jall} ≃ {y : α // y ∈ Iall} :=
    (biUnionEquivSigma J hJdisj).trans
      ((Equiv.sigmaCongrRight loc).trans (biUnionEquivSigma I hIdisj).symm)
  have heJall : eJall ⟨x.val, hxJall⟩ = ⟨(loc i x).val, hmem⟩ := by
    dsimp [eJall]
    have hstep : (Equiv.sigmaCongrRight loc) (biUnionEquivSigma J hJdisj ⟨x.val, hxJall⟩) =
        ⟨i, loc i x⟩ := by
      rw [show biUnionEquivSigma J hJdisj ⟨x.val, hxJall⟩ = ⟨i, x⟩ from
        biUnionEquivSigma_apply J hJdisj i x]
      rw [Equiv.sigmaCongrRight_apply]
    rw [hstep]
    have h2 : biUnionEquivSigma I hIdisj ⟨(loc i x).val, hmem⟩ = ⟨i, loc i x⟩ := by
      apply biUnionEquivSigma_apply
    have h3 := congrArg (biUnionEquivSigma I hIdisj).symm h2
    have h4 : (biUnionEquivSigma I hIdisj).symm ⟨i, loc i x⟩ =
        ⟨(loc i x).val, hmem⟩ := by
      simpa using h3.symm
    exact h4
  unfold glueBlocks
  dsimp only
  rw [Equiv.trans_apply, Equiv.trans_apply]
  rw [Equiv.sumCompl_symm_apply_of_pos hxJall]
  rw [Equiv.sumCongr_apply]
  simp only [Sum.map_inl]
  change (Equiv.sumCompl (fun y : α => y ∈ Iall)) (Sum.inl (eJall ⟨x.val, hxJall⟩)) =
    (loc i x).val
  rw [heJall, Equiv.sumCompl_apply_inl]

lemma glueBlocks_apply_not_mem {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
    (J I : ι → Finset α)
    (hJdisj : ∀ i j : ι, i ≠ j → Disjoint (J i) (J j))
    (hIdisj : ∀ i j : ι, i ≠ j → Disjoint (I i) (I j))
    (loc : (i : ι) → ({x : α // x ∈ J i} ≃ {y : α // y ∈ I i}))
    (comp : {x : α // x ∉ (Finset.univ : Finset ι).biUnion J} ≃
      {y : α // y ∉ (Finset.univ : Finset ι).biUnion I})
    (x : {x : α // x ∉ (Finset.univ : Finset ι).biUnion J}) :
    glueBlocks J I hJdisj hIdisj loc comp x.val = (comp x).val := by
  classical
  let Jall := (Finset.univ : Finset ι).biUnion J
  let Iall := (Finset.univ : Finset ι).biUnion I
  have hxneg : ¬ x.val ∈ Jall := by
    dsimp [Jall]
    exact x.property
  let eJall : {x : α // x ∈ Jall} ≃ {y : α // y ∈ Iall} :=
    (biUnionEquivSigma J hJdisj).trans
      ((Equiv.sigmaCongrRight loc).trans (biUnionEquivSigma I hIdisj).symm)
  unfold glueBlocks
  dsimp only
  rw [Equiv.trans_apply, Equiv.trans_apply]
  rw [Equiv.sumCompl_symm_apply_of_neg hxneg]
  rw [Equiv.sumCongr_apply]
  simp only [Sum.map_inr]
  rw [Equiv.sumCompl_apply_inr]

noncomputable def restrictLocal {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
    (J I : ι → Finset α) (π : Equiv.Perm α)
    (hπ : ∀ i : ι, (J i).image π = I i) (i : ι) :
    {x : α // x ∈ J i} ≃ {y : α // y ∈ I i} where
  toFun x := ⟨π x.val, by
    have hx : π x.val ∈ (J i).image π :=
      Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩
    rwa [hπ i] at hx⟩
  invFun y := ⟨π.symm y.val, by
    have hy : y.val ∈ (J i).image π := by rw [hπ i]; exact y.property
    rcases Finset.mem_image.mp hy with ⟨x, hxJ, hxπ⟩
    have hsymm : π.symm y.val = x := by
      rw [← hxπ, Equiv.symm_apply_apply]
    exact hsymm ▸ hxJ⟩
  left_inv x := Subtype.ext (π.symm_apply_apply x.val)
  right_inv y := Subtype.ext (π.apply_symm_apply y.val)

noncomputable def restrictComp {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
    (J I : ι → Finset α) (π : Equiv.Perm α)
    (hπ : ∀ i : ι, (J i).image π = I i) :
    {x : α // x ∉ (Finset.univ : Finset ι).biUnion J} ≃
      {y : α // y ∉ (Finset.univ : Finset ι).biUnion I} where
  toFun x := ⟨π x.val, by
    intro hmem
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨i, _, hi⟩
    have hi' : π x.val ∈ (J i).image π := by rwa [hπ i]
    rcases Finset.mem_image.mp hi' with ⟨a, haJ, haπ⟩
    have hax : a = x.val := π.injective haπ
    have hxmem : x.val ∈ (Finset.univ : Finset ι).biUnion J := by
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ _, hax ▸ haJ⟩
    exact x.property hxmem⟩
  invFun y := ⟨π.symm y.val, by
    intro hmem
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨i, _, hi⟩
    have hyI : π (π.symm y.val) ∈ (J i).image π := by
      rw [Finset.mem_image]
      exact ⟨π.symm y.val, hi, rfl⟩
    rw [π.apply_symm_apply] at hyI
    rw [hπ i] at hyI
    have hyIall : y.val ∈ (Finset.univ : Finset ι).biUnion I := by
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ _, hyI⟩
    exact y.property hyIall⟩
  left_inv x := Subtype.ext (π.symm_apply_apply x.val)
  right_inv y := Subtype.ext (π.apply_symm_apply y.val)

lemma glueBlocks_image {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
    (J I : ι → Finset α)
    (hJdisj : ∀ i j : ι, i ≠ j → Disjoint (J i) (J j))
    (hIdisj : ∀ i j : ι, i ≠ j → Disjoint (I i) (I j))
    (loc : (i : ι) → ({x : α // x ∈ J i} ≃ {y : α // y ∈ I i}))
    (comp : {x : α // x ∉ (Finset.univ : Finset ι).biUnion J} ≃
      {y : α // y ∉ (Finset.univ : Finset ι).biUnion I})
    (i : ι) :
    (J i).image (glueBlocks J I hJdisj hIdisj loc comp) = I i := by
  classical
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hxJ, rfl⟩
    let xs : {x : α // x ∈ J i} := ⟨x, hxJ⟩
    have hval := glueBlocks_apply_mem J I hJdisj hIdisj loc comp i xs
    have : glueBlocks J I hJdisj hIdisj loc comp x = (loc i xs).val := by
      simpa [xs] using hval
    rw [this]
    exact (loc i xs).property
  · intro hy
    let ysub : {y : α // y ∈ I i} := ⟨y, hy⟩
    let xs : {x : α // x ∈ J i} := (loc i).symm ysub
    refine ⟨xs.val, xs.property, ?_⟩
    have hval := glueBlocks_apply_mem J I hJdisj hIdisj loc comp i xs
    rw [hval]
    exact congrArg Subtype.val ((loc i).apply_symm_apply ysub)

noncomputable def permFiberEquiv {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
    (J I : ι → Finset α)
    (hJdisj : ∀ i j : ι, i ≠ j → Disjoint (J i) (J j))
    (hIdisj : ∀ i j : ι, i ≠ j → Disjoint (I i) (I j))
    (_hcard : ∀ i : ι, (J i).card = (I i).card) :
    {π : Equiv.Perm α // ∀ i : ι, (J i).image π = I i} ≃
      ((i : ι) → ({x : α // x ∈ J i} ≃ {y : α // y ∈ I i})) ×
        ({x : α // x ∉ (Finset.univ : Finset ι).biUnion J} ≃
          {y : α // y ∉ (Finset.univ : Finset ι).biUnion I}) where
  toFun π :=
    ⟨fun i => restrictLocal J I π.val π.property i, restrictComp J I π.val π.property⟩
  invFun lc :=
    ⟨glueBlocks J I hJdisj hIdisj lc.1 lc.2,
      fun i => glueBlocks_image J I hJdisj hIdisj lc.1 lc.2 i⟩
  left_inv π := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    by_cases hx : x ∈ (Finset.univ : Finset ι).biUnion J
    · rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨i, _, hxi⟩
      let xs : {x : α // x ∈ J i} := ⟨x, hxi⟩
      have h1 := glueBlocks_apply_mem J I hJdisj hIdisj
        (fun j => restrictLocal J I π.val π.property j)
        (restrictComp J I π.val π.property) i xs
      simpa [xs, restrictLocal] using h1
    · let xc : {x : α // x ∉ (Finset.univ : Finset ι).biUnion J} := ⟨x, hx⟩
      have h1 := glueBlocks_apply_not_mem J I hJdisj hIdisj
        (fun j => restrictLocal J I π.val π.property j)
        (restrictComp J I π.val π.property) xc
      simpa [xc, restrictComp] using h1
  right_inv lc := by
    rcases lc with ⟨loc, comp⟩
    apply Prod.ext
    · funext i
      apply Equiv.ext
      intro x
      apply Subtype.ext
      exact glueBlocks_apply_mem J I hJdisj hIdisj loc comp i x
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      exact glueBlocks_apply_not_mem J I hJdisj hIdisj loc comp x

noncomputable def subsetPermEquiv {n : ℕ}
    {J I : Finset (Fin n)} {u : ℕ} (hJ : J.card = u) (hI : I.card = u) :
    ({x : Fin n // x ∈ J} ≃ {y : Fin n // y ∈ I}) ≃ Equiv.Perm (Fin u) where
  toFun f := (Finset.equivFinOfCardEq hJ).symm.trans
    (f.trans (Finset.equivFinOfCardEq hI))
  invFun σ := (Finset.equivFinOfCardEq hJ).trans
    (σ.trans (Finset.equivFinOfCardEq hI).symm)
  left_inv f := by
    ext x
    simp [Equiv.trans_apply]
  right_inv σ := by
    ext x
    simp [Equiv.trans_apply]

lemma subsetPermSum_eq {n : ℕ}
    {J I : Finset (Fin n)} {u : ℕ} (hJ : J.card = u) (hI : I.card = u)
    (w a : Fin n → ℝ) (f : {x : Fin n // x ∈ J} ≃ {y : Fin n // y ∈ I}) :
    (∑ x : {x : Fin n // x ∈ J}, w x.val * a (f x).val) =
      permSum (subseqU w u J) (subseqU a u I) (subsetPermEquiv hJ hI f) := by
  classical
  let eJ : Fin u ≃ {x : Fin n // x ∈ J} := (Finset.equivFinOfCardEq hJ).symm
  let eI : {y : Fin n // y ∈ I} ≃ Fin u := Finset.equivFinOfCardEq hI
  have hw : ∀ k : Fin u, subseqU w u J k = w (eJ k).val := by
    intro k
    unfold subseqU
    rw [dif_pos hJ]
  have ha : ∀ k : Fin u, subseqU a u I k = a (eI.symm k).val := by
    intro k
    unfold subseqU
    rw [dif_pos hI]
  rw [← Equiv.sum_comp eJ (fun x : {x : Fin n // x ∈ J} => w x.val * a (f x).val)]
  unfold permSum
  apply Finset.sum_congr rfl
  intro k _
  rw [hw k, ha ((subsetPermEquiv hJ hI f) k)]
  simp [subsetPermEquiv, eJ, eI]

noncomputable def locPermEquiv {n : ℕ} {m : ℕ}
    (u : Fin m → ℕ) (J I : Fin m → Finset (Fin n))
    (hJ : ∀ i, (J i).card = u i) (hI : ∀ i, (I i).card = u i) :
    ((i : Fin m) → ({x : Fin n // x ∈ J i} ≃ {y : Fin n // y ∈ I i})) ≃
      ((i : Fin m) → Equiv.Perm (Fin (u i))) :=
  Equiv.piCongrRight (fun i => subsetPermEquiv (hJ i) (hI i))

lemma sumLoc_eq_permSum {n : ℕ} {m : ℕ}
    (u : Fin m → ℕ) (J I : Fin m → Finset (Fin n))
    (hJ : ∀ i, (J i).card = u i) (hI : ∀ i, (I i).card = u i)
    (w a : Fin n → ℝ)
    (loc : (i : Fin m) → ({x : Fin n // x ∈ J i} ≃ {y : Fin n // y ∈ I i})) :
    (∑ i : Fin m, ∑ x : {x : Fin n // x ∈ J i}, w x.val * a ((loc i) x).val) =
      ∑ i : Fin m, permSum (subseqU w (u i) (J i)) (subseqU a (u i) (I i))
        ((locPermEquiv u J I hJ hI loc) i) := by
  apply Finset.sum_congr rfl
  intro i _
  have h := subsetPermSum_eq (hJ i) (hI i) w a (loc i)
  simpa [locPermEquiv] using h

lemma sumDist_permSumDist_prob_eq_count {n : ℕ}
    {m : ℕ} (_hm : 0 < m) (u : Fin m → ℕ) (J I : Fin m → Finset (Fin n))
    (hJ : ∀ i, (J i).card = u i) (hI : ∀ i, (I i).card = u i)
    (w a : Fin n → ℝ) (x : ℝ) :
    (FinDist.sumDist (fun i : Fin m => permSumDist (u i)
      (subseqU w (u i) (J i)) (subseqU a (u i) (I i)))).prob x =
      ((Finset.univ.filter fun loc :
        ((i : Fin m) → ({x : Fin n // x ∈ J i} ≃ {y : Fin n // y ∈ I i})) =>
          (∑ i : Fin m, ∑ z : {z : Fin n // z ∈ J i},
            w z.val * a ((loc i) z).val) = x).card : ℝ) /
        (∏ i : Fin m, (Nat.factorial (u i) : ℝ)) := by
  classical
  let Loc := (i : Fin m) → ({x : Fin n // x ∈ J i} ≃ {y : Fin n // y ∈ I i})
  let locSum : Loc → ℝ := fun loc =>
    ∑ i : Fin m, ∑ z : {z : Fin n // z ∈ J i}, w z.val * a ((loc i) z).val
  let eLoc : Loc ≃ ((i : Fin m) → Equiv.Perm (Fin (u i))) :=
    locPermEquiv u J I hJ hI
  have hprob := FinDist.sumDist_uniformMapDist_prob (m := m)
    (α := fun i : Fin m => Equiv.Perm (Fin (u i)))
    (hcard := fun i => card_perm_pos (u i))
    (fun i (σ : Equiv.Perm (Fin (u i))) =>
      permSum (subseqU w (u i) (J i)) (subseqU a (u i) (I i)) σ) x
  have hcard : (Finset.univ.filter fun loc : Loc => locSum loc = x).card =
      (Finset.univ.filter fun σ : (i : Fin m) → Equiv.Perm (Fin (u i)) =>
        (∑ i : Fin m, permSum (subseqU w (u i) (J i))
          (subseqU a (u i) (I i)) (σ i)) = x).card := by
    refine Finset.card_bij (fun loc _ => eLoc loc) ?_ ?_ ?_
    · intro loc hloc
      rw [Finset.mem_filter] at hloc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← sumLoc_eq_permSum u J I hJ hI w a loc]
      exact hloc.2
    · intro a1 _ a2 _ h
      exact eLoc.injective h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨eLoc.symm σ, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [show locSum (eLoc.symm σ) =
        ∑ i : Fin m, permSum (subseqU w (u i) (J i))
          (subseqU a (u i) (I i)) (σ i) from by
        rw [show locSum (eLoc.symm σ) =
          ∑ i : Fin m, permSum (subseqU w (u i) (J i))
            (subseqU a (u i) (I i)) ((locPermEquiv u J I hJ hI (eLoc.symm σ)) i) from
          sumLoc_eq_permSum u J I hJ hI w a (eLoc.symm σ)]
        simp [eLoc]]
      exact hσ.2
  have hden : (∏ i : Fin m, (Fintype.card (Equiv.Perm (Fin (u i))) : ℝ)) =
      ∏ i : Fin m, (Nat.factorial (u i) : ℝ) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.card_perm, Fintype.card_fin]
  have hlhs : (FinDist.sumDist (fun i : Fin m => permSumDist (u i)
      (subseqU w (u i) (J i)) (subseqU a (u i) (I i)))).prob x =
      (FinDist.sumDist (fun i : Fin m =>
        uniformMapDist (card_perm_pos (u i))
          (fun σ : Equiv.Perm (Fin (u i)) =>
            permSum (subseqU w (u i) (J i)) (subseqU a (u i) (I i)) σ))).prob x := rfl
  rw [hlhs, hprob, hcard, hden]

lemma sum_univ_eq_filter_add {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    (∑ x : α, f x) = (∑ x ∈ (Finset.univ : Finset α).filter p, f x) +
      (∑ x ∈ (Finset.univ : Finset α).filter fun x => ¬ p x, f x) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) p f]

lemma permSum_glueBlocks_eq {n m : ℕ} (J I : Fin m → Finset (Fin n))
    (hJdisj : ∀ i j : Fin m, i ≠ j → Disjoint (J i) (J j))
    (hIdisj : ∀ i j : Fin m, i ≠ j → Disjoint (I i) (I j))
    (loc : (i : Fin m) → ({x : Fin n // x ∈ J i} ≃ {y : Fin n // y ∈ I i}))
    (comp : {x : Fin n // x ∉ (Finset.univ : Finset (Fin m)).biUnion J} ≃
      {y : Fin n // y ∉ (Finset.univ : Finset (Fin m)).biUnion I})
    (w a : Fin n → ℝ) :
    permSum w a (glueBlocks J I hJdisj hIdisj loc comp) =
      (∑ i : Fin m, ∑ x ∈ J i,
        if h : x ∈ J i then w x * a ((loc i ⟨x, h⟩).val) else 0) +
      (∑ x ∈ (Finset.univ : Finset (Fin n)) \
          ((Finset.univ : Finset (Fin m)).biUnion J),
        if h : x ∉ (Finset.univ : Finset (Fin m)).biUnion J then
          w x * a ((comp ⟨x, h⟩).val) else 0) := by
  classical
  let π := glueBlocks J I hJdisj hIdisj loc comp
  let S := (Finset.univ : Finset (Fin m)).biUnion J
  let g : Fin n → ℝ := fun x => w x * a (π x)
  have hpair : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint J := by
    intro i _ j _ hij
    exact hJdisj i j hij
  change (∑ x : Fin n, g x) =
    (∑ i : Fin m, ∑ x ∈ J i,
      if h : x ∈ J i then w x * a ((loc i ⟨x, h⟩).val) else 0) +
    (∑ x ∈ (Finset.univ : Finset (Fin n)) \ S,
      if h : x ∉ S then w x * a ((comp ⟨x, h⟩).val) else 0)
  calc (∑ x : Fin n, g x)
      = (∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x => x ∈ S), g x) +
          (∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x => ¬ x ∈ S), g x) :=
        sum_univ_eq_filter_add (fun x : Fin n => x ∈ S) g
    _ = (∑ x ∈ S, g x) + (∑ x ∈ (Finset.univ : Finset (Fin n)) \ S, g x) := by
        congr 1
        · congr 1
          ext x
          simp [S]
        · congr 1
          ext x
          simp
    _ = (∑ i : Fin m, ∑ x ∈ J i, g x) +
          (∑ x ∈ (Finset.univ : Finset (Fin n)) \ S, g x) := by
        rw [Finset.sum_biUnion (f := g) hpair]
    _ = (∑ i : Fin m, ∑ x ∈ J i,
          if h : x ∈ J i then w x * a ((loc i ⟨x, h⟩).val) else 0) +
        (∑ x ∈ (Finset.univ : Finset (Fin n)) \ S,
          if h : x ∉ S then w x * a ((comp ⟨x, h⟩).val) else 0) := by
        congr 1
        · apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro x hx
          rw [dif_pos hx]
          have hglue : π x = (loc i ⟨x, hx⟩).val := by
            dsimp [π]
            exact glueBlocks_apply_mem J I hJdisj hIdisj loc comp i ⟨x, hx⟩
          simp [g, hglue]
        · apply Finset.sum_congr rfl
          intro x hx
          have hxnot : x ∉ S := by
            rw [Finset.mem_sdiff] at hx
            exact hx.2
          rw [dif_pos hxnot]
          have hglue : π x = (comp ⟨x, hxnot⟩).val := by
            dsimp [π]
            exact glueBlocks_apply_not_mem J I hJdisj hIdisj loc comp ⟨x, hxnot⟩
          simp [g, hglue]

lemma card_loc_eq_prod_factorial {n m : ℕ} {u : Fin m → ℕ} (J I : Fin m → Finset (Fin n))
    (hJ : ∀ i, (J i).card = u i) (hI : ∀ i, (I i).card = u i) :
    Fintype.card ((i : Fin m) → ({x : Fin n // x ∈ J i} ≃ {y : Fin n // y ∈ I i})) =
      ∏ i : Fin m, Nat.factorial (u i) := by
  classical
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  have hcardJ : Fintype.card {x : Fin n // x ∈ J i} = u i := by
    simp [hJ i]
  have hcardI : Fintype.card {y : Fin n // y ∈ I i} = u i := by
    simp [hI i]
  have heq : Fintype.card {x : Fin n // x ∈ J i} =
      Fintype.card {y : Fin n // y ∈ I i} := hcardJ.trans hcardI.symm
  have h := Fintype.card_equiv (Fintype.equivOfCardEq heq)
  rw [h, hcardJ]

lemma locSum_eq_locFinset {n m : ℕ} (u : Fin m → ℕ) (J I : Fin m → Finset (Fin n))
    (_hJ : ∀ i, (J i).card = u i) (_hI : ∀ i, (I i).card = u i)
    (w a : Fin n → ℝ)
    (loc : (i : Fin m) → ({x : Fin n // x ∈ J i} ≃ {y : Fin n // y ∈ I i})) :
    (∑ i : Fin m, ∑ z : {z : Fin n // z ∈ J i},
        w z.val * a ((loc i z).val)) =
      ∑ i : Fin m, ∑ x ∈ J i,
        if h : x ∈ J i then w x * a ((loc i ⟨x, h⟩).val) else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  refine Finset.sum_bij (fun z _ => z.val) ?_ ?_ ?_ ?_
  · intro z _
    exact z.property
  · intro z1 _ z2 _ h
    exact Subtype.ext h
  · intro x hx
    refine ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
  · intro z _
    rw [dif_pos z.property]

lemma compSum_eq_compFinset {n m : ℕ} (J I : Fin m → Finset (Fin n))
    (comp : {x : Fin n // x ∉ (Finset.univ : Finset (Fin m)).biUnion J} ≃
      {y : Fin n // y ∉ (Finset.univ : Finset (Fin m)).biUnion I})
    (w a : Fin n → ℝ) :
    (∑ z : {z : Fin n // z ∉ (Finset.univ : Finset (Fin m)).biUnion J},
        w z.val * a ((comp z).val)) =
      ∑ x ∈ (Finset.univ : Finset (Fin n)) \
          ((Finset.univ : Finset (Fin m)).biUnion J),
        if h : x ∉ (Finset.univ : Finset (Fin m)).biUnion J then
          w x * a ((comp ⟨x, h⟩).val) else 0 := by
  classical
  refine Finset.sum_bij (fun z _ => z.val) ?_ ?_ ?_ ?_
  · intro z _
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, z.property⟩
  · intro z1 _ z2 _ h
    exact Subtype.ext h
  · intro x hx
    rw [Finset.mem_sdiff] at hx
    refine ⟨⟨x, hx.2⟩, Finset.mem_univ _, rfl⟩
  · intro z _
    rw [dif_pos z.property]

lemma card_fiber_target_le {n m : ℕ} (hm : 0 < m) (u : Fin m → ℕ)
    (J I : Fin m → Finset (Fin n))
    (hJdisj : ∀ i j : Fin m, i ≠ j → Disjoint (J i) (J j))
    (hIdisj : ∀ i j : Fin m, i ≠ j → Disjoint (I i) (I j))
    (hJcard : ∀ i, (J i).card = u i) (hIcard : ∀ i, (I i).card = u i)
    (w a : Fin n → ℝ) (x : ℝ) :
    ((Fintype.card {π : Equiv.Perm (Fin n) //
        permSum w a π = x ∧ ∀ i, (J i).image π = I i} : ℝ) ≤
      (Fintype.card {π : Equiv.Perm (Fin n) //
        ∀ i, (J i).image π = I i} : ℝ) *
      (FinDist.sumDist (fun i : Fin m =>
        permSumDist (u i) (subseqU w (u i) (J i))
          (subseqU a (u i) (I i)))).Q) := by
  classical
  let Loc := (i : Fin m) → ({x : Fin n // x ∈ J i} ≃ {y : Fin n // y ∈ I i})
  let Comp := {x : Fin n // x ∉ (Finset.univ : Finset (Fin m)).biUnion J} ≃
    {y : Fin n // y ∉ (Finset.univ : Finset (Fin m)).biUnion I}
  let FiberSub := {π : Equiv.Perm (Fin n) // ∀ i, (J i).image π = I i}
  let TSub := {π : Equiv.Perm (Fin n) //
    permSum w a π = x ∧ ∀ i, (J i).image π = I i}
  let q : ℝ := (FinDist.sumDist (fun i : Fin m =>
    permSumDist (u i) (subseqU w (u i) (J i))
      (subseqU a (u i) (I i)))).Q
  let e : FiberSub ≃ Loc × Comp :=
    permFiberEquiv J I hJdisj hIdisj
      (fun i => (hJcard i).trans (hIcard i).symm)
  let P : Loc × Comp → Prop := fun lc => permSum w a (e.symm lc).val = x
  let eT : TSub ≃ {lc : Loc × Comp // P lc} :=
    { toFun := fun π =>
        ⟨e ⟨π.val, π.property.2⟩, by
          dsimp [P]
          have h := e.symm_apply_apply ⟨π.val, π.property.2⟩
          rw [h]
          exact π.property.1⟩
      invFun := fun lc =>
        ⟨(e.symm lc.val).val,
          ⟨lc.property, (e.symm lc.val).property⟩⟩
      left_inv := fun π => by
        apply Subtype.ext
        change (e.symm (e ⟨π.val, π.property.2⟩)).val = π.val
        simp
      right_inv := fun lc => by
        apply Subtype.ext
        simp }
  have hcardT : Fintype.card TSub = ((Finset.univ : Finset (Loc × Comp)).filter P).card := by
    rw [Fintype.card_congr eT]
    exact (FinDist.card_filter_eq_subtype (p := P)).symm
  let F : Finset (Loc × Comp) := (Finset.univ : Finset (Loc × Comp)).filter P
  have hFsplit : F.card = ∑ b : Comp,
      ((Finset.univ : Finset Loc).filter fun loc => P (loc, b)).card := by
    calc F.card = ∑ b : Comp, (F.filter fun lc : Loc × Comp => lc.2 = b).card := by
          have h := Finset.card_eq_sum_card_fiberwise
            (s := F) (t := (Finset.univ : Finset Comp))
            (f := fun lc : Loc × Comp => lc.2)
            (fun lc _ => Finset.mem_univ lc.2)
          simpa using h
      _ = ∑ b : Comp,
          ((Finset.univ : Finset Loc).filter fun loc => P (loc, b)).card := by
          apply Finset.sum_congr rfl
          intro b _
          have hfib : F.filter (fun lc : Loc × Comp => lc.2 = b) =
              (Finset.univ : Finset (Loc × Comp)).filter
                (fun lc => P lc ∧ lc.2 = b) := by
            dsimp [F]
            rw [Finset.filter_filter]
          rw [hfib]
          refine Finset.card_bij (fun lc _ => lc.1) ?_ ?_ ?_
          · intro lc hlc
            rw [Finset.mem_filter] at hlc ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            rcases lc with ⟨a, b'⟩
            have hb' : b' = b := hlc.2.2
            have hP : P (a, b') := hlc.2.1
            simpa [hb'] using hP
          · intro lc1 hlc1 lc2 hlc2 h
            rw [Finset.mem_filter] at hlc1 hlc2
            exact Prod.ext h (hlc1.2.2.trans hlc2.2.2.symm)
          · intro loc hloc
            rw [Finset.mem_filter] at hloc
            refine ⟨(loc, b), ?_, rfl⟩
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hloc.2, rfl⟩
  have hlocNat := card_loc_eq_prod_factorial (u := u) J I hJcard hIcard
  have hlocFact : (Fintype.card Loc : ℝ) = ∏ i : Fin m, (Nat.factorial (u i) : ℝ) := by
    dsimp [Loc]
    exact_mod_cast hlocNat
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    exact FinDist.Q_nonneg _
  have hperb : ∀ b : Comp,
      ((((Finset.univ : Finset Loc).filter fun loc => P (loc, b)).card : ℝ) ≤
        (Fintype.card Loc : ℝ) * q) := by
    intro b
    let locSum : Loc → ℝ := fun loc =>
      ∑ i : Fin m, ∑ z : {z : Fin n // z ∈ J i},
        w z.val * a ((loc i z).val)
    let compSum : Comp → ℝ := fun comp =>
      ∑ z : {z : Fin n // z ∉ (Finset.univ : Finset (Fin m)).biUnion J},
        w z.val * a ((comp z).val)
    have hPiff : ∀ loc : Loc, P (loc, b) ↔ locSum loc = x - compSum b := by
      intro loc
      dsimp [P]
      have hval : (e.symm (loc, b)).val =
          glueBlocks J I hJdisj hIdisj loc b := rfl
      rw [hval, permSum_glueBlocks_eq J I hJdisj hIdisj loc b w a,
        ← locSum_eq_locFinset u J I hJcard hIcard w a loc,
        ← compSum_eq_compFinset J I b w a]
      constructor
      · intro h
        linarith
      · intro h
        linarith
    have hfilterEq : (Finset.univ : Finset Loc).filter (fun loc => P (loc, b)) =
        (Finset.univ : Finset Loc).filter
          (fun loc => locSum loc = x - compSum b) := by
      apply Finset.filter_congr
      intro loc _
      exact hPiff loc
    let Y : FinDist := FinDist.sumDist (fun i : Fin m =>
      permSumDist (u i) (subseqU w (u i) (J i))
        (subseqU a (u i) (I i)))
    have hprob := sumDist_permSumDist_prob_eq_count (n := n) (m := m) hm
      u J I hJcard hIcard w a (x - compSum b)
    have hQle : Y.prob (x - compSum b) ≤ q := by
      dsimp [Y, q]
      exact FinDist.prob_le_Q _ _
    have hprob' : Y.prob (x - compSum b) =
        ((((Finset.univ : Finset Loc).filter
          (fun loc => locSum loc = x - compSum b)).card : ℝ) /
          ∏ i : Fin m, (Nat.factorial (u i) : ℝ)) := by
      dsimp [Y]
      exact hprob
    rw [hprob'] at hQle
    have hprodpos : (0 : ℝ) < ∏ i : Fin m, (Nat.factorial (u i) : ℝ) := by
      apply Finset.prod_pos
      intro i _
      exact_mod_cast Nat.factorial_pos (u i)
    have hle' : (((Finset.univ : Finset Loc).filter
        (fun loc => locSum loc = x - compSum b)).card : ℝ) ≤
        (∏ i : Fin m, (Nat.factorial (u i) : ℝ)) * q := by
      rw [div_le_iff₀ hprodpos] at hQle
      nlinarith
    calc ((((Finset.univ : Finset Loc).filter (fun loc => P (loc, b))).card : ℝ))
        = (((Finset.univ : Finset Loc).filter
            (fun loc => locSum loc = x - compSum b)).card : ℝ) := by rw [hfilterEq]
      _ ≤ (∏ i : Fin m, (Nat.factorial (u i) : ℝ)) * q := hle'
      _ = (Fintype.card Loc : ℝ) * q := by rw [hlocFact]
  have hFsplitR : (F.card : ℝ) = ∑ b : Comp,
      (((Finset.univ : Finset Loc).filter fun loc => P (loc, b)).card : ℝ) := by
    rw [hFsplit]
    push_cast
    rfl
  have hFle : (F.card : ℝ) ≤
      ∑ b : Comp, (Fintype.card Loc : ℝ) * q := by
    rw [hFsplitR]
    exact Finset.sum_le_sum (fun b _ => hperb b)
  have hcard_prod : Fintype.card (Loc × Comp) =
      Fintype.card Loc * Fintype.card Comp := Fintype.card_prod Loc Comp
  have hmain : (Fintype.card TSub : ℝ) ≤ (Fintype.card FiberSub : ℝ) * q := by
    calc (Fintype.card TSub : ℝ) = (F.card : ℝ) := by rw [hcardT]
      _ ≤ (Fintype.card Comp : ℝ) * ((Fintype.card Loc : ℝ) * q) := by
          refine le_trans hFle ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((Fintype.card Loc : ℝ) * (Fintype.card Comp : ℝ)) * q := by ring
      _ = (Fintype.card (Loc × Comp) : ℝ) * q := by
          rw [hcard_prod]
          push_cast
          ring
      _ = (Fintype.card FiberSub : ℝ) * q := by
          have hcard := Fintype.card_congr e
          rw [hcard]
  exact hmain

lemma permAtomProb_le_avg_sumDistQ {n m : ℕ} (hm : 0 < m) (u : Fin m → ℕ)
    (J : Fin m → Finset (Fin n))
    (hJdisj : ∀ i j : Fin m, i ≠ j → Disjoint (J i) (J j))
    (hJcard : ∀ i, (J i).card = u i)
    (w a : Fin n → ℝ) (x : ℝ) :
    permAtomProb w a x ≤
      (1 / (Nat.factorial n : ℝ)) *
        ∑ π : Equiv.Perm (Fin n),
          (FinDist.sumDist (fun i : Fin m =>
            permSumDist (u i) (subseqU w (u i) (J i))
              (subseqU a (u i) ((J i).image π)))).Q := by
  classical
  let img : Equiv.Perm (Fin n) → (Fin m → Finset (Fin n)) :=
    fun π i => (J i).image π
  let q : (Fin m → Finset (Fin n)) → ℝ := fun I =>
    (FinDist.sumDist (fun i : Fin m =>
      permSumDist (u i) (subseqU w (u i) (J i))
        (subseqU a (u i) (I i)))).Q
  let ImgSet : Finset (Fin m → Finset (Fin n)) :=
    (Finset.univ : Finset (Equiv.Perm (Fin n))).image img
  let T : Finset (Equiv.Perm (Fin n)) :=
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π => permSum w a π = x
  have hfiber : ∀ I ∈ ImgSet,
      ((T.filter fun π => img π = I).card : ℝ) ≤
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          fun π => img π = I).card : ℝ) * q I := by
    intro I hI
    rcases Finset.mem_image.mp hI with ⟨π0, _, hπ0⟩
    have hIdisj : ∀ i j : Fin m, i ≠ j → Disjoint (I i) (I j) := by
      intro i j hij
      rw [← hπ0]
      rw [Finset.disjoint_left]
      intro y hyi hyj
      dsimp [img] at hyi hyj
      rcases Finset.mem_image.mp hyi with ⟨x, hxi, rfl⟩
      rcases Finset.mem_image.mp hyj with ⟨x', hxj, hx'⟩
      have hxeq : x' = x := π0.injective hx'
      exact Finset.disjoint_left.mp (hJdisj i j hij) hxi (hxeq ▸ hxj)
    have hIcard : ∀ i, (I i).card = u i := by
      intro i
      rw [← hπ0]
      dsimp [img]
      rw [Finset.card_image_of_injective _ π0.injective, hJcard i]
    have hbound := card_fiber_target_le hm u J I hJdisj hIdisj hJcard hIcard w a x
    have hleft : ((T.filter fun π => img π = I).card : ℝ) =
        (Fintype.card {π : Equiv.Perm (Fin n) //
          permSum w a π = x ∧ ∀ i, (J i).image π = I i} : ℝ) := by
      have hfilter : T.filter (fun π => img π = I) =
          (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun π => permSum w a π = x ∧ ∀ i, (J i).image π = I i) := by
        ext π
        simp [T, img, funext_iff]
      rw [hfilter]
      exact_mod_cast (FinDist.card_filter_eq_subtype
        (p := fun π : Equiv.Perm (Fin n) =>
          permSum w a π = x ∧ ∀ i, (J i).image π = I i))
    have hright : (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          fun π => img π = I).card : ℝ) =
        (Fintype.card {π : Equiv.Perm (Fin n) //
          ∀ i, (J i).image π = I i} : ℝ) := by
      have hfilter : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun π => img π = I) =
          (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun π : Equiv.Perm (Fin n) => ∀ i, (J i).image π = I i) := by
        ext π
        simp [img, funext_iff]
      rw [hfilter]
      exact_mod_cast (FinDist.card_filter_eq_subtype
        (p := fun π : Equiv.Perm (Fin n) => ∀ i, (J i).image π = I i))
    rw [hleft, hright]
    dsimp [q]
    exact hbound
  let mapsTo : Set.MapsTo img
      ↑(Finset.univ : Finset (Equiv.Perm (Fin n))) ↑ImgSet := by
    intro π hπ
    dsimp [ImgSet]
    exact Finset.mem_image.mpr ⟨π, hπ, rfl⟩
  let mapsToT : Set.MapsTo img
      ↑T ↑ImgSet := by
    intro π hπ
    exact mapsTo (x := π) (Finset.mem_univ π)
  have hTsplit : T.card = ∑ I ∈ ImgSet,
      (T.filter fun π => img π = I).card :=
    Finset.card_eq_sum_card_fiberwise mapsToT
  have hTle : (T.card : ℝ) ≤
      ∑ I ∈ ImgSet,
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          fun π => img π = I).card : ℝ) * q I := by
    rw [hTsplit]
    push_cast
    exact Finset.sum_le_sum (fun I hI => hfiber I hI)
  have hsumR : (∑ I ∈ ImgSet,
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          fun π => img π = I).card : ℝ) * q I) =
      ∑ π : Equiv.Perm (Fin n), q (img π) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s :=
      (Finset.univ : Finset (Equiv.Perm (Fin n)))) (t := ImgSet)
      (g := img) (h := mapsTo) (f := fun π => q (img π))
    rw [← hfib]
    apply Finset.sum_congr rfl
    intro I hI
    have hconst : (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => img π = I), q (img π)) =
        ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => img π = I), q I := by
      apply Finset.sum_congr rfl
      intro π hπ
      rw [(Finset.mem_filter.mp hπ).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hmain : (T.card : ℝ) ≤ ∑ π : Equiv.Perm (Fin n), q (img π) := by
    rw [← hsumR]
    exact hTle
  have hfacpos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  unfold permAtomProb
  rw [div_le_iff₀ hfacpos]
  have hrhs_eq : (1 / (Nat.factorial n : ℝ)) *
      (∑ π : Equiv.Perm (Fin n),
        (FinDist.sumDist (fun i : Fin m =>
          permSumDist (u i) (subseqU w (u i) (J i))
            (subseqU a (u i) ((J i).image π)))).Q) * (Nat.factorial n : ℝ) =
      ∑ π : Equiv.Perm (Fin n), q (img π) := by
    dsimp [q, img]
    field_simp [hfacpos.ne']
  rw [hrhs_eq]
  exact hmain

lemma four_pow_eq_two_pow_sq (d : ℕ) :
    ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
      calc ((2 : ℝ) ^ (d + 1)) ^ 2 = (((2 : ℝ) ^ d) * 2) ^ 2 := by
            rw [pow_succ (2 : ℝ) d]
        _ = (((2 : ℝ) ^ d) ^ 2) * 4 := by ring
        _ = (4 : ℝ) ^ d * 4 := by rw [ih]
        _ = (4 : ℝ) ^ (d + 1) := by rw [pow_succ]

lemma sum_pow_four_range (N : ℕ) :
    (∑ d ∈ Finset.range (N + 1), (4 : ℝ) ^ d) ≤
      (4 / 3 : ℝ) * (4 : ℝ) ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hpow : (4 : ℝ) ^ (N + 1) = 4 * (4 : ℝ) ^ N := by
        rw [pow_succ]
        ring
      rw [hpow]
      have hrhs : (4 / 3 : ℝ) * (4 * (4 : ℝ) ^ N) =
          (4 / 3 : ℝ) * (4 : ℝ) ^ N + 4 * (4 : ℝ) ^ N := by ring
      rw [hrhs]
      linarith

lemma one_tenth_pow_ten (n : ℕ) :
    (((n : ℝ) ^ (1 / 10 : ℝ)) ^ 10) = (n : ℝ) := by
  let x := (n : ℝ) ^ (1 / 10 : ℝ)
  have hmul := Real.rpow_mul (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)) (1 / 10 : ℝ) 10
  rw [show (1 / 10 : ℝ) * 10 = 1 by norm_num, Real.rpow_one] at hmul
  simpa [x] using hmul.symm

lemma one_tenth_pow_five_eq_sqrt (n : ℕ) :
    (((n : ℝ) ^ (1 / 10 : ℝ)) ^ 5) = Real.sqrt (n : ℝ) := by
  let x := (n : ℝ) ^ (1 / 10 : ℝ)
  have hmul := Real.rpow_mul (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)) (1 / 10 : ℝ) 5
  rw [show (1 / 10 : ℝ) * 5 = 1 / 2 by norm_num] at hmul
  rw [Real.sqrt_eq_rpow]
  simpa [x] using hmul.symm

lemma one_tenth_sq_ge (n : ℕ) (hn : 140000 ≤ n) :
    ((32 : ℝ) / 3) ≤ ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 := by
  let x := (n : ℝ) ^ (1 / 10 : ℝ)
  have hxnn : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hpow : ((32 : ℝ) / 3) ^ 5 ≤ (x ^ 2) ^ 5 := by
    have hnum : ((32 : ℝ) / 3) ^ 5 ≤ (140000 : ℝ) := by norm_num
    have hnR : (140000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hxpow : (x ^ 2) ^ 5 = (n : ℝ) := by
      calc (x ^ 2) ^ 5 = x ^ (2 * 5) := (pow_mul x 2 5).symm
        _ = x ^ 10 := by rw [show 2 * 5 = 10 by norm_num]
        _ = (n : ℝ) := one_tenth_pow_ten n
    rw [hxpow]
    linarith
  have h1 : ((32 : ℝ) / 3) ^ (5 : ℝ) ≤ (x ^ 2) ^ (5 : ℝ) := by
    simpa using hpow
  exact (Real.rpow_le_rpow_iff (by positivity) (sq_nonneg x)
    (by norm_num : (0 : ℝ) < 5)).mp h1

lemma one_tenth_discard_ineq (n : ℕ) (hn : 140000 ≤ n) :
    (4 / 3 : ℝ) * ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 3 ≤
      (1 / 8 : ℝ) * Real.sqrt (n : ℝ) := by
  let x := (n : ℝ) ^ (1 / 10 : ℝ)
  have hxnn : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h32 := one_tenth_sq_ge n hn
  have hmul := mul_le_mul_of_nonneg_right h32 (pow_nonneg hxnn 3)
  rw [← one_tenth_pow_five_eq_sqrt n]
  calc (4 / 3 : ℝ) * x ^ 3 = (1 / 8 : ℝ) * (((32 : ℝ) / 3) * x ^ 3) := by ring
    _ ≤ (1 / 8 : ℝ) * x ^ 5 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 8)
        calc ((32 : ℝ) / 3) * x ^ 3 ≤ x ^ 2 * x ^ 3 := hmul
          _ = x ^ 5 := by
              rw [← pow_add]

lemma dyadic_small_sum_bound {n : ℕ} (hn : 140000 ≤ n) (w : Fin n → ℝ)
    (T : ℕ) (hT : T = Nat.floor ((n : ℝ) ^ (1 / 10 : ℝ))) :
    (∑ d ∈ (dyadicD w).filter (fun d => (dyadicJ w d).card < T),
      (dyadicM w d : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3)) ≤
      (1 / 8 : ℝ) * Real.sqrt (n : ℝ) := by
  classical
  let x := (n : ℝ) ^ (1 / 10 : ℝ)
  have hxnn : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hTle : (T : ℝ) ≤ x := by
    rw [hT]
    exact Nat.floor_le hxnn
  let D0 := (dyadicD w).filter (fun d => (dyadicJ w d).card < T)
  let f : ℕ → ℝ := fun d =>
    (dyadicM w d : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3)
  change (∑ d ∈ D0, f d) ≤ (1 / 8 : ℝ) * Real.sqrt (n : ℝ)
  have hterm : ∀ d ∈ D0, f d ≤ x * (4 : ℝ) ^ d := by
    intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨hdD, hult⟩ := hd
    have hm1 : 1 ≤ dyadicM w d := ((mem_dyadicD w d).mp hdD).2.2
    have hucard : (dyadicJ w d).card = dyadicM w d * 2 ^ d :=
      dyadicJ_card w hdD
    have hulp : ((dyadicJ w d).card : ℝ) < x := by
      have h1 : ((dyadicJ w d).card : ℝ) < (T : ℝ) := by exact_mod_cast hult
      exact lt_of_lt_of_le h1 hTle
    have hpow2_cast : (((2 ^ d : ℕ) : ℝ)) = (2 : ℝ) ^ d := by
      push_cast
      rfl
    have hpow_le : (2 : ℝ) ^ d ≤ ((dyadicJ w d).card : ℝ) := by
      rw [hucard]
      have hm1R : (1 : ℝ) ≤ (dyadicM w d : ℝ) := by exact_mod_cast hm1
      have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr hm1R) hpow_nn]
    have hsq : ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d := four_pow_eq_two_pow_sq d
    have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ d := by positivity
    have hterm_eq : f d = ((dyadicJ w d).card : ℝ) * (4 : ℝ) ^ d := by
      dsimp [f]
      rw [hpow2_cast]
      have hcube : ((2 : ℝ) ^ d) ^ 3 = (2 : ℝ) ^ d * (4 : ℝ) ^ d := by
        calc ((2 : ℝ) ^ d) ^ 3 = ((2 : ℝ) ^ d) * ((2 : ℝ) ^ d) ^ 2 := by ring
          _ = (2 : ℝ) ^ d * (4 : ℝ) ^ d := by rw [hsq]
      rw [hcube]
      have hmr : (dyadicM w d : ℝ) * (2 : ℝ) ^ d =
          ((dyadicJ w d).card : ℝ) := by
        rw [hucard]
        push_cast
        ring
      rw [← mul_assoc, hmr]
    rw [hterm_eq]
    exact mul_le_mul_of_nonneg_right (le_of_lt hulp) h4pos
  by_cases hne : D0.Nonempty
  · let dmax := D0.max' hne
    have hdmaxmem : dmax ∈ D0 := D0.max'_mem hne
    have hdmaxD : dmax ∈ dyadicD w := (Finset.mem_filter.mp hdmaxmem).1
    have hultmax : (dyadicJ w dmax).card < T := (Finset.mem_filter.mp hdmaxmem).2
    have hm1max : 1 ≤ dyadicM w dmax := ((mem_dyadicD w dmax).mp hdmaxD).2.2
    have hucardmax : (dyadicJ w dmax).card = dyadicM w dmax * 2 ^ dmax :=
      dyadicJ_card w hdmaxD
    have h2max_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ dmax := by positivity
    have h2max_lt : (2 : ℝ) ^ dmax < x := by
      have hpow_cast : (((2 ^ dmax : ℕ) : ℝ)) = (2 : ℝ) ^ dmax := by
        push_cast; rfl
      have hleu : (2 : ℝ) ^ dmax ≤ ((dyadicJ w dmax).card : ℝ) := by
        rw [hucardmax]
        have hm1R : (1 : ℝ) ≤ (dyadicM w dmax : ℝ) := by exact_mod_cast hm1max
        have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ dmax := by positivity
        have hcast : ((dyadicM w dmax * 2 ^ dmax : ℕ) : ℝ) =
            (dyadicM w dmax : ℝ) * (2 : ℝ) ^ dmax := by
          push_cast
          rfl
        rw [hcast]
        nlinarith [mul_nonneg (sub_nonneg.mpr hm1R) hpow_nn]
      have hultR : ((dyadicJ w dmax).card : ℝ) < x := by
        have h1 : ((dyadicJ w dmax).card : ℝ) < (T : ℝ) := by exact_mod_cast hultmax
        exact lt_of_lt_of_le h1 hTle
      exact lt_of_le_of_lt hleu hultR
    have h4max_lt : (4 : ℝ) ^ dmax < x ^ 2 := by
      rw [← four_pow_eq_two_pow_sq dmax]
      have h := pow_lt_pow_left₀ h2max_lt h2max_nonneg (by norm_num : (2 : ℕ) ≠ 0)
      simpa using h
    have hsum_le_geom : (∑ d ∈ D0, (4 : ℝ) ^ d) ≤
        (4 / 3 : ℝ) * (4 : ℝ) ^ dmax := by
      have hsub : D0 ⊆ Finset.range (dmax + 1) := by
        intro d hd
        rw [Finset.mem_range]
        have hle : d ≤ dmax := Finset.le_max' D0 d hd
        omega
      have hnonneg : ∀ d ∈ Finset.range (dmax + 1), d ∉ D0 →
          (0 : ℝ) ≤ (4 : ℝ) ^ d := by
        intro d _ _; positivity
      calc (∑ d ∈ D0, (4 : ℝ) ^ d)
          ≤ ∑ d ∈ Finset.range (dmax + 1), (4 : ℝ) ^ d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
        _ ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ dmax := sum_pow_four_range dmax
    have hbig_le : (∑ d ∈ D0, f d) ≤ (4 / 3 : ℝ) * x ^ 3 := by
      calc (∑ d ∈ D0, f d)
          ≤ ∑ d ∈ D0, x * (4 : ℝ) ^ d :=
            Finset.sum_le_sum (fun d hd => hterm d hd)
        _ = x * (∑ d ∈ D0, (4 : ℝ) ^ d) := by rw [Finset.mul_sum]
        _ ≤ x * ((4 / 3 : ℝ) * (4 : ℝ) ^ dmax) :=
            mul_le_mul_of_nonneg_left hsum_le_geom hxnn
        _ ≤ x * ((4 / 3 : ℝ) * x ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ hxnn
            apply mul_le_mul_of_nonneg_left (le_of_lt h4max_lt)
            positivity
        _ = (4 / 3 : ℝ) * x ^ 3 := by ring
    exact le_trans hbig_le (one_tenth_discard_ineq n hn)
  · have hD0empty : D0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hD0empty]
    simp only [Finset.sum_empty]
    have : (0 : ℝ) ≤ (1 / 8 : ℝ) * Real.sqrt (n : ℝ) := by positivity
    exact this

lemma dyadic_trimmed_weight_bound {n : ℕ} (w : Fin n → ℝ) (hn : 140000 ≤ n)
    (hM : 0 < multisetM w)
    (hk : Real.sqrt (n : ℝ) < (n : ℝ) - (maxMult w : ℝ)) :
    let T := Nat.floor ((n : ℝ) ^ (1 / 10 : ℝ))
    let S := (dyadicD w).filter fun d => T ≤ (dyadicJ w d).card
    S.Nonempty ∧
      (1 / 4 : ℝ) * multisetM w <
        ∑ d ∈ S, (dyadicM w d : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3) := by
  classical
  let T := Nat.floor ((n : ℝ) ^ (1 / 10 : ℝ))
  let D := dyadicD w
  let S := D.filter (fun d => T ≤ (dyadicJ w d).card)
  let D0 := D.filter (fun d => (dyadicJ w d).card < T)
  let f : ℕ → ℝ := fun d =>
    (dyadicM w d : ℝ) * (((2 ^ d : ℕ) : ℝ) ^ 3)
  have hsubM : Real.sqrt (n : ℝ) < multisetM w := by
    have h1 : (n : ℝ) - (maxMult w : ℝ) ≤ multisetM w :=
      sub_maxMult_le_multisetM (by omega : 1 ≤ n) w
    linarith
  have hsmall := dyadic_small_sum_bound hn w T rfl
  have hsmall' : (∑ d ∈ D0, f d) ≤ (1 / 8 : ℝ) * multisetM w := by
    have h1 : (1 / 8 : ℝ) * Real.sqrt (n : ℝ) ≤
        (1 / 8 : ℝ) * multisetM w := by
      apply mul_le_mul_of_nonneg_left (le_of_lt hsubM)
      norm_num
    exact le_trans hsmall h1
  have hpart : (∑ d ∈ S, f d) + (∑ d ∈ D0, f d) = ∑ d ∈ D, f d := by
    have h := Finset.sum_filter_add_sum_filter_not D
      (fun d => T ≤ (dyadicJ w d).card) f
    have hD0eq : D.filter (fun d => ¬ T ≤ (dyadicJ w d).card) = D0 := by
      apply Finset.filter_congr
      intro d _
      omega
    rw [hD0eq] at h
    exact h
  have htotal := dyadic_weight_bound w hM
  have hSgt : (1 / 4 : ℝ) * multisetM w < ∑ d ∈ S, f d := by
    have hMpos : (0 : ℝ) < (1 / 4 : ℝ) * multisetM w := by positivity
    linarith
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : (∑ d ∈ S, f d) = 0 := by simp [h]
    have hMpos : (0 : ℝ) < (1 / 4 : ℝ) * multisetM w := by positivity
    linarith
  refine ⟨hSne, ?_⟩
  simpa [T, S, f] using hSgt

lemma sumDist_Q_le_C0_aggFun {m : ℕ} (hm : 1 ≤ m) (Y : Fin m → FinDist)
    (hQhalf : ∀ i, (Y i).Q ≤ 1 / 2)
    (Z : Fin m → ℝ) (hZpos : ∀ i, 0 < Z i) (hQleZ : ∀ i, (Y i).Q ≤ Z i) :
    (FinDist.sumDist Y).Q ≤
      (2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2))) *
        aggFun (Finset.univ : Finset (Fin m)) Z := by
  classical
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let C0 : ℝ := 2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2))
  have hC0pos : 0 < C0 := by
    dsimp [C0]
    positivity
  have hren := theorem_target1_discrete_renyi_epi hm Y hQhalf
  have hQpos : ∀ i, 0 < (Y i).Q := fun i => (Y i).Q_pos
  have hSpos : 0 < ∑ i : Fin m, ((Y i).Q) ^ (-2 : ℤ) := by
    apply Finset.sum_pos
    · intro i _
      rw [FinDist.zpow_neg_two_eq (ne_of_gt (hQpos i))]
      exact div_pos one_pos (pow_pos (hQpos i) 2)
    · exact Finset.univ_nonempty
  have hZpowpos : 0 < ∑ i : Fin m, 1 / (Z i) ^ 2 := by
    apply Finset.sum_pos
    · intro i _
      have := hZpos i
      exact div_pos one_pos (pow_pos this 2)
    · exact Finset.univ_nonempty
  have hsumle : (∑ i : Fin m, 1 / (Z i) ^ 2) ≤
      ∑ i : Fin m, ((Y i).Q) ^ (-2 : ℤ) := by
    apply Finset.sum_le_sum
    intro i _
    rw [FinDist.zpow_neg_two_eq (ne_of_gt (hQpos i))]
    have hqle := hQleZ i
    have hsq : ((Y i).Q) ^ 2 ≤ (Z i) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt (hQpos i)) hqle 2
    exact one_div_le_one_div_of_le (pow_pos (hQpos i) 2) hsq
  have hsqrtle : Real.sqrt (∑ i : Fin m, 1 / (Z i) ^ 2) ≤
      Real.sqrt (∑ i : Fin m, ((Y i).Q) ^ (-2 : ℤ)) :=
    Real.sqrt_le_sqrt hsumle
  have hsqrtZpos : 0 < Real.sqrt (∑ i : Fin m, 1 / (Z i) ^ 2) :=
    Real.sqrt_pos.mpr hZpowpos
  have h1 : C0 / Real.sqrt (∑ i : Fin m, ((Y i).Q) ^ (-2 : ℤ)) ≤
      C0 / Real.sqrt (∑ i : Fin m, 1 / (Z i) ^ 2) :=
    div_le_div_of_nonneg_left (le_of_lt hC0pos) hsqrtZpos hsqrtle
  have hagg : aggFun (Finset.univ : Finset (Fin m)) Z =
      C0 / C0 / Real.sqrt (∑ i : Fin m, 1 / (Z i) ^ 2) := by
    unfold aggFun
    field_simp [hC0pos.ne']
  have h2 : C0 / Real.sqrt (∑ i : Fin m, 1 / (Z i) ^ 2) =
      C0 * aggFun (Finset.univ : Finset (Fin m)) Z := by
    rw [hagg]
    field_simp [hC0pos.ne']
  rw [h2] at h1
  exact le_trans hren h1

lemma card_perm_image_eq {n u : ℕ} (J I : Finset (Fin n))
    (hJ : J.card = u) (hI : I.card = u) :
    Fintype.card {π : Equiv.Perm (Fin n) // J.image π = I} =
      Nat.factorial u * Nat.factorial (n - u) := by
  classical
  let J1 : Unit → Finset (Fin n) := fun _ => J
  let I1 : Unit → Finset (Fin n) := fun _ => I
  have hJdisj : ∀ i j : Unit, i ≠ j → Disjoint (J1 i) (J1 j) := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  have hIdisj : ∀ i j : Unit, i ≠ j → Disjoint (I1 i) (I1 j) := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  let e := permFiberEquiv J1 I1 hJdisj hIdisj (fun _ => hJ.trans hI.symm)
  have hcardJ : Fintype.card {x : Fin n // x ∈ J} = u := by
    simp [hJ]
  have hcardI : Fintype.card {y : Fin n // y ∈ I} = u := by
    simp [hI]
  have hcardJE : Fintype.card ({x : Fin n // x ∈ J} ≃ {y : Fin n // y ∈ I}) =
      Nat.factorial u := by
    have heq : Fintype.card {x : Fin n // x ∈ J} =
        Fintype.card {y : Fin n // y ∈ I} := hcardJ.trans hcardI.symm
    have h := Fintype.card_equiv (Fintype.equivOfCardEq heq)
    rw [h, hcardJ]
  have hLoc : Fintype.card
      ((i : Unit) → ({x : Fin n // x ∈ J} ≃ {y : Fin n // y ∈ I})) =
      Nat.factorial u := by
    rw [Fintype.card_pi]
    simpa using hcardJE
  have hcompdom : Fintype.card {x : Fin n // x ∉ J} = n - u := by
    have h := Fintype.card_subtype_compl (p := fun x : Fin n => x ∈ J)
    rw [h, Fintype.card_fin, hcardJ]
  have hcompdomI : Fintype.card {y : Fin n // y ∉ I} = n - u := by
    have h := Fintype.card_subtype_compl (p := fun y : Fin n => y ∈ I)
    rw [h, Fintype.card_fin, hcardI]
  have hComp : Fintype.card
      ({x : Fin n // x ∉ J} ≃ {y : Fin n // y ∉ I}) =
      Nat.factorial (n - u) := by
    have heq : Fintype.card {x : Fin n // x ∉ J} =
        Fintype.card {y : Fin n // y ∉ I} := hcompdom.trans hcompdomI.symm
    have h := Fintype.card_equiv (Fintype.equivOfCardEq heq)
    rw [h, hcompdom]
  have hFiberUnit : Fintype.card
      ({π : Equiv.Perm (Fin n) // ∀ i : Unit, (J1 i).image π = I1 i}) =
      Nat.factorial u * Nat.factorial (n - u) := by
    have hcardprod := Fintype.card_congr e
    rw [hcardprod, Fintype.card_prod, hLoc]
    have hbj : (Finset.univ : Finset Unit).biUnion J1 = J := by
      ext x
      simp [J1]
    have hbi : (Finset.univ : Finset Unit).biUnion I1 = I := by
      ext x
      simp [I1]
    rw [hbj, hbi, hComp]
  have hEq : Fintype.card
      ({π : Equiv.Perm (Fin n) // ∀ i : Unit, (J1 i).image π = I1 i}) =
      Fintype.card {π : Equiv.Perm (Fin n) // J.image π = I} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun π => by
      constructor
      · intro h
        exact h ()
      · intro h i
        exact h)
  rw [← hEq]
  exact hFiberUnit

lemma avg_perm_image_eq_avg_subset {n u : ℕ} (J : Finset (Fin n))
    (hJ : J.card = u) (F : Finset (Fin n) → ℝ) :
    (1 / (Nat.factorial n : ℝ)) *
      (∑ π : Equiv.Perm (Fin n), F (J.image π)) =
    (1 / (Nat.choose n u : ℝ)) *
      (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard u, F I) := by
  classical
  let S := (Finset.univ : Finset (Fin n)).powersetCard u
  have hmap : Set.MapsTo (fun π : Equiv.Perm (Fin n) => J.image π)
      ↑(Finset.univ : Finset (Equiv.Perm (Fin n))) ↑S := by
    intro π _
    change J.image π ∈ (Finset.univ : Finset (Fin n)).powersetCard u
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ π.injective, hJ]
  have hfibercard : ∀ I ∈ S,
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        fun π : Equiv.Perm (Fin n) => J.image π = I).card =
        Nat.factorial u * Nat.factorial (n - u) := by
    intro I hI
    have hIcard : I.card = u := (Finset.mem_powersetCard.mp hI).2
    have h := card_perm_image_eq J I hJ hIcard
    have h2 : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        fun π : Equiv.Perm (Fin n) => J.image π = I).card =
        Fintype.card {π : Equiv.Perm (Fin n) // J.image π = I} :=
      FinDist.card_filter_eq_subtype (p := fun π : Equiv.Perm (Fin n) => J.image π = I)
    rw [h2, h]
  have hsumF : (∑ π : Equiv.Perm (Fin n), F (J.image π)) =
      ∑ I ∈ S,
        ((Nat.factorial u : ℝ) * (Nat.factorial (n - u) : ℝ)) * F I := by
    rw [← Finset.sum_fiberwise_of_maps_to (s :=
      (Finset.univ : Finset (Equiv.Perm (Fin n)))) (t := S)
      (g := fun π : Equiv.Perm (Fin n) => J.image π) (h := hmap)
      (f := fun π : Equiv.Perm (Fin n) => F (J.image π))]
    apply Finset.sum_congr rfl
    intro I hI
    have hconst : (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π : Equiv.Perm (Fin n) => J.image π = I), F (J.image π)) =
        ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π : Equiv.Perm (Fin n) => J.image π = I), F I := by
      apply Finset.sum_congr rfl
      intro π hπ
      rw [(Finset.mem_filter.mp hπ).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hcardR : (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        fun π : Equiv.Perm (Fin n) => J.image π = I).card : ℝ) =
        (Nat.factorial u : ℝ) * (Nat.factorial (n - u) : ℝ) := by
      rw [hfibercard I hI]
      push_cast
      ring
    rw [hcardR]
  have hu_le_n : u ≤ n := by
    rw [← hJ]
    calc J.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ J
      _ = n := by simp
  have hchoose : (Nat.choose n u : ℝ) *
      (Nat.factorial u : ℝ) * (Nat.factorial (n - u) : ℝ) =
      (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hu_le_n
  have hfacpos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hchpos : (0 : ℝ) < (Nat.choose n u : ℝ) := by
    exact_mod_cast Nat.choose_pos hu_le_n
  have hfacupos : (0 : ℝ) < (Nat.factorial u : ℝ) := by
    exact_mod_cast Nat.factorial_pos u
  have hfacnupos : (0 : ℝ) < (Nat.factorial (n - u) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n - u)
  rw [hsumF]
  change (1 / (Nat.factorial n : ℝ)) *
      (∑ I ∈ S, ((Nat.factorial u : ℝ) * (Nat.factorial (n - u) : ℝ)) * F I) =
    (1 / (Nat.choose n u : ℝ)) * (∑ I ∈ S, F I)
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  have hcoef : (1 / (Nat.factorial n : ℝ)) *
      ((Nat.factorial u : ℝ) * (Nat.factorial (n - u) : ℝ)) =
      1 / (Nat.choose n u : ℝ) := by
    field_simp [hfacpos.ne', hchpos.ne', hfacupos.ne', hfacnupos.ne']
    nlinarith [hchoose]
  calc (1 / (Nat.factorial n : ℝ)) *
        (((Nat.factorial u : ℝ) * (Nat.factorial (n - u) : ℝ)) * F I)
      = ((1 / (Nat.factorial n : ℝ)) *
          ((Nat.factorial u : ℝ) * (Nat.factorial (n - u) : ℝ))) * F I := by ring
    _ = (1 / (Nat.choose n u : ℝ)) * F I := by rw [hcoef]

lemma dyadic_subseqU_two_values {n d u : ℕ} (w : Fin n → ℝ)
    (hd : d ∈ dyadicD w) (hJ : (dyadicJ w d).card = u) :
    ∃ i j : Fin u, subseqU w u (dyadicJ w d) i ≠
      subseqU w u (dyadicJ w d) j := by
  classical
  obtain ⟨B0, proj, hproj, hB, hB0inj⟩ := exists_dyadic_proj w hd hJ
  have hdD := (mem_dyadicD w d).mp hd
  have hd1 : 1 ≤ d := hdD.2.1
  have hmpos : 0 < dyadicM w d := hdD.2.2
  have hpow2 : 2 ≤ 2 ^ d := by
    have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) hd1
    simpa using h
  let b0 : Fin (2 ^ d) := ⟨0, by omega⟩
  let b1 : Fin (2 ^ d) := ⟨1, by omega⟩
  have hb01 : b0 ≠ b1 := by
    intro h
    have := congrArg Fin.val h
    simp [b0, b1] at this
  have hf0pos : 0 < ((Finset.univ : Finset (Fin u)).filter
      fun k => proj k = b0).card := by
    rw [hproj b0]
    exact hmpos
  have hf1pos : 0 < ((Finset.univ : Finset (Fin u)).filter
      fun k => proj k = b1).card := by
    rw [hproj b1]
    exact hmpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hf0pos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hf1pos
  refine ⟨i, j, ?_⟩
  intro hEq
  rw [Finset.mem_filter] at hi hj
  have hB0eq : B0 (proj i) = B0 (proj j) := by
    rw [← hB i, ← hB j]
    exact hEq
  have hprojEq : proj i = proj j := hB0inj hB0eq
  exact hb01 (hi.2.symm.trans (hprojEq.trans hj.2))

lemma pow_ten_rpow_one_tenth (a : ℝ) (ha : 0 ≤ a) :
    ((a ^ 10) ^ ((1 : ℝ) / 10)) = a := by
  have hmul := Real.rpow_mul ha (10 : ℝ) (1 / 10 : ℝ)
  rw [show (10 : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at hmul
  have h10 : a ^ (10 : ℝ) = a ^ 10 := Real.rpow_natCast a 10
  rw [h10] at hmul
  exact hmul.symm

lemma floor_ge_half_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    x / 2 ≤ (Nat.floor x : ℝ) := by
  have h := Nat.lt_floor_add_one x
  linarith

lemma aggFun_const_div_sqrt_sum {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (L : ℝ) (hL : 0 < L) :
    aggFun (Finset.univ : Finset (Fin m)) (fun i => L / Real.sqrt (w i)) =
      L / Real.sqrt (∑ i : Fin m, w i) := by
  classical
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hterm : ∀ i : Fin m,
      1 / (L / Real.sqrt (w i)) ^ 2 = w i / L ^ 2 := by
    intro i
    have hwi := hw i
    have hsq : (Real.sqrt (w i)) ^ 2 = w i := Real.sq_sqrt (le_of_lt hwi)
    have hsqrtne : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr hwi).ne'
    field_simp [hL.ne', hsqrtne]
    nlinarith [hsq]
  have hsum : (∑ i : Fin m, 1 / (L / Real.sqrt (w i)) ^ 2) =
      (∑ i : Fin m, w i) / L ^ 2 := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [← Finset.sum_div]
  unfold aggFun
  rw [hsum]
  have hsumw_pos : 0 < ∑ i : Fin m, w i :=
    Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hsqrtw_pos : 0 < Real.sqrt (∑ i : Fin m, w i) :=
    Real.sqrt_pos.mpr hsumw_pos
  have hsqrt_div : Real.sqrt ((∑ i : Fin m, w i) / L ^ 2) =
      Real.sqrt (∑ i : Fin m, w i) / L := by
    rw [Real.sqrt_div hsumw_pos.le, Real.sqrt_sq hL.le]
  rw [hsqrt_div]
  field_simp [hL.ne', hsqrtw_pos.ne']

lemma exists_nat_rpow_ge_const {δ A : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → A ≤ (n : ℝ) ^ δ := by
  by_cases hA0 : A = 0
  · subst A
    exact ⟨1, by omega, fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) δ⟩
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    let c := A ^ (1 / δ)
    have hcpos : 0 < c := Real.rpow_pos_of_pos hApos _
    let N : ℕ := max 1 (Nat.ceil c)
    have hN1 : 1 ≤ N := le_max_left _ _
    refine ⟨N, hN1, ?_⟩
    intro n hn
    have hnc : c ≤ (n : ℝ) := by
      have hceil : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
      have hceil_le : (Nat.ceil c : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (le_max_right 1 (Nat.ceil c))
      have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpow : c ^ δ ≤ (n : ℝ) ^ δ :=
      Real.rpow_le_rpow (le_of_lt hcpos) hnc (le_of_lt hδ)
    have hcδ : c ^ δ = A := by
      dsimp [c]
      rw [← Real.rpow_mul (le_of_lt hApos)]
      have : (1 / δ) * δ = 1 := by field_simp [hδ.ne']
      rw [this, Real.rpow_one]
    rwa [hcδ] at hpow

lemma exists_nat_rpow_ge_mul_log {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n → C * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
  let s : ℝ := δ / 2
  have hs : 0 < s := by dsimp [s]; linarith
  let A : ℝ := C / s
  have hApos : 0 < A := div_pos hC hs
  let c : ℝ := A ^ (1 / s)
  have hcpos : 0 < c := Real.rpow_pos_of_pos hApos _
  let N : ℕ := max 1 (Nat.ceil c)
  have hN1 : 1 ≤ N := le_max_left _ _
  refine ⟨N, hN1, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_trans hN1 hn)
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnc : c ≤ (n : ℝ) := by
    have hceil : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
    have hceil_le : (Nat.ceil c : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_max_right 1 (Nat.ceil c))
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow_ge : A ≤ (n : ℝ) ^ s := by
    have hpow : c ^ s ≤ (n : ℝ) ^ s :=
      Real.rpow_le_rpow (le_of_lt hcpos) hnc (le_of_lt hs)
    have hcs : c ^ s = A := by
      dsimp [c]
      rw [← Real.rpow_mul (le_of_lt hApos)]
      have : (1 / s) * s = 1 := by field_simp [hs.ne']
      rw [this, Real.rpow_one]
    rwa [hcs] at hpow
  have hlog := Real.log_le_rpow_div (le_of_lt hnpos) hs
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hC)
  have hAeq : C * ((n : ℝ) ^ s / s) = A * (n : ℝ) ^ s := by
    dsimp [A]
    field_simp [hs.ne']
  rw [hAeq] at hmul
  have hstep : A * (n : ℝ) ^ s ≤ (n : ℝ) ^ s * (n : ℝ) ^ s := by
    have hnsnn : 0 ≤ (n : ℝ) ^ s := Real.rpow_nonneg (le_of_lt hnpos) s
    exact mul_le_mul_of_nonneg_right hpow_ge hnsnn
  have hprod : (n : ℝ) ^ δ = (n : ℝ) ^ s * (n : ℝ) ^ s := by
    have hss : δ = s + s := by dsimp [s]; ring
    rw [hss, Real.rpow_add hnpos]
  linarith

end

end PermAnticoncentration
