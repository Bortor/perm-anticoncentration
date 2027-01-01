module

public import PermAnticoncentration.Defs
public import PermAnticoncentration.DNPTV_Inverse
public import PermAnticoncentration.GapSzemerediTrotter

@[expose] public section

open scoped BigOperators
open scoped Classical

namespace PermAnticoncentration

noncomputable section

/-- Specialization of the proved permutation inverse theorem (`DNPTV_Inverse.lean`) at `ε = 1/100`. -/
theorem dnptv_inverse_prod :
    ∃ (R : ℕ) (C1 : ℝ) (N1 : ℕ), 0 < C1 ∧
      ∀ (n : ℕ), N1 ≤ n →
        ∀ (w v : Fin n → ℝ) (x : ℝ),
          (n : ℝ) ^ (-(5 : ℝ) / 2) ≤ permAtomProb w v x →
          ∃ (r : ℕ) (Q : ProperSymGAP r),
            r ≤ R ∧
            (Q.toFinset.card : ℝ) ≤ C1 * (permAtomProb w v x)⁻¹ * (n : ℝ) ^ (-(r : ℝ) / 2) ∧
            (99 : ℝ) / 100 * (n : ℝ) ^ 4 ≤ (quadCount w v Q.toFinset : ℝ) := by
  have h99 : ((99 : ℝ) / 100) = 1 - (1 : ℝ) / 100 := by norm_num
  simpa only [h99] using
    dnptv_inverse_prod_eps_proved ((1 : ℝ) / 100) (by norm_num) (by norm_num)

/-- Cardinality of a fiber over the first coordinate of a finset of pairs. -/
private lemma card_filter_fst_eq {n : ℕ} (S : Finset (Fin n × Fin n)) (i : Fin n) :
    (S.filter fun p : Fin n × Fin n => p.1 = i).card =
      ((Finset.univ : Finset (Fin n)).filter fun j => (i, j) ∈ S).card := by
  classical
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hpi : p.1 = i := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases p with ⟨a, b⟩
    dsimp only at hpi ⊢
    rw [← hpi]
    exact hpS
  · intro p1 hp1 p2 hp2 heq
    have h1 : p1.1 = i := (Finset.mem_filter.mp hp1).2
    have h2 : p2.1 = i := (Finset.mem_filter.mp hp2).2
    rcases p1 with ⟨a1, b1⟩
    rcases p2 with ⟨a2, b2⟩
    dsimp only at h1 h2 heq
    have ha : a1 = a2 := h1.trans h2.symm
    exact Prod.ext ha heq
  · intro j hj
    have hjS : (i, j) ∈ S := by
      have := (Finset.mem_filter.mp hj).2
      exact this
    refine ⟨(i, j), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨hjS, rfl⟩

/-- Telescoping sum of consecutive `Fin`-indexed differences. -/
private lemma sum_fin_sub_telescope {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℝ) :
    (∑ t : Fin (m - 1), (u ⟨t.1 + 1, by have := t.2; omega⟩ -
      u ⟨t.1, by have := t.2; omega⟩)) =
      u ⟨m - 1, by omega⟩ - u ⟨0, by omega⟩ := by
  classical
  let F : ℕ → ℝ := fun k => if h : k < m then u ⟨k, h⟩ else 0
  have hterm : ∀ t : Fin (m - 1),
      u ⟨t.1 + 1, by have := t.2; omega⟩ - u ⟨t.1, by have := t.2; omega⟩ =
        F (t.1 + 1) - F t.1 := by
    intro t
    have ht1 : t.1 + 1 < m := by have := t.2; omega
    have ht0 : t.1 < m := by have := t.2; omega
    simp [F, ht1, ht0]
  calc
    (∑ t : Fin (m - 1), (u ⟨t.1 + 1, by have := t.2; omega⟩ -
        u ⟨t.1, by have := t.2; omega⟩))
        = ∑ t : Fin (m - 1), (F (t.1 + 1) - F t.1) := by
          apply Finset.sum_congr rfl
          intro t ht
          exact hterm t
    _ = ∑ t ∈ Finset.range (m - 1), (F (t + 1) - F t) := by
          exact (Finset.sum_range (f := fun k : ℕ => F (k + 1) - F k)).symm
    _ = F (m - 1) - F 0 := by
          exact Finset.sum_range_sub (f := F) (n := m - 1)
    _ = u ⟨m - 1, by omega⟩ - u ⟨0, by omega⟩ := by
          have hm1 : m - 1 < m := by omega
          have h0 : 0 < m := by omega
          simp [F, hm1, h0]

/-- Upper bound for the number of zero-product quadruples. -/
private lemma quadCount_zero_le {n : ℕ} (w v : Fin n → ℝ)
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

/-- Denseness cannot hold when the support is contained in `{0}`. -/
private lemma not_dense_zero {n : ℕ} (w v : Fin n → ℝ)
    (hw : Function.Injective w) (hv : Function.Injective v) (hn : 201 ≤ n) :
    ¬ ((99 : ℝ) / 100 * (n : ℝ) ^ 4 ≤
      (quadCount w v ({0} : Finset ℝ) : ℝ)) := by
  intro hd
  have hle := quadCount_zero_le w v hw hv
  have hle_real : (quadCount w v ({0} : Finset ℝ) : ℝ) ≤ 2 * (n : ℝ) ^ 3 := by
    have hcast : ((quadCount w v ({0} : Finset ℝ) : ℕ) : ℝ) ≤
        ((2 * n ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast hle
    push_cast at hcast
    exact hcast
  have hnR : (201 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn3pos : 0 < (n : ℝ) ^ 3 := by
    have hnposR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact pow_pos hnposR 3
  have hlin : (0 : ℝ) < (99 : ℝ) / 100 * (n : ℝ) - 2 := by linarith
  have hprod : 0 < (n : ℝ) ^ 3 * ((99 : ℝ) / 100 * (n : ℝ) - 2) :=
    mul_pos hn3pos hlin
  have hexpand : (n : ℝ) ^ 3 * ((99 : ℝ) / 100 * (n : ℝ) - 2) =
      (99 : ℝ) / 100 * (n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 3 := by ring
  rw [hexpand] at hprod
  linarith

/-- The permutation atom probability is bounded by `1`. -/
private lemma permAtomProb_le_one {n : ℕ} (w v : Fin n → ℝ) (x : ℝ) :
    permAtomProb w v x ≤ 1 := by
  classical
  unfold permAtomProb
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      fun π => permSum w v π = x).card ≤ Nat.factorial n := by
    calc ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          fun π => permSum w v π = x).card
        ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card :=
            Finset.card_filter_le _ _
      _ = Nat.factorial n := by
            simp [Finset.card_univ, Fintype.card_perm]
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  rw [div_le_one hfact_pos]
  exact_mod_cast hcard

/-- Rank-1 GAP density lower bound (Anchor-Subtraction + Telescoping Gap Lemma). -/
theorem lemma_rank1_gap_density
    {n : ℕ} (hn : 25 ≤ n)
    (w v : Fin n → ℝ) (hw : Function.Injective w) (hv : Function.Injective v)
    (g : ℝ) (hg : g ≠ 0) (L : ℕ) (_hL : 1 ≤ L)
    (Q : Finset ℝ)
    (hQ : ∀ y : ℝ, y ∈ Q ↔ ∃ m : ℤ, |m| ≤ (L : ℤ) ∧ y = (m : ℝ) * g)
    (hdense : (99 : ℝ) / 100 * (n : ℝ) ^ 4 ≤ (quadCount w v Q : ℝ)) :
    (12 : ℝ) / 100 * (n : ℝ) ^ 2 ≤ (L : ℝ) := by
  classical
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨N2, hN2⟩ : ∃ N2 : ℕ, N2 = n ^ 2 := ⟨n ^ 2, rfl⟩
  have hN2pos : 0 < N2 := by
    rw [hN2, pow_two]
    have hn0 : n ≠ 0 := by omega
    exact Nat.pos_of_ne_zero (Nat.mul_ne_zero hn0 hn0)
  -- Step 1: rescaling by |g|
  have hGpos : 0 < |g| := abs_pos.mpr hg
  have hGne : |g| ≠ 0 := ne_of_gt hGpos
  let w' : Fin n → ℝ := fun i => w i / |g|
  have hw'_inj : Function.Injective w' := by
    intro i j hij
    apply hw
    have h1 : w' i * |g| = w' j * |g| := by rw [hij]
    have h2 : w' i * |g| = w i := by
      dsimp [w']
      exact div_mul_cancel₀ _ hGne
    have h3 : w' j * |g| = w j := by
      dsimp [w']
      exact div_mul_cancel₀ _ hGne
    rw [h2, h3] at h1
    exact h1
  have hquad_scale : ∀ (i j k l : Fin n),
      quadProd w v (i, j, k, l) = |g| * ((w' i - w' j) * (v k - v l)) := by
    intro i j k l
    have hi : w i = w' i * |g| := by
      dsimp [w']
      exact (div_mul_cancel₀ _ hGne).symm
    have hj : w j = w' j * |g| := by
      dsimp [w']
      exact (div_mul_cancel₀ _ hGne).symm
    dsimp [quadProd]
    rw [hi, hj]
    ring
  have hQ_abs : ∀ y : ℝ, y ∈ Q ↔ ∃ m : ℤ, |m| ≤ (L : ℤ) ∧ y = (m : ℝ) * |g| := by
    intro y
    rw [hQ y]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rcases le_total 0 g with hg0 | hg0
      · exact ⟨m, hm, by rw [abs_of_nonneg hg0]⟩
      · refine ⟨-m, ?_, ?_⟩
        · rwa [abs_neg]
        · rw [abs_of_nonpos hg0]
          push_cast; ring
    · rintro ⟨m, hm, rfl⟩
      rcases le_total 0 g with hg0 | hg0
      · exact ⟨m, hm, by rw [abs_of_nonneg hg0]⟩
      · refine ⟨-m, ?_, ?_⟩
        · rwa [abs_neg]
        · rw [abs_of_nonpos hg0]
          push_cast; ring
  have hmem_iff : ∀ (i j k l : Fin n),
      quadProd w v (i, j, k, l) ∈ Q ↔
        ∃ m : ℤ, |m| ≤ (L : ℤ) ∧
          (w' i - w' j) * (v k - v l) = (m : ℝ) := by
    intro i j k l
    rw [hQ_abs]
    constructor
    · rintro ⟨m, hm, hEq⟩
      refine ⟨m, hm, ?_⟩
      have hscale := hquad_scale i j k l
      have h1 : |g| * ((w' i - w' j) * (v k - v l)) = (m : ℝ) * |g| := by
        rw [← hscale]
        exact hEq
      have h2 : ((w' i - w' j) * (v k - v l)) * |g| = (m : ℝ) * |g| := by
        rw [mul_comm ((w' i - w' j) * (v k - v l)) |g|]
        exact h1
      exact mul_right_cancel₀ hGne h2
    · rintro ⟨m, hm, hEq⟩
      refine ⟨m, hm, ?_⟩
      rw [hquad_scale i j k l, hEq]
      ring
  -- Step 2: partition of quadruples and averaging over the first coordinate
  let badQuadSet : Finset (Fin n × Fin n × Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter
      fun q => quadProd w v q ∉ Q
  let badQuad : ℕ := badQuadSet.card
  let badFiber : Fin n × Fin n → ℕ := fun p =>
    (badQuadSet.filter fun q => (q.1, q.2.1) = p).card
  have hcard_quad_univ :
      (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).card = n ^ 4 := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  have hpartition : quadCount w v Q + badQuad = n ^ 4 := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)))
      (p := fun q => quadProd w v q ∈ Q)
    rw [hcard_quad_univ] at hpart
    simpa [quadCount, badQuad, badQuadSet] using hpart
  have h100bad : 100 * badQuad ≤ n ^ 4 := by
    have hdense' : (99 : ℝ) * (n : ℝ) ^ 4 ≤ 100 * (quadCount w v Q : ℝ) := by
      linarith
    have hpart_real : (quadCount w v Q : ℝ) + (badQuad : ℝ) = (n : ℝ) ^ 4 := by
      have hcast : ((quadCount w v Q + badQuad : ℕ) : ℝ) = ((n ^ 4 : ℕ) : ℝ) := by
        exact_mod_cast hpartition
      push_cast at hcast
      exact hcast
    have hbad_real : 100 * (badQuad : ℝ) ≤ (n : ℝ) ^ 4 := by linarith
    have hcast2 : ((100 * badQuad : ℕ) : ℝ) ≤ ((n ^ 4 : ℕ) : ℝ) := by
      push_cast
      exact hbad_real
    exact_mod_cast hcast2
  have hbadQuad_sum : badQuad = ∑ p : Fin n × Fin n, badFiber p := by
    dsimp [badQuad]
    calc badQuadSet.card
        = ∑ b ∈ (Finset.univ : Finset (Fin n × Fin n)),
            (badQuadSet.filter fun a => (a.1, a.2.1) = b).card :=
          Finset.card_eq_sum_card_fiberwise
            (f := fun q : Fin n × Fin n × Fin n × Fin n => (q.1, q.2.1))
            (s := badQuadSet)
            (t := (Finset.univ : Finset (Fin n × Fin n)))
            (H := fun q _ => Finset.mem_univ _)
      _ = ∑ p : Fin n × Fin n, badFiber p := by
            apply Finset.sum_congr rfl
            intro p hp
            rfl
  have hfiber_eq : ∀ p : Fin n × Fin n,
      badFiber p =
        ((Finset.univ : Finset (Fin n × Fin n)).filter fun r =>
          quadProd w v (p.1, p.2, r.1, r.2) ∉ Q).card := by
    intro p
    dsimp [badFiber]
    apply Finset.card_bij (fun q _ => (q.2.2.1, q.2.2.2))
    · intro q hq
      have hmem := Finset.mem_filter.mp hq
      have hqbad : quadProd w v q ∉ Q := (Finset.mem_filter.mp hmem.1).2
      have hqpair : (q.1, q.2.1) = p := hmem.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hq_eq : q = (p.1, p.2, q.2.2.1, q.2.2.2) := by
        rcases p with ⟨p1, p2⟩
        rcases q with ⟨q1, q2, q3, q4⟩
        simp only [Prod.mk.injEq] at hqpair
        rcases hqpair with ⟨rfl, rfl⟩
        rfl
      rw [← hq_eq]
      exact hqbad
    · intro q1 hq1 q2 hq2 heq
      have hp1 : (q1.1, q1.2.1) = p := (Finset.mem_filter.mp hq1).2
      have hp2 : (q2.1, q2.2.1) = p := (Finset.mem_filter.mp hq2).2
      have hpair : (q1.1, q1.2.1) = (q2.1, q2.2.1) := hp1.trans hp2.symm
      rcases q1 with ⟨a1, b1, c1, d1⟩
      rcases q2 with ⟨a2, b2, c2, d2⟩
      simp only [Prod.mk.injEq] at hpair heq
      rcases hpair with ⟨rfl, rfl⟩
      rcases heq with ⟨rfl, rfl⟩
      rfl
    · intro r hr
      have hrbad : quadProd w v (p.1, p.2, r.1, r.2) ∉ Q :=
        (Finset.mem_filter.mp hr).2
      refine ⟨(p.1, p.2, r.1, r.2), ?_, ?_⟩
      · have hpairp : ((p.1, p.2, r.1, r.2).1,
            (p.1, p.2, r.1, r.2).2.1) = p := by
          rcases p with ⟨p1, p2⟩
          rfl
        have h1 : (p.1, p.2, r.1, r.2) ∈ badQuadSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrbad⟩
        exact Finset.mem_filter.mpr ⟨h1, hpairp⟩
      · rcases r with ⟨r1, r2⟩
        rfl
  let badPairsSet : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter fun p => N2 < 10 * badFiber p
  have hbadPairs_ineq : 10 * badPairsSet.card < N2 := by
    have hn4_eq : n ^ 4 = N2 ^ 2 := by
      rw [hN2]
      ring
    have h100bad' : 100 * badQuad ≤ N2 ^ 2 := by
      have htmp := h100bad
      rw [hn4_eq] at htmp
      exact htmp
    have hsum_le : (∑ p ∈ badPairsSet, badFiber p) ≤ badQuad := by
      calc (∑ p ∈ badPairsSet, badFiber p)
          ≤ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), badFiber p := by
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ badPairsSet) (fun _ _ _ => Nat.zero_le _)
        _ = badQuad := hbadQuad_sum.symm
    by_cases hne : badPairsSet.Nonempty
    · have hsum_lt : badPairsSet.card * N2 <
          10 * ∑ p ∈ badPairsSet, badFiber p := by
        calc badPairsSet.card * N2
            = ∑ _p ∈ badPairsSet, N2 := by
              simp [Finset.sum_const, smul_eq_mul]
          _ < ∑ p ∈ badPairsSet, 10 * badFiber p := by
              apply Finset.sum_lt_sum_of_nonempty hne
              intro p hp
              exact (Finset.mem_filter.mp hp).2
          _ = 10 * ∑ p ∈ badPairsSet, badFiber p := by
              rw [Finset.mul_sum]
      have h1 : badPairsSet.card * N2 < 10 * badQuad :=
        lt_of_lt_of_le hsum_lt (mul_le_mul_of_nonneg_left hsum_le (Nat.zero_le 10))
      have h2 : 10 * badPairsSet.card * N2 < 100 * badQuad := by
        have hmul := Nat.mul_lt_mul_of_pos_left h1 (by norm_num : (0 : ℕ) < 10)
        calc 10 * badPairsSet.card * N2
            = 10 * (badPairsSet.card * N2) := by ring
          _ < 10 * (10 * badQuad) := hmul
          _ = 100 * badQuad := by ring
      have h3 : 10 * badPairsSet.card * N2 < N2 ^ 2 := by
        calc 10 * badPairsSet.card * N2 < 100 * badQuad := h2
          _ ≤ N2 ^ 2 := h100bad'
      have h4 : N2 ^ 2 = N2 * N2 := by ring
      rw [h4] at h3
      by_contra hnot
      have hle : N2 ≤ 10 * badPairsSet.card := by omega
      have hmul_le : N2 * N2 ≤ (10 * badPairsSet.card) * N2 :=
        mul_le_mul_of_nonneg_right hle (Nat.zero_le N2)
      exact (lt_irrefl _) (lt_of_lt_of_le h3 hmul_le)
    · have hcard0 : badPairsSet.card = 0 := by
        by_contra hc
        have hpos : 0 < badPairsSet.card := Nat.pos_of_ne_zero hc
        exact hne (Finset.card_pos.mp hpos)
      rw [hcard0]
      simpa using hN2pos
  let badJ : Fin n → ℕ := fun i =>
    ((Finset.univ : Finset (Fin n)).filter fun j =>
      N2 < 10 * badFiber (i, j)).card
  have hbadPairs_sum : badPairsSet.card = ∑ i : Fin n, badJ i := by
    have hfiber := Finset.card_eq_sum_card_fiberwise
      (f := fun p : Fin n × Fin n => p.1)
      (s := badPairsSet)
      (t := (Finset.univ : Finset (Fin n)))
      (H := fun p _ => Finset.mem_univ _)
    rw [hfiber]
    apply Finset.sum_congr rfl
    intro i hi
    have hsets : ((Finset.univ : Finset (Fin n)).filter fun j => (i, j) ∈ badPairsSet) =
        ((Finset.univ : Finset (Fin n)).filter fun j => N2 < 10 * badFiber (i, j)) := by
      ext j
      simp [badPairsSet]
    calc (badPairsSet.filter fun p : Fin n × Fin n => p.1 = i).card
        = ((Finset.univ : Finset (Fin n)).filter fun j => (i, j) ∈ badPairsSet).card :=
          card_filter_fst_eq badPairsSet i
      _ = ((Finset.univ : Finset (Fin n)).filter fun j =>
            N2 < 10 * badFiber (i, j)).card := congrArg Finset.card hsets
      _ = badJ i := rfl
  have hex_i : ∃ i : Fin n, 10 * badJ i < n := by
    by_contra h
    push Not at h
    have hle : (∑ _i : Fin n, n) ≤ ∑ i : Fin n, 10 * badJ i :=
      Finset.sum_le_sum fun i _ => h i
    have hsum_left : (∑ _i : Fin n, n) = n * n := by
      simp [Finset.sum_const, smul_eq_mul]
    have hsum_right : (∑ i : Fin n, 10 * badJ i) = 10 * ∑ i : Fin n, badJ i := by
      rw [Finset.mul_sum]
    rw [hsum_left, hsum_right, ← hbadPairs_sum] at hle
    have hlt : 10 * badPairsSet.card < n * n := by
      have hpow : n ^ 2 = n * n := by ring
      have htmp := hbadPairs_ineq
      rw [hN2, hpow] at htmp
      exact htmp
    omega
  obtain ⟨iStar, hiStar⟩ := hex_i
  let J : Finset (Fin n) :=
    (Finset.univ : Finset (Fin n)).filter fun j => 10 * badFiber (iStar, j) ≤ N2
  have hJ_badJ : J.card + badJ iStar = n := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n)))
      (p := fun j : Fin n => 10 * badFiber (iStar, j) ≤ N2)
    rw [show (Finset.univ : Finset (Fin n)).card = n by simp] at hpart
    have hbadJ_eq : badJ iStar =
        ((Finset.univ : Finset (Fin n)).filter fun j =>
          ¬ (10 * badFiber (iStar, j) ≤ N2)).card := by
      dsimp [badJ]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h1 h2
        omega
      · intro h
        omega
    rw [hbadJ_eq]
    simpa [J] using hpart
  have hJ_gt : 9 * n < 10 * J.card := by omega
  have hJ_ge23 : 23 ≤ J.card := by omega
  -- Step 3: two-good sets
  let goodSet : ℝ → ℕ → Finset (Fin n × Fin n) := fun a B =>
    (Finset.univ : Finset (Fin n × Fin n)).filter fun r =>
      ∃ m : ℤ, |m| ≤ (B : ℤ) ∧ a * (v r.1 - v r.2) = (m : ℝ)
  have hcard_pair_univ : (Finset.univ : Finset (Fin n × Fin n)).card = N2 := by
    rw [hN2]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  have hG_card : ∀ j ∈ J,
      9 * N2 ≤ 10 * (goodSet (w' iStar - w' j) L).card := by
    intro j hj
    have hjgood : 10 * badFiber (iStar, j) ≤ N2 := by
      simpa [J] using hj
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n)))
      (p := fun r : Fin n × Fin n => ∃ m : ℤ, |m| ≤ (L : ℤ) ∧
        (w' iStar - w' j) * (v r.1 - v r.2) = (m : ℝ))
    have hneg_eq : ((Finset.univ : Finset (Fin n × Fin n)).filter fun r =>
          ¬ (∃ m : ℤ, |m| ≤ (L : ℤ) ∧
            (w' iStar - w' j) * (v r.1 - v r.2) = (m : ℝ))) =
        ((Finset.univ : Finset (Fin n × Fin n)).filter fun r =>
          quadProd w v (iStar, j, r.1, r.2) ∉ Q) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hneg hQmem
        exact hneg ((hmem_iff iStar j r.1 r.2).mp hQmem)
      · intro hnot hex
        exact hnot ((hmem_iff iStar j r.1 r.2).mpr hex)
    have hGpart : (goodSet (w' iStar - w' j) L).card + badFiber (iStar, j) = N2 := by
      have h := hpart
      rw [hcard_pair_univ] at h
      rw [hneg_eq, ← hfiber_eq (iStar, j)] at h
      simpa [goodSet] using h
    omega
  have hPair : ∀ j ∈ J, ∀ j' ∈ J,
      8 * N2 ≤ 10 * (goodSet (w' j - w' j') (2 * L)).card := by
    intro j hj j' hj'
    have hGj := hG_card j hj
    have hGj' := hG_card j' hj'
    have hsub : goodSet (w' iStar - w' j) L ∩ goodSet (w' iStar - w' j') L ⊆
        goodSet (w' j - w' j') (2 * L) := by
      intro r hr
      have hr1 : r ∈ goodSet (w' iStar - w' j) L := (Finset.mem_inter.mp hr).1
      have hr2 : r ∈ goodSet (w' iStar - w' j') L := (Finset.mem_inter.mp hr).2
      have h1 : ∃ m : ℤ, |m| ≤ (L : ℤ) ∧
          (w' iStar - w' j) * (v r.1 - v r.2) = (m : ℝ) := by
        simpa [goodSet] using hr1
      have h2 : ∃ m : ℤ, |m| ≤ (L : ℤ) ∧
          (w' iStar - w' j') * (v r.1 - v r.2) = (m : ℝ) := by
        simpa [goodSet] using hr2
      rcases h1 with ⟨m1, hm1, heq1⟩
      rcases h2 with ⟨m2, hm2, heq2⟩
      have hgood : ∃ m : ℤ, |m| ≤ ((2 * L : ℕ) : ℤ) ∧
          (w' j - w' j') * (v r.1 - v r.2) = (m : ℝ) := by
        refine ⟨m2 - m1, ?_, ?_⟩
        · have htri : |m2 - m1| ≤ |m2| + |m1| := by
            calc |m2 - m1| = |m2 + (-m1)| := by rw [sub_eq_add_neg]
              _ ≤ |m2| + |-m1| := abs_add_le _ _
              _ = |m2| + |m1| := by rw [abs_neg]
          have hsum : |m2| + |m1| ≤ ((2 * L : ℕ) : ℤ) := by
            calc |m2| + |m1| ≤ (L : ℤ) + (L : ℤ) := add_le_add hm2 hm1
              _ = ((2 * L : ℕ) : ℤ) := by push_cast; ring
          exact le_trans htri hsum
        · calc (w' j - w' j') * (v r.1 - v r.2)
              = ((w' iStar - w' j') * (v r.1 - v r.2)) -
                ((w' iStar - w' j) * (v r.1 - v r.2)) := by ring
            _ = (m2 : ℝ) - (m1 : ℝ) := by rw [heq2, heq1]
            _ = ((m2 - m1 : ℤ) : ℝ) := by push_cast; ring
      simpa [goodSet] using hgood
    have hcard_sub : (goodSet (w' iStar - w' j) L ∩
          goodSet (w' iStar - w' j') L).card ≤
        (goodSet (w' j - w' j') (2 * L)).card := Finset.card_le_card hsub
    have hunion_le : (goodSet (w' iStar - w' j) L ∪
        goodSet (w' iStar - w' j') L).card ≤ N2 := by
      calc (goodSet (w' iStar - w' j) L ∪
            goodSet (w' iStar - w' j') L).card
          ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
              Finset.card_le_card (Finset.subset_univ _)
        _ = N2 := hcard_pair_univ
    have hUI := Finset.card_union_add_card_inter
      (goodSet (w' iStar - w' j) L) (goodSet (w' iStar - w' j') L)
    omega
  -- Step 4: sorting W-values in J and minimal gap
  let m : ℕ := J.card
  have hJ_img_card : (J.image w').card = m := by
    dsimp [m]
    exact Finset.card_image_of_injective J hw'_inj
  have hm_ge23 : 23 ≤ m := by simpa [m] using hJ_ge23
  have hm_ge2 : 2 ≤ m := by omega
  let u : Fin m ↪o ℝ := (J.image w').orderEmbOfFin hJ_img_card
  have hu_mem : ∀ t : Fin m, u t ∈ J.image w' := fun t =>
    Finset.orderEmbOfFin_mem (J.image w') hJ_img_card t
  let d : Fin (m - 1) → ℝ := fun t =>
    u ⟨t.1 + 1, by have := t.2; omega⟩ - u ⟨t.1, by have := t.2; omega⟩
  have hd_ne : (Finset.univ : Finset (Fin (m - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨t0, ht0_mem, ht0_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin (m - 1))) d hd_ne
  have ht0_min' : ∀ t : Fin (m - 1), d t0 ≤ d t := fun t =>
    ht0_min t (Finset.mem_univ t)
  let Δsmall : ℝ := d t0
  let Δlarge : ℝ := u ⟨m - 1, by omega⟩ - u ⟨0, by omega⟩
  have hΔsmall_pos : 0 < Δsmall := by
    have hlt : (⟨t0.1, by have := t0.2; omega⟩ : Fin m) <
        (⟨t0.1 + 1, by have := t0.2; omega⟩ : Fin m) := by
      change t0.1 < t0.1 + 1
      omega
    have hu := u.strictMono hlt
    dsimp [Δsmall, d]
    linarith
  have hΔlarge_pos : 0 < Δlarge := by
    have hlt : (⟨0, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ := by
      change 0 < m - 1
      omega
    have hu := u.strictMono hlt
    dsimp [Δlarge]
    linarith
  have htele_u : ∑ t : Fin (m - 1), d t = Δlarge := by
    dsimp [d, Δlarge]
    exact sum_fin_sub_telescope (by omega : 1 ≤ m) (fun t : Fin m => u t)
  have hlarge_ge : ((m - 1 : ℕ) : ℝ) * Δsmall ≤ Δlarge := by
    have hsum_le : ∑ t : Fin (m - 1), Δsmall ≤ ∑ t : Fin (m - 1), d t := by
      apply Finset.sum_le_sum
      intro t ht
      exact ht0_min' t
    have hconst : (∑ _t : Fin (m - 1), Δsmall) = ((m - 1 : ℕ) : ℝ) * Δsmall := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst, htele_u] at hsum_le
    exact hsum_le
  have hu_mem0 : u ⟨t0.1, by have := t0.2; omega⟩ ∈ J.image w' :=
    hu_mem ⟨t0.1, by have := t0.2; omega⟩
  have hu_mem1 : u ⟨t0.1 + 1, by have := t0.2; omega⟩ ∈ J.image w' :=
    hu_mem ⟨t0.1 + 1, by have := t0.2; omega⟩
  rcases Finset.mem_image.mp hu_mem0 with ⟨j0', hj0'_J, hj0'_eq⟩
  rcases Finset.mem_image.mp hu_mem1 with ⟨j0, hj0_J, hj0_eq⟩
  have hΔsmall_eq : Δsmall = w' j0 - w' j0' := by
    dsimp [Δsmall, d]
    rw [← hj0_eq, ← hj0'_eq]
  have hu_last_mem : u ⟨m - 1, by omega⟩ ∈ J.image w' := hu_mem _
  have hu_zero_mem : u ⟨0, by omega⟩ ∈ J.image w' := hu_mem _
  rcases Finset.mem_image.mp hu_last_mem with ⟨j1, hj1_J, hj1_eq⟩
  rcases Finset.mem_image.mp hu_zero_mem with ⟨j1', hj1'_J, hj1'_eq⟩
  have hΔlarge_eq : Δlarge = w' j1 - w' j1' := by
    dsimp [Δlarge]
    rw [← hj1_eq, ← hj1'_eq]
  have hSsmall : 8 * N2 ≤ 10 * (goodSet Δsmall (2 * L)).card := by
    have h := hPair j0 hj0_J j0' hj0'_J
    rw [← hΔsmall_eq] at h
    exact h
  have hSlarge : 8 * N2 ≤ 10 * (goodSet Δlarge (2 * L)).card := by
    have h := hPair j1 hj1_J j1' hj1'_J
    rw [← hΔlarge_eq] at h
    exact h
  -- Step 5: joint good V-pairs and averaging over k
  let E : Finset (Fin n × Fin n) :=
    goodSet Δsmall (2 * L) ∩ goodSet Δlarge (2 * L)
  have hE_card : 6 * N2 ≤ 10 * E.card := by
    have hunion_le : (goodSet Δsmall (2 * L) ∪
        goodSet Δlarge (2 * L)).card ≤ N2 := by
      calc (goodSet Δsmall (2 * L) ∪ goodSet Δlarge (2 * L)).card
          ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
              Finset.card_le_card (Finset.subset_univ _)
        _ = N2 := hcard_pair_univ
    have hUI := Finset.card_union_add_card_inter
      (goodSet Δsmall (2 * L)) (goodSet Δlarge (2 * L))
    dsimp [E]
    omega
  let K : Fin n → Finset (Fin n) := fun k =>
    (Finset.univ : Finset (Fin n)).filter fun l => (k, l) ∈ E
  have hE_sum : E.card = ∑ k : Fin n, (K k).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun p : Fin n × Fin n => p.1)
      (s := E) (t := (Finset.univ : Finset (Fin n)))
      (H := fun p _ => Finset.mem_univ _)
    rw [hfib]
    apply Finset.sum_congr rfl
    intro k hk
    calc (E.filter fun p : Fin n × Fin n => p.1 = k).card
        = ((Finset.univ : Finset (Fin n)).filter fun j => (k, j) ∈ E).card :=
          card_filter_fst_eq E k
      _ = (K k).card := rfl
  have hex_k : ∃ k : Fin n, 6 * n ≤ 10 * (K k).card := by
    by_contra h
    push Not at h
    have hlt_sum : (∑ k : Fin n, 10 * (K k).card) < ∑ _k : Fin n, 6 * n := by
      apply Finset.sum_lt_sum_of_nonempty
      · refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      · intro k hk
        exact h k
    have hleft : (∑ k : Fin n, 10 * (K k).card) = 10 * E.card := by
      rw [← Finset.mul_sum, ← hE_sum]
    have hright : (∑ _k : Fin n, 6 * n) = 6 * n ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [hleft, hright] at hlt_sum
    rw [← hN2] at hlt_sum
    omega
  obtain ⟨kStar, hkStar⟩ := hex_k
  let Kstar : Finset (Fin n) := K kStar
  have hKstar_card : 6 * n ≤ 10 * Kstar.card := by
    simpa [Kstar] using hkStar
  have hKstar_ge15 : 15 ≤ Kstar.card := by omega
  have hK_pair : ∀ l ∈ Kstar, ∀ l' ∈ Kstar,
      (∃ m : ℤ, |m| ≤ ((4 * L : ℕ) : ℤ) ∧
        Δsmall * (v l - v l') = (m : ℝ)) ∧
      (∃ m : ℤ, |m| ≤ ((4 * L : ℕ) : ℤ) ∧
        Δlarge * (v l - v l') = (m : ℝ)) := by
    intro l hl l' hl'
    have hE_l : (kStar, l) ∈ goodSet Δsmall (2 * L) ∩ goodSet Δlarge (2 * L) := by
      simpa [Kstar, K, E] using hl
    have hE_l' : (kStar, l') ∈ goodSet Δsmall (2 * L) ∩ goodSet Δlarge (2 * L) := by
      simpa [Kstar, K, E] using hl'
    have hEl := Finset.mem_inter.mp hE_l
    have hEl' := Finset.mem_inter.mp hE_l'
    have hsl : ∃ m : ℤ, |m| ≤ ((2 * L : ℕ) : ℤ) ∧
        Δsmall * (v kStar - v l) = (m : ℝ) := by
      simpa [goodSet] using hEl.1
    have hsl' : ∃ m : ℤ, |m| ≤ ((2 * L : ℕ) : ℤ) ∧
        Δsmall * (v kStar - v l') = (m : ℝ) := by
      simpa [goodSet] using hEl'.1
    have hll : ∃ m : ℤ, |m| ≤ ((2 * L : ℕ) : ℤ) ∧
        Δlarge * (v kStar - v l) = (m : ℝ) := by
      simpa [goodSet] using hEl.2
    have hll' : ∃ m : ℤ, |m| ≤ ((2 * L : ℕ) : ℤ) ∧
        Δlarge * (v kStar - v l') = (m : ℝ) := by
      simpa [goodSet] using hEl'.2
    have hsmall_pair : ∃ m : ℤ, |m| ≤ ((4 * L : ℕ) : ℤ) ∧
        Δsmall * (v l - v l') = (m : ℝ) := by
      rcases hsl with ⟨m1, hm1, heq1⟩
      rcases hsl' with ⟨m2, hm2, heq2⟩
      refine ⟨m2 - m1, ?_, ?_⟩
      · have htri : |m2 - m1| ≤ |m2| + |m1| := by
          calc |m2 - m1| = |m2 + (-m1)| := by rw [sub_eq_add_neg]
            _ ≤ |m2| + |-m1| := abs_add_le _ _
            _ = |m2| + |m1| := by rw [abs_neg]
        have hsum : |m2| + |m1| ≤ ((4 * L : ℕ) : ℤ) := by
          calc |m2| + |m1| ≤ ((2 * L : ℕ) : ℤ) + ((2 * L : ℕ) : ℤ) :=
                add_le_add hm2 hm1
            _ = ((4 * L : ℕ) : ℤ) := by push_cast; ring
        exact le_trans htri hsum
      · calc Δsmall * (v l - v l')
            = (Δsmall * (v kStar - v l')) - (Δsmall * (v kStar - v l)) := by ring
          _ = (m2 : ℝ) - (m1 : ℝ) := by rw [heq2, heq1]
          _ = ((m2 - m1 : ℤ) : ℝ) := by push_cast; ring
    have hlarge_pair : ∃ m : ℤ, |m| ≤ ((4 * L : ℕ) : ℤ) ∧
        Δlarge * (v l - v l') = (m : ℝ) := by
      rcases hll with ⟨m1, hm1, heq1⟩
      rcases hll' with ⟨m2, hm2, heq2⟩
      refine ⟨m2 - m1, ?_, ?_⟩
      · have htri : |m2 - m1| ≤ |m2| + |m1| := by
          calc |m2 - m1| = |m2 + (-m1)| := by rw [sub_eq_add_neg]
            _ ≤ |m2| + |-m1| := abs_add_le _ _
            _ = |m2| + |m1| := by rw [abs_neg]
        have hsum : |m2| + |m1| ≤ ((4 * L : ℕ) : ℤ) := by
          calc |m2| + |m1| ≤ ((2 * L : ℕ) : ℤ) + ((2 * L : ℕ) : ℤ) :=
                add_le_add hm2 hm1
            _ = ((4 * L : ℕ) : ℤ) := by push_cast; ring
        exact le_trans htri hsum
      · calc Δlarge * (v l - v l')
            = (Δlarge * (v kStar - v l')) - (Δlarge * (v kStar - v l)) := by ring
          _ = (m2 : ℝ) - (m1 : ℝ) := by rw [heq2, heq1]
          _ = ((m2 - m1 : ℤ) : ℝ) := by push_cast; ring
    exact ⟨hsmall_pair, hlarge_pair⟩
  -- Step 6: sorting V-values on Kstar and telescoping
  let mp : ℕ := Kstar.card
  have hmp_card : (Kstar.image v).card = mp := by
    dsimp [mp]
    exact Finset.card_image_of_injective Kstar hv
  have hmp_ge15 : 15 ≤ mp := by simpa [mp] using hKstar_ge15
  have hmp_ge2 : 2 ≤ mp := by omega
  let s : Fin mp ↪o ℝ := (Kstar.image v).orderEmbOfFin hmp_card
  have hs_mem : ∀ t : Fin mp, s t ∈ Kstar.image v := fun t =>
    Finset.orderEmbOfFin_mem (Kstar.image v) hmp_card t
  have hgap_ge_one : ∀ t : Fin (mp - 1),
      (1 : ℝ) ≤ Δsmall * (s ⟨t.1 + 1, by have := t.2; omega⟩ -
        s ⟨t.1, by have := t.2; omega⟩) := by
    intro t
    have ht1 : t.1 + 1 < mp := by have := t.2; omega
    have ht0 : t.1 < mp := by have := t.2; omega
    have hmem0 : s ⟨t.1, ht0⟩ ∈ Kstar.image v := hs_mem ⟨t.1, ht0⟩
    have hmem1 : s ⟨t.1 + 1, ht1⟩ ∈ Kstar.image v := hs_mem ⟨t.1 + 1, ht1⟩
    rcases Finset.mem_image.mp hmem0 with ⟨l0, hl0, hv0⟩
    rcases Finset.mem_image.mp hmem1 with ⟨l1, hl1, hv1⟩
    have hpair_small := (hK_pair l1 hl1 l0 hl0).1
    rcases hpair_small with ⟨m, hm_abs, hm_eq⟩
    have hprod_eq : Δsmall * (s ⟨t.1 + 1, ht1⟩ - s ⟨t.1, ht0⟩) = (m : ℝ) := by
      calc Δsmall * (s ⟨t.1 + 1, ht1⟩ - s ⟨t.1, ht0⟩)
          = Δsmall * (v l1 - v l0) := by rw [← hv1, ← hv0]
        _ = (m : ℝ) := hm_eq
    have hfinlt : (⟨t.1, ht0⟩ : Fin mp) < ⟨t.1 + 1, ht1⟩ := by
      change t.1 < t.1 + 1
      omega
    have hs_strict : s ⟨t.1, ht0⟩ < s ⟨t.1 + 1, ht1⟩ := s.strictMono hfinlt
    have hdiff_pos : 0 < s ⟨t.1 + 1, ht1⟩ - s ⟨t.1, ht0⟩ := sub_pos.mpr hs_strict
    have hprod_pos : 0 < Δsmall * (s ⟨t.1 + 1, ht1⟩ - s ⟨t.1, ht0⟩) :=
      mul_pos hΔsmall_pos hdiff_pos
    have hm_pos_real : (0 : ℝ) < (m : ℝ) := by
      rw [← hprod_eq]
      exact hprod_pos
    have hm_pos : 0 < m := by exact_mod_cast hm_pos_real
    have h1m : (1 : ℤ) ≤ m := by omega
    have h1m_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1m
    rw [hprod_eq]
    exact h1m_real
  let D : ℝ := s ⟨mp - 1, by omega⟩ - s ⟨0, by omega⟩
  have hD_nonneg : 0 ≤ D := by
    have hlt : (⟨0, by omega⟩ : Fin mp) < ⟨mp - 1, by omega⟩ := by
      change 0 < mp - 1
      omega
    have hslt := s.strictMono hlt
    dsimp [D]
    linarith
  have hsum_gap : ((mp - 1 : ℕ) : ℝ) ≤ Δsmall * D := by
    have htele_s : (∑ t : Fin (mp - 1),
        (s ⟨t.1 + 1, by have := t.2; omega⟩ -
          s ⟨t.1, by have := t.2; omega⟩)) = D := by
      dsimp [D]
      exact sum_fin_sub_telescope (by omega : 1 ≤ mp) (fun t : Fin mp => s t)
    have hsum_le : (∑ _t : Fin (mp - 1), (1 : ℝ)) ≤
        ∑ t : Fin (mp - 1),
          Δsmall * (s ⟨t.1 + 1, by have := t.2; omega⟩ -
            s ⟨t.1, by have := t.2; omega⟩) := by
      apply Finset.sum_le_sum
      intro t ht
      exact hgap_ge_one t
    have hconst : (∑ _t : Fin (mp - 1), (1 : ℝ)) = ((mp - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hfactor : (∑ t : Fin (mp - 1),
          Δsmall * (s ⟨t.1 + 1, by have := t.2; omega⟩ -
            s ⟨t.1, by have := t.2; omega⟩)) = Δsmall * D := by
      rw [← Finset.mul_sum, htele_s]
    rw [hconst, hfactor] at hsum_le
    exact hsum_le
  have hD_le : Δlarge * D ≤ 4 * (L : ℝ) := by
    have hmem_last : s ⟨mp - 1, by omega⟩ ∈ Kstar.image v :=
      hs_mem ⟨mp - 1, by omega⟩
    have hmem_zero : s ⟨0, by omega⟩ ∈ Kstar.image v :=
      hs_mem ⟨0, by omega⟩
    rcases Finset.mem_image.mp hmem_last with ⟨l1, hl1, hv1⟩
    rcases Finset.mem_image.mp hmem_zero with ⟨l0, hl0, hv0⟩
    have hpair_large := (hK_pair l1 hl1 l0 hl0).2
    rcases hpair_large with ⟨m, hm_abs, hm_eq⟩
    have hprod_eq : Δlarge * D = (m : ℝ) := by
      calc Δlarge * D
          = Δlarge * (s ⟨mp - 1, by omega⟩ - s ⟨0, by omega⟩) := rfl
        _ = Δlarge * (v l1 - v l0) := by rw [← hv1, ← hv0]
        _ = (m : ℝ) := hm_eq
    rw [hprod_eq]
    have hm_le_int : m ≤ ((4 * L : ℕ) : ℤ) := le_trans (le_abs_self m) hm_abs
    have hm_le_real : (m : ℝ) ≤ ((4 * L : ℕ) : ℝ) := by
      have h1 : (m : ℝ) ≤ (((4 * L : ℕ) : ℤ) : ℝ) := by exact_mod_cast hm_le_int
      have h2 : (((4 * L : ℕ) : ℤ) : ℝ) = ((4 * L : ℕ) : ℝ) := by
        push_cast; ring
      linarith
    have hcast4 : ((4 * L : ℕ) : ℝ) = 4 * (L : ℝ) := by push_cast; ring
    linarith
  have hprod_le_L : ((m - 1 : ℕ) : ℝ) * ((mp - 1 : ℕ) : ℝ) ≤ 4 * (L : ℝ) := by
    have h1 : ((m - 1 : ℕ) : ℝ) * ((mp - 1 : ℕ) : ℝ) ≤
        ((m - 1 : ℕ) : ℝ) * (Δsmall * D) :=
      mul_le_mul_of_nonneg_left hsum_gap (Nat.cast_nonneg _)
    have h2 : ((m - 1 : ℕ) : ℝ) * (Δsmall * D) ≤ Δlarge * D := by
      calc ((m - 1 : ℕ) : ℝ) * (Δsmall * D)
          = (((m - 1 : ℕ) : ℝ) * Δsmall) * D := by ring
        _ ≤ Δlarge * D := mul_le_mul_of_nonneg_right hlarge_ge hD_nonneg
    exact le_trans (le_trans h1 h2) hD_le
  -- Final arithmetic
  have hm_gt : 9 * n < 10 * m := by
    simpa [m] using hJ_gt
  have hmp_gt : 6 * n ≤ 10 * mp := by
    simpa [mp] using hKstar_card
  have hm1_le : 9 * n - 9 ≤ 10 * (m - 1) := by omega
  have hmp1_le : 6 * n - 10 ≤ 10 * (mp - 1) := by omega
  have hmul_nat : (9 * n - 9) * (6 * n - 10) ≤ 100 * ((m - 1) * (mp - 1)) := by
    calc (9 * n - 9) * (6 * n - 10)
        ≤ (10 * (m - 1)) * (10 * (mp - 1)) :=
            mul_le_mul hm1_le hmp1_le (Nat.zero_le _) (Nat.zero_le _)
      _ = 100 * ((m - 1) * (mp - 1)) := by ring
  have h9n_cast : ((9 * n - 9 : ℕ) : ℝ) = 9 * (n : ℝ) - 9 := by
    have hle : 9 ≤ 9 * n := by omega
    rw [Nat.cast_sub hle]
    push_cast; ring
  have h6n_cast : ((6 * n - 10 : ℕ) : ℝ) = 6 * (n : ℝ) - 10 := by
    have hle : 10 ≤ 6 * n := by omega
    rw [Nat.cast_sub hle]
    push_cast; ring
  have h48_real : (48 : ℝ) * (n : ℝ) ^ 2 ≤
      (9 * (n : ℝ) - 9) * (6 * (n : ℝ) - 10) := by
    have h25 : (25 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hgram : (9 * (n : ℝ) - 9) * (6 * (n : ℝ) - 10) - 48 * (n : ℝ) ^ 2 =
        6 * (((n : ℝ) - 25) * ((n : ℝ) + 1)) + 240 := by ring
    have hnn : 0 ≤ ((n : ℝ) - 25) * ((n : ℝ) + 1) := by
      apply mul_nonneg
      · linarith
      · linarith
    linarith
  have h48_real_le : (48 : ℝ) * (n : ℝ) ^ 2 ≤
      100 * (((m - 1 : ℕ) : ℝ) * ((mp - 1 : ℕ) : ℝ)) := by
    have hmul_real : (9 * (n : ℝ) - 9) * (6 * (n : ℝ) - 10) ≤
        100 * (((m - 1 : ℕ) : ℝ) * ((mp - 1 : ℕ) : ℝ)) := by
      have hcast : (((9 * n - 9) * (6 * n - 10) : ℕ) : ℝ) ≤
          ((100 * ((m - 1) * (mp - 1)) : ℕ) : ℝ) := by
        exact_mod_cast hmul_nat
      push_cast at hcast
      rw [h9n_cast, h6n_cast] at hcast
      exact hcast
    exact le_trans h48_real hmul_real
  have hfinal : (48 : ℝ) * (n : ℝ) ^ 2 ≤ 100 * (4 * (L : ℝ)) := by
    calc (48 : ℝ) * (n : ℝ) ^ 2
        ≤ 100 * (((m - 1 : ℕ) : ℝ) * ((mp - 1 : ℕ) : ℝ)) := h48_real_le
      _ ≤ 100 * (4 * (L : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hprod_le_L
          norm_num
  linarith

/-- Unconditional sharp-order permutation anticoncentration. -/
theorem theorem_targetB_sharp_n52 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (w v : Fin n → ℝ), Function.Injective w → Function.Injective v →
          ∀ x : ℝ, permAtomProb w v x ≤ C * (n : ℝ) ^ (-(5 : ℝ) / 2) := by
  classical
  obtain ⟨R, C1, N1, hC1_pos, hDNPTV⟩ := dnptv_inverse_prod
  let c_st : ℝ := ((99 : ℝ) / 100) ^ 3 / (512 * (4 : ℝ) ^ R)
  have hc_st_pos : 0 < c_st := by
    dsimp [c_st]
    positivity
  let N_st : ℝ := 2 * (4 * (2 : ℝ) ^ R + 1) / ((99 : ℝ) / 100)
  obtain ⟨N2, hN2⟩ := exists_nat_gt
    (max ((max 201 N1 : ℕ) : ℝ) (max N_st ((C1 / c_st) ^ 2)))
  have hN2_ge : max 201 N1 < N2 := by
    have h1 : ((max 201 N1 : ℕ) : ℝ) < (N2 : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hN2
    exact_mod_cast h1
  have hN2_ge201 : 201 ≤ N2 :=
    le_trans (le_max_left 201 N1) (le_of_lt hN2_ge)
  have hN2_geN1 : N1 ≤ N2 :=
    le_trans (le_max_right 201 N1) (le_of_lt hN2_ge)
  have hN2_st : N_st < (N2 : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN2
  have hN2_c : (C1 / c_st) ^ 2 < (N2 : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN2
  let A : ℝ := max 1 (5 * C1)
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  have hA_ge_5C1 : 5 * C1 ≤ A := le_max_right _ _
  let C : ℝ := max A ((N2 : ℝ) ^ ((5 : ℝ) / 2))
  have hC_pos : 0 < C := lt_of_lt_of_le hA_pos (le_max_left A _)
  have hC1A_le : C1 * A⁻¹ ≤ (1 : ℝ) / 5 := by
    have hpos5 : 0 < 5 * C1 := mul_pos (by norm_num) hC1_pos
    have hinv := one_div_le_one_div_of_le hpos5 hA_ge_5C1
    have hmul := mul_le_mul_of_nonneg_left hinv (le_of_lt hC1_pos)
    have hright : C1 * (1 / (5 * C1)) = (1 : ℝ) / 5 := by
      field_simp [hC1_pos.ne']
    calc C1 * A⁻¹ = C1 * (1 / A) := by rw [one_div]
      _ ≤ C1 * (1 / (5 * C1)) := hmul
      _ = (1 : ℝ) / 5 := hright
  refine ⟨C, hC_pos, ?_⟩
  intro n hn1 w v hwinj hvinj x
  let ρ : ℝ := permAtomProb w v x
  have hprob_le_one : ρ ≤ 1 := permAtomProb_le_one w v x
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hpow_neg_pos : 0 < (n : ℝ) ^ (-(5 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hA_le_C : A ≤ C := le_max_left A _
  have hN2pow_le_C : (N2 : ℝ) ^ ((5 : ℝ) / 2) ≤ C := le_max_right A _
  by_cases hsmall : n < N2
  · have hN2_pos : 0 < (N2 : ℝ) := by
      exact_mod_cast (show 0 < N2 by omega)
    have hn_le_N2 : (n : ℝ) ≤ (N2 : ℝ) := by exact_mod_cast le_of_lt hsmall
    have hpow_le : (n : ℝ) ^ ((5 : ℝ) / 2) ≤ (N2 : ℝ) ^ ((5 : ℝ) / 2) :=
      Real.rpow_le_rpow (le_of_lt hn_pos) hn_le_N2 (by norm_num)
    have h1 : (1 : ℝ) ≤ ((N2 : ℝ) ^ ((5 : ℝ) / 2)) / ((n : ℝ) ^ ((5 : ℝ) / 2)) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      simpa using hpow_le
    have h2 : ((n : ℝ) ^ ((5 : ℝ) / 2))⁻¹ = (n : ℝ) ^ (-(5 : ℝ) / 2) := by
      have h := Real.rpow_neg (le_of_lt hn_pos) ((5 : ℝ) / 2)
      have hexp : -(5 : ℝ) / 2 = -((5 : ℝ) / 2) := by norm_num
      rw [hexp]
      exact h.symm
    have h3 : (1 : ℝ) ≤ ((N2 : ℝ) ^ ((5 : ℝ) / 2)) * (n : ℝ) ^ (-(5 : ℝ) / 2) := by
      rw [← h2, ← div_eq_mul_inv]
      exact h1
    have h4 : (1 : ℝ) ≤ C * (n : ℝ) ^ (-(5 : ℝ) / 2) := by
      have hmul := mul_le_mul_of_nonneg_right hN2pow_le_C
        (Real.rpow_nonneg (le_of_lt hn_pos) (-(5 : ℝ) / 2))
      exact le_trans h3 hmul
    exact le_trans hprob_le_one h4
  · have hnN2 : N2 ≤ n := le_of_not_gt hsmall
    have hn201 : 201 ≤ n := le_trans hN2_ge201 hnN2
    have hn25 : 25 ≤ n := by omega
    have hN2_le_n_real : (N2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN2
    have hNst_le_n : N_st ≤ (n : ℝ) := le_trans (le_of_lt hN2_st) hN2_le_n_real
    have hCc_lt_n : (C1 / c_st) ^ 2 < (n : ℝ) := lt_of_lt_of_le hN2_c hN2_le_n_real
    have hN2_good : C1 * (n : ℝ) ^ ((3 : ℝ) / 2) < c_st * (n : ℝ) ^ 2 := by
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
    -- assume the atom probability is large
    by_cases hbig : ρ ≤ A * (n : ℝ) ^ (-(5 : ℝ) / 2)
    · calc ρ ≤ A * (n : ℝ) ^ (-(5 : ℝ) / 2) := hbig
        _ ≤ C * (n : ℝ) ^ (-(5 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hA_le_C
              (Real.rpow_nonneg (le_of_lt hn_pos) _)
    · have hgt : A * (n : ℝ) ^ (-(5 : ℝ) / 2) < ρ := lt_of_not_ge hbig
      exfalso
      have hρ_ge : (n : ℝ) ^ (-(5 : ℝ) / 2) ≤ ρ := by
        have hmul := mul_le_mul_of_nonneg_right hA_ge1
          (Real.rpow_nonneg (le_of_lt hn_pos) (-(5 : ℝ) / 2))
        -- hmul : 1 * n^(-5/2) ≤ A * n^(-5/2)
        have h1' : (n : ℝ) ^ (-(5 : ℝ) / 2) ≤ A * (n : ℝ) ^ (-(5 : ℝ) / 2) := by
          simpa using hmul
        exact le_trans h1' (le_of_lt hgt)
      have hAn_pos : 0 < A * (n : ℝ) ^ (-(5 : ℝ) / 2) :=
        mul_pos hA_pos hpow_neg_pos
      have hρ_pos : 0 < ρ := lt_trans hAn_pos hgt
      obtain ⟨r, Q, hrR, hQcard, hdense⟩ :=
        hDNPTV n (le_trans hN2_geN1 hnN2) w v x hρ_ge
      have hinv_lt : ρ⁻¹ < (A * (n : ℝ) ^ (-(5 : ℝ) / 2))⁻¹ :=
        (inv_lt_inv₀ hρ_pos hAn_pos).mpr hgt
      have hpow52 : (n : ℝ) ^ (-(5 : ℝ) / 2) = ((n : ℝ) ^ ((5 : ℝ) / 2))⁻¹ := by
        have h := Real.rpow_neg (le_of_lt hn_pos) ((5 : ℝ) / 2)
        have hexp : -(5 : ℝ) / 2 = -((5 : ℝ) / 2) := by norm_num
        rw [hexp]
        exact h
      have hEq_inv : (A * (n : ℝ) ^ (-(5 : ℝ) / 2))⁻¹ =
          A⁻¹ * (n : ℝ) ^ ((5 : ℝ) / 2) := by
        rw [hpow52]
        have hA_ne : A ≠ 0 := hA_pos.ne'
        have hn52_ne : (n : ℝ) ^ ((5 : ℝ) / 2) ≠ 0 :=
          (Real.rpow_pos_of_pos hn_pos _).ne'
        field_simp [hA_ne, hn52_ne]
      have hinv_bound : ρ⁻¹ ≤ A⁻¹ * (n : ℝ) ^ ((5 : ℝ) / 2) := by
        rw [← hEq_inv]
        exact le_of_lt hinv_lt
      by_cases hr0 : r = 0
      · subst r
        -- rank 0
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
        have hd0 : (99 : ℝ) / 100 * (n : ℝ) ^ 4 ≤
            (quadCount w v ({0} : Finset ℝ) : ℝ) := by
          simpa [hQ0] using hdense
        exact absurd hd0 (not_dense_zero w v hwinj hvinj hn201)
      · by_cases hr1 : r = 1
        · subst r
          -- rank 1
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
          have hdeg : g ≠ 0 ∧ 1 ≤ L := by
            constructor
            · intro hg0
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
              have hd0 : (99 : ℝ) / 100 * (n : ℝ) ^ 4 ≤
                  (quadCount w v ({0} : Finset ℝ) : ℝ) := by
                simpa [hQ0] using hdense
              exact not_dense_zero w v hwinj hvinj hn201 hd0
            · by_contra hnot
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
              have hd0 : (99 : ℝ) / 100 * (n : ℝ) ^ 4 ≤
                  (quadCount w v ({0} : Finset ℝ) : ℝ) := by
                simpa [hQ0] using hdense
              exact not_dense_zero w v hwinj hvinj hn201 hd0
          have hL_large : (12 : ℝ) / 100 * (n : ℝ) ^ 2 ≤ (L : ℝ) :=
            lemma_rank1_gap_density hn25 w v hwinj hvinj g hdeg.1 L hdeg.2
              Q.toFinset hmem1 hdense
          have hQcard_r1 : (Q.toFinset.card : ℝ) ≤
              C1 * ρ⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
            simpa using hQcard
          have hQcard_bound : (Q.toFinset.card : ℝ) ≤
              C1 * (A⁻¹ * (n : ℝ) ^ ((5 : ℝ) / 2)) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
            calc (Q.toFinset.card : ℝ)
                ≤ C1 * ρ⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 2) := hQcard_r1
              _ ≤ C1 * (A⁻¹ * (n : ℝ) ^ ((5 : ℝ) / 2)) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
                have hmult := mul_le_mul_of_nonneg_left hinv_bound (le_of_lt hC1_pos)
                have hnonneg : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) :=
                  Real.rpow_nonneg (le_of_lt hn_pos) _
                exact mul_le_mul_of_nonneg_right hmult hnonneg
          have hpow_r1 : (n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) =
              (n : ℝ) ^ 2 := by
            rw [← Real.rpow_add hn_pos]
            have h2 : (5 : ℝ) / 2 + -(1 : ℝ) / 2 = (2 : ℝ) := by norm_num
            rw [h2, Real.rpow_two]
          have hQ_upper1 : (Q.toFinset.card : ℝ) ≤ (1 : ℝ) / 5 * (n : ℝ) ^ 2 := by
            have htemp : (Q.toFinset.card : ℝ) ≤ (C1 * A⁻¹) * (n : ℝ) ^ 2 := by
              calc (Q.toFinset.card : ℝ)
                  ≤ C1 * (A⁻¹ * (n : ℝ) ^ ((5 : ℝ) / 2)) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
                    hQcard_bound
                _ = (C1 * A⁻¹) * ((n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2)) := by
                    ring
                _ = (C1 * A⁻¹) * (n : ℝ) ^ 2 := by rw [hpow_r1]
            calc (Q.toFinset.card : ℝ)
                ≤ (C1 * A⁻¹) * (n : ℝ) ^ 2 := htemp
              _ ≤ (1 : ℝ) / 5 * (n : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right hC1A_le (sq_nonneg (n : ℝ))
          have hcard_real1 : (Q.toFinset.card : ℝ) = 2 * (L : ℝ) + 1 := by
            have h := congrArg (fun k : ℕ => (k : ℝ)) hcard_eq1
            push_cast at h
            exact h
          have hlower1 : (1 : ℝ) / 5 * (n : ℝ) ^ 2 < (Q.toFinset.card : ℝ) := by
            rw [hcard_real1]
            have htwo : (2 : ℝ) * ((12 : ℝ) / 100 * (n : ℝ) ^ 2) ≤ 2 * (L : ℝ) :=
              mul_le_mul_of_nonneg_left hL_large (by norm_num)
            have hfour : (0 : ℝ) ≤ ((4 : ℝ) / 100) * (n : ℝ) ^ 2 :=
              mul_nonneg (by norm_num) (sq_nonneg (n : ℝ))
            linarith
          linarith
        · -- rank at least 2
          have hr2 : 2 ≤ r := by omega
          have h1n_real : (1 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (show 1 ≤ n by omega)
          have hexp_le : -(r : ℝ) / 2 ≤ (-1 : ℝ) := by
            have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
            linarith
          have hnr_le : (n : ℝ) ^ (-(r : ℝ) / 2) ≤ (n : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1n_real hexp_le
          have hQcard_bound : (Q.toFinset.card : ℝ) ≤
              C1 * (A⁻¹ * (n : ℝ) ^ ((5 : ℝ) / 2)) * (n : ℝ) ^ (-(r : ℝ) / 2) := by
            calc (Q.toFinset.card : ℝ)
                ≤ C1 * ρ⁻¹ * (n : ℝ) ^ (-(r : ℝ) / 2) := hQcard
              _ ≤ C1 * (A⁻¹ * (n : ℝ) ^ ((5 : ℝ) / 2)) * (n : ℝ) ^ (-(r : ℝ) / 2) := by
                have hmult := mul_le_mul_of_nonneg_left hinv_bound (le_of_lt hC1_pos)
                have hnonneg : 0 ≤ (n : ℝ) ^ (-(r : ℝ) / 2) :=
                  Real.rpow_nonneg (le_of_lt hn_pos) _
                exact mul_le_mul_of_nonneg_right hmult hnonneg
          have hpow_comb2 : (n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-1 : ℝ) =
              (n : ℝ) ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_add hn_pos]
            congr 1
            norm_num
          have hC1Ainv_le_C1 : C1 * A⁻¹ ≤ C1 := by
            have hAinv_le_one : A⁻¹ ≤ 1 := by
              have h : (1 : ℝ) / A ≤ (1 : ℝ) / 1 :=
                one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hA_ge1
              simpa [one_div] using h
            have h := mul_le_mul_of_nonneg_left hAinv_le_one (le_of_lt hC1_pos)
            simpa using h
          have hQ_upper2 : (Q.toFinset.card : ℝ) ≤ C1 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
            have hcommon_nonneg : 0 ≤ C1 * (A⁻¹ * (n : ℝ) ^ ((5 : ℝ) / 2)) := by
              have hpow_nonneg : 0 ≤ (n : ℝ) ^ ((5 : ℝ) / 2) :=
                Real.rpow_nonneg (le_of_lt hn_pos) _
              exact mul_nonneg (le_of_lt hC1_pos)
                (mul_nonneg (inv_nonneg.mpr (le_of_lt hA_pos)) hpow_nonneg)
            have hstep : C1 * (A⁻¹ * (n : ℝ) ^ ((5 : ℝ) / 2)) * (n : ℝ) ^ (-(r : ℝ) / 2)
                ≤ C1 * (A⁻¹ * (n : ℝ) ^ ((5 : ℝ) / 2)) * (n : ℝ) ^ (-1 : ℝ) :=
              mul_le_mul_of_nonneg_left hnr_le hcommon_nonneg
            calc (Q.toFinset.card : ℝ)
                ≤ C1 * (A⁻¹ * (n : ℝ) ^ ((5 : ℝ) / 2)) * (n : ℝ) ^ (-(r : ℝ) / 2) :=
                  hQcard_bound
              _ ≤ C1 * (A⁻¹ * (n : ℝ) ^ ((5 : ℝ) / 2)) * (n : ℝ) ^ (-1 : ℝ) := hstep
              _ = (C1 * A⁻¹) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
                calc C1 * (A⁻¹ * (n : ℝ) ^ ((5 : ℝ) / 2)) * (n : ℝ) ^ (-1 : ℝ)
                    = (C1 * A⁻¹) * ((n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-1 : ℝ)) := by ring
                  _ = (C1 * A⁻¹) * (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [hpow_comb2]
              _ ≤ C1 * (n : ℝ) ^ ((3 : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_right hC1Ainv_le_C1
                    (Real.rpow_nonneg (le_of_lt hn_pos) _)
          -- lower bound from Elekes + Szemerédi–Trotter (`GapSzemerediTrotter.lean`)
          have hn_large_r : 2 * (4 * (2 : ℝ) ^ r + 1) / ((99 : ℝ) / 100) ≤ (n : ℝ) := by
            have h2pow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ R :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hrR
            have hmono : 2 * (4 * (2 : ℝ) ^ r + 1) / ((99 : ℝ) / 100) ≤ N_st := by
              dsimp [N_st]
              apply div_le_div_of_nonneg_right _ (by norm_num)
              linarith
            exact hmono.trans hNst_le_n
          have hst := gap_card_lower_bound_szemeredi_trotter Q w v hwinj hvinj
            (by norm_num : (0 : ℝ) < (99 : ℝ) / 100) hdense hn_large_r
          have h4pow : (4 : ℝ) ^ r ≤ (4 : ℝ) ^ R :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hrR
          have hlow : c_st * (n : ℝ) ^ 2 ≤ (Q.toFinset.card : ℝ) := by
            have hcoef : c_st ≤ ((99 : ℝ) / 100) ^ 3 / (512 * (4 : ℝ) ^ r) := by
              dsimp [c_st]
              apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
              nlinarith
            exact (mul_le_mul_of_nonneg_right hcoef (sq_nonneg (n : ℝ))).trans hst
          linarith

#print axioms lemma_rank1_gap_density
#print axioms theorem_targetB_sharp_n52

end

end PermAnticoncentration
