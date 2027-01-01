module

public import PermAnticoncentration.TargetB

@[expose] public section

open scoped BigOperators
open scoped Classical

set_option maxHeartbeats 1000000

namespace PermAnticoncentration

noncomputable section

/-! ## Auxiliary lemmas -/

/-- Telescoping sum of consecutive `Fin`-indexed differences. -/
private lemma sum_fin_sub_telescope_C {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℝ) :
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

/-- Cardinality of a fiber over the first coordinate of a finset of pairs. -/
private lemma card_filter_fst_eq_C {n : ℕ} (S : Finset (Fin n × Fin n)) (i : Fin n) :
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
    have hjS : (i, j) ∈ S := (Finset.mem_filter.mp hj).2
    refine ⟨(i, j), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨hjS, rfl⟩

/-- A finite set of distinct nonnegative integers of cardinality `c` has maximum at least `c - 1`. -/
private lemma card_sub_one_le_max_int {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (g : ι → ℤ) (hinj : Set.InjOn g S)
    (hnonneg : ∀ j ∈ S, 0 ≤ g j) (hSne : S.Nonempty) :
    ∃ M : ℤ, (∃ j ∈ S, g j = M) ∧ ((S.card : ℝ) - 1 ≤ (M : ℝ)) := by
  classical
  let T : Finset ℤ := S.image g
  have hTne : T.Nonempty := Finset.image_nonempty.mpr hSne
  have hTcard : T.card = S.card := Finset.card_image_of_injOn hinj
  let M : ℤ := T.max' hTne
  have hMmem : M ∈ T := Finset.max'_mem T hTne
  have hMnonneg : 0 ≤ M := by
    rcases Finset.mem_image.mp hMmem with ⟨j0, hj0S, hj0eq⟩
    rw [← hj0eq]
    exact hnonneg j0 hj0S
  have hMle : ∀ x ∈ T, x ≤ M := by
    intro x hx
    have h := Finset.le_max' T x hx
    simpa [M] using h
  have hsub : T.image Int.toNat ⊆ Finset.range (M.toNat + 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxT, rfl⟩
    have hx0 : 0 ≤ x := by
      rcases Finset.mem_image.mp hxT with ⟨j, hjS, rfl⟩
      exact hnonneg j hjS
    have hxM : x ≤ M := hMle x hxT
    have hxy : x.toNat ≤ M.toNat := Int.toNat_le_toNat hxM
    simp only [Finset.mem_range]
    omega
  have hinj_toNat : Set.InjOn Int.toNat T := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := by
      rcases Finset.mem_image.mp hx with ⟨j, hjS, rfl⟩
      exact hnonneg j hjS
    have hy0 : 0 ≤ y := by
      rcases Finset.mem_image.mp hy with ⟨j, hjS, rfl⟩
      exact hnonneg j hjS
    have hx' : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx0
    have hy' : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy0
    have hcast : ((x.toNat : ℕ) : ℤ) = ((y.toNat : ℕ) : ℤ) := by
      rw [hxy]
    rw [hx', hy'] at hcast
    exact hcast
  have hcard_img : (T.image Int.toNat).card = T.card :=
    Finset.card_image_of_injOn hinj_toNat
  have hle : T.card ≤ M.toNat + 1 := by
    calc T.card = (T.image Int.toNat).card := hcard_img.symm
      _ ≤ (Finset.range (M.toNat + 1)).card := Finset.card_le_card hsub
      _ = M.toNat + 1 := Finset.card_range _
  have hleR : (T.card : ℝ) ≤ (M.toNat : ℝ) + 1 := by exact_mod_cast hle
  have hMnatR : (M.toNat : ℝ) = (M : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hMnonneg]
  have hScardR : (T.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hTcard
  refine ⟨M, ?_, ?_⟩
  · rcases Finset.mem_image.mp hMmem with ⟨j0, hj0S, hj0eq⟩
    exact ⟨j0, hj0S, hj0eq⟩
  · rw [hMnatR] at hleR
    linarith

/-- The integer-product predicate used in the one-sided embedding argument. -/
private def pairGood {n : ℕ} (w v : Fin n → ℝ) (B : ℕ)
    (i j k l : Fin n) : Prop :=
  ∃ m : ℤ, |m| ≤ (B : ℤ) ∧ (w i - w j) * (v k - v l) = (m : ℝ)

/-- Good pairs `(k,l)` for the difference `w i - w j` and bound `B`. -/
private def goodPairFinset {n : ℕ} (w v : Fin n → ℝ) (B : ℕ)
    (i j : Fin n) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun r =>
    pairGood w v B i j r.1 r.2

private lemma mem_goodPairFinset {n : ℕ} (w v : Fin n → ℝ) (B : ℕ)
    (i j : Fin n) (r : Fin n × Fin n) :
    r ∈ goodPairFinset w v B i j ↔ pairGood w v B i j r.1 r.2 := by
  classical
  simp [goodPairFinset]

/-- Swapping the two pairs of coordinates preserves the cardinality of a filtered quadruple set. -/
private lemma card_filter_quad_swap {n : ℕ}
    (P : Fin n → Fin n → Fin n → Fin n → Prop) :
    ((Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
        P q.1 q.2.1 q.2.2.1 q.2.2.2).card) =
    ((Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
        P q.2.2.1 q.2.2.2 q.1 q.2.1).card) := by
  classical
  apply Finset.card_bij (fun q _ => (q.2.2.1, q.2.2.2, q.1, q.2.1))
  · intro q hq
    have hqP : P q.1 q.2.1 q.2.2.1 q.2.2.2 := (Finset.mem_filter.mp hq).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using hqP
  · intro q1 hq1 q2 hq2 heq
    rcases q1 with ⟨a1, b1, c1, d1⟩
    rcases q2 with ⟨a2, b2, c2, d2⟩
    have hc : c1 = c2 := congrArg (fun q : Fin n × Fin n × Fin n × Fin n => q.1) heq
    have hd : d1 = d2 := congrArg (fun q : Fin n × Fin n × Fin n × Fin n => q.2.1) heq
    have ha : a1 = a2 := congrArg (fun q : Fin n × Fin n × Fin n × Fin n => q.2.2.1) heq
    have hb : b1 = b2 := congrArg (fun q : Fin n × Fin n × Fin n × Fin n => q.2.2.2) heq
    simp [hc, hd, ha, hb]
  · intro r hr
    rcases r with ⟨a, b, c, d⟩
    refine ⟨(c, d, a, b), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hr).2⟩

/-- Upper bound converting the one-sided embedding range bound into `5 * C1 * n`. -/
private lemma anchor_bound_le
    {n : ℕ} (hn : 100 ≤ n) (η : ℝ) (hη_lt : η < 1 / 100)
    (L : ℕ) (C1 : ℝ) (hC1 : 0 < C1)
    (hL_upper : (L : ℝ) ≤ C1 * (n : ℝ) ^ 2) :
    4 * (L : ℝ) / ((1 - η) * (n : ℝ) - 1) ≤ 5 * C1 * (n : ℝ) := by
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hden : 0 < (1 - η) * (n : ℝ) - 1 := by
    have hcoef : (99 / 100 : ℝ) ≤ 1 - η := by linarith
    have hprod : (99 / 100 : ℝ) * (n : ℝ) ≤ (1 - η) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef hnpos.le
    linarith
  rw [div_le_iff₀ hden]
  have h4L : 4 * (L : ℝ) ≤ 4 * C1 * (n : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hL_upper (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have hcore : 4 * (n : ℝ) ≤ 5 * ((1 - η) * (n : ℝ) - 1) := by
    have hcoef : (99 / 100 : ℝ) ≤ 1 - η := by linarith
    have hprod : (99 / 100 : ℝ) * (n : ℝ) ≤ (1 - η) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef hnpos.le
    have h5 := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 5)
    linarith
  have hC1n : 0 < C1 * (n : ℝ) := mul_pos hC1 hnpos
  have hmul := mul_le_mul_of_nonneg_left hcore hC1n.le
  have hleft : (C1 * (n : ℝ)) * (4 * (n : ℝ)) = 4 * C1 * (n : ℝ) ^ 2 := by ring
  have hright : (C1 * (n : ℝ)) * (5 * ((1 - η) * (n : ℝ) - 1)) =
      (5 * C1 * (n : ℝ)) * ((1 - η) * (n : ℝ) - 1) := by ring
  rw [hleft, hright] at hmul
  linarith

/-! ## Core affine invariance -/

/-- Core affine invariance of the atom count `Q` on bijections between finite sets. -/
theorem core_bijection_affine_invariance
    {n : ℕ} (I I' : Finset (Fin n))
    (w v : Fin n → ℝ) (αW αV βW βV : ℝ) (hαW : αW ≠ 0) (hαV : αV ≠ 0) (x : ℝ) :
    ∃ x' : ℝ,
      (Finset.univ.filter fun τ : I ≃ I' =>
        ∑ i : I, w i.1 * v (τ i).1 = x).card =
      (Finset.univ.filter fun τ : I ≃ I' =>
        ∑ i : I, (αW * (w i.1 - βW)) * (αV * (v (τ i).1 - βV)) = x').card := by
  classical
  let cW : ℝ := ∑ i : I, w i.1
  let cV : ℝ := ∑ l : I', v l.1
  let C : ℝ := αW * αV * (-(βV * cW) - βW * cV + βW * βV * (I.card : ℝ))
  let x' : ℝ := αW * αV * x + C
  refine ⟨x', ?_⟩
  have hfilter :
      (Finset.univ.filter fun τ : I ≃ I' =>
        ∑ i : I, w i.1 * v (τ i).1 = x) =
      (Finset.univ.filter fun τ : I ≃ I' =>
        ∑ i : I, (αW * (w i.1 - βW)) * (αV * (v (τ i).1 - βV)) = x') := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsumv : ∑ i : I, v (τ i).1 = cV := Equiv.sum_comp τ (fun l : I' => v l.1)
    have hformula :
        ∑ i : I, (αW * (w i.1 - βW)) * (αV * (v (τ i).1 - βV)) =
          αW * αV * (∑ i : I, w i.1 * v (τ i).1) + C := by
      have h1 :
          ∑ i : I, (αW * (w i.1 - βW)) * (αV * (v (τ i).1 - βV)) =
            ∑ i : I, (αW * αV * (w i.1 * v (τ i).1)
              - αW * αV * βV * w i.1
              - αW * αV * βW * v (τ i).1
              + αW * αV * βW * βV) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      have h2 :
          ∑ i : I, (αW * αV * (w i.1 * v (τ i).1)
              - αW * αV * βV * w i.1
              - αW * αV * βW * v (τ i).1
              + αW * αV * βW * βV) =
            (∑ i : I, αW * αV * (w i.1 * v (τ i).1))
              - (∑ i : I, αW * αV * βV * w i.1)
              - (∑ i : I, αW * αV * βW * v (τ i).1)
              + (∑ i : I, αW * αV * βW * βV) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have h3 :
          (∑ i : I, αW * αV * (w i.1 * v (τ i).1))
              - (∑ i : I, αW * αV * βV * w i.1)
              - (∑ i : I, αW * αV * βW * v (τ i).1)
              + (∑ i : I, αW * αV * βW * βV) =
            αW * αV * (∑ i : I, w i.1 * v (τ i).1)
              - αW * αV * βV * (∑ i : I, w i.1)
              - αW * αV * βW * (∑ i : I, v (τ i).1)
              + αW * αV * βW * βV * (I.card : ℝ) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        ring
      calc
        ∑ i : I, (αW * (w i.1 - βW)) * (αV * (v (τ i).1 - βV))
            = ∑ i : I, (αW * αV * (w i.1 * v (τ i).1)
              - αW * αV * βV * w i.1
              - αW * αV * βW * v (τ i).1
              + αW * αV * βW * βV) := h1
        _ = (∑ i : I, αW * αV * (w i.1 * v (τ i).1))
              - (∑ i : I, αW * αV * βV * w i.1)
              - (∑ i : I, αW * αV * βW * v (τ i).1)
              + (∑ i : I, αW * αV * βW * βV) := h2
        _ = αW * αV * (∑ i : I, w i.1 * v (τ i).1)
              - αW * αV * βV * (∑ i : I, w i.1)
              - αW * αV * βW * (∑ i : I, v (τ i).1)
              + αW * αV * βW * βV * (I.card : ℝ) := h3
        _ = αW * αV * (∑ i : I, w i.1 * v (τ i).1) + C := by
              rw [hsumv]
              dsimp [C, cW, cV]
              ring
    constructor
    · intro h
      rw [hformula, h]
    · intro h
      rw [hformula] at h
      have hmul : αW * αV * (∑ i : I, w i.1 * v (τ i).1) = αW * αV * x :=
        add_right_cancel h
      exact mul_left_cancel₀ (mul_ne_zero hαW hαV) hmul
  rw [hfilter]

/-! ## Lemma C1: one-sided anchor-subtraction helper -/

private lemma anchor_subtraction_one_side
    {n : ℕ} (hn : 100 ≤ n)
    (η : ℝ) (hη_pos : 0 < η) (hη_lt : η < 1 / 100)
    (w v : Fin n → ℝ) (hw : Function.Injective w) (_hv : Function.Injective v)
    (L : ℕ) (_hL : 1 ≤ L)
    (hdense : (1 - η ^ 2) * (n : ℝ) ^ 4 ≤
      ((Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
        pairGood w v L q.1 q.2.1 q.2.2.1 q.2.2.2).card : ℝ)) :
    ∃ (K : Finset (Fin n)) (α β : ℝ) (f : Fin n → ℤ),
      0 < α ∧
      (1 - 4 * η) * (n : ℝ) ≤ (K.card : ℝ) ∧
      (∀ l ∈ K, α * (v l - β) = (f l : ℝ) ∧
        0 ≤ f l ∧ (f l : ℝ) ≤ 4 * (L : ℝ) / ((1 - η) * (n : ℝ) - 1)) := by
  classical
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  let N2 : ℕ := n ^ 2
  have hN2R : (N2 : ℝ) = (n : ℝ) ^ 2 := by
    dsimp [N2]
    push_cast
    ring
  have hcard_pair_univ : (Finset.univ : Finset (Fin n × Fin n)).card = N2 := by
    dsimp [N2]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have hcard_quad_univ :
      (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).card = n ^ 4 := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  let goodQuad : ℕ :=
    ((Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter fun q =>
      pairGood w v L q.1 q.2.1 q.2.2.1 q.2.2.2).card
  let badQuadSet : Finset (Fin n × Fin n × Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter fun q =>
      ¬ pairGood w v L q.1 q.2.1 q.2.2.1 q.2.2.2
  let badQuad : ℕ := badQuadSet.card
  have hpart : goodQuad + badQuad = n ^ 4 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)))
      (p := fun q : Fin n × Fin n × Fin n × Fin n =>
        pairGood w v L q.1 q.2.1 q.2.2.1 q.2.2.2)
    rw [hcard_quad_univ] at h
    simpa [goodQuad, badQuad, badQuadSet] using h
  have hpart_real : (goodQuad : ℝ) + (badQuad : ℝ) = (n : ℝ) ^ 4 := by
    have hcast : ((goodQuad + badQuad : ℕ) : ℝ) = ((n ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast hpart
    push_cast at hcast
    exact hcast
  have hgood_dense : (1 - η ^ 2) * (n : ℝ) ^ 4 ≤ (goodQuad : ℝ) := by
    simpa [goodQuad] using hdense
  have hbad_le : (badQuad : ℝ) ≤ η ^ 2 * (n : ℝ) ^ 4 := by
    have hgood' : (n : ℝ) ^ 4 - η ^ 2 * (n : ℝ) ^ 4 ≤ (goodQuad : ℝ) := by
      have h := hgood_dense
      have hring : (1 - η ^ 2) * (n : ℝ) ^ 4 =
          (n : ℝ) ^ 4 - η ^ 2 * (n : ℝ) ^ 4 := by ring
      rwa [hring] at h
    linarith
  let badFiber : Fin n × Fin n → ℕ := fun p =>
    (badQuadSet.filter fun q => (q.1, q.2.1) = p).card
  have hbad_sum : badQuad = ∑ p : Fin n × Fin n, badFiber p := by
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
  let badPairCount : Fin n × Fin n → ℕ := fun p =>
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun r =>
      ¬ pairGood w v L p.1 p.2 r.1 r.2).card
  have hfiber_eq : ∀ p : Fin n × Fin n, badFiber p = badPairCount p := by
    intro p
    dsimp [badFiber, badPairCount]
    apply Finset.card_bij (fun q _ => (q.2.2.1, q.2.2.2))
    · intro q hq
      have hmem := Finset.mem_filter.mp hq
      have hqbad : ¬ pairGood w v L q.1 q.2.1 q.2.2.1 q.2.2.2 :=
        (Finset.mem_filter.mp hmem.1).2
      have hqpair : (q.1, q.2.1) = p := hmem.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hq_eq : q = (p.1, p.2, q.2.2.1, q.2.2.2) := by
        rcases p with ⟨p1, p2⟩
        rcases q with ⟨q1, q2, q3, q4⟩
        simp only [Prod.mk.injEq] at hqpair
        rcases hqpair with ⟨rfl, rfl⟩
        rfl
      rw [hq_eq] at hqbad
      simpa using hqbad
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
      have hrbad : ¬ pairGood w v L p.1 p.2 r.1 r.2 :=
        (Finset.mem_filter.mp hr).2
      refine ⟨(p.1, p.2, r.1, r.2), ?_, ?_⟩
      · have h1 : (p.1, p.2, r.1, r.2) ∈ badQuadSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrbad⟩
        have hpairp : ((p.1, p.2, r.1, r.2).1,
            (p.1, p.2, r.1, r.2).2.1) = p := by
          rcases p with ⟨p1, p2⟩
          rfl
        exact Finset.mem_filter.mpr ⟨h1, hpairp⟩
      · rcases r with ⟨r1, r2⟩
        rfl
  have hgood_bad_add : ∀ i j : Fin n,
      (goodPairFinset w v L i j).card + badPairCount (i, j) = N2 := by
    intro i j
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n)))
      (p := fun r : Fin n × Fin n => pairGood w v L i j r.1 r.2)
    rw [hcard_pair_univ] at h
    simpa [goodPairFinset, badPairCount] using h
  let badPairsSet : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
      η * (n : ℝ) ^ 2 < (badFiber p : ℝ)
  have hbadPairs_lt : (badPairsSet.card : ℝ) < η * (n : ℝ) ^ 2 := by
    by_cases hne : badPairsSet.Nonempty
    · have hsum_lt : (badPairsSet.card : ℝ) * (η * (n : ℝ) ^ 2) <
          ∑ p ∈ badPairsSet, (badFiber p : ℝ) := by
        calc (badPairsSet.card : ℝ) * (η * (n : ℝ) ^ 2)
            = ∑ _p ∈ badPairsSet, (η * (n : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ p ∈ badPairsSet, (badFiber p : ℝ) := by
              apply Finset.sum_lt_sum_of_nonempty hne
              intro p hp
              exact (Finset.mem_filter.mp hp).2
      have hsum_le : ∑ p ∈ badPairsSet, (badFiber p : ℝ) ≤ (badQuad : ℝ) := by
        calc ∑ p ∈ badPairsSet, (badFiber p : ℝ)
            ≤ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), (badFiber p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ badPairsSet) (fun _ _ _ => Nat.cast_nonneg _)
          _ = (badQuad : ℝ) := by
              have hcast : (badQuad : ℝ) = ∑ p : Fin n × Fin n, (badFiber p : ℝ) := by
                have h := congrArg (fun k : ℕ => (k : ℝ)) hbad_sum
                push_cast at h
                exact h
              exact hcast.symm
      have h1 : (badPairsSet.card : ℝ) * (η * (n : ℝ) ^ 2) < (badQuad : ℝ) :=
        lt_of_lt_of_le hsum_lt hsum_le
      have h2 : η ^ 2 * (n : ℝ) ^ 4 =
          (η * (n : ℝ) ^ 2) * (η * (n : ℝ) ^ 2) := by ring
      have hposN : 0 < η * (n : ℝ) ^ 2 := mul_pos hη_pos (pow_pos hnpos 2)
      have htmp : (badPairsSet.card : ℝ) * (η * (n : ℝ) ^ 2) <
          (η * (n : ℝ) ^ 2) * (η * (n : ℝ) ^ 2) := by
        calc (badPairsSet.card : ℝ) * (η * (n : ℝ) ^ 2)
            < (badQuad : ℝ) := h1
          _ ≤ η ^ 2 * (n : ℝ) ^ 4 := hbad_le
          _ = (η * (n : ℝ) ^ 2) * (η * (n : ℝ) ^ 2) := h2
      exact lt_of_mul_lt_mul_right htmp hposN.le
    · have hcard0 : badPairsSet.card = 0 := by
        by_contra hc
        have hpos : 0 < badPairsSet.card := Nat.pos_of_ne_zero hc
        exact hne (Finset.card_pos.mp hpos)
      have hposN : 0 < η * (n : ℝ) ^ 2 := mul_pos hη_pos (pow_pos hnpos 2)
      rw [hcard0]
      simpa using hposN
  let badJ : Fin n → ℕ := fun i =>
    ((Finset.univ : Finset (Fin n)).filter fun j =>
      η * (n : ℝ) ^ 2 < (badFiber (i, j) : ℝ)).card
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
        ((Finset.univ : Finset (Fin n)).filter fun j =>
          η * (n : ℝ) ^ 2 < (badFiber (i, j) : ℝ)) := by
      ext j
      simp [badPairsSet]
    calc (badPairsSet.filter fun p : Fin n × Fin n => p.1 = i).card
        = ((Finset.univ : Finset (Fin n)).filter fun j => (i, j) ∈ badPairsSet).card :=
          card_filter_fst_eq_C badPairsSet i
      _ = ((Finset.univ : Finset (Fin n)).filter fun j =>
            η * (n : ℝ) ^ 2 < (badFiber (i, j) : ℝ)).card := congrArg Finset.card hsets
      _ = badJ i := rfl
  have hex_i : ∃ i : Fin n, (badJ i : ℝ) < η * (n : ℝ) := by
    by_contra h
    push Not at h
    have hle_sum : ∑ _i : Fin n, (η * (n : ℝ)) ≤ ∑ i : Fin n, (badJ i : ℝ) :=
      Finset.sum_le_sum fun i _ => h i
    have hleft : (∑ _i : Fin n, (η * (n : ℝ))) = (n : ℝ) * (η * (n : ℝ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hright : (∑ i : Fin n, (badJ i : ℝ)) = (badPairsSet.card : ℝ) := by
      have hcast : (badPairsSet.card : ℝ) = ∑ i : Fin n, (badJ i : ℝ) := by
        have h := congrArg (fun k : ℕ => (k : ℝ)) hbadPairs_sum
        push_cast at h
        exact h
      exact hcast.symm
    have h1 : (n : ℝ) * (η * (n : ℝ)) ≤ (badPairsSet.card : ℝ) := by
      calc (n : ℝ) * (η * (n : ℝ)) = ∑ _i : Fin n, (η * (n : ℝ)) := hleft.symm
        _ ≤ ∑ i : Fin n, (badJ i : ℝ) := hle_sum
        _ = (badPairsSet.card : ℝ) := hright
    have h2 : (badPairsSet.card : ℝ) < (n : ℝ) * (η * (n : ℝ)) := by
      have hring : (n : ℝ) * (η * (n : ℝ)) = η * (n : ℝ) ^ 2 := by ring
      rw [hring]
      exact hbadPairs_lt
    linarith
  obtain ⟨iStar, hiStar⟩ := hex_i
  let J0 : Finset (Fin n) :=
    (Finset.univ : Finset (Fin n)).filter fun j =>
      (badFiber (iStar, j) : ℝ) ≤ η * (n : ℝ) ^ 2
  have hJ0_badJ : J0.card + badJ iStar = n := by
    have hpart0 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n)))
      (p := fun j : Fin n => (badFiber (iStar, j) : ℝ) ≤ η * (n : ℝ) ^ 2)
    rw [show (Finset.univ : Finset (Fin n)).card = n by simp] at hpart0
    have hbadJ_eq : badJ iStar =
        ((Finset.univ : Finset (Fin n)).filter fun j =>
          ¬ ((badFiber (iStar, j) : ℝ) ≤ η * (n : ℝ) ^ 2)).card := by
      dsimp [badJ]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h1 h2
        linarith
      · intro h
        exact not_le.mp h
    rw [hbadJ_eq]
    simpa [J0] using hpart0
  have hJ0_gt : (1 - η) * (n : ℝ) < (J0.card : ℝ) := by
    have hreal : (J0.card : ℝ) + (badJ iStar : ℝ) = (n : ℝ) := by
      have hcast := congrArg (fun k : ℕ => (k : ℝ)) hJ0_badJ
      push_cast at hcast
      exact hcast
    have hsub : (n : ℝ) - η * (n : ℝ) < (J0.card : ℝ) := by
      linarith
    have hring : (1 - η) * (n : ℝ) = (n : ℝ) - η * (n : ℝ) := by ring
    rw [hring]
    exact hsub
  have hJ0_card_pos : 0 < J0.card := by
    have hpos : (0 : ℝ) < (J0.card : ℝ) := by
      have hcoef : (0 : ℝ) < 1 - η := by linarith
      have hprod : 0 < (1 - η) * (n : ℝ) := mul_pos hcoef hnpos
      linarith
    exact_mod_cast hpos
  have hJ0ne : J0.Nonempty := Finset.card_pos.mp hJ0_card_pos
  have hgood_card_L : ∀ j ∈ J0,
      (1 - η) * (n : ℝ) ^ 2 ≤ ((goodPairFinset w v L iStar j).card : ℝ) := by
    intro j hj
    have hbad : (badFiber (iStar, j) : ℝ) ≤ η * (n : ℝ) ^ 2 :=
      (Finset.mem_filter.mp hj).2
    have hadd0 := hgood_bad_add iStar j
    have hfib := hfiber_eq (iStar, j)
    have hadd : (goodPairFinset w v L iStar j).card + badFiber (iStar, j) = N2 := by
      have hfib' : badPairCount (iStar, j) = badFiber (iStar, j) := hfib.symm
      rw [hfib'] at hadd0
      exact hadd0
    have haddR : ((goodPairFinset w v L iStar j).card : ℝ) +
        (badFiber (iStar, j) : ℝ) = (n : ℝ) ^ 2 := by
      have hcast := congrArg (fun k : ℕ => (k : ℝ)) hadd
      push_cast at hcast
      rw [hN2R] at hcast
      exact hcast
    have hgoal : (1 - η) * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 - η * (n : ℝ) ^ 2 := by ring
    rw [hgoal]
    linarith
  have hsubset_pair : ∀ j ∈ J0, ∀ j' ∈ J0,
      goodPairFinset w v L iStar j ∩ goodPairFinset w v L iStar j' ⊆
        goodPairFinset w v (2 * L) j j' := by
    intro j hj j' hj' r hr
    rcases Finset.mem_inter.mp hr with ⟨hr1, hr2⟩
    have h1 : pairGood w v L iStar j r.1 r.2 :=
      (mem_goodPairFinset w v L iStar j r).mp hr1
    have h2 : pairGood w v L iStar j' r.1 r.2 :=
      (mem_goodPairFinset w v L iStar j' r).mp hr2
    unfold pairGood at h1 h2
    rcases h1 with ⟨m1, hm1, heq1⟩
    rcases h2 with ⟨m2, hm2, heq2⟩
    apply (mem_goodPairFinset w v (2 * L) j j' r).mpr
    unfold pairGood
    refine ⟨m2 - m1, ?_, ?_⟩
    · have htri : |m2 - m1| ≤ |m2| + |m1| := by
        calc |m2 - m1| = |m2 + (-m1)| := by rw [sub_eq_add_neg]
          _ ≤ |m2| + |-m1| := abs_add_le _ _
          _ = |m2| + |m1| := by rw [abs_neg]
      have hsum : |m2| + |m1| ≤ ((2 * L : ℕ) : ℤ) := by
        calc |m2| + |m1| ≤ (L : ℤ) + (L : ℤ) := add_le_add hm2 hm1
          _ = ((2 * L : ℕ) : ℤ) := by push_cast; ring
      exact le_trans htri hsum
    · calc (w j - w j') * (v r.1 - v r.2)
          = ((w iStar - w j') * (v r.1 - v r.2)) -
            ((w iStar - w j) * (v r.1 - v r.2)) := by ring
        _ = (m2 : ℝ) - (m1 : ℝ) := by rw [heq2, heq1]
        _ = ((m2 - m1 : ℤ) : ℝ) := by push_cast; ring
  have hPair2L : ∀ j ∈ J0, ∀ j' ∈ J0,
      (1 - 2 * η) * (n : ℝ) ^ 2 ≤
        ((goodPairFinset w v (2 * L) j j').card : ℝ) := by
    intro j hj j' hj'
    have hA := hgood_card_L j hj
    have hB := hgood_card_L j' hj'
    have hcard_sub := Finset.card_le_card (hsubset_pair j hj j' hj')
    have hunion_le : (goodPairFinset w v L iStar j ∪
        goodPairFinset w v L iStar j').card ≤ N2 := by
      calc (goodPairFinset w v L iStar j ∪
            goodPairFinset w v L iStar j').card
          ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
              Finset.card_le_card (Finset.subset_univ _)
        _ = N2 := hcard_pair_univ
    have hUI := Finset.card_union_add_card_inter
      (goodPairFinset w v L iStar j) (goodPairFinset w v L iStar j')
    have hUIreal :
        (((goodPairFinset w v L iStar j ∪
          goodPairFinset w v L iStar j').card : ℕ) : ℝ) +
        (((goodPairFinset w v L iStar j ∩
          goodPairFinset w v L iStar j').card : ℕ) : ℝ) =
        ((goodPairFinset w v L iStar j).card : ℝ) +
        ((goodPairFinset w v L iStar j').card : ℝ) := by
      have hcast := congrArg (fun k : ℕ => (k : ℝ)) hUI
      push_cast at hcast
      exact hcast
    have hunionR :
        (((goodPairFinset w v L iStar j ∪
          goodPairFinset w v L iStar j').card : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hcast : (((goodPairFinset w v L iStar j ∪
          goodPairFinset w v L iStar j').card : ℕ) : ℝ) ≤ (N2 : ℝ) := by
        exact_mod_cast hunion_le
      rwa [hN2R] at hcast
    have hGgeI :
        (((goodPairFinset w v L iStar j ∩
          goodPairFinset w v L iStar j').card : ℕ) : ℝ) ≤
        ((goodPairFinset w v (2 * L) j j').card : ℝ) := by
      exact_mod_cast hcard_sub
    have hgoal : (1 - 2 * η) * (n : ℝ) ^ 2 =
        2 * ((1 - η) * (n : ℝ) ^ 2) - (n : ℝ) ^ 2 := by ring
    rw [hgoal]
    linarith
  let m : ℕ := J0.card
  have hm_big : (1 - η) * (n : ℝ) < (m : ℝ) := by simpa [m] using hJ0_gt
  have himg_card : (J0.image w).card = m := by
    dsimp [m]
    exact Finset.card_image_of_injective J0 hw
  have hm_ge2 : 2 ≤ m := by
    have hbig99 : (99 : ℝ) < (m : ℝ) := by
      have hcoef : (99 / 100 : ℝ) ≤ 1 - η := by linarith
      have hprod : (99 / 100 : ℝ) * (n : ℝ) ≤ (1 - η) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef hnpos.le
      linarith
    have : (2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hm_ge1 : 1 ≤ m := by omega
  let u : Fin m ↪o ℝ := (J0.image w).orderEmbOfFin himg_card
  have hu_mem : ∀ t : Fin m, u t ∈ J0.image w := fun t =>
    Finset.orderEmbOfFin_mem (J0.image w) himg_card t
  let d : Fin (m - 1) → ℝ := fun t =>
    u ⟨t.1 + 1, by have := t.2; omega⟩ - u ⟨t.1, by have := t.2; omega⟩
  have hd_ne : (Finset.univ : Finset (Fin (m - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨t0, _ht0_mem, ht0_min⟩ :=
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
    exact sum_fin_sub_telescope_C (by omega : 1 ≤ m) (fun t : Fin m => u t)
  have hlarge_ge : ((m - 1 : ℕ) : ℝ) * Δsmall ≤ Δlarge := by
    have hsum_le : ∑ t : Fin (m - 1), Δsmall ≤ ∑ t : Fin (m - 1), d t := by
      apply Finset.sum_le_sum
      intro t ht
      exact ht0_min' t
    have hconst : (∑ _t : Fin (m - 1), Δsmall) = ((m - 1 : ℕ) : ℝ) * Δsmall := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst, htele_u] at hsum_le
    exact hsum_le
  have hu_mem0 : u ⟨t0.1, by have := t0.2; omega⟩ ∈ J0.image w := hu_mem _
  have hu_mem1 : u ⟨t0.1 + 1, by have := t0.2; omega⟩ ∈ J0.image w := hu_mem _
  rcases Finset.mem_image.mp hu_mem0 with ⟨j0', hj0'_J, hj0'_eq⟩
  rcases Finset.mem_image.mp hu_mem1 with ⟨j0, hj0_J, hj0_eq⟩
  have hΔsmall_eq : Δsmall = w j0 - w j0' := by
    dsimp [Δsmall, d]
    rw [← hj0_eq, ← hj0'_eq]
  have hu_last_mem : u ⟨m - 1, by omega⟩ ∈ J0.image w := hu_mem _
  have hu_zero_mem : u ⟨0, by omega⟩ ∈ J0.image w := hu_mem _
  rcases Finset.mem_image.mp hu_last_mem with ⟨j1, hj1_J, hj1_eq⟩
  rcases Finset.mem_image.mp hu_zero_mem with ⟨j1', hj1'_J, hj1'_eq⟩
  have hΔlarge_eq : Δlarge = w j1 - w j1' := by
    dsimp [Δlarge]
    rw [← hj1_eq, ← hj1'_eq]
  have hSmall := hPair2L j0 hj0_J j0' hj0'_J
  have hLarge := hPair2L j1 hj1_J j1' hj1'_J
  let A2 : Finset (Fin n × Fin n) := goodPairFinset w v (2 * L) j0 j0'
  let B2 : Finset (Fin n × Fin n) := goodPairFinset w v (2 * L) j1 j1'
  let E : Finset (Fin n × Fin n) := A2 ∩ B2
  have hE_card : (1 - 4 * η) * (n : ℝ) ^ 2 ≤ (E.card : ℝ) := by
    change (1 - 4 * η) * (n : ℝ) ^ 2 ≤ ((A2 ∩ B2).card : ℝ)
    have hA2 : (1 - 2 * η) * (n : ℝ) ^ 2 ≤ (A2.card : ℝ) := by simpa [A2] using hSmall
    have hB2 : (1 - 2 * η) * (n : ℝ) ^ 2 ≤ (B2.card : ℝ) := by simpa [B2] using hLarge
    have hunion_le : (A2 ∪ B2).card ≤ N2 := by
      calc (A2 ∪ B2).card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = N2 := hcard_pair_univ
    have hunionR : (((A2 ∪ B2).card : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hcast : (((A2 ∪ B2).card : ℕ) : ℝ) ≤ (N2 : ℝ) := by
        exact_mod_cast hunion_le
      rwa [hN2R] at hcast
    have hUI := Finset.card_union_add_card_inter A2 B2
    have hUIreal : (((A2 ∪ B2).card : ℕ) : ℝ) + (((A2 ∩ B2).card : ℕ) : ℝ) =
        (A2.card : ℝ) + (B2.card : ℝ) := by
      have hcast := congrArg (fun k : ℕ => (k : ℝ)) hUI
      push_cast at hcast
      exact hcast
    have hgoal : (1 - 4 * η) * (n : ℝ) ^ 2 =
        2 * ((1 - 2 * η) * (n : ℝ) ^ 2) - (n : ℝ) ^ 2 := by ring
    rw [hgoal]
    linarith
  let Kfib : Fin n → Finset (Fin n) := fun k =>
    (Finset.univ : Finset (Fin n)).filter fun l => (k, l) ∈ E
  have hE_sum : E.card = ∑ k : Fin n, (Kfib k).card := by
    have hfiber := Finset.card_eq_sum_card_fiberwise
      (f := fun p : Fin n × Fin n => p.1)
      (s := E) (t := (Finset.univ : Finset (Fin n)))
      (H := fun p _ => Finset.mem_univ _)
    rw [hfiber]
    apply Finset.sum_congr rfl
    intro k hk
    calc (E.filter fun p : Fin n × Fin n => p.1 = k).card
        = ((Finset.univ : Finset (Fin n)).filter fun j => (k, j) ∈ E).card :=
          card_filter_fst_eq_C E k
      _ = (Kfib k).card := rfl
  have hex_k : ∃ k : Fin n, (1 - 4 * η) * (n : ℝ) ≤ ((Kfib k).card : ℝ) := by
    by_contra h
    push Not at h
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hsum_lt : (∑ k : Fin n, ((Kfib k).card : ℝ)) <
        ∑ _k : Fin n, ((1 - 4 * η) * (n : ℝ)) := by
      apply Finset.sum_lt_sum_of_nonempty hne
      intro k hk
      exact h k
    have hleft : (∑ k : Fin n, ((Kfib k).card : ℝ)) = (E.card : ℝ) := by
      have hcast := congrArg (fun k : ℕ => (k : ℝ)) hE_sum
      push_cast at hcast
      exact hcast.symm
    have hright : (∑ _k : Fin n, ((1 - 4 * η) * (n : ℝ))) =
        (n : ℝ) * ((1 - 4 * η) * (n : ℝ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hltE : (E.card : ℝ) < (n : ℝ) * ((1 - 4 * η) * (n : ℝ)) := by
      calc (E.card : ℝ) = ∑ k : Fin n, ((Kfib k).card : ℝ) := hleft.symm
        _ < ∑ _k : Fin n, ((1 - 4 * η) * (n : ℝ)) := hsum_lt
        _ = (n : ℝ) * ((1 - 4 * η) * (n : ℝ)) := hright
    have hringE : (n : ℝ) * ((1 - 4 * η) * (n : ℝ)) =
        (1 - 4 * η) * (n : ℝ) ^ 2 := by ring
    rw [hringE] at hltE
    linarith
  obtain ⟨kStar, hkStar⟩ := hex_k
  let K : Finset (Fin n) := Kfib kStar
  have hK_card : (1 - 4 * η) * (n : ℝ) ≤ (K.card : ℝ) := by
    simpa [K] using hkStar
  have hK_pair_gen : ∀ (j j' : Fin n) (Δ : ℝ),
      Δ = w j - w j' →
      (∀ x ∈ K, (kStar, x) ∈ goodPairFinset w v (2 * L) j j') →
      ∀ l ∈ K, ∀ l' ∈ K,
        ∃ m : ℤ, |m| ≤ ((4 * L : ℕ) : ℤ) ∧ Δ * (v l - v l') = (m : ℝ) := by
    intro j j' Δ hΔ hmemK l hl l' hl'
    have hsingle : ∀ x ∈ K, ∃ m : ℤ, |m| ≤ ((2 * L : ℕ) : ℤ) ∧
        Δ * (v kStar - v x) = (m : ℝ) := by
      intro x hx
      have hg : pairGood w v (2 * L) j j' kStar x := by
        simpa using (mem_goodPairFinset w v (2 * L) j j' (kStar, x)).mp (hmemK x hx)
      unfold pairGood at hg
      rcases hg with ⟨m, hm, heq⟩
      refine ⟨m, hm, ?_⟩
      rw [hΔ]
      exact heq
    rcases hsingle l hl with ⟨m1, hm1, heq1⟩
    rcases hsingle l' hl' with ⟨m2, hm2, heq2⟩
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
    · calc Δ * (v l - v l')
          = Δ * (v kStar - v l') - Δ * (v kStar - v l) := by ring
        _ = (m2 : ℝ) - (m1 : ℝ) := by rw [heq2, heq1]
        _ = ((m2 - m1 : ℤ) : ℝ) := by push_cast; ring
  have hK_E : ∀ x ∈ K, (kStar, x) ∈ E := by
    intro x hx
    simpa [K, Kfib] using hx
  have hK_A2 : ∀ x ∈ K, (kStar, x) ∈ goodPairFinset w v (2 * L) j0 j0' := by
    intro x hx
    have hmem := Finset.mem_inter.mp (by simpa [E] using hK_E x hx)
    simpa [A2] using hmem.1
  have hK_B2 : ∀ x ∈ K, (kStar, x) ∈ goodPairFinset w v (2 * L) j1 j1' := by
    intro x hx
    have hmem := Finset.mem_inter.mp (by simpa [E] using hK_E x hx)
    simpa [B2] using hmem.2
  have hK_pair_small := hK_pair_gen j0 j0' Δsmall hΔsmall_eq hK_A2
  have hK_pair_large := hK_pair_gen j1 j1' Δlarge hΔlarge_eq hK_B2
  have hKne : K.Nonempty := by
    have hposR : (0 : ℝ) < (K.card : ℝ) := by
      have hcoef : (0 : ℝ) < 1 - 4 * η := by linarith
      have hprod : 0 < (1 - 4 * η) * (n : ℝ) := mul_pos hcoef hnpos
      linarith
    have hposN : 0 < K.card := by exact_mod_cast hposR
    exact Finset.card_pos.mp hposN
  obtain ⟨lMin, hlMinK, hlMin_le⟩ := Finset.exists_min_image K v hKne
  let α : ℝ := Δsmall
  let β : ℝ := v lMin
  let f : Fin n → ℤ := fun l =>
    if h : l ∈ K then Classical.choose (hK_pair_small l h lMin hlMinK) else 0
  have hf_spec : ∀ l ∈ K, |f l| ≤ ((4 * L : ℕ) : ℤ) ∧
      α * (v l - β) = (f l : ℝ) := by
    intro l hl
    have hch := Classical.choose_spec (hK_pair_small l hl lMin hlMinK)
    have hfl : f l = Classical.choose (hK_pair_small l hl lMin hlMinK) := by
      dsimp [f]
      rw [dif_pos hl]
    rw [hfl]
    simpa [α, β] using hch
  refine ⟨K, α, β, f, hΔsmall_pos, hK_card, ?_⟩
  intro l hl
  have hspec := hf_spec l hl
  have heq : α * (v l - β) = (f l : ℝ) := hspec.2
  refine ⟨heq, ?_, ?_⟩
  · have hnonnegR : (0 : ℝ) ≤ (f l : ℝ) := by
      rw [← heq]
      apply mul_nonneg hΔsmall_pos.le
      exact sub_nonneg.mpr (by simpa [β] using hlMin_le l hl)
    exact_mod_cast hnonnegR
  · rcases hK_pair_large l hl lMin hlMinK with ⟨m2, hm2abs, hm2eq⟩
    have hf_ge : (f l : ℝ) = Δsmall * (v l - v lMin) := heq.symm
    have hratio : Δsmall / Δlarge ≤ 1 / ((m : ℝ) - 1) := by
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
        linarith
      have hcast_m1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        simp [Nat.cast_sub hm_ge1]
      have hlarge_ge' : ((m : ℝ) - 1) * Δsmall ≤ Δlarge := by
        have h := hlarge_ge
        rwa [hcast_m1] at h
      rw [div_le_div_iff₀ hΔlarge_pos hm1_pos]
      calc Δsmall * ((m : ℝ) - 1) = ((m : ℝ) - 1) * Δsmall := by ring
        _ ≤ Δlarge := hlarge_ge'
        _ = 1 * Δlarge := by ring
    have hm2_le_int : m2 ≤ ((4 * L : ℕ) : ℤ) := le_trans (le_abs_self m2) hm2abs
    have hm2_le_real : (m2 : ℝ) ≤ 4 * (L : ℝ) := by
      have hcast : (m2 : ℝ) ≤ (((4 * L : ℕ) : ℤ) : ℝ) := by exact_mod_cast hm2_le_int
      have h4L : (((4 * L : ℕ) : ℤ) : ℝ) = 4 * (L : ℝ) := by push_cast; ring
      linarith
    have hmul1 : (Δsmall / Δlarge) * (m2 : ℝ) ≤
        (Δsmall / Δlarge) * (4 * (L : ℝ)) :=
      mul_le_mul_of_nonneg_left hm2_le_real
        (div_nonneg hΔsmall_pos.le hΔlarge_pos.le)
    have hmul2 : (Δsmall / Δlarge) * (4 * (L : ℝ)) ≤
        (1 / ((m : ℝ) - 1)) * (4 * (L : ℝ)) :=
      mul_le_mul_of_nonneg_right hratio
        (mul_nonneg (by norm_num) (Nat.cast_nonneg L))
    have hstep1 : (f l : ℝ) = (Δsmall / Δlarge) * (m2 : ℝ) := by
      have hdiv : (Δsmall / Δlarge) * (Δlarge * (v l - v lMin)) =
          Δsmall * (v l - v lMin) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hΔlarge_pos.ne']
      calc (f l : ℝ) = Δsmall * (v l - v lMin) := hf_ge
        _ = (Δsmall / Δlarge) * (Δlarge * (v l - v lMin)) := hdiv.symm
        _ = (Δsmall / Δlarge) * (m2 : ℝ) := by rw [hm2eq]
    have hfrac_eq : (1 / ((m : ℝ) - 1)) * (4 * (L : ℝ)) =
        4 * (L : ℝ) / ((m : ℝ) - 1) := by
      rw [one_div, div_eq_mul_inv, mul_comm]
    have hden_pos : 0 < (1 - η) * (n : ℝ) - 1 := by
      have hcoef : (99 / 100 : ℝ) ≤ 1 - η := by linarith
      have hprod : (99 / 100 : ℝ) * (n : ℝ) ≤ (1 - η) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef hnpos.le
      linarith
    have hfinal : 4 * (L : ℝ) / ((m : ℝ) - 1) ≤
        4 * (L : ℝ) / ((1 - η) * (n : ℝ) - 1) := by
      apply div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Nat.cast_nonneg L))
        hden_pos
      linarith
    calc (f l : ℝ)
        = (Δsmall / Δlarge) * (m2 : ℝ) := hstep1
      _ ≤ (1 / ((m : ℝ) - 1)) * (4 * (L : ℝ)) := le_trans hmul1 hmul2
      _ = 4 * (L : ℝ) / ((m : ℝ) - 1) := hfrac_eq
      _ ≤ 4 * (L : ℝ) / ((1 - η) * (n : ℝ) - 1) := hfinal

/-! ## Lemma C1: double anchor-subtraction -/

/-- Lemma C1: Independent double anchor-subtraction into integer intervals. -/
theorem lemma_C1_double_embedding
    {n : ℕ} (hn : 100 ≤ n)
    (δ0 : ℝ) (hδ0_pos : 0 < δ0) (hδ0_lt : δ0 < 1 / 100)
    (w v : Fin n → ℝ) (hw : Function.Injective w) (hv : Function.Injective v)
    (g : ℝ) (hg : g ≠ 0) (L : ℕ) (hL : 1 ≤ L) (C1 : ℝ) (hC1 : 0 < C1)
    (hL_upper : (L : ℝ) ≤ C1 * (n : ℝ) ^ 2)
    (Q : Finset ℝ)
    (hQ : ∀ y : ℝ, y ∈ Q ↔ ∃ m : ℤ, |m| ≤ (L : ℤ) ∧ y = (m : ℝ) * g)
    (hdense : (1 - (δ0 / 4) ^ 2) * (n : ℝ) ^ 4 ≤ (quadCount w v Q : ℝ)) :
    ∃ (J K : Finset (Fin n)) (αW αV βW βV : ℝ) (wInt vInt : Fin n → ℤ),
      0 < αW ∧ 0 < αV ∧
      (1 - δ0) * (n : ℝ) ≤ (J.card : ℝ) ∧
      (1 - δ0) * (n : ℝ) ≤ (K.card : ℝ) ∧
      (∀ j ∈ J, αW * (w j - βW) = (wInt j : ℝ) ∧ 0 ≤ wInt j ∧ (wInt j : ℝ) ≤ 5 * C1 * (n : ℝ)) ∧
      (∀ l ∈ K, αV * (v l - βV) = (vInt l : ℝ) ∧ 0 ≤ vInt l ∧ (vInt l : ℝ) ≤ 5 * C1 * (n : ℝ)) := by
  classical
  let η : ℝ := δ0 / 4
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hη_lt : η < 1 / 100 := by dsimp [η]; linarith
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
          push_cast
          ring
    · rintro ⟨m, hm, rfl⟩
      rcases le_total 0 g with hg0 | hg0
      · exact ⟨m, hm, by rw [abs_of_nonneg hg0]⟩
      · refine ⟨-m, ?_, ?_⟩
        · rwa [abs_neg]
        · rw [abs_of_nonpos hg0]
          push_cast
          ring
  have hmem_iff : ∀ (i j k l : Fin n),
      quadProd w v (i, j, k, l) ∈ Q ↔ pairGood w' v L i j k l := by
    intro i j k l
    rw [hQ_abs]
    unfold pairGood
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
      exact ⟨m, hm, by rw [hquad_scale i j k l, hEq]; ring⟩
  have hquad_eq : quadCount w v Q =
      ((Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
        pairGood w' v L q.1 q.2.1 q.2.2.1 q.2.2.2).card) := by
    dsimp [quadCount]
    congr 1
    ext q
    rcases q with ⟨i, j, k, l⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem_iff i j k l
  have hdense_w' : (1 - η ^ 2) * (n : ℝ) ^ 4 ≤
      (((Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
        pairGood w' v L q.1 q.2.1 q.2.2.1 q.2.2.2).card) : ℝ) := by
    have h := hdense
    rw [hquad_eq] at h
    have hη2 : η ^ 2 = (δ0 / 4) ^ 2 := by rfl
    rw [hη2]
    exact h
  obtain ⟨K, αV, βV, vInt, hαV_pos, hK_card_η, hK_prop⟩ :=
    anchor_subtraction_one_side hn η hη_pos hη_lt w' v hw'_inj hv L hL hdense_w'
  have hdense_swap : (1 - η ^ 2) * (n : ℝ) ^ 4 ≤
      (((Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
        pairGood v w' L q.1 q.2.1 q.2.2.1 q.2.2.2).card) : ℝ) := by
    have hpred : ∀ q : Fin n × Fin n × Fin n × Fin n,
        pairGood v w' L q.1 q.2.1 q.2.2.1 q.2.2.2 ↔
          pairGood w' v L q.2.2.1 q.2.2.2 q.1 q.2.1 := by
      intro q
      unfold pairGood
      constructor
      · rintro ⟨m, hm, heq⟩
        exact ⟨m, hm, by rw [mul_comm]; exact heq⟩
      · rintro ⟨m, hm, heq⟩
        exact ⟨m, hm, by rw [mul_comm]; exact heq⟩
    have hcard1 :
        ((Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
          pairGood v w' L q.1 q.2.1 q.2.2.1 q.2.2.2).card) =
        ((Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
          pairGood w' v L q.2.2.1 q.2.2.2 q.1 q.2.1).card) := by
      congr 1
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpred q
    have hcard2 :
        ((Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
          pairGood w' v L q.2.2.1 q.2.2.2 q.1 q.2.1).card) =
        ((Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
          pairGood w' v L q.1 q.2.1 q.2.2.1 q.2.2.2).card) :=
      (card_filter_quad_swap (fun a b c d => pairGood w' v L a b c d)).symm
    have hcard_total :
        ((Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
          pairGood v w' L q.1 q.2.1 q.2.2.1 q.2.2.2).card) =
        ((Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
          pairGood w' v L q.1 q.2.1 q.2.2.1 q.2.2.2).card) :=
      hcard1.trans hcard2
    rw [hcard_total]
    exact hdense_w'
  obtain ⟨J, αW', βW', wInt, hαW'_pos, hJ_card_η, hJ_prop⟩ :=
    anchor_subtraction_one_side hn η hη_pos hη_lt v w' hv hw'_inj L hL hdense_swap
  let αW : ℝ := αW' / |g|
  let βW : ℝ := βW' * |g|
  have hαW_pos : 0 < αW := div_pos hαW'_pos hGpos
  have htransform_W : ∀ j : Fin n, αW * (w j - βW) = αW' * (w' j - βW') := by
    intro j
    apply mul_right_cancel₀ hGne
    dsimp [αW, βW, w']
    calc ((αW' / |g|) * (w j - βW' * |g|)) * |g|
        = ((αW' / |g|) * |g|) * (w j - βW' * |g|) := by ring
      _ = αW' * (w j - βW' * |g|) := by rw [div_mul_cancel₀ _ hGne]
      _ = αW' * ((w j / |g|) * |g| - βW' * |g|) := by rw [div_mul_cancel₀ _ hGne]
      _ = (αW' * (w j / |g| - βW')) * |g| := by ring
  have hfrac_le : 4 * (L : ℝ) / ((1 - η) * (n : ℝ) - 1) ≤ 5 * C1 * (n : ℝ) :=
    anchor_bound_le hn η hη_lt L C1 hC1 hL_upper
  have h4η : 4 * η = δ0 := by dsimp [η]; ring
  have hJ_card_final : (1 - δ0) * (n : ℝ) ≤ (J.card : ℝ) := by
    have h := hJ_card_η
    rwa [h4η] at h
  have hK_card_final : (1 - δ0) * (n : ℝ) ≤ (K.card : ℝ) := by
    have h := hK_card_η
    rwa [h4η] at h
  have hJ_final : ∀ j ∈ J, αW * (w j - βW) = (wInt j : ℝ) ∧
      0 ≤ wInt j ∧ (wInt j : ℝ) ≤ 5 * C1 * (n : ℝ) := by
    intro j hj
    obtain ⟨heq, h0, hle⟩ := hJ_prop j hj
    refine ⟨?_, h0, le_trans hle hfrac_le⟩
    rw [htransform_W j]
    exact heq
  have hK_final : ∀ l ∈ K, αV * (v l - βV) = (vInt l : ℝ) ∧
      0 ≤ vInt l ∧ (vInt l : ℝ) ≤ 5 * C1 * (n : ℝ) := by
    intro l hl
    obtain ⟨heq, h0, hle⟩ := hK_prop l hl
    exact ⟨heq, h0, le_trans hle hfrac_le⟩
  exact ⟨J, K, αW, αV, βW, βV, wInt, vInt, hαW_pos, hαV_pos,
    hJ_card_final, hK_card_final, hJ_final, hK_final⟩

/-! ## Lemma C2: iterative prime-congruence stripping -/

/-- Non-concentration modulo every prime. -/
def PrimeNonConcentrated {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℤ) (η : ℝ) : Prop :=
  ∀ (p : ℕ), Nat.Prime p → ∀ (r : ℤ),
    ((S.filter fun i => f i % (p : ℤ) = r).card : ℝ) ≤ (1 - η) * (S.card : ℝ)

/-- Lemma C2: iterative prime-congruence stripping. -/
theorem lemma_C2_prime_stripping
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
      PrimeNonConcentrated Jcl fcl η0 := by
  classical
  let R0 : ℕ := Nat.ceil (Real.logb 2 (2 * C2 + 2))
  let η0 : ℝ := δ0 / (10 * (max 1 R0 : ℝ))
  change ∃ (Jcl : Finset (Fin n)) (fcl : Fin n → ℤ) (P : ℕ) (shift : ℤ),
      Jcl ⊆ J ∧
      0 < P ∧
      (1 - 2 * δ0) * (n : ℝ) ≤ (Jcl.card : ℝ) ∧
      (∀ j ∈ Jcl, f j = (P : ℤ) * fcl j + shift) ∧
      (∀ j ∈ Jcl, 0 ≤ fcl j ∧ (fcl j : ℝ) ≤ C2 * (n : ℝ)) ∧
      Set.InjOn fcl Jcl ∧
      PrimeNonConcentrated Jcl fcl η0
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hC2pos : 0 < C2 := lt_of_lt_of_le zero_lt_one hC2
  have hmax1 : (1 : ℝ) ≤ (max 1 R0 : ℝ) := le_max_left (1 : ℝ) (R0 : ℝ)
  have hmax_ge : (R0 : ℝ) ≤ (max 1 R0 : ℝ) := le_max_right (1 : ℝ) (R0 : ℝ)
  have hmax_pos : (0 : ℝ) < (max 1 R0 : ℝ) := lt_of_lt_of_le zero_lt_one hmax1
  have hη0_pos : 0 < η0 := by
    dsimp [η0]
    apply div_pos hδ0_pos
    have hpos : (0 : ℝ) < 10 * (max 1 R0 : ℝ) := mul_pos (by norm_num) hmax_pos
    exact hpos
  have hη0_le : η0 ≤ δ0 / 10 := by
    dsimp [η0]
    apply div_le_div_of_nonneg_left hδ0_pos.le (by norm_num : (0 : ℝ) < 10)
    linarith
  have hη0_lt1 : η0 < 1 := by linarith
  have hden_max_ne : (10 * (max 1 R0 : ℝ)) ≠ 0 := by
    have hpos : (0 : ℝ) < 10 * (max 1 R0 : ℝ) := mul_pos (by norm_num) hmax_pos
    exact hpos.ne'
  have hR0η : (R0 : ℝ) * η0 ≤ δ0 / 10 := by
    calc (R0 : ℝ) * η0
        ≤ (max 1 R0 : ℝ) * η0 := mul_le_mul_of_nonneg_right hmax_ge hη0_pos.le
      _ = (max 1 R0 : ℝ) * (δ0 / (10 * (max 1 R0 : ℝ))) := by rfl
      _ = δ0 / 10 := by
            apply mul_right_cancel₀ hden_max_ne
            calc ((max 1 R0 : ℝ) * (δ0 / (10 * (max 1 R0 : ℝ)))) *
                  (10 * (max 1 R0 : ℝ))
                = (max 1 R0 : ℝ) *
                  ((δ0 / (10 * (max 1 R0 : ℝ))) * (10 * (max 1 R0 : ℝ))) := by ring
              _ = (max 1 R0 : ℝ) * δ0 := by rw [div_mul_cancel₀ _ hden_max_ne]
              _ = (δ0 / 10) * (10 * (max 1 R0 : ℝ)) := by
                    rw [div_mul_eq_mul_div₀]
                    have h10 : (10 : ℝ) ≠ 0 := by norm_num
                    have hnum : δ0 * (10 * (max 1 R0 : ℝ)) =
                        (max 1 R0 : ℝ) * δ0 * 10 := by ring
                    rw [hnum, mul_div_cancel_right₀ _ h10]
  have hR0P : 2 * C2 + 2 ≤ ((2 ^ R0 : ℕ) : ℝ) := by
    have hlog_le : Real.logb 2 (2 * C2 + 2) ≤ (R0 : ℝ) := by
      dsimp [R0]
      exact Nat.le_ceil _
    have harg_pos : 0 < 2 * C2 + 2 := by linarith
    have hrpow_le : (2 : ℝ) ^ Real.logb 2 (2 * C2 + 2) ≤ (2 : ℝ) ^ (R0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
    have hlogb : (2 : ℝ) ^ Real.logb 2 (2 * C2 + 2) = 2 * C2 + 2 :=
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) harg_pos
    have hnat : (2 : ℝ) ^ (R0 : ℝ) = ((2 ^ R0 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      norm_cast
    calc 2 * C2 + 2 = (2 : ℝ) ^ Real.logb 2 (2 * C2 + 2) := hlogb.symm
      _ ≤ (2 : ℝ) ^ (R0 : ℝ) := hrpow_le
      _ = ((2 ^ R0 : ℕ) : ℝ) := hnat
  let Inv : ℕ → Finset (Fin n) → (Fin n → ℤ) → ℕ → ℤ → Prop :=
    fun k S g P shift =>
      S ⊆ J ∧ 0 < P ∧ 2 ^ k ≤ P ∧
      (∀ j ∈ S, f j = (P : ℤ) * g j + shift) ∧
      (∀ j ∈ S, 0 ≤ g j ∧ (g j : ℝ) * (P : ℝ) ≤ C2 * (n : ℝ)) ∧
      Set.InjOn g S ∧
      (S.card : ℝ) ≥ (J.card : ℝ) - (k : ℝ) * η0 * (n : ℝ)
  have step : ∀ (k : ℕ), k ≤ R0 →
      ∀ (S : Finset (Fin n)) (g : Fin n → ℤ) (P : ℕ) (shift : ℤ),
      Inv k S g P shift → ¬ PrimeNonConcentrated S g η0 →
      ∃ (S' : Finset (Fin n)) (g' : Fin n → ℤ) (P' : ℕ) (shift' : ℤ),
        Inv (k + 1) S' g' P' shift' := by
    intro k hk S g P shift hInv hnot
    dsimp [Inv] at hInv
    rcases hInv with ⟨hSJ, hPpos, hPpow, hrel, hrange, hinj, hcard⟩
    have hnot' : ∃ p : ℕ, Nat.Prime p ∧ ∃ r : ℤ,
        (1 - η0) * (S.card : ℝ) <
          ((S.filter fun i => g i % (p : ℤ) = r).card : ℝ) := by
      by_contra h
      apply hnot
      intro p hp r
      by_contra hle
      exact h ⟨p, hp, ⟨r, not_le.mp hle⟩⟩
    rcases hnot' with ⟨p, hp, r, hgt⟩
    let S' : Finset (Fin n) := S.filter fun i => g i % (p : ℤ) = r
    have hS'card_gt : (1 - η0) * (S.card : ℝ) < (S'.card : ℝ) := by
      simpa [S'] using hgt
    have hkη : (k : ℝ) * η0 ≤ δ0 / 10 := by
      have hkR : (k : ℝ) ≤ (R0 : ℝ) := by exact_mod_cast hk
      calc (k : ℝ) * η0 ≤ (R0 : ℝ) * η0 := mul_le_mul_of_nonneg_right hkR hη0_pos.le
        _ ≤ δ0 / 10 := hR0η
    have hkn : (k : ℝ) * η0 * (n : ℝ) ≤ (δ0 / 10) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hkη hnpos.le
    have hS_lower : (1 - δ0 - δ0 / 10) * (n : ℝ) ≤ (S.card : ℝ) := by
      have hring : (1 - δ0 - δ0 / 10) * (n : ℝ) =
          (1 - δ0) * (n : ℝ) - (δ0 / 10) * (n : ℝ) := by ring
      rw [hring]
      have hsub : (1 - δ0) * (n : ℝ) - (δ0 / 10) * (n : ℝ) ≤
          (J.card : ℝ) - (k : ℝ) * η0 * (n : ℝ) := by linarith [hJ, hkn]
      linarith [hsub, hcard]
    have hS_card_pos : 0 < S.card := by
      have hcoef : (98 / 100 : ℝ) ≤ 1 - δ0 - δ0 / 10 := by linarith
      have hprod : (98 / 100 : ℝ) * (n : ℝ) ≤ (1 - δ0 - δ0 / 10) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef hnpos.le
      have hcard98 : (98 / 100 : ℝ) * (n : ℝ) ≤ (S.card : ℝ) := le_trans hprod hS_lower
      have hpositive : (0 : ℝ) < (S.card : ℝ) := by linarith
      exact_mod_cast hpositive
    have hS'pos : 0 < S'.card := by
      have hposR : (0 : ℝ) < (S'.card : ℝ) := by
        have hcoefS : (0 : ℝ) ≤ 1 - η0 := by linarith
        have hprod : 0 ≤ (1 - η0) * (S.card : ℝ) :=
          mul_nonneg hcoefS (Nat.cast_nonneg _)
        linarith [hS'card_gt, hprod]
      exact_mod_cast hposR
    have hS'S : S' ⊆ S := Finset.filter_subset _ _
    have hS'J : S' ⊆ J := fun j hj => hSJ (hS'S hj)
    let T : Finset ℤ := S'.image g
    have hTne : T.Nonempty := Finset.image_nonempty.mpr (Finset.card_pos.mp hS'pos)
    let m0 : ℤ := T.min' hTne
    have hm0mem : m0 ∈ T := Finset.min'_mem T hTne
    rcases Finset.mem_image.mp hm0mem with ⟨jmin, hjminS', hjmin_eq⟩
    have hm0mod : m0 % (p : ℤ) = r := by
      rw [← hjmin_eq]
      exact (Finset.mem_filter.mp hjminS').2
    have hm0nonneg : 0 ≤ m0 := by
      rw [← hjmin_eq]
      exact (hrange jmin (hS'S hjminS')).1
    have hmin_le : ∀ j ∈ S', m0 ≤ g j := by
      intro j hj
      have hmem : g j ∈ T := Finset.mem_image.mpr ⟨j, hj, rfl⟩
      have h := Finset.min'_le T (g j) hmem
      simpa [m0] using h
    let g' : Fin n → ℤ := fun j =>
      if h : j ∈ S' then (g j - m0) / (p : ℤ) else 0
    have hdiv : ∀ j ∈ S', (p : ℤ) ∣ (g j - m0) := by
      intro j hj
      have hmodj : g j % (p : ℤ) = r := (Finset.mem_filter.mp hj).2
      have hzero : (g j - m0) % (p : ℤ) = 0 := by
        have heq : g j % (p : ℤ) = m0 % (p : ℤ) := by rw [hmodj, hm0mod]
        exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp heq
      exact Int.dvd_of_emod_eq_zero hzero
    have hg'_div : ∀ j ∈ S', g' j = (g j - m0) / (p : ℤ) := by
      intro j hj
      dsimp [g']
      rw [if_pos hj]
    have hg'_eq : ∀ j ∈ S', g j = m0 + (p : ℤ) * g' j := by
      intro j hj
      have hmul := Int.mul_ediv_cancel' (hdiv j hj)
      calc g j = (g j - m0) + m0 := by ring
        _ = (p : ℤ) * ((g j - m0) / (p : ℤ)) + m0 := by rw [hmul]
        _ = (p : ℤ) * g' j + m0 := by rw [hg'_div j hj]
        _ = m0 + (p : ℤ) * g' j := by ring
    let P' : ℕ := P * p
    let shift' : ℤ := shift + (P : ℤ) * m0
    have hrel' : ∀ j ∈ S', f j = ((P' : ℕ) : ℤ) * g' j + shift' := by
      intro j hj
      have hjS : j ∈ S := hS'S hj
      calc f j = (P : ℤ) * g j + shift := hrel j hjS
        _ = (P : ℤ) * (m0 + (p : ℤ) * g' j) + shift := by rw [hg'_eq j hj]
        _ = ((P' : ℕ) : ℤ) * g' j + shift' := by
              dsimp [P', shift']
              ring
    have hP'pos : 0 < P' := Nat.mul_pos hPpos hp.pos
    have hP'pow : 2 ^ (k + 1) ≤ P' := by
      dsimp [P']
      rw [pow_succ]
      exact Nat.mul_le_mul hPpow hp.two_le
    have hp_nonneg : (0 : ℤ) ≤ (p : ℤ) := by
      exact_mod_cast hp.pos.le
    have hrange' : ∀ j ∈ S', 0 ≤ g' j ∧ (g' j : ℝ) * (P' : ℝ) ≤ C2 * (n : ℝ) := by
      intro j hj
      have hjS : j ∈ S := hS'S hj
      have hnonneg_num : 0 ≤ g j - m0 := sub_nonneg.mpr (hmin_le j hj)
      have hg'nonneg : 0 ≤ g' j := by
        rw [hg'_div j hj]
        exact Int.ediv_nonneg hnonneg_num hp_nonneg
      refine ⟨hg'nonneg, ?_⟩
      have hdiff_eq : (p : ℝ) * (g' j : ℝ) = (g j : ℝ) - (m0 : ℝ) := by
        have hmul := Int.mul_ediv_cancel' (hdiv j hj)
        have hmul' : (p : ℤ) * g' j = g j - m0 := by
          rw [hg'_div j hj]
          exact hmul
        have hcast := congrArg (fun z : ℤ => (z : ℝ)) hmul'
        push_cast at hcast
        exact hcast
      have hprod_bound : (g' j : ℝ) * (P' : ℝ) =
          ((g j : ℝ) - (m0 : ℝ)) * (P : ℝ) := by
        dsimp [P']
        push_cast
        rw [← hdiff_eq]
        ring
      have hle : (g j : ℝ) - (m0 : ℝ) ≤ (g j : ℝ) := by
        have hm0R : (0 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hm0nonneg
        linarith
      calc (g' j : ℝ) * (P' : ℝ)
          = ((g j : ℝ) - (m0 : ℝ)) * (P : ℝ) := hprod_bound
        _ ≤ (g j : ℝ) * (P : ℝ) := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg P)
        _ ≤ C2 * (n : ℝ) := (hrange j hjS).2
    have hinj' : Set.InjOn g' S' := by
      intro i hi j hj heq
      have hiS : i ∈ S := hS'S hi
      have hjS : j ∈ S := hS'S hj
      have h1 : (p : ℤ) * g' i = g i - m0 := by
        rw [hg'_div i hi]
        exact Int.mul_ediv_cancel' (hdiv i hi)
      have h2 : (p : ℤ) * g' j = g j - m0 := by
        rw [hg'_div j hj]
        exact Int.mul_ediv_cancel' (hdiv j hj)
      have hsub : g i - m0 = g j - m0 := by rw [← h1, ← h2, heq]
      have hgeq : g i = g j := by omega
      exact hinj hiS hjS hgeq
    have hS_le_n_R : (S.card : ℝ) ≤ (n : ℝ) := by
      have h : S.card ≤ n := by
        calc S.card ≤ (Finset.univ : Finset (Fin n)).card :=
              Finset.card_le_card (Finset.subset_univ S)
          _ = n := by simp
      exact_mod_cast h
    have hS'ge : (S.card : ℝ) - η0 * (n : ℝ) ≤ (S'.card : ℝ) := by
      have hηS : η0 * (S.card : ℝ) ≤ η0 * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hS_le_n_R hη0_pos.le
      have hgt' : (S.card : ℝ) - η0 * (S.card : ℝ) < (S'.card : ℝ) := by
        have hring : (1 - η0) * (S.card : ℝ) =
            (S.card : ℝ) - η0 * (S.card : ℝ) := by ring
        rw [hring] at hS'card_gt
        exact hS'card_gt
      linarith
    have hcard' : (S'.card : ℝ) ≥ (J.card : ℝ) - ((k + 1 : ℕ) : ℝ) * η0 * (n : ℝ) := by
      have hk1 : ((k + 1 : ℕ) : ℝ) * η0 * (n : ℝ) =
          (k : ℝ) * η0 * (n : ℝ) + η0 * (n : ℝ) := by
        push_cast
        ring
      have hstep_card : (J.card : ℝ) - (k : ℝ) * η0 * (n : ℝ) - η0 * (n : ℝ) ≤
          (S.card : ℝ) - η0 * (n : ℝ) := by linarith
      calc (J.card : ℝ) - ((k + 1 : ℕ) : ℝ) * η0 * (n : ℝ)
          = (J.card : ℝ) - (k : ℝ) * η0 * (n : ℝ) - η0 * (n : ℝ) := by
              rw [hk1]
              ring
        _ ≤ (S.card : ℝ) - η0 * (n : ℝ) := hstep_card
        _ ≤ (S'.card : ℝ) := hS'ge
    refine ⟨S', g', P', shift', ?_⟩
    dsimp [Inv]
    exact ⟨hS'J, hP'pos, hP'pow, hrel', hrange', hinj', hcard'⟩
  have no_overrun : ∀ (S : Finset (Fin n)) (g : Fin n → ℤ) (P : ℕ) (shift : ℤ),
      Inv (R0 + 1) S g P shift → False := by
    intro S g P shift hInv
    dsimp [Inv] at hInv
    rcases hInv with ⟨hSJ, hPpos, hPpow, hrel, hrange, hinj, hcard⟩
    have hkη : ((R0 + 1 : ℕ) : ℝ) * η0 ≤ δ0 / 5 := by
      have hcast : ((R0 + 1 : ℕ) : ℝ) = (R0 : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hsum : ((R0 : ℝ) + 1) * η0 = (R0 : ℝ) * η0 + η0 := by ring
      rw [hsum]
      linarith
    have hkn : ((R0 + 1 : ℕ) : ℝ) * η0 * (n : ℝ) ≤ (δ0 / 5) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hkη hnpos.le
    have hcard_sub : (J.card : ℝ) - ((R0 + 1 : ℕ) : ℝ) * η0 * (n : ℝ) ≤ (S.card : ℝ) := hcard
    have hring : (1 - 6 / 5 * δ0) * (n : ℝ) =
        (1 - δ0) * (n : ℝ) - (δ0 / 5) * (n : ℝ) := by ring
    have hsub_le : (1 - δ0) * (n : ℝ) - (δ0 / 5) * (n : ℝ) ≤
        (J.card : ℝ) - ((R0 + 1 : ℕ) : ℝ) * η0 * (n : ℝ) := by linarith [hJ, hkn]
    have hS_lower : (1 - 6 / 5 * δ0) * (n : ℝ) ≤ (S.card : ℝ) := by
      rw [hring]
      linarith [hsub_le, hcard_sub]
    have hhalf : (1 / 2 : ℝ) * (n : ℝ) ≤ (S.card : ℝ) - 1 := by
      have hcoef51 : (51 / 100 : ℝ) ≤ 1 - 6 / 5 * δ0 := by linarith
      have hprod51 : (51 / 100 : ℝ) * (n : ℝ) ≤ (1 - 6 / 5 * δ0) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef51 hnpos.le
      have hcard51 : (51 / 100 : ℝ) * (n : ℝ) ≤ (S.card : ℝ) :=
        le_trans hprod51 hS_lower
      linarith
    have hSpos : 0 < S.card := by
      have hposR : (0 : ℝ) < (S.card : ℝ) := by linarith
      exact_mod_cast hposR
    have hSne : S.Nonempty := Finset.card_pos.mp hSpos
    have hR0_le_Ppow : 2 ^ R0 ≤ P := by
      have hle : 2 ^ R0 ≤ 2 ^ (R0 + 1) :=
        Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ R0)
      exact le_trans hle hPpow
    have hPge : 2 * C2 + 2 ≤ (P : ℝ) := by
      have hcast : ((2 ^ R0 : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast hR0_le_Ppow
      exact le_trans hR0P hcast
    obtain ⟨M, hM⟩ := card_sub_one_le_max_int S g hinj
      (fun j hj => (hrange j hj).1) hSne
    obtain ⟨⟨jM, hjMS, hjMeq⟩, hMcard⟩ := hM
    have hMP : (M : ℝ) * (P : ℝ) ≤ C2 * (n : ℝ) := by
      have h := (hrange jM hjMS).2
      rw [hjMeq] at h
      exact h
    have hchain : C2 * (n : ℝ) < ((S.card : ℝ) - 1) * (P : ℝ) := by
      have h1 : ((1 / 2 : ℝ) * (n : ℝ)) * (P : ℝ) ≤
          ((S.card : ℝ) - 1) * (P : ℝ) :=
        mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg P)
      have h2 : ((1 / 2 : ℝ) * (n : ℝ)) * (2 * C2 + 2) ≤
          ((1 / 2 : ℝ) * (n : ℝ)) * (P : ℝ) :=
        mul_le_mul_of_nonneg_left hPge (mul_nonneg (by norm_num) hnpos.le)
      have h3 : C2 * (n : ℝ) < ((1 / 2 : ℝ) * (n : ℝ)) * (2 * C2 + 2) := by
        have hlt : C2 < C2 + 1 := by linarith
        have hm := mul_lt_mul_of_pos_right hlt hnpos
        calc C2 * (n : ℝ) < (C2 + 1) * (n : ℝ) := hm
          _ = ((1 / 2 : ℝ) * (n : ℝ)) * (2 * C2 + 2) := by ring
      linarith
    have hle2 : ((S.card : ℝ) - 1) * (P : ℝ) ≤ C2 * (n : ℝ) := by
      have h1 : ((S.card : ℝ) - 1) * (P : ℝ) ≤ (M : ℝ) * (P : ℝ) :=
        mul_le_mul_of_nonneg_right hMcard (Nat.cast_nonneg P)
      exact le_trans h1 hMP
    linarith
  have finish : ∀ (k : ℕ), k ≤ R0 →
      ∀ (S : Finset (Fin n)) (g : Fin n → ℤ) (P : ℕ) (shift : ℤ),
      Inv k S g P shift → PrimeNonConcentrated S g η0 →
      ∃ (Jcl : Finset (Fin n)) (fcl : Fin n → ℤ) (Pfin : ℕ) (shiftfin : ℤ),
        Jcl ⊆ J ∧
        0 < Pfin ∧
        (1 - 2 * δ0) * (n : ℝ) ≤ (Jcl.card : ℝ) ∧
        (∀ j ∈ Jcl, f j = (Pfin : ℤ) * fcl j + shiftfin) ∧
        (∀ j ∈ Jcl, 0 ≤ fcl j ∧ (fcl j : ℝ) ≤ C2 * (n : ℝ)) ∧
        Set.InjOn fcl Jcl ∧
        PrimeNonConcentrated Jcl fcl η0 := by
    intro k hk S g P shift hInv hconc
    dsimp [Inv] at hInv
    rcases hInv with ⟨hSJ, hPpos, hPpow, hrel, hrange, hinj, hcard⟩
    refine ⟨S, g, P, shift, hSJ, hPpos, ?_, hrel, ?_, hinj, hconc⟩
    · have hkη : (k : ℝ) * η0 ≤ δ0 / 10 := by
        have hkR : (k : ℝ) ≤ (R0 : ℝ) := by exact_mod_cast hk
        calc (k : ℝ) * η0 ≤ (R0 : ℝ) * η0 := mul_le_mul_of_nonneg_right hkR hη0_pos.le
          _ ≤ δ0 / 10 := hR0η
      have hkn : (k : ℝ) * η0 * (n : ℝ) ≤ (δ0 / 10) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hkη hnpos.le
      have hcardR0 : (J.card : ℝ) - (k : ℝ) * η0 * (n : ℝ) ≤ (S.card : ℝ) := hcard
      have hsub_le : (1 - δ0) * (n : ℝ) - (δ0 / 10) * (n : ℝ) ≤
          (J.card : ℝ) - (k : ℝ) * η0 * (n : ℝ) := by linarith [hJ, hkn]
      have hcoef : (1 - 2 * δ0) ≤ 1 - δ0 - δ0 / 10 := by linarith
      have hprod0 : (1 - 2 * δ0) * (n : ℝ) ≤ (1 - δ0 - δ0 / 10) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef hnpos.le
      have hring : (1 - δ0 - δ0 / 10) * (n : ℝ) =
          (1 - δ0) * (n : ℝ) - (δ0 / 10) * (n : ℝ) := by ring
      have hprod : (1 - 2 * δ0) * (n : ℝ) ≤
          (1 - δ0) * (n : ℝ) - (δ0 / 10) * (n : ℝ) := by
        rw [← hring]
        exact hprod0
      linarith
    · intro j hj
      obtain ⟨hgj0, hgjP⟩ := hrange j hj
      have hP1 : (1 : ℝ) ≤ (P : ℝ) := by
        have hPnat : 1 ≤ P := by omega
        exact_mod_cast hPnat
      have hg_le : (g j : ℝ) ≤ (g j : ℝ) * (P : ℝ) := by
        have hgj0R : (0 : ℝ) ≤ (g j : ℝ) := by exact_mod_cast hgj0
        have h := mul_le_mul_of_nonneg_left hP1 hgj0R
        simpa using h
      exact ⟨hgj0, le_trans hg_le hgjP⟩
  have key : ∀ (m k : ℕ), k ≤ R0 → R0 - k = m →
      ∀ (S : Finset (Fin n)) (g : Fin n → ℤ) (P : ℕ) (shift : ℤ),
      Inv k S g P shift →
      ∃ (Jcl : Finset (Fin n)) (fcl : Fin n → ℤ) (Pfin : ℕ) (shiftfin : ℤ),
        Jcl ⊆ J ∧
        0 < Pfin ∧
        (1 - 2 * δ0) * (n : ℝ) ≤ (Jcl.card : ℝ) ∧
        (∀ j ∈ Jcl, f j = (Pfin : ℤ) * fcl j + shiftfin) ∧
        (∀ j ∈ Jcl, 0 ≤ fcl j ∧ (fcl j : ℝ) ≤ C2 * (n : ℝ)) ∧
        Set.InjOn fcl Jcl ∧
        PrimeNonConcentrated Jcl fcl η0 := by
    intro m
    induction m with
    | zero =>
        intro k hk hsub S g P shift hInv
        by_cases hconc : PrimeNonConcentrated S g η0
        · exact finish k hk S g P shift hInv hconc
        · obtain ⟨S', g', P', shift', hInv'⟩ := step k hk S g P shift hInv hconc
          exfalso
          have hk1 : k + 1 = R0 + 1 := by omega
          exact no_overrun S' g' P' shift' (by simpa [hk1] using hInv')
    | succ m ih =>
        intro k hk hsub S g P shift hInv
        by_cases hconc : PrimeNonConcentrated S g η0
        · exact finish k hk S g P shift hInv hconc
        · have hk1le : k + 1 ≤ R0 := by omega
          have hsub' : R0 - (k + 1) = m := by omega
          obtain ⟨S', g', P', shift', hInv'⟩ := step k hk S g P shift hInv hconc
          exact ih (k + 1) hk1le hsub' S' g' P' shift' hInv'
  have hInit : Inv 0 J f 1 0 := by
    dsimp [Inv]
    refine ⟨fun j hj => hj, by norm_num, by norm_num, ?_, ?_, hf_inj, ?_⟩
    · intro j hj
      simp
    · intro j hj
      exact ⟨(hf_range j hj).1, by simpa using (hf_range j hj).2⟩
    · simp
  exact key R0 0 (Nat.zero_le R0) (by simp) J f 1 0 hInit

#print axioms core_bijection_affine_invariance
#print axioms lemma_C1_double_embedding
#print axioms lemma_C2_prime_stripping

end

end PermAnticoncentration
