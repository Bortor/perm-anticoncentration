module

public import Mathlib

@[expose] public section

open scoped BigOperators
open scoped Classical

set_option maxHeartbeats 2000000

namespace PermAnticoncentration

noncomputable section

/-- Distance to the nearest integer: `‖x‖_{ℝ/ℤ} = |x - round x|`. -/
noncomputable def circleDist (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- Roos minor-arc normalized energy `Φ(θ)`. -/
noncomputable def roosPhi {m : ℕ} (a b : Fin m → ℤ) (θ : ℝ) : ℝ :=
  ((m : ℝ) ^ 3)⁻¹ *
    ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
      (circleDist (θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ))) ^ 2

lemma circleDist_nonneg (x : ℝ) : 0 ≤ circleDist x := by
  unfold circleDist
  exact abs_nonneg _

lemma circleDist_le_half (x : ℝ) : circleDist x ≤ 1 / 2 := by
  unfold circleDist
  exact abs_sub_round x

lemma circleDist_le_abs_sub_int (x : ℝ) (k : ℤ) : circleDist x ≤ |x - (k : ℝ)| := by
  unfold circleDist
  exact round_le x k

lemma circleDist_neg (x : ℝ) : circleDist (-x) = circleDist x := by
  unfold circleDist
  rw [abs_sub_round_eq_min, abs_sub_round_eq_min]
  by_cases hx : Int.fract x = 0
  · have hxn : Int.fract (-x) = 0 := Int.fract_neg_eq_zero.mpr hx
    rw [hx, hxn]
  · rw [Int.fract_neg hx]
    have h2 : 1 - (1 - Int.fract x) = Int.fract x := by ring
    rw [h2, min_comm]

lemma circleDist_add_int (x : ℝ) (k : ℤ) : circleDist (x + (k : ℝ)) = circleDist x := by
  unfold circleDist
  rw [round_add_intCast]
  have h : x + (k : ℝ) - ((round x + k : ℤ) : ℝ) = x - (round x : ℝ) := by
    push_cast
    ring
  rw [h]

lemma circleDist_sub_le (x y : ℝ) : circleDist (x - y) ≤ circleDist x + circleDist y := by
  unfold circleDist
  have h := round_le (x - y) (round x - round y)
  have hcast : (((round x - round y : ℤ) : ℝ)) = (round x : ℝ) - (round y : ℝ) := by
    push_cast
    ring
  rw [hcast] at h
  have hring : (x - y) - ((round x : ℝ) - (round y : ℝ)) =
      (x - (round x : ℝ)) - (y - (round y : ℝ)) := by ring
  rw [hring] at h
  refine le_trans h ?_
  calc |(x - (round x : ℝ)) - (y - (round y : ℝ))|
      = |(x - (round x : ℝ)) + (-(y - (round y : ℝ)))| := by rw [sub_eq_add_neg]
    _ ≤ |x - (round x : ℝ)| + |-(y - (round y : ℝ))| := abs_add_le _ _
    _ = |x - (round x : ℝ)| + |y - (round y : ℝ)| := by rw [abs_neg]

lemma circleDist_eq_abs_of_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    circleDist x = |x| := by
  have hx' := abs_le.mp hx
  by_cases hlt : x < 1 / 2
  · have hround : round x = 0 := round_eq_zero_iff.mpr ⟨hx'.1, hlt⟩
    unfold circleDist
    rw [hround]
    simp
  · have hxeq : x = 1 / 2 := le_antisymm hx'.2 (le_of_not_gt hlt)
    subst hxeq
    have hround : round ((1 / 2 : ℝ)) = 1 := by
      simp
    unfold circleDist
    rw [hround]
    norm_num

private lemma coprime_not_dvd_mul {a z : ℤ} {q : ℕ} (hcop : Nat.Coprime a.natAbs q)
    (hndvd : ¬ ((q : ℤ) ∣ z)) : ¬ ((q : ℤ) ∣ a * z) := by
  intro h
  have hqnat : q ∣ (a * z).natAbs := (Int.natCast_dvd).mp h
  rw [Int.natAbs_mul] at hqnat
  have hqz : q ∣ z.natAbs := (hcop.symm.dvd_mul_left).mp hqnat
  exact hndvd ((Int.natCast_dvd).mpr hqz)

lemma circleDist_rat_ge {a : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q) {z : ℤ} (hndvd : ¬ ((q : ℤ) ∣ z)) :
    (1 : ℝ) / (q : ℝ) ≤ circleDist ((a : ℝ) / (q : ℝ) * (z : ℝ)) := by
  classical
  have hqpos : 0 < q := by omega
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqposR
  let k : ℤ := round ((a : ℝ) / (q : ℝ) * (z : ℝ))
  let N : ℤ := a * z - k * (q : ℤ)
  have hN_ne : N ≠ 0 := by
    intro hN0
    have heq : a * z = k * (q : ℤ) := sub_eq_zero.mp hN0
    have hdvd_az : (q : ℤ) ∣ a * z := by
      refine ⟨k, ?_⟩
      rw [heq]
      ring
    exact coprime_not_dvd_mul hcop hndvd hdvd_az
  have hdist : circleDist ((a : ℝ) / (q : ℝ) * (z : ℝ)) = |(N : ℝ)| / (q : ℝ) := by
    unfold circleDist
    have hsub : (a : ℝ) / (q : ℝ) * (z : ℝ) -
        (round ((a : ℝ) / (q : ℝ) * (z : ℝ)) : ℝ) =
        ((a * z - k * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
      dsimp [k]
      push_cast
      field_simp [hqne]
    rw [hsub, abs_div, abs_of_pos hqposR]
  rw [hdist]
  have h1N : (1 : ℝ) ≤ |(N : ℝ)| := by
    have h := Int.one_le_abs hN_ne
    exact_mod_cast h
  exact div_le_div_of_nonneg_right h1N hqposR.le

private lemma sum_fin_sub_telescope {m : ℕ} (hm : 1 ≤ m) {α : Type*} [AddCommGroup α]
    (u : Fin m → α) :
    (∑ t : Fin (m - 1), (u ⟨t.1 + 1, by have := t.2; omega⟩ -
      u ⟨t.1, by have := t.2; omega⟩)) =
      u ⟨m - 1, by omega⟩ - u ⟨0, by omega⟩ := by
  let F : ℕ → α := fun k => if h : k < m then u ⟨k, h⟩ else 0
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

private lemma card_filter_fst_eq {m : ℕ} (S : Finset (Fin m × Fin m)) (i : Fin m) :
    (S.filter fun p : Fin m × Fin m => p.1 = i).card =
      ((Finset.univ : Finset (Fin m)).filter fun j => (i, j) ∈ S).card := by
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

private lemma sum_pow_four_ge {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    (∑ i ∈ s, c i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, (c i) ^ 4 := by
  let A : ℝ := ∑ i ∈ s, c i
  let B : ℝ := ∑ i ∈ s, (c i) ^ 2
  let C : ℝ := ∑ i ∈ s, (c i) ^ 4
  let N : ℝ := (s.card : ℝ)
  have hA : A ^ 2 ≤ N * B := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ : ι => (1 : ℝ)) c
    simpa [A, B, N, Finset.sum_const, nsmul_eq_mul] using h
  have hB : B ^ 2 ≤ N * C := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ : ι => (1 : ℝ)) (fun i => (c i) ^ 2)
    have hpow_sum : (∑ i ∈ s, ((c i) ^ 2) ^ 2) = ∑ i ∈ s, (c i) ^ 4 := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hsum_const : (∑ _i ∈ s, (1 : ℝ) ^ 2) = (s.card : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    simpa [B, C, N, hpow_sum, hsum_const] using h
  have hAB : A ^ 4 ≤ (N * B) ^ 2 := by
    have hpow : (A ^ 2) ^ 2 ≤ (N * B) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg A) hA 2
    calc A ^ 4 = (A ^ 2) ^ 2 := by ring
      _ ≤ (N * B) ^ 2 := hpow
  have hBC : (N * B) ^ 2 ≤ N ^ 3 * C := by
    have hmul := mul_le_mul_of_nonneg_left hB (sq_nonneg N)
    calc (N * B) ^ 2 = N ^ 2 * B ^ 2 := by ring
      _ ≤ N ^ 2 * (N * C) := hmul
      _ = N ^ 3 * C := by ring
  calc A ^ 4 ≤ (N * B) ^ 2 := hAB
    _ ≤ N ^ 3 * C := hBC
    _ = (s.card : ℝ) ^ 3 * ∑ i ∈ s, (c i) ^ 4 := by simp [N, C]

private lemma sum_range_linear (c : ℕ) :
    (∑ i ∈ Finset.range c, (i : ℝ)) = (c : ℝ) * ((c : ℝ) - 1) / 2 := by
  induction c with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private lemma sum_range_sq (c : ℕ) :
    (∑ i ∈ Finset.range c, (i : ℝ) ^ 2) =
      (c : ℝ) * ((c : ℝ) - 1) * (2 * (c : ℝ) - 1) / 6 := by
  induction c with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private lemma sum_sq_sub_range (c : ℕ) :
    (∑ i ∈ Finset.range c, ∑ j ∈ Finset.range c, ((i : ℝ) - (j : ℝ)) ^ 2) =
      (c : ℝ) ^ 2 * ((c : ℝ) ^ 2 - 1) / 6 := by
  have hlin := sum_range_linear c
  have hsq := sum_range_sq c
  have hinner : ∀ i : ℕ,
      (∑ j ∈ Finset.range c, ((i : ℝ) - (j : ℝ)) ^ 2) =
        (c : ℝ) * (i : ℝ) ^ 2 -
          2 * (i : ℝ) * (c : ℝ) * ((c : ℝ) - 1) / 2 +
          (c : ℝ) * ((c : ℝ) - 1) * (2 * (c : ℝ) - 1) / 6 := by
    intro i
    have h1 : (∑ j ∈ Finset.range c, ((i : ℝ) - (j : ℝ)) ^ 2) =
        ∑ j ∈ Finset.range c,
          ((i : ℝ) ^ 2 - 2 * (i : ℝ) * (j : ℝ) + (j : ℝ) ^ 2) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have h2 : (∑ j ∈ Finset.range c,
          ((i : ℝ) ^ 2 - 2 * (i : ℝ) * (j : ℝ) + (j : ℝ) ^ 2)) =
        (∑ j ∈ Finset.range c, (i : ℝ) ^ 2) -
          (∑ j ∈ Finset.range c, 2 * (i : ℝ) * (j : ℝ)) +
          (∑ j ∈ Finset.range c, (j : ℝ) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h3 : (∑ j ∈ Finset.range c, (i : ℝ) ^ 2) = (c : ℝ) * (i : ℝ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h4 : (∑ j ∈ Finset.range c, 2 * (i : ℝ) * (j : ℝ)) =
        2 * (i : ℝ) * (c : ℝ) * ((c : ℝ) - 1) / 2 := by
      rw [← Finset.mul_sum, hlin]
      ring
    rw [h1, h2, h3, h4, hsq]
  calc
    (∑ i ∈ Finset.range c, ∑ j ∈ Finset.range c, ((i : ℝ) - (j : ℝ)) ^ 2)
        = ∑ i ∈ Finset.range c,
            ((c : ℝ) * (i : ℝ) ^ 2 -
              2 * (i : ℝ) * (c : ℝ) * ((c : ℝ) - 1) / 2 +
              (c : ℝ) * ((c : ℝ) - 1) * (2 * (c : ℝ) - 1) / 6) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hinner i
    _ = (c : ℝ) * (∑ i ∈ Finset.range c, (i : ℝ) ^ 2) -
          (2 * (c : ℝ) * ((c : ℝ) - 1) / 2) * (∑ i ∈ Finset.range c, (i : ℝ)) +
          (c : ℝ) * ((c : ℝ) * ((c : ℝ) - 1) * (2 * (c : ℝ) - 1) / 6) := by
            have hs1 : (∑ i ∈ Finset.range c, (c : ℝ) * (i : ℝ) ^ 2) =
                (c : ℝ) * (∑ i ∈ Finset.range c, (i : ℝ) ^ 2) := by
              rw [Finset.mul_sum]
            have hs2 : (∑ i ∈ Finset.range c,
                  2 * (i : ℝ) * (c : ℝ) * ((c : ℝ) - 1) / 2) =
                (2 * (c : ℝ) * ((c : ℝ) - 1) / 2) *
                  (∑ i ∈ Finset.range c, (i : ℝ)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
            have hs3 : (∑ i ∈ Finset.range c,
                  (c : ℝ) * ((c : ℝ) - 1) * (2 * (c : ℝ) - 1) / 6) =
                (c : ℝ) * ((c : ℝ) * ((c : ℝ) - 1) *
                  (2 * (c : ℝ) - 1) / 6) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            rw [hs1, hs2, hs3]
    _ = (c : ℝ) ^ 2 * ((c : ℝ) ^ 2 - 1) / 6 := by
            rw [hlin, hsq]
            ring

private lemma orderEmb_fin_sub_ge {c : ℕ} (u : Fin c ↪o ℤ) :
    ∀ i j : Fin c, i ≤ j → ((j.1 : ℤ) - (i.1 : ℤ)) ≤ u j - u i := by
  intro i j hij
  have hmain : ∀ k (hk : i.1 ≤ k) (hkc : k < c),
      ((k : ℤ) - (i.1 : ℤ)) ≤ u ⟨k, hkc⟩ - u i := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro hkc
      have hidx : (⟨i.1, hkc⟩ : Fin c) = i := by ext; rfl
      simp [hidx]
    | succ n hik ih =>
      intro hnc
      have hnlt : n < c := by omega
      have h1 := ih hnlt
      have hlt : (⟨n, hnlt⟩ : Fin c) < ⟨n + 1, hnc⟩ := by
        change n < n + 1
        omega
      have hmono := u.strictMono hlt
      have h2 : (1 : ℤ) ≤ u ⟨n + 1, hnc⟩ - u ⟨n, hnlt⟩ := by omega
      have hcast : (((n + 1 : ℕ) : ℤ) - (i.1 : ℤ)) =
          ((n : ℤ) - (i.1 : ℤ)) + 1 := by push_cast; ring
      rw [hcast]
      linarith
  exact hmain j.1 hij j.2

lemma sum_sq_distinct_int_ge (S : Finset ℤ) :
    ((S.card : ℝ) ^ 4 - 16) / 12 ≤
      ∑ x ∈ S, ∑ y ∈ S, ((x - y : ℤ) : ℝ) ^ 2 := by
  classical
  let c : ℕ := S.card
  let u : Fin c ↪o ℤ := S.orderEmbOfFin rfl
  have hS_eq : S = (Finset.univ : Finset (Fin c)).image u := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem S rfl i
    · rw [Finset.card_image_of_injective (Finset.univ : Finset (Fin c)) u.injective]
      simp [c]
  have hsum_image : ∀ F : ℤ → ℝ,
      (∑ x ∈ S, F x) = ∑ i : Fin c, F (u i) := by
    intro F
    rw [hS_eq]
    simpa using (Finset.sum_image (f := F) (s := (Finset.univ : Finset (Fin c)))
      (g := u) u.injective.injOn)
  have hpair : ∀ i j : Fin c,
      (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2 ≤ ((u i - u j : ℤ) : ℝ) ^ 2 := by
    intro i j
    rcases le_total i.1 j.1 with hij | hij
    · have hle_int := orderEmb_fin_sub_ge u i j hij
      have hleR : ((j.1 : ℝ) - (i.1 : ℝ)) ≤ (u j : ℝ) - (u i : ℝ) := by
        have h' : (((j.1 : ℤ) - (i.1 : ℤ)) : ℝ) ≤ ((u j - u i : ℤ) : ℝ) := by
          exact_mod_cast hle_int
        push_cast at h'
        exact h'
      have hA0 : 0 ≤ (j.1 : ℝ) - (i.1 : ℝ) := by
        have h' : (0 : ℤ) ≤ (j.1 : ℤ) - (i.1 : ℤ) := by omega
        have h'' : (0 : ℝ) ≤ ((j.1 : ℤ) - (i.1 : ℤ) : ℤ) := by exact_mod_cast h'
        push_cast at h''
        exact h''
      have hB0 : 0 ≤ (u j : ℝ) - (u i : ℝ) := le_trans hA0 hleR
      have hsq : ((j.1 : ℝ) - (i.1 : ℝ)) ^ 2 ≤ ((u j : ℝ) - (u i : ℝ)) ^ 2 := by
        have hmul := mul_le_mul hleR hleR hA0 hB0
        simpa [pow_two] using hmul
      calc (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2
          = ((j.1 : ℝ) - (i.1 : ℝ)) ^ 2 := by ring
        _ ≤ ((u j : ℝ) - (u i : ℝ)) ^ 2 := hsq
        _ = ((u i - u j : ℤ) : ℝ) ^ 2 := by push_cast; ring
    · have hle_int := orderEmb_fin_sub_ge u j i hij
      have hleR : ((i.1 : ℝ) - (j.1 : ℝ)) ≤ (u i : ℝ) - (u j : ℝ) := by
        have h' : (((i.1 : ℤ) - (j.1 : ℤ)) : ℝ) ≤ ((u i - u j : ℤ) : ℝ) := by
          exact_mod_cast hle_int
        push_cast at h'
        exact h'
      have hA0 : 0 ≤ (i.1 : ℝ) - (j.1 : ℝ) := by
        have h' : (0 : ℤ) ≤ (i.1 : ℤ) - (j.1 : ℤ) := by omega
        have h'' : (0 : ℝ) ≤ ((i.1 : ℤ) - (j.1 : ℤ) : ℤ) := by exact_mod_cast h'
        push_cast at h''
        exact h''
      have hB0 : 0 ≤ (u i : ℝ) - (u j : ℝ) := le_trans hA0 hleR
      have hsq : ((i.1 : ℝ) - (j.1 : ℝ)) ^ 2 ≤ ((u i : ℝ) - (u j : ℝ)) ^ 2 := by
        have hmul := mul_le_mul hleR hleR hA0 hB0
        simpa [pow_two] using hmul
      calc (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2
          = ((i.1 : ℝ) - (j.1 : ℝ)) ^ 2 := by ring
        _ ≤ ((u i : ℝ) - (u j : ℝ)) ^ 2 := hsq
        _ = ((u i - u j : ℤ) : ℝ) ^ 2 := by push_cast; ring
  have hsum_fin_le :
      (∑ i : Fin c, ∑ j : Fin c,
        ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2)) ≤
      ∑ i : Fin c, ∑ j : Fin c, ((u i - u j : ℤ) : ℝ) ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact hpair i j
  have hfin_eq_range :
      (∑ i : Fin c, ∑ j : Fin c,
        ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2)) =
      (∑ i ∈ Finset.range c, ∑ j ∈ Finset.range c,
        (((i : ℝ) - (j : ℝ)) ^ 2)) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ∑ j : Fin c, ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ => (((i : ℝ) - (j : ℝ)) ^ 2))]
  have hfin_ge : (((c : ℝ) ^ 4 - 16) / 12) ≤
      ∑ i : Fin c, ∑ j : Fin c, ((u i - u j : ℤ) : ℝ) ^ 2 := by
    have hbase_le : (((c : ℝ) ^ 4 - 16) / 12) ≤
        (c : ℝ) ^ 2 * ((c : ℝ) ^ 2 - 1) / 6 := by
      nlinarith [sq_nonneg ((c : ℝ) ^ 2 - 1)]
    calc (((c : ℝ) ^ 4 - 16) / 12)
        ≤ (c : ℝ) ^ 2 * ((c : ℝ) ^ 2 - 1) / 6 := hbase_le
      _ = (∑ i ∈ Finset.range c, ∑ j ∈ Finset.range c,
            (((i : ℝ) - (j : ℝ)) ^ 2)) := (sum_sq_sub_range c).symm
      _ = (∑ i : Fin c, ∑ j : Fin c,
            ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2)) := hfin_eq_range.symm
      _ ≤ ∑ i : Fin c, ∑ j : Fin c, ((u i - u j : ℤ) : ℝ) ^ 2 := hsum_fin_le
  have hsum_image2 :
      (∑ x ∈ S, ∑ y ∈ S, ((x - y : ℤ) : ℝ) ^ 2) =
      ∑ i : Fin c, ∑ j : Fin c, ((u i - u j : ℤ) : ℝ) ^ 2 := by
    calc
      (∑ x ∈ S, ∑ y ∈ S, ((x - y : ℤ) : ℝ) ^ 2)
          = ∑ x ∈ S, ∑ j : Fin c, ((x - u j : ℤ) : ℝ) ^ 2 := by
              apply Finset.sum_congr rfl
              intro x hx
              exact hsum_image (fun y => ((x - y : ℤ) : ℝ) ^ 2)
      _ = ∑ i : Fin c, ∑ j : Fin c, ((u i - u j : ℤ) : ℝ) ^ 2 := by
              exact hsum_image (fun x => ∑ j : Fin c, ((x - u j : ℤ) : ℝ) ^ 2)
  calc (((S.card : ℝ) ^ 4 - 16) / 12)
      = (((c : ℝ) ^ 4 - 16) / 12) := by simp [c]
    _ ≤ ∑ i : Fin c, ∑ j : Fin c, ((u i - u j : ℤ) : ℝ) ^ 2 := hfin_ge
    _ = ∑ x ∈ S, ∑ y ∈ S, ((x - y : ℤ) : ℝ) ^ 2 := hsum_image2.symm

/-- Negation symmetry of `roosPhi`. -/
lemma roosPhi_neg {m : ℕ} (a b : Fin m → ℤ) (θ : ℝ) :
    roosPhi a b (-θ) = roosPhi a b θ := by
  unfold roosPhi
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  have harg : (-θ) * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ) =
      -(θ * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ)) := by ring
  rw [harg, circleDist_neg]

private noncomputable def gamma (m : ℕ) : ℝ :=
  400 * Real.sqrt (Real.log (m : ℝ) / (m : ℝ))

private lemma gamma_nonneg (m : ℕ) : 0 ≤ gamma m := by
  unfold gamma
  exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

private lemma gamma_pos {m : ℕ} (hm : 2 ≤ m) : 0 < gamma m := by
  unfold gamma
  apply mul_pos (by norm_num)
  apply Real.sqrt_pos_of_pos
  apply div_pos
  · exact Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  · exact_mod_cast (show 0 < m by omega)

private lemma gamma_sq_eq {m : ℕ} (hm : 1 ≤ m) :
    (gamma m) ^ 2 = 160000 * (Real.log (m : ℝ) / (m : ℝ)) := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hq_nonneg : 0 ≤ Real.log (m : ℝ) / (m : ℝ) := div_nonneg hlog_nonneg hmpos.le
  unfold gamma
  rw [show (400 * Real.sqrt (Real.log (m : ℝ) / (m : ℝ))) ^ 2 =
      160000 * (Real.sqrt (Real.log (m : ℝ) / (m : ℝ))) ^ 2 by ring]
  rw [Real.sq_sqrt hq_nonneg]

private lemma quarter_pow_four {m : ℕ} (_hm : 0 < m) :
    (((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4) = (m : ℝ) := by
  have hnonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  calc ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4
      = ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ ((4 : ℕ) : ℝ) :=
          (Real.rpow_natCast _ 4).symm
    _ = (m : ℝ) ^ (((1 : ℝ) / 4) * ((4 : ℕ) : ℝ)) :=
          (Real.rpow_mul hnonneg _ _).symm
    _ = (m : ℝ) := by
          rw [show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = (1 : ℝ) by norm_num,
            Real.rpow_one]

private lemma exists_quarter_pow_ge (B : ℝ) (hB : 0 ≤ B) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → B ≤ (m : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (B ^ 4))
  refine ⟨N, ?_⟩
  intro m hm
  have hB4_le_N : B ^ 4 ≤ (N : ℝ) := le_trans (le_max_right _ _) (le_of_lt hN)
  have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hB4_le_m : B ^ 4 ≤ (m : ℝ) := le_trans hB4_le_N hmN
  have hpow : B ^ ((4 : ℝ)) ≤ (m : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hB4_le_m
  have hle := (Real.le_rpow_inv_iff_of_pos hB (Nat.cast_nonneg m)
    (by norm_num : (0 : ℝ) < (4 : ℝ))).mpr hpow
  have hexp : ((4 : ℝ)⁻¹) = (1 : ℝ) / 4 := by norm_num
  rw [hexp] at hle
  exact hle

private lemma gamma_sq_le {m : ℕ} (hm : 1 ≤ m) :
    (gamma m) ^ 2 ≤ 320000 / (((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hq_nonneg : 0 ≤ Real.log (m : ℝ) / (m : ℝ) := div_nonneg hlog_nonneg hmpos.le
  set x : ℝ := (m : ℝ) ^ ((1 : ℝ) / 4) with hxdef
  have hxpos : 0 < x := Real.rpow_pos_of_pos hmpos _
  have hsqrtm : (m : ℝ) ^ ((1 : ℝ) / 2) = x ^ 2 := by
    rw [show ((1 : ℝ) / 2) = ((1 : ℝ) / 4) * (2 : ℝ) by norm_num,
      Real.rpow_mul hmpos.le]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlog := Real.log_natCast_le_rpow_div m (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
  have hlog2 : Real.log (m : ℝ) ≤ 2 * x ^ 2 := by
    have hdiv : (m : ℝ) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) = 2 * x ^ 2 := by
      rw [hsqrtm]
      field_simp
    rwa [hdiv] at hlog
  have hq_bound : Real.log (m : ℝ) / (m : ℝ) ≤ 2 * x ^ 2 / (m : ℝ) :=
    div_le_div_of_nonneg_right hlog2 hmpos.le
  have hmx : (m : ℝ) = x ^ 4 := by
    rw [hxdef]
    exact (quarter_pow_four (by omega : 0 < m)).symm
  have hq_bound2 : 2 * x ^ 2 / (m : ℝ) = 2 / x ^ 2 := by
    rw [hmx]
    field_simp [ne_of_gt hxpos]
  rw [hq_bound2] at hq_bound
  have hγsq := gamma_sq_eq hm
  have hγsq' : (gamma m) ^ 2 = 160000 * (Real.log (m : ℝ) / (m : ℝ)) := hγsq
  calc (gamma m) ^ 2
      = 160000 * (Real.log (m : ℝ) / (m : ℝ)) := hγsq'
    _ ≤ 160000 * (2 / x ^ 2) :=
          mul_le_mul_of_nonneg_left hq_bound (by norm_num)
    _ = 320000 / x ^ 2 := by ring

private lemma exists_log_mul_lt (c : ℝ) (hc : 0 < c) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      10 * Real.log (m : ℝ) < c * (m : ℝ) := by
  obtain ⟨M, hM⟩ := exists_quarter_pow_ge (max 1 (40 / c + 1)) (by positivity)
  refine ⟨M, ?_⟩
  intro m hm
  have hx : max 1 (40 / c + 1) ≤ (m : ℝ) ^ ((1 : ℝ) / 4) := hM m hm
  set x : ℝ := (m : ℝ) ^ ((1 : ℝ) / 4) with hxdef
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 40 / c < x := by
    have h := le_max_right 1 (40 / c + 1)
    linarith
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hm_ne : m ≠ 0 := by
    intro h0
    have hx0 : x = 0 := by
      rw [hxdef]
      have hz : (m : ℝ) = 0 := by exact_mod_cast h0
      rw [hz]
      exact Real.zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0)
    linarith [hx1, hx0]
  have hmposNat : 0 < m := Nat.pos_of_ne_zero hm_ne
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hmposNat
  have hm_eq : (m : ℝ) = x ^ 4 := by
    rw [hxdef]
    exact (quarter_pow_four hmposNat).symm
  have hlog := Real.log_natCast_le_rpow_div m (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)
  have hlog4 : Real.log (m : ℝ) ≤ 4 * x := by
    have hdiv : (m : ℝ) ^ ((1 : ℝ) / 4) / ((1 : ℝ) / 4) = 4 * x := by
      rw [hxdef]
      field_simp
    rwa [hdiv] at hlog
  have hcx : 40 < c * x := by
    have h := mul_lt_mul_of_pos_left hx2 hc
    have hcne : c ≠ 0 := ne_of_gt hc
    have h40 : c * (40 / c) = 40 := by field_simp [hcne]
    rwa [h40] at h
  have hx3 : x ≤ x ^ 3 := by
    have hnonneg : 0 ≤ x * (x - 1) * (x + 1) :=
      mul_nonneg (mul_nonneg hxpos.le (sub_nonneg.mpr hx1)) (by linarith)
    nlinarith [hnonneg]
  have hmul_lt : 40 * x < c * (m : ℝ) := by
    calc 40 * x < (c * x) * x := mul_lt_mul_of_pos_right hcx hxpos
      _ ≤ (c * x ^ 3) * x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx3 hc.le) hxpos.le
      _ = c * (m : ℝ) := by rw [hm_eq]; ring
  have hlog10 : 10 * Real.log (m : ℝ) ≤ 40 * x := by linarith
  linarith

private lemma exists_gamma_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → gamma m < ε := by
  obtain ⟨M, hM⟩ := exists_quarter_pow_ge (max 1 (1000 / ε + 1)) (by positivity)
  refine ⟨M, ?_⟩
  intro m hm
  have hx : max 1 (1000 / ε + 1) ≤ (m : ℝ) ^ ((1 : ℝ) / 4) := hM m hm
  set x : ℝ := (m : ℝ) ^ ((1 : ℝ) / 4) with hxdef
  have hBpos : 0 < max 1 (1000 / ε + 1) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hxpos : 0 < x := lt_of_lt_of_le hBpos hx
  have hx_gt : 1000 / ε < x := by
    have h := le_max_right 1 (1000 / ε + 1)
    linarith
  have hm_ne : m ≠ 0 := by
    intro h0
    have hx0 : x = 0 := by
      rw [hxdef]
      have hz : (m : ℝ) = 0 := by exact_mod_cast h0
      rw [hz]
      exact Real.zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0)
    linarith [hxpos, hx0]
  have hmposNat : 0 < m := Nat.pos_of_ne_zero hm_ne
  have hm1 : 1 ≤ m := hmposNat
  have hγsq := gamma_sq_le hm1
  rw [← hxdef] at hγsq
  have hbase_pos : 0 < 1000 / ε := by positivity
  have hsq_lt : (1000 / ε) ^ 2 < x ^ 2 := by
    have := mul_lt_mul hx_gt hx_gt.le hbase_pos hxpos.le
    simpa [pow_two] using this
  have hprod : 320000 < ε ^ 2 * x ^ 2 := by
    have h1 : ε ^ 2 * (1000 / ε) ^ 2 < ε ^ 2 * x ^ 2 :=
      mul_lt_mul_of_pos_left hsq_lt (pow_pos hε 2)
    have h2 : ε ^ 2 * (1000 / ε) ^ 2 = 1000000 := by
      field_simp [ne_of_gt hε]
      ring
    rw [h2] at h1
    linarith
  have hx2pos : 0 < x ^ 2 := pow_pos hxpos 2
  have hcoef : 320000 / x ^ 2 < ε ^ 2 :=
    (div_lt_iff₀ hx2pos).mpr hprod
  have hγsq_lt : (gamma m) ^ 2 < ε ^ 2 := lt_of_le_of_lt hγsq hcoef
  have hγnonneg : 0 ≤ gamma m := gamma_nonneg m
  have habs : |gamma m| < ε := abs_lt_of_sq_lt_sq hγsq_lt hε.le
  rwa [abs_of_nonneg hγnonneg] at habs

private lemma exists_gamma_lt_linear (K : ℝ) (hK : 0 < K) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → K * gamma m < (m : ℝ) := by
  obtain ⟨M, hM⟩ := exists_quarter_pow_ge (max 1 (K * 1000 + 1)) (by positivity)
  refine ⟨M, ?_⟩
  intro m hm
  have hx : max 1 (K * 1000 + 1) ≤ (m : ℝ) ^ ((1 : ℝ) / 4) := hM m hm
  set x : ℝ := (m : ℝ) ^ ((1 : ℝ) / 4) with hxdef
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hxg : K * 1000 < x := by
    have h := le_max_right 1 (K * 1000 + 1)
    linarith
  have hm_ne : m ≠ 0 := by
    intro h0
    have hx0 : x = 0 := by
      rw [hxdef]
      have hz : (m : ℝ) = 0 := by exact_mod_cast h0
      rw [hz]
      exact Real.zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0)
    linarith [hxpos, hx0]
  have hmposNat : 0 < m := Nat.pos_of_ne_zero hm_ne
  have hm1 : 1 ≤ m := hmposNat
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hmposNat
  have hm_eq : (m : ℝ) = x ^ 4 := by
    rw [hxdef]
    exact (quarter_pow_four hmposNat).symm
  have hγsq := gamma_sq_le hm1
  rw [← hxdef] at hγsq
  have hKsq_pos : 0 < K ^ 2 := pow_pos hK 2
  have hx2pos : 0 < x ^ 2 := pow_pos hxpos 2
  have hprod_pos : 0 < K * 1000 := by positivity
  have hsq_lt : (K * 1000) ^ 2 < x ^ 2 := by
    have := mul_lt_mul hxg hxg.le hprod_pos hxpos.le
    simpa [pow_two] using this
  have hx2_le_x10 : x ^ 2 ≤ x ^ 10 := pow_le_pow_right₀ hx1 (by norm_num)
  have hnum : K ^ 2 * 320000 < x ^ 8 * x ^ 2 := by
    have hx10 : x ^ 8 * x ^ 2 = x ^ 10 := by ring
    rw [hx10]
    have hK2 : K ^ 2 * 320000 < (K * 1000) ^ 2 := by nlinarith [hKsq_pos]
    linarith
  have hstep : K ^ 2 * (320000 / x ^ 2) < x ^ 8 := by
    have hEq : K ^ 2 * (320000 / x ^ 2) = (K ^ 2 * 320000) / x ^ 2 := by ring
    rw [hEq, div_lt_iff₀ hx2pos]
    exact hnum
  have hsquares : (K * gamma m) ^ 2 < (m : ℝ) ^ 2 := by
    have hm2 : (m : ℝ) ^ 2 = x ^ 8 := by
      rw [hm_eq]
      ring
    calc (K * gamma m) ^ 2
        = K ^ 2 * (gamma m) ^ 2 := by ring
      _ ≤ K ^ 2 * (320000 / x ^ 2) :=
            mul_le_mul_of_nonneg_left hγsq hKsq_pos.le
      _ < x ^ 8 := hstep
      _ = (m : ℝ) ^ 2 := hm2.symm
  have hKg_nonneg : 0 ≤ K * gamma m := mul_nonneg hK.le (gamma_nonneg m)
  have habs : |K * gamma m| < (m : ℝ) := abs_lt_of_sq_lt_sq hsquares hmpos.le
  rwa [abs_of_nonneg hKg_nonneg] at habs

private lemma exists_log_gamma_mul_lt (c : ℝ) (hc : 0 < c) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 10 * Real.log (m : ℝ) * gamma m < c := by
  obtain ⟨M, hM⟩ := exists_quarter_pow_ge (max 1 (1024000000 / c ^ 2 + 1))
    (by positivity)
  refine ⟨M, ?_⟩
  intro m hm
  have hx : max 1 (1024000000 / c ^ 2 + 1) ≤ (m : ℝ) ^ ((1 : ℝ) / 4) := hM m hm
  set x : ℝ := (m : ℝ) ^ ((1 : ℝ) / 4) with hxdef
  have hBpos : 0 < max 1 (1024000000 / c ^ 2 + 1) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hxpos : 0 < x := lt_of_lt_of_le hBpos hx
  have hx_gt : 1024000000 / c ^ 2 < x := by
    have h := le_max_right 1 (1024000000 / c ^ 2 + 1)
    linarith
  have hm_ne : m ≠ 0 := by
    intro h0
    have hx0 : x = 0 := by
      rw [hxdef]
      have hz : (m : ℝ) = 0 := by exact_mod_cast h0
      rw [hz]
      exact Real.zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0)
    linarith [hxpos, hx0]
  have hmposNat : 0 < m := Nat.pos_of_ne_zero hm_ne
  have hm1 : 1 ≤ m := hmposNat
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hmposNat
  have hm_eq : (m : ℝ) = x ^ 4 := by
    rw [hxdef]
    exact (quarter_pow_four hmposNat).symm
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
  have hlog := Real.log_natCast_le_rpow_div m (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)
  have hlog4 : Real.log (m : ℝ) ≤ 4 * x := by
    have hdiv : (m : ℝ) ^ ((1 : ℝ) / 4) / ((1 : ℝ) / 4) = 4 * x := by
      rw [hxdef]
      field_simp
    rwa [hdiv] at hlog
  have hlog3 : (Real.log (m : ℝ)) ^ 3 ≤ 64 * x ^ 3 := by
    have hpow := pow_le_pow_left₀ hlog_nonneg hlog4 3
    have h64 : (4 * x) ^ 3 = 64 * x ^ 3 := by ring
    rwa [h64] at hpow
  have hc2x : 1024000000 < c ^ 2 * x := by
    have hc2pos : 0 < c ^ 2 := pow_pos hc 2
    have h := mul_lt_mul_of_pos_left hx_gt hc2pos
    have hcne : c ≠ 0 := ne_of_gt hc
    have hdiv : c ^ 2 * (1024000000 / c ^ 2) = 1024000000 := by
      field_simp [hcne]
    rwa [hdiv] at h
  have hlog3_lt : 16000000 * (Real.log (m : ℝ)) ^ 3 < c ^ 2 * (m : ℝ) := by
    have h1 : 16000000 * (Real.log (m : ℝ)) ^ 3 ≤
        16000000 * (64 * x ^ 3) := by
      exact mul_le_mul_of_nonneg_left hlog3 (by norm_num)
    have h2 : 16000000 * (64 * x ^ 3) = 1024000000 * x ^ 3 := by ring
    have h3 : 1024000000 * x ^ 3 < (c ^ 2 * x) * x ^ 3 :=
      mul_lt_mul_of_pos_right hc2x (pow_pos hxpos 3)
    have h4 : (c ^ 2 * x) * x ^ 3 = c ^ 2 * (m : ℝ) := by
      rw [hm_eq]
      ring
    rw [h2] at h1
    linarith
  have hsq_lt : (10 * Real.log (m : ℝ) * gamma m) ^ 2 < c ^ 2 := by
    have hγsq := gamma_sq_eq hm1
    have hcalc : (10 * Real.log (m : ℝ) * gamma m) ^ 2 =
        16000000 * (Real.log (m : ℝ)) ^ 3 / (m : ℝ) := by
      calc (10 * Real.log (m : ℝ) * gamma m) ^ 2
          = 100 * (Real.log (m : ℝ)) ^ 2 * (gamma m) ^ 2 := by ring
        _ = 100 * (Real.log (m : ℝ)) ^ 2 *
              (160000 * (Real.log (m : ℝ) / (m : ℝ))) := by rw [hγsq]
        _ = 16000000 * (Real.log (m : ℝ)) ^ 3 / (m : ℝ) := by
              field_simp [ne_of_gt hmpos]
              ring
    rw [hcalc]
    exact (div_lt_iff₀ hmpos).mpr hlog3_lt
  have hnonneg : 0 ≤ 10 * Real.log (m : ℝ) * gamma m :=
    mul_nonneg (mul_nonneg (by norm_num) hlog_nonneg) (gamma_nonneg m)
  have habs : |10 * Real.log (m : ℝ) * gamma m| < c :=
    abs_lt_of_sq_lt_sq hsq_lt hc.le
  rwa [abs_of_nonneg hnonneg] at habs

private lemma int_diff_abs_le {m : ℕ} {C3 : ℝ} {a : Fin m → ℤ}
    (ha : ∀ i, 0 ≤ a i ∧ (a i : ℝ) ≤ C3 * (m : ℝ)) (i j : Fin m) :
    |((a i - a j : ℤ) : ℝ)| ≤ C3 * (m : ℝ) := by
  have hi0 : (0 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast (ha i).1
  have hi1 : (a i : ℝ) ≤ C3 * (m : ℝ) := (ha i).2
  have hj0 : (0 : ℝ) ≤ (a j : ℝ) := by exact_mod_cast (ha j).1
  have hj1 : (a j : ℝ) ≤ C3 * (m : ℝ) := (ha j).2
  rw [abs_le]
  constructor <;> push_cast <;> linarith

private lemma int_range_real {m : ℕ} {C3 : ℝ} {f : Fin m → ℤ}
    (h : ∀ i, 0 ≤ f i ∧ (f i : ℝ) ≤ C3 * (m : ℝ)) (s : Finset (Fin m)) :
    ∀ i ∈ s, 0 ≤ (f i : ℝ) ∧ (f i : ℝ) ≤ C3 * (m : ℝ) :=
  fun i _ => ⟨by exact_mod_cast (h i).1, (h i).2⟩

private lemma int_ediv_eq_imp_abs_sub_lt {H : ℕ} (hH : 0 < H) {x y : ℤ}
    (h : x / (H : ℤ) = y / (H : ℤ)) : |x - y| < (H : ℤ) := by
  have hHne : (H : ℤ) ≠ 0 := by exact_mod_cast hH.ne'
  have hxdec : (H : ℤ) * (x / (H : ℤ)) + x % (H : ℤ) = x :=
    Int.mul_ediv_add_emod x (H : ℤ)
  have hydec : (H : ℤ) * (y / (H : ℤ)) + y % (H : ℤ) = y :=
    Int.mul_ediv_add_emod y (H : ℤ)
  have hxr0 : 0 ≤ x % (H : ℤ) := Int.emod_nonneg x hHne
  have hxrlt : x % (H : ℤ) < (H : ℤ) := Int.emod_lt_of_pos x (by exact_mod_cast hH)
  have hyr0 : 0 ≤ y % (H : ℤ) := Int.emod_nonneg y hHne
  have hyrlt : y % (H : ℤ) < (H : ℤ) := Int.emod_lt_of_pos y (by exact_mod_cast hH)
  have hdiff : x - y = x % (H : ℤ) - y % (H : ℤ) := by
    have hmulq : (H : ℤ) * (x / (H : ℤ)) = (H : ℤ) * (y / (H : ℤ)) := by
      rw [h]
    omega
  rw [hdiff, abs_lt]
  constructor <;> omega

private lemma int_ediv_boxes_le {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℤ) {H : ℕ} (hH : 0 < H) {R : ℝ}
    (hR1 : 1 ≤ R) (hH2R : (H : ℝ) ≤ 2 * R)
    (hrange : ∀ i ∈ s, 0 ≤ (f i : ℝ) ∧ (f i : ℝ) ≤ R) :
    (((s.image fun i => f i / (H : ℤ)).card : ℕ) : ℝ) ≤ 2 * R / (H : ℝ) := by
  classical
  let T : Finset ℤ := s.image (fun i => f i / (H : ℤ))
  have hT_nonneg : ∀ t ∈ T, 0 ≤ t := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
    have h0 : 0 ≤ f i := by exact_mod_cast (hrange i hi).1
    exact Int.ediv_nonneg h0 (by exact_mod_cast hH.le)
  have hT_le : ∀ t ∈ T, (t : ℝ) ≤ R / (H : ℝ) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
    have hf0 : 0 ≤ f i := by exact_mod_cast (hrange i hi).1
    have hfR : (f i : ℝ) ≤ R := (hrange i hi).2
    have hHposR : 0 < (H : ℝ) := by exact_mod_cast hH
    have hmul : (f i : ℤ) = (H : ℤ) * (f i / (H : ℤ)) + f i % (H : ℤ) :=
      (Int.mul_ediv_add_emod (f i) (H : ℤ)).symm
    have hmod0 : 0 ≤ f i % (H : ℤ) :=
      Int.emod_nonneg (f i) (by exact_mod_cast hH.ne')
    have hle_int : (H : ℤ) * (f i / (H : ℤ)) ≤ f i := by omega
    have hle_cast : ((H : ℤ) * (f i / (H : ℤ)) : ℤ) ≤ f i := hle_int
    have hcast' : (H : ℝ) * ((f i / (H : ℤ) : ℤ) : ℝ) ≤ (f i : ℝ) := by
      exact_mod_cast hle_cast
    have hdiv : (((f i / (H : ℤ) : ℤ) : ℝ)) ≤ R / (H : ℝ) := by
      rw [le_div_iff₀ hHposR]
      have hcomm : ((f i / (H : ℤ) : ℤ) : ℝ) * (H : ℝ) =
          (H : ℝ) * (f i / (H : ℤ) : ℤ) := by ring
      rw [hcomm]
      exact hcast'.trans hfR
    exact hdiv
  have hT_toNat_bound : ∀ t ∈ T, (t.toNat : ℕ) ≤ Nat.floor (R / (H : ℝ)) := by
    intro t ht
    have ht0 : 0 ≤ t := hT_nonneg t ht
    have htR : ((t.toNat : ℕ) : ℝ) ≤ R / (H : ℝ) := by
      have htoNat : ((t.toNat : ℕ) : ℝ) = (t : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg ht0)
      rw [htoNat]
      exact hT_le t ht
    exact Nat.le_floor htR
  have hinj_on : Set.InjOn (fun t : ℤ => t.toNat) (T : Set ℤ) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := hT_nonneg a ha
    have hb0 : 0 ≤ b := hT_nonneg b hb
    have h1 : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
    have h2 : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb0
    rw [← h1, ← h2]
    exact_mod_cast hab
  have hcard_image : T.card = (T.image (fun t : ℤ => t.toNat)).card :=
    (Finset.card_image_of_injOn hinj_on).symm
  have hsub : T.image (fun t : ℤ => t.toNat) ⊆
      Finset.range (Nat.floor (R / (H : ℝ)) + 1) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (hT_toNat_bound t ht)
  have hcard_le_nat : T.card ≤ Nat.floor (R / (H : ℝ)) + 1 := by
    calc T.card = (T.image (fun t : ℤ => t.toNat)).card := hcard_image
      _ ≤ (Finset.range (Nat.floor (R / (H : ℝ)) + 1)).card :=
            Finset.card_le_card hsub
      _ = Nat.floor (R / (H : ℝ)) + 1 := by simp
  have hcard_le : (T.card : ℝ) ≤ (Nat.floor (R / (H : ℝ)) : ℝ) + 1 := by
    have hcast : (T.card : ℝ) ≤ ((Nat.floor (R / (H : ℝ)) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard_le_nat
    simpa using hcast
  have hHposR : 0 < (H : ℝ) := by exact_mod_cast hH
  have hq_nonneg : 0 ≤ R / (H : ℝ) :=
    div_nonneg (le_trans zero_le_one hR1) hHposR.le
  have hfloor_le : (Nat.floor (R / (H : ℝ)) : ℝ) ≤ R / (H : ℝ) :=
    Nat.floor_le hq_nonneg
  by_cases hHR : (H : ℝ) ≤ R
  · have hq_ge1 : 1 ≤ R / (H : ℝ) := (one_le_div hHposR).mpr hHR
    calc (T.card : ℝ)
        ≤ (Nat.floor (R / (H : ℝ)) : ℝ) + 1 := hcard_le
      _ ≤ R / (H : ℝ) + 1 := by linarith
      _ ≤ 2 * (R / (H : ℝ)) := by linarith
      _ = 2 * R / (H : ℝ) := by ring
  · have hRlt : R < (H : ℝ) := lt_of_not_ge hHR
    have hq_lt1 : R / (H : ℝ) < 1 := (div_lt_one hHposR).mpr hRlt
    have hfloor0 : Nat.floor (R / (H : ℝ)) = 0 := Nat.floor_eq_zero.mpr hq_lt1
    have hcard_le_one : (T.card : ℝ) ≤ 1 := by
      have h := hcard_le
      rw [hfloor0] at h
      simpa using h
    have hq_ge1 : (1 : ℝ) ≤ 2 * (R / (H : ℝ)) := by
      rw [show (2 : ℝ) * (R / (H : ℝ)) = (2 * R) / (H : ℝ) by ring]
      exact (one_le_div hHposR).mpr hH2R
    calc (T.card : ℝ) ≤ 1 := hcard_le_one
      _ ≤ 2 * (R / (H : ℝ)) := by linarith
      _ = 2 * R / (H : ℝ) := by ring

private lemma exists_fiber_card_ge_div {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (t : Finset β)
    (hmaps : ∀ x ∈ s, f x ∈ t) (ht : t.Nonempty) :
    ∃ y ∈ t, (s.card : ℝ) / (t.card : ℝ) ≤
      ((s.filter fun x => f x = y).card : ℝ) := by
  classical
  have hcard_sum : s.card = ∑ y ∈ t, (s.filter fun x => f x = y).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have htpos : 0 < t.card := Finset.card_pos.mpr ht
  have htposR : 0 < (t.card : ℝ) := by exact_mod_cast htpos
  by_contra h
  push Not at h
  have hlt : ∀ y ∈ t, ((s.filter fun x => f x = y).card : ℝ) <
      (s.card : ℝ) / (t.card : ℝ) := by
    intro y hy
    exact h y hy
  have hsum_lt : (∑ y ∈ t, ((s.filter fun x => f x = y).card : ℝ)) <
      ∑ y ∈ t, ((s.card : ℝ) / (t.card : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty ht hlt
  have hleft : (∑ y ∈ t, ((s.filter fun x => f x = y).card : ℝ)) =
      (s.card : ℝ) := by
    rw [← Nat.cast_sum, ← hcard_sum]
  have hright : (∑ y ∈ t, ((s.card : ℝ) / (t.card : ℝ))) =
      (s.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt htposR)]
  rw [hleft, hright] at hsum_lt
  exact (lt_irrefl _) hsum_lt

private def remFin (q : ℕ) (hq : 0 < q) (x : ℤ) : Fin q :=
  ⟨(x % (q : ℤ)).toNat, by
    have h0 : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x (by exact_mod_cast hq.ne')
    have hlt : x % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos x (by exact_mod_cast hq)
    have hcast : (((x % (q : ℤ)).toNat : ℕ) : ℤ) = x % (q : ℤ) :=
      Int.toNat_of_nonneg h0
    have hcastlt : (((x % (q : ℤ)).toNat : ℕ) : ℤ) < (q : ℤ) := by
      rw [hcast]
      exact hlt
    exact_mod_cast hcastlt⟩

private lemma remFin_eq_iff_mod {q : ℕ} (hq : 0 < q) (x y : ℤ) :
    remFin q hq x = remFin q hq y ↔ x % (q : ℤ) = y % (q : ℤ) := by
  constructor
  · intro h
    have hv : (remFin q hq x).1 = (remFin q hq y).1 := congrArg Fin.val h
    have hx0 : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x (by exact_mod_cast hq.ne')
    have hy0 : 0 ≤ y % (q : ℤ) := Int.emod_nonneg y (by exact_mod_cast hq.ne')
    have hxcast : (((remFin q hq x).1 : ℕ) : ℤ) = x % (q : ℤ) := by
      dsimp [remFin]
      exact Int.toNat_of_nonneg hx0
    have hycast : (((remFin q hq y).1 : ℕ) : ℤ) = y % (q : ℤ) := by
      dsimp [remFin]
      exact Int.toNat_of_nonneg hy0
    have hvZ : (((remFin q hq x).1 : ℕ) : ℤ) = (((remFin q hq y).1 : ℕ) : ℤ) := by
      exact_mod_cast hv
    rw [hxcast, hycast] at hvZ
    exact hvZ
  · intro h
    apply Fin.ext
    exact congrArg Int.toNat h

private lemma dvd_of_remFin_eq {q : ℕ} (hq : 0 < q) {x y : ℤ}
    (h : remFin q hq x = remFin q hq y) : (q : ℤ) ∣ (x - y) := by
  have hmod : x % (q : ℤ) = y % (q : ℤ) := (remFin_eq_iff_mod hq x y).mp h
  have hzero : (x - y) % (q : ℤ) = 0 :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hmod
  exact Int.dvd_iff_emod_eq_zero.mpr hzero

private lemma exists_residue_class_card_ge {α : Type*} (q : ℕ) (hq : 0 < q)
    (s : Finset α) (f : α → ℤ) :
    ∃ t : Fin q, (s.card : ℝ) / (q : ℝ) ≤
      ((s.filter fun i => remFin q hq (f i) = t).card : ℝ) := by
  obtain ⟨t, _, ht⟩ := exists_fiber_card_ge_div s
    (fun i => remFin q hq (f i)) (Finset.univ : Finset (Fin q))
    (fun i _ => Finset.mem_univ _) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  refine ⟨t, ?_⟩
  have hcard : ((Finset.univ : Finset (Fin q)).card : ℝ) = (q : ℝ) := by
    simp
  rwa [hcard] at ht

private lemma nonconc_pair_count {m : ℕ} {η : ℝ} (_hη : 0 < η)
    (a : Fin m → ℤ)
    (h : ∀ (p : ℕ), Nat.Prime p → ∀ r : ℤ,
      ((Finset.univ.filter fun i => a i % (p : ℤ) = r).card : ℝ) ≤
        (1 - η) * (m : ℝ))
    (p : ℕ) (hp : Nat.Prime p) :
    η * (m : ℝ) ^ 2 ≤
      (((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        ¬ ((p : ℤ) ∣ (a ij.1 - a ij.2))).card : ℝ) := by
  classical
  have hmod_iff : ∀ x y : ℤ,
      ((p : ℤ) ∣ (x - y)) ↔ x % (p : ℤ) = y % (p : ℤ) := by
    intro x y
    constructor
    · intro hdvd
      have hdvd' : (p : ℤ) ∣ y - x := by
        have := Int.dvd_neg.mpr hdvd
        simpa [neg_sub] using this
      have hme : x ≡ y [ZMOD (p : ℤ)] := (Int.modEq_iff_dvd).mpr hdvd'
      exact hme
    · intro hme
      have hzero : (x - y) % (p : ℤ) = 0 :=
        (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hme
      exact Int.dvd_iff_emod_eq_zero.mpr hzero
  let samePairs : Finset (Fin m × Fin m) :=
    (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      (p : ℤ) ∣ (a ij.1 - a ij.2)
  let diffPairs : Finset (Fin m × Fin m) :=
    (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      ¬ ((p : ℤ) ∣ (a ij.1 - a ij.2))
  let fiber : Fin m → Finset (Fin m) := fun i =>
    (Finset.univ : Finset (Fin m)).filter fun j =>
      a i % (p : ℤ) = a j % (p : ℤ)
  have hfiber_le : ∀ i : Fin m, ((fiber i).card : ℝ) ≤ (1 - η) * (m : ℝ) := by
    intro i
    have hhyp := h p hp (a i % (p : ℤ))
    have hset : fiber i = (Finset.univ : Finset (Fin m)).filter
        fun j => a j % (p : ℤ) = a i % (p : ℤ) := by
      dsimp [fiber]
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hji; exact hji.symm
      · intro hji; exact hji.symm
    rw [hset]
    exact hhyp
  have samePairs_eq : samePairs =
      (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        a ij.1 % (p : ℤ) = a ij.2 % (p : ℤ) := by
    ext ij
    simp only [samePairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmod_iff (a ij.1) (a ij.2)
  have hsame_sum : samePairs.card = ∑ i : Fin m, (fiber i).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun ij : Fin m × Fin m => ij.1) (s := samePairs)
      (t := (Finset.univ : Finset (Fin m)))
      (H := fun _ _ => Finset.mem_univ _)
    rw [hfib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [card_filter_fst_eq samePairs i]
    congr 1
    ext j
    simp only [samePairs_eq, Finset.mem_filter, Finset.mem_univ, true_and, fiber]
  have hsame_le : (samePairs.card : ℝ) ≤ (1 - η) * (m : ℝ) ^ 2 := by
    have h1 : (samePairs.card : ℝ) =
        ∑ i : Fin m, ((fiber i).card : ℝ) := by
      rw [hsame_sum]
      push_cast
      ring
    rw [h1]
    have hsum_le : (∑ i : Fin m, ((fiber i).card : ℝ)) ≤
        ∑ _i : Fin m, ((1 - η) * (m : ℝ)) :=
      Finset.sum_le_sum fun i _ => hfiber_le i
    have hright : (∑ _i : Fin m, ((1 - η) * (m : ℝ))) =
        (1 - η) * (m : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    linarith
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m × Fin m)))
    (p := fun ij : Fin m × Fin m => (p : ℤ) ∣ (a ij.1 - a ij.2))
  have htotal : (samePairs.card : ℝ) + (diffPairs.card : ℝ) = (m : ℝ) ^ 2 := by
    have hnat : samePairs.card + diffPairs.card =
        (Finset.univ : Finset (Fin m × Fin m)).card := by
      simpa [samePairs, diffPairs] using hpart
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hnat
    have hcast : (samePairs.card : ℝ) + (diffPairs.card : ℝ) =
        ((samePairs.card + diffPairs.card : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, hnat]
    push_cast
    ring
  have hdiff_lower : η * (m : ℝ) ^ 2 ≤ (diffPairs.card : ℝ) := by
    nlinarith
  simpa [diffPairs]

private lemma nonconc_quad_count {m : ℕ} {η : ℝ} (hη : 0 < η)
    (a b : Fin m → ℤ)
    (ha : ∀ (p : ℕ), Nat.Prime p → ∀ r : ℤ,
      ((Finset.univ.filter fun i => a i % (p : ℤ) = r).card : ℝ) ≤
        (1 - η) * (m : ℝ))
    (hb : ∀ (p : ℕ), Nat.Prime p → ∀ r : ℤ,
      ((Finset.univ.filter fun k => b k % (p : ℤ) = r).card : ℝ) ≤
        (1 - η) * (m : ℝ))
    (p : ℕ) (hp : Nat.Prime p) :
    η ^ 2 * (m : ℝ) ^ 4 ≤
      (((Finset.univ : Finset (Fin m × Fin m × Fin m × Fin m)).filter fun q =>
        ¬ ((p : ℤ) ∣
          ((a q.1 - a q.2.1) * (b q.2.2.1 - b q.2.2.2)))).card : ℝ) := by
  classical
  let A : Finset (Fin m × Fin m) :=
    (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      ¬ ((p : ℤ) ∣ (a ij.1 - a ij.2))
  let B : Finset (Fin m × Fin m) :=
    (Finset.univ : Finset (Fin m × Fin m)).filter fun kl =>
      ¬ ((p : ℤ) ∣ (b kl.1 - b kl.2))
  let Qgood : Finset (Fin m × Fin m × Fin m × Fin m) :=
    (Finset.univ : Finset (Fin m × Fin m × Fin m × Fin m)).filter fun q =>
      ¬ ((p : ℤ) ∣
        ((a q.1 - a q.2.1) * (b q.2.2.1 - b q.2.2.2)))
  have hA : η * (m : ℝ) ^ 2 ≤ (A.card : ℝ) :=
    nonconc_pair_count hη a ha p hp
  have hB : η * (m : ℝ) ^ 2 ≤ (B.card : ℝ) :=
    nonconc_pair_count hη b hb p hp
  let prodAB : Finset ((Fin m × Fin m) × (Fin m × Fin m)) := A.product B
  let emb : (Fin m × Fin m) × (Fin m × Fin m) →
      (Fin m × Fin m × Fin m × Fin m) :=
    fun r => (r.1.1, r.1.2, r.2.1, r.2.2)
  have hemb_inj : Function.Injective emb := by
    intro r1 r2 h
    rcases r1 with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    rcases r2 with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
    simp only [emb, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  have himg_sub : prodAB.image emb ⊆ Qgood := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
    have hrA : r.1 ∈ A := (Finset.mem_product.mp hr).1
    have hrB : r.2 ∈ B := (Finset.mem_product.mp hr).2
    have hAnot : ¬ ((p : ℤ) ∣ (a r.1.1 - a r.1.2)) :=
      (Finset.mem_filter.mp hrA).2
    have hBnot : ¬ ((p : ℤ) ∣ (b r.2.1 - b r.2.2)) :=
      (Finset.mem_filter.mp hrB).2
    have hprodnot : ¬ ((p : ℤ) ∣
        ((a r.1.1 - a r.1.2) * (b r.2.1 - b r.2.2))) := by
      intro hdvd
      have hdvd_nat : p ∣
          ((a r.1.1 - a r.1.2) * (b r.2.1 - b r.2.2)).natAbs :=
        (Int.natCast_dvd).mp hdvd
      rw [Int.natAbs_mul] at hdvd_nat
      rcases (hp.dvd_mul.mp hdvd_nat) with h1 | h2
      · exact hAnot ((Int.natCast_dvd).mpr h1)
      · exact hBnot ((Int.natCast_dvd).mpr h2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprodnot⟩
  have hQ_ge : ((prodAB.image emb).card : ℝ) ≤ (Qgood.card : ℝ) := by
    exact_mod_cast Finset.card_le_card himg_sub
  have hprod_card : ((prodAB.card : ℕ) : ℝ) = (A.card : ℝ) * (B.card : ℝ) := by
    dsimp [prodAB]
    rw [Finset.card_product]
    push_cast
    ring
  have hprod_card2 : ((prodAB.image emb).card : ℕ) = prodAB.card :=
    Finset.card_image_of_injective prodAB hemb_inj
  have hABprod : η ^ 2 * (m : ℝ) ^ 4 ≤ (A.card : ℝ) * (B.card : ℝ) := by
    have hA_nonneg : 0 ≤ η * (m : ℝ) ^ 2 := by
      apply mul_nonneg hη.le
      positivity
    have hmul := mul_le_mul hA hB hA_nonneg (Nat.cast_nonneg A.card)
    have hleft : (η * (m : ℝ) ^ 2) * (η * (m : ℝ) ^ 2) =
        η ^ 2 * (m : ℝ) ^ 4 := by ring
    linarith
  have hprod_card' : ((prodAB.image emb).card : ℝ) =
      (A.card : ℝ) * (B.card : ℝ) := by
    rw [hprod_card2, hprod_card]
  calc η ^ 2 * (m : ℝ) ^ 4
      ≤ (A.card : ℝ) * (B.card : ℝ) := hABprod
    _ = ((prodAB.image emb).card : ℝ) := hprod_card'.symm
    _ ≤ (Qgood.card : ℝ) := hQ_ge
    _ = (((Finset.univ : Finset (Fin m × Fin m × Fin m × Fin m)).filter fun q =>
          ¬ ((p : ℤ) ∣
            ((a q.1 - a q.2.1) * (b q.2.2.1 - b q.2.2.2)))).card : ℝ) := rfl

private lemma circleDist_rat_mul_eq {a' : ℤ} {q : ℕ} (hq : 0 < q)
    {θ β : ℝ} (hθ : θ = (a' : ℝ) / (q : ℝ) + β) {z w : ℤ}
    (hdiv : (q : ℤ) ∣ z) :
    circleDist (θ * (z : ℝ) * (w : ℝ)) =
      circleDist (β * (z : ℝ) * (w : ℝ)) := by
  obtain ⟨c, hz⟩ := hdiv
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have harg : θ * (z : ℝ) * (w : ℝ) =
      β * (z : ℝ) * (w : ℝ) + ((a' * c * w : ℤ) : ℝ) := by
    rw [hθ, hz]
    push_cast
    field_simp [hqne]
    ring
  rw [harg]
  exact circleDist_add_int _ _

private lemma sum_box_same_eq_fibers {α : Type*} [DecidableEq α] [DecidableEq ℤ]
    (s : Finset α) (box : α → ℤ) (g : α → α → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, if box i = box j then g i j else 0) =
      ∑ t ∈ s.image box,
        ∑ i ∈ s.filter (fun i => box i = t),
          ∑ j ∈ s.filter (fun j => box j = t), g i j := by
  classical
  let boxes := s.image box
  let g' : α → ℝ := fun i =>
    ∑ j ∈ s, if box i = box j then g i j else 0
  have h1 : (∑ i ∈ s, g' i) =
      ∑ t ∈ boxes, ∑ i ∈ s.filter (fun i => box i = t), g' i := by
    exact (Finset.sum_fiberwise_of_maps_to
      (s := s) (t := boxes) (g := box)
      (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩) g').symm
  have h2 : ∀ t ∈ boxes,
      (∑ i ∈ s.filter (fun i => box i = t), g' i) =
      ∑ i ∈ s.filter (fun i => box i = t),
        ∑ j ∈ s.filter (fun j => box j = t), g i j := by
    intro t ht
    apply Finset.sum_congr rfl
    intro i hi
    have hbox : box i = t := (Finset.mem_filter.mp hi).2
    dsimp [g']
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : box i = box j
    · have h' : box j = t := by rw [← h, hbox]
      simp [h, h']
    · have h' : ¬ (box j = t) := by
        intro hh
        apply h
        rw [hbox, hh]
      simp [h, h']
  calc (∑ i ∈ s, ∑ j ∈ s, if box i = box j then g i j else 0)
      = ∑ i ∈ s, g' i := rfl
    _ = ∑ t ∈ boxes, ∑ i ∈ s.filter (fun i => box i = t), g' i := h1
    _ = ∑ t ∈ boxes,
          ∑ i ∈ s.filter (fun i => box i = t),
            ∑ j ∈ s.filter (fun j => box j = t), g i j := by
          apply Finset.sum_congr rfl
          intro t ht
          exact h2 t ht

private lemma box_same_pair_sum_lower {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℤ) (hf : Function.Injective f)
    {H : ℕ} (_hH : 0 < H)
    (hcards : 4 ≤ (s.card : ℝ) /
      (((s.image fun i => f i / (H : ℤ)).card : ℕ) : ℝ)) :
    (((s.card : ℝ) ^ 4) /
      (24 * (((s.image fun i => f i / (H : ℤ)).card : ℕ) : ℝ) ^ 3)) ≤
      ∑ i ∈ s, ∑ j ∈ s,
        if f i / (H : ℤ) = f j / (H : ℤ) then
          ((f i - f j : ℤ) : ℝ) ^ 2 else 0 := by
  classical
  let box : α → ℤ := fun i => f i / (H : ℤ)
  let boxes : Finset ℤ := s.image box
  let fib : ℤ → Finset α := fun t => s.filter fun i => box i = t
  let c : ℤ → ℝ := fun t => (fib t).card
  let pairSum : ℤ → ℝ := fun t =>
    ∑ i ∈ fib t, ∑ j ∈ fib t, ((f i - f j : ℤ) : ℝ) ^ 2
  have hcards' : 4 ≤ (s.card : ℝ) / (boxes.card : ℝ) := by
    simpa [boxes, box]
  have hN_ne : boxes.card ≠ 0 := by
    intro h0
    rw [h0] at hcards'
    simp only [Nat.cast_zero, div_zero] at hcards'
    linarith
  have hNpos : 0 < boxes.card := Nat.pos_of_ne_zero hN_ne
  have hNposR : 0 < (boxes.card : ℝ) := by exact_mod_cast hNpos
  have hcard_sum : s.card = ∑ t ∈ boxes, (fib t).card := by
    exact Finset.card_eq_sum_card_fiberwise
      (f := box) (s := s) (t := boxes)
      (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have hsum_c : (∑ t ∈ boxes, c t) = (s.card : ℝ) := by
    dsimp [c]
    rw [← Nat.cast_sum, ← hcard_sum]
  have hjensen := sum_pow_four_ge boxes c
  rw [hsum_c] at hjensen
  have hJensen_div : (s.card : ℝ) ^ 4 / (boxes.card : ℝ) ^ 3 ≤
      ∑ t ∈ boxes, (c t) ^ 4 := by
    have hNpow : 0 < (boxes.card : ℝ) ^ 3 := pow_pos hNposR 3
    rw [div_le_iff₀ hNpow, mul_comm]
    exact hjensen
  have hfib_lower : ∀ t ∈ boxes,
      ((c t) ^ 4 - 16) / 12 ≤ pairSum t := by
    intro t ht
    have hcard_img : ((fib t).image f).card = (fib t).card :=
      Finset.card_image_of_injective (fib t) hf
    have hbase := sum_sq_distinct_int_ge ((fib t).image f)
    rw [hcard_img] at hbase
    have hfinj : Set.InjOn f ((fib t : Finset α) : Set α) :=
      fun a _ b _ h => hf h
    have hrew : (∑ x ∈ (fib t).image f, ∑ y ∈ (fib t).image f,
          ((x - y : ℤ) : ℝ) ^ 2) =
        ∑ i ∈ fib t, ∑ j ∈ fib t, ((f i - f j : ℤ) : ℝ) ^ 2 := by
      calc
        (∑ x ∈ (fib t).image f, ∑ y ∈ (fib t).image f,
            ((x - y : ℤ) : ℝ) ^ 2)
            = ∑ i ∈ fib t, ∑ y ∈ (fib t).image f,
                ((f i - y : ℤ) : ℝ) ^ 2 := by
                exact Finset.sum_image (f := fun x =>
                  ∑ y ∈ (fib t).image f, ((x - y : ℤ) : ℝ) ^ 2) hfinj
        _ = ∑ i ∈ fib t, ∑ j ∈ fib t,
                ((f i - f j : ℤ) : ℝ) ^ 2 := by
                apply Finset.sum_congr rfl
                intro i hi
                exact Finset.sum_image (f := fun y =>
                  ((f i - y : ℤ) : ℝ) ^ 2) hfinj
    rw [hrew] at hbase
    simpa [c, pairSum] using hbase
  have hblocks : (s.card : ℝ) ^ 4 / (24 * (boxes.card : ℝ) ^ 3) ≤
      ∑ t ∈ boxes, ((c t) ^ 4 - 16) / 12 := by
    have hsum_eq : (∑ t ∈ boxes, ((c t) ^ 4 - 16) / 12) =
        ((∑ t ∈ boxes, (c t) ^ 4) - 16 * (boxes.card : ℝ)) / 12 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum_eq]
    have hAeq : (s.card : ℝ) ^ 4 / (boxes.card : ℝ) ^ 3 =
        (boxes.card : ℝ) * ((s.card : ℝ) / (boxes.card : ℝ)) ^ 4 := by
      field_simp [ne_of_gt hNposR]
    have hA_ge : 32 * (boxes.card : ℝ) ≤
        (s.card : ℝ) ^ 4 / (boxes.card : ℝ) ^ 3 := by
      rw [hAeq]
      have hpow : (4 : ℝ) ^ 4 ≤ ((s.card : ℝ) / (boxes.card : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hcards' 4
      have hmul := mul_le_mul_of_nonneg_left hpow hNposR.le
      have hmul' : (boxes.card : ℝ) * 256 ≤
          (boxes.card : ℝ) * ((s.card : ℝ) / (boxes.card : ℝ)) ^ 4 := by
        norm_num at hmul
        exact hmul
      have h32 : 32 * (boxes.card : ℝ) ≤ (boxes.card : ℝ) * 256 := by
        nlinarith [hNposR]
      exact le_trans h32 hmul'
    have hleft : (s.card : ℝ) ^ 4 / (24 * (boxes.card : ℝ) ^ 3) =
        ((s.card : ℝ) ^ 4 / (boxes.card : ℝ) ^ 3) / 24 := by
      field_simp [ne_of_gt hNposR]
    rw [hleft]
    linarith
  have hpair_eq : (∑ i ∈ s, ∑ j ∈ s,
        if f i / (H : ℤ) = f j / (H : ℤ) then
          ((f i - f j : ℤ) : ℝ) ^ 2 else 0) =
      ∑ t ∈ boxes, pairSum t := by
    have h := sum_box_same_eq_fibers s box (fun i j => ((f i - f j : ℤ) : ℝ) ^ 2)
    simpa [boxes, box, fib, pairSum] using h
  rw [hpair_eq]
  exact le_trans hblocks (Finset.sum_le_sum fun t ht => hfib_lower t ht)

private lemma nested_mul_sum_eq {m : ℕ} (sA : Finset (Fin m))
    (Aif Bif : Fin m → Fin m → ℝ) :
    (∑ i ∈ sA, ∑ j ∈ sA, Aif i j) * (∑ k : Fin m, ∑ l : Fin m, Bif k l) =
      ∑ i ∈ sA, ∑ j ∈ sA, ∑ k : Fin m, ∑ l : Fin m, Aif i j * Bif k l := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]

private lemma box_card_le_two_of_R_le_H {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℤ) {H : ℕ} (hH : 0 < H) {R : ℝ}
    (hRH : R ≤ (H : ℝ))
    (hrange : ∀ i ∈ s, 0 ≤ (f i : ℝ) ∧ (f i : ℝ) ≤ R) :
    (s.image fun i => f i / (H : ℤ)).card ≤ 2 := by
  classical
  have hsub : s.image (fun i => f i / (H : ℤ)) ⊆ ({0, 1} : Finset ℤ) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
    have h0 : 0 ≤ f i := by exact_mod_cast (hrange i hi).1
    have hR : (f i : ℝ) ≤ R := (hrange i hi).2
    have hleH : (f i : ℝ) ≤ (H : ℝ) := le_trans hR hRH
    have hleH_int : f i ≤ (H : ℤ) := by exact_mod_cast hleH
    have hquot : f i / (H : ℤ) = 0 ∨ f i / (H : ℤ) = 1 := by
      rcases lt_or_eq_of_le hleH_int with hlt | heq
      · left
        apply Int.ediv_eq_zero_of_lt_abs h0
        rw [abs_of_nonneg (by exact_mod_cast hH.le : (0 : ℤ) ≤ (H : ℤ))]
        exact hlt
      · right
        rw [heq]
        exact Int.ediv_self (by exact_mod_cast hH.ne')
    rcases hquot with h0q | h1q
    · simp [h0q]
    · simp [h1q]
  have hcard := Finset.card_le_card hsub
  have hcard2 : ({0, 1} : Finset ℤ).card = 2 := by decide
  rwa [hcard2] at hcard

private lemma m4b_phi_lower {m : ℕ} (hm : 0 < m) (C3 : ℝ) (hC3 : 1 ≤ C3)
    (a b : Fin m → ℤ) (ha_inj : Function.Injective a)
    (hb_inj : Function.Injective b)
    (Aq : Finset (Fin m))
    (H : ℕ) (hH : 0 < H)
    (B : ℝ) (hBpos : 0 < B)
    (hNA : (((Aq.image fun i => a i / (H : ℤ)).card : ℕ) : ℝ) ≤ B)
    (hNB : ((((Finset.univ : Finset (Fin m)).image fun k =>
        b k / (H : ℤ)).card : ℕ) : ℝ) ≤ B)
    (hAqN : 4 ≤ (Aq.card : ℝ) /
      (((Aq.image fun i => a i / (H : ℤ)).card : ℕ) : ℝ))
    (hBN : 4 ≤ (m : ℝ) /
      ((((Finset.univ : Finset (Fin m)).image fun k =>
        b k / (H : ℤ)).card : ℕ) : ℝ))
    (a' : ℤ) (q : ℕ) (hq_pos : 0 < q)
    (θ β : ℝ) (hθ : θ = (a' : ℝ) / (q : ℝ) + β)
    (hdivA : ∀ i ∈ Aq, ∀ j ∈ Aq, (q : ℤ) ∣ (a i - a j))
    (hsmallbox : ∀ i ∈ Aq, ∀ j ∈ Aq, ∀ k l : Fin m,
      a i / (H : ℤ) = a j / (H : ℤ) →
      b k / (H : ℤ) = b l / (H : ℤ) →
      |β * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ)| ≤ 1 / 2) :
    β ^ 2 * ((Aq.card : ℝ) ^ 4 * (m : ℝ)) / (576 * B ^ 6) ≤ roosPhi a b θ := by
  classical
  have hm_posR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hC3pos : 0 < C3 := lt_of_lt_of_le zero_lt_one hC3
  let boxA : Fin m → ℤ := fun i => a i / (H : ℤ)
  let boxB : Fin m → ℤ := fun k => b k / (H : ℤ)
  let NA : ℕ := (Aq.image boxA).card
  let NB : ℕ := ((Finset.univ : Finset (Fin m)).image boxB).card
  have hNA' : (NA : ℝ) ≤ B := by simpa [NA, boxA] using hNA
  have hNB' : (NB : ℝ) ≤ B := by simpa [NB, boxB] using hNB
  have hAqN' : 4 ≤ (Aq.card : ℝ) / (NA : ℝ) := by simpa [NA, boxA] using hAqN
  have hBN' : 4 ≤ (m : ℝ) / (NB : ℝ) := by simpa [NB, boxB] using hBN
  have hNApos : 0 < NA := by
    by_contra h
    have h0 : NA = 0 := Nat.eq_zero_of_not_pos h
    rw [h0] at hAqN'
    simp only [Nat.cast_zero, div_zero] at hAqN'
    linarith
  have hNBpos : 0 < NB := by
    by_contra h
    have h0 : NB = 0 := Nat.eq_zero_of_not_pos h
    rw [h0] at hBN'
    simp only [Nat.cast_zero, div_zero] at hBN'
    linarith
  let Aif : Fin m → Fin m → ℝ := fun i j =>
    if boxA i = boxA j then ((a i - a j : ℤ) : ℝ) ^ 2 else 0
  let Bif : Fin m → Fin m → ℝ := fun k l =>
    if boxB k = boxB l then ((b k - b l : ℤ) : ℝ) ^ 2 else 0
  let SA : ℝ := ∑ i ∈ Aq, ∑ j ∈ Aq, Aif i j
  let SB : ℝ := ∑ k : Fin m, ∑ l : Fin m, Bif k l
  have hSAlb0 := box_same_pair_sum_lower Aq a ha_inj hH hAqN
  have hSAlb : (Aq.card : ℝ) ^ 4 / (24 * (NA : ℝ) ^ 3) ≤ SA := by
    simpa [SA, Aif, NA, boxA] using hSAlb0
  have hBN' : 4 ≤ (((Finset.univ : Finset (Fin m)).card : ℕ) : ℝ) /
      ((((Finset.univ : Finset (Fin m)).image fun k =>
        b k / (H : ℤ)).card : ℕ) : ℝ) := by
    simpa using hBN
  have hSBlb0 := box_same_pair_sum_lower (Finset.univ : Finset (Fin m)) b hb_inj hH hBN'
  have hSBlb : (m : ℝ) ^ 4 / (24 * (NB : ℝ) ^ 3) ≤ SB := by
    simpa [SB, Bif, NB, boxB] using hSBlb0
  have hSA_ge_B : (Aq.card : ℝ) ^ 4 / (24 * B ^ 3) ≤ SA := by
    have hNAposR : 0 < (NA : ℝ) := by exact_mod_cast hNApos
    have hpowNA : (NA : ℝ) ^ 3 ≤ B ^ 3 :=
      pow_le_pow_left₀ hNAposR.le hNA' 3
    have hdenle : 24 * (NA : ℝ) ^ 3 ≤ 24 * B ^ 3 := by nlinarith
    have hdenposNA : 0 < 24 * (NA : ℝ) ^ 3 :=
      mul_pos (by norm_num) (pow_pos hNAposR 3)
    have hdenposB : 0 < 24 * B ^ 3 :=
      mul_pos (by norm_num) (pow_pos hBpos 3)
    have hinv : 1 / (24 * B ^ 3) ≤ 1 / (24 * (NA : ℝ) ^ 3) :=
      one_div_le_one_div_of_le hdenposNA hdenle
    have hfrac : (Aq.card : ℝ) ^ 4 / (24 * B ^ 3) ≤
        (Aq.card : ℝ) ^ 4 / (24 * (NA : ℝ) ^ 3) := by
      have hmul := mul_le_mul_of_nonneg_left hinv
        (pow_nonneg (Nat.cast_nonneg Aq.card) 4)
      calc (Aq.card : ℝ) ^ 4 / (24 * B ^ 3)
          = (Aq.card : ℝ) ^ 4 * (1 / (24 * B ^ 3)) := by ring
        _ ≤ (Aq.card : ℝ) ^ 4 * (1 / (24 * (NA : ℝ) ^ 3)) := hmul
        _ = (Aq.card : ℝ) ^ 4 / (24 * (NA : ℝ) ^ 3) := by ring
    exact le_trans hfrac hSAlb
  have hSB_ge_B : (m : ℝ) ^ 4 / (24 * B ^ 3) ≤ SB := by
    have hNBposR : 0 < (NB : ℝ) := by exact_mod_cast hNBpos
    have hpowNB : (NB : ℝ) ^ 3 ≤ B ^ 3 :=
      pow_le_pow_left₀ hNBposR.le hNB' 3
    have hdenle : 24 * (NB : ℝ) ^ 3 ≤ 24 * B ^ 3 := by nlinarith
    have hdenposNB : 0 < 24 * (NB : ℝ) ^ 3 :=
      mul_pos (by norm_num) (pow_pos hNBposR 3)
    have hdenposB : 0 < 24 * B ^ 3 :=
      mul_pos (by norm_num) (pow_pos hBpos 3)
    have hinv : 1 / (24 * B ^ 3) ≤ 1 / (24 * (NB : ℝ) ^ 3) :=
      one_div_le_one_div_of_le hdenposNB hdenle
    have hfrac : (m : ℝ) ^ 4 / (24 * B ^ 3) ≤
        (m : ℝ) ^ 4 / (24 * (NB : ℝ) ^ 3) := by
      have hmul := mul_le_mul_of_nonneg_left hinv
        (pow_nonneg (Nat.cast_nonneg m) 4)
      calc (m : ℝ) ^ 4 / (24 * B ^ 3)
          = (m : ℝ) ^ 4 * (1 / (24 * B ^ 3)) := by ring
        _ ≤ (m : ℝ) ^ 4 * (1 / (24 * (NB : ℝ) ^ 3)) := hmul
        _ = (m : ℝ) ^ 4 / (24 * (NB : ℝ) ^ 3) := by ring
    exact le_trans hfrac hSBlb
  have hterm_ge : ∀ i ∈ Aq, ∀ j ∈ Aq, ∀ k : Fin m, ∀ l : Fin m,
      β ^ 2 * (Aif i j * Bif k l) ≤
        (circleDist (θ * ((a i - a j : ℤ) : ℝ) *
          ((b k - b l : ℤ) : ℝ))) ^ 2 := by
    intro i hi j hj k l
    by_cases hA : boxA i = boxA j
    · by_cases hB : boxB k = boxB l
      · have hAif : Aif i j = ((a i - a j : ℤ) : ℝ) ^ 2 := by
          simp [Aif, hA]
        have hBif : Bif k l = ((b k - b l : ℤ) : ℝ) ^ 2 := by
          simp [Bif, hB]
        rw [hAif, hBif]
        have hdiv : (q : ℤ) ∣ (a i - a j) := hdivA i hi j hj
        have hcirc : circleDist (θ * ((a i - a j : ℤ) : ℝ) *
              ((b k - b l : ℤ) : ℝ)) =
            circleDist (β * ((a i - a j : ℤ) : ℝ) *
              ((b k - b l : ℤ) : ℝ)) :=
          circleDist_rat_mul_eq hq_pos hθ hdiv
        have hsmall := hsmallbox i hi j hj k l hA hB
        have hcd_eq : circleDist (β * ((a i - a j : ℤ) : ℝ) *
              ((b k - b l : ℤ) : ℝ)) =
            |β * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ)| :=
          circleDist_eq_abs_of_le_half hsmall
        rw [hcirc, hcd_eq, sq_abs]
        nlinarith
      · have hBif : Bif k l = 0 := by simp [Bif, hB]
        rw [hBif]
        have hzero : β ^ 2 * (Aif i j * 0) = 0 := by ring
        rw [hzero]
        exact sq_nonneg _
    · have hAif : Aif i j = 0 := by simp [Aif, hA]
      rw [hAif]
      have hzero : β ^ 2 * (0 * Bif k l) = 0 := by ring
      rw [hzero]
      exact sq_nonneg _
  let Ssum : ℝ :=
    ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
      (circleDist (θ * ((a i - a j : ℤ) : ℝ) *
        ((b k - b l : ℤ) : ℝ))) ^ 2
  have hsum_ge : β ^ 2 * (SA * SB) ≤ Ssum := by
    have hfac : β ^ 2 * (SA * SB) =
        ∑ i ∈ Aq, ∑ j ∈ Aq, ∑ k : Fin m, ∑ l : Fin m,
          β ^ 2 * (Aif i j * Bif k l) := by
      rw [show SA * SB =
        ∑ i ∈ Aq, ∑ j ∈ Aq, ∑ k : Fin m, ∑ l : Fin m,
          Aif i j * Bif k l from nested_mul_sum_eq Aq Aif Bif]
      simp_rw [Finset.mul_sum]
    rw [hfac]
    have hinnerA : ∀ i ∈ Aq,
        (∑ j ∈ Aq, ∑ k : Fin m, ∑ l : Fin m, β ^ 2 * (Aif i j * Bif k l)) ≤
        (∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          (circleDist (θ * ((a i - a j : ℤ) : ℝ) *
            ((b k - b l : ℤ) : ℝ))) ^ 2) := by
      intro i hi
      have h1 : (∑ j ∈ Aq, ∑ k : Fin m, ∑ l : Fin m,
            β ^ 2 * (Aif i j * Bif k l)) ≤
          ∑ j ∈ Aq, ∑ k : Fin m, ∑ l : Fin m,
            (circleDist (θ * ((a i - a j : ℤ) : ℝ) *
              ((b k - b l : ℤ) : ℝ))) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        apply Finset.sum_le_sum
        intro k hk
        apply Finset.sum_le_sum
        intro l hl
        exact hterm_ge i hi j hj k l
      have h2 : (∑ j ∈ Aq, ∑ k : Fin m, ∑ l : Fin m,
            (circleDist (θ * ((a i - a j : ℤ) : ℝ) *
              ((b k - b l : ℤ) : ℝ))) ^ 2) ≤
          ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            (circleDist (θ * ((a i - a j : ℤ) : ℝ) *
              ((b k - b l : ℤ) : ℝ))) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Aq)
        intro j _ _
        apply Finset.sum_nonneg
        intro k _
        apply Finset.sum_nonneg
        intro l _
        exact sq_nonneg _
      exact le_trans h1 h2
    have h3 : (∑ i ∈ Aq, ∑ j ∈ Aq, ∑ k : Fin m, ∑ l : Fin m,
          β ^ 2 * (Aif i j * Bif k l)) ≤
        ∑ i ∈ Aq, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          (circleDist (θ * ((a i - a j : ℤ) : ℝ) *
            ((b k - b l : ℤ) : ℝ))) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact hinnerA i hi
    have h4 : (∑ i ∈ Aq, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          (circleDist (θ * ((a i - a j : ℤ) : ℝ) *
            ((b k - b l : ℤ) : ℝ))) ^ 2) ≤ Ssum := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Aq)
      intro i _ _
      apply Finset.sum_nonneg
      intro j _
      apply Finset.sum_nonneg
      intro k _
      apply Finset.sum_nonneg
      intro l _
      exact sq_nonneg _
    exact le_trans h3 h4
  have hSA_nonneg : 0 ≤ SA := by
    have hdenposB : 0 < 24 * B ^ 3 := mul_pos (by norm_num) (pow_pos hBpos 3)
    have hlow_nonneg : 0 ≤ (Aq.card : ℝ) ^ 4 / (24 * B ^ 3) :=
      div_nonneg (pow_nonneg (Nat.cast_nonneg Aq.card) 4) hdenposB.le
    exact le_trans hlow_nonneg hSA_ge_B
  have hSB_nonneg : 0 ≤ SB := by
    have hdenposB : 0 < 24 * B ^ 3 := mul_pos (by norm_num) (pow_pos hBpos 3)
    have hlow_nonneg : 0 ≤ (m : ℝ) ^ 4 / (24 * B ^ 3) :=
      div_nonneg (pow_nonneg (Nat.cast_nonneg m) 4) hdenposB.le
    exact le_trans hlow_nonneg hSB_ge_B
  have hB_lb_nonneg : 0 ≤ (m : ℝ) ^ 4 / (24 * B ^ 3) := by
    have hdenposB : 0 < 24 * B ^ 3 := mul_pos (by norm_num) (pow_pos hBpos 3)
    exact div_nonneg (pow_nonneg (Nat.cast_nonneg m) 4) hdenposB.le
  have hmulprod := mul_le_mul hSA_ge_B hSB_ge_B hB_lb_nonneg hSA_nonneg
  have hprod_eq : ((Aq.card : ℝ) ^ 4 / (24 * B ^ 3)) *
        ((m : ℝ) ^ 4 / (24 * B ^ 3)) =
      ((Aq.card : ℝ) ^ 4 * (m : ℝ) ^ 4) / (576 * B ^ 6) := by
    have hBne : B ≠ 0 := ne_of_gt hBpos
    field_simp [hBne]
    ring
  have hbetaprod : β ^ 2 * (((Aq.card : ℝ) ^ 4 * (m : ℝ) ^ 4) / (576 * B ^ 6)) ≤
      β ^ 2 * (SA * SB) := by
    have hmulprod' : ((Aq.card : ℝ) ^ 4 * (m : ℝ) ^ 4) / (576 * B ^ 6) ≤
        SA * SB := by
      rwa [hprod_eq] at hmulprod
    exact mul_le_mul_of_nonneg_left hmulprod' (sq_nonneg β)
  have hm3pos : 0 < (m : ℝ) ^ 3 := pow_pos hm_posR 3
  have hstep1 := mul_le_mul_of_nonneg_left (le_trans hbetaprod hsum_ge)
    (inv_nonneg.mpr hm3pos.le)
  have hroos_def : roosPhi a b θ = ((m : ℝ) ^ 3)⁻¹ * Ssum := rfl
  have hstep2 : ((m : ℝ) ^ 3)⁻¹ *
        (β ^ 2 * (((Aq.card : ℝ) ^ 4 * (m : ℝ) ^ 4) / (576 * B ^ 6))) =
      β ^ 2 * ((Aq.card : ℝ) ^ 4 * (m : ℝ)) / (576 * B ^ 6) := by
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_posR
    have hBne : B ≠ 0 := ne_of_gt hBpos
    field_simp [hmne, hBne]
  rw [hroos_def]
  calc β ^ 2 * ((Aq.card : ℝ) ^ 4 * (m : ℝ)) / (576 * B ^ 6)
      = ((m : ℝ) ^ 3)⁻¹ *
          (β ^ 2 * (((Aq.card : ℝ) ^ 4 * (m : ℝ) ^ 4) / (576 * B ^ 6))) :=
            hstep2.symm
    _ ≤ ((m : ℝ) ^ 3)⁻¹ * Ssum := hstep1

private lemma roosPhi_eq_sum_quad {m : ℕ} (a b : Fin m → ℤ) (θ : ℝ) :
    roosPhi a b θ =
      ((m : ℝ) ^ 3)⁻¹ *
        ∑ q : Fin m × Fin m × Fin m × Fin m,
          (circleDist (θ * ((a q.1 - a q.2.1 : ℤ) : ℝ) *
            ((b q.2.2.1 - b q.2.2.2 : ℤ) : ℝ))) ^ 2 := by
  unfold roosPhi
  congr 1
  simp only [Fintype.sum_prod_type]

private lemma finset_int_range_ge_card {s : Finset ℤ} (hs : s.Nonempty) :
    ((s.card : ℤ) - 1) ≤ s.max' hs - s.min' hs := by
  have hmin_le_max : s.min' hs ≤ s.max' hs :=
    (Finset.isLeast_min' s hs).2 (Finset.max'_mem s hs)
  have hsub : s ⊆ Finset.Icc (s.min' hs) (s.max' hs) := by
    intro x hx
    rw [Finset.mem_Icc]
    exact ⟨(Finset.isLeast_min' s hs).2 hx, (Finset.isGreatest_max' s hs).2 hx⟩
  have hcard_le : s.card ≤ (Finset.Icc (s.min' hs) (s.max' hs)).card :=
    Finset.card_le_card hsub
  have hIcc : ((Finset.Icc (s.min' hs) (s.max' hs)).card : ℤ) =
      s.max' hs + 1 - s.min' hs := by
    exact Int.card_Icc_of_le (s.min' hs) (s.max' hs) (by omega)
  have hcast : (s.card : ℤ) ≤ ((Finset.Icc (s.min' hs) (s.max' hs)).card : ℤ) := by
    exact_mod_cast hcard_le
  rw [hIcc] at hcast
  omega

private lemma stepM1 {m : ℕ} (hm : 200 ≤ m) (a b : Fin m → ℤ) (θ : ℝ)
    (K γ : ℝ) (hK : 0 < K) (hγpos : 0 < γ)
    (hγsq : γ ^ 2 = 16000 * K * (Real.log (m : ℝ) / (m : ℝ)))
    (hPhi : roosPhi a b θ ≤ K * Real.log (m : ℝ)) :
    ∃ (_iStar : Fin m) (J : Finset (Fin m)),
      (99 / 100 : ℝ) * (m : ℝ) < (J.card : ℝ) ∧
      ∀ j ∈ J, ∀ j' ∈ J,
        (98 / 100 : ℝ) * (m : ℝ) ^ 2 ≤
          (((Finset.univ : Finset (Fin m × Fin m)).filter fun r =>
            circleDist (θ * ((a j - a j' : ℤ) : ℝ) *
              ((b r.1 - b r.2 : ℤ) : ℝ)) ≤ 2 * γ).card : ℝ) := by
  classical
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlog_pos : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hγ2pos : 0 < (γ) ^ 2 := pow_pos hγpos 2
  let term : (Fin m × Fin m × Fin m × Fin m) → ℝ := fun q =>
    circleDist (θ * ((a q.1 - a q.2.1 : ℤ) : ℝ) *
      ((b q.2.2.1 - b q.2.2.2 : ℤ) : ℝ))
  let Ssum : ℝ :=
    ∑ q : Fin m × Fin m × Fin m × Fin m, (term q) ^ 2
  have hS_le : Ssum ≤ K * Real.log (m : ℝ) * (m : ℝ) ^ 3 := by
    have h := mul_le_mul_of_nonneg_right hPhi (pow_nonneg hm_pos.le 3)
    have hEq : roosPhi a b θ * (m : ℝ) ^ 3 = Ssum := by
      rw [roosPhi_eq_sum_quad]
      dsimp [Ssum, term]
      field_simp [ne_of_gt (pow_pos hm_pos 3)]
    rw [hEq] at h
    exact h
  let badQ : Finset (Fin m × Fin m × Fin m × Fin m) :=
    (Finset.univ : Finset (Fin m × Fin m × Fin m × Fin m)).filter
      fun q => γ < term q
  have hbad_markov : (badQ.card : ℝ) * (γ) ^ 2 ≤ Ssum := by
    have hcard_le : (badQ.card : ℝ) ≤ Ssum / (γ) ^ 2 := by
      have hterm : ∀ q ∈ badQ, (1 : ℝ) ≤ (term q) ^ 2 / (γ) ^ 2 := by
        intro q hq
        have hgt : γ < term q := (Finset.mem_filter.mp hq).2
        have hnonneg : 0 ≤ term q := by
          dsimp [term]
          exact circleDist_nonneg _
        have hsq : (γ) ^ 2 ≤ (term q) ^ 2 := by
          have hmul := mul_le_mul (le_of_lt hgt) (le_of_lt hgt) hγpos.le hnonneg
          nlinarith [hmul]
        rw [one_le_div hγ2pos]
        exact hsq
      calc (badQ.card : ℝ)
          = ∑ q ∈ badQ, (1 : ℝ) := by simp
        _ ≤ ∑ q ∈ badQ, (term q) ^ 2 / (γ) ^ 2 :=
              Finset.sum_le_sum hterm
        _ = (∑ q ∈ badQ, (term q) ^ 2) / (γ) ^ 2 := by
              rw [Finset.sum_div]
        _ ≤ Ssum / (γ) ^ 2 := by
              apply div_le_div_of_nonneg_right _ (le_of_lt hγ2pos)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ badQ)
                (fun q _ _ => sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right hcard_le (le_of_lt hγ2pos)
    have hcancel : Ssum / (γ) ^ 2 * (γ) ^ 2 = Ssum := by
      field_simp [ne_of_gt hγ2pos]
    rwa [hcancel] at hmul
  have hbad_upper : (badQ.card : ℝ) ≤ (m : ℝ) ^ 4 / 16000 := by
    have hcard_le : (badQ.card : ℝ) ≤ Ssum / (γ) ^ 2 :=
      (le_div_iff₀ hγ2pos).mpr hbad_markov
    have h1 : (badQ.card : ℝ) ≤
        (K * Real.log (m : ℝ) * (m : ℝ) ^ 3) / (γ) ^ 2 :=
      le_trans hcard_le (div_le_div_of_nonneg_right hS_le hγ2pos.le)
    have hsimpl : (K * Real.log (m : ℝ) * (m : ℝ) ^ 3) /
        (γ) ^ 2 = (m : ℝ) ^ 4 / 16000 := by
      rw [hγsq]
      field_simp [ne_of_gt hK, ne_of_gt hlog_pos, ne_of_gt hm_pos]
    rwa [hsimpl] at h1
  have hbad_lt : (badQ.card : ℝ) < (1 / 10000 : ℝ) * (m : ℝ) ^ 4 := by
    have hm4pos : 0 < (m : ℝ) ^ 4 := pow_pos hm_pos 4
    have := hbad_upper
    nlinarith
  let badFiber : Fin m × Fin m → ℕ := fun p =>
    (badQ.filter fun q => (q.1, q.2.1) = p).card
  have hbadFiber_sum : badQ.card =
      ∑ p : Fin m × Fin m, badFiber p := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun q : Fin m × Fin m × Fin m × Fin m => (q.1, q.2.1))
      (s := badQ) (t := (Finset.univ : Finset (Fin m × Fin m)))
      (H := fun q _ => Finset.mem_univ _)
    simpa [badFiber] using hfib
  let c0 : ℝ := (1 / 100 : ℝ) * (m : ℝ) ^ 2
  let badPairSet : Finset (Fin m × Fin m) :=
    (Finset.univ : Finset (Fin m × Fin m)).filter fun p => c0 < (badFiber p : ℝ)
  have hbadPair_lt : (badPairSet.card : ℝ) < c0 := by
    have hsum_le_bad : (∑ p ∈ badPairSet, badFiber p) ≤ badQ.card := by
      rw [hbadFiber_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
    have hsum_le_badR : (∑ p ∈ badPairSet, (badFiber p : ℝ)) ≤ (badQ.card : ℝ) := by
      have hcast : ((∑ p ∈ badPairSet, badFiber p : ℕ) : ℝ) ≤ (badQ.card : ℝ) := by
        exact_mod_cast hsum_le_bad
      simpa using hcast
    have hc0pos : 0 < c0 := by
      dsimp [c0]
      positivity
    by_cases hne : badPairSet.Nonempty
    · have hsum_strict : (badPairSet.card : ℝ) * c0 <
          ∑ p ∈ badPairSet, (badFiber p : ℝ) := by
        have hconst : (∑ _p ∈ badPairSet, c0) = (badPairSet.card : ℝ) * c0 := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [← hconst]
        exact Finset.sum_lt_sum_of_nonempty hne (fun p hp => (Finset.mem_filter.mp hp).2)
      have hcombined : (badPairSet.card : ℝ) * c0 < (badQ.card : ℝ) :=
        lt_of_lt_of_le hsum_strict hsum_le_badR
      have hratio : ((1 / 10000 : ℝ) * (m : ℝ) ^ 4) / c0 = c0 := by
        dsimp [c0]
        field_simp [ne_of_gt hm_pos]
        ring
      have hlt2 : (badPairSet.card : ℝ) <
          ((1 / 10000 : ℝ) * (m : ℝ) ^ 4) / c0 :=
        (lt_div_iff₀ hc0pos).mpr (lt_trans hcombined hbad_lt)
      rwa [hratio] at hlt2
    · have hzero : (badPairSet.card : ℝ) = 0 := by
        have : badPairSet.card = 0 := by
          by_contra hc
          exact hne (Finset.card_pos.mp (Nat.pos_of_ne_zero hc))
        simp [this]
      linarith
  let goodPairSet : Finset (Fin m × Fin m) :=
    (Finset.univ : Finset (Fin m × Fin m)).filter fun p => ¬ (c0 < (badFiber p : ℝ))
  have hgoodPair_gt : (99 / 100 : ℝ) * (m : ℝ) ^ 2 < (goodPairSet.card : ℝ) := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m × Fin m)))
      (p := fun p : Fin m × Fin m => c0 < (badFiber p : ℝ))
    have htotal_nat : goodPairSet.card + badPairSet.card =
        (Finset.univ : Finset (Fin m × Fin m)).card := by
      simpa [goodPairSet, badPairSet, add_comm] using hpart
    have htotal : (goodPairSet.card : ℝ) + (badPairSet.card : ℝ) = (m : ℝ) ^ 2 := by
      have hcast : (goodPairSet.card : ℝ) + (badPairSet.card : ℝ) =
          ((goodPairSet.card + badPairSet.card : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, htotal_nat, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
      push_cast
      ring
    have hcard_lt := hbadPair_lt
    dsimp [c0] at hcard_lt
    nlinarith
  let goodJ : Fin m → ℕ := fun i =>
    (goodPairSet.filter fun p : Fin m × Fin m => p.1 = i).card
  have hgoodJ_sum : goodPairSet.card = ∑ i : Fin m, goodJ i := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun p : Fin m × Fin m => p.1) (s := goodPairSet)
      (t := (Finset.univ : Finset (Fin m)))
      (H := fun _ _ => Finset.mem_univ _)
    simpa [goodJ] using hfib
  have hex_i : ∃ i : Fin m, (99 / 100 : ℝ) * (m : ℝ) < (goodJ i : ℝ) := by
    by_contra h
    push Not at h
    have hsum_le : (∑ i : Fin m, (goodJ i : ℝ)) ≤
        ∑ _i : Fin m, ((99 / 100 : ℝ) * (m : ℝ)) :=
      Finset.sum_le_sum fun i _ => h i
    have hleft : (∑ i : Fin m, (goodJ i : ℝ)) = (goodPairSet.card : ℝ) := by
      have h1 : (∑ i : Fin m, (goodJ i : ℝ)) =
          ((∑ i : Fin m, goodJ i : ℕ) : ℝ) := by
        push_cast
        ring
      rw [h1, ← hgoodJ_sum]
    have hright : (∑ _i : Fin m, ((99 / 100 : ℝ) * (m : ℝ))) =
        (99 / 100 : ℝ) * (m : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hleft, hright] at hsum_le
    have hgt := hgoodPair_gt
    nlinarith
  obtain ⟨iStar, hiStar⟩ := hex_i
  let J : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter fun j => (iStar, j) ∈ goodPairSet
  have hJcard : J.card = goodJ iStar := by
    have h := card_filter_fst_eq goodPairSet iStar
    simpa [J, goodJ] using h.symm
  have hJ_gt : (99 / 100 : ℝ) * (m : ℝ) < (J.card : ℝ) := by
    rwa [hJcard]
  refine ⟨iStar, J, hJ_gt, ?_⟩
  intro j hj j' hj'
  have hgood_ij : (iStar, j) ∈ goodPairSet := by
    have := (Finset.mem_filter.mp hj).2
    simpa [J] using this
  have hgood_ij' : (iStar, j') ∈ goodPairSet := by
    have := (Finset.mem_filter.mp hj').2
    simpa [J] using this
  have hbad_le_j : (badFiber (iStar, j) : ℝ) ≤ c0 := by
    exact le_of_not_gt (Finset.mem_filter.mp hgood_ij).2
  have hbad_le_j' : (badFiber (iStar, j') : ℝ) ≤ c0 := by
    exact le_of_not_gt (Finset.mem_filter.mp hgood_ij').2
  let badKL : Fin m → Finset (Fin m × Fin m) := fun q =>
    (Finset.univ : Finset (Fin m × Fin m)).filter fun r =>
      γ < term (iStar, q, r.1, r.2)
  have hbadKL_card : ∀ q : Fin m, (badKL q).card = badFiber (iStar, q) := by
    intro q
    dsimp [badKL, badFiber]
    symm
    apply Finset.card_bij
      (fun q0 _ => (q0.2.2.1, q0.2.2.2))
    · intro q0 hq0
      have hmem := Finset.mem_filter.mp hq0
      have hbad : γ < term q0 := (Finset.mem_filter.mp hmem.1).2
      have hpair : (q0.1, q0.2.1) = (iStar, q) := hmem.2
      rcases q0 with ⟨q1, q2, q3, q4⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩
    · intro q01 h1 q02 h2 heq
      have hp1 : (q01.1, q01.2.1) = (iStar, q) := (Finset.mem_filter.mp h1).2
      have hp2 : (q02.1, q02.2.1) = (iStar, q) := (Finset.mem_filter.mp h2).2
      rcases q01 with ⟨a1, b1, c1, d1⟩
      rcases q02 with ⟨a2, b2, c2, d2⟩
      simp only [Prod.mk.injEq] at hp1 hp2 heq
      rcases hp1 with ⟨rfl, rfl⟩
      rcases hp2 with ⟨rfl, rfl⟩
      rcases heq with ⟨rfl, rfl⟩
      rfl
    · intro r hr
      have hrbad : γ < term (iStar, q, r.1, r.2) :=
        (Finset.mem_filter.mp hr).2
      refine ⟨(iStar, q, r.1, r.2), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrbad⟩, rfl⟩
  have hbadKL_j : ((badKL j).card : ℝ) ≤ c0 := by
    rw [hbadKL_card j]
    exact hbad_le_j
  have hbadKL_j' : ((badKL j').card : ℝ) ≤ c0 := by
    rw [hbadKL_card j']
    exact hbad_le_j'
  let badU : Finset (Fin m × Fin m) := badKL j ∪ badKL j'
  have hbadU_card : (badU.card : ℝ) ≤ (1 / 50 : ℝ) * (m : ℝ) ^ 2 := by
    have hle : badU.card ≤ (badKL j).card + (badKL j').card :=
      Finset.card_union_le _ _
    have hleR : (badU.card : ℝ) ≤
        ((badKL j).card : ℝ) + ((badKL j').card : ℝ) := by
      exact_mod_cast hle
    have hc0_eq : c0 = (1 / 100 : ℝ) * (m : ℝ) ^ 2 := rfl
    linarith
  let GoodSet : Finset (Fin m × Fin m) :=
    (Finset.univ : Finset (Fin m × Fin m)).filter fun r =>
      circleDist (θ * ((a j - a j' : ℤ) : ℝ) *
        ((b r.1 - b r.2 : ℤ) : ℝ)) ≤ 2 * γ
  let complement : Finset (Fin m × Fin m) :=
    (Finset.univ : Finset (Fin m × Fin m)).filter fun r => r ∉ badU
  have hcomp_sub : complement ⊆ GoodSet := by
    intro r hr
    have hrU : r ∉ badU := (Finset.mem_filter.mp hr).2
    have hnotj : r ∉ badKL j := fun h => hrU (Finset.mem_union_left _ h)
    have hnotj' : r ∉ badKL j' := fun h => hrU (Finset.mem_union_right _ h)
    have hle1 : term (iStar, j, r.1, r.2) ≤ γ := by
      apply le_of_not_gt
      intro hgt
      exact hnotj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    have hle2 : term (iStar, j', r.1, r.2) ≤ γ := by
      apply le_of_not_gt
      intro hgt
      exact hnotj' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    have hEqArg : θ * ((a j - a j' : ℤ) : ℝ) * ((b r.1 - b r.2 : ℤ) : ℝ) =
        (θ * ((a iStar - a j' : ℤ) : ℝ) * ((b r.1 - b r.2 : ℤ) : ℝ)) -
        (θ * ((a iStar - a j : ℤ) : ℝ) * ((b r.1 - b r.2 : ℤ) : ℝ)) := by
      push_cast
      ring
    have htri : circleDist (θ * ((a j - a j' : ℤ) : ℝ) *
          ((b r.1 - b r.2 : ℤ) : ℝ)) ≤
        circleDist (θ * ((a iStar - a j' : ℤ) : ℝ) *
          ((b r.1 - b r.2 : ℤ) : ℝ)) +
        circleDist (θ * ((a iStar - a j : ℤ) : ℝ) *
          ((b r.1 - b r.2 : ℤ) : ℝ)) := by
      rw [hEqArg]
      exact circleDist_sub_le _ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hterm1 : term (iStar, j', r.1, r.2) =
        circleDist (θ * ((a iStar - a j' : ℤ) : ℝ) *
          ((b r.1 - b r.2 : ℤ) : ℝ)) := rfl
    have hterm2 : term (iStar, j, r.1, r.2) =
        circleDist (θ * ((a iStar - a j : ℤ) : ℝ) *
          ((b r.1 - b r.2 : ℤ) : ℝ)) := rfl
    have htot : circleDist (θ * ((a j - a j' : ℤ) : ℝ) *
          ((b r.1 - b r.2 : ℤ) : ℝ)) ≤ γ + γ := by
      refine le_trans htri ?_
      rw [← hterm1, ← hterm2]
      exact add_le_add hle2 hle1
    linarith
  have hcomp_card : (complement.card : ℝ) =
      (m : ℝ) ^ 2 - (badU.card : ℝ) := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m × Fin m)))
      (p := fun r : Fin m × Fin m => r ∈ badU)
    have hnat : ((Finset.univ : Finset (Fin m × Fin m)).filter
          (fun r => r ∈ badU)).card + complement.card =
        (Finset.univ : Finset (Fin m × Fin m)).card := by
      simpa [complement] using hpart
    have hfilter : (Finset.univ : Finset (Fin m × Fin m)).filter
        (fun r => r ∈ badU) = badU := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfilter, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hnat
    have hnatR : (badU.card : ℝ) + (complement.card : ℝ) = (m : ℝ) ^ 2 := by
      have hc : ((badU.card + complement.card : ℕ) : ℝ) = ((m * m : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hc
      nlinarith [hc]
    linarith
  have hGood_ge : (98 / 100 : ℝ) * (m : ℝ) ^ 2 ≤ (GoodSet.card : ℝ) := by
    have hcomp_le : complement.card ≤ GoodSet.card := Finset.card_le_card hcomp_sub
    have hcomp_leR : (complement.card : ℝ) ≤ (GoodSet.card : ℝ) := by
      exact_mod_cast hcomp_le
    linarith
  have hfinal : (98 / 100 : ℝ) * (m : ℝ) ^ 2 ≤
      (((Finset.univ : Finset (Fin m × Fin m)).filter fun r =>
        circleDist (θ * ((a j - a j' : ℤ) : ℝ) *
          ((b r.1 - b r.2 : ℤ) : ℝ)) ≤ 2 * γ).card : ℝ) := by
    simpa [GoodSet] using hGood_ge
  exact hfinal

private lemma stepM2 {m : ℕ} (hm : 200 ≤ m)
    (C3 γ : ℝ) (hC3 : 1 ≤ C3)
    (a b : Fin m → ℤ) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha_range : ∀ i, 0 ≤ a i ∧ (a i : ℝ) ≤ C3 * (m : ℝ))
    (hb_range : ∀ k, 0 ≤ b k ∧ (b k : ℝ) ≤ C3 * (m : ℝ))
    (θ : ℝ)
    (J : Finset (Fin m)) (hJ : (99 / 100 : ℝ) * (m : ℝ) < (J.card : ℝ))
    (hgood : ∀ j ∈ J, ∀ j' ∈ J,
      (98 / 100 : ℝ) * (m : ℝ) ^ 2 ≤
        (((Finset.univ : Finset (Fin m × Fin m)).filter fun r =>
          circleDist (θ * ((a j - a j' : ℤ) : ℝ) *
            ((b r.1 - b r.2 : ℤ) : ℝ)) ≤ 2 * γ).card : ℝ)) :
    ∃ (d1 : ℤ) (K : Finset (Fin m)) (d2 : ℤ) (q0 : ℤ) (A0 : ℤ),
      1 ≤ d1 ∧ (d1 : ℝ) ≤ 2 * C3 ∧
      (98 / 100 : ℝ) * (m : ℝ) ≤ (K.card : ℝ) ∧
      (∀ l ∈ K, ∀ l' ∈ K,
        circleDist (θ * (d1 : ℝ) * ((b l - b l' : ℤ) : ℝ)) ≤ 4 * γ) ∧
      1 ≤ d2 ∧ (d2 : ℝ) ≤ 2 * C3 ∧
      q0 = d1 * d2 ∧ 1 ≤ q0 ∧ (q0 : ℝ) ≤ 4 * C3 ^ 2 ∧
      A0 = round (θ * (q0 : ℝ)) ∧
      |θ - (A0 : ℝ) / (q0 : ℝ)| ≤ 4 * γ := by
  classical
  have hmR : (200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hC3pos : 0 < C3 := lt_of_lt_of_le zero_lt_one hC3
  let r : ℕ := J.card
  have hr_gt : (99 / 100 : ℝ) * (m : ℝ) < (r : ℝ) := by simpa [r] using hJ
  have hr_198 : (198 : ℝ) < (r : ℝ) := by
    have : (99 / 100 : ℝ) * (200 : ℝ) ≤ (99 / 100 : ℝ) * (m : ℝ) := by
      nlinarith [hmR]
    norm_num at this
    linarith
  have hr_nat : 198 < r := by exact_mod_cast hr_198
  have hr1 : 1 ≤ r := by omega
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hr1]
    norm_num
  have hr_half : (m : ℝ) / 2 < ((r - 1 : ℕ) : ℝ) := by
    nlinarith [hr_gt, hmR, hr1_cast]
  have hJimg_card : (J.image a).card = r := by
    dsimp [r]
    exact Finset.card_image_of_injective J ha_inj
  let u : Fin r ↪o ℤ := (J.image a).orderEmbOfFin hJimg_card
  have hu_mem : ∀ t : Fin r, u t ∈ J.image a := fun t =>
    Finset.orderEmbOfFin_mem (J.image a) hJimg_card t
  let dJ : Fin (r - 1) → ℤ := fun t =>
    u ⟨t.1 + 1, by have := t.2; omega⟩ - u ⟨t.1, by have := t.2; omega⟩
  have hdJ_ne : (Finset.univ : Finset (Fin (r - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨t0, _, ht0_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin (r - 1))) dJ hdJ_ne
  let d1 : ℤ := dJ t0
  have hd1_min : ∀ t : Fin (r - 1), d1 ≤ dJ t := fun t =>
    ht0_min t (Finset.mem_univ t)
  have hd1_pos : 1 ≤ d1 := by
    have hlt : (⟨t0.1, by have := t0.2; omega⟩ : Fin r) <
        ⟨t0.1 + 1, by have := t0.2; omega⟩ := by
      change t0.1 < t0.1 + 1
      omega
    have hmono := u.strictMono hlt
    dsimp [d1, dJ]
    omega
  have htele : (∑ t : Fin (r - 1), dJ t) =
      u ⟨r - 1, by omega⟩ - u ⟨0, by omega⟩ := by
    dsimp [dJ]
    exact sum_fin_sub_telescope (by omega : 1 ≤ r) (fun t : Fin r => u t)
  have hlast_mem : u ⟨r - 1, by omega⟩ ∈ J.image a := hu_mem _
  have hzero_mem : u ⟨0, by omega⟩ ∈ J.image a := hu_mem _
  rcases Finset.mem_image.mp hlast_mem with ⟨jLast, _, hjLast⟩
  rcases Finset.mem_image.mp hzero_mem with ⟨jFirst, _, hjFirst⟩
  have hlast_first_le : ((u ⟨r - 1, by omega⟩ - u ⟨0, by omega⟩ : ℤ) : ℝ) ≤
      C3 * (m : ℝ) := by
    have hlast_le : (a jLast : ℝ) ≤ C3 * (m : ℝ) := (ha_range jLast).2
    have hfirst_ge : (0 : ℝ) ≤ (a jFirst : ℝ) := by exact_mod_cast (ha_range jFirst).1
    have hEq : ((u ⟨r - 1, by omega⟩ - u ⟨0, by omega⟩ : ℤ) : ℝ) =
        (a jLast : ℝ) - (a jFirst : ℝ) := by
      rw [← hjLast, ← hjFirst]
      push_cast
      ring
    rw [hEq]
    linarith
  have hsum_gap : ((r - 1 : ℕ) : ℝ) * (d1 : ℝ) ≤ C3 * (m : ℝ) := by
    have hsum_le : (∑ t : Fin (r - 1), (d1 : ℝ)) ≤
        ∑ t : Fin (r - 1), (dJ t : ℝ) :=
      Finset.sum_le_sum fun t _ => by exact_mod_cast hd1_min t
    have hconst : (∑ _t : Fin (r - 1), (d1 : ℝ)) =
        ((r - 1 : ℕ) : ℝ) * (d1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hteleR : (∑ t : Fin (r - 1), (dJ t : ℝ)) =
        ((u ⟨r - 1, by omega⟩ - u ⟨0, by omega⟩ : ℤ) : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) htele
      simpa using this
    rw [hconst] at hsum_le
    rw [hteleR] at hsum_le
    exact le_trans hsum_le hlast_first_le
  have hd1_le : (d1 : ℝ) ≤ 2 * C3 := by
    by_contra hle
    have hdgt : 2 * C3 < (d1 : ℝ) := lt_of_not_ge hle
    have hr1pos : 0 < ((r - 1 : ℕ) : ℝ) :=
      lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2) hr_half
    have hstep1 : ((r - 1 : ℕ) : ℝ) * (2 * C3) <
        ((r - 1 : ℕ) : ℝ) * (d1 : ℝ) :=
      mul_lt_mul_of_pos_left hdgt hr1pos
    have hstep2 : (m : ℝ) / 2 * (2 * C3) <
        ((r - 1 : ℕ) : ℝ) * (2 * C3) :=
      mul_lt_mul_of_pos_right hr_half (by nlinarith [hC3])
    have hC3meq : (m : ℝ) / 2 * (2 * C3) = C3 * (m : ℝ) := by ring
    linarith
  have hhi_mem : u ⟨t0.1 + 1, by have := t0.2; omega⟩ ∈ J.image a := hu_mem _
  have hlo_mem : u ⟨t0.1, by have := t0.2; omega⟩ ∈ J.image a := hu_mem _
  rcases Finset.mem_image.mp hhi_mem with ⟨jHi, hjHiJ, hjHi⟩
  rcases Finset.mem_image.mp hlo_mem with ⟨jLo, hjLoJ, hjLo⟩
  have hd1_eq : d1 = a jHi - a jLo := by
    dsimp [d1, dJ]
    rw [← hjHi, ← hjLo]
  let GoodKL : Finset (Fin m × Fin m) :=
    (Finset.univ : Finset (Fin m × Fin m)).filter fun r =>
      circleDist (θ * (d1 : ℝ) * ((b r.1 - b r.2 : ℤ) : ℝ)) ≤ 2 * γ
  have hGoodKL : (98 / 100 : ℝ) * (m : ℝ) ^ 2 ≤ (GoodKL.card : ℝ) := by
    have hgood_d1 := hgood jHi hjHiJ jLo hjLoJ
    have hset : GoodKL =
        (Finset.univ : Finset (Fin m × Fin m)).filter fun r =>
          circleDist (θ * ((a jHi - a jLo : ℤ) : ℝ) *
            ((b r.1 - b r.2 : ℤ) : ℝ)) ≤ 2 * γ := by
      ext r
      simp only [GoodKL, Finset.mem_filter, Finset.mem_univ, true_and]
      have hEqD : (d1 : ℝ) = ((a jHi - a jLo : ℤ) : ℝ) := by
        exact_mod_cast hd1_eq
      constructor <;> intro h <;> simpa only [hEqD] using h
    rw [hset]
    exact hgood_d1
  let fiberK : Fin m → ℕ := fun k =>
    (GoodKL.filter fun r : Fin m × Fin m => r.1 = k).card
  have hfiberK_sum : GoodKL.card = ∑ k : Fin m, fiberK k := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun r : Fin m × Fin m => r.1) (s := GoodKL)
      (t := (Finset.univ : Finset (Fin m)))
      (H := fun _ _ => Finset.mem_univ _)
    simpa [fiberK] using hfib
  have hex_k : ∃ k : Fin m, (98 / 100 : ℝ) * (m : ℝ) ≤ (fiberK k : ℝ) := by
    by_contra h
    push Not at h
    have hsum_lt : (∑ k : Fin m, (fiberK k : ℝ)) <
        ∑ _k : Fin m, ((98 / 100 : ℝ) * (m : ℝ)) := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      · intro k hk
        exact h k
    have hleft : (∑ k : Fin m, (fiberK k : ℝ)) = (GoodKL.card : ℝ) := by
      have h1 : (∑ k : Fin m, (fiberK k : ℝ)) =
          ((∑ k : Fin m, fiberK k : ℕ) : ℝ) := by
        push_cast
        ring
      rw [h1, ← hfiberK_sum]
    have hright : (∑ _k : Fin m, ((98 / 100 : ℝ) * (m : ℝ))) =
        (98 / 100 : ℝ) * (m : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hleft, hright] at hsum_lt
    have hge := hGoodKL
    linarith
  obtain ⟨kStar, hkStar⟩ := hex_k
  let K : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter fun l => (kStar, l) ∈ GoodKL
  have hKcard : K.card = fiberK kStar := by
    have h := card_filter_fst_eq GoodKL kStar
    simpa [K, fiberK] using h.symm
  have hK_ge : (98 / 100 : ℝ) * (m : ℝ) ≤ (K.card : ℝ) := by
    rwa [hKcard]
  have hKpair : ∀ l ∈ K, ∀ l' ∈ K,
      circleDist (θ * (d1 : ℝ) * ((b l - b l' : ℤ) : ℝ)) ≤ 4 * γ := by
    intro l hl l' hl'
    have hmem_l : (kStar, l) ∈ GoodKL := by
      have := (Finset.mem_filter.mp hl).2
      simpa [K] using this
    have hmem_l' : (kStar, l') ∈ GoodKL := by
      have := (Finset.mem_filter.mp hl').2
      simpa [K] using this
    have h1 : circleDist (θ * (d1 : ℝ) * ((b kStar - b l : ℤ) : ℝ)) ≤ 2 * γ :=
      (Finset.mem_filter.mp hmem_l).2
    have h2 : circleDist (θ * (d1 : ℝ) * ((b kStar - b l' : ℤ) : ℝ)) ≤ 2 * γ :=
      (Finset.mem_filter.mp hmem_l').2
    have hEqArg : θ * (d1 : ℝ) * ((b l - b l' : ℤ) : ℝ) =
        (θ * (d1 : ℝ) * ((b kStar - b l' : ℤ) : ℝ)) -
        (θ * (d1 : ℝ) * ((b kStar - b l : ℤ) : ℝ)) := by
      push_cast
      ring
    have htri := circleDist_sub_le
      (θ * (d1 : ℝ) * ((b kStar - b l' : ℤ) : ℝ))
      (θ * (d1 : ℝ) * ((b kStar - b l : ℤ) : ℝ))
    rw [hEqArg]
    linarith
  let rK : ℕ := K.card
  have hK_196 : (196 : ℝ) ≤ (rK : ℝ) := by
    dsimp [rK]
    nlinarith [hK_ge, hmR]
  have hrK_nat : 196 ≤ rK := by exact_mod_cast hK_196
  have hrK1 : 1 ≤ rK := by omega
  have hrK1_cast : ((rK - 1 : ℕ) : ℝ) = (rK : ℝ) - 1 := by
    rw [Nat.cast_sub hrK1]
    norm_num
  have hrK_half : (m : ℝ) / 2 < ((rK - 1 : ℕ) : ℝ) := by
    dsimp [rK] at hK_ge hrK1_cast ⊢
    nlinarith [hK_ge, hmR, hrK1_cast]
  have hKimg_card : (K.image b).card = rK := by
    dsimp [rK]
    exact Finset.card_image_of_injective K hb_inj
  let v : Fin rK ↪o ℤ := (K.image b).orderEmbOfFin hKimg_card
  have hv_mem : ∀ t : Fin rK, v t ∈ K.image b := fun t =>
    Finset.orderEmbOfFin_mem (K.image b) hKimg_card t
  let dK : Fin (rK - 1) → ℤ := fun t =>
    v ⟨t.1 + 1, by have := t.2; omega⟩ - v ⟨t.1, by have := t.2; omega⟩
  have hdK_ne : (Finset.univ : Finset (Fin (rK - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨t0K, _, ht0K_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin (rK - 1))) dK hdK_ne
  let d2 : ℤ := dK t0K
  have hd2_min : ∀ t : Fin (rK - 1), d2 ≤ dK t := fun t =>
    ht0K_min t (Finset.mem_univ t)
  have hd2_pos : 1 ≤ d2 := by
    have hlt : (⟨t0K.1, by have := t0K.2; omega⟩ : Fin rK) <
        ⟨t0K.1 + 1, by have := t0K.2; omega⟩ := by
      change t0K.1 < t0K.1 + 1
      omega
    have hmono := v.strictMono hlt
    dsimp [d2, dK]
    omega
  have hteleK : (∑ t : Fin (rK - 1), dK t) =
      v ⟨rK - 1, by omega⟩ - v ⟨0, by omega⟩ := by
    dsimp [dK]
    exact sum_fin_sub_telescope (by omega : 1 ≤ rK) (fun t : Fin rK => v t)
  have hvlast_mem : v ⟨rK - 1, by omega⟩ ∈ K.image b := hv_mem _
  have hvzero_mem : v ⟨0, by omega⟩ ∈ K.image b := hv_mem _
  rcases Finset.mem_image.mp hvlast_mem with ⟨lLast, _, hlLast⟩
  rcases Finset.mem_image.mp hvzero_mem with ⟨lFirst, _, hlFirst⟩
  have hvlast_first_le : ((v ⟨rK - 1, by omega⟩ - v ⟨0, by omega⟩ : ℤ) : ℝ) ≤
      C3 * (m : ℝ) := by
    have hlast_le : (b lLast : ℝ) ≤ C3 * (m : ℝ) := (hb_range lLast).2
    have hfirst_ge : (0 : ℝ) ≤ (b lFirst : ℝ) := by exact_mod_cast (hb_range lFirst).1
    have hEq : ((v ⟨rK - 1, by omega⟩ - v ⟨0, by omega⟩ : ℤ) : ℝ) =
        (b lLast : ℝ) - (b lFirst : ℝ) := by
      rw [← hlLast, ← hlFirst]
      push_cast
      ring
    rw [hEq]
    linarith
  have hsumK_gap : ((rK - 1 : ℕ) : ℝ) * (d2 : ℝ) ≤ C3 * (m : ℝ) := by
    have hsum_le : (∑ t : Fin (rK - 1), (d2 : ℝ)) ≤
        ∑ t : Fin (rK - 1), (dK t : ℝ) :=
      Finset.sum_le_sum fun t _ => by exact_mod_cast hd2_min t
    have hconst : (∑ _t : Fin (rK - 1), (d2 : ℝ)) =
        ((rK - 1 : ℕ) : ℝ) * (d2 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hteleR : (∑ t : Fin (rK - 1), (dK t : ℝ)) =
        ((v ⟨rK - 1, by omega⟩ - v ⟨0, by omega⟩ : ℤ) : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hteleK
      simpa using this
    rw [hconst] at hsum_le
    rw [hteleR] at hsum_le
    exact le_trans hsum_le hvlast_first_le
  have hd2_le : (d2 : ℝ) ≤ 2 * C3 := by
    by_contra hle
    have hdgt : 2 * C3 < (d2 : ℝ) := lt_of_not_ge hle
    have hrK1pos : 0 < ((rK - 1 : ℕ) : ℝ) :=
      lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2) hrK_half
    have hstep1 : ((rK - 1 : ℕ) : ℝ) * (2 * C3) <
        ((rK - 1 : ℕ) : ℝ) * (d2 : ℝ) :=
      mul_lt_mul_of_pos_left hdgt hrK1pos
    have hstep2 : (m : ℝ) / 2 * (2 * C3) <
        ((rK - 1 : ℕ) : ℝ) * (2 * C3) :=
      mul_lt_mul_of_pos_right hrK_half (by nlinarith [hC3])
    have hC3meq : (m : ℝ) / 2 * (2 * C3) = C3 * (m : ℝ) := by ring
    linarith
  have hvhi_mem : v ⟨t0K.1 + 1, by have := t0K.2; omega⟩ ∈ K.image b := hv_mem _
  have hvlo_mem : v ⟨t0K.1, by have := t0K.2; omega⟩ ∈ K.image b := hv_mem _
  rcases Finset.mem_image.mp hvhi_mem with ⟨lHi, hlHiK, hlHi⟩
  rcases Finset.mem_image.mp hvlo_mem with ⟨lLo, hlLoK, hlLo⟩
  have hd2_eq : d2 = b lHi - b lLo := by
    dsimp [d2, dK]
    rw [← hlHi, ← hlLo]
  have hq0dist : circleDist (θ * ((d1 * d2 : ℤ) : ℝ)) ≤ 4 * γ := by
    have h := hKpair lHi hlHiK lLo hlLoK
    have hcast1 : ((b lHi - b lLo : ℤ) : ℝ) = (d2 : ℝ) := by
      rw [← hd2_eq]
    have hcast2 : θ * (d1 : ℝ) * (d2 : ℝ) =
        θ * ((d1 * d2 : ℤ) : ℝ) := by push_cast; ring
    rwa [hcast1, hcast2] at h
  let q0 : ℤ := d1 * d2
  have hq0_pos : 1 ≤ q0 := by
    have hd1p : (0 : ℤ) < d1 := by omega
    have hd2p : (0 : ℤ) < d2 := by omega
    have hprod : (0 : ℤ) < d1 * d2 := mul_pos hd1p hd2p
    dsimp [q0]
    omega
  have hq0_le : (q0 : ℝ) ≤ 4 * C3 ^ 2 := by
    have hd1_nonneg : 0 ≤ (d1 : ℝ) := by exact_mod_cast (show 0 ≤ d1 by omega)
    have hd2_nonneg : 0 ≤ (d2 : ℝ) := by exact_mod_cast (show 0 ≤ d2 by omega)
    have hb_nonneg : 0 ≤ 2 * C3 := by nlinarith [hC3]
    have hmul := mul_le_mul hd1_le hd2_le hd2_nonneg hb_nonneg
    have hq0cast : (q0 : ℝ) = (d1 : ℝ) * (d2 : ℝ) := by
      dsimp [q0]
      push_cast
      ring
    rw [hq0cast]
    calc (d1 : ℝ) * (d2 : ℝ) ≤ (2 * C3) * (2 * C3) := hmul
      _ = 4 * C3 ^ 2 := by ring
  let A0 : ℤ := round (θ * (q0 : ℝ))
  have happrox : |θ - (A0 : ℝ) / (q0 : ℝ)| ≤ 4 * γ := by
    have hq0dist' : circleDist (θ * (q0 : ℝ)) ≤ 4 * γ := by
      dsimp [q0]
      exact hq0dist
    have hbase : |θ * (q0 : ℝ) - (A0 : ℝ)| ≤ 4 * γ := by
      simpa [circleDist, A0] using hq0dist'
    have hq0posZ : 0 < q0 := by omega
    have hq0posR : 0 < (q0 : ℝ) := by exact_mod_cast hq0posZ
    have hq0_ge1 : (1 : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast hq0_pos
    have heq : θ - (A0 : ℝ) / (q0 : ℝ) =
        (θ * (q0 : ℝ) - (A0 : ℝ)) / (q0 : ℝ) := by
      field_simp [ne_of_gt hq0posR]
    rw [heq, abs_div, abs_of_pos hq0posR]
    have hdiv_le : |θ * (q0 : ℝ) - (A0 : ℝ)| / (q0 : ℝ) ≤
        |θ * (q0 : ℝ) - (A0 : ℝ)| := by
      rw [div_le_iff₀ hq0posR]
      have hnum_nonneg : 0 ≤ |θ * (q0 : ℝ) - (A0 : ℝ)| := abs_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hq0_ge1 hnum_nonneg
      nlinarith [hmul]
    linarith
  refine ⟨d1, K, d2, q0, A0, hd1_pos, hd1_le, hK_ge, hKpair, hd2_pos, hd2_le,
    rfl, hq0_pos, hq0_le, rfl, happrox⟩

private lemma stepM3 {m : ℕ} (hm : 200 ≤ m) (C3 γ : ℝ)
    (hmC3 : 30 * C3 ^ 2 ≤ (m : ℝ)) (hC3 : 1 ≤ C3) (hγpos : 0 < γ)
    (hγsmall : γ < 1 / (2560 * C3 ^ 4))
    (b : Fin m → ℤ) (hb_inj : Function.Injective b)
    (hb_range : ∀ k, 0 ≤ b k ∧ (b k : ℝ) ≤ C3 * (m : ℝ))
    (K : Finset (Fin m)) (hK : (98 / 100 : ℝ) * (m : ℝ) ≤ (K.card : ℝ))
    (d1 : ℤ) (hd1_pos : 1 ≤ d1) (hd1_le : (d1 : ℝ) ≤ 2 * C3)
    (a' : ℤ) (q : ℕ) (hq_pos : 0 < q) (hq_le : (q : ℝ) ≤ 4 * C3 ^ 2)
    (_hcop : Nat.Coprime a'.natAbs q)
    (θ β : ℝ) (hθ : θ = (a' : ℝ) / (q : ℝ) + β)
    (hβ4 : |β| ≤ 4 * γ)
    (hKpair : ∀ l ∈ K, ∀ l' ∈ K,
      circleDist (θ * (d1 : ℝ) * ((b l - b l' : ℤ) : ℝ)) ≤ 4 * γ) :
    |β| ≤ 24 * C3 ^ 2 * γ / (m : ℝ) := by
  classical
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hC3pos : 0 < C3 := lt_of_lt_of_le zero_lt_one hC3
  have hC3sq_pos : 0 < C3 ^ 2 := pow_pos hC3pos 2
  have hd1_posR : 0 < (d1 : ℝ) := by exact_mod_cast (show 0 < d1 by omega)
  have hqposR : 0 < (q : ℝ) := by exact_mod_cast hq_pos
  obtain ⟨tStar, htStar⟩ := exists_residue_class_card_ge q hq_pos K b
  let Kq : Finset (Fin m) := K.filter fun l => remFin q hq_pos (b l) = tStar
  have hKq_card : (K.card : ℝ) / (q : ℝ) ≤ (Kq.card : ℝ) := htStar
  have hKq_gt : (m : ℝ) / (5 * C3 ^ 2) < (Kq.card : ℝ) := by
    have hstep1 : ((98 / 100 : ℝ) * (m : ℝ)) / (4 * C3 ^ 2) ≤
        (K.card : ℝ) / (4 * C3 ^ 2) :=
      div_le_div_of_nonneg_right hK (by positivity)
    have hstep2 : (K.card : ℝ) / (4 * C3 ^ 2) ≤ (K.card : ℝ) / (q : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hqposR hq_le
    have hstep3 : ((98 / 100 : ℝ) * (m : ℝ)) / (4 * C3 ^ 2) ≤ (Kq.card : ℝ) :=
      le_trans (le_trans hstep1 hstep2) hKq_card
    have hrewA : ((98 / 100 : ℝ) * (m : ℝ)) / (4 * C3 ^ 2) =
        (49 / 200 : ℝ) * ((m : ℝ) / C3 ^ 2) := by
      field_simp [ne_of_gt hC3sq_pos]
      ring
    have hrewB : (m : ℝ) / (5 * C3 ^ 2) =
        (1 / 5 : ℝ) * ((m : ℝ) / C3 ^ 2) := by
      field_simp [ne_of_gt hC3sq_pos]
    have hmdiv_pos : 0 < (m : ℝ) / C3 ^ 2 := div_pos hm_pos hC3sq_pos
    have hcoef : (1 / 5 : ℝ) < 49 / 200 := by norm_num
    have hprod : (1 / 5 : ℝ) * ((m : ℝ) / C3 ^ 2) <
        (49 / 200 : ℝ) * ((m : ℝ) / C3 ^ 2) :=
      mul_lt_mul_of_pos_right hcoef hmdiv_pos
    rw [hrewB]
    rw [hrewA] at hstep3
    linarith
  have hKq_nonempty : Kq.Nonempty := by
    have hm5pos : 0 < (m : ℝ) / (5 * C3 ^ 2) :=
      div_pos hm_pos (mul_pos (by norm_num) hC3sq_pos)
    have hcardposR : 0 < (Kq.card : ℝ) := lt_trans hm5pos hKq_gt
    have hcardpos : 0 < Kq.card := by
      by_contra h
      have h0 : Kq.card = 0 := Nat.eq_zero_of_not_pos h
      rw [h0] at hcardposR
      simp at hcardposR
    exact Finset.card_pos.mp hcardpos
  have hKq_sub : Kq ⊆ K := fun l hl => (Finset.mem_filter.mp hl).1
  by_cases hbig : 1 / (8 * (d1 : ℝ) * C3 * (m : ℝ)) < |β|
  · exfalso
    have hden_pos : 0 < 8 * (d1 : ℝ) * C3 * (m : ℝ) := by positivity
    have hβpos : 0 < |β| := lt_trans (div_pos zero_lt_one hden_pos) hbig
    let x : ℝ := 1 / (8 * |β| * (d1 : ℝ))
    let H : ℕ := Nat.floor x
    have hdenx_pos : 0 < 8 * |β| * (d1 : ℝ) := by positivity
    have hxpos : 0 < x := div_pos zero_lt_one hdenx_pos
    have hH_le_x : (H : ℝ) ≤ x := Nat.floor_le (le_of_lt hxpos)
    have hx_lt_H1 : x < (H : ℝ) + 1 := Nat.lt_floor_add_one x
    have hbig_mult : 1 < |β| * (8 * (d1 : ℝ) * C3 * (m : ℝ)) :=
      (div_lt_iff₀ hden_pos).mp hbig
    have hx_lt_R : x < C3 * (m : ℝ) := by
      rw [show x = 1 / (8 * |β| * (d1 : ℝ)) from rfl, div_lt_iff₀ hdenx_pos]
      nlinarith [hbig_mult]
    have hH_lt_R : (H : ℝ) < C3 * (m : ℝ) := by linarith
    have hden_le : 8 * |β| * (d1 : ℝ) ≤ 64 * C3 * γ := by
      have hprod_le : |β| * (d1 : ℝ) ≤ (4 * γ) * (2 * C3) :=
        mul_le_mul hβ4 hd1_le hd1_posR.le (by nlinarith [hγpos, hC3pos])
      nlinarith [hprod_le]
    have hx_ge_inv : 1 / (64 * C3 * γ) ≤ x := by
      exact one_div_le_one_div_of_le hdenx_pos hden_le
    have h64gamma_lt : 64 * C3 * γ < 1 / (40 * C3 ^ 3) := by
      have hmul := mul_lt_mul_of_pos_left hγsmall
        (by positivity : 0 < 64 * C3)
      calc 64 * C3 * γ < 64 * C3 * (1 / (2560 * C3 ^ 4)) := hmul
        _ = 1 / (40 * C3 ^ 3) := by
              field_simp [ne_of_gt hC3pos]
              ring
    have hden2_pos : 0 < 64 * C3 * γ := by positivity
    have h40_lt_inv : 40 * C3 ^ 3 < 1 / (64 * C3 * γ) := by
      rw [lt_div_iff₀ hden2_pos]
      have hpos40 : 0 < 40 * C3 ^ 3 := by positivity
      have h := mul_lt_mul_of_pos_right h64gamma_lt hpos40
      have hright : (1 / (40 * C3 ^ 3)) * (40 * C3 ^ 3) = 1 := by
        field_simp [ne_of_gt hC3pos]
      rw [hright] at h
      nlinarith [h]
    have h40_lt_x : 40 * C3 ^ 3 < x := lt_of_lt_of_le h40_lt_inv hx_ge_inv
    have hC3pow_ge1 : 1 ≤ C3 ^ 3 := one_le_pow₀ hC3
    have hx_gt2 : 2 < x := by nlinarith [h40_lt_x, hC3pow_ge1]
    have hH_gt_half : x / 2 < (H : ℝ) := by linarith
    have hH_gt_20 : 20 * C3 ^ 3 < (H : ℝ) := by linarith
    have hHposR : 0 < (H : ℝ) := by
      have h20pos : 0 < 20 * C3 ^ 3 := by positivity
      linarith
    have hHpos : 0 < H := by
      by_contra h
      have h0 : H = 0 := Nat.eq_zero_of_not_pos h
      rw [h0] at hHposR
      simp at hHposR
    let box : Fin m → ℤ := fun l => b l / (H : ℤ)
    let boxes : Finset ℤ := Kq.image box
    have hR1 : 1 ≤ C3 * (m : ℝ) := by nlinarith [hC3, hm_pos]
    have hH2R : (H : ℝ) ≤ 2 * (C3 * (m : ℝ)) := by linarith
    have hboxes_le : (boxes.card : ℝ) ≤
        2 * (C3 * (m : ℝ)) / (H : ℝ) := by
      exact int_ediv_boxes_le Kq b hHpos hR1 hH2R (int_range_real hb_range Kq)
    have hboxes_nonempty : boxes.Nonempty := hKq_nonempty.image box
    have hboxes_pos : 0 < boxes.card := Finset.card_pos.mpr hboxes_nonempty
    have hboxes_posR : 0 < (boxes.card : ℝ) := by exact_mod_cast hboxes_pos
    obtain ⟨tBox, _, htBox_gt⟩ := exists_fiber_card_ge_div Kq box boxes
      (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩) hboxes_nonempty
    let fiber : Finset (Fin m) := Kq.filter fun l => box l = tBox
    have hfiber_gt : (H : ℝ) / (10 * C3 ^ 3) < (fiber.card : ℝ) := by
      have hBndpos : 0 < 2 * (C3 * (m : ℝ)) / (H : ℝ) := by
        apply div_pos
        · positivity
        · exact hHposR
      have hstep1 : ((m : ℝ) / (5 * C3 ^ 2)) /
            (2 * (C3 * (m : ℝ)) / (H : ℝ)) <
          (Kq.card : ℝ) / (boxes.card : ℝ) :=
        div_lt_div₀ hKq_gt hboxes_le (Nat.cast_nonneg _) hboxes_posR
      have heqA : ((m : ℝ) / (5 * C3 ^ 2)) /
            (2 * (C3 * (m : ℝ)) / (H : ℝ)) = (H : ℝ) / (10 * C3 ^ 3) := by
        field_simp [ne_of_gt hHposR, ne_of_gt hC3pos, ne_of_gt hm_pos]
        ring
      rw [heqA] at hstep1
      linarith
    have hfiber_posR : 0 < (fiber.card : ℝ) := by
      have hHdiv_pos : 0 < (H : ℝ) / (10 * C3 ^ 3) :=
        div_pos hHposR (mul_pos (by norm_num) (pow_pos hC3pos 3))
      linarith
    have hfiber_pos : 0 < fiber.card := by
      by_contra h
      have h0 : fiber.card = 0 := Nat.eq_zero_of_not_pos h
      rw [h0] at hfiber_posR
      simp at hfiber_posR
    have hfiber_nonempty : fiber.Nonempty := Finset.card_pos.mp hfiber_pos
    let bimg : Finset ℤ := fiber.image b
    have hbimg_card : bimg.card = fiber.card :=
      Finset.card_image_of_injective fiber hb_inj
    have hbimg_nonempty : bimg.Nonempty := hfiber_nonempty.image b
    let bmax : ℤ := bimg.max' hbimg_nonempty
    let bmin : ℤ := bimg.min' hbimg_nonempty
    have hbmax_mem : bmax ∈ bimg := Finset.max'_mem bimg hbimg_nonempty
    have hbmin_mem : bmin ∈ bimg := Finset.min'_mem bimg hbimg_nonempty
    rcases Finset.mem_image.mp hbmax_mem with ⟨lmax, hlmax_fib, hlmax_eq⟩
    rcases Finset.mem_image.mp hbmin_mem with ⟨lmin, hlmin_fib, hlmin_eq⟩
    have hlmax_Kq : lmax ∈ Kq := (Finset.mem_filter.mp hlmax_fib).1
    have hlmin_Kq : lmin ∈ Kq := (Finset.mem_filter.mp hlmin_fib).1
    have hlmax_K : lmax ∈ K := hKq_sub hlmax_Kq
    have hlmin_K : lmin ∈ K := hKq_sub hlmin_Kq
    have hbox_lmax : box lmax = tBox := (Finset.mem_filter.mp hlmax_fib).2
    have hbox_lmin : box lmin = tBox := (Finset.mem_filter.mp hlmin_fib).2
    have hboxeq : b lmax / (H : ℤ) = b lmin / (H : ℤ) := by
      have h1 : box lmax = box lmin := hbox_lmax.trans hbox_lmin.symm
      simpa [box] using h1
    have hdiff_lt_H : |b lmax - b lmin| < (H : ℤ) :=
      int_ediv_eq_imp_abs_sub_lt hHpos hboxeq
    have hrange_int : ((fiber.card : ℤ) - 1) ≤ bmax - bmin := by
      have hmin_le_max : bmin ≤ bmax :=
        (Finset.isLeast_min' bimg hbimg_nonempty).2
          (Finset.max'_mem bimg hbimg_nonempty)
      have hsub : bimg ⊆ Finset.Icc bmin bmax := by
        intro x hx
        rw [Finset.mem_Icc]
        exact ⟨(Finset.isLeast_min' bimg hbimg_nonempty).2 hx,
          (Finset.isGreatest_max' bimg hbimg_nonempty).2 hx⟩
      have hcard_le : bimg.card ≤ (Finset.Icc bmin bmax).card :=
        Finset.card_le_card hsub
      have hIcc : ((Finset.Icc bmin bmax).card : ℤ) = bmax + 1 - bmin :=
        Int.card_Icc_of_le bmin bmax (by omega)
      have hcast : (bimg.card : ℤ) ≤ ((Finset.Icc bmin bmax).card : ℤ) := by
        exact_mod_cast hcard_le
      rw [hIcc] at hcast
      rw [hbimg_card] at hcast
      omega
    have hrange_real : ((fiber.card : ℝ) - 1) ≤ (bmax : ℝ) - (bmin : ℝ) := by
      have h1 : (((fiber.card : ℤ) - 1 : ℤ) : ℝ) ≤
          ((bmax - bmin : ℤ) : ℝ) := by exact_mod_cast hrange_int
      push_cast at h1
      linarith
    have hdiff_lower : (H : ℝ) / (20 * C3 ^ 3) < (bmax : ℝ) - (bmin : ℝ) := by
      have hstep : (H : ℝ) / (10 * C3 ^ 3) - 1 < (bmax : ℝ) - (bmin : ℝ) := by
        linarith
      have hC3pow_pos : 0 < C3 ^ 3 := pow_pos hC3pos 3
      have hden10 : 0 < 10 * C3 ^ 3 := by positivity
      have hden20 : 0 < 20 * C3 ^ 3 := by positivity
      have hcomp : (H : ℝ) / (20 * C3 ^ 3) < (H : ℝ) / (10 * C3 ^ 3) - 1 := by
        have hEq : (H : ℝ) / (10 * C3 ^ 3) - 1 =
            ((H : ℝ) - 10 * C3 ^ 3) / (10 * C3 ^ 3) := by
          field_simp [ne_of_gt hden10]
        rw [hEq]
        field_simp [ne_of_gt hden20, ne_of_gt hden10]
        nlinarith [hH_gt_20]
      linarith
    have hdiff_pos : 0 < (bmax : ℝ) - (bmin : ℝ) := by
      have hpos : 0 < (H : ℝ) / (20 * C3 ^ 3) :=
        div_pos hHposR (mul_pos (by norm_num) (pow_pos hC3pos 3))
      linarith
    have hdiff_lt_H_real : (bmax : ℝ) - (bmin : ℝ) < (H : ℝ) := by
      have hmin_le_max : bmin ≤ bmax :=
        (Finset.isLeast_min' bimg hbimg_nonempty).2
          (Finset.max'_mem bimg hbimg_nonempty)
      have hdiff_int_lt : bmax - bmin < (H : ℤ) := by
        have h1 : |bmax - bmin| < (H : ℤ) := by
          have hEq : bmax - bmin = b lmax - b lmin := by
            rw [← hlmax_eq, ← hlmin_eq]
          rwa [hEq]
        have h2 : |bmax - bmin| = bmax - bmin :=
          abs_of_nonneg (by omega)
        rwa [h2] at h1
      have h1 : ((bmax - bmin : ℤ) : ℝ) < (H : ℝ) := by exact_mod_cast hdiff_int_lt
      push_cast at h1
      exact h1
    have hdiff_lt_x : (bmax : ℝ) - (bmin : ℝ) < x :=
      lt_of_lt_of_le hdiff_lt_H_real hH_le_x
    have hβd1_pos : 0 < |β| * (d1 : ℝ) := mul_pos hβpos hd1_posR
    have hno_wrap_lt : |β| * (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ)) < 1 / 8 := by
      have h := mul_lt_mul_of_pos_left hdiff_lt_x hβd1_pos
      have hxval : |β| * (d1 : ℝ) * x = 1 / 8 := by
        dsimp [x]
        have hdenx_ne : 8 * |β| * (d1 : ℝ) ≠ 0 := ne_of_gt hdenx_pos
        field_simp [hdenx_ne]
      rwa [hxval] at h
    have hβ_arg_eq : β * (d1 : ℝ) * ((b lmax - b lmin : ℤ) : ℝ) =
        β * (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ)) := by
      rw [hlmax_eq, hlmin_eq]
      push_cast
      ring
    have habs_rel : |β * (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ))| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hd1_posR, abs_of_pos hdiff_pos]
      linarith
    have hcd_eq : circleDist (β * (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ))) =
        |β| * (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ)) := by
      rw [circleDist_eq_abs_of_le_half habs_rel]
      rw [abs_mul, abs_mul, abs_of_pos hd1_posR, abs_of_pos hdiff_pos]
    have hrem_max : remFin q hq_pos (b lmax) = tStar :=
      (Finset.mem_filter.mp hlmax_Kq).2
    have hrem_min : remFin q hq_pos (b lmin) = tStar :=
      (Finset.mem_filter.mp hlmin_Kq).2
    have hrem_eq : remFin q hq_pos (b lmax) = remFin q hq_pos (b lmin) :=
      hrem_max.trans hrem_min.symm
    have hdiv_z : (q : ℤ) ∣ (b lmax - b lmin) :=
      dvd_of_remFin_eq hq_pos hrem_eq
    have hcirc_beta : circleDist (θ * (d1 : ℝ) * ((b lmax - b lmin : ℤ) : ℝ)) =
        circleDist (β * (d1 : ℝ) * ((b lmax - b lmin : ℤ) : ℝ)) := by
      have h1 : θ * (d1 : ℝ) * ((b lmax - b lmin : ℤ) : ℝ) =
          θ * ((b lmax - b lmin : ℤ) : ℝ) * (d1 : ℝ) := by ring
      have h2 : β * (d1 : ℝ) * ((b lmax - b lmin : ℤ) : ℝ) =
          β * ((b lmax - b lmin : ℤ) : ℝ) * (d1 : ℝ) := by ring
      rw [h1, h2]
      exact circleDist_rat_mul_eq hq_pos hθ hdiv_z
    have hpair_bound : circleDist (θ * (d1 : ℝ) * ((b lmax - b lmin : ℤ) : ℝ)) ≤
        4 * γ := hKpair lmax hlmax_K lmin hlmin_K
    have hβbound : |β| * (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ)) ≤ 4 * γ := by
      rw [hcirc_beta, hβ_arg_eq, hcd_eq] at hpair_bound
      exact hpair_bound
    have hprod_lower : |β| * (d1 : ℝ) * ((H : ℝ) / (20 * C3 ^ 3)) <
        |β| * (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ)) :=
      mul_lt_mul_of_pos_left hdiff_lower hβd1_pos
    have hH_gt_xhalf : x / 2 < (H : ℝ) := by linarith
    have hH_gt_inv : 1 / (16 * |β| * (d1 : ℝ)) < (H : ℝ) := by
      have hEq : x / 2 = 1 / (16 * |β| * (d1 : ℝ)) := by
        dsimp [x]
        have hdenx_ne : 8 * |β| * (d1 : ℝ) ≠ 0 := ne_of_gt hdenx_pos
        field_simp [hdenx_ne]
        ring
      rwa [hEq] at hH_gt_xhalf
    have hβd1H_gt : 1 / 16 < |β| * (d1 : ℝ) * (H : ℝ) := by
      have h := mul_lt_mul_of_pos_left hH_gt_inv hβd1_pos
      have hleft : |β| * (d1 : ℝ) *
          (1 / (16 * |β| * (d1 : ℝ))) = 1 / 16 := by
        have hne : |β| * (d1 : ℝ) ≠ 0 := ne_of_gt hβd1_pos
        field_simp [hne]
      rwa [hleft] at h
    have hprod_gt : 1 / (320 * C3 ^ 3) <
        |β| * (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ)) := by
      have h1 : |β| * (d1 : ℝ) * ((H : ℝ) / (20 * C3 ^ 3)) =
          (|β| * (d1 : ℝ) * (H : ℝ)) / (20 * C3 ^ 3) := by ring
      have h2 : 1 / (320 * C3 ^ 3) <
          (|β| * (d1 : ℝ) * (H : ℝ)) / (20 * C3 ^ 3) := by
        have hdenpos : 0 < 20 * C3 ^ 3 := by positivity
        rw [lt_div_iff₀ hdenpos]
        have h16 : (1 / (320 * C3 ^ 3)) * (20 * C3 ^ 3) = 1 / 16 := by
          have hC3p_ne : C3 ^ 3 ≠ 0 := ne_of_gt (pow_pos hC3pos 3)
          calc (1 / (320 * C3 ^ 3)) * (20 * C3 ^ 3)
              = (20 / 320 : ℝ) * (C3 ^ 3 / C3 ^ 3) := by ring
            _ = 1 / 16 := by rw [div_self hC3p_ne]; norm_num
        rw [h16]
        exact hβd1H_gt
      rw [h1] at hprod_lower
      linarith
    have h4γ_lt : 4 * γ < 1 / (320 * C3 ^ 3) := by
      have hC3_34 : C3 ^ 3 ≤ C3 ^ 4 := pow_le_pow_right₀ hC3 (by norm_num)
      have hle : 1 / (2560 * C3 ^ 4) ≤ 1 / (1280 * C3 ^ 3) := by
        apply one_div_le_one_div_of_le
        · have hdenpos : 0 < 1280 * C3 ^ 3 :=
            mul_pos (by norm_num) (pow_pos hC3pos 3)
          exact hdenpos
        · nlinarith [hC3_34, hC3pos]
      have hlt : γ < 1 / (1280 * C3 ^ 3) := lt_of_lt_of_le hγsmall hle
      have hmul := mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 4)
      calc 4 * γ < 4 * (1 / (1280 * C3 ^ 3)) := hmul
        _ = 1 / (320 * C3 ^ 3) := by
              field_simp [ne_of_gt hC3pos]
              ring
    linarith
  · have hsmall : |β| ≤ 1 / (8 * (d1 : ℝ) * C3 * (m : ℝ)) := le_of_not_gt hbig
    let bimg : Finset ℤ := Kq.image b
    have hbimg_nonempty : bimg.Nonempty := hKq_nonempty.image b
    let bmax : ℤ := bimg.max' hbimg_nonempty
    let bmin : ℤ := bimg.min' hbimg_nonempty
    have hbmax_mem : bmax ∈ bimg := Finset.max'_mem bimg hbimg_nonempty
    have hbmin_mem : bmin ∈ bimg := Finset.min'_mem bimg hbimg_nonempty
    rcases Finset.mem_image.mp hbmax_mem with ⟨lmax, hlmax_Kq, hlmax_eq⟩
    rcases Finset.mem_image.mp hbmin_mem with ⟨lmin, hlmin_Kq, hlmin_eq⟩
    have hlmax_K : lmax ∈ K := hKq_sub hlmax_Kq
    have hlmin_K : lmin ∈ K := hKq_sub hlmin_Kq
    have hbimg_card : bimg.card = Kq.card :=
      Finset.card_image_of_injective Kq hb_inj
    have hrange_int : ((Kq.card : ℤ) - 1) ≤ bmax - bmin := by
      have h := finset_int_range_ge_card hbimg_nonempty
      rw [hbimg_card] at h
      exact h
    have hrange_real : ((Kq.card : ℝ) - 1) ≤ (bmax : ℝ) - (bmin : ℝ) := by
      have h1 : (((Kq.card : ℤ) - 1 : ℤ) : ℝ) ≤ ((bmax - bmin : ℤ) : ℝ) := by
        exact_mod_cast hrange_int
      push_cast at h1
      linarith
    have hcomp : (m : ℝ) / (6 * C3 ^ 2) ≤ (m : ℝ) / (5 * C3 ^ 2) - 1 := by
      have hEq : (m : ℝ) / (5 * C3 ^ 2) - 1 - (m : ℝ) / (6 * C3 ^ 2) =
          (m : ℝ) / (30 * C3 ^ 2) - 1 := by
        field_simp [ne_of_gt hC3sq_pos]
        ring
      have hden30 : 0 < 30 * C3 ^ 2 := mul_pos (by norm_num) hC3sq_pos
      have hm30 : 1 ≤ (m : ℝ) / (30 * C3 ^ 2) := (one_le_div hden30).mpr hmC3
      linarith
    have hdiff_ge : (m : ℝ) / (6 * C3 ^ 2) ≤ (bmax : ℝ) - (bmin : ℝ) := by
      linarith
    have hdiff_le : (bmax : ℝ) - (bmin : ℝ) ≤ C3 * (m : ℝ) := by
      have h1 : ((bmax - bmin : ℤ) : ℝ) ≤ C3 * (m : ℝ) := by
        have hEq : bmax - bmin = b lmax - b lmin := by
          rw [← hlmax_eq, ← hlmin_eq]
        rw [hEq]
        have h := int_diff_abs_le hb_range lmax lmin
        exact le_trans (le_abs_self _) h
      push_cast at h1
      exact h1
    have hdiff_pos : 0 < (bmax : ℝ) - (bmin : ℝ) :=
      lt_of_lt_of_le (div_pos hm_pos (mul_pos (by norm_num) hC3sq_pos)) hdiff_ge
    have hnonneg : 0 ≤ (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ)) :=
      mul_nonneg hd1_posR.le (le_of_lt hdiff_pos)
    have hmul := mul_le_mul_of_nonneg_right hsmall hnonneg
    have hrhs : (1 / (8 * (d1 : ℝ) * C3 * (m : ℝ))) *
        ((d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ))) ≤ 1 / 8 := by
      have hden_pos : 0 < 8 * C3 * (m : ℝ) :=
        mul_pos (mul_pos (by norm_num) hC3pos) hm_pos
      calc (1 / (8 * (d1 : ℝ) * C3 * (m : ℝ))) *
            ((d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ)))
          = ((bmax : ℝ) - (bmin : ℝ)) / (8 * C3 * (m : ℝ)) := by
              field_simp [ne_of_gt hd1_posR, ne_of_gt hC3pos, ne_of_gt hm_pos]
        _ ≤ (C3 * (m : ℝ)) / (8 * C3 * (m : ℝ)) :=
              div_le_div_of_nonneg_right hdiff_le hden_pos.le
        _ = 1 / 8 := by
              field_simp [ne_of_gt hC3pos, ne_of_gt hm_pos]
    have hno_wrap_le : |β| * (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ)) ≤ 1 / 8 := by
      have h1 : |β| * (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ)) =
          |β| * ((d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ))) := by ring
      rw [h1]
      exact le_trans hmul hrhs
    have hβ_arg_eq : β * (d1 : ℝ) * ((b lmax - b lmin : ℤ) : ℝ) =
        β * (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ)) := by
      rw [hlmax_eq, hlmin_eq]
      push_cast
      ring
    have habs_rel : |β * (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ))| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hd1_posR, abs_of_pos hdiff_pos]
      linarith
    have hcd_eq : circleDist (β * (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ))) =
        |β| * (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ)) := by
      rw [circleDist_eq_abs_of_le_half habs_rel]
      rw [abs_mul, abs_mul, abs_of_pos hd1_posR, abs_of_pos hdiff_pos]
    have hrem_max : remFin q hq_pos (b lmax) = tStar :=
      (Finset.mem_filter.mp hlmax_Kq).2
    have hrem_min : remFin q hq_pos (b lmin) = tStar :=
      (Finset.mem_filter.mp hlmin_Kq).2
    have hrem_eq : remFin q hq_pos (b lmax) = remFin q hq_pos (b lmin) :=
      hrem_max.trans hrem_min.symm
    have hdiv_z : (q : ℤ) ∣ (b lmax - b lmin) :=
      dvd_of_remFin_eq hq_pos hrem_eq
    have hcirc_beta : circleDist (θ * (d1 : ℝ) * ((b lmax - b lmin : ℤ) : ℝ)) =
        circleDist (β * (d1 : ℝ) * ((b lmax - b lmin : ℤ) : ℝ)) := by
      have h1 : θ * (d1 : ℝ) * ((b lmax - b lmin : ℤ) : ℝ) =
          θ * ((b lmax - b lmin : ℤ) : ℝ) * (d1 : ℝ) := by ring
      have h2 : β * (d1 : ℝ) * ((b lmax - b lmin : ℤ) : ℝ) =
          β * ((b lmax - b lmin : ℤ) : ℝ) * (d1 : ℝ) := by ring
      rw [h1, h2]
      exact circleDist_rat_mul_eq hq_pos hθ hdiv_z
    have hpair_bound : circleDist (θ * (d1 : ℝ) * ((b lmax - b lmin : ℤ) : ℝ)) ≤
        4 * γ := hKpair lmax hlmax_K lmin hlmin_K
    have hβbound : |β| * (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ)) ≤ 4 * γ := by
      rw [hcirc_beta, hβ_arg_eq, hcd_eq] at hpair_bound
      exact hpair_bound
    have hd1_ge1 : (1 : ℝ) ≤ (d1 : ℝ) := by exact_mod_cast hd1_pos
    have hdiff_nonneg : 0 ≤ (bmax : ℝ) - (bmin : ℝ) := le_of_lt hdiff_pos
    have hdiff_le_d1 : (bmax : ℝ) - (bmin : ℝ) ≤
        (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ)) := by
      have h := mul_le_mul_of_nonneg_right hd1_ge1 hdiff_nonneg
      simpa using h
    have hmon : (m : ℝ) / (6 * C3 ^ 2) ≤
        (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ)) :=
      le_trans hdiff_ge hdiff_le_d1
    have h2 : |β| * ((m : ℝ) / (6 * C3 ^ 2)) ≤ 4 * γ := by
      have hmul2 := mul_le_mul_of_nonneg_left hmon (abs_nonneg β)
      have hleft : |β| * ((d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ))) =
          |β| * (d1 : ℝ) * ((bmax : ℝ) - (bmin : ℝ)) := by ring
      rw [hleft] at hmul2
      exact le_trans hmul2 hβbound
    have hposm : 0 < (m : ℝ) / (6 * C3 ^ 2) :=
      div_pos hm_pos (mul_pos (by norm_num) hC3sq_pos)
    have htarget : 24 * C3 ^ 2 * γ / (m : ℝ) =
        (4 * γ) / ((m : ℝ) / (6 * C3 ^ 2)) := by
      field_simp [ne_of_gt hm_pos, ne_of_gt hC3sq_pos]
      ring
    rw [htarget]
    exact (le_div_iff₀ hposm).mpr h2

private lemma stepM4a {m : ℕ} (hm : 200 ≤ m)
    (C3 K : ℝ) (hC3 : 1 ≤ C3)
    (η1 : ℝ) (hη1_pos : 0 < η1)
    (a b : Fin m → ℤ)
    (ha_range : ∀ i, 0 ≤ a i ∧ (a i : ℝ) ≤ C3 * (m : ℝ))
    (hb_range : ∀ k, 0 ≤ b k ∧ (b k : ℝ) ≤ C3 * (m : ℝ))
    (ha_nonc : ∀ (p : ℕ), Nat.Prime p → ∀ r : ℤ,
      ((Finset.univ.filter fun i => a i % (p : ℤ) = r).card : ℝ) ≤
        (1 - η1) * (m : ℝ))
    (hb_nonc : ∀ (p : ℕ), Nat.Prime p → ∀ r : ℤ,
      ((Finset.univ.filter fun k => b k % (p : ℤ) = r).card : ℝ) ≤
        (1 - η1) * (m : ℝ))
    (a' : ℤ) (q : ℕ) (hq_pos : 0 < q) (hq_le : (q : ℝ) ≤ 4 * C3 ^ 2)
    (hcop : Nat.Coprime a'.natAbs q)
    (θ β : ℝ) (hθ : θ = (a' : ℝ) / (q : ℝ) + β)
    (hβ : |β| ≤ 1 / (10 * (q : ℝ) * C3 ^ 2 * (m : ℝ) ^ 2))
    (hθ_low : 1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2) ≤ |θ|)
    (hθ_high : |θ| ≤ 1 / 2)
    (hPhi : roosPhi a b θ ≤ K * Real.log (m : ℝ))
    (hlinear : K * Real.log (m : ℝ) <
      (81 * η1 ^ 2 / (1600 * C3 ^ 4)) * (m : ℝ)) :
    False := by
  classical
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hC3pos : 0 < C3 := lt_of_lt_of_le zero_lt_one hC3
  have hC3sq_pos : 0 < C3 ^ 2 := pow_pos hC3pos 2
  have hm2_pos : 0 < (m : ℝ) ^ 2 := pow_pos hm_pos 2
  have hqposR : 0 < (q : ℝ) := by exact_mod_cast hq_pos
  by_cases hq1 : q = 1
  · have hθq : θ = (a' : ℝ) + β := by
      simpa [hq1] using hθ
    have hden_ge : (400000 : ℝ) ≤
        10 * (q : ℝ) * C3 ^ 2 * (m : ℝ) ^ 2 := by
      have hC3sq_ge1 : (1 : ℝ) ≤ C3 ^ 2 := one_le_pow₀ hC3
      have hmR : (200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm2_ge : (40000 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hmul := mul_le_mul hmR hmR (by norm_num : (0 : ℝ) ≤ 200) (by linarith)
        nlinarith [hmul]
      rw [hq1]
      norm_num
      have hprod := mul_le_mul hC3sq_ge1 hm2_ge (by norm_num) (by linarith)
      nlinarith [hprod]
    have hden_pos : 0 < 10 * (q : ℝ) * C3 ^ 2 * (m : ℝ) ^ 2 := by
      apply mul_pos
      · apply mul_pos
        · apply mul_pos
          · norm_num
          · exact hqposR
        · exact hC3sq_pos
      · exact hm2_pos
    have hβ_le_quarter : |β| ≤ 1 / 4 := by
      have hrec : 1 / (10 * (q : ℝ) * C3 ^ 2 * (m : ℝ) ^ 2) ≤ 1 / 4 := by
        apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
        linarith
      exact le_trans hβ hrec
    have ha'_abs : |(a' : ℝ)| < 1 := by
      have hsub : θ - β = (a' : ℝ) := by rw [hθq]; ring
      have htri : |θ - β| ≤ |θ| + |β| := by
        calc |θ - β| = |θ + (-β)| := by rw [sub_eq_add_neg]
          _ ≤ |θ| + |-β| := abs_add_le _ _
          _ = |θ| + |β| := by rw [abs_neg]
      rw [hsub] at htri
      linarith
    have ha'0 : a' = 0 := by
      have hcast : ((|a'| : ℤ) : ℝ) < (1 : ℝ) := by
        simpa using ha'_abs
      have hInt : |a'| < 1 := by exact_mod_cast hcast
      exact Int.abs_lt_one_iff.mp hInt
    have hθβ : θ = β := by rw [hθq, ha'0]; norm_num
    have hlow : 1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2) ≤ |β| := by
      simpa [hθβ] using hθ_low
    have hβq : |β| ≤ 1 / (10 * C3 ^ 2 * (m : ℝ) ^ 2) := by
      simpa [hq1] using hβ
    have hsmaller : 1 / (10 * C3 ^ 2 * (m : ℝ) ^ 2) <
        1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2) := by
      have h4pos : 0 < 4 * C3 ^ 2 * (m : ℝ) ^ 2 := by positivity
      have hlt : 4 * C3 ^ 2 * (m : ℝ) ^ 2 <
          10 * C3 ^ 2 * (m : ℝ) ^ 2 := by
        have hprodpos : 0 < C3 ^ 2 * (m : ℝ) ^ 2 := mul_pos hC3sq_pos hm2_pos
        nlinarith [hprodpos]
      have h := one_div_lt_one_div_of_lt h4pos hlt
      simpa [mul_comm, mul_assoc] using h
    linarith
  · have hq_ne1 : q ≠ 1 := hq1
    have hq_ge2 : 2 ≤ q := by omega
    obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq_ne1
    let Qgood : Finset (Fin m × Fin m × Fin m × Fin m) :=
      (Finset.univ : Finset (Fin m × Fin m × Fin m × Fin m)).filter fun r =>
        ¬ ((p : ℤ) ∣
          ((a r.1 - a r.2.1) * (b r.2.2.1 - b r.2.2.2)))
    have hQcount : η1 ^ 2 * (m : ℝ) ^ 4 ≤ (Qgood.card : ℝ) :=
      nonconc_quad_count hη1_pos a b ha_nonc hb_nonc p hp
    let c : ℝ := 9 / (10 * (q : ℝ))
    have hcpos : 0 < c := by
      dsimp [c]
      apply div_pos (by norm_num)
      positivity
    have hterm_ge : ∀ r ∈ Qgood,
        c ^ 2 ≤ (circleDist (θ * ((a r.1 - a r.2.1 : ℤ) : ℝ) *
          ((b r.2.2.1 - b r.2.2.2 : ℤ) : ℝ))) ^ 2 := by
      intro r hr
      have hr_notp : ¬ ((p : ℤ) ∣
          ((a r.1 - a r.2.1) * (b r.2.2.1 - b r.2.2.2))) :=
        (Finset.mem_filter.mp hr).2
      have hp_dvd_q : (p : ℤ) ∣ (q : ℤ) :=
        Int.natCast_dvd_natCast.mpr hpq
      have hr_notq : ¬ ((q : ℤ) ∣
          ((a r.1 - a r.2.1) * (b r.2.2.1 - b r.2.2.2))) := by
        intro hdvd
        exact hr_notp (dvd_trans hp_dvd_q hdvd)
      let z : ℤ := (a r.1 - a r.2.1) * (b r.2.2.1 - b r.2.2.2)
      have hrat := circleDist_rat_ge (by omega : 1 ≤ q) hcop hr_notq (z := z)
      have hz_abs : |(z : ℝ)| ≤ C3 ^ 2 * (m : ℝ) ^ 2 := by
        have ha_le := int_diff_abs_le ha_range r.1 r.2.1
        have hb_le := int_diff_abs_le hb_range r.2.2.1 r.2.2.2
        have hprod := mul_le_mul ha_le hb_le (abs_nonneg _)
          (mul_nonneg hC3pos.le hm_pos.le)
        have hEqz : (z : ℝ) = ((a r.1 - a r.2.1 : ℤ) : ℝ) *
            ((b r.2.2.1 - b r.2.2.2 : ℤ) : ℝ) := by
          dsimp [z]
          push_cast
          ring
        rw [hEqz, abs_mul]
        have hEqC : (C3 * (m : ℝ)) * (C3 * (m : ℝ)) =
            C3 ^ 2 * (m : ℝ) ^ 2 := by ring
        rwa [hEqC] at hprod
      have hβz_abs : |β * (z : ℝ)| ≤ 1 / (10 * (q : ℝ)) := by
        rw [abs_mul]
        have hD_nonneg : 0 ≤ 1 / (10 * (q : ℝ) * C3 ^ 2 * (m : ℝ) ^ 2) := by
          apply div_nonneg (by norm_num)
          positivity
        have hmul := mul_le_mul hβ hz_abs (abs_nonneg _) hD_nonneg
        have hDZ : (1 / (10 * (q : ℝ) * C3 ^ 2 * (m : ℝ) ^ 2)) *
            (C3 ^ 2 * (m : ℝ) ^ 2) = 1 / (10 * (q : ℝ)) := by
          field_simp [ne_of_gt hqposR, ne_of_gt hC3sq_pos, ne_of_gt hm_pos]
        exact le_trans hmul (le_of_eq hDZ)
      have hβz_cd : circleDist (β * (z : ℝ)) ≤ 1 / (10 * (q : ℝ)) := by
        have h := circleDist_le_abs_sub_int (β * (z : ℝ)) 0
        have hEq : |β * (z : ℝ) - ((0 : ℤ) : ℝ)| = |β * (z : ℝ)| := by
          norm_num
        rw [hEq] at h
        exact le_trans h hβz_abs
      have htri : circleDist ((a' : ℝ) / (q : ℝ) * (z : ℝ)) ≤
          circleDist (θ * (z : ℝ)) + circleDist (β * (z : ℝ)) := by
        have hEq : (a' : ℝ) / (q : ℝ) * (z : ℝ) =
            θ * (z : ℝ) - β * (z : ℝ) := by
          rw [hθ]
          ring
        rw [hEq]
        exact circleDist_sub_le _ _
      have hθz_ge : 9 / (10 * (q : ℝ)) ≤ circleDist (θ * (z : ℝ)) := by
        have hrat' : 1 / (q : ℝ) ≤
            circleDist ((a' : ℝ) / (q : ℝ) * (z : ℝ)) := by
          simpa using hrat
        have h9 : 1 / (q : ℝ) - 1 / (10 * (q : ℝ)) =
            9 / (10 * (q : ℝ)) := by
          field_simp [ne_of_gt hqposR]
          ring
        linarith
      have hzexpr : θ * ((a r.1 - a r.2.1 : ℤ) : ℝ) *
            ((b r.2.2.1 - b r.2.2.2 : ℤ) : ℝ) = θ * (z : ℝ) := by
        dsimp [z]
        push_cast
        ring
      rw [hzexpr]
      have hc_eq : c = 9 / (10 * (q : ℝ)) := rfl
      rw [hc_eq]
      have hnonneg1 : 0 ≤ 9 / (10 * (q : ℝ)) := le_of_lt (by
        dsimp [c] at hcpos
        exact hcpos)
      have hnonneg2 : 0 ≤ circleDist (θ * (z : ℝ)) := circleDist_nonneg _
      have hsq := mul_le_mul hθz_ge hθz_ge hnonneg1 hnonneg2
      nlinarith [hsq]
    let Ssum : ℝ :=
      ∑ r : Fin m × Fin m × Fin m × Fin m,
        (circleDist (θ * ((a r.1 - a r.2.1 : ℤ) : ℝ) *
          ((b r.2.2.1 - b r.2.2.2 : ℤ) : ℝ))) ^ 2
    have hS_ge : c ^ 2 * (Qgood.card : ℝ) ≤ Ssum := by
      have hconst : (∑ _r ∈ Qgood, c ^ 2) = c ^ 2 * (Qgood.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      calc c ^ 2 * (Qgood.card : ℝ)
          = ∑ _r ∈ Qgood, c ^ 2 := hconst.symm
        _ ≤ ∑ r ∈ Qgood,
              (circleDist (θ * ((a r.1 - a r.2.1 : ℤ) : ℝ) *
                ((b r.2.2.1 - b r.2.2.2 : ℤ) : ℝ))) ^ 2 :=
              Finset.sum_le_sum hterm_ge
        _ ≤ Ssum := by
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Qgood)
                (fun _ _ _ => sq_nonneg _)
    have hQprod : η1 ^ 2 * (m : ℝ) ^ 4 * c ^ 2 ≤ Ssum := by
      have h1 := mul_le_mul_of_nonneg_right hQcount (sq_nonneg c)
      have h2 : c ^ 2 * (Qgood.card : ℝ) = (Qgood.card : ℝ) * c ^ 2 := by ring
      rw [h2] at hS_ge
      linarith
    have hroos_eq := roosPhi_eq_sum_quad a b θ
    have hroos_lower :
        (81 * η1 ^ 2 / (1600 * C3 ^ 4)) * (m : ℝ) ≤ roosPhi a b θ := by
      rw [hroos_eq]
      have hm3pos : 0 < (m : ℝ) ^ 3 := pow_pos hm_pos 3
      have h1 := mul_le_mul_of_nonneg_left hQprod (inv_nonneg.mpr hm3pos.le)
      have hleft_eq : ((m : ℝ) ^ 3)⁻¹ * (η1 ^ 2 * (m : ℝ) ^ 4 * c ^ 2) =
          η1 ^ 2 * (m : ℝ) * (81 / (100 * (q : ℝ) ^ 2)) := by
        dsimp [c]
        field_simp [ne_of_gt hm_pos, ne_of_gt hqposR]
        ring
      have hq2_le : (q : ℝ) ^ 2 ≤ 16 * C3 ^ 4 := by
        have h := mul_le_mul hq_le hq_le hqposR.le (by positivity : (0 : ℝ) ≤ 4 * C3 ^ 2)
        calc (q : ℝ) ^ 2 = (q : ℝ) * (q : ℝ) := by ring
          _ ≤ (4 * C3 ^ 2) * (4 * C3 ^ 2) := h
          _ = 16 * C3 ^ 4 := by ring
      have hcoef : 81 / (1600 * C3 ^ 4) ≤ 81 / (100 * (q : ℝ) ^ 2) := by
        have hdenle : 100 * (q : ℝ) ^ 2 ≤ 1600 * C3 ^ 4 := by nlinarith [hq2_le]
        have hdenpos1 : 0 < 100 * (q : ℝ) ^ 2 :=
          mul_pos (by norm_num) (pow_pos hqposR 2)
        have hdenpos2 : 0 < 1600 * C3 ^ 4 :=
          mul_pos (by norm_num) (pow_pos hC3pos 4)
        have h := one_div_le_one_div_of_le hdenpos1 hdenle
        have hmul := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 81)
        calc 81 / (1600 * C3 ^ 4) = 81 * (1 / (1600 * C3 ^ 4)) := by ring
          _ ≤ 81 * (1 / (100 * (q : ℝ) ^ 2)) := hmul
          _ = 81 / (100 * (q : ℝ) ^ 2) := by ring
      have hcoef2 : (81 / (1600 * C3 ^ 4)) * (m : ℝ) ≤
          (81 / (100 * (q : ℝ) ^ 2)) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef hm_pos.le
      have hη_nonneg : 0 ≤ η1 ^ 2 := sq_nonneg η1
      calc (81 * η1 ^ 2 / (1600 * C3 ^ 4)) * (m : ℝ)
          = η1 ^ 2 * ((81 / (1600 * C3 ^ 4)) * (m : ℝ)) := by ring
        _ ≤ η1 ^ 2 * ((81 / (100 * (q : ℝ) ^ 2)) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hcoef2 hη_nonneg
        _ = η1 ^ 2 * (m : ℝ) * (81 / (100 * (q : ℝ) ^ 2)) := by ring
        _ = ((m : ℝ) ^ 3)⁻¹ * (η1 ^ 2 * (m : ℝ) ^ 4 * c ^ 2) := hleft_eq.symm
        _ ≤ ((m : ℝ) ^ 3)⁻¹ * Ssum := h1
    linarith

private lemma m4b_linear_contradiction {m : ℕ} (hm : 200 ≤ m)
    (C3 : ℝ) (hmC3 : 32 * C3 ^ 2 ≤ (m : ℝ)) (hC3 : 1 ≤ C3)
    (a b : Fin m → ℤ) (ha_inj : Function.Injective a)
    (hb_inj : Function.Injective b)
    (_ha_range : ∀ i, 0 ≤ a i ∧ (a i : ℝ) ≤ C3 * (m : ℝ))
    (_hb_range : ∀ k, 0 ≤ b k ∧ (b k : ℝ) ≤ C3 * (m : ℝ))
    (Aq : Finset (Fin m)) (hAq_ge : (m : ℝ) / (4 * C3 ^ 2) ≤ (Aq.card : ℝ))
    (H : ℕ) (hH : 0 < H)
    (hNA2 : (((Aq.image fun i => a i / (H : ℤ)).card : ℕ) : ℝ) ≤ 2)
    (hNB2 : ((((Finset.univ : Finset (Fin m)).image fun k =>
        b k / (H : ℤ)).card : ℕ) : ℝ) ≤ 2)
    (a' : ℤ) (q : ℕ) (hq_pos : 0 < q) (hq_le : (q : ℝ) ≤ 4 * C3 ^ 2)
    (θ β : ℝ) (hθ : θ = (a' : ℝ) / (q : ℝ) + β)
    (hdivA : ∀ i ∈ Aq, ∀ j ∈ Aq, (q : ℤ) ∣ (a i - a j))
    (hsmallbox : ∀ i ∈ Aq, ∀ j ∈ Aq, ∀ k l : Fin m,
      a i / (H : ℤ) = a j / (H : ℤ) →
      b k / (H : ℤ) = b l / (H : ℤ) →
      |β * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ)| ≤ 1 / 2)
    (hβlow : 1 / (10 * (q : ℝ) * C3 ^ 2 * (m : ℝ) ^ 2) < |β|)
    (K : ℝ)
    (hPhi : roosPhi a b θ ≤ K * Real.log (m : ℝ))
    (hlinear1 : K * Real.log (m : ℝ) <
      (1 / 20000000000 : ℝ) * (m : ℝ) / C3 ^ 16) :
    False := by
  classical
  have hm_posR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hC3pos : 0 < C3 := lt_of_lt_of_le zero_lt_one hC3
  have hC3sq_pos : 0 < C3 ^ 2 := pow_pos hC3pos 2
  have hm2_pos : 0 < (m : ℝ) ^ 2 := pow_pos hm_posR 2
  have hqposR : 0 < (q : ℝ) := by exact_mod_cast hq_pos
  have hAq_card_pos : 0 < Aq.card := by
    have hAq_posR : 0 < (Aq.card : ℝ) :=
      lt_of_lt_of_le (div_pos hm_posR (mul_pos (by norm_num) hC3sq_pos)) hAq_ge
    by_contra h
    have h0 : Aq.card = 0 := Nat.eq_zero_of_not_pos h
    rw [h0] at hAq_posR
    simp at hAq_posR
  have hAq_nonempty : Aq.Nonempty := Finset.card_pos.mp hAq_card_pos
  have hNA_nonempty : (Aq.image fun i => a i / (H : ℤ)).Nonempty :=
    hAq_nonempty.image _
  have hNA_pos : 0 < (Aq.image fun i => a i / (H : ℤ)).card :=
    Finset.card_pos.mpr hNA_nonempty
  have hNA_posR : 0 < (((Aq.image fun i => a i / (H : ℤ)).card : ℕ) : ℝ) := by
    exact_mod_cast hNA_pos
  have hNB_nonempty : ((Finset.univ : Finset (Fin m)).image fun k =>
      b k / (H : ℤ)).Nonempty := by
    apply Finset.Nonempty.image
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hNB_pos : 0 < ((Finset.univ : Finset (Fin m)).image fun k =>
      b k / (H : ℤ)).card := Finset.card_pos.mpr hNB_nonempty
  have hNB_posR : 0 < ((((Finset.univ : Finset (Fin m)).image fun k =>
      b k / (H : ℤ)).card : ℕ) : ℝ) := by exact_mod_cast hNB_pos
  have hAqN : 4 ≤ (Aq.card : ℝ) /
      (((Aq.image fun i => a i / (H : ℤ)).card : ℕ) : ℝ) := by
    have hlow : ((m : ℝ) / (4 * C3 ^ 2)) / 2 ≤ (Aq.card : ℝ) /
        (((Aq.image fun i => a i / (H : ℤ)).card : ℕ) : ℝ) :=
      div_le_div₀ (Nat.cast_nonneg _) hAq_ge hNA_posR hNA2
    have hEq : ((m : ℝ) / (4 * C3 ^ 2)) / 2 = (m : ℝ) / (8 * C3 ^ 2) := by
      field_simp [ne_of_gt hC3sq_pos]
      ring
    have hm8 : (4 : ℝ) ≤ (m : ℝ) / (8 * C3 ^ 2) := by
      have hden8 : 0 < 8 * C3 ^ 2 := mul_pos (by norm_num) hC3sq_pos
      rw [le_div_iff₀ hden8]
      nlinarith [hmC3]
    rw [hEq] at hlow
    exact le_trans hm8 hlow
  have hBN : 4 ≤ (m : ℝ) /
      ((((Finset.univ : Finset (Fin m)).image fun k => b k / (H : ℤ)).card : ℕ) : ℝ) := by
    have hlow : (m : ℝ) / 2 ≤ (m : ℝ) /
        ((((Finset.univ : Finset (Fin m)).image fun k =>
          b k / (H : ℤ)).card : ℕ) : ℝ) :=
      div_le_div₀ (Nat.cast_nonneg _) le_rfl hNB_posR hNB2
    have hm2_ge : (4 : ℝ) ≤ (m : ℝ) / 2 := by
      have hmR : (200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact le_trans hm2_ge hlow
  have hphi := m4b_phi_lower (hm := by omega) (C3 := C3) (hC3 := hC3)
    (a := a) (b := b) (ha_inj := ha_inj) (hb_inj := hb_inj)
    (Aq := Aq) (H := H) (hH := hH) (B := 2) (hBpos := by norm_num)
    (hNA := hNA2) (hNB := hNB2) (hAqN := hAqN) (hBN := hBN)
    (a' := a') (q := q) (hq_pos := hq_pos) (θ := θ) (β := β) (hθ := hθ)
    (hdivA := hdivA) (hsmallbox := hsmallbox)
  have hβ_lower : 1 / (40 * C3 ^ 4 * (m : ℝ) ^ 2) < |β| := by
    have hqC : (q : ℝ) * C3 ^ 2 ≤ (4 * C3 ^ 2) * C3 ^ 2 :=
      mul_le_mul_of_nonneg_right hq_le hC3sq_pos.le
    have hdenle : 10 * (q : ℝ) * C3 ^ 2 * (m : ℝ) ^ 2 ≤
        40 * C3 ^ 4 * (m : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hqC (by norm_num : (0 : ℝ) ≤ 10)
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hm_posR.le 2)
      nlinarith [h2]
    have hden_pos : 0 < 10 * (q : ℝ) * C3 ^ 2 * (m : ℝ) ^ 2 := by
      apply mul_pos
      · apply mul_pos
        · apply mul_pos
          · norm_num
          · exact hqposR
        · exact hC3sq_pos
      · exact hm2_pos
    have hrec : 1 / (40 * C3 ^ 4 * (m : ℝ) ^ 2) ≤
        1 / (10 * (q : ℝ) * C3 ^ 2 * (m : ℝ) ^ 2) := by
      apply one_div_le_one_div_of_le hden_pos
      exact hdenle
    exact lt_of_le_of_lt hrec hβlow
  have hβsq_ge : (1 / (40 * C3 ^ 4 * (m : ℝ) ^ 2)) ^ 2 ≤ β ^ 2 := by
    have hpos : 0 < 1 / (40 * C3 ^ 4 * (m : ℝ) ^ 2) := by
      apply div_pos zero_lt_one
      exact mul_pos (mul_pos (by norm_num) (pow_pos hC3pos 4)) (pow_pos hm_posR 2)
    have hs := pow_le_pow_left₀ hpos.le (le_of_lt hβ_lower) 2
    rwa [sq_abs] at hs
  have hAq4_ge : ((m : ℝ) / (4 * C3 ^ 2)) ^ 4 ≤ (Aq.card : ℝ) ^ 4 := by
    exact pow_le_pow_left₀
      (div_nonneg hm_posR.le (mul_pos (by norm_num) hC3sq_pos).le) hAq_ge 4
  have hAq4_m_ge : ((m : ℝ) / (4 * C3 ^ 2)) ^ 4 * (m : ℝ) ≤
      (Aq.card : ℝ) ^ 4 * (m : ℝ) :=
    mul_le_mul_of_nonneg_right hAq4_ge hm_posR.le
  have hlowA_nonneg : 0 ≤ ((m : ℝ) / (4 * C3 ^ 2)) ^ 4 * (m : ℝ) :=
    mul_nonneg
      (pow_nonneg (div_nonneg hm_posR.le (mul_pos (by norm_num) hC3sq_pos).le) 4)
      hm_posR.le
  have hprod_ge : (1 / (40 * C3 ^ 4 * (m : ℝ) ^ 2)) ^ 2 *
        (((m : ℝ) / (4 * C3 ^ 2)) ^ 4 * (m : ℝ)) ≤
      β ^ 2 * ((Aq.card : ℝ) ^ 4 * (m : ℝ)) :=
    mul_le_mul hβsq_ge hAq4_m_ge hlowA_nonneg (sq_nonneg β)
  have hphi' : β ^ 2 * ((Aq.card : ℝ) ^ 4 * (m : ℝ)) / (576 * 64) ≤
      roosPhi a b θ := by
    have h2 : (2 : ℝ) ^ 6 = 64 := by norm_num
    simpa only [h2] using hphi
  have hdiv_ge : ((1 / (40 * C3 ^ 4 * (m : ℝ) ^ 2)) ^ 2 *
        (((m : ℝ) / (4 * C3 ^ 2)) ^ 4 * (m : ℝ))) / (576 * 64) ≤
      roosPhi a b θ := by
    have hdenpos : (0 : ℝ) < 576 * 64 := by norm_num
    exact le_trans (div_le_div_of_nonneg_right hprod_ge hdenpos.le) hphi'
  have halg : ((1 / (40 * C3 ^ 4 * (m : ℝ) ^ 2)) ^ 2 *
        (((m : ℝ) / (4 * C3 ^ 2)) ^ 4 * (m : ℝ))) / (576 * 64) =
      (1 / 15099494400 : ℝ) * (m : ℝ) / C3 ^ 16 := by
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_posR
    have hC3ne : C3 ≠ 0 := ne_of_gt hC3pos
    field_simp [hmne, hC3ne]
    ring
  have hcoef_le : (1 / 20000000000 : ℝ) * (m : ℝ) / C3 ^ 16 ≤
      (1 / 15099494400 : ℝ) * (m : ℝ) / C3 ^ 16 := by
    have hmC_nonneg : 0 ≤ (m : ℝ) / C3 ^ 16 :=
      div_nonneg hm_posR.le (pow_nonneg hC3pos.le 16)
    have hcoef : (1 / 20000000000 : ℝ) ≤ 1 / 15099494400 := by norm_num
    calc (1 / 20000000000 : ℝ) * (m : ℝ) / C3 ^ 16
        = (1 / 20000000000 : ℝ) * ((m : ℝ) / C3 ^ 16) := by ring
      _ ≤ (1 / 15099494400 : ℝ) * ((m : ℝ) / C3 ^ 16) :=
            mul_le_mul_of_nonneg_right hcoef hmC_nonneg
      _ = (1 / 15099494400 : ℝ) * (m : ℝ) / C3 ^ 16 := by ring
  linarith

private lemma stepM4b {m : ℕ} (hm : 200 ≤ m) (C3 K γ : ℝ)
    (hmC3 : 32 * C3 ^ 2 ≤ (m : ℝ)) (hC3 : 1 ≤ C3) (hγpos : 0 < γ)
    (a b : Fin m → ℤ) (ha_inj : Function.Injective a)
    (hb_inj : Function.Injective b)
    (ha_range : ∀ i, 0 ≤ a i ∧ (a i : ℝ) ≤ C3 * (m : ℝ))
    (hb_range : ∀ k, 0 ≤ b k ∧ (b k : ℝ) ≤ C3 * (m : ℝ))
    (a' : ℤ) (q : ℕ) (hq_pos : 0 < q) (hq_le : (q : ℝ) ≤ 4 * C3 ^ 2)
    (θ β : ℝ) (hθ : θ = (a' : ℝ) / (q : ℝ) + β)
    (hβlow : 1 / (10 * (q : ℝ) * C3 ^ 2 * (m : ℝ) ^ 2) < |β|)
    (hβup : |β| ≤ 24 * C3 ^ 2 * γ / (m : ℝ))
    (hHlarge : 393216 * C3 ^ 8 * γ < (m : ℝ))
    (hlinear1 : K * Real.log (m : ℝ) <
      (1 / 20000000000 : ℝ) * (m : ℝ) / C3 ^ 16)
    (hlinear2 : K * Real.log (m : ℝ) * γ <
      1 / (1000000000000 * C3 ^ 16))
    (hPhi : roosPhi a b θ ≤ K * Real.log (m : ℝ)) :
    False := by
  classical
  have hm_posR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmR : (200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hC3pos : 0 < C3 := lt_of_lt_of_le zero_lt_one hC3
  have hC3sq_pos : 0 < C3 ^ 2 := pow_pos hC3pos 2
  have hqposR : 0 < (q : ℝ) := by exact_mod_cast hq_pos
  obtain ⟨tA, htA⟩ :=
    exists_residue_class_card_ge q hq_pos (Finset.univ : Finset (Fin m)) a
  let Aq : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter fun i => remFin q hq_pos (a i) = tA
  have hAq_ge_q : (m : ℝ) / (q : ℝ) ≤ (Aq.card : ℝ) := by
    have h : ((Finset.univ : Finset (Fin m)).card : ℝ) / (q : ℝ) ≤
        ((Finset.univ.filter fun i : Fin m =>
          remFin q hq_pos (a i) = tA).card : ℝ) := htA
    simpa [Aq] using h
  have hAq_ge : (m : ℝ) / (4 * C3 ^ 2) ≤ (Aq.card : ℝ) := by
    have h1 : (m : ℝ) / (4 * C3 ^ 2) ≤ (m : ℝ) / (q : ℝ) :=
      div_le_div_of_nonneg_left hm_posR.le hqposR hq_le
    exact le_trans h1 hAq_ge_q
  have hdivA : ∀ i ∈ Aq, ∀ j ∈ Aq, (q : ℤ) ∣ (a i - a j) := by
    intro i hi j hj
    have hri : remFin q hq_pos (a i) = tA := (Finset.mem_filter.mp hi).2
    have hrj : remFin q hq_pos (a j) = tA := (Finset.mem_filter.mp hj).2
    exact dvd_of_remFin_eq hq_pos (hri.trans hrj.symm)
  have hAq_card_pos : 0 < Aq.card := by
    have hposR : 0 < (Aq.card : ℝ) :=
      lt_of_lt_of_le (div_pos hm_posR (mul_pos (by norm_num) hC3sq_pos)) hAq_ge
    by_contra h
    have h0 : Aq.card = 0 := Nat.eq_zero_of_not_pos h
    rw [h0] at hposR
    simp at hposR
  have hAq_nonempty : Aq.Nonempty := Finset.card_pos.mp hAq_card_pos
  by_cases hBr : |β| ≤ 1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2)
  · let H : ℕ := Nat.ceil (C3 * (m : ℝ))
    have hRpos : 0 < C3 * (m : ℝ) := mul_pos hC3pos hm_posR
    have hR1 : 1 ≤ C3 * (m : ℝ) := by nlinarith [hC3, hmR]
    have hH_ge_R : C3 * (m : ℝ) ≤ (H : ℝ) := by
      dsimp [H]
      exact Nat.le_ceil _
    have hH_lt_R1 : (H : ℝ) < C3 * (m : ℝ) + 1 := by
      dsimp [H]
      exact Nat.ceil_lt_add_one hRpos.le
    have hHposR : 0 < (H : ℝ) := lt_of_lt_of_le hRpos hH_ge_R
    have hHpos : 0 < H := by
      by_contra h
      have h0 : H = 0 := Nat.eq_zero_of_not_pos h
      rw [h0] at hHposR
      simp at hHposR
    have hNA2 : (((Aq.image fun i => a i / (H : ℤ)).card : ℕ) : ℝ) ≤ 2 := by
      have hcard : (Aq.image fun i => a i / (H : ℤ)).card ≤ 2 :=
        box_card_le_two_of_R_le_H Aq a hHpos hH_ge_R (int_range_real ha_range Aq)
      exact_mod_cast hcard
    have hNB2 : ((((Finset.univ : Finset (Fin m)).image fun k =>
        b k / (H : ℤ)).card : ℕ) : ℝ) ≤ 2 := by
      have hcard : ((Finset.univ : Finset (Fin m)).image fun k =>
          b k / (H : ℤ)).card ≤ 2 :=
        box_card_le_two_of_R_le_H (Finset.univ : Finset (Fin m)) b hHpos hH_ge_R
          (int_range_real hb_range (Finset.univ : Finset (Fin m)))
      exact_mod_cast hcard
    have hsmallbox : ∀ i ∈ Aq, ∀ j ∈ Aq, ∀ k l : Fin m,
        a i / (H : ℤ) = a j / (H : ℤ) →
        b k / (H : ℤ) = b l / (H : ℤ) →
        |β * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ)| ≤ 1 / 2 := by
      intro i hi j hj k l _ _
      have ha_le := int_diff_abs_le ha_range i j
      have hb_le := int_diff_abs_le hb_range k l
      have hprod : |((a i - a j : ℤ) : ℝ)| * |((b k - b l : ℤ) : ℝ)| ≤
          C3 ^ 2 * (m : ℝ) ^ 2 := by
        have hmul := mul_le_mul ha_le hb_le (abs_nonneg _)
          (mul_nonneg hC3pos.le hm_posR.le)
        have hEqC : (C3 * (m : ℝ)) * (C3 * (m : ℝ)) = C3 ^ 2 * (m : ℝ) ^ 2 := by ring
        rwa [hEqC] at hmul
      have hD_nonneg : 0 ≤ 1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2) := by
        apply div_nonneg (by norm_num)
        exact (mul_pos (mul_pos (by norm_num) hC3sq_pos) (pow_pos hm_posR 2)).le
      have hDZ : (1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2)) * (C3 ^ 2 * (m : ℝ) ^ 2) = 1 / 4 := by
        have hdenne : 4 * C3 ^ 2 * (m : ℝ) ^ 2 ≠ 0 :=
          ne_of_gt (mul_pos (mul_pos (by norm_num) hC3sq_pos) (pow_pos hm_posR 2))
        field_simp [hdenne]
      have hmulβ := mul_le_mul hBr hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hD_nonneg
      rw [abs_mul, abs_mul]
      have hreorder : |β| * |((a i - a j : ℤ) : ℝ)| * |((b k - b l : ℤ) : ℝ)| =
          |β| * (|((a i - a j : ℤ) : ℝ)| * |((b k - b l : ℤ) : ℝ)|) := by ring
      rw [hreorder]
      have h := le_trans hmulβ (le_of_eq hDZ)
      linarith
    exact m4b_linear_contradiction (m := m) hm C3 hmC3 hC3
      a b ha_inj hb_inj ha_range hb_range Aq hAq_ge H hHpos hNA2 hNB2
      a' q hq_pos hq_le θ β hθ hdivA hsmallbox hβlow K hPhi hlinear1
  · have hβgt : 1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2) < |β| := lt_of_not_ge hBr
    have hden4_pos : 0 < 4 * C3 ^ 2 * (m : ℝ) ^ 2 :=
      mul_pos (mul_pos (by norm_num) hC3sq_pos) (pow_pos hm_posR 2)
    have hβpos : 0 < |β| := lt_trans (div_pos zero_lt_one hden4_pos) hβgt
    let x : ℝ := 1 / Real.sqrt (4 * |β|)
    let H : ℕ := Nat.floor x
    have h4βpos : 0 < 4 * |β| := mul_pos (by norm_num) hβpos
    have hsqrtpos : 0 < Real.sqrt (4 * |β|) := Real.sqrt_pos_of_pos h4βpos
    have hxpos : 0 < x := div_pos zero_lt_one hsqrtpos
    have hx_sq : x ^ 2 = 1 / (4 * |β|) := by
      dsimp [x]
      rw [div_pow, one_pow, Real.sq_sqrt h4βpos.le]
    have hH_le_x : (H : ℝ) ≤ x := Nat.floor_le (le_of_lt hxpos)
    have hx_lt_H1 : x < (H : ℝ) + 1 := Nat.lt_floor_add_one x
    have hx_lt_R : x < C3 * (m : ℝ) := by
      have hsq_lt : x ^ 2 < (C3 * (m : ℝ)) ^ 2 := by
        rw [hx_sq, div_lt_iff₀ h4βpos]
        have hβgt_mult : 1 < |β| * (4 * C3 ^ 2 * (m : ℝ) ^ 2) :=
          (div_lt_iff₀ hden4_pos).mp hβgt
        nlinarith [hβgt_mult]
      have hRpos : 0 < C3 * (m : ℝ) := mul_pos hC3pos hm_posR
      have habs := abs_lt_of_sq_lt_sq hsq_lt hRpos.le
      exact lt_of_le_of_lt (le_abs_self x) habs
    have hH_lt_R : (H : ℝ) < C3 * (m : ℝ) := lt_of_le_of_lt hH_le_x hx_lt_R
    have hx2_ge : (64 * C3 ^ 3) ^ 2 < x ^ 2 := by
      rw [hx_sq]
      have h4β_le : 4 * |β| ≤ 96 * C3 ^ 2 * γ / (m : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hβup (by norm_num : (0 : ℝ) ≤ 4)
        have hEq : 4 * (24 * C3 ^ 2 * γ / (m : ℝ)) =
            96 * C3 ^ 2 * γ / (m : ℝ) := by ring
        rwa [hEq] at h
      have hinv : 1 / (96 * C3 ^ 2 * γ / (m : ℝ)) ≤ 1 / (4 * |β|) := by
        apply one_div_le_one_div_of_le h4βpos h4β_le
      have hEq1 : 1 / (96 * C3 ^ 2 * γ / (m : ℝ)) =
          (m : ℝ) / (96 * C3 ^ 2 * γ) := by
        field_simp [ne_of_gt hm_posR, ne_of_gt hγpos, ne_of_gt hC3sq_pos]
      rw [hEq1] at hinv
      have hdenpos : 0 < 96 * C3 ^ 2 * γ :=
        mul_pos (mul_pos (by norm_num) hC3sq_pos) hγpos
      have hfrac_gt : (64 * C3 ^ 3) ^ 2 < (m : ℝ) / (96 * C3 ^ 2 * γ) := by
        rw [lt_div_iff₀ hdenpos]
        have hEq2 : (64 * C3 ^ 3) ^ 2 * (96 * C3 ^ 2 * γ) =
            393216 * C3 ^ 8 * γ := by ring
        rw [hEq2]
        exact hHlarge
      exact lt_of_lt_of_le hfrac_gt hinv
    have hx_gt64 : 64 * C3 ^ 3 < x := by
      have h64_nonneg : 0 ≤ 64 * C3 ^ 3 := by positivity
      have habs := sq_lt_sq.mp hx2_ge
      rw [abs_of_nonneg h64_nonneg, abs_of_pos hxpos] at habs
      exact habs
    have hC3pow_ge1 : 1 ≤ C3 ^ 3 := one_le_pow₀ hC3
    have hx_gt2 : 2 < x := by nlinarith [hx_gt64, hC3pow_ge1]
    have hHposR : 0 < (H : ℝ) := by linarith [hx_gt2, hx_lt_H1]
    have hHpos : 0 < H := by
      by_contra h
      have h0 : H = 0 := Nat.eq_zero_of_not_pos h
      rw [h0] at hHposR
      simp at hHposR
    have hH_gt_half : x / 2 < (H : ℝ) := by linarith
    have hH_ge32 : 32 * C3 ^ 3 < (H : ℝ) := by
      nlinarith [hH_gt_half, hx_gt64, hC3pow_ge1]
    have hsmallboxH : ∀ i ∈ Aq, ∀ j ∈ Aq, ∀ k l : Fin m,
        a i / (H : ℤ) = a j / (H : ℤ) →
        b k / (H : ℤ) = b l / (H : ℤ) →
        |β * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ)| ≤ 1 / 2 := by
      intro i hi j hj k l hboxA hboxB
      have hdiffA_int : |a i - a j| < (H : ℤ) :=
        int_ediv_eq_imp_abs_sub_lt hHpos hboxA
      have hdiffB_int : |b k - b l| < (H : ℤ) :=
        int_ediv_eq_imp_abs_sub_lt hHpos hboxB
      have hdiffA_real : |((a i - a j : ℤ) : ℝ)| < (H : ℝ) := by
        have h1 : ((|a i - a j| : ℤ) : ℝ) < (H : ℝ) := by exact_mod_cast hdiffA_int
        simpa using h1
      have hdiffB_real : |((b k - b l : ℤ) : ℝ)| < (H : ℝ) := by
        have h1 : ((|b k - b l| : ℤ) : ℝ) < (H : ℝ) := by exact_mod_cast hdiffB_int
        simpa using h1
      have hHposR2 : 0 < (H : ℝ) := by exact_mod_cast hHpos
      have hprod_lt : |((a i - a j : ℤ) : ℝ)| * |((b k - b l : ℤ) : ℝ)| ≤
          (H : ℝ) ^ 2 := by
        have h1 : |((a i - a j : ℤ) : ℝ)| * |((b k - b l : ℤ) : ℝ)| ≤
            (H : ℝ) * |((b k - b l : ℤ) : ℝ)| :=
          mul_le_mul_of_nonneg_right hdiffA_real.le (abs_nonneg _)
        have h2 : (H : ℝ) * |((b k - b l : ℤ) : ℝ)| ≤ (H : ℝ) * (H : ℝ) :=
          mul_le_mul_of_nonneg_left hdiffB_real.le hHposR2.le
        have h3 : (H : ℝ) * (H : ℝ) = (H : ℝ) ^ 2 := by ring
        rw [h3] at h2
        exact le_trans h1 h2
      have hH2_le : (H : ℝ) ^ 2 ≤ 1 / (4 * |β|) := by
        have hpow := pow_le_pow_left₀ hHposR2.le hH_le_x 2
        rwa [hx_sq] at hpow
      have hβH2 : |β| * (H : ℝ) ^ 2 ≤ 1 / 4 := by
        have h := mul_le_mul_of_nonneg_left hH2_le (abs_nonneg β)
        have hright : |β| * (1 / (4 * |β|)) = 1 / 4 := by
          field_simp [ne_of_gt hβpos]
        rwa [hright] at h
      have htarget : |β * ((a i - a j : ℤ) : ℝ) * ((b k - b l : ℤ) : ℝ)| =
          |β| * |((a i - a j : ℤ) : ℝ)| * |((b k - b l : ℤ) : ℝ)| := by
        rw [abs_mul, abs_mul]
      rw [htarget]
      have hreorder : |β| * |((a i - a j : ℤ) : ℝ)| * |((b k - b l : ℤ) : ℝ)| =
          |β| * (|((a i - a j : ℤ) : ℝ)| * |((b k - b l : ℤ) : ℝ)|) := by ring
      rw [hreorder]
      have hmul := mul_le_mul_of_nonneg_left hprod_lt (abs_nonneg β)
      have h := le_trans hmul hβH2
      linarith
    by_cases hHR : C3 * (m : ℝ) ≤ (H : ℝ)
    · have hNA2 : (((Aq.image fun i => a i / (H : ℤ)).card : ℕ) : ℝ) ≤ 2 := by
        have hcard : (Aq.image fun i => a i / (H : ℤ)).card ≤ 2 :=
          box_card_le_two_of_R_le_H Aq a hHpos hHR (int_range_real ha_range Aq)
        exact_mod_cast hcard
      have hNB2 : ((((Finset.univ : Finset (Fin m)).image fun k =>
          b k / (H : ℤ)).card : ℕ) : ℝ) ≤ 2 := by
        have hcard : ((Finset.univ : Finset (Fin m)).image fun k =>
            b k / (H : ℤ)).card ≤ 2 :=
          box_card_le_two_of_R_le_H (Finset.univ : Finset (Fin m)) b hHpos hHR
            (int_range_real hb_range (Finset.univ : Finset (Fin m)))
        exact_mod_cast hcard
      exact m4b_linear_contradiction (m := m) hm C3 hmC3 hC3
        a b ha_inj hb_inj ha_range hb_range Aq hAq_ge H hHpos hNA2 hNB2
        a' q hq_pos hq_le θ β hθ hdivA hsmallboxH hβlow K hPhi hlinear1
    · have hRH : (H : ℝ) < C3 * (m : ℝ) := lt_of_not_ge hHR
      have hRpos : 0 < C3 * (m : ℝ) := mul_pos hC3pos hm_posR
      have hR1 : 1 ≤ C3 * (m : ℝ) := by nlinarith [hC3, hmR]
      have hH2R : (H : ℝ) ≤ 2 * (C3 * (m : ℝ)) := by linarith
      have hNA_le : (((Aq.image fun i => a i / (H : ℤ)).card : ℕ) : ℝ) ≤
          2 * (C3 * (m : ℝ)) / (H : ℝ) :=
        int_ediv_boxes_le (R := C3 * (m : ℝ)) Aq a hHpos hR1 hH2R
          (int_range_real ha_range Aq)
      have hNB_le : ((((Finset.univ : Finset (Fin m)).image fun k =>
          b k / (H : ℤ)).card : ℕ) : ℝ) ≤
          2 * (C3 * (m : ℝ)) / (H : ℝ) :=
        int_ediv_boxes_le (R := C3 * (m : ℝ)) (Finset.univ : Finset (Fin m)) b
          hHpos hR1 hH2R (int_range_real hb_range (Finset.univ : Finset (Fin m)))
      let B : ℝ := 2 * (C3 * (m : ℝ)) / (H : ℝ)
      have hBpos : 0 < B := by
        dsimp [B]
        apply div_pos
        · exact mul_pos (by norm_num) hRpos
        · exact hHposR
      have hNA_pos : 0 < (Aq.image fun i => a i / (H : ℤ)).card :=
        Finset.card_pos.mpr (hAq_nonempty.image _)
      have hNA_posR : 0 < (((Aq.image fun i => a i / (H : ℤ)).card : ℕ) : ℝ) := by
        exact_mod_cast hNA_pos
      have hNB_nonempty : ((Finset.univ : Finset (Fin m)).image fun k =>
          b k / (H : ℤ)).Nonempty := by
        apply Finset.Nonempty.image
        exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hNB_pos : 0 < ((Finset.univ : Finset (Fin m)).image fun k =>
          b k / (H : ℤ)).card := Finset.card_pos.mpr hNB_nonempty
      have hNB_posR : 0 < ((((Finset.univ : Finset (Fin m)).image fun k =>
          b k / (H : ℤ)).card : ℕ) : ℝ) := by exact_mod_cast hNB_pos
      have hNA_leB : (((Aq.image fun i => a i / (H : ℤ)).card : ℕ) : ℝ) ≤ B := by
        simpa [B] using hNA_le
      have hNB_leB : ((((Finset.univ : Finset (Fin m)).image fun k =>
          b k / (H : ℤ)).card : ℕ) : ℝ) ≤ B := by
        simpa [B] using hNB_le
      have hAqN : 4 ≤ (Aq.card : ℝ) /
          (((Aq.image fun i => a i / (H : ℤ)).card : ℕ) : ℝ) := by
        have hlow : ((m : ℝ) / (4 * C3 ^ 2)) / B ≤ (Aq.card : ℝ) /
            (((Aq.image fun i => a i / (H : ℤ)).card : ℕ) : ℝ) :=
          div_le_div₀ (Nat.cast_nonneg _) hAq_ge hNA_posR hNA_leB
        have heq : ((m : ℝ) / (4 * C3 ^ 2)) / B = (H : ℝ) / (8 * C3 ^ 3) := by
          dsimp [B]
          field_simp [ne_of_gt hHposR, ne_of_gt hC3pos, ne_of_gt hm_posR]
          ring
        rw [heq] at hlow
        have hge4 : (4 : ℝ) ≤ (H : ℝ) / (8 * C3 ^ 3) := by
          have hden : 0 < 8 * C3 ^ 3 := mul_pos (by norm_num) (pow_pos hC3pos 3)
          rw [le_div_iff₀ hden]
          nlinarith [hH_ge32]
        exact le_trans hge4 hlow
      have hBN : 4 ≤ (m : ℝ) /
          ((((Finset.univ : Finset (Fin m)).image fun k =>
            b k / (H : ℤ)).card : ℕ) : ℝ) := by
        have hlow : (m : ℝ) / B ≤ (m : ℝ) /
            ((((Finset.univ : Finset (Fin m)).image fun k =>
              b k / (H : ℤ)).card : ℕ) : ℝ) :=
          div_le_div₀ (Nat.cast_nonneg _) le_rfl hNB_posR hNB_leB
        have heq : (m : ℝ) / B = (H : ℝ) / (2 * C3) := by
          dsimp [B]
          field_simp [ne_of_gt hHposR, ne_of_gt hC3pos, ne_of_gt hm_posR]
        rw [heq] at hlow
        have hge4 : (4 : ℝ) ≤ (H : ℝ) / (2 * C3) := by
          have hden : 0 < 2 * C3 := mul_pos (by norm_num) hC3pos
          rw [le_div_iff₀ hden]
          have hC3sq_ge1 : 1 ≤ C3 ^ 2 := one_le_pow₀ hC3
          nlinarith [hH_ge32, hC3sq_ge1]
        exact le_trans hge4 hlow
      have hphi := m4b_phi_lower (hm := by omega) (C3 := C3) (hC3 := hC3)
        (a := a) (b := b) (ha_inj := ha_inj) (hb_inj := hb_inj)
        (Aq := Aq) (H := H) (hH := hHpos) (B := B) (hBpos := hBpos)
        (hNA := hNA_leB) (hNB := hNB_leB) (hAqN := hAqN) (hBN := hBN)
        (a' := a') (q := q) (hq_pos := hq_pos) (θ := θ) (β := β) (hθ := hθ)
        (hdivA := hdivA) (hsmallbox := hsmallboxH)
      have hm4 : ((m : ℝ) / (4 * C3 ^ 2)) ^ 4 ≤ (Aq.card : ℝ) ^ 4 := by
        exact pow_le_pow_left₀
          (div_nonneg hm_posR.le (mul_pos (by norm_num) hC3sq_pos).le) hAq_ge 4
      have hAq4m : ((m : ℝ) / (4 * C3 ^ 2)) ^ 4 * (m : ℝ) ≤
          (Aq.card : ℝ) ^ 4 * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hm4 hm_posR.le
      have hnum_ge : β ^ 2 * (((m : ℝ) / (4 * C3 ^ 2)) ^ 4 * (m : ℝ)) ≤
          β ^ 2 * ((Aq.card : ℝ) ^ 4 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hAq4m (sq_nonneg β)
      have hdenpos : 0 < 576 * B ^ 6 :=
        mul_pos (by norm_num) (pow_pos hBpos 6)
      have hphi_Aq : β ^ 2 * (((m : ℝ) / (4 * C3 ^ 2)) ^ 4 * (m : ℝ)) /
            (576 * B ^ 6) ≤ roosPhi a b θ :=
        le_trans (div_le_div_of_nonneg_right hnum_ge hdenpos.le) hphi
      have hphi_simple : β ^ 2 * (H : ℝ) ^ 6 /
            (9437184 * C3 ^ 14 * (m : ℝ)) ≤ roosPhi a b θ := by
        have hEq : β ^ 2 * (((m : ℝ) / (4 * C3 ^ 2)) ^ 4 * (m : ℝ)) /
              (576 * B ^ 6) =
            β ^ 2 * (H : ℝ) ^ 6 / (9437184 * C3 ^ 14 * (m : ℝ)) := by
          dsimp [B]
          have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_posR
          have hC3ne : C3 ≠ 0 := ne_of_gt hC3pos
          have hHne : (H : ℝ) ≠ 0 := ne_of_gt hHposR
          field_simp [hmne, hC3ne, hHne]
          ring
        rwa [hEq] at hphi_Aq
      have hphi_lo : β ^ 2 * (H : ℝ) ^ 6 /
            (10000000 * C3 ^ 14 * (m : ℝ)) ≤ roosPhi a b θ := by
        have hdenle : 9437184 * C3 ^ 14 * (m : ℝ) ≤
            10000000 * C3 ^ 14 * (m : ℝ) := by
          have hC14pos : 0 < C3 ^ 14 := pow_pos hC3pos 14
          nlinarith [mul_pos hC14pos hm_posR]
        have hdenpos1 : 0 < 9437184 * C3 ^ 14 * (m : ℝ) :=
          mul_pos (mul_pos (by norm_num) (pow_pos hC3pos 14)) hm_posR
        have hnum_nonneg : 0 ≤ β ^ 2 * (H : ℝ) ^ 6 :=
          mul_nonneg (sq_nonneg β) (pow_nonneg hHposR.le 6)
        have hinv : 1 / (10000000 * C3 ^ 14 * (m : ℝ)) ≤
            1 / (9437184 * C3 ^ 14 * (m : ℝ)) :=
          one_div_le_one_div_of_le hdenpos1 hdenle
        have hfrac : β ^ 2 * (H : ℝ) ^ 6 /
              (10000000 * C3 ^ 14 * (m : ℝ)) ≤
            β ^ 2 * (H : ℝ) ^ 6 / (9437184 * C3 ^ 14 * (m : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left hinv hnum_nonneg
          calc β ^ 2 * (H : ℝ) ^ 6 /
                (10000000 * C3 ^ 14 * (m : ℝ))
              = β ^ 2 * (H : ℝ) ^ 6 *
                  (1 / (10000000 * C3 ^ 14 * (m : ℝ))) := by ring
            _ ≤ β ^ 2 * (H : ℝ) ^ 6 *
                  (1 / (9437184 * C3 ^ 14 * (m : ℝ))) := hmul
            _ = β ^ 2 * (H : ℝ) ^ 6 /
                  (9437184 * C3 ^ 14 * (m : ℝ)) := by ring
        exact le_trans hfrac hphi_simple
      have hx_div : x ^ 2 / 4 = 1 / (16 * |β|) := by
        rw [hx_sq]
        field_simp [ne_of_gt hβpos]
        ring
      have hH_sq_gt : 1 / (16 * |β|) < (H : ℝ) ^ 2 := by
        have hxhalf_pos : 0 < x / 2 := div_pos hxpos (by norm_num)
        have hpow := pow_lt_pow_left₀ hH_gt_half hxhalf_pos.le
          (by norm_num : (2 : ℕ) ≠ 0)
        have hEq : (x / 2) ^ 2 = 1 / (16 * |β|) := by
          calc (x / 2) ^ 2 = x ^ 2 / 4 := by ring
            _ = 1 / (16 * |β|) := hx_div
        rwa [hEq] at hpow
      have hH6_gt : 1 / (4096 * |β| ^ 3) < (H : ℝ) ^ 6 := by
        have hbase_nonneg : 0 ≤ 1 / (16 * |β|) := by
          apply div_nonneg zero_le_one
          exact (mul_pos (by norm_num) hβpos).le
        have hpow := pow_lt_pow_left₀ hH_sq_gt hbase_nonneg
          (by norm_num : (3 : ℕ) ≠ 0)
        have hleft : (1 / (16 * |β|)) ^ 3 = 1 / (4096 * |β| ^ 3) := by
          field_simp [ne_of_gt hβpos]
          ring
        have hright : ((H : ℝ) ^ 2) ^ 3 = (H : ℝ) ^ 6 := by ring
        rwa [hleft, hright] at hpow
      have hβ2pos : 0 < β ^ 2 := by
        rw [← sq_abs]
        exact pow_pos hβpos 2
      have hβ2H6_gt : 1 / (4096 * |β|) < β ^ 2 * (H : ℝ) ^ 6 := by
        have hmul := mul_lt_mul_of_pos_left hH6_gt hβ2pos
        have hEq : β ^ 2 * (1 / (4096 * |β| ^ 3)) = 1 / (4096 * |β|) := by
          rw [← sq_abs β]
          field_simp [ne_of_gt hβpos]
        rwa [hEq] at hmul
      have hden_m_pos : 0 < 10000000 * C3 ^ 14 * (m : ℝ) :=
        mul_pos (mul_pos (by norm_num) (pow_pos hC3pos 14)) hm_posR
      have hstep_div : (1 / (4096 * |β|)) /
            (10000000 * C3 ^ 14 * (m : ℝ)) ≤
          β ^ 2 * (H : ℝ) ^ 6 / (10000000 * C3 ^ 14 * (m : ℝ)) :=
        div_le_div_of_nonneg_right (le_of_lt hβ2H6_gt) hden_m_pos.le
      have hβm_le : |β| * (m : ℝ) ≤ 24 * C3 ^ 2 * γ := by
        have h := mul_le_mul_of_nonneg_right hβup hm_posR.le
        have hEq : (24 * C3 ^ 2 * γ / (m : ℝ)) * (m : ℝ) =
            24 * C3 ^ 2 * γ := by
          field_simp [ne_of_gt hm_posR]
        rwa [hEq] at h
      have hden_le2 : 4096 * 10000000 * C3 ^ 14 * (|β| * (m : ℝ)) ≤
          983040000000 * C3 ^ 16 * γ := by
        have hscale_pos : 0 < 4096 * 10000000 * C3 ^ 14 :=
          mul_pos (by norm_num) (pow_pos hC3pos 14)
        have hmul := mul_le_mul_of_nonneg_left hβm_le hscale_pos.le
        calc 4096 * 10000000 * C3 ^ 14 * (|β| * (m : ℝ))
            ≤ 4096 * 10000000 * C3 ^ 14 * (24 * C3 ^ 2 * γ) := hmul
          _ = 983040000000 * C3 ^ 16 * γ := by ring
      have hden1_pos : 0 < 4096 * 10000000 * C3 ^ 14 * (|β| * (m : ℝ)) := by
        apply mul_pos
        · exact mul_pos (by norm_num) (pow_pos hC3pos 14)
        · exact mul_pos hβpos hm_posR
      have hinv_le : 1 / (983040000000 * C3 ^ 16 * γ) ≤
          1 / (4096 * 10000000 * C3 ^ 14 * (|β| * (m : ℝ))) :=
        one_div_le_one_div_of_le hden1_pos hden_le2
      have hrewrite : 1 / (4096 * 10000000 * C3 ^ 14 * (|β| * (m : ℝ))) =
          (1 / (4096 * |β|)) / (10000000 * C3 ^ 14 * (m : ℝ)) := by
        field_simp [ne_of_gt hβpos, ne_of_gt hm_posR, ne_of_gt hC3pos]
      have hroos_lower_983 : 1 / (983040000000 * C3 ^ 16 * γ) ≤
          roosPhi a b θ := by
        rw [hrewrite] at hinv_le
        exact le_trans hinv_le (le_trans hstep_div hphi_lo)
      have hcoef_983 : 1 / (1000000000000 * C3 ^ 16 * γ) ≤
          1 / (983040000000 * C3 ^ 16 * γ) := by
        have hcoef : (1 : ℝ) / 1000000000000 ≤ 1 / 983040000000 := by norm_num
        have hden_nonneg : 0 ≤ 1 / (C3 ^ 16 * γ) := by
          apply div_nonneg zero_le_one
          exact (mul_pos (pow_pos hC3pos 16) hγpos).le
        calc 1 / (1000000000000 * C3 ^ 16 * γ)
            = (1 / 1000000000000) * (1 / (C3 ^ 16 * γ)) := by
                field_simp [ne_of_gt hC3pos, ne_of_gt hγpos]
          _ ≤ (1 / 983040000000) * (1 / (C3 ^ 16 * γ)) :=
                mul_le_mul_of_nonneg_right hcoef hden_nonneg
          _ = 1 / (983040000000 * C3 ^ 16 * γ) := by
                field_simp [ne_of_gt hC3pos, ne_of_gt hγpos]
      have hroos_lower : 1 / (1000000000000 * C3 ^ 16 * γ) ≤
          roosPhi a b θ := le_trans hcoef_983 hroos_lower_983
      have hlin2 : K * Real.log (m : ℝ) <
          1 / (1000000000000 * C3 ^ 16 * γ) := by
        have hdiv := (lt_div_iff₀ hγpos).mpr hlinear2
        have hEq : (1 / (1000000000000 * C3 ^ 16)) / γ =
            1 / (1000000000000 * C3 ^ 16 * γ) := by
          field_simp [ne_of_gt hC3pos, ne_of_gt hγpos]
        rwa [hEq] at hdiv
      linarith

theorem lemma_C4_minor_arc_gen
    (C3 η1 K : ℝ) (hC3 : 1 ≤ C3) (hη1_pos : 0 < η1) (hη1_lt : η1 < 1 / 2)
    (hK : 0 < K) :
    ∃ M0 : ℕ, ∀ (m : ℕ), M0 ≤ m →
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
        ∀ θ : ℝ, 1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2) ≤ |θ| → |θ| ≤ 1 / 2 →
          K * Real.log (m : ℝ) < roosPhi a b θ := by
  classical
  have hC3pos : 0 < C3 := lt_of_lt_of_le zero_lt_one hC3
  have hC3pow4 : 0 < C3 ^ 4 := pow_pos hC3pos 4
  have hC3pow8 : 0 < C3 ^ 8 := pow_pos hC3pos 8
  have hC3pow16 : 0 < C3 ^ 16 := pow_pos hC3pos 16
  have hη1sq_pos : 0 < η1 ^ 2 := pow_pos hη1_pos 2
  let s : ℝ := Real.sqrt (K / 10)
  have hK10_pos : 0 < K / 10 := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hK10_pos
  have hs_sq : s ^ 2 = K / 10 := Real.sq_sqrt hK10_pos.le
  obtain ⟨Mγsmall, hMγsmall⟩ :=
    exists_gamma_lt ((1 / (2560 * C3 ^ 4)) / s) (by
      apply div_pos
      · apply div_pos zero_lt_one
        exact mul_pos (by norm_num) hC3pow4
      · exact hs_pos)
  obtain ⟨Mγlin, hMγlin⟩ :=
    exists_gamma_lt_linear (393216 * C3 ^ 8 * s) (by
      exact mul_pos (mul_pos (by norm_num) hC3pow8) hs_pos)
  obtain ⟨Mlog1, hMlog1⟩ :=
    exists_log_mul_lt ((81 * η1 ^ 2 / (1600 * C3 ^ 4)) / (K / 10)) (by
      apply div_pos
      · apply div_pos
        · exact mul_pos (by norm_num) hη1sq_pos
        · exact mul_pos (by norm_num) hC3pow4
      · exact hK10_pos)
  obtain ⟨Mlog2, hMlog2⟩ :=
    exists_log_mul_lt (((1 / 20000000000 : ℝ) / C3 ^ 16) / (K / 10)) (by
      apply div_pos
      · apply div_pos (by norm_num)
        exact hC3pow16
      · exact hK10_pos)
  obtain ⟨Mlogγ, hMlogγ⟩ :=
    exists_log_gamma_mul_lt ((1 / (1000000000000 * C3 ^ 16)) / ((K / 10) * s)) (by
      apply div_pos
      · apply div_pos zero_lt_one
        exact mul_pos (by norm_num) hC3pow16
      · exact mul_pos hK10_pos hs_pos)
  obtain ⟨Mbasic, hMbasic⟩ :=
    exists_nat_gt (max (200 : ℝ) (32 * C3 ^ 2))
  let M0 : ℕ := Mbasic + Mγsmall + Mγlin + Mlog1 + Mlog2 + Mlogγ
  refine ⟨M0, ?_⟩
  intro m hmM
  have hMbasic_le : Mbasic ≤ M0 := by dsimp [M0]; omega
  have hMγsmall_le : Mγsmall ≤ M0 := by dsimp [M0]; omega
  have hMγlin_le : Mγlin ≤ M0 := by dsimp [M0]; omega
  have hMlog1_le : Mlog1 ≤ M0 := by dsimp [M0]; omega
  have hMlog2_le : Mlog2 ≤ M0 := by dsimp [M0]; omega
  have hMlogγ_le : Mlogγ ≤ M0 := by dsimp [M0]; omega
  have hm_basic : Mbasic ≤ m := le_trans hMbasic_le hmM
  have hm_γsmall : Mγsmall ≤ m := le_trans hMγsmall_le hmM
  have hm_γlin : Mγlin ≤ m := le_trans hMγlin_le hmM
  have hm_log1 : Mlog1 ≤ m := le_trans hMlog1_le hmM
  have hm_log2 : Mlog2 ≤ m := le_trans hMlog2_le hmM
  have hm_logγ : Mlogγ ≤ m := le_trans hMlogγ_le hmM
  intro a b ha_inj hb_inj ha_range hb_range ha_nonc hb_nonc θ hθ_low hθ_high
  have hbasic_cast : (Mbasic : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_basic
  have hmax_lt : max (200 : ℝ) (32 * C3 ^ 2) < (m : ℝ) := lt_of_lt_of_le hMbasic hbasic_cast
  have hm200R : (200 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hmax_lt
  have hmC3_lt : 32 * C3 ^ 2 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hmax_lt
  have hm200 : 200 ≤ m := by exact_mod_cast (le_of_lt hm200R)
  have hmC3 : 32 * C3 ^ 2 ≤ (m : ℝ) := le_of_lt hmC3_lt
  have hm_posR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let γ : ℝ := s * gamma m
  have hγpos : 0 < γ := mul_pos hs_pos (gamma_pos (by omega))
  have hγsq : γ ^ 2 = 16000 * K * (Real.log (m : ℝ) / (m : ℝ)) := by
    dsimp [γ]
    rw [mul_pow, hs_sq, gamma_sq_eq (by omega)]
    ring
  have hγsmall_m : γ < 1 / (2560 * C3 ^ 4) := by
    have h := mul_lt_mul_of_pos_left (hMγsmall m hm_γsmall) hs_pos
    have hsimp : s * ((1 / (2560 * C3 ^ 4)) / s) = 1 / (2560 * C3 ^ 4) := by
      field_simp [hs_pos.ne']
    rwa [hsimp] at h
  have hγlin_m : 393216 * C3 ^ 8 * γ < (m : ℝ) := by
    have h := hMγlin m hm_γlin
    have hEq : 393216 * C3 ^ 8 * s * gamma m = 393216 * C3 ^ 8 * γ := by dsimp [γ]; ring
    rwa [hEq] at h
  have hlog1_m : K * Real.log (m : ℝ) <
      (81 * η1 ^ 2 / (1600 * C3 ^ 4)) * (m : ℝ) := by
    have h := mul_lt_mul_of_pos_left (hMlog1 m hm_log1) hK10_pos
    have hL : (K / 10) * (10 * Real.log (m : ℝ)) = K * Real.log (m : ℝ) := by ring
    have hR : (K / 10) * (((81 * η1 ^ 2 / (1600 * C3 ^ 4)) / (K / 10)) * (m : ℝ)) =
        (81 * η1 ^ 2 / (1600 * C3 ^ 4)) * (m : ℝ) := by
      field_simp [hK10_pos.ne']
    rw [hL, hR] at h
    exact h
  have hlog2_m : K * Real.log (m : ℝ) <
      ((1 / 20000000000 : ℝ) / C3 ^ 16) * (m : ℝ) := by
    have h := mul_lt_mul_of_pos_left (hMlog2 m hm_log2) hK10_pos
    have hL : (K / 10) * (10 * Real.log (m : ℝ)) = K * Real.log (m : ℝ) := by ring
    have hR : (K / 10) * ((((1 / 20000000000 : ℝ) / C3 ^ 16) / (K / 10)) * (m : ℝ)) =
        ((1 / 20000000000 : ℝ) / C3 ^ 16) * (m : ℝ) := by
      field_simp [hK10_pos.ne']
    rw [hL, hR] at h
    exact h
  have hlogγ_m : K * Real.log (m : ℝ) * γ <
      1 / (1000000000000 * C3 ^ 16) := by
    have h := mul_lt_mul_of_pos_left (hMlogγ m hm_logγ) (mul_pos hK10_pos hs_pos)
    have hL : (K / 10 * s) * (10 * Real.log (m : ℝ) * gamma m) =
        K * Real.log (m : ℝ) * γ := by dsimp [γ]; ring
    have hR : (K / 10 * s) * ((1 / (1000000000000 * C3 ^ 16)) / ((K / 10) * s)) =
        1 / (1000000000000 * C3 ^ 16) := by
      field_simp [hK10_pos.ne', hs_pos.ne']
    rw [hL, hR] at h
    exact h
  have hlinear1_m : K * Real.log (m : ℝ) <
      (1 / 20000000000 : ℝ) * (m : ℝ) / C3 ^ 16 := by
    have hEq : ((1 / 20000000000 : ℝ) / C3 ^ 16) * (m : ℝ) =
        (1 / 20000000000 : ℝ) * (m : ℝ) / C3 ^ 16 := by ring
    rwa [hEq] at hlog2_m
  have hpos_case : ∀ θ : ℝ, 0 < θ →
      1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2) ≤ |θ| → |θ| ≤ 1 / 2 →
      K * Real.log (m : ℝ) < roosPhi a b θ := by
    intro θ hθpos hlow hhigh
    by_contra hnot
    have hPhi : roosPhi a b θ ≤ K * Real.log (m : ℝ) := le_of_not_gt hnot
    obtain ⟨iStar, J, hJ, hgoodJ⟩ := stepM1 hm200 a b θ K γ hK hγpos hγsq hPhi
    obtain ⟨d1, Kset, d2, q0, A0, hd1_pos, hd1_le, hK_ge, hKpair, hd2_pos, hd2_le,
      hq0_def, hq0_pos, hq0_le, hA0_def, happrox⟩ :=
      stepM2 hm200 C3 γ hC3 a b ha_inj hb_inj ha_range hb_range θ J hJ hgoodJ
    let rr : ℚ := (A0 : ℚ) / (q0 : ℚ)
    let a' : ℤ := rr.num
    let q : ℕ := rr.den
    let β : ℝ := θ - (a' : ℝ) / (q : ℝ)
    have hq_pos : 0 < q := rr.den_pos
    have hq_ge1 : 1 ≤ q := by omega
    have hrr_divInt : rr = Rat.divInt A0 q0 := by
      dsimp [rr]
      rw [Rat.intCast_div_eq_divInt]
    have hden_dvd : (q : ℤ) ∣ q0 := by
      have h := Rat.den_dvd A0 q0
      have hq_eq : ((Rat.divInt A0 q0).den : ℕ) = q := by
        dsimp [q]
        rw [← hrr_divInt]
      have h' : (((Rat.divInt A0 q0).den : ℕ) : ℤ) ∣ q0 := h
      rw [hq_eq] at h'
      exact h'
    have hq0_pos' : 0 < q0 := by omega
    have hq_le_q0_int : (q : ℤ) ≤ q0 := Int.le_of_dvd hq0_pos' hden_dvd
    have hq_le_q0 : (q : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast hq_le_q0_int
    have hq_le : (q : ℝ) ≤ 4 * C3 ^ 2 := le_trans hq_le_q0 hq0_le
    have hcop : Nat.Coprime a'.natAbs q := by
      simpa [a', q] using rr.reduced
    have hθ' : θ = (a' : ℝ) / (q : ℝ) + β := by
      dsimp [β]
      ring
    have hnumden : (a' : ℝ) / (q : ℝ) = (rr : ℝ) := by
      dsimp [a', q]
      exact_mod_cast Rat.num_div_den rr
    have hrr_real : (rr : ℝ) = (A0 : ℝ) / (q0 : ℝ) := by
      dsimp [rr]
      push_cast
      ring
    have havg : (a' : ℝ) / (q : ℝ) = (A0 : ℝ) / (q0 : ℝ) :=
      hnumden.trans hrr_real
    have hβ_abs : |β| ≤ 4 * γ := by
      have hβeq : β = θ - (A0 : ℝ) / (q0 : ℝ) := by
        dsimp [β]
        rw [havg]
      rw [hβeq]
      exact happrox
    have hβup : |β| ≤ 24 * C3 ^ 2 * γ / (m : ℝ) :=
      stepM3 hm200 C3 γ
        (by nlinarith [hmC3, sq_nonneg C3] : 30 * C3 ^ 2 ≤ (m : ℝ))
        hC3 hγpos hγsmall_m b hb_inj hb_range
        Kset hK_ge d1 hd1_pos hd1_le a' q hq_pos hq_le hcop θ β hθ'
        hβ_abs hKpair
    by_cases hβcase : |β| ≤ 1 / (10 * (q : ℝ) * C3 ^ 2 * (m : ℝ) ^ 2)
    · exact stepM4a hm200 C3 K hC3 η1 hη1_pos a b ha_range hb_range ha_nonc hb_nonc
        a' q hq_pos hq_le hcop θ β hθ' hβcase hlow hhigh hPhi hlog1_m
    · exact stepM4b hm200 C3 K γ hmC3 hC3 hγpos a b ha_inj hb_inj ha_range hb_range
        a' q hq_pos hq_le θ β hθ' (lt_of_not_ge hβcase) hβup hγlin_m
        hlinear1_m hlogγ_m hPhi
  rcases lt_trichotomy θ 0 with hneg | hzero | hpos
  · have hposθ : 0 < -θ := by linarith
    have hlow' : 1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2) ≤ |-θ| := by simpa using hθ_low
    have hhigh' : |-θ| ≤ 1 / 2 := by simpa using hθ_high
    have hroos : roosPhi a b θ = roosPhi a b (-θ) := by
      simpa using (roosPhi_neg a b (-θ))
    rw [hroos]
    exact hpos_case (-θ) hposθ hlow' hhigh'
  · exfalso
    have hLpos : 0 < 1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2) := by
      apply div_pos zero_lt_one
      exact mul_pos (mul_pos (by norm_num) (pow_pos hC3pos 2)) (pow_pos hm_posR 2)
    rw [hzero, abs_zero] at hθ_low
    linarith
  · exact hpos_case θ hpos hθ_low hθ_high

theorem lemma_C4_minor_arc
    (C3 η1 : ℝ) (hC3 : 1 ≤ C3) (hη1_pos : 0 < η1) (hη1_lt : η1 < 1 / 2) :
    ∃ M0 : ℕ, ∀ (m : ℕ), M0 ≤ m →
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
        ∀ θ : ℝ, 1 / (4 * C3 ^ 2 * (m : ℝ) ^ 2) ≤ |θ| → |θ| ≤ 1 / 2 →
          10 * Real.log (m : ℝ) < roosPhi a b θ :=
  lemma_C4_minor_arc_gen C3 η1 10 hC3 hη1_pos hη1_lt (by norm_num)

#print axioms sum_sq_distinct_int_ge
#print axioms lemma_C4_minor_arc

end

end PermAnticoncentration
