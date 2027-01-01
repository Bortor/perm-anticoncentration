module

public import PermAnticoncentration.Defs

@[expose] public section

open scoped BigOperators
open scoped Classical

set_option maxHeartbeats 4000000

namespace PermAnticoncentration

noncomputable section

private lemma int_eq_zero_of_abs_lt_of_dvd {B z : ℤ} (hB : 0 < B)
    (hdvd : B ∣ z) (hz : |z| < B) : z = 0 := by
  rcases hdvd with ⟨c, rfl⟩
  rw [abs_mul, abs_of_pos hB] at hz
  by_contra h
  have hc : c ≠ 0 := by
    intro hc
    apply h
    simp [hc]
  have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hc
  have hc0 : 0 ≤ |c| := abs_nonneg c
  nlinarith

private lemma int_eq_zero_of_sum_pow_eq_zero {d : ℕ} (B : ℤ) (hB : 0 < B)
    (δ : Fin d → ℤ) (hbound : ∀ i, |δ i| < B)
    (hsum : ∑ i : Fin d, δ i * B ^ i.1 = 0) : ∀ i, δ i = 0 := by
  induction d with
  | zero =>
      intro i
      exact Fin.elim0 i
  | succ d ih =>
      rw [Fin.sum_univ_succ] at hsum
      have hfac : (∑ i : Fin d, δ i.succ * B ^ (i.succ).1) =
          B * (∑ i : Fin d, δ i.succ * B ^ i.1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.val_succ, pow_succ]
        ring
      rw [hfac] at hsum
      simp only [Fin.val_zero, pow_zero, mul_one] at hsum
      have hδ0 : δ 0 = 0 := by
        have hdvd : B ∣ δ 0 := by
          refine ⟨-(∑ i : Fin d, δ i.succ * B ^ i.1), ?_⟩
          linarith
        exact int_eq_zero_of_abs_lt_of_dvd hB hdvd (hbound 0)
      have hrest : (∑ i : Fin d, δ i.succ * B ^ i.1) = 0 := by
        rw [hδ0, zero_add] at hsum
        exact (mul_eq_zero.mp hsum).resolve_left (ne_of_gt hB)
      have hsucc : ∀ i : Fin d, δ i.succ = 0 :=
        ih (fun i => δ i.succ) (fun i => hbound i.succ) hrest
      intro i
      refine Fin.cases ?_ ?_ i
      · exact hδ0
      · intro j
        exact hsucc j

private lemma multiset_sum_abs_le_card_mul (s : Multiset ℤ) (M : ℤ)
    (h : ∀ a ∈ s, |a| ≤ M) : |s.sum| ≤ (s.card : ℤ) * M := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.sum_cons, Multiset.card_cons]
      have h1 : |a + s.sum| ≤ |a| + |s.sum| := abs_add_le _ _
      have h2 : |a| ≤ M := h a (by simp)
      have h3 : |s.sum| ≤ (s.card : ℤ) * M := ih (fun x hx => h x (by simp [hx]))
      have hcast : ((s.card + 1 : ℕ) : ℤ) = (s.card : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      nlinarith [h1, h2, h3]

private lemma int_cast_multiset_sum_rat (s : Multiset ℤ) :
    ((s.sum : ℤ) : ℚ) = (s.map (fun z : ℤ => (z : ℚ))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp [Multiset.sum_cons, ih]

private lemma multiset_sum_map_div_rat (s : Multiset ℤ) (D : ℚ) :
    (s.map (fun z : ℤ => (z : ℚ) / D)).sum = ((s.map (fun z : ℤ => (z : ℚ))).sum) / D := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp [Multiset.sum_cons, ih, add_div]

private lemma multiset_sum_map_div_eq (s : Multiset ℝ) (f : ℝ → ℤ) (D : ℚ) :
    (s.map (fun x => ((f x : ℚ) / D))).sum = (((s.map f).sum : ℤ) : ℚ) / D := by
  have hmap : (s.map (fun x => ((f x : ℚ) / D))) =
      (s.map f).map (fun z : ℤ => (z : ℚ) / D) := by
    rw [Multiset.map_map]
    rfl
  rw [hmap, multiset_sum_map_div_rat]
  rw [← int_cast_multiset_sum_rat]

theorem tao_vu_freiman_iso_Z (V : Finset ℝ) (K : ℕ) :
    ∃ φ : ℝ → ℤ,
      φ 0 = 0 ∧
      ∀ (s1 s2 : Multiset ℝ),
        (∀ x ∈ s1, x ∈ V) → (∀ x ∈ s2, x ∈ V) →
        s1.card ≤ K → s2.card ≤ K →
        (s1.sum = s2.sum ↔ (s1.map φ).sum = (s2.map φ).sum) := by
  classical
  let W : Submodule ℚ ℝ := Submodule.span ℚ (V : Set ℝ)
  haveI hfin : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ V.finite_toSet
  let d : ℕ := Module.finrank ℚ W
  let b : Module.Basis (Fin d) ℚ W := Module.finBasis ℚ W
  let f : W →ₗ[ℚ] (Fin d →₀ ℚ) := b.repr.toLinearMap
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := W) f
  have hL_apply : ∀ (x : ℝ) (hx : x ∈ W), L x = b.repr ⟨x, hx⟩ := by
    intro x hx
    have hx' := congrArg (fun g : W →ₗ[ℚ] (Fin d →₀ ℚ) => g ⟨x, hx⟩) hL
    simpa [f] using hx'
  let D : ℕ := ∏ x ∈ V, ∏ i : Fin d, (L x i).den
  have hDpos : 0 < D := by
    apply Finset.prod_pos
    intro x _
    apply Finset.prod_pos
    intro i _
    exact (L x i).den_pos
  have hD_dvd : ∀ x ∈ V, ∀ i : Fin d, (L x i).den ∣ D := by
    intro x hx i
    have hxprod : (∏ j : Fin d, (L x j).den) ∣ D :=
      Finset.dvd_prod_of_mem (fun y => ∏ j : Fin d, (L y j).den) hx
    exact dvd_trans (Finset.dvd_prod_of_mem (fun j : Fin d => (L x j).den)
      (Finset.mem_univ i)) hxprod
  let c : ℝ → Fin d → ℤ := fun x i => ((D : ℚ) * L x i).num
  have hc_spec : ∀ x ∈ V, ∀ i : Fin d, ((c x i : ℚ) / (D : ℚ)) = L x i := by
    intro x hx i
    let q : ℚ := L x i
    have hqden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    let k : ℕ := D / q.den
    have hDcast : (D : ℚ) = (k : ℚ) * (q.den : ℚ) := by
      have hdiv : q.den ∣ D := hD_dvd x hx i
      dsimp [k]
      rw [← Nat.cast_mul, Nat.div_mul_cancel hdiv]
    have hdivcast : (D : ℚ) / (q.den : ℚ) = (k : ℚ) := by
      rw [div_eq_iff hqden]
      exact hDcast
    have hDq : (D : ℚ) * q = (((k : ℤ) * q.num : ℤ) : ℚ) := by
      calc
        (D : ℚ) * q = (D : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [Rat.num_div_den q]
        _ = ((D : ℚ) / (q.den : ℚ)) * (q.num : ℚ) := by ring
        _ = (k : ℚ) * (q.num : ℚ) := by rw [hdivcast]
        _ = (((k : ℤ) * q.num : ℤ) : ℚ) := by push_cast; ring
    have hden1 : ((D : ℚ) * q).den = 1 := by
      rw [hDq, Rat.den_intCast]
    have hc_eq : (c x i : ℚ) = (D : ℚ) * q := by
      have h := Rat.coe_int_num_of_den_eq_one hden1
      dsimp [c, q]
      exact h
    rw [hc_eq]
    have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hDpos)
    field_simp [hDne]
    rfl
  let M : ℕ := max 1 (∑ x ∈ V, ∑ i : Fin d, (c x i).natAbs)
  let B : ℤ := 2 * (K : ℤ) * (M : ℤ) + 3
  have hM0 : 0 ≤ (M : ℤ) := by positivity
  have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast le_max_left 1 _
  have hBpos : 0 < B := by
    dsimp [B]
    have hK0 : (0 : ℤ) ≤ (K : ℤ) := by positivity
    nlinarith
  have hM_le : ∀ x ∈ V, ∀ i : Fin d, (c x i).natAbs ≤ M := by
    intro x hx i
    have h1 : (c x i).natAbs ≤ ∑ j : Fin d, (c x j).natAbs :=
      Finset.single_le_sum (f := fun j : Fin d => (c x j).natAbs)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : (∑ j : Fin d, (c x j).natAbs) ≤
        ∑ y ∈ V, ∑ j : Fin d, (c y j).natAbs :=
      Finset.single_le_sum (f := fun y => ∑ j : Fin d, (c y j).natAbs)
        (fun y _ => Nat.zero_le _) hx
    exact (h1.trans h2).trans (le_max_right _ _)
  have hM_le_int : ∀ x ∈ V, ∀ i : Fin d, |c x i| ≤ (M : ℤ) := by
    intro x hx i
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hM_le x hx i
  let φ : ℝ → ℤ := fun x => ∑ i : Fin d, c x i * B ^ i.1
  have hphi_sum : ∀ s : Multiset ℝ,
      (s.map φ).sum = ∑ i : Fin d, (s.map fun x => c x i).sum * B ^ i.1 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, ih]
        change (∑ i : Fin d, c x i * B ^ i.1) +
            (∑ i : Fin d, (s.map fun y => c y i).sum * B ^ i.1) =
          ∑ i : Fin d, (c x i + (s.map fun y => c y i).sum) * B ^ i.1
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [add_mul]
  have hL_map : ∀ s : Multiset ℝ, L s.sum = (s.map L).sum := by
    intro s
    simpa using L.toAddMonoidHom.map_multiset_sum s
  have hcoeff_sum : ∀ (s : Multiset ℝ) (i : Fin d),
      ((s.map L).sum) i = (s.map fun x => L x i).sum := by
    intro s i
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
        simp [Multiset.map_cons, Multiset.sum_cons, ih, Finsupp.add_apply]
  have hmem_W : ∀ (s : Multiset ℝ), (∀ x ∈ s, x ∈ V) → s.sum ∈ W := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp [W]
    | cons x s ih =>
        rw [Multiset.sum_cons]
        have hxW : x ∈ W := Submodule.subset_span (by
          exact (Finset.mem_coe).mpr (hs x (by simp)))
        exact W.add_mem hxW (ih (fun y hy => hs y (by simp [hy])))
  have hinj : ∀ x ∈ W, ∀ y ∈ W, L x = L y → x = y := by
    intro x hx y hy hxy
    have hrepr : b.repr ⟨x, hx⟩ = b.repr ⟨y, hy⟩ := by
      rw [← hL_apply x hx, ← hL_apply y hy]
      exact hxy
    have hsub : (⟨x, hx⟩ : W) = ⟨y, hy⟩ := by
      have := congrArg (fun z => b.repr.symm z) hrepr
      simpa using this
    exact congrArg Subtype.val hsub
  refine ⟨φ, ?_, ?_⟩
  · simp [φ, c]
  · intro s1 s2 h1V h2V hcard1 hcard2
    constructor
    · intro hsum
      have hLsum : L s1.sum = L s2.sum := by rw [hsum]
      have hcoef : ∀ i : Fin d,
          (s1.map fun x => c x i).sum = (s2.map fun x => c x i).sum := by
        intro i
        have hLi : ((s1.map L).sum) i = ((s2.map L).sum) i := by
          rw [← hL_map s1, ← hL_map s2]
          exact congrArg (fun z : Fin d →₀ ℚ => z i) hLsum
        rw [hcoeff_sum s1 i, hcoeff_sum s2 i] at hLi
        let g : ℝ → ℚ := fun x => (c x i : ℚ) / (D : ℚ)
        have hgmap1 : (s1.map fun x => L x i) = s1.map g := by
          apply Multiset.map_congr rfl
          intro x hx
          exact (hc_spec x (h1V x hx) i).symm
        have hgmap2 : (s2.map fun x => L x i) = s2.map g := by
          apply Multiset.map_congr rfl
          intro x hx
          exact (hc_spec x (h2V x hx) i).symm
        rw [hgmap1, hgmap2] at hLi
        have hsum_g1 : (s1.map g).sum =
            (((s1.map fun x => c x i).sum : ℤ) : ℚ) / (D : ℚ) := by
          dsimp [g]
          exact multiset_sum_map_div_eq s1 (fun x => c x i) (D : ℚ)
        have hsum_g2 : (s2.map g).sum =
            (((s2.map fun x => c x i).sum : ℤ) : ℚ) / (D : ℚ) := by
          dsimp [g]
          exact multiset_sum_map_div_eq s2 (fun x => c x i) (D : ℚ)
        rw [hsum_g1, hsum_g2] at hLi
        have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hDpos)
        have hrat : (((s1.map fun x => c x i).sum : ℤ) : ℚ) =
            (((s2.map fun x => c x i).sum : ℤ) : ℚ) := by
          exact (div_left_inj' hDne).mp hLi
        exact Int.cast_injective hrat
      rw [hphi_sum s1, hphi_sum s2]
      apply Finset.sum_congr rfl
      intro i _
      rw [hcoef i]
    · intro hphi_eq
      let δ : Fin d → ℤ := fun i =>
        (s1.map fun x => c x i).sum - (s2.map fun x => c x i).sum
      have hδsum : ∑ i : Fin d, δ i * B ^ i.1 = 0 := by
        have h := hphi_eq
        rw [hphi_sum s1, hphi_sum s2] at h
        calc
          (∑ i : Fin d, δ i * B ^ i.1)
              = ∑ i : Fin d,
                  ((s1.map fun x => c x i).sum * B ^ i.1 -
                    (s2.map fun x => c x i).sum * B ^ i.1) := by
                apply Finset.sum_congr rfl
                intro i _
                dsimp [δ]
                rw [sub_mul]
          _ = (∑ i : Fin d, (s1.map fun x => c x i).sum * B ^ i.1) -
                (∑ i : Fin d, (s2.map fun x => c x i).sum * B ^ i.1) :=
                by rw [Finset.sum_sub_distrib]
          _ = 0 := by rw [h, sub_self]
      have hbound : ∀ i : Fin d, |δ i| < B := by
        intro i
        have hA : |(s1.map fun x => c x i).sum| ≤ (K : ℤ) * (M : ℤ) := by
          have hterm : ∀ a ∈ s1.map (fun x => c x i), |a| ≤ (M : ℤ) := by
            intro a ha
            rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
            exact hM_le_int x (h1V x hx) i
          have hle := multiset_sum_abs_le_card_mul (s1.map fun x => c x i)
            (M : ℤ) hterm
          have hcardZ : (s1.card : ℤ) ≤ (K : ℤ) := by exact_mod_cast hcard1
          have hcard0 : (0 : ℤ) ≤ (s1.card : ℤ) := by positivity
          have hmul : (s1.card : ℤ) * (M : ℤ) ≤ (K : ℤ) * (M : ℤ) := by
            exact mul_le_mul_of_nonneg_right hcardZ hM0
          calc
            |(s1.map fun x => c x i).sum| ≤ ((s1.map fun x => c x i).card : ℤ) * (M : ℤ) := hle
            _ = (s1.card : ℤ) * (M : ℤ) := by simp
            _ ≤ (K : ℤ) * (M : ℤ) := hmul
        have hC : |(s2.map fun x => c x i).sum| ≤ (K : ℤ) * (M : ℤ) := by
          have hterm : ∀ a ∈ s2.map (fun x => c x i), |a| ≤ (M : ℤ) := by
            intro a ha
            rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
            exact hM_le_int x (h2V x hx) i
          have hle := multiset_sum_abs_le_card_mul (s2.map fun x => c x i)
            (M : ℤ) hterm
          have hcardZ : (s2.card : ℤ) ≤ (K : ℤ) := by exact_mod_cast hcard2
          have hcard0 : (0 : ℤ) ≤ (s2.card : ℤ) := by positivity
          have hmul : (s2.card : ℤ) * (M : ℤ) ≤ (K : ℤ) * (M : ℤ) := by
            exact mul_le_mul_of_nonneg_right hcardZ hM0
          calc
            |(s2.map fun x => c x i).sum| ≤ ((s2.map fun x => c x i).card : ℤ) * (M : ℤ) := hle
            _ = (s2.card : ℤ) * (M : ℤ) := by simp
            _ ≤ (K : ℤ) * (M : ℤ) := hmul
        have htri : |δ i| ≤ |(s1.map fun x => c x i).sum| +
            |(s2.map fun x => c x i).sum| := by
          dsimp [δ]
          calc
            |(s1.map fun x => c x i).sum - (s2.map fun x => c x i).sum|
                = |(s1.map fun x => c x i).sum + (-(s2.map fun x => c x i).sum)| := by
                  rw [sub_eq_add_neg]
            _ ≤ |(s1.map fun x => c x i).sum| + |-(s2.map fun x => c x i).sum| :=
                  abs_add_le _ _
            _ = |(s1.map fun x => c x i).sum| + |(s2.map fun x => c x i).sum| := by rw [abs_neg]
        dsimp [B]
        linarith
      have hδzero : ∀ i, δ i = 0 :=
        int_eq_zero_of_sum_pow_eq_zero B hBpos δ hbound hδsum
      have hcoef : ∀ i : Fin d,
          (s1.map fun x => c x i).sum = (s2.map fun x => c x i).sum := by
        intro i
        exact sub_eq_zero.mp (hδzero i)
      have hL_eq : L s1.sum = L s2.sum := by
        ext i
        rw [hL_map s1, hL_map s2, hcoeff_sum s1 i, hcoeff_sum s2 i]
        have hmapL : ∀ (s : Multiset ℝ), (∀ x ∈ s, x ∈ V) →
          (s.map fun x => L x i).sum = (((s.map fun x => c x i).sum : ℤ) : ℚ) / (D : ℚ) := by
          intro s hs
          have hmap : (s.map fun x => L x i) =
              s.map (fun x => (c x i : ℚ) / (D : ℚ)) := by
            apply Multiset.map_congr rfl
            intro x hx
            exact (hc_spec x (hs x hx) i).symm
          rw [hmap]
          exact multiset_sum_map_div_eq s (fun x => c x i) (D : ℚ)
        rw [hmapL s1 h1V, hmapL s2 h2V]
        rw [hcoef i]
      exact hinj s1.sum (hmem_W s1 h1V) s2.sum (hmem_W s2 h2V) hL_eq
end

end PermAnticoncentration
