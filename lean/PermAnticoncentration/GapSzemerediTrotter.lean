module

public import PermAnticoncentration.Defs
public import PaperLib.Geometry.Incidence.PointLine.SzemerediTrotter

@[expose] public section

open scoped BigOperators Classical Pointwise Affine

namespace PermAnticoncentration

noncomputable section

/-- The affine line `y = b * x + q` in `ℝ × ℝ`, constructed as the affine span of `(0, q)` and `(1, b + q)`. -/
def slopeLine (b q : ℝ) : AffineSubspace ℝ (ℝ × ℝ) :=
  line[ℝ, ((0 : ℝ), q), ((1 : ℝ), b + q)]

lemma isLine_slopeLine (b q : ℝ) : (slopeLine b q).IsLine := by
  rw [AffineSubspace.isLine_iff_exists_ne_eq_affineSpan]
  refine ⟨((0 : ℝ), q), ((1 : ℝ), b + q), ?_, rfl⟩
  intro h
  have h0 : (0 : ℝ) = 1 := congrArg Prod.fst h
  norm_num at h0

lemma mem_slopeLine_iff (b q x y : ℝ) :
    (x, y) ∈ slopeLine b q ↔ y = b * x + q := by
  constructor
  · intro hp
    have hdir := AffineSubspace.vsub_mem_direction hp
      (left_mem_affineSpan_pair ℝ ((0 : ℝ), q) ((1 : ℝ), b + q))
    rw [slopeLine, direction_affineSpan, vectorSpan_pair] at hdir
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdir
    have h1 := congrArg Prod.fst ht
    have h2 := congrArg Prod.snd ht
    simp only [vsub_eq_sub, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul] at h1 h2
    have ht' : t = -x := by linarith
    rw [ht'] at h2
    linarith
  · intro hy
    have hsub : ((x, y) : ℝ × ℝ) -ᵥ ((0 : ℝ), q) =
        (-x) • (((0 : ℝ), q) -ᵥ ((1 : ℝ), b + q)) := by
      ext <;> simp [vsub_eq_sub, hy] <;> ring
    rw [slopeLine, ← AffineSubspace.vsub_right_mem_direction_iff_mem
      (left_mem_affineSpan_pair ℝ ((0 : ℝ), q) ((1 : ℝ), b + q)) (x, y),
      direction_affineSpan, vectorSpan_pair, hsub]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

lemma slopeLine_injective : Function.Injective (fun p : ℝ × ℝ => slopeLine p.1 p.2) := by
  intro ⟨b₁, q₁⟩ ⟨b₂, q₂⟩ h
  dsimp only at h
  have h0 : ((0 : ℝ), q₁) ∈ slopeLine b₂ q₂ := by
    rw [← h]
    exact (mem_slopeLine_iff b₁ q₁ 0 q₁).mpr (by ring)
  have hq : q₁ = q₂ := by
    have := (mem_slopeLine_iff b₂ q₂ 0 q₁).mp h0
    linarith
  have h1 : ((1 : ℝ), b₁ + q₁) ∈ slopeLine b₂ q₂ := by
    rw [← h]
    exact (mem_slopeLine_iff b₁ q₁ 1 (b₁ + q₁)).mpr (by ring)
  have hb : b₁ = b₂ := by
    have := (mem_slopeLine_iff b₂ q₂ 1 (b₁ + q₁)).mp h1
    linarith
  exact Prod.ext hb hq

/-- Doubling bound for a proper symmetric GAP: `|Q + Q| ≤ 2 ^ r * |Q|`. -/
lemma properSymGAP_add_card_le {r : ℕ} (Q : ProperSymGAP r) :
    (Q.toFinset + Q.toFinset).card ≤ 2 ^ r * Q.toFinset.card := by
  let B : Finset (Fin r → ℤ) :=
    Fintype.piFinset fun t : Fin r => Finset.Icc (-(2 * (Q.lim t : ℤ))) (2 * (Q.lim t : ℤ))
  have hsub : Q.toFinset + Q.toFinset ⊆
      B.image (fun m : Fin r → ℤ => ∑ t : Fin r, (m t : ℝ) * Q.gen t) := by
    intro z hz
    rcases Finset.mem_add.mp hz with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    obtain ⟨m₁, hm₁, rfl⟩ := (Q.mem_iff y₁).mp hy₁
    obtain ⟨m₂, hm₂, rfl⟩ := (Q.mem_iff y₂).mp hy₂
    refine Finset.mem_image.mpr ⟨fun t => m₁ t + m₂ t, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro t
      rw [Finset.mem_Icc]
      have h1 := abs_le.mp (hm₁ t)
      have h2 := abs_le.mp (hm₂ t)
      constructor <;> linarith
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      push_cast
      ring
  have hcard_le : (Q.toFinset + Q.toFinset).card ≤ B.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hBcard : B.card = ∏ t : Fin r, (4 * Q.lim t + 1) := by
    dsimp [B]
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Int.card_Icc]
    omega
  have hprod_le : ∏ t : Fin r, (4 * Q.lim t + 1) ≤ ∏ t : Fin r, (2 * (2 * Q.lim t + 1)) := by
    refine Finset.prod_le_prod' fun t _ => ?_
    omega
  have hprod_eq : ∏ t : Fin r, (2 * (2 * Q.lim t + 1)) = 2 ^ r * ∏ t : Fin r, (2 * Q.lim t + 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc (Q.toFinset + Q.toFinset).card
      ≤ B.card := hcard_le
    _ = ∏ t : Fin r, (4 * Q.lim t + 1) := hBcard
    _ ≤ ∏ t : Fin r, (2 * (2 * Q.lim t + 1)) := hprod_le
    _ = 2 ^ r * ∏ t : Fin r, (2 * Q.lim t + 1) := hprod_eq
    _ = 2 ^ r * Q.toFinset.card := by rw [Q.card_eq]

/-- **10-line Elekes + Szemerédi–Trotter lower bound for a GAP covering dense difference products**:
if a rank-`r` proper symmetric GAP `Q` covers at least `c * n^4` quadruples `(w i - w j) * (v k - v l)`
for injective `w, v : Fin n → ℝ`, then for `n ≥ 2 * (4 * 2^r + 1) / c`,
`|Q| ≥ (c ^ 3 / (512 * 4 ^ r)) * n ^ 2`.
Replaces `rnr15_prop4` (and Guth–Katz) with a stronger, log-free, pure-3-axiom bound. -/
theorem gap_card_lower_bound_szemeredi_trotter
    {r n : ℕ} (Q : ProperSymGAP r) (w v : Fin n → ℝ)
    (hw : Function.Injective w) (hv : Function.Injective v)
    {c : ℝ} (hc : 0 < c)
    (hdense : c * (n : ℝ) ^ 4 ≤ (quadCount w v Q.toFinset : ℝ))
    (hn_large : 2 * (4 * (2 : ℝ) ^ r + 1) / c ≤ (n : ℝ)) :
    (c ^ 3 / (512 * (4 : ℝ) ^ r)) * (n : ℝ) ^ 2 ≤ (Q.toFinset.card : ℝ) := by
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by
    have hpos : (0 : ℝ) < 2 * (4 * (2 : ℝ) ^ r + 1) / c := by positivity
    linarith
  have hn_pos : 0 < n := by exact_mod_cast hn_pos_real
  -- Step 1: Averaging over `(j₀, l₀)` to get a dense shifted product set `E ⊆ A × B`.
  have hquad_sum :
      quadCount w v Q.toFinset =
        ∑ p : Fin n × Fin n,
          (Finset.univ.filter fun q : Fin n × Fin n =>
            (w q.1 - w p.1) * (v q.2 - v p.2) ∈ Q.toFinset).card := by
    unfold quadCount quadProd
    let e : (Fin n × Fin n × Fin n × Fin n) ≃ (Fin n × Fin n) × (Fin n × Fin n) :=
      { toFun := fun q => ((q.2.1, q.2.2.2), (q.1, q.2.2.1))
        invFun := fun p => (p.2.1, p.1.1, p.2.2, p.1.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [← Finset.card_map e.toEmbedding]
    have hmap :
        (Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
          (w q.1 - w q.2.1) * (v q.2.2.1 - v q.2.2.2) ∈ Q.toFinset).map e.toEmbedding =
        ((Finset.univ : Finset (Fin n × Fin n)).sigma
          (fun p : Fin n × Fin n => Finset.univ.filter fun q : Fin n × Fin n =>
            (w q.1 - w p.1) * (v q.2 - v p.2) ∈ Q.toFinset)).map
          ⟨fun x => (x.1, x.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
            cases h; rfl⟩ := by
      ext ⟨p, q⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma,
        Function.Embedding.coeFn_mk, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨i, j, k, l⟩, hmem, heq⟩
        have hp : (j, l) = p := congrArg Prod.fst heq
        have hq : (i, k) = q := congrArg Prod.snd heq
        subst hp; subst hq
        exact ⟨⟨(j, l), (i, k)⟩, hmem, rfl⟩
      · rintro ⟨⟨p', q'⟩, hmem, heq⟩
        have hp : p' = p := congrArg Prod.fst heq
        have hq : q' = q := congrArg Prod.snd heq
        subst hp; subst hq
        exact ⟨(q'.1, p'.1, q'.2, p'.2), hmem, rfl⟩
    rw [hmap, Finset.card_map, Finset.card_sigma]
  have havg_exists : ∃ p₀ : Fin n × Fin n,
      c * (n : ℝ) ^ 2 ≤
        ((Finset.univ.filter fun q : Fin n × Fin n =>
          (w q.1 - w p₀.1) * (v q.2 - v p₀.2) ∈ Q.toFinset).card : ℝ) := by
    by_contra hnot
    push_neg at hnot
    have hsum_lt :
        (∑ p : Fin n × Fin n,
          ((Finset.univ.filter fun q : Fin n × Fin n =>
            (w q.1 - w p.1) * (v q.2 - v p.2) ∈ Q.toFinset).card : ℝ)) <
        ∑ _p : Fin n × Fin n, c * (n : ℝ) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn_pos⟩, ⟨0, hn_pos⟩)⟩)
        (fun p _ => hnot p)
    have hcast : (quadCount w v Q.toFinset : ℝ) =
        ∑ p : Fin n × Fin n,
          ((Finset.univ.filter fun q : Fin n × Fin n =>
            (w q.1 - w p.1) * (v q.2 - v p.2) ∈ Q.toFinset).card : ℝ) := by
      rw [hquad_sum]; push_cast; rfl
    have hrhs : ∑ _p : Fin n × Fin n, c * (n : ℝ) ^ 2 = c * (n : ℝ) ^ 4 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    linarith
  obtain ⟨⟨j₀, l₀⟩, hE_card⟩ := havg_exists
  -- Step 2: Construct `A`, `B`, `E ⊆ A ×ˢ B`, points `P = A ×ˢ (Q + Q)`, lines `L = slopeLine '' (B ×ˢ Q)`.
  let A : Finset ℝ := Finset.univ.image (fun i : Fin n => w i - w j₀)
  let B : Finset ℝ := Finset.univ.image (fun k : Fin n => v k - v l₀)
  have hA_card : A.card = n := by
    rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => hw (by linarith)), Finset.card_univ, Fintype.card_fin]
  have hB_card : B.card = n := by
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h => hv (by linarith)), Finset.card_univ, Fintype.card_fin]
  let E : Finset (ℝ × ℝ) := (A ×ˢ B).filter (fun p => p.1 * p.2 ∈ Q.toFinset)
  have hE_ge : c * (n : ℝ) ^ 2 ≤ (E.card : ℝ) := by
    let f : Fin n × Fin n → ℝ × ℝ := fun q => (w q.1 - w j₀, v q.2 - v l₀)
    have hf_inj : Function.Injective f := fun ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (hw (by linarith)) (hv (by linarith))
    have hsub : (Finset.univ.filter fun q : Fin n × Fin n =>
        (w q.1 - w j₀) * (v q.2 - v l₀) ∈ Q.toFinset).image f ⊆ E := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
              Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, hq.2⟩
    have hle : (Finset.univ.filter fun q : Fin n × Fin n =>
        (w q.1 - w j₀) * (v q.2 - v l₀) ∈ Q.toFinset).card ≤ E.card := by
      rw [← Finset.card_image_of_injective _ hf_inj]
      exact Finset.card_le_card hsub
    exact hE_card.trans (by exact_mod_cast hle)
  have hQ_pos : 0 < Q.toFinset.card := by
    have hE_pos : 0 < E.card := by
      have : (0 : ℝ) < (E.card : ℝ) := lt_of_lt_of_le (by positivity) hE_ge
      exact_mod_cast this
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hE_pos
    exact Finset.card_pos.mpr ⟨p.1 * p.2, (Finset.mem_filter.mp hp).2⟩
  have hQ_pos_real : (0 : ℝ) < (Q.toFinset.card : ℝ) := by exact_mod_cast hQ_pos
  -- Points `P = A ×ˢ (Q + Q)` and lines `L = {slopeLine b q : b ∈ B, q ∈ Q}` in `ℝ × ℝ`.
  let P : Finset (ℝ × ℝ) := A ×ˢ (Q.toFinset + Q.toFinset)
  let L : Finset (AffineSubspace ℝ (ℝ × ℝ)) := (B ×ˢ Q.toFinset).image (fun p => slopeLine p.1 p.2)
  have hP_card_le : (P.card : ℝ) ≤ (2 : ℝ) ^ r * (n : ℝ) * (Q.toFinset.card : ℝ) := by
    have hnat : P.card ≤ n * (2 ^ r * Q.toFinset.card) := by
      dsimp [P]
      rw [Finset.card_product, hA_card]
      exact Nat.mul_le_mul_left n (properSymGAP_add_card_le Q)
    have hreal : (P.card : ℝ) ≤ (n : ℝ) * ((2 : ℝ) ^ r * (Q.toFinset.card : ℝ)) := by
      exact_mod_cast hnat
    linarith
  have hL_card : (L.card : ℝ) = (n : ℝ) * (Q.toFinset.card : ℝ) := by
    dsimp [L]
    rw [Finset.card_image_of_injective _ slopeLine_injective, Finset.card_product, hB_card]
    push_cast; rfl
  have hL_lines : ∀ ℓ ∈ L, ℓ.IsLine := by
    intro ℓ hℓ
    rcases Finset.mem_image.mp hℓ with ⟨⟨b, q⟩, _, rfl⟩
    exact isLine_slopeLine b q
  -- Step 3: Incidence lower bound `|E| * |Q| ≤ incidences P L`.
  have hinc_ge : (E.card : ℝ) * (Q.toFinset.card : ℝ) ≤ (AffineSubspace.incidences P L : ℝ) := by
    rw [AffineSubspace.incidences_eq_card_filter_product]
    let g : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × AffineSubspace ℝ (ℝ × ℝ) :=
      fun ⟨⟨a, b⟩, q⟩ => ((a, a * b + q), slopeLine b q)
    have hg_inj : Function.Injective g := by
      intro ⟨⟨a₁, b₁⟩, q₁⟩ ⟨⟨a₂, b₂⟩, q₂⟩ h
      have hp := congrArg Prod.fst h
      have hl := congrArg Prod.snd h
      have ha : a₁ = a₂ := congrArg Prod.fst hp
      have hbq := slopeLine_injective
        (show (fun p : ℝ × ℝ => slopeLine p.1 p.2) (b₁, q₁) =
              (fun p : ℝ × ℝ => slopeLine p.1 p.2) (b₂, q₂) from hl)
      rcases Prod.mk.inj hbq with ⟨hb, hq⟩
      exact Prod.ext (Prod.ext ha hb) hq
    have hsub : (E ×ˢ Q.toFinset).image g ⊆ (P ×ˢ L).filter (fun x => x.1 ∈ x.2) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨⟨a, b⟩, q⟩, hmem, rfl⟩
      rw [Finset.mem_product] at hmem
      rcases hmem with ⟨hE_mem, hq_mem⟩
      rw [Finset.mem_filter, Finset.mem_product] at hE_mem
      rcases hE_mem with ⟨⟨haA, hbB⟩, habQ⟩
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_product.mpr ⟨haA, Finset.add_mem_add habQ hq_mem⟩
      · exact Finset.mem_image.mpr ⟨(b, q), Finset.mem_product.mpr ⟨hbB, hq_mem⟩, rfl⟩
      · exact (mem_slopeLine_iff b q a (a * b + q)).mpr (by ring)
    have hnat : E.card * Q.toFinset.card ≤ ((P ×ˢ L).filter (fun x => x.1 ∈ x.2)).card := by
      rw [← Finset.card_product, ← Finset.card_image_of_injective _ hg_inj]
      exact Finset.card_le_card hsub
    exact_mod_cast hnat
  -- Step 4: Apply Szemerédi–Trotter (`PaperLib`) and solve for `|Q|`.
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hST := AffineSubspace.incidences_le_szemerediTrotter hdim P hL_lines
  have hinc_chain :
      c * (n : ℝ) ^ 2 * (Q.toFinset.card : ℝ) ≤
        4 * ((2 : ℝ) ^ r * (n : ℝ) * (Q.toFinset.card : ℝ)) ^ ((2 : ℝ) / 3) *
            ((n : ℝ) * (Q.toFinset.card : ℝ)) ^ ((2 : ℝ) / 3) +
          (4 * (2 : ℝ) ^ r + 1) * (n : ℝ) * (Q.toFinset.card : ℝ) := by
    have hP_rpow : (P.card : ℝ) ^ ((2 : ℝ) / 3) ≤
        ((2 : ℝ) ^ r * (n : ℝ) * (Q.toFinset.card : ℝ)) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hP_card_le (by norm_num)
    have h1 : c * (n : ℝ) ^ 2 * (Q.toFinset.card : ℝ) ≤ (E.card : ℝ) * (Q.toFinset.card : ℝ) :=
      mul_le_mul_of_nonneg_right hE_ge hQ_pos_real.le
    have h2 : (AffineSubspace.incidences P L : ℝ) ≤
        4 * ((2 : ℝ) ^ r * (n : ℝ) * (Q.toFinset.card : ℝ)) ^ ((2 : ℝ) / 3) *
            ((n : ℝ) * (Q.toFinset.card : ℝ)) ^ ((2 : ℝ) / 3) +
          4 * ((2 : ℝ) ^ r * (n : ℝ) * (Q.toFinset.card : ℝ)) +
          ((n : ℝ) * (Q.toFinset.card : ℝ)) := by
      rw [hL_card] at hST
      have hmul : 4 * (P.card : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (Q.toFinset.card : ℝ)) ^ ((2 : ℝ) / 3) ≤
          4 * ((2 : ℝ) ^ r * (n : ℝ) * (Q.toFinset.card : ℝ)) ^ ((2 : ℝ) / 3) *
            ((n : ℝ) * (Q.toFinset.card : ℝ)) ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_rpow (by norm_num))
          (Real.rpow_nonneg (by positivity) _)
      linarith
    linarith [h1.trans (hinc_ge.trans h2)]
  -- Simplify powers and cancel `|Q| > 0`.
  have hpow_simp :
      ((2 : ℝ) ^ r * (n : ℝ) * (Q.toFinset.card : ℝ)) ^ ((2 : ℝ) / 3) *
        ((n : ℝ) * (Q.toFinset.card : ℝ)) ^ ((2 : ℝ) / 3) =
      ((4 : ℝ) ^ r * (Q.toFinset.card : ℝ)) ^ ((1 : ℝ) / 3) *
        (n : ℝ) ^ ((4 : ℝ) / 3) * (Q.toFinset.card : ℝ) := by
    have h2r_nn : (0 : ℝ) ≤ (2 : ℝ) ^ r := by positivity
    have hnQ_nn : (0 : ℝ) ≤ (n : ℝ) * (Q.toFinset.card : ℝ) := by positivity
    rw [mul_assoc ((2 : ℝ) ^ r), Real.mul_rpow h2r_nn hnQ_nn, mul_assoc,
      ← Real.rpow_add (mul_pos hn_pos_real hQ_pos_real)]
    norm_num
    rw [Real.mul_rpow hn_pos_real.le hQ_pos_real.le]
    have hQ43 : (Q.toFinset.card : ℝ) ^ ((4 : ℝ) / 3) =
        (Q.toFinset.card : ℝ) ^ ((1 : ℝ) / 3) * (Q.toFinset.card : ℝ) := by
      have hadd : (Q.toFinset.card : ℝ) ^ ((1 : ℝ) / 3 + 1) =
          (Q.toFinset.card : ℝ) ^ ((1 : ℝ) / 3) * (Q.toFinset.card : ℝ) ^ (1 : ℝ) :=
        Real.rpow_add hQ_pos_real ((1 : ℝ) / 3) 1
      rw [Real.rpow_one] at hadd
      have h43 : ((1 : ℝ) / 3 + 1) = (4 : ℝ) / 3 := by norm_num
      rwa [h43] at hadd
    have h4r : ((4 : ℝ) ^ r) ^ ((1 : ℝ) / 3) = ((2 : ℝ) ^ r) ^ ((2 : ℝ) / 3) := by
      have h4eq : (4 : ℝ) ^ r = ((2 : ℝ) ^ r) ^ (2 : ℕ) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4eq, ← Real.rpow_natCast, ← Real.rpow_mul h2r_nn]
      norm_num
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ r) hQ_pos_real.le, hQ43, h4r]
    ring
  rw [mul_assoc 4, hpow_simp] at hinc_chain
  have hcancel :
      c * (n : ℝ) ^ 2 ≤
        4 * ((4 : ℝ) ^ r * (Q.toFinset.card : ℝ)) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) +
          (4 * (2 : ℝ) ^ r + 1) * (n : ℝ) := by
    have hmul :
        (c * (n : ℝ) ^ 2) * (Q.toFinset.card : ℝ) ≤
        (4 * ((4 : ℝ) ^ r * (Q.toFinset.card : ℝ)) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) +
          (4 * (2 : ℝ) ^ r + 1) * (n : ℝ)) * (Q.toFinset.card : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul hQ_pos_real
  -- Absorb linear term using `hn_large`.
  have hlin_half : (4 * (2 : ℝ) ^ r + 1) * (n : ℝ) ≤ (c / 2) * (n : ℝ) ^ 2 := by
    have h1 : 2 * (4 * (2 : ℝ) ^ r + 1) ≤ (n : ℝ) * c := (div_le_iff₀ hc).mp hn_large
    nlinarith
  have hmain : (c / 2) * (n : ℝ) ^ 2 ≤
      4 * ((4 : ℝ) ^ r * (Q.toFinset.card : ℝ)) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
    linarith
  -- Cube both sides.
  have hcube := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (c / 2) * (n : ℝ) ^ 2) hmain 3
  have hlhs_cube : ((c / 2) * (n : ℝ) ^ 2) ^ 3 = (c ^ 3 / 8) * (n : ℝ) ^ 6 := by ring
  have hrhs_cube :
      (4 * ((4 : ℝ) ^ r * (Q.toFinset.card : ℝ)) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 =
      64 * ((4 : ℝ) ^ r * (Q.toFinset.card : ℝ)) * (n : ℝ) ^ 4 := by
    rw [mul_pow, mul_pow]
    have h1 : (((4 : ℝ) ^ r * (Q.toFinset.card : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
        (4 : ℝ) ^ r * (Q.toFinset.card : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h2 : ((n : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = (n : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos_real.le]
      norm_num
    rw [h1, h2]
    ring
  rw [hlhs_cube, hrhs_cube] at hcube
  have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  have hfin : (c ^ 3 / 8) * (n : ℝ) ^ 2 ≤ 64 * (4 : ℝ) ^ r * (Q.toFinset.card : ℝ) := by
    have hmul : ((c ^ 3 / 8) * (n : ℝ) ^ 2) * (n : ℝ) ^ 4 ≤
        (64 * (4 : ℝ) ^ r * (Q.toFinset.card : ℝ)) * (n : ℝ) ^ 4 := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hn4_pos
  have hden_pos : (0 : ℝ) < 512 * (4 : ℝ) ^ r := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  linarith

end

end PermAnticoncentration
