module

public import Mathlib
public import PaperLib.Combinatorics.PointPlaneIncidence.Basic

@[expose] public section

open scoped Classical
open scoped LinearAlgebra.Projectivization

namespace PermAnticoncentration

/-- Number of points in `P` lying on the affine line through `p₁` and `p₂` in `(ZMod p)³`. -/
noncomputable def collinearCount {p : ℕ} (P : Finset (ZMod p × ZMod p × ZMod p))
    (p₁ p₂ : ZMod p × ZMod p × ZMod p) : ℕ :=
  (P.filter fun (q : ZMod p × ZMod p × ZMod p) => ∃ t : ZMod p,
    q.1 = p₁.1 + t * (p₂.1 - p₁.1) ∧
    q.2.1 = p₁.2.1 + t * (p₂.2.1 - p₁.2.1) ∧
    q.2.2 = p₁.2.2 + t * (p₂.2.2 - p₁.2.2)).card

/-- Number of point-plane incidences between `P ⊆ (ZMod p)³` and `Pl` where `(a,b,c,d)`
    represents `aX + bY + cZ + d = 0`. -/
noncomputable def incidenceCount {p : ℕ} (P : Finset (ZMod p × ZMod p × ZMod p))
    (Pl : Finset (ZMod p × ZMod p × ZMod p × ZMod p)) : ℕ :=
  ((P ×ˢ Pl).filter fun (x : (ZMod p × ZMod p × ZMod p) ×
      (ZMod p × ZMod p × ZMod p × ZMod p)) =>
    x.2.1 * x.1.1 + x.2.2.1 * x.1.2.1 + x.2.2.2.1 * x.1.2.2 + x.2.2.2.2 = 0).card

private def affVec {p : ℕ} (q : ZMod p × ZMod p × ZMod p) : Fin 4 → ZMod p :=
  ![q.1, q.2.1, q.2.2, 1]

private lemma affVec_ne_zero {p : ℕ} [Fact p.Prime] (q : ZMod p × ZMod p × ZMod p) :
    affVec q ≠ 0 := by
  intro h
  have h3 := congr_fun h 3
  simp [affVec] at h3

private def plVec {p : ℕ} (pl : ZMod p × ZMod p × ZMod p × ZMod p) : Fin 4 → ZMod p :=
  ![pl.1, pl.2.1, pl.2.2.1, pl.2.2.2]

private lemma plVec_ne_zero {p : ℕ} {pl : ZMod p × ZMod p × ZMod p × ZMod p}
    (h : (pl.1, pl.2.1, pl.2.2.1) ≠ (0, 0, 0)) : plVec pl ≠ 0 := by
  intro hz
  apply h
  have h0 := congr_fun hz 0
  have h1 := congr_fun hz 1
  have h2 := congr_fun hz 2
  simp [plVec] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

private noncomputable def ptEmb {p : ℕ} [Fact p.Prime] (q : ZMod p × ZMod p × ZMod p) :
    ℙ (ZMod p) (Fin 4 → ZMod p) :=
  Projectivization.mk (ZMod p) (affVec q) (affVec_ne_zero q)

private lemma ptEmb_injective {p : ℕ} [Fact p.Prime] :
    Function.Injective (ptEmb (p := p)) := by
  intro q₁ q₂ h
  rw [ptEmb, ptEmb, Projectivization.mk_eq_mk_iff'] at h
  rcases h with ⟨c, hc⟩
  have h3 := congr_fun hc 3
  simp [affVec] at h3
  have h0 := congr_fun hc 0
  have h1 := congr_fun hc 1
  have h2 := congr_fun hc 2
  simp [affVec, h3] at h0 h1 h2
  exact Prod.ext h0.symm (Prod.ext h1.symm h2.symm)

private lemma fallbackVec_ne_zero {p : ℕ} [Fact p.Prime] :
    (![1, 0, 0, 0] : Fin 4 → ZMod p) ≠ 0 := by
  intro h
  have h0 := congr_fun h 0
  simp at h0

private noncomputable def plEmb {p : ℕ} [Fact p.Prime]
    (pl : ZMod p × ZMod p × ZMod p × ZMod p) : ℙ (ZMod p) (Fin 4 → ZMod p) :=
  if h : plVec pl ≠ 0 then Projectivization.mk (ZMod p) (plVec pl) h
  else Projectivization.mk (ZMod p) ![1, 0, 0, 0] fallbackVec_ne_zero

private lemma plEmb_eq_mk {p : ℕ} [Fact p.Prime]
    {pl : ZMod p × ZMod p × ZMod p × ZMod p}
    (h : (pl.1, pl.2.1, pl.2.2.1) ≠ (0, 0, 0)) :
    plEmb pl = Projectivization.mk (ZMod p) (plVec pl) (plVec_ne_zero h) := by
  simp [plEmb, plVec_ne_zero h]

private lemma ptEmb_orthogonal_plEmb {p : ℕ} [Fact p.Prime]
    (q : ZMod p × ZMod p × ZMod p)
    {pl : ZMod p × ZMod p × ZMod p × ZMod p}
    (h : (pl.1, pl.2.1, pl.2.2.1) ≠ (0, 0, 0)) :
    (ptEmb q).orthogonal (plEmb pl) ↔
      pl.1 * q.1 + pl.2.1 * q.2.1 + pl.2.2.1 * q.2.2 + pl.2.2.2 = 0 := by
  rw [ptEmb, plEmb_eq_mk h, Projectivization.orthogonal_mk]
  simp [dotProduct, Fin.sum_univ_four, affVec, plVec]
  constructor <;> (intro heq; linear_combination heq)

private lemma two_le_collinearCount {p : ℕ}
    (P : Finset (ZMod p × ZMod p × ZMod p))
    {p₁ p₂ : ZMod p × ZMod p × ZMod p}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hne : p₁ ≠ p₂) :
    2 ≤ collinearCount P p₁ p₂ := by
  unfold collinearCount
  have h1 : p₁ ∈ P.filter (fun q => ∃ t : ZMod p,
      q.1 = p₁.1 + t * (p₂.1 - p₁.1) ∧
      q.2.1 = p₁.2.1 + t * (p₂.2.1 - p₁.2.1) ∧
      q.2.2 = p₁.2.2 + t * (p₂.2.2 - p₁.2.2)) := by
    rw [Finset.mem_filter]
    exact ⟨hp₁, 0, by simp, by simp, by simp⟩
  have h2 : p₂ ∈ P.filter (fun q => ∃ t : ZMod p,
      q.1 = p₁.1 + t * (p₂.1 - p₁.1) ∧
      q.2.1 = p₁.2.1 + t * (p₂.2.1 - p₁.2.1) ∧
      q.2.2 = p₁.2.2 + t * (p₂.2.2 - p₁.2.2)) := by
    rw [Finset.mem_filter]
    exact ⟨hp₂, 1, by ring, by ring, by ring⟩
  have hsub : ({p₁, p₂} : Finset _) ⊆ P.filter (fun q => ∃ t : ZMod p,
      q.1 = p₁.1 + t * (p₂.1 - p₁.1) ∧
      q.2.1 = p₁.2.1 + t * (p₂.2.1 - p₁.2.1) ∧
      q.2.2 = p₁.2.2 + t * (p₂.2.2 - p₁.2.2)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({p₁, p₂} : Finset _).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card hsub

private lemma maxCollinear_ptEmb_le {p : ℕ} [Fact p.Prime]
    (P : Finset (ZMod p × ZMod p × ZMod p)) (k_col : ℕ)
    (hP2 : 2 ≤ P.card)
    (hcol : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → collinearCount P p₁ p₂ ≤ k_col) :
    Projectivization.maxCollinear (P.image ptEmb) ≤ k_col := by
  rw [Projectivization.maxCollinear_le_iff]
  intro L hLP hLcol
  by_cases hL1 : L.card ≤ 1
  · obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    have h2 := two_le_collinearCount P hp₁ hp₂ hne
    have hk := hcol p₁ hp₁ p₂ hp₂ hne
    omega
  · have hLgt : 1 < L.card := by omega
    obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := Finset.one_lt_card.mp hLgt
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp (hLP hx₁)
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp (hLP hx₂)
    have hpne : p₁ ≠ p₂ := fun h => hxne (congrArg ptEmb h)
    obtain ⟨M, hMfin, hMrank, hLM⟩ := hLcol
    have hv₁M : affVec p₁ ∈ M.submodule :=
      (Projectivization.Subspace.mem_submodule_iff M (affVec_ne_zero p₁)).mpr (hLM hx₁)
    have hv₂M : affVec p₂ ∈ M.submodule :=
      (Projectivization.Subspace.mem_submodule_iff M (affVec_ne_zero p₂)).mpr (hLM hx₂)
    let S : Submodule (ZMod p) (Fin 4 → ZMod p) :=
      Submodule.span (ZMod p) ({affVec p₁, affVec p₂} : Set (Fin 4 → ZMod p))
    have hSM : S ≤ M.submodule := by
      refine Submodule.span_le.mpr ?_
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl <;> assumption
    have hlin : LinearIndependent (ZMod p) ![affVec p₁, affVec p₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : g 0 • affVec p₁ + g 1 • affVec p₂ = 0 := by
        simpa [Fin.sum_univ_two] using hg
      have h3 := congr_fun hg' 3
      simp [affVec] at h3
      have hg1 : g 1 = -g 0 := by linear_combination h3
      have h0 := congr_fun hg' 0
      have h1 := congr_fun hg' 1
      have h2 := congr_fun hg' 2
      simp [affVec, hg1] at h0 h1 h2
      have hg0 : g 0 = 0 := by
        by_contra hne0
        apply hpne
        have e0 : p₁.1 = p₂.1 := by
          have : g 0 * (p₁.1 - p₂.1) = 0 := by linear_combination h0
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h hne0
          · linear_combination h
        have e1 : p₁.2.1 = p₂.2.1 := by
          have : g 0 * (p₁.2.1 - p₂.2.1) = 0 := by linear_combination h1
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h hne0
          · linear_combination h
        have e2 : p₁.2.2 = p₂.2.2 := by
          have : g 0 * (p₁.2.2 - p₂.2.2) = 0 := by linear_combination h2
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h hne0
          · linear_combination h
        exact Prod.ext e0 (Prod.ext e1 e2)
      intro i
      fin_cases i
      · exact hg0
      · simp [hg1, hg0]
    have hS_eq_range : S = Submodule.span (ZMod p) (Set.range ![affVec p₁, affVec p₂]) := by
      have hr : Set.range ![affVec p₁, affVec p₂] = ({affVec p₁, affVec p₂} : Set _) := by
        ext v
        simp [or_comm]
      rw [hr]
    have hSrank : Module.finrank (ZMod p) S = 2 := by
      rw [hS_eq_range, finrank_span_eq_card hlin, Fintype.card_fin]
    have hSeqM : S = M.submodule := by
      have : Module.Finite (ZMod p) M.submodule := hMfin
      have hle := Submodule.finrank_mono hSM
      have heq : Module.finrank (ZMod p) S = Module.finrank (ZMod p) M.submodule := by omega
      exact Submodule.eq_of_le_of_finrank_eq hSM heq
    have hcard_le : L.card ≤ collinearCount P p₁ p₂ := by
      unfold collinearCount
      refine Finset.card_le_card_of_injOn
        (fun x => if h : ∃ q ∈ P, ptEmb q = x then h.choose else p₁)
        (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_)
      · have hex : ∃ q ∈ P, ptEmb q = x := Finset.mem_image.mp (hLP hx)
        simp only [dite_eq_left hex]
        set q := hex.choose
        have hqP : q ∈ P := hex.choose_spec.1
        have hqx : ptEmb q = x := hex.choose_spec.2
        simp only [Finset.mem_coe, Finset.mem_filter]
        refine ⟨hqP, ?_⟩
        have hqM : affVec q ∈ M.submodule := by
          have hxM : ptEmb q ∈ M := by rw [hqx]; exact hLM hx
          exact (Projectivization.Subspace.mem_submodule_iff M (affVec_ne_zero q)).mpr hxM
        rw [← hSeqM] at hqM
        rw [Submodule.mem_span_pair] at hqM
        rcases hqM with ⟨a, b, hab⟩
        have hb3 := congr_fun hab 3
        simp [affVec] at hb3
        have ha : a = 1 - b := by linear_combination hb3
        have hb0 := congr_fun hab 0
        have hb1 := congr_fun hab 1
        have hb2 := congr_fun hab 2
        simp [affVec, ha] at hb0 hb1 hb2
        exact ⟨b, by linear_combination -hb0, by linear_combination -hb1, by linear_combination -hb2⟩
      · have hex₁ : ∃ q ∈ P, ptEmb q = x₁ := Finset.mem_image.mp (hLP hx₁)
        have hex₂ : ∃ q ∈ P, ptEmb q = x₂ := Finset.mem_image.mp (hLP hx₂)
        simp only [dite_eq_left hex₁, dite_eq_left hex₂] at heq
        rw [← hex₁.choose_spec.2, ← hex₂.choose_spec.2, heq]
    exact hcard_le.trans (hcol p₁ hp₁ p₂ hp₂ hpne)

/-- Rudnev (2018), *Combinatorica* 38(1), Theorem 3 / de Zeeuw (2016), arXiv:1612.02719,
    Theorem 1.1 over `ZMod p` (odd prime `p`), proved purely from `PaperLib`
    (`google-deepmind/formal-papers`, Apache-2.0) with zero custom axioms. -/
theorem rudnev_point_plane :
    ∃ (C_R c_p : ℝ), 0 < C_R ∧ 0 < c_p ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
        ∀ (P : Finset (ZMod p × ZMod p × ZMod p))
          (Pl : Finset (ZMod p × ZMod p × ZMod p × ZMod p))
          (k_col : ℕ),
          (∀ pl ∈ Pl, (pl.1, pl.2.1, pl.2.2.1) ≠ (0, 0, 0)) →
          (∀ pl₁ ∈ Pl, ∀ pl₂ ∈ Pl, ∀ c : ZMod p, c ≠ 0 →
            pl₁.1 = c * pl₂.1 → pl₁.2.1 = c * pl₂.2.1 →
            pl₁.2.2.1 = c * pl₂.2.2.1 → pl₁.2.2.2 = c * pl₂.2.2.2 → pl₁ = pl₂) →
          P.card ≤ Pl.card →
          (P.card : ℝ) ≤ c_p * (p : ℝ) ^ 2 →
          (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → collinearCount P p₁ p₂ ≤ k_col) →
          (incidenceCount P Pl : ℝ) ≤
            C_R * (Real.sqrt (P.card : ℝ) * (Pl.card : ℝ) + (k_col : ℝ) * (Pl.card : ℝ)) := by
  obtain ⟨C, hCpos, hRud⟩ := Projectivization.rudnev_point_plane_incidence.{0}
  refine ⟨max C 1, 1 / 2, lt_max_of_lt_left hCpos, by norm_num, ?_⟩
  intro p hp hp2 P Pl k_col hPl hPl_proj hcard hsmall hcol
  by_cases hP2 : 2 ≤ P.card
  · let P' : Finset (ℙ (ZMod p) (Fin 4 → ZMod p)) := P.image ptEmb
    let Q' : Finset (ℙ (ZMod p) (Fin 4 → ZMod p)) := Pl.image plEmb
    have hP'card : P'.card = P.card :=
      Finset.card_image_of_injective P ptEmb_injective
    have hPl_injOn : Set.InjOn (plEmb (p := p)) (Pl : Set _) := by
      intro pl₁ h₁ pl₂ h₂ heq
      rw [plEmb_eq_mk (hPl pl₁ h₁), plEmb_eq_mk (hPl pl₂ h₂),
        Projectivization.mk_eq_mk_iff'] at heq
      rcases heq with ⟨c, hc⟩
      have hcne : c ≠ 0 := by
        intro hc0
        rw [hc0, zero_smul] at hc
        exact plVec_ne_zero (hPl pl₁ h₁) hc.symm
      have e0 := congr_fun hc 0
      have e1 := congr_fun hc 1
      have e2 := congr_fun hc 2
      have e3 := congr_fun hc 3
      simp [plVec] at e0 e1 e2 e3
      exact hPl_proj pl₁ h₁ pl₂ h₂ c hcne e0.symm e1.symm e2.symm e3.symm
    have hQ'card : Q'.card = Pl.card :=
      Finset.card_image_of_injOn hPl_injOn
    have hPQ' : P'.card ≤ Q'.card := by rw [hP'card, hQ'card]; exact hcard
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Fact.out : p.Prime).pos
    have hP'_lt : P'.card < p ^ 2 := by
      rw [hP'card]
      have hsq : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos hp_pos 2
      have hlt : (P.card : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hlt
    have hinc_eq : incidenceCount P Pl = Projectivization.hyperplaneIncidences P' Q' := by
      rw [incidenceCount, Projectivization.hyperplaneIncidences_eq_card_filter]
      refine Finset.card_bij (fun x _ => (ptEmb x.1, plEmb x.2)) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
        refine ⟨⟨Finset.mem_image_of_mem _ hx.1.1, Finset.mem_image_of_mem _ hx.1.2⟩, ?_⟩
        exact (ptEmb_orthogonal_plEmb x.1 (hPl x.2 hx.1.2)).mpr hx.2
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_filter, Finset.mem_product] at hx₁ hx₂
        have h1 : ptEmb x₁.1 = ptEmb x₂.1 := congrArg Prod.fst heq
        have h2 : plEmb x₁.2 = plEmb x₂.2 := congrArg Prod.snd heq
        exact Prod.ext (ptEmb_injective h1) (hPl_injOn hx₁.1.2 hx₂.1.2 h2)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_product] at hy
        obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hy.1.1
        obtain ⟨pl, hpl, hpleq⟩ := Finset.mem_image.mp hy.1.2
        refine ⟨(q, pl), ?_, Prod.ext hqeq hpleq⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hq, hpl⟩, ?_⟩
        rw [← ptEmb_orthogonal_plEmb q (hPl pl hpl), hqeq, hpleq]
        exact hy.2
    have hbound := hRud (ZMod p) p P' Q' hPQ' (fun _ => hP'_lt)
    have hmc : (Projectivization.maxCollinear P' : ℝ) ≤ (k_col : ℝ) := by
      exact_mod_cast maxCollinear_ptEmb_le P k_col hP2 hcol
    have hC_le : C ≤ max C 1 := le_max_left C 1
    rw [hP'card, hQ'card] at hbound
    rw [hinc_eq]
    have hR1 : (Pl.card : ℝ) * Real.sqrt (P.card : ℝ) +
        (Projectivization.maxCollinear P' : ℝ) * (Pl.card : ℝ) ≤
        Real.sqrt (P.card : ℝ) * (Pl.card : ℝ) + (k_col : ℝ) * (Pl.card : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) Pl.card]
    have hRnonneg : 0 ≤ Real.sqrt (P.card : ℝ) * (Pl.card : ℝ) +
        (k_col : ℝ) * (Pl.card : ℝ) := by positivity
    calc (Projectivization.hyperplaneIncidences P' Q' : ℝ)
        ≤ C * ((Pl.card : ℝ) * Real.sqrt (P.card : ℝ) +
            (Projectivization.maxCollinear P' : ℝ) * (Pl.card : ℝ)) := hbound
      _ ≤ C * (Real.sqrt (P.card : ℝ) * (Pl.card : ℝ) + (k_col : ℝ) * (Pl.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hR1 hCpos.le
      _ ≤ max C 1 * (Real.sqrt (P.card : ℝ) * (Pl.card : ℝ) + (k_col : ℝ) * (Pl.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_le hRnonneg
  · have htriv : incidenceCount P Pl ≤ P.card * Pl.card := by
      unfold incidenceCount
      calc _ ≤ (P ×ˢ Pl).card := Finset.card_filter_le _ _
        _ = P.card * Pl.card := Finset.card_product P Pl
    have hP01 : P.card = 0 ∨ P.card = 1 := by omega
    rcases hP01 with h0 | h1
    · have hinc0 : incidenceCount P Pl = 0 := by rw [h0] at htriv; omega
      rw [hinc0]; simp; positivity
    · have hinc1 : (incidenceCount P Pl : ℝ) ≤ (Pl.card : ℝ) := by
        rw [h1, one_mul] at htriv; exact_mod_cast htriv
      have hC1 : (1 : ℝ) ≤ max C 1 := le_max_right C 1
      rw [h1]
      have hsqrt1 : Real.sqrt ((1 : ℕ) : ℝ) = 1 := by simp
      rw [hsqrt1, one_mul]
      have hnonneg : (0 : ℝ) ≤ (k_col : ℝ) * (Pl.card : ℝ) := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) Pl.card]

end PermAnticoncentration
