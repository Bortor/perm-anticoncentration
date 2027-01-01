module

public import PermAnticoncentration.PawlowskiSCD
public import PermAnticoncentration.FreimanIso
public import PermAnticoncentration.HalaszFiniteSum

@[expose] public section

open scoped BigOperators
open scoped Classical
open MeasureTheory

namespace PermAnticoncentration

noncomputable section

set_option maxHeartbeats 4000000

/-! ## Finitely-supported discrete distributions -/

/-- A finitely-supported real random variable, represented by its finite support and
probability mass function. -/
structure FinDist where
  supp : Finset ℝ
  prob : ℝ → ℝ
  nonneg : ∀ x ∈ supp, 0 ≤ prob x
  sum_eq_one : ∑ x ∈ supp, prob x = 1
  zero_outside : ∀ x, x ∉ supp → prob x = 0

/-- Maximum atom probability (the discrete `∞`-Rényi entropy exponent). -/
def FinDist.Q (μ : FinDist) : ℝ :=
  if h : μ.supp.Nonempty then μ.supp.sup' h μ.prob else 0

namespace FinDist

lemma prob_nonneg (μ : FinDist) (x : ℝ) : 0 ≤ μ.prob x := by
  by_cases hx : x ∈ μ.supp
  · exact μ.nonneg x hx
  · rw [μ.zero_outside x hx]

lemma supp_nonempty (μ : FinDist) : μ.supp.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := μ.sum_eq_one
  rw [h] at hsum
  simp at hsum

lemma Q_nonneg (μ : FinDist) : 0 ≤ μ.Q := by
  unfold FinDist.Q
  rw [dif_pos (supp_nonempty μ)]
  obtain ⟨a, ha⟩ := supp_nonempty μ
  exact le_trans (μ.prob_nonneg a) (Finset.le_sup' (f := μ.prob) ha)

lemma prob_le_Q (μ : FinDist) (x : ℝ) : μ.prob x ≤ μ.Q := by
  by_cases hx : x ∈ μ.supp
  · unfold FinDist.Q
    rw [dif_pos (supp_nonempty μ)]
    exact Finset.le_sup' (f := μ.prob) hx
  · rw [μ.zero_outside x hx]
    exact μ.Q_nonneg

lemma exists_atom_eq_Q (μ : FinDist) : ∃ x, μ.prob x = μ.Q := by
  unfold FinDist.Q
  rw [dif_pos (supp_nonempty μ)]
  obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup' (supp_nonempty μ) μ.prob
  exact ⟨a, hsup.symm⟩

lemma Q_pos (μ : FinDist) : 0 < μ.Q := by
  have hsum := μ.sum_eq_one
  have hex : ∃ x ∈ μ.supp, 0 < μ.prob x := by
    by_contra h
    have hzero : ∀ x ∈ μ.supp, μ.prob x = 0 := by
      intro x hx
      have h1 : ¬ 0 < μ.prob x := fun hpos => h ⟨x, hx, hpos⟩
      have h2 := μ.nonneg x hx
      linarith
    have : ∑ x ∈ μ.supp, μ.prob x = 0 := Finset.sum_eq_zero hzero
    linarith
  obtain ⟨x, hx, hpos⟩ := hex
  exact lt_of_lt_of_le hpos (μ.prob_le_Q x)

lemma Q_le_one (μ : FinDist) : μ.Q ≤ 1 := by
  obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup' (supp_nonempty μ) μ.prob
  have hQ : μ.Q = μ.prob a := by
    unfold FinDist.Q
    rw [dif_pos (supp_nonempty μ)]
    exact hsup
  rw [hQ, ← μ.sum_eq_one]
  exact Finset.single_le_sum (fun x hx => μ.nonneg x hx) ha

lemma exists_atom_pos_le_Q (μ : FinDist) : ∃ x, 0 < μ.prob x ∧ μ.prob x = μ.Q := by
  obtain ⟨x, hx⟩ := μ.exists_atom_eq_Q
  exact ⟨x, hx ▸ μ.Q_pos, hx⟩

/-- Point mass at `0`. -/
def diracZero : FinDist where
  supp := {0}
  prob := fun x => if x = 0 then 1 else 0
  nonneg := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    norm_num
  sum_eq_one := by simp
  zero_outside := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h
      exact hx (by simp [h])
    simp [hx0]

/-- Binary convolution of finitely-supported distributions. -/
def conv (μ ν : FinDist) : FinDist where
  supp := (μ.supp ×ˢ ν.supp).image (fun p : ℝ × ℝ => p.1 + p.2)
  prob := fun x => ∑ a ∈ μ.supp, μ.prob a * ν.prob (x - a)
  nonneg := by
    intro x hx
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (μ.prob_nonneg a) (ν.prob_nonneg (x - a))
  sum_eq_one := by
    have hswap : (∑ x ∈ (μ.supp ×ˢ ν.supp).image (fun p : ℝ × ℝ => p.1 + p.2),
        ∑ a ∈ μ.supp, μ.prob a * ν.prob (x - a))
        = ∑ a ∈ μ.supp, μ.prob a *
            ∑ x ∈ (μ.supp ×ˢ ν.supp).image (fun p : ℝ × ℝ => p.1 + p.2),
              ν.prob (x - a) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    rw [hswap]
    have hinner : ∀ a ∈ μ.supp,
        (∑ x ∈ (μ.supp ×ˢ ν.supp).image (fun p : ℝ × ℝ => p.1 + p.2),
          ν.prob (x - a)) = 1 := by
      intro a ha
      let S := (μ.supp ×ˢ ν.supp).image (fun p : ℝ × ℝ => p.1 + p.2)
      let T := ν.supp.image (fun b => a + b)
      have hTS : T ⊆ S := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
        exact Finset.mem_image.mpr
          ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
      have hzero : ∀ x ∈ S, x ∉ T → ν.prob (x - a) = 0 := by
        intro x hxS hxT
        apply ν.zero_outside
        intro hmem
        exact hxT (Finset.mem_image.mpr ⟨x - a, hmem, by ring⟩)
      have hsub : (∑ x ∈ S, ν.prob (x - a)) =
          ∑ x ∈ T, ν.prob (x - a) := by
        symm
        exact Finset.sum_subset hTS (fun x hxS hxT => hzero x hxS hxT)
      rw [hsub]
      have hinj : Set.InjOn (fun b : ℝ => a + b) (ν.supp : Set ℝ) := by
        intro b1 _ b2 _ h
        linarith
      rw [Finset.sum_image hinj]
      have h1 : ∀ b ∈ ν.supp, ν.prob (a + b - a) = ν.prob b := by
        intro b _
        ring_nf
      rw [Finset.sum_congr rfl (fun b hb => h1 b hb)]
      exact ν.sum_eq_one
    calc
      (∑ a ∈ μ.supp, μ.prob a *
          ∑ x ∈ (μ.supp ×ˢ ν.supp).image (fun p : ℝ × ℝ => p.1 + p.2),
            ν.prob (x - a))
          = ∑ a ∈ μ.supp, μ.prob a * 1 :=
            Finset.sum_congr rfl (fun a ha => by rw [hinner a ha])
      _ = ∑ a ∈ μ.supp, μ.prob a := by simp
      _ = 1 := μ.sum_eq_one
  zero_outside := by
    intro x hx
    apply Finset.sum_eq_zero
    intro a ha
    have hnot : x - a ∉ ν.supp := by
      intro hmem
      exact hx (Finset.mem_image.mpr
        ⟨(a, x - a), Finset.mem_product.mpr ⟨ha, hmem⟩, by ring⟩)
    rw [ν.zero_outside (x - a) hnot, mul_zero]

/-- The law of the sum of independent `FinDist` variables. -/
def sumDist {m : ℕ} (Y : Fin m → FinDist) : FinDist where
  supp := (Fintype.piFinset (fun r => (Y r).supp)).image
    (fun f : Fin m → ℝ => ∑ r : Fin m, f r)
  prob := fun x =>
    ∑ f ∈ Fintype.piFinset (fun r => (Y r).supp),
      if (∑ r : Fin m, f r) = x then ∏ r : Fin m, (Y r).prob (f r) else 0
  nonneg := by
    intro x hx
    apply Finset.sum_nonneg
    intro f _
    by_cases h : (∑ r : Fin m, f r) = x
    · rw [if_pos h]
      exact Finset.prod_nonneg fun r _ => (Y r).prob_nonneg (f r)
    · rw [if_neg h]
  sum_eq_one := by
    classical
    let P := Fintype.piFinset (fun r => (Y r).supp)
    let S := P.image (fun f : Fin m → ℝ => ∑ r : Fin m, f r)
    have hfiber : (∑ x ∈ S, ∑ f ∈ P,
        if (∑ r : Fin m, f r) = x then ∏ r : Fin m, (Y r).prob (f r) else 0)
        = ∑ f ∈ P, ∏ r : Fin m, (Y r).prob (f r) := by
      have hmaps : ∀ f ∈ P, (∑ r : Fin m, f r) ∈ S := by
        intro f hf
        exact Finset.mem_image.mpr ⟨f, hf, rfl⟩
      have h := Finset.sum_fiberwise_of_maps_to (s := P) (t := S)
        (g := fun f : Fin m → ℝ => ∑ r : Fin m, f r) hmaps
        (fun f : Fin m → ℝ => ∏ r : Fin m, (Y r).prob (f r))
      -- rewrite the fiber sums with the conditional
      calc
        (∑ x ∈ S, ∑ f ∈ P,
            if (∑ r : Fin m, f r) = x then ∏ r : Fin m, (Y r).prob (f r) else 0)
            = ∑ x ∈ S, ∑ f ∈ P with (∑ r : Fin m, f r) = x,
                ∏ r : Fin m, (Y r).prob (f r) := by
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.sum_filter]
        _ = ∑ f ∈ P, ∏ r : Fin m, (Y r).prob (f r) := h
    rw [hfiber]
    have hprod : (∑ f ∈ P, ∏ r : Fin m, (Y r).prob (f r))
        = ∏ r : Fin m, ∑ a ∈ (Y r).supp, (Y r).prob a := by
      have := Finset.prod_univ_sum (fun r : Fin m => (Y r).supp)
        (fun r a => (Y r).prob a)
      simpa [P] using this.symm
    rw [hprod]
    apply Finset.prod_eq_one
    intro r _
    exact (Y r).sum_eq_one
  zero_outside := by
    intro x hx
    apply Finset.sum_eq_zero
    intro f hf
    have hmemS : (∑ r : Fin m, f r) ∈ (Fintype.piFinset (fun r => (Y r).supp)).image
        (fun f : Fin m → ℝ => ∑ r : Fin m, f r) :=
      Finset.mem_image.mpr ⟨f, hf, rfl⟩
    have hne : (∑ r : Fin m, f r) ≠ x := fun h => hx (h ▸ hmemS)
    rw [if_neg hne]

end FinDist

namespace FinDist

lemma sumDist_prob_eq_sum_filter {m : ℕ} (Y : Fin m → FinDist) (x : ℝ) :
    (sumDist Y).prob x =
      ∑ f ∈ (Fintype.piFinset (fun r => (Y r).supp)).filter
          (fun f : Fin m → ℝ => (∑ r : Fin m, f r) = x),
        ∏ r : Fin m, (Y r).prob (f r) := by
  unfold sumDist
  rw [Finset.sum_filter]

lemma sumDist_prob_eq_sum_of_supp_le {m : ℕ} (Y : Fin m → FinDist)
    {S : Fin m → Finset ℝ} (hS : ∀ r, (Y r).supp ⊆ S r) (x : ℝ) :
    (sumDist Y).prob x =
      ∑ f ∈ (Fintype.piFinset S).filter
          (fun f : Fin m → ℝ => (∑ r : Fin m, f r) = x),
        ∏ r : Fin m, (Y r).prob (f r) := by
  let P := Fintype.piFinset (fun r => (Y r).supp)
  let Qs := Fintype.piFinset S
  have hPQ : P ⊆ Qs := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf ⊢
    intro r
    exact hS r (hf r)
  rw [sumDist_prob_eq_sum_filter]
  have hsubset : (P.filter (fun f : Fin m → ℝ => (∑ r, f r) = x)) ⊆
      (Qs.filter (fun f : Fin m → ℝ => (∑ r, f r) = x)) := by
    intro f hf
    simp only [Finset.mem_filter] at hf ⊢
    exact ⟨hPQ hf.1, hf.2⟩
  apply Finset.sum_subset hsubset
  intro f hfQ hfP
  rw [Finset.mem_filter] at hfQ
  have hfnotP : f ∉ P := fun h => hfP (Finset.mem_filter.mpr ⟨h, hfQ.2⟩)
  have hnotall : ¬ ∀ r, f r ∈ (Y r).supp := by
    intro hall
    exact hfnotP (Fintype.mem_piFinset.mpr hall)
  push Not at hnotall
  obtain ⟨r, hr⟩ := hnotall
  exact Finset.prod_eq_zero (Finset.mem_univ r) ((Y r).zero_outside (f r) hr)

lemma sumDist_prob_le_Q {m : ℕ} (Y : Fin m → FinDist) (r : Fin m) (x : ℝ) :
    (sumDist Y).prob x ≤ (Y r).Q := by
  classical
  let P := Fintype.piFinset (fun i => (Y i).supp)
  let Px := P.filter (fun f : Fin m → ℝ => (∑ i : Fin m, f i) = x)
  have hprob := sumDist_prob_eq_sum_filter Y x
  have hsum_le : (sumDist Y).prob x ≤
      ∑ f ∈ Px, (Y r).Q * ∏ i ∈ (Finset.univ : Finset (Fin m)).erase r,
        (Y i).prob (f i) := by
    rw [hprob]
    apply Finset.sum_le_sum
    intro f hf
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
      (fun i => (Y i).prob (f i)) (Finset.mem_univ r)]
    have hnonneg : 0 ≤ ∏ i ∈ (Finset.univ : Finset (Fin m)).erase r,
        (Y i).prob (f i) :=
      Finset.prod_nonneg (fun i _ => (Y i).prob_nonneg (f i))
    exact mul_le_mul_of_nonneg_right ((Y r).prob_le_Q (f r)) hnonneg
  refine le_trans hsum_le ?_
  rw [← Finset.mul_sum]
  have hmain : (∑ f ∈ Px, ∏ i ∈ (Finset.univ : Finset (Fin m)).erase r,
      (Y i).prob (f i)) ≤ 1 := by
    let P' := Fintype.piFinset
      (fun i : Fin m => if i = r then ({0} : Finset ℝ) else (Y i).supp)
    let T : (Fin m → ℝ) → (Fin m → ℝ) := fun f => Function.update f r 0
    let G : (Fin m → ℝ) → ℝ := fun f =>
      ∏ i : Fin m, (if i = r then (1 : ℝ) else (Y i).prob (f i))
    have hG_eq : ∀ f, G f = ∏ i ∈ (Finset.univ : Finset (Fin m)).erase r,
        (Y i).prob (f i) := by
      intro f
      dsimp [G]
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
        (fun i : Fin m => if i = r then (1 : ℝ) else (Y i).prob (f i))
        (Finset.mem_univ r)]
      rw [if_pos rfl, one_mul]
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ r := Finset.ne_of_mem_erase hi
      simp [hne]
    have hTmem : ∀ f ∈ Px, T f ∈ P' := by
      intro f hf
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hir : i = r
      · simp [T, hir]
      · have hfP : f ∈ P := (Finset.mem_filter.mp hf).1
        have hfi : f i ∈ (Y i).supp := Fintype.mem_piFinset.mp hfP i
        simpa [T, hir] using hfi
    have hTinj : Set.InjOn T (Px : Set (Fin m → ℝ)) := by
      intro f hf g hg hfg
      have hsumf : (∑ i : Fin m, f i) = x := (Finset.mem_filter.mp hf).2
      have hsumg : (∑ i : Fin m, g i) = x := (Finset.mem_filter.mp hg).2
      funext i
      by_cases hir : i = r
      · rw [hir]
        have hdiff : ∑ j ∈ (Finset.univ : Finset (Fin m)).erase r, f j =
            ∑ j ∈ (Finset.univ : Finset (Fin m)).erase r, g j := by
          apply Finset.sum_congr rfl
          intro j hj
          have hjr : j ≠ r := Finset.ne_of_mem_erase hj
          have hupd := congrFun hfg j
          simpa [T, hjr] using hupd
        have hfsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
          (fun j => f j) (Finset.mem_univ r)
        have hgsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
          (fun j => g j) (Finset.mem_univ r)
        have hfr : f r = g r := by
          have h1 : f r + ∑ j ∈ Finset.univ.erase r, f j = x :=
            (Finset.add_sum_erase (Finset.univ : Finset (Fin m))
              (fun j => f j) (Finset.mem_univ r)).trans hsumf
          have h2 : g r + ∑ j ∈ Finset.univ.erase r, g j = x :=
            (Finset.add_sum_erase (Finset.univ : Finset (Fin m))
              (fun j => g j) (Finset.mem_univ r)).trans hsumg
          linarith
        exact hfr
      · have hupd := congrFun hfg i
        simpa [T, hir] using hupd
    have himg : Px.image T ⊆ P' := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨f, hf, rfl⟩
      exact hTmem f hf
    have hnonnegG : ∀ y ∈ P', 0 ≤ G y := by
      intro y _
      apply Finset.prod_nonneg
      intro i _
      by_cases hir : i = r
      · simp [hir]
      · simp [hir, (Y i).prob_nonneg (y i)]
    have hGT : ∀ f, G (T f) =
        ∏ i ∈ (Finset.univ : Finset (Fin m)).erase r, (Y i).prob (f i) := by
      intro f
      rw [hG_eq]
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ r := Finset.ne_of_mem_erase hi
      simp [T, hne]
    calc
      (∑ f ∈ Px, ∏ i ∈ (Finset.univ : Finset (Fin m)).erase r, (Y i).prob (f i))
          = ∑ f ∈ Px, G (T f) := by
            apply Finset.sum_congr rfl
            intro f hf
            rw [hGT]
      _ = ∑ y ∈ Px.image T, G y := by
            rw [Finset.sum_image]
            exact fun a ha b hb h => hTinj ha hb h
      _ ≤ ∑ y ∈ P', G y := by
            apply Finset.sum_le_sum_of_subset_of_nonneg himg
            intro y hy hy'
            exact hnonnegG y hy
      _ = 1 := by
            have hprod := Finset.prod_univ_sum
              (fun i : Fin m => if i = r then ({0} : Finset ℝ) else (Y i).supp)
              (fun i a => if i = r then (1 : ℝ) else (Y i).prob a)
            rw [← hprod]
            apply Finset.prod_eq_one
            intro i _
            by_cases hir : i = r
            · rw [hir]
              simp
            · simp [hir, (Y i).sum_eq_one]
  have hmul := mul_le_mul_of_nonneg_left hmain (FinDist.Q_nonneg (Y r))
  calc
    (Y r).Q * (∑ f ∈ Px, ∏ i ∈ (Finset.univ : Finset (Fin m)).erase r,
        (Y i).prob (f i)) ≤ (Y r).Q * 1 := hmul
    _ = (Y r).Q := mul_one _

lemma sumDist_Q_le {m : ℕ} (Y : Fin m → FinDist) (r : Fin m) :
    (sumDist Y).Q ≤ (Y r).Q := by
  obtain ⟨x, hx⟩ := (sumDist Y).exists_atom_eq_Q
  rw [← hx]
  exact sumDist_prob_le_Q Y r x

lemma sumDist_prob_expand {m : ℕ} (Y : Fin m → FinDist)
    {A : Fin m → Type*} [∀ r, Fintype (A r)]
    (w : ∀ r, A r → ℝ) (ν : ∀ r, A r → FinDist)
    (_hw_nonneg : ∀ r a, 0 ≤ w r a)
    (hprob : ∀ r x, (Y r).prob x = ∑ a, w r a * (ν r a).prob x)
    (hsupp : ∀ r a, (ν r a).supp ⊆ (Y r).supp) (x : ℝ) :
    (sumDist Y).prob x =
      ∑ φ : (r : Fin m) → A r,
        (∏ r : Fin m, w r (φ r)) * (sumDist (fun r => ν r (φ r))).prob x := by
  classical
  let P := Fintype.piFinset (fun r => (Y r).supp)
  let Px := P.filter (fun f : Fin m → ℝ => (∑ r : Fin m, f r) = x)
  have hL : (sumDist Y).prob x = ∑ f ∈ Px, ∏ r : Fin m, (Y r).prob (f r) :=
    sumDist_prob_eq_sum_filter Y x
  rw [hL]
  have hexpand : ∀ f ∈ Px, ∏ r : Fin m, (Y r).prob (f r) =
      ∑ φ : (r : Fin m) → A r,
        ∏ r : Fin m, (w r (φ r) * (ν r (φ r)).prob (f r)) := by
    intro f _
    calc
      ∏ r : Fin m, (Y r).prob (f r)
          = ∏ r : Fin m, ∑ a : A r, w r a * (ν r a).prob (f r) := by
            apply Finset.prod_congr rfl
            intro r _
            rw [hprob r (f r)]
      _ = ∑ φ : (r : Fin m) → A r,
            ∏ r : Fin m, (w r (φ r) * (ν r (φ r)).prob (f r)) :=
            Fintype.prod_sum (fun r a => w r a * (ν r a).prob (f r))
  calc
    (∑ f ∈ Px, ∏ r : Fin m, (Y r).prob (f r))
        = ∑ f ∈ Px, ∑ φ : (r : Fin m) → A r,
            ∏ r : Fin m, (w r (φ r) * (ν r (φ r)).prob (f r)) :=
          Finset.sum_congr rfl hexpand
    _ = ∑ φ : (r : Fin m) → A r, ∑ f ∈ Px,
            ∏ r : Fin m, (w r (φ r) * (ν r (φ r)).prob (f r)) :=
          Finset.sum_comm
    _ = ∑ φ : (r : Fin m) → A r, ∑ f ∈ Px,
            (∏ r : Fin m, w r (φ r)) *
              ∏ r : Fin m, (ν r (φ r)).prob (f r) := by
          apply Finset.sum_congr rfl
          intro φ _
          apply Finset.sum_congr rfl
          intro f _
          rw [Finset.prod_mul_distrib]
    _ = ∑ φ : (r : Fin m) → A r,
            (∏ r : Fin m, w r (φ r)) *
              ∑ f ∈ Px, ∏ r : Fin m, (ν r (φ r)).prob (f r) := by
          apply Finset.sum_congr rfl
          intro φ _
          rw [Finset.mul_sum]
    _ = ∑ φ : (r : Fin m) → A r,
            (∏ r : Fin m, w r (φ r)) * (sumDist (fun r => ν r (φ r))).prob x := by
          apply Finset.sum_congr rfl
          intro φ _
          congr 1
          symm
          exact sumDist_prob_eq_sum_of_supp_le (Y := fun r => ν r (φ r))
            (S := fun r => (Y r).supp) (fun r => hsupp r (φ r)) x

end FinDist

namespace FinDist

/-- Pushforward of a finitely-supported distribution along a real map. -/
def mapDist (μ : FinDist) (f : ℝ → ℝ) : FinDist where
  supp := μ.supp.image f
  prob y := ∑ x ∈ μ.supp, if f x = y then μ.prob x else 0
  nonneg := by
    intro y _
    apply Finset.sum_nonneg
    intro x _
    split_ifs with h
    · exact μ.prob_nonneg x
    · exact le_rfl
  sum_eq_one := by
    classical
    let S := μ.supp.image f
    have h1 : (∑ y ∈ S, ∑ x ∈ μ.supp, if f x = y then μ.prob x else 0)
        = ∑ y ∈ S, ∑ x ∈ μ.supp.filter (fun x => f x = y), μ.prob x := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_filter]
    rw [h1]
    have hmaps : ∀ x ∈ μ.supp, f x ∈ S := fun x hx =>
      Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hfib := Finset.sum_fiberwise_of_maps_to (s := μ.supp) (t := S)
      (g := f) hmaps (fun x => μ.prob x)
    rw [hfib, μ.sum_eq_one]
  zero_outside := by
    intro y hy
    apply Finset.sum_eq_zero
    intro x hx
    have hne : f x ≠ y := fun h => hy (Finset.mem_image.mpr ⟨x, hx, h⟩)
    simp [hne]

lemma mapDist_prob_of_inj (μ : FinDist) {f : ℝ → ℝ}
    (hf : Set.InjOn f (μ.supp : Set ℝ)) {x : ℝ} (hx : x ∈ μ.supp) :
    (mapDist μ f).prob (f x) = μ.prob x := by
  classical
  unfold mapDist
  have hsum : (∑ a ∈ μ.supp, if f a = f x then μ.prob a else 0) = μ.prob x := by
    have hfx : (if f x = f x then μ.prob x else 0) = μ.prob x := by simp
    rw [← hfx]
    apply Finset.sum_eq_single x
    · intro a ha hne
      have hne' : f a ≠ f x := fun h => hne (hf ha hx h)
      simp [hne']
    · intro hxnot
      exact (hxnot hx).elim
  exact hsum

lemma mapDist_Q_eq (μ : FinDist) {f : ℝ → ℝ}
    (hf : Set.InjOn f (μ.supp : Set ℝ)) :
    (mapDist μ f).Q = μ.Q := by
  apply le_antisymm
  · obtain ⟨y, hy⟩ := (mapDist μ f).exists_atom_eq_Q
    rw [← hy]
    by_cases hpos : 0 < (mapDist μ f).prob y
    · have hy_mem : y ∈ (mapDist μ f).supp := by
        by_contra hnot
        have := (mapDist μ f).zero_outside y hnot
        linarith
      change y ∈ μ.supp.image f at hy_mem
      rcases Finset.mem_image.mp hy_mem with ⟨x, hx, rfl⟩
      rw [mapDist_prob_of_inj μ hf hx]
      exact μ.prob_le_Q x
    · have hnonpos : (mapDist μ f).prob y ≤ 0 := le_of_not_gt hpos
      have := (mapDist μ f).prob_nonneg y
      have hzero : (mapDist μ f).prob y = 0 := le_antisymm hnonpos this
      rw [hzero]
      exact μ.Q_nonneg
  · obtain ⟨x, hx⟩ := μ.exists_atom_eq_Q
    have hx_mem : x ∈ μ.supp := by
      by_contra hnot
      have hz := μ.zero_outside x hnot
      have hpos : 0 < μ.Q := μ.Q_pos
      rw [hx] at hz
      linarith
    have hprob := mapDist_prob_of_inj μ hf hx_mem
    rw [← hx]
    calc
      μ.prob x = (mapDist μ f).prob (f x) := hprob.symm
      _ ≤ (mapDist μ f).Q := (mapDist μ f).prob_le_Q (f x)

lemma mapDist_supp_mem (μ : FinDist) (f : ℝ → ℝ) (x : ℝ) (hx : x ∈ μ.supp) :
    f x ∈ (mapDist μ f).supp := by
  change f x ∈ μ.supp.image f
  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

lemma mem_supp_of_prob_pos (μ : FinDist) {x : ℝ} (h : 0 < μ.prob x) : x ∈ μ.supp := by
  by_contra hnot
  have := μ.zero_outside x hnot
  linarith

end FinDist

/-! ## Uniform distributions on strictly increasing `m`-point sets -/

/-- Uniform distribution on the finset image of `c : Fin m → ℝ`. -/
def uniformFinDist {m : ℕ} (hm : 0 < m) (c : Fin m → ℝ) : FinDist where
  supp := Finset.univ.image c
  prob := fun x =>
    ((Finset.univ.filter fun v : Fin m => c v = x).card : ℝ) / (m : ℝ)
  nonneg := by
    intro x _
    positivity
  sum_eq_one := by
    classical
    let S := Finset.univ.image c
    have hfiber : (∑ x ∈ S,
        ((Finset.univ.filter fun v : Fin m => c v = x).card : ℝ) / (m : ℝ))
        = ((∑ x ∈ S,
            ((Finset.univ.filter fun v : Fin m => c v = x).card : ℝ))) / (m : ℝ) := by
      rw [Finset.sum_div]
    rw [hfiber]
    have hcard : (∑ x ∈ S, ((Finset.univ.filter fun v : Fin m => c v = x).card : ℝ))
        = (m : ℝ) := by
      have hnat : (∑ x ∈ S, (Finset.univ.filter fun v : Fin m => c v = x).card) = m := by
        have h := Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Fin m))) (t := S) (f := c)
          (fun v hv => Finset.mem_image.mpr ⟨v, hv, rfl⟩)
        simpa [S] using h.symm
      exact_mod_cast hnat
    rw [hcard]
    have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
    field_simp [hmne]
  zero_outside := by
    intro x hx
    have hempty : (Finset.univ.filter fun v : Fin m => c v = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ h
      exact hx (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, h⟩)
    simp [hempty]

lemma uniformFinDist_prob_self {m : ℕ} (hm : 0 < m) (c : Fin m → ℝ)
    (hc : Function.Injective c) (v : Fin m) :
    (uniformFinDist hm c).prob (c v) = 1 / (m : ℝ) := by
  classical
  change (((Finset.univ.filter fun u : Fin m => c u = c v).card : ℝ) / (m : ℝ)) =
    1 / (m : ℝ)
  have hfiber : (Finset.univ.filter fun u : Fin m => c u = c v) = {v} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hc h, fun h => by rw [h]⟩
  rw [hfiber]
  simp [one_div]

lemma uniformFinDist_prob_of_not_mem {m : ℕ} (hm : 0 < m) (c : Fin m → ℝ)
    {x : ℝ} (hx : x ∉ Finset.univ.image c) :
    (uniformFinDist hm c).prob x = 0 := by
  unfold uniformFinDist
  have hempty : (Finset.univ.filter fun v : Fin m => c v = x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v _ hv
    exact hx (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv⟩)
  simp [hempty]

namespace FinDist

lemma sumDist_uniformFinDist_prob {k m : ℕ} (hm : 0 < m)
    (c : Fin k → Fin m → ℝ) (hc : ∀ r, Function.Injective (c r)) (x : ℝ) :
    (sumDist (fun r => uniformFinDist hm (c r))).prob x =
      ((Finset.univ.filter fun g : Fin k → Fin m =>
        (∑ r : Fin k, c r (g r)) = x).card : ℝ) / (m : ℝ) ^ k := by
  classical
  let S : Fin k → Finset ℝ := fun r => Finset.univ.image (c r)
  let G : Finset (Fin k → Fin m) :=
    Finset.univ.filter fun g : Fin k → Fin m => (∑ r : Fin k, c r (g r)) = x
  let T : Finset (Fin k → ℝ) :=
    (Fintype.piFinset S).filter fun f : Fin k → ℝ => (∑ r : Fin k, f r) = x
  have hprob : (sumDist (fun r => uniformFinDist hm (c r))).prob x =
      ∑ f ∈ T, ∏ r : Fin k, (uniformFinDist hm (c r)).prob (f r) := by
    have h := sumDist_prob_eq_sum_filter (fun r => uniformFinDist hm (c r)) x
    have hSfun : (fun r : Fin k => (uniformFinDist hm (c r)).supp) = S := by
      funext r
      rfl
    rw [hSfun] at h
    simpa [T] using h
  have hsum_bij : (∑ f ∈ T, ∏ r : Fin k, (uniformFinDist hm (c r)).prob (f r))
      = ∑ g ∈ G, (∏ r : Fin k, (uniformFinDist hm (c r)).prob (c r (g r))) := by
    have hbij : (∑ g ∈ G, (∏ r : Fin k, (uniformFinDist hm (c r)).prob (c r (g r))))
        = ∑ f ∈ T, ∏ r : Fin k, (uniformFinDist hm (c r)).prob (f r) := by
      apply Finset.sum_bij (fun g _ => fun r : Fin k => c r (g r))
      · intro g hg
        rw [Finset.mem_filter] at hg ⊢
        refine ⟨?_, hg.2⟩
        rw [Fintype.mem_piFinset]
        intro r
        exact Finset.mem_image.mpr ⟨g r, Finset.mem_univ _, rfl⟩
      · intro g1 _ g2 _ h
        funext r
        exact hc r (congrFun h r)
      · intro f hf
        rw [Finset.mem_filter] at hf
        have hmem : ∀ r, f r ∈ S r := fun r =>
          Fintype.mem_piFinset.mp hf.1 r
        choose g hg using fun r => Finset.mem_image.mp (hmem r)
        refine ⟨g, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hfg : (fun r => c r (g r)) = f := by
            funext r
            exact (hg r).2
          rw [hfg]
          exact hf.2
        · funext r
          exact (hg r).2
      · intro g _
        rfl
    exact hbij.symm
  have hterm : ∀ g : Fin k → Fin m,
      (∏ r : Fin k, (uniformFinDist hm (c r)).prob (c r (g r))) =
      1 / (m : ℝ) ^ k := by
    intro g
    have h1 : ∀ r : Fin k,
        (uniformFinDist hm (c r)).prob (c r (g r)) = 1 / (m : ℝ) :=
      fun r => uniformFinDist_prob_self hm (c r) (hc r) (g r)
    rw [Finset.prod_congr rfl (fun r _ => h1 r)]
    simp [one_div, Finset.prod_const]
  rw [hprob, hsum_bij]
  rw [Finset.sum_congr rfl (fun g _ => hterm g)]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hGcard : (G.card : ℝ) * (1 / (m : ℝ) ^ k) = (G.card : ℝ) / (m : ℝ) ^ k := by
    ring
  rw [hGcard]

end FinDist

/-! ### Antichain bound for strictly monotone variable tables -/

lemma uniform_sum_prob_le {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (c : Fin k → Fin m → ℝ) (hc : ∀ r, StrictMono (c r)) (x : ℝ) :
    (FinDist.sumDist (fun r =>
      uniformFinDist (by omega : 0 < m) (c r))).prob x ≤
      (1 + 3 * Real.sqrt (3 / 2)) / ((m : ℝ) * Real.sqrt (k : ℝ)) := by
  classical
  have hm0 : 0 < m := by omega
  have hprob := FinDist.sumDist_uniformFinDist_prob hm0 c
    (fun r => (hc r).injective) x
  let G : Finset (Fin k → Fin m) :=
    Finset.univ.filter fun g : Fin k → Fin m =>
      (∑ r : Fin k, c r (g r)) = x
  let M : Finset (Fin k → Fin m) :=
    Finset.univ.filter fun g : Fin k → Fin m =>
      (∑ r : Fin k, (g r).val) = k * (m - 1) / 2
  have hanti : ∀ g ∈ G, ∀ h ∈ G, g ≤ h → g = h := by
    intro g hg h hh hle
    by_contra hne
    have hex : ∃ r, g r ≠ h r := by
      by_contra hno
      push Not at hno
      exact hne (funext hno)
    obtain ⟨r0, hr0⟩ := hex
    have hlt0 : g r0 < h r0 := lt_of_le_of_ne (hle r0) hr0
    have hsum_lt : (∑ r : Fin k, c r (g r)) < (∑ r : Fin k, c r (h r)) := by
      apply Finset.sum_lt_sum
      · intro r _
        exact (hc r).monotone (hle r)
      · exact ⟨r0, Finset.mem_univ _, hc r0 hlt0⟩
    have hgx : (∑ r : Fin k, c r (g r)) = x := (Finset.mem_filter.mp hg).2
    have hhx : (∑ r : Fin k, c r (h r)) = x := (Finset.mem_filter.mp hh).2
    linarith
  have hD : SCD (Fin k → Fin m) (fun g => ∑ r : Fin k, (g r).val) (k * (m - 1)) :=
    scdFinFun m (by omega) k
  have hcard : G.card ≤ M.card := by
    exact SCD.card_antichain_le hD G hanti
  calc
    (FinDist.sumDist (fun r =>
      uniformFinDist (by omega : 0 < m) (c r))).prob x
        = (G.card : ℝ) / (m : ℝ) ^ k := hprob
    _ ≤ (M.card : ℝ) / (m : ℝ) ^ k := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ (1 + 3 * Real.sqrt (3 / 2)) / ((m : ℝ) * Real.sqrt (k : ℝ)) := by
          simpa [M] using mid_layer_card_le (n := m) (k := k) hm hk

/-! ### Effective support, quantiles, and breakpoints for the `m`-splitting -/

def posSupp (μ : FinDist) : Finset ℝ :=
  μ.supp.filter fun x => 0 < μ.prob x

def posCard (μ : FinDist) : ℕ := (posSupp μ).card

lemma posSupp_subset (μ : FinDist) : posSupp μ ⊆ μ.supp :=
  Finset.filter_subset _ _

lemma sum_posSupp_eq_one (μ : FinDist) : ∑ x ∈ posSupp μ, μ.prob x = 1 := by
  rw [← μ.sum_eq_one]
  apply Finset.sum_subset (posSupp_subset μ)
  intro x hx hxpos
  have hnonpos : ¬ 0 < μ.prob x := fun hpos =>
    hxpos (Finset.mem_filter.mpr ⟨hx, hpos⟩)
  have hnn := μ.nonneg x hx
  linarith

lemma posSupp_nonempty (μ : FinDist) : (posSupp μ).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := sum_posSupp_eq_one μ
  rw [h] at hsum
  simp at hsum

lemma posCard_pos (μ : FinDist) : 0 < posCard μ :=
  Finset.card_pos.mpr (posSupp_nonempty μ)

lemma mem_posSupp_iff {μ : FinDist} {x : ℝ} :
    x ∈ posSupp μ ↔ x ∈ μ.supp ∧ 0 < μ.prob x := by
  simp [posSupp]

def sortedVal (μ : FinDist) : Fin (posCard μ) → ℝ :=
  fun i => ((posSupp μ).orderEmbOfFin (by rfl)) i

lemma sortedVal_mem (μ : FinDist) (i : Fin (posCard μ)) :
    sortedVal μ i ∈ posSupp μ :=
  (posSupp μ).orderEmbOfFin_mem (by rfl) i

lemma sortedVal_strictMono (μ : FinDist) : StrictMono (sortedVal μ) := by
  intro i j hij
  exact ((posSupp μ).orderEmbOfFin (by rfl)).lt_iff_lt.mpr hij

lemma sortedVal_injective (μ : FinDist) : Function.Injective (sortedVal μ) :=
  (sortedVal_strictMono μ).injective

def sortedProb (μ : FinDist) (i : Fin (posCard μ)) : ℝ :=
  μ.prob (sortedVal μ i)

lemma sortedProb_pos (μ : FinDist) (i : Fin (posCard μ)) : 0 < sortedProb μ i :=
  (mem_posSupp_iff.mp (sortedVal_mem μ i)).2

def cumFn (μ : FinDist) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, if h : j < posCard μ then sortedProb μ ⟨j, h⟩ else 0

lemma cumFn_zero (μ : FinDist) : cumFn μ 0 = 0 := by
  simp [cumFn]

lemma cumFn_succ (μ : FinDist) {i : ℕ} (hi : i < posCard μ) :
    cumFn μ (i + 1) = cumFn μ i + sortedProb μ ⟨i, hi⟩ := by
  unfold cumFn
  rw [Finset.sum_range_succ]
  simp [hi]

lemma cumFn_posCard (μ : FinDist) : cumFn μ (posCard μ) = 1 := by
  classical
  let s := posCard μ
  have hsum : cumFn μ s = ∑ i : Fin s, sortedProb μ i := by
    unfold cumFn
    have h := Fin.sum_univ_eq_sum_range
      (fun j => if h : j < s then sortedProb μ ⟨j, h⟩ else 0) s
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.val < s := i.isLt
    simp [hi]
  rw [hsum]
  have himg : (Finset.univ : Finset (Fin s)).image (sortedVal μ) = posSupp μ := by
    change Finset.univ.image
      (fun i : Fin (posCard μ) => ((posSupp μ).orderEmbOfFin (by rfl)) i) = posSupp μ
    exact Finset.image_orderEmbOfFin_univ (posSupp μ) (by rfl)
  change (∑ i : Fin s, μ.prob (sortedVal μ i)) = 1
  rw [← Finset.sum_image (f := μ.prob) (s := (Finset.univ : Finset (Fin s)))
    (g := sortedVal μ) (fun a _ b _ h => sortedVal_injective μ h)]
  rw [himg]
  exact sum_posSupp_eq_one μ

lemma cumFn_step_pos (μ : FinDist) {i : ℕ} (hi : i < posCard μ) :
    cumFn μ i < cumFn μ (i + 1) := by
  rw [cumFn_succ μ hi]
  have := sortedProb_pos μ ⟨i, hi⟩
  linarith

lemma cumFn_mono (μ : FinDist) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ posCard μ) :
    cumFn μ i ≤ cumFn μ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
      have hk : k < posCard μ := by omega
      have h1 : cumFn μ i ≤ cumFn μ k := ih (by omega)
      have h2 : cumFn μ k < cumFn μ (k + 1) := cumFn_step_pos μ hk
      linarith

lemma cumFn_lt_of_lt (μ : FinDist) {i j : ℕ} (hij : i < j) (hj : j ≤ posCard μ) :
    cumFn μ i < cumFn μ j := by
  have hi : i < posCard μ := by omega
  have h1 : cumFn μ i < cumFn μ (i + 1) := cumFn_step_pos μ hi
  have h2 : cumFn μ (i + 1) ≤ cumFn μ j := cumFn_mono μ (by omega) hj
  linarith

lemma cumFn_nonneg (μ : FinDist) (n : ℕ) : 0 ≤ cumFn μ n := by
  unfold cumFn
  apply Finset.sum_nonneg
  intro j _
  split_ifs with h
  · exact le_of_lt (sortedProb_pos μ ⟨j, h⟩)
  · exact le_rfl

def cumFilter (μ : FinDist) (u : ℝ) : Finset (Fin (posCard μ)) :=
  Finset.univ.filter fun i => cumFn μ i.val ≤ u

lemma cumFilter_nonempty (μ : FinDist) {u : ℝ} (hu : 0 ≤ u) :
    (cumFilter μ u).Nonempty := by
  refine ⟨⟨0, posCard_pos μ⟩, ?_⟩
  simp [cumFilter, cumFn_zero, hu]

noncomputable def quantIndex (μ : FinDist) (u : ℝ) : Fin (posCard μ) :=
  if h : 0 ≤ u ∧ u < 1 then
    (cumFilter μ u).max' (cumFilter_nonempty μ h.1)
  else ⟨0, posCard_pos μ⟩

lemma quantIndex_spec (μ : FinDist) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    cumFn μ (quantIndex μ u).val ≤ u ∧
      u < cumFn μ ((quantIndex μ u).val + 1) := by
  classical
  have hu : 0 ≤ u ∧ u < 1 := ⟨hu0, hu1⟩
  have hmem : quantIndex μ u ∈ cumFilter μ u := by
    simp only [quantIndex, dif_pos hu]
    exact Finset.max'_mem _ _
  have hle : cumFn μ (quantIndex μ u).val ≤ u := by
    simpa [cumFilter] using hmem
  refine ⟨hle, ?_⟩
  by_contra hnot
  have hge : cumFn μ ((quantIndex μ u).val + 1) ≤ u := le_of_not_gt hnot
  by_cases hlt : (quantIndex μ u).val + 1 < posCard μ
  · let i1 : Fin (posCard μ) := ⟨(quantIndex μ u).val + 1, hlt⟩
    have hmem1 : i1 ∈ cumFilter μ u := by
      simp only [cumFilter, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [i1] using hge
    have hmax : i1 ≤ quantIndex μ u := by
      simp only [quantIndex, dif_pos hu]
      exact Finset.le_max' _ i1 hmem1
    have hval : i1.val ≤ (quantIndex μ u).val := hmax
    change (quantIndex μ u).val + 1 ≤ (quantIndex μ u).val at hval
    omega
  · have heq : (quantIndex μ u).val + 1 = posCard μ := by
      have := (quantIndex μ u).isLt
      omega
    rw [heq, cumFn_posCard] at hge
    linarith

lemma quantIndex_eq_iff (μ : FinDist) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (i : Fin (posCard μ)) :
    quantIndex μ u = i ↔ cumFn μ i.val ≤ u ∧ u < cumFn μ (i.val + 1) := by
  classical
  constructor
  · intro h
    have hspec := quantIndex_spec μ hu0 hu1
    rw [h] at hspec
    exact hspec
  · intro hi
    have hu : 0 ≤ u ∧ u < 1 := ⟨hu0, hu1⟩
    have hmem : i ∈ cumFilter μ u := by simp [cumFilter, hi.1]
    have hmax : i ≤ quantIndex μ u := by
      simp only [quantIndex, dif_pos hu]
      exact Finset.le_max' _ i hmem
    have hqi := quantIndex_spec μ hu0 hu1
    by_contra hne
    have hlt : i < quantIndex μ u := lt_of_le_of_ne hmax (Ne.symm hne)
    have hval_lt : i.val < (quantIndex μ u).val := hlt
    have hmono : cumFn μ (i.val + 1) ≤ cumFn μ (quantIndex μ u).val :=
      cumFn_mono μ (by omega) (by have := (quantIndex μ u).isLt; omega)
    linarith [hi.2, hqi.1, hmono]

def quantVal (μ : FinDist) (u : ℝ) : ℝ :=
  sortedVal μ (quantIndex μ u)

lemma quantVal_eq_iff (μ : FinDist) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (i : Fin (posCard μ)) :
    quantVal μ u = sortedVal μ i ↔
      cumFn μ i.val ≤ u ∧ u < cumFn μ (i.val + 1) := by
  constructor
  · intro h
    have hidx : quantIndex μ u = i := sortedVal_injective μ h
    exact (quantIndex_eq_iff μ hu0 hu1 i).mp hidx
  · intro hi
    exact congrArg (sortedVal μ) ((quantIndex_eq_iff μ hu0 hu1 i).mpr hi)

lemma quantIndex_mono (μ : FinDist) {u1 u2 : ℝ} (hu1 : 0 ≤ u1) (hu1' : u1 < 1)
    (hu2 : 0 ≤ u2) (hu2' : u2 < 1) (hle : u1 ≤ u2) :
    quantIndex μ u1 ≤ quantIndex μ u2 := by
  classical
  have hmem : quantIndex μ u1 ∈ cumFilter μ u2 := by
    simp only [cumFilter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_trans (quantIndex_spec μ hu1 hu1').1 hle
  have hmax : quantIndex μ u1 ≤ (cumFilter μ u2).max'
      (cumFilter_nonempty μ hu2) :=
    Finset.le_max' _ _ hmem
  simpa [quantIndex, show 0 ≤ u2 ∧ u2 < 1 from ⟨hu2, hu2'⟩] using hmax

/-! ### Breakpoints and the `m`-splitting -/

def breakSet (μ : FinDist) (m : ℕ) : Finset ℝ :=
  insert 1 ((Finset.range (posCard μ + 1)).image fun i : ℕ =>
    Int.fract ((m : ℝ) * cumFn μ i))

def breakN (μ : FinDist) (m : ℕ) : ℕ := (breakSet μ m).card

def breakVal (μ : FinDist) (m : ℕ) : Fin (breakN μ m) → ℝ :=
  fun i => (breakSet μ m).orderEmbOfFin (by rfl) i

lemma zero_mem_breakSet (μ : FinDist) (m : ℕ) : (0 : ℝ) ∈ breakSet μ m := by
  unfold breakSet
  apply Finset.mem_insert.mpr
  right
  refine Finset.mem_image.mpr ⟨0, by simp, ?_⟩
  simp [cumFn_zero]

lemma one_mem_breakSet (μ : FinDist) (m : ℕ) : (1 : ℝ) ∈ breakSet μ m := by
  unfold breakSet
  exact Finset.mem_insert_self _ _

lemma mem_breakSet_bounds {μ : FinDist} {m : ℕ} {x : ℝ} (hx : x ∈ breakSet μ m) :
    0 ≤ x ∧ x ≤ 1 := by
  unfold breakSet at hx
  rw [Finset.mem_insert] at hx
  rcases hx with rfl | hx
  · norm_num
  · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    have h1 := Int.fract_nonneg ((m : ℝ) * cumFn μ i)
    have h2 := Int.fract_lt_one ((m : ℝ) * cumFn μ i)
    exact ⟨h1, le_of_lt h2⟩

lemma breakSet_min (μ : FinDist) (m : ℕ) (hN : (breakSet μ m).Nonempty) :
    (breakSet μ m).min' hN = 0 := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (zero_mem_breakSet μ m)
  · have hmem := Finset.min'_mem _ hN
    exact (mem_breakSet_bounds hmem).1

lemma breakSet_max (μ : FinDist) (m : ℕ) (hN : (breakSet μ m).Nonempty) :
    (breakSet μ m).max' hN = 1 := by
  apply le_antisymm
  · have hmem := Finset.max'_mem _ hN
    exact (mem_breakSet_bounds hmem).2
  · exact Finset.le_max' _ _ (one_mem_breakSet μ m)

lemma breakN_ge_two (μ : FinDist) (m : ℕ) : 2 ≤ breakN μ m := by
  have hsub : ({0, 1} : Finset ℝ) ⊆ breakSet μ m := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact zero_mem_breakSet μ m
    · exact one_mem_breakSet μ m
  have hcard := Finset.card_le_card hsub
  simpa [breakN] using hcard

lemma breakN_pos (μ : FinDist) (m : ℕ) : 0 < breakN μ m := by
  have := breakN_ge_two μ m
  omega

lemma breakVal_mem (μ : FinDist) (m : ℕ) (i : Fin (breakN μ m)) :
    breakVal μ m i ∈ breakSet μ m :=
  (breakSet μ m).orderEmbOfFin_mem (by rfl) i

lemma breakVal_strictMono (μ : FinDist) (m : ℕ) : StrictMono (breakVal μ m) := by
  intro i j hij
  exact ((breakSet μ m).orderEmbOfFin (by rfl)).lt_iff_lt.mpr hij

lemma breakVal_injective (μ : FinDist) (m : ℕ) : Function.Injective (breakVal μ m) :=
  (breakVal_strictMono μ m).injective

lemma breakVal_bounds (μ : FinDist) (m : ℕ) (i : Fin (breakN μ m)) :
    0 ≤ breakVal μ m i ∧ breakVal μ m i ≤ 1 :=
  mem_breakSet_bounds (breakVal_mem μ m i)

lemma breakVal_zero (μ : FinDist) (m : ℕ) :
    breakVal μ m ⟨0, breakN_pos μ m⟩ = 0 := by
  unfold breakVal
  have h0 := Finset.orderEmbOfFin_zero (s := breakSet μ m) (by rfl) (breakN_pos μ m)
  convert h0.trans (breakSet_min μ m _)

lemma breakVal_last (μ : FinDist) (m : ℕ) :
    breakVal μ m ⟨breakN μ m - 1, by have := breakN_pos μ m; omega⟩ = 1 := by
  unfold breakVal
  have h1 := Finset.orderEmbOfFin_last (s := breakSet μ m) (by rfl) (breakN_pos μ m)
  convert h1.trans (breakSet_max μ m _)

def breakSeq (μ : FinDist) (m : ℕ) (i : ℕ) : ℝ :=
  if h : i < breakN μ m then breakVal μ m ⟨i, h⟩ else 1

lemma breakSeq_of_lt (μ : FinDist) (m : ℕ) {i : ℕ} (hi : i < breakN μ m) :
    breakSeq μ m i = breakVal μ m ⟨i, hi⟩ := by
  simp [breakSeq, hi]

lemma breakSeq_N (μ : FinDist) (m : ℕ) : breakSeq μ m (breakN μ m) = 1 := by
  simp [breakSeq]

lemma breakSeq_zero (μ : FinDist) (m : ℕ) : breakSeq μ m 0 = 0 := by
  rw [breakSeq_of_lt μ m (breakN_pos μ m)]
  have : (⟨0, breakN_pos μ m⟩ : Fin (breakN μ m)) = ⟨0, breakN_pos μ m⟩ := rfl
  exact breakVal_zero μ m

def splitWeight (μ : FinDist) (m : ℕ) (a : Fin (breakN μ m)) : ℝ :=
  breakSeq μ m (a.val + 1) - breakSeq μ m a.val

lemma splitWeight_nonneg (μ : FinDist) (m : ℕ) (a : Fin (breakN μ m)) :
    0 ≤ splitWeight μ m a := by
  unfold splitWeight
  by_cases h : a.val + 1 < breakN μ m
  · rw [breakSeq_of_lt μ m h, breakSeq_of_lt μ m a.isLt]
    have hlt : (⟨a.val, a.isLt⟩ : Fin (breakN μ m)) < ⟨a.val + 1, h⟩ := by
      simp [Fin.lt_def]
    exact le_of_lt (sub_pos.mpr (breakVal_strictMono μ m hlt))
  · have heq : a.val + 1 = breakN μ m := by
      have := a.isLt
      omega
    have ha : a = ⟨breakN μ m - 1, by have := breakN_pos μ m; omega⟩ := by
      apply Fin.ext
      change a.val = breakN μ m - 1
      omega
    rw [heq, breakSeq_N, breakSeq_of_lt μ m a.isLt, ha, breakVal_last]
    norm_num

lemma splitWeight_sum (μ : FinDist) (m : ℕ) :
    ∑ a : Fin (breakN μ m), splitWeight μ m a = 1 := by
  unfold splitWeight
  rw [Fin.sum_univ_eq_sum_range
    (fun i => breakSeq μ m (i + 1) - breakSeq μ m i) (breakN μ m)]
  rw [Finset.sum_range_sub]
  rw [breakSeq_N, breakSeq_zero]
  norm_num

def splitRep (μ : FinDist) (m : ℕ) (a : Fin (breakN μ m)) : ℝ :=
  if h : a.val + 1 < breakN μ m then
    (breakVal μ m a + breakVal μ m ⟨a.val + 1, h⟩) / 2
  else 1 / 2

lemma splitRep_bounds (μ : FinDist) (m : ℕ) (a : Fin (breakN μ m)) :
    0 < splitRep μ m a ∧ splitRep μ m a < 1 := by
  unfold splitRep
  by_cases h : a.val + 1 < breakN μ m
  · rw [dif_pos h]
    have hb1 := breakVal_bounds μ m a
    have hb2 := breakVal_bounds μ m ⟨a.val + 1, h⟩
    have hlt : breakVal μ m a < breakVal μ m ⟨a.val + 1, h⟩ :=
      breakVal_strictMono μ m (by simp [Fin.lt_def])
    constructor <;> linarith
  · rw [dif_neg h]
    norm_num

def splitVal (μ : FinDist) (m : ℕ) (a : Fin (breakN μ m)) (v : Fin m) : ℝ :=
  quantVal μ (((v.val : ℝ) + splitRep μ m a) / (m : ℝ))

lemma splitQuot_mem (m : ℕ) (hm : 0 < m) (v : Fin m) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    0 ≤ ((v.val : ℝ) + r) / (m : ℝ) ∧ ((v.val : ℝ) + r) / (m : ℝ) < 1 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  constructor
  · apply div_nonneg
    · positivity
    · linarith
  · rw [div_lt_iff₀ hmR]
    have hv : (v.val : ℝ) + 1 ≤ (m : ℝ) := by
      have := v.isLt
      exact_mod_cast (show v.val + 1 ≤ m by omega)
    nlinarith [one_mul (m : ℝ)]

lemma splitVal_strictMono (μ : FinDist) (m : ℕ) (hm : 0 < m)
    (hmax : ∀ i : Fin (posCard μ), sortedProb μ i ≤ 1 / (m : ℝ))
    (a : Fin (breakN μ m)) : StrictMono (splitVal μ m a) := by
  classical
  intro v1 v2 hv
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr := splitRep_bounds μ m a
  set r : ℝ := splitRep μ m a with hrdef
  set u1 : ℝ := ((v1.val : ℝ) + r) / (m : ℝ) with hu1def
  set u2 : ℝ := ((v2.val : ℝ) + r) / (m : ℝ) with hu2def
  have hb1 := splitQuot_mem m hm v1 hr.1 hr.2
  have hb2 := splitQuot_mem m hm v2 hr.1 hr.2
  have hvlt : (v1.val : ℝ) < (v2.val : ℝ) := by exact_mod_cast hv
  have hu_lt : u1 < u2 := by
    apply div_lt_div_of_pos_right _ hmR
    linarith
  have hle_idx : quantIndex μ u1 ≤ quantIndex μ u2 :=
    quantIndex_mono μ hb1.1 hb1.2 hb2.1 hb2.2 (le_of_lt hu_lt)
  unfold splitVal quantVal
  change sortedVal μ (quantIndex μ u1) < sortedVal μ (quantIndex μ u2)
  rcases lt_or_eq_of_le hle_idx with hlt_idx | heq_idx
  · exact sortedVal_strictMono μ hlt_idx
  · exfalso
    let i : Fin (posCard μ) := quantIndex μ u1
    have hs1 := quantIndex_spec μ hb1.1 hb1.2
    have hs2 := quantIndex_spec μ hb2.1 hb2.2
    have hqi2 : quantIndex μ u2 = i := heq_idx.symm
    have hs2' : cumFn μ i.val ≤ u2 ∧ u2 < cumFn μ (i.val + 1) := by
      rw [← hqi2]
      exact hs2
    have hsp : sortedProb μ i = cumFn μ (i.val + 1) - cumFn μ i.val := by
      rw [cumFn_succ μ i.isLt]
      ring
    have hgap_lt : u2 - u1 < 1 / (m : ℝ) := by
      have hlt : u2 - u1 < cumFn μ (i.val + 1) - cumFn μ i.val := by
        linarith [hs1.1, hs2'.2]
      have hle_sp : sortedProb μ i ≤ 1 / (m : ℝ) := hmax i
      linarith
    have hgap_ge : 1 / (m : ℝ) ≤ u2 - u1 := by
      have hdiff : u2 - u1 = ((v2.val : ℝ) - (v1.val : ℝ)) / (m : ℝ) := by
        rw [hu1def, hu2def]
        field_simp [ne_of_gt hmR]
        ring
      rw [hdiff]
      have hnum : (1 : ℝ) ≤ (v2.val : ℝ) - (v1.val : ℝ) := by
        have : v1.val + 1 ≤ v2.val := hv
        have hcast : (v1.val : ℝ) + 1 ≤ (v2.val : ℝ) := by exact_mod_cast this
        linarith
      exact div_le_div_of_nonneg_right hnum (le_of_lt hmR)
    linarith

lemma cumFn_le_one (μ : FinDist) {n : ℕ} (hn : n ≤ posCard μ) :
    cumFn μ n ≤ 1 := by
  rw [← cumFn_posCard μ]
  exact cumFn_mono μ hn le_rfl

lemma card_fin_interval (m : ℕ) {A B r : ℝ}
    (hA0 : 0 ≤ A) (hAB : A ≤ B) (hBm : B ≤ (m : ℝ))
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ((Finset.univ.filter fun v : Fin m =>
        A ≤ (v.val : ℝ) + r ∧ (v.val : ℝ) + r < B).card : ℝ) =
      ((Int.ceil (B - r) - Int.ceil (A - r) : ℤ) : ℝ) := by
  classical
  let lo : ℤ := Int.ceil (A - r)
  let hi : ℤ := Int.ceil (B - r)
  let s : Finset (Fin m) := Finset.univ.filter fun v : Fin m =>
    A ≤ (v.val : ℝ) + r ∧ (v.val : ℝ) + r < B
  let t : Finset ℤ := Finset.Ico lo hi
  have hlo_nonneg : 0 ≤ lo := by
    have hlt : (-1 : ℤ) < lo := by
      rw [show lo = Int.ceil (A - r) from rfl, Int.lt_ceil]
      norm_num
      linarith
    omega
  have hhi_le : hi ≤ (m : ℤ) := by
    rw [show hi = Int.ceil (B - r) from rfl, Int.ceil_le]
    push_cast
    linarith
  have hlo_le_hi : lo ≤ hi := by
    rw [show lo = Int.ceil (A - r) from rfl, show hi = Int.ceil (B - r) from rfl,
      Int.ceil_le]
    have := Int.le_ceil (B - r)
    linarith
  have hcard : s.card = t.card := by
    apply Finset.card_bij (fun (v : Fin m) _ => (v.val : ℤ))
    · intro v hv
      rw [Finset.mem_filter] at hv
      rw [Finset.mem_Ico]
      have hcast : ((v.val : ℤ) : ℝ) = (v.val : ℝ) := by push_cast; rfl
      constructor
      · rw [show lo = Int.ceil (A - r) from rfl, Int.ceil_le]
        linarith [hv.2.1, hcast]
      · rw [show hi = Int.ceil (B - r) from rfl, Int.lt_ceil]
        linarith [hv.2.2, hcast]
    · intro v1 _ v2 _ h
      apply Fin.ext
      exact_mod_cast h
    · intro z hz
      rw [Finset.mem_Ico] at hz
      have hz0 : 0 ≤ z := le_trans hlo_nonneg hz.1
      have hz_toNat : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
      have hzlt : z.toNat < m := by
        have h1 : ((z.toNat : ℕ) : ℤ) < (m : ℤ) := by
          rw [hz_toNat]
          exact lt_of_lt_of_le hz.2 hhi_le
        exact_mod_cast h1
      let v : Fin m := ⟨z.toNat, hzlt⟩
      have hvalz : (v.val : ℤ) = z := hz_toNat
      refine ⟨v, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ v, ?_, ?_⟩
        · have h1 : lo ≤ (v.val : ℤ) := by rw [hvalz]; exact hz.1
          have h2 : A - r ≤ (v.val : ℝ) := by
            have h3 := (Int.ceil_le.mp (by simpa [lo] using h1) : A - r ≤ ((v.val : ℤ) : ℝ))
            simpa using h3
          linarith
        · have h1 : (v.val : ℤ) < hi := by rw [hvalz]; exact hz.2
          have h2 : (v.val : ℝ) < B - r := by
            have h3 := (Int.lt_ceil.mp (by simpa [hi] using h1) :
              ((v.val : ℤ) : ℝ) < B - r)
            simpa using h3
          linarith
      · exact hvalz
  rw [show s.card = (hi - lo).toNat by
    rw [hcard]
    exact Int.card_Ico lo hi]
  have hnonneg : 0 ≤ hi - lo := sub_nonneg.mpr hlo_le_hi
  have hcast := Int.toNat_of_nonneg hnonneg
  have hcastR : (((hi - lo).toNat : ℕ) : ℝ) = ((hi - lo : ℤ) : ℝ) := by
    exact_mod_cast hcast
  rw [hcastR]

lemma ceil_sub_below {A r : ℝ} (hr0 : 0 ≤ r) (hrf : r < Int.fract A) :
    Int.ceil (A - r) = Int.floor A + 1 := by
  rw [Int.ceil_eq_iff]
  have hA := Int.floor_add_fract A
  have hf0 := Int.fract_nonneg A
  have hf1 := Int.fract_lt_one A
  constructor <;> push_cast <;> linarith

lemma ceil_sub_above {A r : ℝ} (hrf : Int.fract A < r) (hr1 : r < 1) :
    Int.ceil (A - r) = Int.floor A := by
  rw [Int.ceil_eq_iff]
  have hA := Int.floor_add_fract A
  have hf0 := Int.fract_nonneg A
  have hf1 := Int.fract_lt_one A
  constructor <;> linarith

lemma breakSum_ceil (μ : FinDist) (m : ℕ) {A : ℝ}
    (hf : Int.fract A ∈ breakSet μ m) :
    ∑ a : Fin (breakN μ m), splitWeight μ m a *
      ((Int.ceil (A - splitRep μ m a) : ℤ) : ℝ) = A := by
  classical
  let N := breakN μ m
  let t := breakVal μ m
  let k : ℤ := Int.floor A
  let f : ℝ := Int.fract A
  have hAeq : (k : ℝ) + f = A := Int.floor_add_fract A
  have hf0 : 0 ≤ f := Int.fract_nonneg A
  have hf1 : f < 1 := Int.fract_lt_one A
  have hfrange : f ∈ Set.range
      ((breakSet μ m).orderEmbOfFin (k := breakN μ m) (by rfl)) := by
    have hrg := Finset.range_orderEmbOfFin (breakSet μ m) (k := breakN μ m) (by rfl)
    convert hrg.symm ▸ (Finset.mem_coe.mpr hf)
  obtain ⟨p, hp⟩ := hfrange
  have hpval : breakVal μ m p = f := by
    change ((breakSet μ m).orderEmbOfFin (k := breakN μ m) (by rfl)) p = f
    exact hp
  have hp_lt_last : p.val < N - 1 := by
    have hlt : p < ⟨N - 1, by have := breakN_pos μ m; omega⟩ := by
      rw [Fin.lt_def]
      change p.val < N - 1
      by_contra hge
      have hpge : N - 1 ≤ p.val := Nat.le_of_not_lt hge
      have hle : breakVal μ m ⟨N - 1, by have := breakN_pos μ m; omega⟩ ≤
          breakVal μ m p := by
        apply (breakVal_strictMono μ m).monotone
        rw [Fin.le_def]
        exact hpge
      rw [breakVal_last] at hle
      rw [hpval] at hle
      linarith
    exact hlt
  have hseq_p : breakSeq μ m p.val = f := by
    rw [breakSeq_of_lt μ m p.isLt]
    exact hpval
  let term : ℕ → ℝ := fun i =>
    (breakSeq μ m (i + 1) - breakSeq μ m i) *
      (if i < p.val then ((k : ℝ) + 1) else (k : ℝ))
  have hcongr : ∀ a : Fin N, splitWeight μ m a *
      ((Int.ceil (A - splitRep μ m a) : ℤ) : ℝ) = term a.val := by
    intro a
    by_cases hlast : a.val + 1 < N
    · have hrep : splitRep μ m a =
          (breakVal μ m a + breakVal μ m ⟨a.val + 1, hlast⟩) / 2 := by
        unfold splitRep
        rw [dif_pos (show a.val + 1 < breakN μ m from hlast)]
      have hr := splitRep_bounds μ m a
      have hweight : splitWeight μ m a =
          breakSeq μ m (a.val + 1) - breakSeq μ m a.val := rfl
      rw [hweight, hrep]
      have hbound1 := breakVal_bounds μ m a
      have hbound2 := breakVal_bounds μ m ⟨a.val + 1, hlast⟩
      have htp : breakVal μ m p = f := hpval
      by_cases hltp : a.val < p.val
      · have h1 : a.val + 1 ≤ p.val := by omega
        have hle2 : breakVal μ m ⟨a.val + 1, hlast⟩ ≤ breakVal μ m p := by
          apply (breakVal_strictMono μ m).monotone
          rw [Fin.le_def]
          exact h1
        have hlt1 : breakVal μ m a < breakVal μ m p := by
          apply breakVal_strictMono μ m
          rw [Fin.lt_def]
          exact hltp
        rw [htp] at hle2 hlt1
        have hrf : (breakVal μ m a + breakVal μ m ⟨a.val + 1, hlast⟩) / 2 < f := by
          linarith
        have hr0 : 0 ≤ (breakVal μ m a + breakVal μ m ⟨a.val + 1, hlast⟩) / 2 := by
          have := hr.1
          rw [hrep] at this
          exact le_of_lt this
        rw [ceil_sub_below hr0 hrf]
        have hk1 : ((Int.floor A + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by
          dsimp [k]
          push_cast
          ring
        rw [hk1]
        change (breakSeq μ m (a.val + 1) - breakSeq μ m a.val) * ((k : ℝ) + 1) =
          (breakSeq μ m (a.val + 1) - breakSeq μ m a.val) *
            (if a.val < p.val then (k : ℝ) + 1 else (k : ℝ))
        rw [if_pos hltp]
      · have hge : p.val ≤ a.val := Nat.le_of_not_lt hltp
        have hle1 : breakVal μ m p ≤ breakVal μ m a := by
          apply (breakVal_strictMono μ m).monotone
          rw [Fin.le_def]
          exact hge
        have hlt2 : breakVal μ m a < breakVal μ m ⟨a.val + 1, hlast⟩ := by
          apply breakVal_strictMono μ m
          rw [Fin.lt_def]
          change a.val < a.val + 1
          omega
        rw [htp] at hle1
        have hrf : f < (breakVal μ m a + breakVal μ m ⟨a.val + 1, hlast⟩) / 2 := by
          linarith
        have hr1 : (breakVal μ m a + breakVal μ m ⟨a.val + 1, hlast⟩) / 2 < 1 := by
          have := hr.2
          rw [hrep] at this
          exact this
        rw [ceil_sub_above hrf hr1]
        have hkc : ((Int.floor A : ℤ) : ℝ) = (k : ℝ) := by
          dsimp [k]
        rw [hkc]
        change (breakSeq μ m (a.val + 1) - breakSeq μ m a.val) * (k : ℝ) =
          (breakSeq μ m (a.val + 1) - breakSeq μ m a.val) *
            (if a.val < p.val then (k : ℝ) + 1 else (k : ℝ))
        rw [if_neg hltp]
    · have heq : a.val + 1 = N := by
        have := a.isLt
        omega
      have ha_last : a = ⟨N - 1, by have := breakN_pos μ m; omega⟩ := by
        apply Fin.ext
        change a.val = N - 1
        omega
      have hsw : splitWeight μ m a = 0 := by
        unfold splitWeight
        rw [heq, breakSeq_N, breakSeq_of_lt μ m a.isLt, ha_last, breakVal_last]
        norm_num
      have hseq0 : breakSeq μ m (a.val + 1) - breakSeq μ m a.val = 0 := by
        rw [heq, breakSeq_N, breakSeq_of_lt μ m a.isLt, ha_last, breakVal_last]
        norm_num
      rw [hsw, zero_mul]
      change 0 = (breakSeq μ m (a.val + 1) - breakSeq μ m a.val) *
        (if a.val < p.val then (k : ℝ) + 1 else (k : ℝ))
      rw [hseq0, zero_mul]
  have hsum : (∑ a : Fin N, splitWeight μ m a *
      ((Int.ceil (A - splitRep μ m a) : ℤ) : ℝ)) = ∑ i ∈ Finset.range N, term i := by
    calc
      (∑ a : Fin N, splitWeight μ m a *
          ((Int.ceil (A - splitRep μ m a) : ℤ) : ℝ))
          = ∑ a : Fin N, term a.val := by
            apply Finset.sum_congr rfl
            intro a _
            exact hcongr a
      _ = ∑ i ∈ Finset.range N, term i := Fin.sum_univ_eq_sum_range term N
  rw [hsum]
  have hNsplit : N = p.val + (N - p.val) := by omega
  rw [hNsplit, Finset.sum_range_add]
  have hfirst : (∑ x ∈ Finset.range p.val, term x) =
      ((k : ℝ) + 1) * f := by
    have hterm : ∀ x ∈ Finset.range p.val,
        term x = ((k : ℝ) + 1) * (breakSeq μ m (x + 1) - breakSeq μ m x) := by
      intro x hx
      have hxp : x < p.val := Finset.mem_range.mp hx
      simp [term, hxp, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_range_sub]
    rw [show breakSeq μ m p.val = f from hseq_p, breakSeq_zero]
    ring
  have hsecond : (∑ x ∈ Finset.range (N - p.val), term (p.val + x)) =
      (k : ℝ) * (1 - f) := by
    have hterm : ∀ x ∈ Finset.range (N - p.val),
        term (p.val + x) =
          (k : ℝ) * (breakSeq μ m (p.val + (x + 1)) - breakSeq μ m (p.val + x)) := by
      intro x hx
      have hnot : ¬ p.val + x < p.val := by omega
      have hshift : p.val + x + 1 = p.val + (x + 1) := by omega
      simp [term, hnot, hshift, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have htel := Finset.sum_range_sub (fun x : ℕ => breakSeq μ m (p.val + x)) (N - p.val)
    rw [htel]
    have hN : p.val + (N - p.val) = N := by omega
    rw [hN, breakSeq_N]
    have h0 : p.val + 0 = p.val := by omega
    rw [h0, hseq_p]
  rw [hfirst, hsecond]
  have hkf : ((k : ℝ) + 1) * f + (k : ℝ) * (1 - f) = (k : ℝ) + f := by ring
  rw [hkf]
  exact hAeq

lemma splitVal_mem_posSupp (μ : FinDist) (m : ℕ) (a : Fin (breakN μ m)) (v : Fin m) :
    splitVal μ m a v ∈ posSupp μ := by
  unfold splitVal quantVal
  exact sortedVal_mem μ _

lemma splitVal_eq_iff (μ : FinDist) (m : ℕ) (hm : 0 < m)
    (a : Fin (breakN μ m)) (v : Fin m) (i : Fin (posCard μ)) :
    splitVal μ m a v = sortedVal μ i ↔
      cumFn μ i.val ≤ ((v.val : ℝ) + splitRep μ m a) / (m : ℝ) ∧
        ((v.val : ℝ) + splitRep μ m a) / (m : ℝ) < cumFn μ (i.val + 1) := by
  have hr := splitRep_bounds μ m a
  have hb := splitQuot_mem m hm v hr.1 hr.2
  unfold splitVal quantVal
  exact quantVal_eq_iff μ hb.1 hb.2 i

lemma split_count_eq_ceil (μ : FinDist) (m : ℕ) (hm : 0 < m)
    (a : Fin (breakN μ m)) (i : Fin (posCard μ)) :
    ((Finset.univ.filter fun v : Fin m => splitVal μ m a v = sortedVal μ i).card : ℝ) =
      ((Int.ceil ((m : ℝ) * cumFn μ (i.val + 1) - splitRep μ m a) -
        Int.ceil ((m : ℝ) * cumFn μ i.val - splitRep μ m a) : ℤ) : ℝ) := by
  classical
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let r : ℝ := splitRep μ m a
  have hr : 0 < r ∧ r < 1 := splitRep_bounds μ m a
  let A : ℝ := (m : ℝ) * cumFn μ i.val
  let B : ℝ := (m : ℝ) * cumFn μ (i.val + 1)
  have hA0 : 0 ≤ A := mul_nonneg (le_of_lt hmR) (cumFn_nonneg μ i.val)
  have hAB : A ≤ B := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hmR)
    exact cumFn_mono μ (by omega) (by have := i.isLt; omega)
  have hBm : B ≤ (m : ℝ) := by
    have hle : cumFn μ (i.val + 1) ≤ 1 :=
      cumFn_le_one μ (by have := i.isLt; omega)
    calc
      B = (m : ℝ) * cumFn μ (i.val + 1) := rfl
      _ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hle (le_of_lt hmR)
      _ = (m : ℝ) := mul_one _
  have hcond : ∀ v : Fin m, (splitVal μ m a v = sortedVal μ i) ↔
      (A ≤ (v.val : ℝ) + r ∧ (v.val : ℝ) + r < B) := by
    intro v
    rw [splitVal_eq_iff μ m hm a v i]
    constructor
    · intro h
      have h1 : cumFn μ i.val * (m : ℝ) ≤ (v.val : ℝ) + r :=
        (le_div_iff₀ hmR).mp h.1
      have h2 : (v.val : ℝ) + r < cumFn μ (i.val + 1) * (m : ℝ) :=
        (div_lt_iff₀ hmR).mp h.2
      constructor <;> dsimp [A, B] <;> linarith
    · intro h
      constructor
      · apply (le_div_iff₀ hmR).mpr
        have := h.1
        dsimp [A] at this
        linarith
      · apply (div_lt_iff₀ hmR).mpr
        have := h.2
        dsimp [B] at this
        linarith
  have hfilter : (Finset.univ.filter fun v : Fin m => splitVal μ m a v = sortedVal μ i) =
      (Finset.univ.filter fun v : Fin m => A ≤ (v.val : ℝ) + r ∧ (v.val : ℝ) + r < B) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcond v
  rw [hfilter]
  have hcard := card_fin_interval m hA0 hAB hBm (le_of_lt hr.1) hr.2
  simpa [A, B, r] using hcard

lemma split_count_sum_eq (μ : FinDist) (m : ℕ) (hm : 0 < m)
    (i : Fin (posCard μ)) :
    (1 / (m : ℝ)) * ∑ a : Fin (breakN μ m), splitWeight μ m a *
      ((Finset.univ.filter fun v : Fin m => splitVal μ m a v = sortedVal μ i).card : ℝ)
      = sortedProb μ i := by
  classical
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hA_mem : Int.fract ((m : ℝ) * cumFn μ i.val) ∈ breakSet μ m := by
    unfold breakSet
    apply Finset.mem_insert.mpr
    right
    exact Finset.mem_image.mpr
      ⟨i.val, by rw [Finset.mem_range]; omega, rfl⟩
  have hB_mem : Int.fract ((m : ℝ) * cumFn μ (i.val + 1)) ∈ breakSet μ m := by
    unfold breakSet
    apply Finset.mem_insert.mpr
    right
    exact Finset.mem_image.mpr
      ⟨i.val + 1, by rw [Finset.mem_range]; have := i.isLt; omega, rfl⟩
  have hstep : ∀ a : Fin (breakN μ m),
      splitWeight μ m a *
        ((Finset.univ.filter fun v : Fin m => splitVal μ m a v = sortedVal μ i).card : ℝ) =
      splitWeight μ m a *
          ((Int.ceil ((m : ℝ) * cumFn μ (i.val + 1) - splitRep μ m a) : ℤ) : ℝ) -
        splitWeight μ m a *
          ((Int.ceil ((m : ℝ) * cumFn μ i.val - splitRep μ m a) : ℤ) : ℝ) := by
    intro a
    rw [split_count_eq_ceil μ m hm a i]
    push_cast
    ring
  calc
    (1 / (m : ℝ)) * ∑ a : Fin (breakN μ m), splitWeight μ m a *
        ((Finset.univ.filter fun v : Fin m => splitVal μ m a v = sortedVal μ i).card : ℝ)
        = (1 / (m : ℝ)) * ∑ a : Fin (breakN μ m),
            (splitWeight μ m a *
                ((Int.ceil ((m : ℝ) * cumFn μ (i.val + 1) - splitRep μ m a) : ℤ) : ℝ) -
              splitWeight μ m a *
                ((Int.ceil ((m : ℝ) * cumFn μ i.val - splitRep μ m a) : ℤ) : ℝ)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          exact hstep a
    _ = (1 / (m : ℝ)) *
          ((∑ a : Fin (breakN μ m), splitWeight μ m a *
              ((Int.ceil ((m : ℝ) * cumFn μ (i.val + 1) - splitRep μ m a) : ℤ) : ℝ)) -
            (∑ a : Fin (breakN μ m), splitWeight μ m a *
              ((Int.ceil ((m : ℝ) * cumFn μ i.val - splitRep μ m a) : ℤ) : ℝ))) := by
          rw [Finset.sum_sub_distrib]
    _ = (1 / (m : ℝ)) * (((m : ℝ) * cumFn μ (i.val + 1)) - ((m : ℝ) * cumFn μ i.val)) := by
          rw [breakSum_ceil μ m (A := (m : ℝ) * cumFn μ (i.val + 1)) hB_mem,
            breakSum_ceil μ m (A := (m : ℝ) * cumFn μ i.val) hA_mem]
    _ = cumFn μ (i.val + 1) - cumFn μ i.val := by
          field_simp [ne_of_gt hmR]
    _ = sortedProb μ i := by
          rw [cumFn_succ μ i.isLt]
          ring

lemma splitIdentity (μ : FinDist) (m : ℕ) (hm : 0 < m) (x : ℝ) :
    μ.prob x = (1 / (m : ℝ)) * ∑ a : Fin (breakN μ m), splitWeight μ m a *
      ((Finset.univ.filter fun v : Fin m => splitVal μ m a v = x).card : ℝ) := by
  classical
  by_cases hx : x ∈ posSupp μ
  · have himg : (Finset.univ : Finset (Fin (posCard μ))).image (sortedVal μ) = posSupp μ := by
      change Finset.univ.image
        (fun i : Fin (posCard μ) => ((posSupp μ).orderEmbOfFin (by rfl)) i) = posSupp μ
      exact Finset.image_orderEmbOfFin_univ (posSupp μ) (by rfl)
    have hx' : x ∈ (Finset.univ : Finset (Fin (posCard μ))).image (sortedVal μ) := by
      rw [himg]
      exact hx
    rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩
    exact (split_count_sum_eq μ m hm i).symm
  · have hprob0 : μ.prob x = 0 := by
      by_cases hxs : x ∈ μ.supp
      · have hnonpos : ¬ 0 < μ.prob x := fun hpos =>
          hx (Finset.mem_filter.mpr ⟨hxs, hpos⟩)
        have hnn := μ.nonneg x hxs
        linarith
      · exact μ.zero_outside x hxs
    rw [hprob0]
    have hzero : ∀ a : Fin (breakN μ m),
        ((Finset.univ.filter fun v : Fin m => splitVal μ m a v = x).card : ℝ) = 0 := by
      intro a
      have hempty : (Finset.univ.filter fun v : Fin m => splitVal μ m a v = x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _ hv
        exact hx (hv ▸ splitVal_mem_posSupp μ m a v)
      simp [hempty]
    simp [hzero]

lemma floor_inv_bounds {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) :
    2 ≤ Nat.floor (1 / q) ∧
      q ≤ 1 / (Nat.floor (1 / q) : ℝ) ∧
      1 / (Nat.floor (1 / q) : ℝ) ≤ 2 * q := by
  let m : ℕ := Nat.floor (1 / q)
  have hhalf : (2 : ℝ) ≤ 1 / q := by
    have h1 : (0 : ℝ) < q := hq0
    rw [le_div_iff₀ h1]
    linarith
  have hm2 : 2 ≤ m := Nat.le_floor hhalf
  have hmposR : (0 : ℝ) < (m : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) := by norm_num
    exact lt_of_lt_of_le this (by exact_mod_cast hm2)
  have hm_le : (m : ℝ) ≤ 1 / q := Nat.floor_le (by positivity)
  have hlt : 1 / q < (m : ℝ) + 1 := Nat.lt_floor_add_one (1 / q)
  have hq_le_inv : q ≤ 1 / (m : ℝ) := by
    rw [le_div_iff₀ hmposR]
    have hmul : q * (m : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hm_le (le_of_lt hq0)
      rwa [mul_one_div_cancel (ne_of_gt hq0)] at this
    linarith
  have hle_q : 1 / (m : ℝ) ≤ 2 * q := by
    rw [div_le_iff₀ hmposR]
    have h1 : 1 < q * ((m : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left hlt hq0
      rwa [mul_one_div_cancel (ne_of_gt hq0)] at this
    nlinarith
  exact ⟨hm2, hq_le_inv, hle_q⟩

lemma uniformFinDist_supp_subset {m : ℕ} (hm : 0 < m) (c : Fin m → ℝ) (μ : FinDist)
    (h : ∀ v, c v ∈ μ.supp) : (uniformFinDist hm c).supp ⊆ μ.supp := by
  intro x hx
  change x ∈ Finset.univ.image c at hx
  rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
  exact h v

/-! ## Characteristic functions of finitely-supported distributions -/

namespace FinDist

def charFun (μ : FinDist) (θ : ℝ) : ℂ :=
  ∑ x ∈ μ.supp, (μ.prob x : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))

lemma norm_exp_char (θ x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ) =
      ((2 * Real.pi * θ * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma charFun_continuous (μ : FinDist) : Continuous μ.charFun := by
  classical
  unfold charFun
  apply continuous_finsetSum
  intro x _
  apply Continuous.mul continuous_const
  apply Complex.continuous_exp.comp
  have hlin : Continuous (fun θ : ℝ => (2 * Real.pi * Complex.I * (x : ℂ)) * (θ : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  convert hlin using 1
  ext θ
  ring

lemma charFun_norm_le_one (μ : FinDist) (θ : ℝ) : ‖μ.charFun θ‖ ≤ 1 := by
  classical
  unfold charFun
  calc
    ‖∑ x ∈ μ.supp, (μ.prob x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))‖
        ≤ ∑ x ∈ μ.supp, ‖(μ.prob x : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))‖ :=
          norm_sum_le _ _
    _ = ∑ x ∈ μ.supp, μ.prob x := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [norm_mul, norm_exp_char, mul_one]
          have hnn := μ.prob_nonneg x
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    _ = 1 := μ.sum_eq_one

lemma charFun_zero (μ : FinDist) : μ.charFun 0 = 1 := by
  classical
  unfold charFun
  have hterms : ∀ x ∈ μ.supp,
      (μ.prob x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ)) =
        (μ.prob x : ℂ) := by
    intro x _
    have h0 : 2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ) = 0 := by
      push_cast
      ring
    rw [h0, Complex.exp_zero, mul_one]
  rw [Finset.sum_congr rfl hterms, ← Complex.ofReal_sum, μ.sum_eq_one, Complex.ofReal_one]

lemma charFun_sumDist {m : ℕ} (Y : Fin m → FinDist) (θ : ℝ) :
    (sumDist Y).charFun θ = ∏ r : Fin m, (Y r).charFun θ := by
  classical
  let P := Fintype.piFinset (fun r => (Y r).supp)
  let S := P.image (fun f : Fin m → ℝ => ∑ r : Fin m, f r)
  let E : ℝ → ℂ := fun x =>
    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))
  have hEadd : ∀ f : Fin m → ℝ, E (∑ r : Fin m, f r) = ∏ r : Fin m, E (f r) := by
    intro f
    dsimp [E]
    have hsum : 2 * Real.pi * Complex.I * (θ : ℂ) * ((∑ r : Fin m, f r : ℝ) : ℂ) =
        ∑ r : Fin m, (2 * Real.pi * Complex.I * (θ : ℂ) * (f r : ℂ)) := by
      push_cast
      rw [Finset.mul_sum]
    rw [hsum, Complex.exp_sum]
  have h1 : (sumDist Y).charFun θ = ∑ x ∈ S, ((sumDist Y).prob x : ℂ) * E x := by
    rfl
  rw [h1]
  have hprobC : ∀ x : ℝ, ((sumDist Y).prob x : ℂ) * E x =
      ∑ f ∈ P, if (∑ r : Fin m, f r) = x then
        ((∏ r : Fin m, (Y r).prob (f r) : ℝ) : ℂ) * E x else 0 := by
    intro x
    dsimp [sumDist]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : (∑ r : Fin m, f r) = x <;> simp [h]
  have hswap : (∑ x ∈ S, ∑ f ∈ P, if (∑ r : Fin m, f r) = x then
        ((∏ r : Fin m, (Y r).prob (f r) : ℝ) : ℂ) * E x else 0) =
      ∑ f ∈ P, ∑ x ∈ S, if (∑ r : Fin m, f r) = x then
        ((∏ r : Fin m, (Y r).prob (f r) : ℝ) : ℂ) * E x else 0 :=
    Finset.sum_comm
  have hinner : ∀ f ∈ P,
      (∑ x ∈ S, if (∑ r : Fin m, f r) = x then
        ((∏ r : Fin m, (Y r).prob (f r) : ℝ) : ℂ) * E x else 0) =
      ((∏ r : Fin m, (Y r).prob (f r) : ℝ) : ℂ) * E (∑ r : Fin m, f r) := by
    intro f hf
    have hmem : (∑ r : Fin m, f r) ∈ S := Finset.mem_image.mpr ⟨f, hf, rfl⟩
    rw [Finset.sum_eq_single (∑ r : Fin m, f r)]
    · simp
    · intro x _ hx
      have hne : (∑ r : Fin m, f r) ≠ x := Ne.symm hx
      simp [hne]
    · intro hnot
      exact (hnot hmem).elim
  have hterm : ∀ f ∈ P,
      ((∏ r : Fin m, (Y r).prob (f r) : ℝ) : ℂ) * E (∑ r : Fin m, f r) =
      ∏ r : Fin m, ((Y r).prob (f r) : ℂ) * E (f r) := by
    intro f _
    rw [hEadd f]
    have hcast : ((∏ r : Fin m, (Y r).prob (f r) : ℝ) : ℂ) =
        ∏ r : Fin m, ((Y r).prob (f r) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Finset.prod_mul_distrib]
  calc
    (∑ x ∈ S, ((sumDist Y).prob x : ℂ) * E x)
        = ∑ x ∈ S, ∑ f ∈ P, if (∑ r : Fin m, f r) = x then
            ((∏ r : Fin m, (Y r).prob (f r) : ℝ) : ℂ) * E x else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          exact hprobC x
    _ = ∑ f ∈ P, ∑ x ∈ S, if (∑ r : Fin m, f r) = x then
            ((∏ r : Fin m, (Y r).prob (f r) : ℝ) : ℂ) * E x else 0 := hswap
    _ = ∑ f ∈ P, ((∏ r : Fin m, (Y r).prob (f r) : ℝ) : ℂ) * E (∑ r : Fin m, f r) := by
          apply Finset.sum_congr rfl
          intro f hf
          exact hinner f hf
    _ = ∑ f ∈ P, ∏ r : Fin m, ((Y r).prob (f r) : ℂ) * E (f r) := by
          apply Finset.sum_congr rfl
          intro f hf
          exact hterm f hf
    _ = ∏ r : Fin m, ∑ a ∈ (Y r).supp, ((Y r).prob a : ℂ) * E a := by
          symm
          exact Finset.prod_univ_sum (fun r : Fin m => (Y r).supp)
            (fun r a => ((Y r).prob a : ℂ) * E a)
    _ = ∏ r : Fin m, (Y r).charFun θ := by
          apply Finset.prod_congr rfl
          intro r _
          rfl

lemma charFun_norm_le_one' (μ : FinDist) (θ : ℝ) : ‖μ.charFun θ‖ ≤ 1 :=
  μ.charFun_norm_le_one θ

def IntValued (μ : FinDist) : Prop :=
  ∀ x ∈ μ.supp, ∃ k : ℤ, x = (k : ℝ)

lemma sumDist_intValued {m : ℕ} (Y : Fin m → FinDist)
    (hY : ∀ r, (Y r).IntValued) : (sumDist Y).IntValued := by
  classical
  intro x hx
  change x ∈ (Fintype.piFinset (fun r => (Y r).supp)).image
    (fun f : Fin m → ℝ => ∑ r : Fin m, f r) at hx
  rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
  have hk : ∀ r : Fin m, ∃ k : ℤ, f r = (k : ℝ) := by
    intro r
    exact hY r (f r) (Fintype.mem_piFinset.mp hf r)
  choose k hk using hk
  refine ⟨∑ r : Fin m, k r, ?_⟩
  push_cast
  apply Finset.sum_congr rfl
  intro r _
  exact hk r

def negDist (μ : FinDist) : FinDist := mapDist μ (fun x => -x)

lemma negDist_Q (μ : FinDist) : (negDist μ).Q = μ.Q := by
  unfold negDist
  apply mapDist_Q_eq
  intro x _ y _ hxy
  exact neg_inj.mp hxy

lemma negDist_intValued (μ : FinDist) (hμ : μ.IntValued) : (negDist μ).IntValued := by
  intro y hy
  change y ∈ μ.supp.image (fun x => -x) at hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  obtain ⟨k, rfl⟩ := hμ x hx
  exact ⟨-k, by push_cast; ring⟩

lemma charFun_negDist (μ : FinDist) (θ : ℝ) :
    (negDist μ).charFun θ = (starRingEnd ℂ) (μ.charFun θ) := by
  classical
  let E : ℝ → ℂ := fun x =>
    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))
  have hEneg : ∀ x : ℝ, E (-x) = (starRingEnd ℂ) (E x) := by
    intro x
    dsimp [E]
    rw [← Complex.exp_conj]
    congr 1
    have hc : 2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ) =
        ((2 * Real.pi * θ * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hc, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hinj : Function.Injective (fun x : ℝ => -x) := fun a b h => neg_inj.mp h
  have hsupp : (negDist μ).supp = μ.supp.image (fun x : ℝ => -x) := rfl
  rw [charFun, hsupp, Finset.sum_image (fun a _ b _ h => hinj h)]
  have hprob : ∀ x ∈ μ.supp, (negDist μ).prob (-x) = μ.prob x := by
    intro x hx
    exact mapDist_prob_of_inj μ
      (f := fun x : ℝ => -x)
      (fun a _ b _ h => neg_inj.mp h) hx
  calc
    (∑ x ∈ μ.supp, ((negDist μ).prob (-x) : ℂ) * E (-x))
        = ∑ x ∈ μ.supp, ((negDist μ).prob (-x) : ℂ) * (starRingEnd ℂ) (E x) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hEneg x]
    _ = ∑ x ∈ μ.supp, (μ.prob x : ℂ) * (starRingEnd ℂ) (E x) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hprob x hx]
    _ = (starRingEnd ℂ) (∑ x ∈ μ.supp, (μ.prob x : ℂ) * E x) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [map_mul, Complex.conj_ofReal]
    _ = (starRingEnd ℂ) (μ.charFun θ) := rfl

end FinDist

private lemma integral_exp_int (k : ℤ) :
    (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ))) =
      if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp
    norm_num
  · let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hpi) hI) hkC
    have hfun : (fun θ : ℝ =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (θ : ℂ))) =
        fun θ : ℝ => Complex.exp (c * (θ : ℂ)) := by
      ext θ
      rfl
    rw [hfun]
    let f : ℝ → ℂ := fun θ => Complex.exp (c * (θ : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt f (c * f θ) θ := by
      intro θ _
      have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
      have hbase : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c θ := by
        simpa using h1.const_mul c
      have hcexp := hbase.cexp
      simpa [f, mul_comm, mul_left_comm, mul_assoc] using hcexp
    have hcont_cf : Continuous (fun θ : ℝ => c * f θ) := by
      apply continuous_const.mul
      exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := f) (f' := fun θ : ℝ => c * f θ)
      hderiv (hcont_cf.intervalIntegrable (-1 / 2) (1 / 2))
    have hmul := intervalIntegral.integral_const_mul c
      (fun θ : ℝ => Complex.exp (c * (θ : ℂ))) (μ := volume)
      (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    have hhalf : c * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I * (k : ℂ) := by
      dsimp [c]
      push_cast
      ring
    have hneg : c * ((-1 / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I * (k : ℂ)) := by
      dsimp [c]
      push_cast
      ring
    have hnum_zero : f (1 / 2) - f (-1 / 2) = 0 := by
      have hexp : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) =
          Complex.exp (c * ((-1 / 2 : ℝ) : ℂ)) := by
        rw [hhalf, hneg, Complex.exp_eq_exp_iff_exists_int]
        refine ⟨k, ?_⟩
        ring
      dsimp [f]
      rw [hexp, sub_self]
    have hFTC2 : c * (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (c * (θ : ℂ))) = 0 := by
      rw [← hmul, hFTC, hnum_zero]
    have hint_zero : (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (c * (θ : ℂ))) = 0 := by
      rcases mul_eq_zero.mp hFTC2 with hc | hint
      · exact absurd hc hc_ne
      · exact hint
    rw [if_neg hk]
    exact hint_zero

namespace FinDist

lemma charFun_inversion (W : FinDist) (hW : W.IntValued) (k : ℤ) :
    W.prob (k : ℝ) =
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) *
          W.charFun θ).re := by
  classical
  have hprob : W.prob (k : ℝ) =
      ∑ x ∈ W.supp, if x = (k : ℝ) then W.prob x else 0 := by
    by_cases hk : (k : ℝ) ∈ W.supp
    · calc
        W.prob (k : ℝ) = (if (k : ℝ) = (k : ℝ) then W.prob (k : ℝ) else 0) := by simp
        _ = ∑ x ∈ W.supp, if x = (k : ℝ) then W.prob x else 0 := by
              symm
              apply Finset.sum_eq_single (k : ℝ)
              · intro x _ hx
                have hne : x ≠ (k : ℝ) := hx
                simp [hne]
              · intro hnot
                exact (hnot hk).elim
    · have hzero : W.prob (k : ℝ) = 0 := W.zero_outside _ hk
      rw [hzero]
      symm
      apply Finset.sum_eq_zero
      intro x hx
      have hne : x ≠ (k : ℝ) := fun h => hk (h ▸ hx)
      simp [hne]
  have hfun : (fun θ : ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) * W.charFun θ) =
      fun θ : ℝ => ∑ x ∈ W.supp, (W.prob x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((x : ℂ) - (k : ℂ))) := by
    funext θ
    unfold FinDist.charFun
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    calc
      Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) *
          ((W.prob x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ)))
          = (W.prob x : ℂ) *
              (Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) *
                Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ))) := by ring
      _ = (W.prob x : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ)) +
                2 * Real.pi * Complex.I * (θ : ℂ) * (x : ℂ)) := by
            rw [Complex.exp_add]
      _ = (W.prob x : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((x : ℂ) - (k : ℂ))) := by
            congr 2
            ring
  have hterm : ∀ x ∈ W.supp,
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (W.prob x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
          ((x : ℂ) - (k : ℂ)))) =
      (W.prob x : ℂ) * (if x = (k : ℝ) then 1 else 0) := by
    intro x hx
    rw [intervalIntegral.integral_const_mul]
    obtain ⟨z, hz⟩ := hW x hx
    have harg : (fun θ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
          ((x : ℂ) - (k : ℂ)))) =
        fun θ : ℝ => Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * ((z - k : ℤ) : ℂ) * (θ : ℂ)) := by
      funext θ
      rw [hz]
      congr 1
      push_cast
      ring
    rw [harg, integral_exp_int (z - k)]
    congr 1
    by_cases hzk : z = k
    · have hxeq : x = (k : ℝ) := by
        rw [hz]
        exact_mod_cast hzk
      simp [hzk, hxeq]
    · have hne : z - k ≠ 0 := sub_ne_zero.mpr hzk
      have hne2 : x ≠ (k : ℝ) := by
        intro h
        rw [hz] at h
        exact hzk (by exact_mod_cast h)
      simp [hne, hne2]
  have hcomplex : (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) * W.charFun θ) =
      (W.prob (k : ℝ) : ℂ) := by
    rw [hfun]
    rw [intervalIntegral.integral_finsetSum]
    · calc
        (∑ x ∈ W.supp, ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (W.prob x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            ((x : ℂ) - (k : ℂ))))
            = ∑ x ∈ W.supp, (W.prob x : ℂ) * (if x = (k : ℝ) then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro x hx
              exact hterm x hx
        _ = (W.prob (k : ℝ) : ℂ) := by
              have hreal : (∑ x ∈ W.supp, W.prob x * (if x = (k : ℝ) then 1 else 0)) =
                  ∑ x ∈ W.supp, if x = (k : ℝ) then W.prob x else 0 := by
                apply Finset.sum_congr rfl
                intro x _
                split_ifs <;> ring
              have hcastterm : (∑ x ∈ W.supp,
                  (W.prob x : ℂ) * (if x = (k : ℝ) then 1 else 0)) =
                  ((∑ x ∈ W.supp, W.prob x * (if x = (k : ℝ) then 1 else 0) : ℝ) : ℂ) := by
                rw [Complex.ofReal_sum]
                apply Finset.sum_congr rfl
                intro x _
                push_cast
                split_ifs <;> simp
              rw [hcastterm, hreal, ← hprob]
    · intro x _
      apply Continuous.intervalIntegrable
      apply Continuous.mul continuous_const
      apply Complex.continuous_exp.comp
      have hlin : Continuous (fun θ : ℝ =>
          (2 * Real.pi * Complex.I * ((x : ℂ) - (k : ℂ))) * (θ : ℂ)) :=
        continuous_const.mul Complex.continuous_ofReal
      convert hlin using 1
      ext θ
      ring
  rw [hcomplex, Complex.ofReal_re]

end FinDist

lemma splitUniformRep (μ : FinDist) (m : ℕ) (hm : 0 < m) (x : ℝ) :
    μ.prob x = ∑ a : Fin (breakN μ m), splitWeight μ m a *
      (uniformFinDist hm (splitVal μ m a)).prob x := by
  classical
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  rw [splitIdentity μ m hm x]
  have hterm : ∀ a : Fin (breakN μ m),
      (uniformFinDist hm (splitVal μ m a)).prob x =
        ((Finset.univ.filter fun v : Fin m => splitVal μ m a v = x).card : ℝ) /
          (m : ℝ) := by
    intro a
    rfl
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [hterm a]
  field_simp [hmne]

theorem theorem_target1_iid_kesten_zero_axiom {k : ℕ} (hk : 1 ≤ k) (q : ℝ)
    (hq0 : 0 < q) (hq : q ≤ 1 / 2) (Y : Fin k → FinDist)
    (hY : ∀ j, (Y j).Q ≤ q) :
    (FinDist.sumDist Y).Q ≤
      2 * (1 + 3 * Real.sqrt (3 / 2)) * q / Real.sqrt (k : ℝ) := by
  classical
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hsqrtk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  let m : ℕ := Nat.floor (1 / q)
  have hbounds := floor_inv_bounds hq0 hq
  have hm2 : 2 ≤ m := hbounds.1
  have hq_le : q ≤ 1 / (m : ℝ) := hbounds.2.1
  have hm_le_q : 1 / (m : ℝ) ≤ 2 * q := hbounds.2.2
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  let C : ℝ := 1 + 3 * Real.sqrt (3 / 2)
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    have := Real.sqrt_nonneg (3 / 2 : ℝ)
    linarith
  have hmax : ∀ j : Fin k, ∀ i : Fin (posCard (Y j)),
      sortedProb (Y j) i ≤ 1 / (m : ℝ) := by
    intro j i
    have h1 : sortedProb (Y j) i ≤ (Y j).Q :=
      (Y j).prob_le_Q (sortedVal (Y j) i)
    exact le_trans (le_trans h1 (hY j)) hq_le
  let A : Fin k → Type := fun j => Fin (breakN (Y j) m)
  let w : ∀ j, A j → ℝ := fun j a => splitWeight (Y j) m a
  let ν : ∀ j, A j → FinDist := fun j a =>
    uniformFinDist hm0 (splitVal (Y j) m a)
  have hprob : ∀ j x, (Y j).prob x = ∑ a : A j, w j a * (ν j a).prob x := by
    intro j x
    exact splitUniformRep (Y j) m hm0 x
  have hsupp : ∀ j a, (ν j a).supp ⊆ (Y j).supp := by
    intro j a
    apply uniformFinDist_supp_subset
    intro v
    exact posSupp_subset (Y j) (splitVal_mem_posSupp (Y j) m a v)
  have hpoint : ∀ x, (FinDist.sumDist Y).prob x ≤ C / ((m : ℝ) * Real.sqrt (k : ℝ)) := by
    intro x
    have hexp := FinDist.sumDist_prob_expand (m := k) (Y := Y) (A := A)
      (w := w) (ν := ν)
      (fun j a => splitWeight_nonneg (Y j) m a) hprob hsupp x
    rw [hexp]
    have hterm_bound : ∀ φ : (j : Fin k) → A j,
        (FinDist.sumDist (fun j => ν j (φ j))).prob x ≤
          C / ((m : ℝ) * Real.sqrt (k : ℝ)) := by
      intro φ
      have hstrict : ∀ j : Fin k, StrictMono (splitVal (Y j) m (φ j)) := fun j =>
        splitVal_strictMono (Y j) m hm0 (hmax j) (φ j)
      have hb := uniform_sum_prob_le hm2 hk
        (fun j : Fin k => splitVal (Y j) m (φ j)) hstrict x
      simpa [C] using hb
    calc
      (∑ φ : (j : Fin k) → A j,
          (∏ j : Fin k, w j (φ j)) * (FinDist.sumDist (fun j => ν j (φ j))).prob x)
          ≤ ∑ φ : (j : Fin k) → A j,
              (∏ j : Fin k, w j (φ j)) * (C / ((m : ℝ) * Real.sqrt (k : ℝ))) := by
            apply Finset.sum_le_sum
            intro φ _
            apply mul_le_mul_of_nonneg_left (hterm_bound φ)
            exact Finset.prod_nonneg fun j _ => splitWeight_nonneg (Y j) m (φ j)
      _ = (∑ φ : (j : Fin k) → A j, ∏ j : Fin k, w j (φ j)) *
            (C / ((m : ℝ) * Real.sqrt (k : ℝ))) := by
            rw [Finset.sum_mul]
      _ = C / ((m : ℝ) * Real.sqrt (k : ℝ)) := by
            have hsum_w : (∑ φ : (j : Fin k) → A j, ∏ j : Fin k, w j (φ j)) = 1 := by
              rw [← Fintype.prod_sum (fun j (a : A j) => w j a)]
              apply Finset.prod_eq_one
              intro j _
              exact splitWeight_sum (Y j) m
            rw [hsum_w, one_mul]
  obtain ⟨x, hx⟩ := (FinDist.sumDist Y).exists_atom_eq_Q
  rw [← hx]
  refine le_trans (hpoint x) ?_
  have hrewrite : C / ((m : ℝ) * Real.sqrt (k : ℝ)) =
      C * (1 / (m : ℝ)) / Real.sqrt (k : ℝ) := by
    field_simp [ne_of_gt hmR, ne_of_gt hsqrtk]
  rw [hrewrite]
  calc
    C * (1 / (m : ℝ)) / Real.sqrt (k : ℝ)
        ≤ C * (2 * q) / Real.sqrt (k : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hsqrtk)
          exact mul_le_mul_of_nonneg_left hm_le_q hCnonneg
    _ = 2 * C * q / Real.sqrt (k : ℝ) := by ring
    _ = 2 * (1 + 3 * Real.sqrt (3 / 2)) * q / Real.sqrt (k : ℝ) := rfl

theorem theorem_target1_iid_kesten {k : ℕ} (hk : 1 ≤ k) (q : ℝ)
    (hq0 : 0 < q) (hq : q ≤ 1 / 2) (Y : Fin k → FinDist)
    (hY : ∀ j, (Y j).Q ≤ q) :
    (FinDist.sumDist Y).Q ≤
      2 * (1 + 3 * Real.sqrt (3 / 2)) * q / Real.sqrt (k : ℝ) :=
  theorem_target1_iid_kesten_zero_axiom hk q hq0 hq Y hY

/-! ## Weighted finite-factor Hölder inequality on `[-1/2, 1/2]` -/

lemma holder_weighted_integral {m : ℕ}
    (f : Fin m → ℝ → ℝ) (w : Fin m → ℝ)
    (hf_nonneg : ∀ r θ, 0 ≤ f r θ)
    (hf_cont : ∀ r, Continuous (f r))
    (hw_pos : ∀ r, 0 < w r)
    (hw_sum : ∑ r : Fin m, w r = 1)
    (I : Fin m → ℝ)
    (hI : ∀ r, I r = ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (f r θ) ^ (1 / w r))
    (hIpos : ∀ r, 0 < I r) :
    (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (∏ r : Fin m, f r θ)) ≤
      ∏ r : Fin m, (I r) ^ (w r) := by
  classical
  let J : ℝ := ∏ r : Fin m, (I r) ^ (w r)
  have hJpos : 0 < J := by
    apply Finset.prod_pos
    intro r _
    exact Real.rpow_pos_of_pos (hIpos r) (w r)
  have hJnonneg : 0 ≤ J := le_of_lt hJpos
  let g : Fin m → ℝ → ℝ := fun r θ => (f r θ) ^ (1 / w r)
  have hg_cont : ∀ r, Continuous (g r) := by
    intro r
    apply (hf_cont r).rpow_const
    intro θ
    right
    exact le_of_lt (one_div_pos.mpr (hw_pos r))
  have hg_nonneg : ∀ r θ, 0 ≤ g r θ := fun r θ =>
    Real.rpow_nonneg (hf_nonneg r θ) _
  have hprod_nonneg : ∀ θ, 0 ≤ ∏ r : Fin m, f r θ := fun θ =>
    Finset.prod_nonneg (fun r _ => hf_nonneg r θ)
  have hprod_cont : Continuous (fun θ : ℝ => ∏ r : Fin m, f r θ) :=
    continuous_finsetProd Finset.univ (fun r _ => hf_cont r)
  -- algebraic pointwise bound
  have hpoint : ∀ θ : ℝ,
      (∏ r : Fin m, f r θ) ≤
        J * ∑ r : Fin m, w r * (g r θ / I r) := by
    intro θ
    let z : Fin m → ℝ := fun r => g r θ / I r
    have hz_nonneg : ∀ r ∈ (Finset.univ : Finset (Fin m)), 0 ≤ z r := by
      intro r _
      exact div_nonneg (hg_nonneg r θ) (le_of_lt (hIpos r))
    have hw_nonneg : ∀ r ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w r := by
      intro r _
      exact le_of_lt (hw_pos r)
    have hAM := Real.geom_mean_le_arith_mean_weighted
      (Finset.univ : Finset (Fin m)) w z hw_nonneg hw_sum hz_nonneg
    have hzpow : ∀ r : Fin m, (z r) ^ (w r) = f r θ / (I r) ^ (w r) := by
      intro r
      have hf0 := hf_nonneg r θ
      have hpow : (g r θ) ^ (w r) = f r θ := by
        dsimp [g]
        rw [show (1 / w r) = (w r)⁻¹ by rw [one_div]]
        exact Real.rpow_inv_rpow hf0 (ne_of_gt (hw_pos r))
      dsimp [z]
      rw [Real.div_rpow (hg_nonneg r θ) (le_of_lt (hIpos r)) (w r)]
      rw [hpow]
    have hprod_z : (∏ r ∈ (Finset.univ : Finset (Fin m)), (z r) ^ (w r)) =
        (∏ r : Fin m, f r θ) / J := by
      rw [Finset.prod_congr rfl (fun r _ => hzpow r)]
      rw [Finset.prod_div_distrib]
    rw [hprod_z] at hAM
    have hmul := mul_le_mul_of_nonneg_left hAM hJnonneg
    have hJne : J ≠ 0 := ne_of_gt hJpos
    have hcancel : J * ((∏ r : Fin m, f r θ) / J) = ∏ r : Fin m, f r θ := by
      field_simp [hJne]
    rw [hcancel] at hmul
    calc
      (∏ r : Fin m, f r θ) ≤ J * ∑ r ∈ (Finset.univ : Finset (Fin m)), w r * z r := hmul
      _ = J * ∑ r : Fin m, w r * (g r θ / I r) := rfl
  -- continuity of the right-hand side
  have hRHS_cont : Continuous (fun θ : ℝ =>
      J * ∑ r : Fin m, w r * (g r θ / I r)) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun r _ =>
      continuous_const.mul ((hg_cont r).div_const _))
  -- integrate the pointwise inequality
  have hmono : (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (∏ r : Fin m, f r θ)) ≤
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        J * ∑ r : Fin m, w r * (g r θ / I r) := by
    apply intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    · exact hprod_cont.intervalIntegrable _ _
    · exact hRHS_cont.intervalIntegrable _ _
    · intro θ _
      exact hpoint θ
  refine le_trans hmono ?_
  -- evaluate the integral of the right-hand side
  have hRHSeval : (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        J * ∑ r : Fin m, w r * (g r θ / I r)) = J := by
    rw [intervalIntegral.integral_const_mul]
    have hterm_int : ∀ r : Fin m,
        (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), w r * (g r θ / I r)) = w r := by
      intro r
      have hcongr : (fun θ : ℝ => w r * (g r θ / I r)) =
          fun θ : ℝ => (w r / I r) * g r θ := by
        funext θ
        ring
      rw [hcongr, intervalIntegral.integral_const_mul, ← hI r]
      have hIne : I r ≠ 0 := ne_of_gt (hIpos r)
      field_simp [hIne]
    have hinner : (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ∑ r : Fin m, w r * (g r θ / I r)) = 1 := by
      rw [intervalIntegral.integral_finsetSum]
      · calc
          (∑ r : Fin m, ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
              w r * (g r θ / I r)) = ∑ r : Fin m, w r := by
                apply Finset.sum_congr rfl
                intro r _
                exact hterm_int r
          _ = 1 := hw_sum
      · intro r _
        apply Continuous.intervalIntegrable
        apply continuous_const.mul
        exact (hg_cont r).div_const _
    rw [hinner, mul_one]
  rw [hRHSeval]

/-! ## Bounding the `L^p` norm of a characteristic function -/

namespace FinDist

def twoSidedDist {k : ℕ} (Z : FinDist) : FinDist :=
  sumDist (fun j : Fin (2 * k) =>
    if j.val < k then Z else FinDist.negDist Z)

lemma twoSidedDist_intValued {k : ℕ} (Z : FinDist) (hZ : Z.IntValued) :
    (twoSidedDist (k := k) Z).IntValued := by
  apply sumDist_intValued
  intro j
  by_cases h : j.val < k
  · simpa [h] using hZ
  · simpa [h] using negDist_intValued Z hZ

lemma charFun_twoSided {k : ℕ} (Z : FinDist) (θ : ℝ) :
    (twoSidedDist (k := k) Z).charFun θ =
      (Z.charFun θ) ^ k * ((starRingEnd ℂ) (Z.charFun θ)) ^ k := by
  classical
  unfold twoSidedDist
  rw [charFun_sumDist]
  rw [show 2 * k = k + k by omega, Fin.prod_univ_add]
  have hfirst : (∏ i : Fin k, (if (Fin.castAdd k i).val < k then Z else negDist Z).charFun θ) =
      ∏ _i : Fin k, Z.charFun θ := by
    apply Finset.prod_congr rfl
    intro i _
    simp
  have hsecond : (∏ i : Fin k, (if (Fin.natAdd k i).val < k then Z else negDist Z).charFun θ) =
      ∏ _i : Fin k, (starRingEnd ℂ) (Z.charFun θ) := by
    apply Finset.prod_congr rfl
    intro i _
    simp [charFun_negDist]
  rw [hfirst, hsecond, Finset.prod_const, Finset.prod_const]
  simp [Finset.card_univ]

lemma charFun_twoSided_eq_ofReal {k : ℕ} (Z : FinDist) (θ : ℝ) :
    (twoSidedDist (k := k) Z).charFun θ =
      (((‖Z.charFun θ‖) ^ (2 * k) : ℝ) : ℂ) := by
  rw [charFun_twoSided]
  have hsq : Z.charFun θ * (starRingEnd ℂ) (Z.charFun θ) =
      (((‖Z.charFun θ‖) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← mul_pow, hsq]
  rw [← Complex.ofReal_pow, ← pow_mul]

lemma norm_charFun_pow_two_eq_prob {k : ℕ} (Z : FinDist) (hZ : Z.IntValued) :
    (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (‖Z.charFun θ‖) ^ (2 * k)) =
      (twoSidedDist (k := k) Z).prob 0 := by
  classical
  let W := twoSidedDist (k := k) Z
  have hW : W.IntValued := twoSidedDist_intValued Z hZ
  have hcontW : Continuous W.charFun := charFun_continuous W
  have hint := charFun_inversion W hW 0
  have hfun0 : (fun θ : ℝ =>
      Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * ((0 : ℤ) : ℂ))) * W.charFun θ) =
      W.charFun := by
    funext θ
    simp
  rw [hfun0] at hint
  have hre : (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), W.charFun θ).re =
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (W.charFun θ).re := by
    have h := intervalIntegral.intervalIntegral_re (f := W.charFun) (μ := volume)
      (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (hcontW.intervalIntegrable _ _)
    exact h.symm
  have hval : ∀ θ : ℝ, (W.charFun θ).re = (‖Z.charFun θ‖) ^ (2 * k) := by
    intro θ
    rw [show W.charFun θ = (twoSidedDist (k := k) Z).charFun θ from rfl,
      charFun_twoSided_eq_ofReal Z θ]
    exact Complex.ofReal_re _
  have hint' : W.prob 0 = (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), W.charFun θ).re := by
    simpa using hint
  change (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (‖Z.charFun θ‖) ^ (2 * k)) = W.prob 0
  rw [hint', hre]
  apply intervalIntegral.integral_congr
  intro θ _
  exact (hval θ).symm

lemma norm_charFun_pow_two_le_Q (Z : FinDist) (hZ : Z.IntValued) {k : ℕ} (hk : 1 ≤ k)
    (hQ : Z.Q ≤ 1 / 2) :
    (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (‖Z.charFun θ‖) ^ (2 * k)) ≤
      2 * (1 + 3 * Real.sqrt (3 / 2)) * Z.Q / Real.sqrt ((2 * k : ℕ) : ℝ) := by
  classical
  rw [norm_charFun_pow_two_eq_prob Z hZ]
  have h2k : 1 ≤ 2 * k := by omega
  have hQpos : 0 < Z.Q := Z.Q_pos
  have hfac : ∀ j : Fin (2 * k),
      (if j.val < k then Z else FinDist.negDist Z).Q ≤ Z.Q := by
    intro j
    by_cases h : j.val < k
    · simp [h]
    · simp [h, FinDist.negDist_Q]
  have hbound := theorem_target1_iid_kesten_zero_axiom h2k Z.Q hQpos hQ
    (fun j : Fin (2 * k) => if j.val < k then Z else FinDist.negDist Z) hfac
  have hprob_le : (twoSidedDist (k := k) Z).prob 0 ≤ (twoSidedDist (k := k) Z).Q :=
    (twoSidedDist (k := k) Z).prob_le_Q 0
  exact le_trans hprob_le (by simpa [twoSidedDist] using hbound)

lemma charFun_lp_bound (Z : FinDist) (hZ : Z.IntValued) {p : ℝ} (hp : 2 ≤ p)
    (hQ : Z.Q ≤ 1 / 2) :
    (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (‖Z.charFun θ‖) ^ p) ≤
      2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2)) * Z.Q / Real.sqrt p := by
  classical
  let k : ℕ := Nat.floor (p / 2)
  have hk1 : 1 ≤ k := by
    apply Nat.le_floor
    linarith
  have hk_le : (k : ℝ) ≤ p / 2 := Nat.floor_le (by linarith)
  have hk_lt : p / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (p / 2)
  have h2k_le : 2 * (k : ℝ) ≤ p := by linarith
  have hp_lt : p < 4 * (k : ℝ) := by
    have hkpos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith
  have hp2_lt : p / 2 < 2 * (k : ℝ) := by
    have hkpos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith
  have hcont : Continuous (fun θ : ℝ => ‖Z.charFun θ‖) := (charFun_continuous Z).norm
  have hle_point : ∀ θ : ℝ,
      (‖Z.charFun θ‖) ^ p ≤ (‖Z.charFun θ‖) ^ (2 * k) := by
    intro θ
    have h0 : 0 ≤ ‖Z.charFun θ‖ := norm_nonneg _
    have h1 : ‖Z.charFun θ‖ ≤ 1 := charFun_norm_le_one Z θ
    have hz0 : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by positivity
    have hzy : ((2 * k : ℕ) : ℝ) ≤ p := by
      have : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
      rw [this]
      exact h2k_le
    have h := Real.rpow_le_rpow_of_exponent_ge' h0 h1 hz0 hzy
    rw [Real.rpow_natCast] at h
    exact h
  have hint_le : (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (‖Z.charFun θ‖) ^ p) ≤
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (‖Z.charFun θ‖) ^ (2 * k) := by
    apply intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    · apply Continuous.intervalIntegrable
      apply hcont.rpow_const
      intro θ
      right
      linarith
    · exact (hcont.pow (2 * k)).intervalIntegrable _ _
    · intro θ _
      exact hle_point θ
  have htwo := norm_charFun_pow_two_le_Q Z hZ hk1 hQ
  refine le_trans hint_le (le_trans htwo ?_)
  have hpow2 : 0 < Real.sqrt ((2 * k : ℕ) : ℝ) := by
    apply Real.sqrt_pos.mpr
    have : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
      have : 0 < 2 * k := by omega
      exact_mod_cast this
    exact this
  have hsqrtp : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
  have hK : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  have hsqrts : Real.sqrt ((2 * k : ℕ) : ℝ) = Real.sqrt (2 * (k : ℝ)) := by rw [hK]
  have hsqrt_le : Real.sqrt p ≤ Real.sqrt 2 * Real.sqrt (2 * (k : ℝ)) := by
    have h1 : Real.sqrt p ≤ Real.sqrt (4 * (k : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    have h4 : (4 : ℝ) * (k : ℝ) = 2 * (2 * (k : ℝ)) := by ring
    rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    exact h1
  have hdiv : 1 / Real.sqrt (2 * (k : ℝ)) ≤ Real.sqrt 2 / Real.sqrt p := by
    have hpos2 : 0 < Real.sqrt (2 * (k : ℝ)) := by
      rw [← hsqrts]; exact hpow2
    exact (div_le_div_iff₀ hpos2 hsqrtp).mpr (by linarith [hsqrt_le])
  have hCpos : 0 ≤ 2 * (1 + 3 * Real.sqrt (3 / 2)) * Z.Q := by
    have hsqrt : 0 ≤ Real.sqrt (3 / 2 : ℝ) := Real.sqrt_nonneg _
    have hQpos : 0 ≤ Z.Q := le_of_lt Z.Q_pos
    positivity
  have hcomp : 2 * (1 + 3 * Real.sqrt (3 / 2)) * Z.Q /
        Real.sqrt ((2 * k : ℕ) : ℝ) ≤
      2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2)) * Z.Q / Real.sqrt p := by
    rw [hsqrts]
    have h1 := mul_le_mul_of_nonneg_left hdiv hCpos
    calc
      2 * (1 + 3 * Real.sqrt (3 / 2)) * Z.Q / Real.sqrt (2 * (k : ℝ))
          = (2 * (1 + 3 * Real.sqrt (3 / 2)) * Z.Q) *
              (1 / Real.sqrt (2 * (k : ℝ))) := by ring
      _ ≤ (2 * (1 + 3 * Real.sqrt (3 / 2)) * Z.Q) *
              (Real.sqrt 2 / Real.sqrt p) := h1
      _ = 2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2)) * Z.Q / Real.sqrt p := by ring
  exact hcomp

lemma charFun_lp_pos (Z : FinDist) {p : ℝ} (hp : 0 < p) :
    0 < ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (‖Z.charFun θ‖) ^ p := by
  have hcont : Continuous (fun θ : ℝ => (‖Z.charFun θ‖) ^ p) := by
    have hc : Continuous (fun θ : ℝ => ‖Z.charFun θ‖) := (charFun_continuous Z).norm
    exact hc.rpow_const (fun θ => Or.inr (le_of_lt hp))
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (f := fun _ : ℝ => (0 : ℝ))
    (g := fun θ : ℝ => (‖Z.charFun θ‖) ^ p)
    (by norm_num) continuousOn_const hcont.continuousOn
    (fun x _ => Real.rpow_nonneg (norm_nonneg _) p)
    ⟨0, by norm_num, by rw [charFun_zero, norm_one, Real.one_rpow]; norm_num⟩
  simpa using hlt

lemma prob_le_integral_norm_charFun (W : FinDist) (hW : W.IntValued) (x : ℝ) :
    W.prob x ≤ ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖W.charFun θ‖ := by
  classical
  by_cases hx : ∃ k : ℤ, x = (k : ℝ)
  · rcases hx with ⟨k, rfl⟩
    rw [charFun_inversion W hW k]
    have hcont : Continuous (fun θ : ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) * W.charFun θ) := by
      apply Continuous.mul
      · apply Complex.continuous_exp.comp
        have hlin : Continuous (fun θ : ℝ =>
            (-(2 * Real.pi * Complex.I * (k : ℂ))) * (θ : ℂ)) :=
          continuous_const.mul Complex.continuous_ofReal
        convert hlin using 1
        ext θ
        ring
      · exact charFun_continuous W
    have hnorm_exp : ∀ θ : ℝ,
        ‖Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ)))‖ = 1 := by
      intro θ
      have h : -(2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ)) =
          ((2 * Real.pi * θ * (-(k : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    calc
      (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) * W.charFun θ).re
          ≤ ‖∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
              Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) * W.charFun θ‖ :=
            Complex.re_le_norm _
      _ ≤ ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            ‖Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) * W.charFun θ‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ = ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖W.charFun θ‖ := by
            apply intervalIntegral.integral_congr
            intro θ _
            change ‖Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) *
              W.charFun θ‖ = ‖W.charFun θ‖
            rw [norm_mul, hnorm_exp θ, one_mul]
  · have hxnot : x ∉ W.supp := by
      intro hmem
      obtain ⟨k, hkx⟩ := hW x hmem
      exact hx ⟨k, hkx⟩
    rw [W.zero_outside x hxnot]
    exact intervalIntegral.integral_nonneg (by norm_num)
      (fun u _ => norm_nonneg _)

lemma zpow_neg_two_eq {x : ℝ} (_hx : x ≠ 0) : x ^ (-2 : ℤ) = 1 / x ^ 2 := by
  have h : (-2 : ℤ) = -(2 : ℤ) := by norm_num
  rw [h, zpow_neg]
  exact (one_div (x ^ 2)).symm

lemma sumDist_map_Q_eq {m : ℕ}
    (Y : Fin m → FinDist) (φ : ℝ → ℤ)
    (hinj : ∀ x y : ℝ, (∃ r, x ∈ (Y r).supp) → (∃ r, y ∈ (Y r).supp) →
      (φ x : ℝ) = (φ y : ℝ) → x = y)
    (hpres : ∀ f g : Fin m → ℝ,
      (∀ r, f r ∈ (Y r).supp) → (∀ r, g r ∈ (Y r).supp) →
      ((∑ r : Fin m, f r) = (∑ r : Fin m, g r) ↔
        (∑ r : Fin m, (φ (f r) : ℝ)) = (∑ r : Fin m, (φ (g r) : ℝ)))) :
    (sumDist (fun r => mapDist (Y r) (fun x => (φ x : ℝ)))).Q =
      (sumDist Y).Q := by
  classical
  let Z : Fin m → FinDist := fun r => mapDist (Y r) (fun x => (φ x : ℝ))
  let F : (Fin m → ℝ) → (Fin m → ℝ) := fun f r => (φ (f r) : ℝ)
  let PY := Fintype.piFinset (fun r => (Y r).supp)
  let PZ := Fintype.piFinset (fun r => (Z r).supp)
  have hF_mem : ∀ f ∈ PY, F f ∈ PZ := by
    intro f hf
    rw [Fintype.mem_piFinset]
    intro r
    exact mapDist_supp_mem (Y r) (fun x => (φ x : ℝ)) (f r)
      (Fintype.mem_piFinset.mp hf r)
  have hF_inj : Set.InjOn F (PY : Set (Fin m → ℝ)) := by
    intro f hf g hg hFG
    funext r
    exact hinj (f r) (g r) ⟨r, Fintype.mem_piFinset.mp hf r⟩
      ⟨r, Fintype.mem_piFinset.mp hg r⟩ (congrFun hFG r)
  have hF_surj : ∀ g ∈ PZ, ∃ f ∈ PY, F f = g := by
    intro g hg
    have hmem : ∀ r : Fin m, ∃ x ∈ (Y r).supp, (φ x : ℝ) = g r := by
      intro r
      have hgr : g r ∈ (Z r).supp := Fintype.mem_piFinset.mp hg r
      change g r ∈ (Y r).supp.image (fun x => (φ x : ℝ)) at hgr
      rcases Finset.mem_image.mp hgr with ⟨x, hx, hxg⟩
      exact ⟨x, hx, hxg⟩
    choose x hxmem hxval using hmem
    refine ⟨x, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      exact hxmem
    · funext r
      exact hxval r
  have hprod_eq : ∀ f ∈ PY,
      (∏ r : Fin m, (Z r).prob (F f r)) = ∏ r : Fin m, (Y r).prob (f r) := by
    intro f hf
    apply Finset.prod_congr rfl
    intro r _
    apply mapDist_prob_of_inj (Y r)
    · intro a ha b hb h
      exact hinj a b ⟨r, ha⟩ ⟨r, hb⟩ h
    · exact Fintype.mem_piFinset.mp hf r
  have hrel_prob : ∀ f0 ∈ PY,
      (sumDist Z).prob (∑ r : Fin m, F f0 r) =
        (sumDist Y).prob (∑ r : Fin m, f0 r) := by
    intro f0 hf0
    let x := ∑ r : Fin m, f0 r
    let y := ∑ r : Fin m, F f0 r
    have hcond : ∀ f ∈ PY, ((∑ r : Fin m, f r) = x ↔ (∑ r : Fin m, F f r) = y) := by
      intro f hf
      dsimp [x, y]
      exact hpres f f0
        (by intro r; exact Fintype.mem_piFinset.mp hf r)
        (by intro r; exact Fintype.mem_piFinset.mp hf0 r)
    rw [sumDist_prob_eq_sum_filter Z y, sumDist_prob_eq_sum_filter Y x]
    symm
    apply Finset.sum_bij (fun f _ => F f)
    · intro f hf
      rw [Finset.mem_filter] at hf ⊢
      exact ⟨hF_mem f hf.1, (hcond f hf.1).mp hf.2⟩
    · intro f1 hf1 f2 hf2 h
      exact hF_inj (Finset.mem_filter.mp hf1).1 (Finset.mem_filter.mp hf2).1 h
    · intro g hg
      rw [Finset.mem_filter] at hg
      obtain ⟨f, hfPY, hfg⟩ := hF_surj g hg.1
      refine ⟨f, ?_, hfg⟩
      rw [Finset.mem_filter]
      refine ⟨hfPY, ?_⟩
      rw [← hfg] at hg
      exact (hcond f hfPY).mpr hg.2
    · intro f hf
      exact (hprod_eq f (Finset.mem_filter.mp hf).1).symm
  apply le_antisymm
  · obtain ⟨y, hy⟩ := (sumDist Z).exists_atom_eq_Q
    rw [← hy]
    have hy_pos : 0 < (sumDist Z).prob y := by
      rw [hy]
      exact (sumDist Z).Q_pos
    have hy_mem : y ∈ (sumDist Z).supp := mem_supp_of_prob_pos _ hy_pos
    change y ∈ PZ.image (fun g : Fin m → ℝ => ∑ r : Fin m, g r) at hy_mem
    rcases Finset.mem_image.mp hy_mem with ⟨g, hgPZ, hgy⟩
    obtain ⟨f, hfPY, hfg⟩ := hF_surj g hgPZ
    have hsum_eq : (∑ r : Fin m, F f r) = y := by
      rw [hfg, hgy]
    have hrel := hrel_prob f hfPY
    rw [hsum_eq] at hrel
    rw [hrel]
    exact (sumDist Y).prob_le_Q _
  · obtain ⟨x, hx⟩ := (sumDist Y).exists_atom_eq_Q
    rw [← hx]
    have hx_pos : 0 < (sumDist Y).prob x := by
      rw [hx]
      exact (sumDist Y).Q_pos
    have hx_mem : x ∈ (sumDist Y).supp := mem_supp_of_prob_pos _ hx_pos
    change x ∈ PY.image (fun f : Fin m → ℝ => ∑ r : Fin m, f r) at hx_mem
    rcases Finset.mem_image.mp hx_mem with ⟨f, hfPY, hfx⟩
    have hrel := hrel_prob f hfPY
    rw [hfx] at hrel
    rw [← hrel]
    exact (sumDist Z).prob_le_Q _

end FinDist

theorem theorem_target1_discrete_renyi_epi {m : ℕ} (hm : 1 ≤ m)
    (Y : Fin m → FinDist) (hY : ∀ r, (Y r).Q ≤ 1 / 2) :
    (FinDist.sumDist Y).Q ≤
      (2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2))) /
        Real.sqrt (∑ r : Fin m, ((Y r).Q) ^ (-2 : ℤ)) := by
  classical
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let C0 : ℝ := 2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2))
  have hC0nonneg : 0 ≤ C0 := by
    dsimp [C0]
    positivity
  let S : ℝ := ∑ r : Fin m, ((Y r).Q) ^ (-2 : ℤ)
  have hQpos : ∀ r, 0 < (Y r).Q := fun r => (Y r).Q_pos
  have hzpow_pos : ∀ r, 0 < ((Y r).Q) ^ (-2 : ℤ) := by
    intro r
    rw [FinDist.zpow_neg_two_eq (ne_of_gt (hQpos r))]
    exact div_pos one_pos (pow_pos (hQpos r) 2)
  have hSpos : 0 < S := by
    dsimp [S]
    exact Finset.sum_pos (fun r _ => hzpow_pos r) Finset.univ_nonempty
  have hSnonneg : 0 ≤ S := le_of_lt hSpos
  have hsqrtSpos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
  by_cases hdom : ∃ r0 : Fin m, S / 2 < ((Y r0).Q) ^ (-2 : ℤ)
  · rcases hdom with ⟨r0, hr0⟩
    have hqpos := hQpos r0
    have hrw : S / 2 < 1 / ((Y r0).Q) ^ 2 := by
      simpa [FinDist.zpow_neg_two_eq (ne_of_gt hqpos)] using hr0
    have hq2pos : 0 < ((Y r0).Q) ^ 2 := pow_pos hqpos 2
    have hmid : (S / 2) * ((Y r0).Q) ^ 2 < 1 := (lt_div_iff₀ hq2pos).mp hrw
    have hsq : ((Y r0).Q * Real.sqrt S) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hSnonneg, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith
    have hprod_lt : (Y r0).Q * Real.sqrt S < Real.sqrt 2 :=
      lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) hsq
    have hQle : (Y r0).Q ≤ Real.sqrt 2 / Real.sqrt S := by
      rw [le_div_iff₀ hsqrtSpos]
      exact le_of_lt hprod_lt
    have hCge : Real.sqrt 2 ≤ C0 := by
      have hcoef : (1 : ℝ) ≤ 2 * (1 + 3 * Real.sqrt (3 / 2)) := by
        have := Real.sqrt_nonneg (3 / 2 : ℝ)
        nlinarith
      calc
        Real.sqrt 2 = Real.sqrt 2 * 1 := (mul_one _).symm
        _ ≤ Real.sqrt 2 * (2 * (1 + 3 * Real.sqrt (3 / 2))) :=
              mul_le_mul_of_nonneg_left hcoef (Real.sqrt_nonneg 2)
        _ = C0 := by dsimp [C0]; ring
    have hbound : (Y r0).Q ≤ C0 / Real.sqrt S := by
      refine le_trans hQle ?_
      exact div_le_div_of_nonneg_right hCge (le_of_lt hsqrtSpos)
    exact le_trans (FinDist.sumDist_Q_le Y r0) (by simpa [C0, S] using hbound)
  · have hbal : ∀ r : Fin m, ((Y r).Q) ^ (-2 : ℤ) ≤ S / 2 := by
      intro r
      exact le_of_not_gt (fun h => hdom ⟨r, h⟩)
    let w : Fin m → ℝ := fun r => ((Y r).Q) ^ (-2 : ℤ) / S
    have hw_pos : ∀ r, 0 < w r := by
      intro r; dsimp [w]; exact div_pos (hzpow_pos r) hSpos
    have hw_le : ∀ r, w r ≤ 1 / 2 := by
      intro r; dsimp [w]
      rw [div_le_iff₀ hSpos]
      linarith [hbal r]
    have hw_sum : ∑ r : Fin m, w r = 1 := by
      dsimp [w]
      rw [← Finset.sum_div]
      change S / S = 1
      exact div_self (ne_of_gt hSpos)
    have hQsqrtw : ∀ r : Fin m, (Y r).Q * Real.sqrt (w r) = 1 / Real.sqrt S := by
      intro r
      have hq := hQpos r
      have hwp := hw_pos r
      have hsq : ((Y r).Q * Real.sqrt (w r)) ^ 2 = (1 / Real.sqrt S) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hwp)]
        rw [div_pow, Real.sq_sqrt hSnonneg, one_pow]
        dsimp [w]
        rw [FinDist.zpow_neg_two_eq (ne_of_gt hq)]
        field_simp [ne_of_gt hq, ne_of_gt hSpos]
      have hleft : 0 ≤ (Y r).Q * Real.sqrt (w r) := by positivity
      have hright : 0 ≤ 1 / Real.sqrt S := by positivity
      exact (sq_eq_sq₀ hleft hright).mp hsq
    let V : Finset ℝ := Finset.univ.biUnion fun r : Fin m => (Y r).supp
    obtain ⟨φ, _hφ0, hφeq⟩ := tao_vu_freiman_iso_Z V m
    let Z : Fin m → FinDist := fun r => FinDist.mapDist (Y r) (fun x => (φ x : ℝ))
    have hZ_int : ∀ r, (Z r).IntValued := by
      intro r y hy
      change y ∈ (Y r).supp.image (fun x => (φ x : ℝ)) at hy
      rcases Finset.mem_image.mp hy with ⟨x, _hx, rfl⟩
      exact ⟨φ x, rfl⟩
    have hmemV : ∀ r x, x ∈ (Y r).supp → x ∈ V := by
      intro r x hx
      unfold V
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩
    have hinj : ∀ x y : ℝ, (∃ r, x ∈ (Y r).supp) → (∃ r, y ∈ (Y r).supp) →
        (φ x : ℝ) = (φ y : ℝ) → x = y := by
      intro x y hx hy hxy
      rcases hx with ⟨r1, hx1⟩
      rcases hy with ⟨r2, hy2⟩
      have hxV := hmemV r1 x hx1
      have hyV := hmemV r2 y hy2
      have hφint : φ x = φ y := by exact_mod_cast hxy
      have hiff := hφeq {x} {y}
        (by intro z hz; rw [Multiset.mem_singleton] at hz; subst hz; exact hxV)
        (by intro z hz; rw [Multiset.mem_singleton] at hz; subst hz; exact hyV)
        (by simp [hm]) (by simp [hm])
      have hsum : ({x} : Multiset ℝ).sum = ({y} : Multiset ℝ).sum := by
        exact hiff.mpr (by simpa using hφint)
      simpa using hsum
    have hpres : ∀ f g : Fin m → ℝ,
        (∀ r, f r ∈ (Y r).supp) → (∀ r, g r ∈ (Y r).supp) →
        ((∑ r : Fin m, f r) = (∑ r : Fin m, g r) ↔
          (∑ r : Fin m, (φ (f r) : ℝ)) = (∑ r : Fin m, (φ (g r) : ℝ))) := by
      intro f g hf hg
      let mf : Multiset ℝ := (Finset.univ : Finset (Fin m)).val.map f
      let mg : Multiset ℝ := (Finset.univ : Finset (Fin m)).val.map g
      have hmf_mem : ∀ x ∈ mf, x ∈ V := by
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨r, _, rfl⟩
        exact hmemV r (f r) (hf r)
      have hmg_mem : ∀ x ∈ mg, x ∈ V := by
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨r, _, rfl⟩
        exact hmemV r (g r) (hg r)
      have hmf_card : mf.card ≤ m := by dsimp [mf]; simp
      have hmg_card : mg.card ≤ m := by dsimp [mg]; simp
      have hiff := hφeq mf mg hmf_mem hmg_mem hmf_card hmg_card
      have hsumf : mf.sum = ∑ r : Fin m, f r := by
        simpa [mf] using
          (Finset.sum_eq_multiset_sum (Finset.univ : Finset (Fin m)) f).symm
      have hsumg : mg.sum = ∑ r : Fin m, g r := by
        simpa [mg] using
          (Finset.sum_eq_multiset_sum (Finset.univ : Finset (Fin m)) g).symm
      have hphif : (mf.map φ).sum = ∑ r : Fin m, φ (f r) := by
        simpa [mf, Multiset.map_map, Function.comp_def] using
          (Finset.sum_eq_multiset_sum (Finset.univ : Finset (Fin m))
            (fun r => φ (f r))).symm
      have hphig : (mg.map φ).sum = ∑ r : Fin m, φ (g r) := by
        simpa [mg, Multiset.map_map, Function.comp_def] using
          (Finset.sum_eq_multiset_sum (Finset.univ : Finset (Fin m))
            (fun r => φ (g r))).symm
      rw [hsumf, hsumg, hphif, hphig] at hiff
      have hcastf : ((∑ r : Fin m, φ (f r) : ℤ) : ℝ) =
          ∑ r : Fin m, (φ (f r) : ℝ) := by push_cast; rfl
      have hcastg : ((∑ r : Fin m, φ (g r) : ℤ) : ℝ) =
          ∑ r : Fin m, (φ (g r) : ℝ) := by push_cast; rfl
      rw [← hcastf, ← hcastg]
      constructor
      · intro h
        exact_mod_cast (hiff.mp h)
      · intro h
        exact hiff.mpr (by exact_mod_cast h)
    have hQYZ : (FinDist.sumDist Y).Q = (FinDist.sumDist Z).Q := by
      have h := FinDist.sumDist_map_Q_eq Y φ hinj hpres
      change (FinDist.sumDist Z).Q = (FinDist.sumDist Y).Q at h
      exact h.symm
    have hZsum_int : (FinDist.sumDist Z).IntValued :=
      FinDist.sumDist_intValued Z hZ_int
    let f : Fin m → ℝ → ℝ := fun r θ => ‖(Z r).charFun θ‖
    have hf_cont : ∀ r, Continuous (f r) := fun r => (FinDist.charFun_continuous (Z r)).norm
    have hf_nonneg : ∀ r θ, 0 ≤ f r θ := fun r θ => norm_nonneg _
    have hchar_eq : ∀ θ : ℝ, ‖(FinDist.sumDist Z).charFun θ‖ =
        ∏ r : Fin m, f r θ := by
      intro θ
      rw [FinDist.charFun_sumDist]
      exact norm_prod Finset.univ (fun r : Fin m => (Z r).charFun θ)
    have horig : (FinDist.sumDist Z).Q ≤
        ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (∏ r : Fin m, f r θ) := by
      have h1 : (FinDist.sumDist Z).Q ≤
          ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖(FinDist.sumDist Z).charFun θ‖ := by
        obtain ⟨x, hx⟩ := (FinDist.sumDist Z).exists_atom_eq_Q
        rw [← hx]
        exact FinDist.prob_le_integral_norm_charFun _ hZsum_int x
      have heq : (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            ‖(FinDist.sumDist Z).charFun θ‖) =
          ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (∏ r : Fin m, f r θ) := by
        apply intervalIntegral.integral_congr
        intro θ _
        exact hchar_eq θ
      rw [heq] at h1
      exact h1
    have hZQ : ∀ r : Fin m, (Z r).Q = (Y r).Q := by
      intro r
      apply FinDist.mapDist_Q_eq
      intro a ha b hb h
      exact hinj a b ⟨r, ha⟩ ⟨r, hb⟩ h
    let I : Fin m → ℝ := fun r =>
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (f r θ) ^ (1 / w r)
    have hIpos : ∀ r, 0 < I r := by
      intro r
      exact FinDist.charFun_lp_pos (Z r) (one_div_pos.mpr (hw_pos r))
    have hholder := holder_weighted_integral f w hf_nonneg hf_cont hw_pos hw_sum I
      (fun r => rfl) hIpos
    have hIbound : ∀ r, I r ≤ C0 / Real.sqrt S := by
      intro r
      have hp : 2 ≤ 1 / w r := by
        have hwp := hw_pos r
        rw [le_div_iff₀ hwp]
        linarith [hw_le r]
      have hlb := FinDist.charFun_lp_bound (Z r) (hZ_int r) hp
        (by rw [hZQ r]; exact hY r)
      have hsqrtp : Real.sqrt (1 / w r) = 1 / Real.sqrt (w r) := by
        rw [one_div, Real.sqrt_inv]
        simp [one_div]
      have hsqrw : Real.sqrt (w r) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (hw_pos r))
      have hstep : C0 * (Y r).Q / Real.sqrt (1 / w r) =
          C0 * ((Y r).Q * Real.sqrt (w r)) := by
        rw [hsqrtp]
        field_simp [hsqrw]
      calc
        I r ≤ C0 * (Y r).Q / Real.sqrt (1 / w r) := by
          simpa [C0, I, f, hZQ r] using hlb
        _ = C0 * ((Y r).Q * Real.sqrt (w r)) := hstep
        _ = C0 * (1 / Real.sqrt S) := by rw [hQsqrtw r]
        _ = C0 / Real.sqrt S := by ring
    have hprod_le : (∏ r : Fin m, (I r) ^ (w r)) ≤
        ∏ r : Fin m, (C0 / Real.sqrt S) ^ (w r) := by
      apply Finset.prod_le_prod₀
      · intro r _
        exact Real.rpow_nonneg (le_of_lt (hIpos r)) _
      · intro r _
        exact Real.rpow_le_rpow (le_of_lt (hIpos r)) (hIbound r) (le_of_lt (hw_pos r))
    have hconstprod : (∏ r : Fin m, (C0 / Real.sqrt S) ^ (w r)) = C0 / Real.sqrt S := by
      have hbase_nonneg : 0 ≤ C0 / Real.sqrt S := by positivity
      rw [← Real.rpow_sum_of_nonneg hbase_nonneg (fun r _ => le_of_lt (hw_pos r))]
      rw [hw_sum, Real.rpow_one]
    have hboundZ : (FinDist.sumDist Z).Q ≤ C0 / Real.sqrt S := by
      calc
        (FinDist.sumDist Z).Q ≤
            ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (∏ r : Fin m, f r θ) := horig
        _ ≤ ∏ r : Fin m, (I r) ^ (w r) := hholder
        _ ≤ ∏ r : Fin m, (C0 / Real.sqrt S) ^ (w r) := hprod_le
        _ = C0 / Real.sqrt S := hconstprod
    rw [hQYZ]
    simpa [C0, S] using hboundZ

/-! ## Layer decomposition and the active multiset functional -/

def multOf {k : ℕ} (b : Fin k → ℝ) (v : ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin k => b j = v).card

def multProfile {k : ℕ} (b : Fin k → ℝ) : Multiset ℕ :=
  (Finset.univ.image b).val.map (fun v => multOf b v)

def sortedMult {k : ℕ} (b : Fin k → ℝ) : List ℕ :=
  (multProfile b).sort (fun a c : ℕ => a ≥ c)

def layerSize {k : ℕ} (b : Fin k → ℝ) (r : ℕ) : ℕ :=
  if r = 0 then 0 else
    ((Finset.univ : Finset (Fin (sortedMult b).length)).filter
      fun i => r ≤ (sortedMult b).get i).card

def activeM {k : ℕ} (b : Fin k → ℝ) : ℝ :=
  ∑ i : Fin (sortedMult b).length,
    (((i.val + 1 : ℕ) : ℝ) ^ 2) * (((sortedMult b).get i : ℕ) : ℝ)

def multisetM {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin (sortedMult w).length,
    ((i.val : ℕ) : ℝ) ^ 2 * (((sortedMult w).get i : ℕ) : ℝ)

lemma activeM_eq_sum_multiplicities {k : ℕ} (b : Fin k → ℝ) :
    activeM b = ∑ i : Fin (sortedMult b).length,
      (((i.val + 1 : ℕ) : ℝ) ^ 2) * (((sortedMult b).get i : ℕ) : ℝ) := rfl

lemma multisetM_eq_sum_multiplicities {n : ℕ} (w : Fin n → ℝ) :
    multisetM w = ∑ i : Fin (sortedMult w).length,
      ((i.val : ℕ) : ℝ) ^ 2 * (((sortedMult w).get i : ℕ) : ℝ) := rfl

lemma fin_mem_downward_iff_lt_card {n : ℕ} (S : Finset (Fin n))
    (hdown : ∀ i j : Fin n, i ≤ j → j ∈ S → i ∈ S) (i : Fin n) :
    i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ S := by
      intro j hj
      exact hdown j i (Finset.mem_Iic.mp hj) hi
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.Iio i := by
      intro j hj
      rw [Finset.mem_Iio]
      rw [lt_iff_not_ge]
      intro hle
      exact hnot (hdown i j hle hj)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega

lemma layerSize_zero {k : ℕ} (b : Fin k → ℝ) : layerSize b 0 = 0 := by
  simp [layerSize]

lemma layerSize_eq_iff {k : ℕ} (b : Fin k → ℝ) {r : ℕ} (hr : 1 ≤ r)
    (i : Fin (sortedMult b).length) :
    r ≤ (sortedMult b).get i ↔ i.val < layerSize b r := by
  classical
  let l := sortedMult b
  let S : Finset (Fin l.length) :=
    Finset.univ.filter fun i => r ≤ l.get i
  have hS : layerSize b r = S.card := by
    unfold layerSize
    rw [if_neg (by omega)]
  have hdown : ∀ i j : Fin l.length, i ≤ j → j ∈ S → i ∈ S := by
    intro i j hij hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hanti : l.get j ≤ l.get i := by
      have hpw := Multiset.pairwise_sort (multProfile b) (fun a c : ℕ => a ≥ c)
      have hpw' : List.Pairwise (fun a c : ℕ => a ≥ c) l := hpw
      rcases lt_or_eq_of_le hij with hlt | heq
      · exact (List.pairwise_iff_get.mp hpw' i j hlt)
      · rw [heq]
    exact le_trans hj.2 hanti
  rw [hS]
  have hmemS : i ∈ S ↔ r ≤ l.get i := by simp [S]
  rw [← hmemS]
  exact fin_mem_downward_iff_lt_card S hdown i

lemma nat_sum_range_ite_le {m k : ℕ} (hm : m ≤ k) :
    (∑ r ∈ Finset.range k, if r + 1 ≤ m then 1 else 0) = m := by
  rw [← Finset.sum_filter]
  have hfilter : (Finset.range k).filter (fun r => r + 1 ≤ m) = Finset.range m := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter]
  simp

lemma nat_cast_eq_sum_range_ite {m k : ℕ} (hm : m ≤ k) :
    (m : ℝ) = ∑ r ∈ Finset.range k, (if r + 1 ≤ m then (1 : ℝ) else 0) := by
  have h := nat_sum_range_ite_le hm
  have hcast : ((∑ r ∈ Finset.range k, if r + 1 ≤ m then 1 else 0 : ℕ) : ℝ) =
      ∑ r ∈ Finset.range k, (if r + 1 ≤ m then (1 : ℝ) else 0) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> simp
  rw [h] at hcast
  exact hcast

lemma sum_range_sq_succ (L : ℕ) :
    (∑ i ∈ Finset.range L, (((i + 1 : ℕ) : ℝ)) ^ 2) =
      (L : ℝ) * ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 6 := by
  induction L with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring

lemma sum_fin_indicator_sq {n L : ℕ} (hL : L ≤ n) :
    (∑ i : Fin n, if i.val < L then (((i.val + 1 : ℕ) : ℝ) ^ 2) else 0) =
      (L : ℝ) * ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 6 := by
  classical
  have hfilt : (∑ i : Fin n,
        if i.val < L then (((i.val + 1 : ℕ) : ℝ) ^ 2) else 0) =
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < L),
        (((i.val + 1 : ℕ) : ℝ) ^ 2) := by
    symm
    rw [Finset.sum_filter]
  rw [hfilt]
  let emb : Fin L → Fin n := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hL⟩
  have hbij : (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < L),
        (((i.val + 1 : ℕ) : ℝ) ^ 2)) =
      ∑ j : Fin L, (((j.val + 1 : ℕ) : ℝ) ^ 2) := by
    symm
    apply Finset.sum_bij (fun j _ => emb j)
    · intro j _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [emb, j.isLt]⟩
    · intro j1 _ j2 _ h
      have hv : (emb j1).val = (emb j2).val := congrArg Fin.val h
      apply Fin.ext
      simpa [emb] using hv
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨⟨i.val, hi.2⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      rfl
    · intro j _
      rfl
  rw [hbij]
  rw [Fin.sum_univ_eq_sum_range (fun i => (((i + 1 : ℕ) : ℝ) ^ 2)) L]
  exact sum_range_sq_succ L

lemma sumSq_le_cube (L : ℕ) :
    (L : ℝ) * ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 6 ≤ (L : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos L with h0 | hpos
  · subst L
    norm_num
  · have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hpos
    have hnonneg : 0 ≤ (L : ℝ) * ((L : ℝ) - 1) * (4 * (L : ℝ) + 1) := by
      have h1 : 0 ≤ (L : ℝ) := by linarith
      have h2 : 0 ≤ (L : ℝ) - 1 := by linarith
      have h3 : 0 ≤ 4 * (L : ℝ) + 1 := by linarith
      positivity
    have heq : 6 * ((L : ℝ) * ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 6) =
        6 * (L : ℝ) ^ 3 - (L : ℝ) * ((L : ℝ) - 1) * (4 * (L : ℝ) + 1) := by ring
    nlinarith [heq, hnonneg]

lemma sortedMult_get_le_card {k : ℕ} (b : Fin k → ℝ)
    (i : Fin (sortedMult b).length) : (sortedMult b).get i ≤ k := by
  classical
  have hmem : (sortedMult b).get i ∈ multProfile b := by
    apply (Multiset.mem_sort (fun a c : ℕ => a ≥ c)).mp
    exact List.get_mem (sortedMult b) i
  rcases Multiset.mem_map.mp hmem with ⟨v, hv, hvm⟩
  rw [← hvm]
  unfold multOf
  exact le_trans (Finset.card_filter_le _ _) (by simp)

lemma sortedMult_get_pos {k : ℕ} (b : Fin k → ℝ)
    (i : Fin (sortedMult b).length) : 1 ≤ (sortedMult b).get i := by
  classical
  have hmem : (sortedMult b).get i ∈ multProfile b := by
    apply (Multiset.mem_sort (fun a c : ℕ => a ≥ c)).mp
    exact List.get_mem (sortedMult b) i
  rcases Multiset.mem_map.mp hmem with ⟨v, hv, hvm⟩
  rw [← hvm]
  unfold multOf
  have hv' : v ∈ Finset.univ.image b := hv
  rcases Finset.mem_image.mp hv' with ⟨j, _, rfl⟩
  have hpos : 0 < (Finset.univ.filter fun j' : Fin k => b j' = b j).card := by
    apply Finset.card_pos.mpr
    exact ⟨j, by simp⟩
  omega

lemma activeM_pos {k : ℕ} (c : Fin k → ℝ) (hk : 1 ≤ k) : 0 < activeM c := by
  classical
  let s := (sortedMult c).length
  have himage : (Finset.univ.image c).Nonempty := by
    refine ⟨c ⟨0, by omega⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hlen : 0 < s := by
    dsimp [s, sortedMult]
    rw [Multiset.length_sort]
    unfold multProfile
    rw [Multiset.card_map]
    exact Finset.card_pos.mpr himage
  haveI : Nonempty (Fin s) := ⟨⟨0, hlen⟩⟩
  unfold activeM
  apply Finset.sum_pos
  · intro i _
    have hpos := sortedMult_get_pos c i
    have hposR : (0 : ℝ) < ((sortedMult c).get i : ℕ) := by exact_mod_cast hpos
    positivity
  · exact Finset.univ_nonempty

lemma layerSize_le_length {k : ℕ} (b : Fin k → ℝ) (r : ℕ) :
    layerSize b r ≤ (sortedMult b).length := by
  unfold layerSize
  split_ifs with hr
  · omega
  · exact le_trans
      (Finset.card_filter_le
        (s := (Finset.univ : Finset (Fin (sortedMult b).length)))
        (p := fun i => r ≤ (sortedMult b).get i)) (by simp)

lemma card_fin_filter_get {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin l.length => p (l.get i)).card =
      (l.filter (fun a => decide (p a))).length := by
  classical
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [Finset.card_filter]
      change (∑ i : Fin (t.length + 1), if p ((a :: t).get i) then 1 else 0) =
        (List.filter (fun a => decide (p a)) (a :: t)).length
      rw [Fin.sum_univ_succ]
      have hget0 : (a :: t).get (0 : Fin (t.length + 1)) = a := rfl
      have hgetsucc : ∀ i : Fin t.length, (a :: t).get i.succ = t.get i := by
        intro i; rfl
      simp only [hget0, hgetsucc]
      rw [← Finset.card_filter (p := fun i : Fin t.length => p (t.get i)) (s := Finset.univ)]
      rw [ih]
      by_cases hpa : p a
      · simp [List.filter, hpa]
        omega
      · simp [List.filter, hpa]

lemma finset_filter_val_card {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (Multiset.filter p s.val).card = (s.filter p).card := by
  rw [← Finset.filter_val p s]
  rfl

lemma layerSize_eq_distinct_filter {k : ℕ} (b : Fin k → ℝ) {r : ℕ} (hr : 1 ≤ r) :
    layerSize b r =
      ((Finset.univ.image b).filter fun v => r ≤ multOf b v).card := by
  classical
  unfold layerSize
  rw [if_neg (by omega)]
  rw [card_fin_filter_get (sortedMult b) (fun m : ℕ => r ≤ m)]
  have hs : (↑(sortedMult b) : Multiset ℕ) = multProfile b :=
    Multiset.sort_eq (multProfile b) (fun a c : ℕ => a ≥ c)
  have hlist : ((sortedMult b).filter fun m => decide (r ≤ m)).length =
      (Multiset.filter (fun m : ℕ => r ≤ m) (multProfile b)).card := by
    have hc := Multiset.filter_coe (p := fun m : ℕ => r ≤ m) (l := sortedMult b)
    have hc2 : Multiset.filter (fun m : ℕ => r ≤ m) (multProfile b) =
        ↑((sortedMult b).filter fun m => decide (r ≤ m)) := by
      rw [← hs]
      exact hc
    have hcard := congrArg Multiset.card hc2
    simpa using hcard.symm
  rw [hlist]
  unfold multProfile
  rw [Multiset.filter_map, Multiset.card_map]
  rw [finset_filter_val_card]
  congr 1

noncomputable def fiberEmb {k : ℕ} (c : Fin k → ℝ) (v : ℝ) :
    Fin (multOf c v) ↪o Fin k :=
  (Finset.univ.filter fun j : Fin k => c j = v).orderEmbOfFin (by rfl)

lemma fiberEmb_mem {k : ℕ} (c : Fin k → ℝ) (v : ℝ) (r : Fin (multOf c v)) :
    c (fiberEmb c v r) = v := by
  have hmem := Finset.orderEmbOfFin_mem
    (s := Finset.univ.filter fun j : Fin k => c j = v) (by rfl) r
  exact (Finset.mem_filter.mp hmem).2

lemma fiberEmb_surj {k : ℕ} (c : Fin k → ℝ) (v : ℝ) {j : Fin k} (hj : c j = v) :
    ∃ r : Fin (multOf c v), fiberEmb c v r = j := by
  classical
  have hjF : j ∈ Finset.univ.filter (fun i : Fin k => c i = v) := by
    simp [hj]
  have himg := Finset.image_orderEmbOfFin_univ
    (s := Finset.univ.filter fun i : Fin k => c i = v) (by rfl)
  have hmem : j ∈ (Finset.univ : Finset (Fin (multOf c v))).image (fiberEmb c v) := by
    rw [show (Finset.univ : Finset (Fin (multOf c v))).image (fiberEmb c v) =
      Finset.univ.filter fun i : Fin k => c i = v from himg]
    exact hjF
  rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
  exact ⟨r, hr⟩

def layerOf {k : ℕ} (c : Fin k → ℝ) (j : Fin k) : ℕ :=
  ((Finset.univ.filter fun i : Fin k => c i = c j ∧ i < j).card) + 1

lemma layerOf_pos {k : ℕ} (c : Fin k → ℝ) (j : Fin k) : 1 ≤ layerOf c j := by
  unfold layerOf
  omega

lemma layerOf_le_mult {k : ℕ} (c : Fin k → ℝ) (j : Fin k) :
    layerOf c j ≤ multOf c (c j) := by
  classical
  let small := Finset.univ.filter fun i : Fin k => c i = c j ∧ i < j
  let fib := Finset.univ.filter fun i : Fin k => c i = c j
  have hjnot : j ∉ small := by simp [small]
  have hsub : insert j small ⊆ fib := by
    intro i hi
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hsi
    · simp [fib]
    · rw [Finset.mem_filter] at hsi
      simp [fib, hsi.2.1]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hjnot] at hcard
  change small.card + 1 ≤ multOf c (c j)
  simpa [multOf, fib] using hcard

lemma layerOf_le_maxMult {k : ℕ} (c : Fin k → ℝ) (j : Fin k) :
    layerOf c j ≤ maxMult c := by
  exact le_trans (layerOf_le_mult c j) (fiber_card_le_maxMult c (c j))

lemma layerOf_lt_of_val_eq_lt {k : ℕ} (c : Fin k → ℝ) {i j : Fin k}
    (hcij : c i = c j) (hij : i < j) : layerOf c i < layerOf c j := by
  classical
  let si := Finset.univ.filter fun x : Fin k => c x = c i ∧ x < i
  let sj := Finset.univ.filter fun x : Fin k => c x = c j ∧ x < j
  have hi_notin : i ∉ si := by simp [si]
  have hsub : insert i si ⊆ sj := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxsi
    · simp [sj, hcij.symm, hij]
    · rw [Finset.mem_filter] at hxsi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, lt_trans hxsi.2.2 hij⟩
      rw [← hcij]
      exact hxsi.2.1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hi_notin] at hcard
  unfold layerOf
  change si.card + 1 < sj.card + 1
  omega

lemma layerOf_fiberEmb {k : ℕ} (c : Fin k → ℝ) (v : ℝ)
    (r0 : Fin (multOf c v)) :
    layerOf c (fiberEmb c v r0) = r0.val + 1 := by
  classical
  let emb := fiberEmb c v
  let j := emb r0
  have hjv : c j = v := fiberEmb_mem c v r0
  let s := Finset.univ.filter fun i : Fin k => c i = c j ∧ i < j
  have hcard : s.card = r0.val := by
    let target := Finset.univ.filter fun i : Fin k => c i = v ∧ i < j
    have hset : s = target := by
      ext i
      simp only [s, target, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hjv]
    rw [hset]
    have hbij : target.card = (Finset.Iio r0).card := by
      symm
      apply Finset.card_bij (fun (r : Fin (multOf c v)) _ => emb r)
      · intro r hr
        rw [Finset.mem_Iio] at hr
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fiberEmb_mem c v r, ?_⟩
        exact emb.lt_iff_lt.mpr hr
      · intro r1 _ r2 _ h
        exact emb.injective h
      · intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨r, hr⟩ := fiberEmb_surj c v hi.2.1
        refine ⟨r, ?_, hr⟩
        rw [Finset.mem_Iio, ← emb.lt_iff_lt, hr]
        exact hi.2.2
    rw [hbij, Fin.card_Iio]
  unfold layerOf
  change s.card + 1 = r0.val + 1
  rw [hcard]

lemma layerOf_eq_iff_fiber {k : ℕ} (c : Fin k → ℝ) (v : ℝ)
    (r0 : Fin (multOf c v)) (j : Fin k) (hj : c j = v) :
    layerOf c j = r0.val + 1 ↔ j = fiberEmb c v r0 := by
  constructor
  · intro hlo
    have hmem : (Finset.univ : Finset (Fin (multOf c v))).image (fiberEmb c v) =
        Finset.univ.filter fun i : Fin k => c i = v := by
      dsimp [fiberEmb]
      exact Finset.image_orderEmbOfFin_univ
        (s := Finset.univ.filter fun i : Fin k => c i = v) (by rfl)
    have hjF : j ∈ (Finset.univ : Finset (Fin (multOf c v))).image (fiberEmb c v) := by
      rw [hmem]
      simp [hj]
    rcases Finset.mem_image.mp hjF with ⟨r, _, rfl⟩
    have hlo_r : layerOf c (fiberEmb c v r) = r.val + 1 := layerOf_fiberEmb c v r
    have hrv : r.val = r0.val := by omega
    have hfin : r = r0 := Fin.ext hrv
    rw [hfin]
  · intro h
    rw [h]
    exact layerOf_fiberEmb c v r0

def layerFinset {k : ℕ} (c : Fin k → ℝ) (m : ℕ) (r0 : Fin m) : Finset (Fin k) :=
  Finset.univ.filter fun j => layerOf c j = r0.val + 1

lemma layerFinset_card {k : ℕ} (c : Fin k → ℝ) (m : ℕ) (r0 : Fin m) :
    (layerFinset c m r0).card =
      ((Finset.univ.image c).filter fun v => r0.val + 1 ≤ multOf c v).card := by
  classical
  apply Finset.card_bij (fun j _ => c j)
  · intro j hj
    simp only [layerFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
    have hlo : layerOf c j = r0.val + 1 := hj
    rw [← hlo]
    exact layerOf_le_mult c j
  · intro j1 hj1 j2 hj2 hval
    simp only [layerFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    have hlo1 : layerOf c j1 = r0.val + 1 := hj1
    have hlo2 : layerOf c j2 = r0.val + 1 := hj2
    rcases lt_trichotomy j1 j2 with hlt | heq | hgt
    · have := layerOf_lt_of_val_eq_lt c hval hlt
      omega
    · exact heq
    · have := layerOf_lt_of_val_eq_lt c hval.symm hgt
      omega
  · intro v hv
    rw [Finset.mem_filter] at hv
    rcases Finset.mem_image.mp hv.1 with ⟨j, _, rfl⟩
    have hlt : r0.val < multOf c (c j) := by omega
    let r0f : Fin (multOf c (c j)) := ⟨r0.val, hlt⟩
    let jj := fiberEmb c (c j) r0f
    refine ⟨jj, ?_, ?_⟩
    · simp only [layerFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      have h := layerOf_fiberEmb c (c j) r0f
      simpa [r0f] using h
    · exact fiberEmb_mem c (c j) r0f

lemma layerFinset_card_eq_layerSize {k : ℕ} (c : Fin k → ℝ) (m : ℕ) (r0 : Fin m) :
    (layerFinset c m r0).card = layerSize c (r0.val + 1) := by
  rw [layerFinset_card c m r0, layerSize_eq_distinct_filter c (by omega)]

lemma activeM_le_sum_layer_cubes {k : ℕ} (b : Fin k → ℝ) :
    activeM b ≤ ∑ r ∈ Finset.range k,
      (((layerSize b (r + 1) : ℕ)) : ℝ) ^ 3 := by
  classical
  let l := sortedMult b
  let s := l.length
  have hle_k : ∀ i : Fin s, l.get i ≤ k := fun i => sortedMult_get_le_card b i
  calc
    activeM b = ∑ i : Fin s, (((i.val + 1 : ℕ) : ℝ) ^ 2) *
        (((l.get i : ℕ)) : ℝ) := rfl
    _ = ∑ i : Fin s, (((i.val + 1 : ℕ) : ℝ) ^ 2) *
          ∑ r ∈ Finset.range k, (if r + 1 ≤ l.get i then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [nat_cast_eq_sum_range_ite (hle_k i)]
    _ = ∑ i : Fin s, ∑ r ∈ Finset.range k,
          (((i.val + 1 : ℕ) : ℝ) ^ 2) *
            (if r + 1 ≤ l.get i then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
    _ = ∑ r ∈ Finset.range k, ∑ i : Fin s,
          (((i.val + 1 : ℕ) : ℝ) ^ 2) *
            (if r + 1 ≤ l.get i then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ r ∈ Finset.range k,
          (((layerSize b (r + 1) : ℕ) : ℝ) *
            (((layerSize b (r + 1) : ℕ) : ℝ) + 1) *
            (2 * ((layerSize b (r + 1) : ℕ) : ℝ) + 1) / 6) := by
          apply Finset.sum_congr rfl
          intro r _
          have hr1 : 1 ≤ r + 1 := by omega
          have hLle : layerSize b (r + 1) ≤ s := layerSize_le_length b (r + 1)
          have hcond : ∀ i : Fin s,
              (((i.val + 1 : ℕ) : ℝ) ^ 2) *
                  (if r + 1 ≤ l.get i then (1 : ℝ) else 0) =
                (if i.val < layerSize b (r + 1) then
                  (((i.val + 1 : ℕ) : ℝ) ^ 2) else 0) := by
            intro i
            by_cases h : r + 1 ≤ l.get i
            · have hlt : i.val < layerSize b (r + 1) :=
                (layerSize_eq_iff b hr1 i).mp h
              rw [if_pos h, if_pos hlt, mul_one]
            · have hnot : ¬ i.val < layerSize b (r + 1) := fun hlt =>
                h ((layerSize_eq_iff b hr1 i).mpr hlt)
              rw [if_neg h, if_neg hnot, mul_zero]
          rw [Finset.sum_congr rfl (fun i _ => hcond i)]
          exact sum_fin_indicator_sq hLle
    _ ≤ ∑ r ∈ Finset.range k, (((layerSize b (r + 1) : ℕ)) : ℝ) ^ 3 := by
          apply Finset.sum_le_sum
          intro r _
          exact sumSq_le_cube (layerSize b (r + 1))

def uniformMapDist {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 0 < Fintype.card α) (f : α → ℝ) : FinDist where
  supp := Finset.univ.image f
  prob := fun x =>
    ((Finset.univ.filter fun a : α => f a = x).card : ℝ) /
      (Fintype.card α : ℝ)
  nonneg := by
    intro x _
    positivity
  sum_eq_one := by
    classical
    let S := Finset.univ.image f
    have hfiber : (∑ x ∈ S,
        ((Finset.univ.filter fun a : α => f a = x).card : ℝ) /
          (Fintype.card α : ℝ))
        = ((∑ x ∈ S,
            ((Finset.univ.filter fun a : α => f a = x).card : ℝ))) /
            (Fintype.card α : ℝ) := by
      rw [Finset.sum_div]
    rw [hfiber]
    have hcard : (∑ x ∈ S,
        ((Finset.univ.filter fun a : α => f a = x).card : ℝ))
        = (Fintype.card α : ℝ) := by
      have hnat : (∑ x ∈ S,
          (Finset.univ.filter fun a : α => f a = x).card) = Fintype.card α := by
        have h := Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset α)) (t := S) (f := f)
          (fun a ha => Finset.mem_image.mpr ⟨a, ha, rfl⟩)
        simpa [S] using h.symm
      exact_mod_cast hnat
    rw [hcard]
    have hαne : (Fintype.card α : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hα)
    field_simp [hαne]
  zero_outside := by
    intro x hx
    have hempty : (Finset.univ.filter fun a : α => f a = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ h
      exact hx (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)
    simp [hempty]

namespace FinDist

lemma card_filter_eq_subtype {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter fun a => p a).card = Fintype.card {a // p a} := by
  rw [Fintype.card_subtype]

noncomputable def equivFiber {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (f : ∀ i, α i → ℝ) (g : (i : ι) → ℝ) :
    {a : (i : ι) → α i // (fun i => f i (a i)) = g} ≃
      ((i : ι) → {a : α i // f i a = g i}) where
  toFun a i := ⟨a.1 i, congrFun a.2 i⟩
  invFun h := ⟨fun i => (h i).1, by funext i; exact (h i).2⟩
  left_inv a := by ext i; rfl
  right_inv h := by funext i; rfl

lemma card_fiber_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (f : ∀ i, α i → ℝ) (g : (i : ι) → ℝ) :
    (Finset.univ.filter fun a : (i : ι) → α i =>
        (fun i => f i (a i)) = g).card
      = ∏ i : ι, (Finset.univ.filter fun a : α i => f i a = g i).card := by
  classical
  rw [card_filter_eq_subtype (p := fun a : (i : ι) → α i => (fun i => f i (a i)) = g)]
  rw [Fintype.card_congr (equivFiber f g)]
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [← card_filter_eq_subtype (p := fun a : α i => f i a = g i)]

lemma sumDist_uniformMapDist_prob {m : ℕ}
    {α : Fin m → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (hcard : ∀ i, 0 < Fintype.card (α i)) (f : ∀ i, α i → ℝ) (x : ℝ) :
    (sumDist (fun i : Fin m => uniformMapDist (hcard i) (f i))).prob x =
      ((Finset.univ.filter fun a : (i : Fin m) → α i =>
        (∑ i : Fin m, f i (a i)) = x).card : ℝ) /
        (∏ i : Fin m, (Fintype.card (α i) : ℝ)) := by
  classical
  let S : Fin m → Finset ℝ := fun i => Finset.univ.image (f i)
  let G : Finset ((i : Fin m) → α i) :=
    Finset.univ.filter fun a : (i : Fin m) → α i => (∑ i : Fin m, f i (a i)) = x
  let T : Finset ((i : Fin m) → ℝ) :=
    (Fintype.piFinset S).filter fun g : (i : Fin m) → ℝ => (∑ i : Fin m, g i) = x
  have hprob : (sumDist (fun i : Fin m => uniformMapDist (hcard i) (f i))).prob x =
      ∑ g ∈ T, ∏ i : Fin m, (uniformMapDist (hcard i) (f i)).prob (g i) := by
    have h := sumDist_prob_eq_sum_filter
      (fun i : Fin m => uniformMapDist (hcard i) (f i)) x
    have hSfun : (fun i : Fin m => (uniformMapDist (hcard i) (f i)).supp) = S := by
      funext i
      rfl
    rw [hSfun] at h
    simpa [T] using h
  have hstep : ∀ g : (i : Fin m) → ℝ,
      (∏ i : Fin m, (uniformMapDist (hcard i) (f i)).prob (g i)) =
        ((∏ i : Fin m,
            ((Finset.univ.filter fun a : α i => f i a = g i).card : ℝ)) /
          (∏ i : Fin m, (Fintype.card (α i) : ℝ))) := by
    intro g
    have hterm : ∀ i : Fin m,
        (uniformMapDist (hcard i) (f i)).prob (g i) =
          ((Finset.univ.filter fun a : α i => f i a = g i).card : ℝ) /
            (Fintype.card (α i) : ℝ) := by
      intro i
      rfl
    rw [Finset.prod_congr rfl (fun i _ => hterm i)]
    rw [Finset.prod_div_distrib]
  rw [hprob]
  rw [Finset.sum_congr rfl (fun g _ => hstep g)]
  rw [← Finset.sum_div]
  have hnum : (∑ g ∈ T,
      ∏ i : Fin m,
        ((Finset.univ.filter fun a : α i => f i a = g i).card : ℝ)) =
      (G.card : ℝ) := by
    let H : ((i : Fin m) → α i) → ((i : Fin m) → ℝ) := fun a i => f i (a i)
    have hmaps : ∀ a ∈ G, H a ∈ T := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨?_, ha.2⟩
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_image.mpr ⟨a i, Finset.mem_univ _, rfl⟩
    have hcardG := Finset.card_eq_sum_card_fiberwise
      (s := G) (t := T) (f := H) hmaps
    have hcardG_real : (G.card : ℝ) =
        ∑ g ∈ T, ((G.filter fun a => H a = g).card : ℝ) := by
      exact_mod_cast hcardG
    rw [hcardG_real]
    apply Finset.sum_congr rfl
    intro g hg
    have hgx : (∑ i : Fin m, g i) = x := (Finset.mem_filter.mp hg).2
    have hfilter_eq : (G.filter fun a : (i : Fin m) → α i => H a = g) =
        Finset.univ.filter fun a : (i : Fin m) → α i => H a = g := by
      ext a
      simp only [G, H, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact h.2
      · intro h
        refine ⟨?_, h⟩
        have hsum : (∑ i : Fin m, f i (a i)) = ∑ i : Fin m, g i := by
          apply Finset.sum_congr rfl
          intro i _
          exact congrFun h i
        rw [hsum, hgx]
    rw [hfilter_eq]
    have hnat := card_fiber_pi f g
    have hnatR := congrArg (fun n : ℕ => (n : ℝ)) hnat
    simpa [H, Nat.cast_prod] using hnatR.symm
  rw [hnum]

end FinDist

/-! ## External Erdős–Moser theorem and Rademacher distinct-weight bound -/

/-- Proved from scratch (zero external axioms) via finite-sum `ZMod p` Halász (`r = 1`,
    Sárközy–Szemerédi) in `HalaszFiniteSum.lean`:
    Erdős–Moser bound for strictly positive distinct Rademacher weights. -/
theorem stanley_1980_erdos_moser :
  ∃ C_S : ℝ, 0 < C_S ∧
    ∀ (t : ℕ), 1 ≤ t →
      ∀ (v : Fin t → ℝ), StrictMono v → (∀ i, 0 < v i) →
        ∀ (x : ℝ),
          ((Finset.univ.filter fun ε : Fin t → Bool =>
            (∑ i : Fin t, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card : ℝ) /
            ((2 : ℝ) ^ t) ≤ C_S / ((t : ℝ) ^ (3 / 2 : ℝ)) :=
  stanley_1980_erdos_moser_proved

noncomputable def stanleyConst : ℝ := Classical.choose stanley_1980_erdos_moser

lemma stanleyConst_pos : 0 < stanleyConst :=
  (Classical.choose_spec stanley_1980_erdos_moser).1

lemma stanley_bound {t : ℕ} (ht : 1 ≤ t) (v : Fin t → ℝ)
    (hm : StrictMono v) (hp : ∀ i, 0 < v i) (x : ℝ) :
    ((Finset.univ.filter fun ε : Fin t → Bool =>
      (∑ i : Fin t, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card : ℝ) /
      ((2 : ℝ) ^ t) ≤ stanleyConst / ((t : ℝ) ^ (3 / 2 : ℝ)) :=
  (Classical.choose_spec stanley_1980_erdos_moser).2 t ht v hm hp x

lemma rademacher_positive_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (v : Fin ℓ → ℝ)
    (hvinj : Function.Injective v) (hpos : ∀ i, 0 < v i) (x : ℝ) :
    ((Finset.univ.filter fun ε : Fin ℓ → Bool =>
      (∑ i : Fin ℓ, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card : ℝ) /
      ((2 : ℝ) ^ ℓ) ≤ stanleyConst / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
  classical
  let e := Tuple.sort v
  let v' : Fin ℓ → ℝ := fun i => v (e i)
  have hv'_strict : StrictMono v' := by
    intro i j hij
    have hm : Monotone v' := Tuple.monotone_sort v
    have hle : v' i ≤ v' j := hm (le_of_lt hij)
    refine lt_of_le_of_ne hle ?_
    intro heq
    have he : e i = e j := hvinj heq
    exact (ne_of_lt hij) (e.injective he)
  have hv'_pos : ∀ i, 0 < v' i := fun i => hpos (e i)
  let E : (Fin ℓ → Bool) ≃ (Fin ℓ → Bool) :=
    Equiv.arrowCongr e.symm (Equiv.refl Bool)
  have hE_sum : ∀ ε : Fin ℓ → Bool,
      (∑ i : Fin ℓ, (if E ε i then (1 : ℝ) else (-1 : ℝ)) * v' i) =
        ∑ j : Fin ℓ, (if ε j then (1 : ℝ) else (-1 : ℝ)) * v j := by
    intro ε
    rw [← Equiv.sum_comp e
      (fun j : Fin ℓ => (if ε j then (1 : ℝ) else (-1 : ℝ)) * v j)]
    apply Finset.sum_congr rfl
    intro i _
    simp [E, v']
  have hcard : (Finset.univ.filter fun ε : Fin ℓ → Bool =>
        (∑ i : Fin ℓ, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card =
      (Finset.univ.filter fun δ : Fin ℓ → Bool =>
        (∑ i : Fin ℓ, (if δ i then (1 : ℝ) else (-1 : ℝ)) * v' i) = x).card := by
    rw [FinDist.card_filter_eq_subtype, FinDist.card_filter_eq_subtype]
    apply Fintype.card_congr
    exact Equiv.subtypeEquiv E (fun ε => by rw [hE_sum ε])
  rw [hcard]
  exact stanley_bound hℓ v' hv'_strict hv'_pos x

lemma rademacher_subset_bound {ℓ : ℕ} (S : Finset (Fin ℓ)) (hS : 1 ≤ S.card)
    (v : Fin ℓ → ℝ) (hposS : ∀ i ∈ S, 0 < v i)
    (hinjS : Set.InjOn v (S : Set (Fin ℓ))) (x : ℝ) :
    ((Finset.univ.filter fun ε : Fin ℓ → Bool =>
      (∑ i : Fin ℓ, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card : ℝ) ≤
      ((2 : ℝ) ^ (ℓ - S.card)) *
        (((2 : ℝ) ^ S.card) *
          (stanleyConst / ((S.card : ℝ) ^ (3 / 2 : ℝ)))) := by
  classical
  let A := {i : Fin ℓ // i ∈ S}
  let B := {i : Fin ℓ // i ∉ S}
  letI : Fintype A := Subtype.fintype (fun i : Fin ℓ => i ∈ S)
  letI : Fintype B := Subtype.fintype (fun i : Fin ℓ => i ∉ S)
  let fS : (A → Bool) → ℝ := fun η =>
    ∑ i : A, (if η i then (1 : ℝ) else (-1 : ℝ)) * v i.1
  let fT : (B → Bool) → ℝ := fun ζ =>
    ∑ i : B, (if ζ i then (1 : ℝ) else (-1 : ℝ)) * v i.1
  have hcountS : ∀ y : ℝ,
      ((Finset.univ.filter fun η : A → Bool => fS η = y).card : ℝ) ≤
        ((2 : ℝ) ^ S.card) *
          (stanleyConst / ((S.card : ℝ) ^ (3 / 2 : ℝ))) := by
    intro y
    let eS : A ≃ Fin S.card := S.equivFin
    let w : Fin S.card → ℝ := fun r => v (eS.symm r).1
    have hwinj : Function.Injective w := by
      intro r1 r2 h
      have hval : (eS.symm r1).1 = (eS.symm r2).1 := by
        by_contra hne
        exact hne (hinjS (eS.symm r1).2 (eS.symm r2).2 h)
      have hsub : eS.symm r1 = eS.symm r2 := Subtype.ext hval
      exact eS.symm.injective hsub
    have hwpos : ∀ r, 0 < w r := fun r => hposS _ (eS.symm r).2
    let E : (A → Bool) ≃ (Fin S.card → Bool) :=
      Equiv.arrowCongr eS (Equiv.refl Bool)
    have hE_sum : ∀ η : A → Bool,
        (∑ r : Fin S.card, (if E η r then (1 : ℝ) else (-1 : ℝ)) * w r) = fS η := by
      intro η
      dsimp [fS]
      rw [← Equiv.sum_comp eS.symm
        (fun i : A => (if η i then (1 : ℝ) else (-1 : ℝ)) * v i.1)]
      apply Finset.sum_congr rfl
      intro r _
      simp [E, w]
    have hcard_eq : (Finset.univ.filter fun η : A → Bool => fS η = y).card =
        (Finset.univ.filter fun δ : Fin S.card → Bool =>
          (∑ r : Fin S.card,
            (if δ r then (1 : ℝ) else (-1 : ℝ)) * w r) = y).card := by
      rw [FinDist.card_filter_eq_subtype, FinDist.card_filter_eq_subtype]
      apply Fintype.card_congr
      exact Equiv.subtypeEquiv E (fun η => by rw [hE_sum η])
    rw [hcard_eq]
    have hposb := rademacher_positive_bound (by omega : 1 ≤ S.card) w hwinj hwpos y
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ S.card := by positivity
    calc
      ((Finset.univ.filter fun δ : Fin S.card → Bool =>
          (∑ r : Fin S.card,
            (if δ r then (1 : ℝ) else (-1 : ℝ)) * w r) = y).card : ℝ)
          = (((Finset.univ.filter fun δ : Fin S.card → Bool =>
              (∑ r : Fin S.card,
                (if δ r then (1 : ℝ) else (-1 : ℝ)) * w r) = y).card : ℝ) /
              ((2 : ℝ) ^ S.card)) * ((2 : ℝ) ^ S.card) := by
            field_simp [ne_of_gt h2pos]
      _ ≤ (stanleyConst / ((S.card : ℝ) ^ (3 / 2 : ℝ))) * ((2 : ℝ) ^ S.card) :=
            mul_le_mul_of_nonneg_right hposb (le_of_lt h2pos)
      _ = ((2 : ℝ) ^ S.card) *
            (stanleyConst / ((S.card : ℝ) ^ (3 / 2 : ℝ))) := by ring
  let e : (Fin ℓ → Bool) ≃ (A → Bool) × (B → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun i : Fin ℓ => i ∈ S) (fun _ : Fin ℓ => Bool)
  have hsum_e : ∀ ε : Fin ℓ → Bool,
      (∑ i : Fin ℓ, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) =
        fS (e ε).1 + fT (e ε).2 := by
    intro ε
    have hsplit := Fintype.sum_subtype_add_sum_subtype
      (fun i : Fin ℓ => i ∈ S)
      (fun i : Fin ℓ => (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i)
    simpa [fS, fT, e, Equiv.piEquivPiSubtypeProd] using hsplit.symm
  let esig : {p : (A → Bool) × (B → Bool) // fS p.1 + fT p.2 = x} ≃
      Sigma (fun ζ : B → Bool => {η : A → Bool // fS η = x - fT ζ}) :=
    { toFun := fun p => ⟨p.1.2, ⟨p.1.1, by have := p.2; linarith⟩⟩,
      invFun := fun q => ⟨(q.2.1, q.1), by have := q.2.2; linarith⟩,
      left_inv := by
        intro p
        rcases p with ⟨⟨a, b⟩, h⟩
        rfl
      right_inv := by
        intro q
        rcases q with ⟨b, ⟨a, h⟩⟩
        rfl }
  have hcard_global : ((Finset.univ.filter fun ε : Fin ℓ → Bool =>
        (∑ i : Fin ℓ, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card : ℝ) =
      (Fintype.card {p : (A → Bool) × (B → Bool) // fS p.1 + fT p.2 = x} : ℝ) := by
    have hnat : (Finset.univ.filter fun ε : Fin ℓ → Bool =>
          (∑ i : Fin ℓ, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card =
        Fintype.card {p : (A → Bool) × (B → Bool) // fS p.1 + fT p.2 = x} := by
      rw [FinDist.card_filter_eq_subtype]
      apply Fintype.card_congr
      exact Equiv.subtypeEquiv e (fun ε => by rw [hsum_e ε])
    exact_mod_cast hnat
  have hsigma : Fintype.card {p : (A → Bool) × (B → Bool) // fS p.1 + fT p.2 = x} =
      ∑ ζ : B → Bool, Fintype.card {η : A → Bool // fS η = x - fT ζ} := by
    rw [Fintype.card_congr esig, Fintype.card_sigma]
  have hcardB : Fintype.card B = ℓ - S.card := by
    rw [Fintype.card_subtype_compl (fun i : Fin ℓ => i ∈ S)]
    have hA : Fintype.card {i : Fin ℓ // i ∈ S} = S.card := by
      rw [Fintype.card_subtype]
      simp
    rw [hA]
    simp
  calc
    ((Finset.univ.filter fun ε : Fin ℓ → Bool =>
        (∑ i : Fin ℓ, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card : ℝ)
        = (Fintype.card {p : (A → Bool) × (B → Bool) // fS p.1 + fT p.2 = x} : ℝ) :=
          hcard_global
    _ = (∑ ζ : B → Bool, Fintype.card {η : A → Bool // fS η = x - fT ζ} : ℝ) := by
          rw [hsigma]
          push_cast
          rfl
    _ = ∑ ζ : B → Bool,
          ((Finset.univ.filter fun η : A → Bool => fS η = x - fT ζ).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro ζ _
          rw [FinDist.card_filter_eq_subtype]
    _ ≤ ∑ _ζ : B → Bool,
          (((2 : ℝ) ^ S.card) *
            (stanleyConst / ((S.card : ℝ) ^ (3 / 2 : ℝ)))) := by
          apply Finset.sum_le_sum
          intro ζ _
          exact hcountS (x - fT ζ)
    _ = (Fintype.card (B → Bool) : ℝ) *
          (((2 : ℝ) ^ S.card) *
            (stanleyConst / ((S.card : ℝ) ^ (3 / 2 : ℝ)))) := by
          simp
    _ = ((2 : ℝ) ^ (ℓ - S.card)) *
          (((2 : ℝ) ^ S.card) *
            (stanleyConst / ((S.card : ℝ) ^ (3 / 2 : ℝ)))) := by
          congr 1
          rw [Fintype.card_fun, Fintype.card_bool, hcardB]
          simp

lemma div_pow_three_halves_bound {ℓ P : ℕ} (hP1 : 1 ≤ P) (hPle : P ≤ ℓ)
    (hPge : ℓ ≤ 2 * P) (C : ℝ) (hC : 0 ≤ C) :
    C / (P : ℝ) ^ (3 / 2 : ℝ) ≤ 4 * C / (ℓ : ℝ) ^ (3 / 2 : ℝ) := by
  have hPposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hℓposR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hPpow : 0 < (P : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hPposR _
  have hℓpow : 0 < (ℓ : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hℓposR _
  have hle_real : (ℓ : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hPge
  have hpow_le : (ℓ : ℝ) ^ (3 / 2 : ℝ) ≤ 4 * (P : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : (ℓ : ℝ) ^ (3 / 2 : ℝ) ≤ (2 * (P : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hℓposR) hle_real (by norm_num)
    have hmul : (2 * (P : ℝ)) ^ (3 / 2 : ℝ) =
        (2 : ℝ) ^ (3 / 2 : ℝ) * (P : ℝ) ^ (3 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) (le_of_lt hPposR)
    have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
      have h := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (3 / 2 : ℝ) ≤ 2)
      have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      linarith
    rw [hmul] at h1
    nlinarith [h1, h2pow, hPpow]
  rw [div_le_div_iff₀ hPpow hℓpow]
  nlinarith [mul_le_mul_of_nonneg_left hpow_le hC]

lemma rademacher_bound_from_subset {ℓ : ℕ} (_hℓ : 1 ≤ ℓ) (S : Finset (Fin ℓ))
    (hS : 1 ≤ S.card) (hSge : ℓ ≤ 2 * S.card) (v : Fin ℓ → ℝ)
    (hposS : ∀ i ∈ S, 0 < v i) (hinjS : Set.InjOn v (S : Set (Fin ℓ))) (x : ℝ) :
    ((Finset.univ.filter fun ε : Fin ℓ → Bool =>
      (∑ i : Fin ℓ, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card : ℝ) /
      ((2 : ℝ) ^ ℓ) ≤ 4 * stanleyConst / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
  classical
  have hSle : S.card ≤ ℓ := by
    have := Finset.card_le_card (Finset.subset_univ S)
    simpa using this
  have hb := rademacher_subset_bound S hS v hposS hinjS x
  have hpow : (2 : ℝ) ^ (ℓ - S.card) * (2 : ℝ) ^ S.card = (2 : ℝ) ^ ℓ := by
    rw [← pow_add]
    congr 1
    omega
  have hb' : ((Finset.univ.filter fun ε : Fin ℓ → Bool =>
        (∑ i : Fin ℓ, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card : ℝ) ≤
      (2 : ℝ) ^ ℓ * (stanleyConst / ((S.card : ℝ) ^ (3 / 2 : ℝ))) := by
    calc
      ((Finset.univ.filter fun ε : Fin ℓ → Bool =>
          (∑ i : Fin ℓ, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card : ℝ)
          ≤ ((2 : ℝ) ^ (ℓ - S.card)) *
              (((2 : ℝ) ^ S.card) *
                (stanleyConst / ((S.card : ℝ) ^ (3 / 2 : ℝ)))) := hb
      _ = ((2 : ℝ) ^ (ℓ - S.card) * (2 : ℝ) ^ S.card) *
            (stanleyConst / ((S.card : ℝ) ^ (3 / 2 : ℝ))) := by ring
      _ = (2 : ℝ) ^ ℓ * (stanleyConst / ((S.card : ℝ) ^ (3 / 2 : ℝ))) := by rw [hpow]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hdiv : ((Finset.univ.filter fun ε : Fin ℓ → Bool =>
        (∑ i : Fin ℓ, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card : ℝ) /
        ((2 : ℝ) ^ ℓ) ≤ stanleyConst / ((S.card : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [div_le_iff₀ h2pos]
    calc
      ((Finset.univ.filter fun ε : Fin ℓ → Bool =>
          (∑ i : Fin ℓ, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card : ℝ)
          ≤ (2 : ℝ) ^ ℓ * (stanleyConst / ((S.card : ℝ) ^ (3 / 2 : ℝ))) := hb'
      _ = (stanleyConst / ((S.card : ℝ) ^ (3 / 2 : ℝ))) * (2 : ℝ) ^ ℓ := by ring
  refine le_trans hdiv ?_
  exact div_pow_three_halves_bound hS hSle hSge stanleyConst (le_of_lt stanleyConst_pos)

lemma rademacher_distinct_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (v : Fin ℓ → ℝ)
    (hvinj : Function.Injective v) (hv0 : ∀ i, v i ≠ 0) (x : ℝ) :
    ((Finset.univ.filter fun ε : Fin ℓ → Bool =>
      (∑ i : Fin ℓ, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card : ℝ) /
      ((2 : ℝ) ^ ℓ) ≤ 4 * stanleyConst / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
  classical
  let P : Finset (Fin ℓ) := Finset.univ.filter fun i => 0 < v i
  let N : Finset (Fin ℓ) := Finset.univ.filter fun i => v i < 0
  have hPNunion : P ∪ N = Finset.univ := by
    ext i
    simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      rcases lt_or_gt_of_ne (hv0 i) with hneg | hpos
      · exact Or.inr hneg
      · exact Or.inl hpos
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    simp [P, N] at ha hb
    linarith
  have hcard : P.card + N.card = ℓ := by
    rw [← Finset.card_union_of_disjoint hdisj, hPNunion]
    simp
  by_cases hle : N.card ≤ P.card
  · have hPpos : 1 ≤ P.card := by omega
    have hPge : ℓ ≤ 2 * P.card := by omega
    have hposP : ∀ i ∈ P, 0 < v i := fun i hi => (Finset.mem_filter.mp hi).2
    have hinjP : Set.InjOn v (P : Set (Fin ℓ)) := fun a _ b _ h => hvinj h
    exact rademacher_bound_from_subset hℓ P hPpos hPge v hposP hinjP x
  · have hNgt : P.card < N.card := Nat.lt_of_not_ge hle
    have hNpos : 1 ≤ N.card := by omega
    have hNge : ℓ ≤ 2 * N.card := by omega
    have hposN : ∀ i ∈ N, 0 < (fun i => -v i) i := by
      intro i hi
      have hneg : v i < 0 := (Finset.mem_filter.mp hi).2
      linarith
    have hinjN : Set.InjOn (fun i => -v i) (N : Set (Fin ℓ)) := by
      intro a _ b _ h
      exact hvinj (neg_inj.mp h)
    have hnegcount : (Finset.univ.filter fun ε : Fin ℓ → Bool =>
          (∑ i : Fin ℓ, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) = x).card =
        (Finset.univ.filter fun ε : Fin ℓ → Bool =>
          (∑ i : Fin ℓ, (if ε i then (1 : ℝ) else (-1 : ℝ)) * (-v i)) = -x).card := by
      congr 1
      ext ε
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsum : (∑ i : Fin ℓ,
          (if ε i then (1 : ℝ) else (-1 : ℝ)) * (-v i)) =
          -(∑ i : Fin ℓ, (if ε i then (1 : ℝ) else (-1 : ℝ)) * v i) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsum]
      constructor
      · intro h; rw [h]
      · intro h; exact neg_inj.mp h
    rw [hnegcount]
    exact rademacher_bound_from_subset hℓ N hNpos hNge (fun i => -v i)
      hposN hinjN (-x)

noncomputable def rademacherDistOn {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) : FinDist :=
  uniformMapDist
    (α := (α → Bool))
    (by
      have h : Fintype.card (α → Bool) = 2 ^ Fintype.card α := by
        rw [Fintype.card_fun, Fintype.card_bool]
      rw [h]
      positivity)
    (fun ξ : α → Bool =>
      ∑ a : α, (if ξ a then (1 : ℝ) else (-1 : ℝ)) * w a)

lemma rademacherDistOn_prob {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (x : ℝ) :
    (rademacherDistOn w).prob x =
      ((Finset.univ.filter fun ξ : α → Bool =>
        (∑ a : α, (if ξ a then (1 : ℝ) else (-1 : ℝ)) * w a) = x).card : ℝ) /
        ((2 : ℝ) ^ (Fintype.card α)) := by
  classical
  unfold rademacherDistOn uniformMapDist
  change (((Finset.univ.filter fun ξ : α → Bool =>
      (∑ a : α, (if ξ a then (1 : ℝ) else (-1 : ℝ)) * w a) = x).card : ℝ) /
      (Fintype.card (α → Bool) : ℝ)) = _
  have hcard : ((Fintype.card (α → Bool) : ℕ) : ℝ) =
      (2 : ℝ) ^ (Fintype.card α) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    norm_num
  rw [hcard]

lemma rademacher_bound_card {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 1 ≤ Fintype.card α) (w : α → ℝ) (hinj : Function.Injective w)
    (hw0 : ∀ a, w a ≠ 0) (x : ℝ) :
    ((Finset.univ.filter fun ξ : α → Bool =>
      (∑ a : α, (if ξ a then (1 : ℝ) else (-1 : ℝ)) * w a) = x).card : ℝ) /
      ((2 : ℝ) ^ (Fintype.card α)) ≤
        4 * stanleyConst / ((Fintype.card α : ℝ) ^ (3 / 2 : ℝ)) := by
  classical
  let t := Fintype.card α
  let e : α ≃ Fin t := Fintype.equivFin α
  let w' : Fin t → ℝ := fun r => w (e.symm r)
  have hw'inj : Function.Injective w' := by
    intro r1 r2 h
    exact e.symm.injective (hinj h)
  have hw'0 : ∀ r, w' r ≠ 0 := fun r => hw0 (e.symm r)
  let E : (α → Bool) ≃ (Fin t → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  have hE_sum : ∀ ξ : α → Bool,
      (∑ r : Fin t, (if E ξ r then (1 : ℝ) else (-1 : ℝ)) * w' r) =
        ∑ a : α, (if ξ a then (1 : ℝ) else (-1 : ℝ)) * w a := by
    intro ξ
    rw [← Equiv.sum_comp e.symm
      (fun a : α => (if ξ a then (1 : ℝ) else (-1 : ℝ)) * w a)]
    apply Finset.sum_congr rfl
    intro r _
    simp [E, w']
  have hcard : (Finset.univ.filter fun ξ : α → Bool =>
        (∑ a : α, (if ξ a then (1 : ℝ) else (-1 : ℝ)) * w a) = x).card =
      (Finset.univ.filter fun δ : Fin t → Bool =>
        (∑ r : Fin t, (if δ r then (1 : ℝ) else (-1 : ℝ)) * w' r) = x).card := by
    rw [FinDist.card_filter_eq_subtype, FinDist.card_filter_eq_subtype]
    apply Fintype.card_congr
    exact Equiv.subtypeEquiv E (fun ξ => by rw [hE_sum ξ])
  rw [hcard]
  exact rademacher_distinct_bound hα w' hw'inj hw'0 x

lemma rademacherDistOn_Q_le_bound {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 1 ≤ Fintype.card α) (w : α → ℝ) (hinj : Function.Injective w)
    (hw0 : ∀ a, w a ≠ 0) :
    (rademacherDistOn w).Q ≤
      4 * stanleyConst / ((Fintype.card α : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨x, hx⟩ := (rademacherDistOn w).exists_atom_eq_Q
  rw [← hx, rademacherDistOn_prob]
  exact rademacher_bound_card hα w hinj hw0 x

lemma rademacherDistOn_Q_le_half {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (w : α → ℝ) (hw0 : ∀ a, w a ≠ 0) :
    (rademacherDistOn w).Q ≤ 1 / 2 := by
  classical
  obtain ⟨a0⟩ := (inferInstance : Nonempty α)
  let term : (α → Bool) → α → ℝ := fun ξ a =>
    (if ξ a then (1 : ℝ) else (-1 : ℝ)) * w a
  let F : (α → Bool) → ℝ := fun ξ => ∑ a : α, term ξ a
  let flip : (α → Bool) → (α → Bool) := fun ξ =>
    Function.update ξ a0 (!ξ a0)
  have hflip_invol : ∀ ξ, flip (flip ξ) = ξ := by
    intro ξ
    funext i
    by_cases hi : i = a0
    · subst hi
      simp [flip]
    · simp [flip, Function.update_of_ne hi]
  have hflip_inj : Function.Injective flip := by
    intro ξ η h
    rw [← hflip_invol ξ, ← hflip_invol η, h]
  have hflip_ne : ∀ ξ, F (flip ξ) ≠ F ξ := by
    intro ξ
    have hdiff : F (flip ξ) - F ξ = term (flip ξ) a0 - term ξ a0 := by
      dsimp [F]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_eq_single a0
      · intro i _ hi
        have hupd : flip ξ i = ξ i := by
          simp [flip, Function.update_of_ne hi]
        simp [term, hupd]
      · intro hnot
        exact (hnot (Finset.mem_univ a0)).elim
    by_cases hb : ξ a0 = true
    · have hflipb : flip ξ a0 = false := by simp [flip, hb]
      have hval : term (flip ξ) a0 - term ξ a0 = -2 * w a0 := by
        simp [term, hb, hflipb]
        ring
      have hne : term (flip ξ) a0 - term ξ a0 ≠ 0 := by
        rw [hval]
        exact mul_ne_zero (by norm_num) (hw0 a0)
      intro heq
      apply hne
      rw [← hdiff, heq, sub_self]
    · have hbf : ξ a0 = false := by
        cases h : ξ a0 <;> simp_all
      have hflipb : flip ξ a0 = true := by simp [flip, hbf]
      have hval : term (flip ξ) a0 - term ξ a0 = 2 * w a0 := by
        simp [term, hbf, hflipb]
        ring
      have hne : term (flip ξ) a0 - term ξ a0 ≠ 0 := by
        rw [hval]
        exact mul_ne_zero (by norm_num) (hw0 a0)
      intro heq
      apply hne
      rw [← hdiff, heq, sub_self]
  obtain ⟨x, hx⟩ := (rademacherDistOn w).exists_atom_eq_Q
  rw [← hx, rademacherDistOn_prob]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α)]
  let S : Finset (α → Bool) :=
    Finset.univ.filter fun ξ => F ξ = x
  have hS : ((Finset.univ.filter fun ξ : α → Bool => F ξ = x).card : ℝ) = (S.card : ℝ) := rfl
  rw [hS]
  have hdisj : Disjoint S (S.image flip) := by
    rw [Finset.disjoint_left]
    intro ξ hξ hξimg
    rcases Finset.mem_image.mp hξimg with ⟨η, hηS, rfl⟩
    have hξF : F (flip η) = x := (Finset.mem_filter.mp hξ).2
    have hηF : F η = x := (Finset.mem_filter.mp hηS).2
    exact hflip_ne η (hξF.trans hηF.symm)
  have himgcard : (S.image flip).card = S.card := by
    apply Finset.card_image_of_injOn
    intro ξ _ η _ h
    exact hflip_inj h
  have hunion : (S ∪ S.image flip).card = S.card + S.card := by
    rw [Finset.card_union_of_disjoint hdisj, himgcard]
  have hle : (S ∪ S.image flip).card ≤ Fintype.card (α → Bool) := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have h2 : 2 * S.card ≤ Fintype.card (α → Bool) := by omega
  have hcard_fun : ((Fintype.card (α → Bool) : ℕ) : ℝ) =
      (2 : ℝ) ^ Fintype.card α := by
    rw [Fintype.card_fun, Fintype.card_bool]
    norm_num
  have h2real : 2 * (S.card : ℝ) ≤ (2 : ℝ) ^ Fintype.card α := by
    have hcast : ((2 * S.card : ℕ) : ℝ) ≤ (Fintype.card (α → Bool) : ℝ) := by
      exact_mod_cast h2
    rw [hcard_fun] at hcast
    push_cast at hcast
    exact hcast
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α := by positivity
  nlinarith

noncomputable def layerIdxOf {k : ℕ} (_hk : 1 ≤ k) (c : Fin k → ℝ) :
    Fin k → Fin (maxMult c) :=
  fun j => ⟨layerOf c j - 1, by
    have hpos := layerOf_pos c j
    have hle := layerOf_le_maxMult c j
    omega⟩

lemma layerIdxOf_spec {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ) (j : Fin k) :
    layerOf c j = (layerIdxOf hk c j).val + 1 := by
  unfold layerIdxOf
  have hpos := layerOf_pos c j
  have hle := layerOf_le_maxMult c j
  change layerOf c j = (layerOf c j - 1) + 1
  omega

lemma layerIdxOf_eq_iff {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (r : Fin (maxMult c)) (j : Fin k) :
    layerIdxOf hk c j = r ↔ layerOf c j = r.val + 1 := by
  constructor
  · intro h
    have hs := layerIdxOf_spec hk c j
    rw [h] at hs
    exact hs
  · intro h
    apply Fin.ext
    have hs := layerIdxOf_spec hk c j
    omega

lemma layerSubtype_exists {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (r : Fin (maxMult c)) :
    ∃ j : Fin k, layerIdxOf hk c j = r := by
  classical
  obtain ⟨v, hvcard⟩ := exists_fiber_card_eq_maxMult hk c
  have hvcard' : multOf c v = maxMult c := hvcard
  let r0 : Fin (multOf c v) := ⟨r.val, by rw [hvcard']; exact r.isLt⟩
  refine ⟨fiberEmb c v r0, ?_⟩
  rw [layerIdxOf_eq_iff hk c r]
  have h := layerOf_fiberEmb c v r0
  simpa [r0] using h

lemma layerFintype_card {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (r : Fin (maxMult c)) :
    Fintype.card {j : Fin k // layerIdxOf hk c j = r} = layerSize c (r.val + 1) := by
  classical
  rw [← FinDist.card_filter_eq_subtype
    (p := fun j : Fin k => layerIdxOf hk c j = r)]
  have hfilter : (Finset.univ.filter fun j : Fin k => layerIdxOf hk c j = r) =
      layerFinset c (maxMult c) r := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, layerFinset]
    exact layerIdxOf_eq_iff hk c r j
  rw [hfilter, layerFinset_card_eq_layerSize]

lemma layerSubtype_card_pos {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (r : Fin (maxMult c)) :
    1 ≤ Fintype.card {j : Fin k // layerIdxOf hk c j = r} := by
  obtain ⟨j, hj⟩ := layerSubtype_exists hk c r
  have hpos : 0 < Fintype.card {j : Fin k // layerIdxOf hk c j = r} :=
    Fintype.card_pos_iff.mpr ⟨⟨j, hj⟩⟩
  omega

lemma layerSize_pos {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (r : Fin (maxMult c)) : 1 ≤ layerSize c (r.val + 1) := by
  rw [← layerFintype_card hk c r]
  exact layerSubtype_card_pos hk c r

lemma layerSize_eq_zero_of_gt_maxMult {k : ℕ} (c : Fin k → ℝ) {r : ℕ}
    (hr : maxMult c < r) : layerSize c r = 0 := by
  rw [layerSize_eq_distinct_filter c (by omega)]
  have hempty : ((Finset.univ.image c).filter fun v => r ≤ multOf c v) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v _
    have hle : multOf c v ≤ maxMult c := fiber_card_le_maxMult c v
    omega
  simp [hempty]

noncomputable def layerDist {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (r : Fin (maxMult c)) : FinDist :=
  rademacherDistOn (fun a : {j : Fin k // layerIdxOf hk c j = r} => c a.1)

lemma layerDist_Q_le_half {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (hc : ∀ j, c j ≠ 0) (r : Fin (maxMult c)) :
    (layerDist hk c r).Q ≤ 1 / 2 := by
  classical
  haveI : Nonempty {j : Fin k // layerIdxOf hk c j = r} := by
    obtain ⟨j, hj⟩ := layerSubtype_exists hk c r
    exact ⟨⟨j, hj⟩⟩
  exact rademacherDistOn_Q_le_half _ (fun a => hc a.1)

lemma layerDist_Q_le_bound {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (hc : ∀ j, c j ≠ 0) (r : Fin (maxMult c)) :
    (layerDist hk c r).Q ≤
      4 * stanleyConst / ((layerSize c (r.val + 1) : ℝ) ^ (3 / 2 : ℝ)) := by
  classical
  have hLpos := layerSubtype_card_pos hk c r
  have hinj : Function.Injective
      (fun a : {j : Fin k // layerIdxOf hk c j = r} => c a.1) := by
    intro a b h
    apply Subtype.ext
    by_contra hne
    have hla : layerOf c a.1 = r.val + 1 := by
      have hs := layerIdxOf_spec hk c a.1
      rw [a.2] at hs
      exact hs
    have hlb : layerOf c b.1 = r.val + 1 := by
      have hs := layerIdxOf_spec hk c b.1
      rw [b.2] at hs
      exact hs
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := layerOf_lt_of_val_eq_lt c h hlt
      omega
    · have := layerOf_lt_of_val_eq_lt c h.symm hgt
      omega
  have hbound := rademacherDistOn_Q_le_bound hLpos
    (fun a : {j : Fin k // layerIdxOf hk c j = r} => c a.1)
    hinj (fun a => hc a.1)
  have hcard := layerFintype_card hk c r
  simpa [layerDist, hcard] using hbound

lemma layer_sumDist_prob_eq {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ) (x : ℝ) :
    (FinDist.sumDist (layerDist hk c)).prob x =
      (rademacherDistOn (fun j : Fin k => c j)).prob x := by
  classical
  let m := maxMult c
  let L : Fin m → Type := fun r => {j : Fin k // layerIdxOf hk c j = r}
  let w : ∀ r, L r → ℝ := fun r a => c a.1
  let f : ∀ r, (L r → Bool) → ℝ := fun r ξ =>
    ∑ a : L r, (if ξ a then (1 : ℝ) else (-1 : ℝ)) * w r a
  have hcard : ∀ r : Fin m, 0 < Fintype.card (L r → Bool) := by
    intro r
    have h : Fintype.card (L r → Bool) = 2 ^ Fintype.card (L r) := by
      rw [Fintype.card_fun, Fintype.card_bool]
    rw [h]
    positivity
  have hYe : layerDist hk c =
      fun r : Fin m => uniformMapDist (hcard r) (f r) := by
    funext r
    unfold layerDist rademacherDistOn
    rfl
  let G : Finset (Fin k → Bool) :=
    Finset.univ.filter fun ε : Fin k → Bool =>
      (∑ j : Fin k, (if ε j then (1 : ℝ) else (-1 : ℝ)) * c j) = x
  let P : Finset ((r : Fin m) → L r → Bool) :=
    Finset.univ.filter fun b : (r : Fin m) → L r → Bool =>
      (∑ r : Fin m, f r (b r)) = x
  let eSigma : Sigma L ≃ Fin k := Equiv.sigmaFiberEquiv (layerIdxOf hk c)
  let e1 : (Fin k → Bool) ≃ (Sigma L → Bool) :=
    Equiv.arrowCongr eSigma.symm (Equiv.refl Bool)
  let e2 : (Sigma L → Bool) ≃ ((r : Fin m) → L r → Bool) :=
    Equiv.piCurry (fun (r : Fin m) (a : L r) => Bool)
  let e : (Fin k → Bool) ≃ ((r : Fin m) → L r → Bool) := e1.trans e2
  have hEval : ∀ (ε : Fin k → Bool) (r : Fin m) (a : L r),
      (e ε r) a = ε (eSigma ⟨r, a⟩) := by
    intro ε r a
    simp [e, e1, e2, Equiv.arrowCongr, Equiv.piCurry, Sigma.curry]
  have hval : ∀ ε : Fin k → Bool,
      (∑ j : Fin k, (if ε j then (1 : ℝ) else (-1 : ℝ)) * c j) =
        ∑ r : Fin m, f r (e ε r) := by
    intro ε
    have hstep : (∑ r : Fin m, f r (e ε r)) =
        ∑ r : Fin m, ∑ a : L r,
          (if ε (eSigma ⟨r, a⟩) then (1 : ℝ) else (-1 : ℝ)) * c (eSigma ⟨r, a⟩) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro a _
      rw [hEval ε r a]
      rw [Equiv.sigmaFiberEquiv_apply (layerIdxOf hk c) ⟨r, a⟩]
    rw [hstep]
    rw [← Fintype.sum_sigma
      (fun z : Sigma L =>
        (if ε (eSigma z) then (1 : ℝ) else (-1 : ℝ)) * c (eSigma z))]
    exact (Equiv.sum_comp eSigma
      (fun j : Fin k => (if ε j then (1 : ℝ) else (-1 : ℝ)) * c j)).symm
  have hcardGP : G.card = P.card := by
    rw [FinDist.card_filter_eq_subtype, FinDist.card_filter_eq_subtype]
    apply Fintype.card_congr
    exact Equiv.subtypeEquiv e (fun ε => by rw [hval ε])
  have hsumcard : ∑ r : Fin m, Fintype.card (L r) = k := by
    have h := Fintype.card_congr eSigma.symm
    rw [Fintype.card_fin, Fintype.card_sigma] at h
    exact h.symm
  have hden : (∏ r : Fin m, (Fintype.card (L r → Bool) : ℝ)) =
      (2 : ℝ) ^ k := by
    have hterm : ∀ r : Fin m,
        (Fintype.card (L r → Bool) : ℝ) = (2 : ℝ) ^ (Fintype.card (L r)) := by
      intro r
      have hnat : Fintype.card (L r → Bool) = 2 ^ Fintype.card (L r) := by
        rw [Fintype.card_fun, Fintype.card_bool]
      rw [hnat, Nat.cast_pow, Nat.cast_ofNat]
    calc
      (∏ r : Fin m, (Fintype.card (L r → Bool) : ℝ))
          = ∏ r : Fin m, (2 : ℝ) ^ (Fintype.card (L r)) := by
            apply Finset.prod_congr rfl
            intro r _
            exact hterm r
      _ = (2 : ℝ) ^ (∑ r : Fin m, Fintype.card (L r)) := by
            rw [Finset.prod_pow_eq_pow_sum]
      _ = (2 : ℝ) ^ k := by rw [hsumcard]
  have hsum := FinDist.sumDist_uniformMapDist_prob (m := m)
    (α := fun r : Fin m => L r → Bool) hcard f x
  rw [← hYe] at hsum
  rw [hsum, rademacherDistOn_prob]
  have hRden : (Fintype.card (Fin k) : ℝ) = (k : ℝ) := by simp
  have hpowden : (2 : ℝ) ^ (Fintype.card (Fin k)) = (2 : ℝ) ^ k := by
    rw [Fintype.card_fin]
  rw [hpowden, hden, hcardGP]

theorem theorem_target1_multiset_erdos_moser :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ), 1 ≤ k →
        ∀ (c : Fin k → ℝ), (∀ j, c j ≠ 0) →
          ∀ (x : ℝ),
            ((Finset.univ.filter fun ε : Fin k → Bool =>
              (∑ j : Fin k, (if ε j then (1 : ℝ) else (-1 : ℝ)) * c j) = x).card : ℝ) /
              ((2 : ℝ) ^ k) ≤ C / Real.sqrt (activeM c) := by
  let C0 : ℝ := 2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2))
  let K : ℝ := 4 * stanleyConst
  let C : ℝ := C0 * K
  have hKpos : 0 < K := by
    dsimp [K]
    linarith [stanleyConst_pos]
  have hC0pos : 0 < C0 := by
    dsimp [C0]
    positivity
  have hCpos : 0 < C := mul_pos hC0pos hKpos
  refine ⟨C, hCpos, ?_⟩
  intro k hk c hc x
  classical
  let m := maxMult c
  have hm : 1 ≤ m := maxMult_pos hk c
  let Y : Fin m → FinDist := layerDist hk c
  have hQYhalf : ∀ r : Fin m, (Y r).Q ≤ 1 / 2 := fun r =>
    layerDist_Q_le_half hk c hc r
  have hRenyi := theorem_target1_discrete_renyi_epi hm Y hQYhalf
  let S_inv : ℝ := ∑ r : Fin m, ((Y r).Q) ^ (-2 : ℤ)
  have hSinv_eq : S_inv = ∑ r : Fin m, ((Y r).Q) ^ (-2 : ℤ) := rfl
  have hRenyi' : (FinDist.sumDist Y).Q ≤ C0 / Real.sqrt S_inv := by
    simpa [C0, S_inv] using hRenyi
  have hterm_lower : ∀ r : Fin m,
      (((layerSize c (r.val + 1) : ℕ) : ℝ) ^ 3) / K ^ 2 ≤
        ((Y r).Q) ^ (-2 : ℤ) := by
    intro r
    have hℓposN : 0 < layerSize c (r.val + 1) :=
      lt_of_lt_of_le (by norm_num : 0 < 1) (layerSize_pos hk c r)
    have hℓpos : (0 : ℝ) < (layerSize c (r.val + 1) : ℕ) := by
      exact_mod_cast hℓposN
    have hQp : 0 < (Y r).Q := (Y r).Q_pos
    have hQle : (Y r).Q ≤
        K / ((layerSize c (r.val + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
      simpa [K, Y] using layerDist_Q_le_bound hk c hc r
    have hℓpow_sq : (((layerSize c (r.val + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ^ 2 =
        ((layerSize c (r.val + 1) : ℕ) : ℝ) ^ 3 := by
      have hmul := Real.rpow_mul (le_of_lt hℓpos) (3 / 2 : ℝ) (2 : ℝ)
      have h3 : (3 / 2 : ℝ) * 2 = 3 := by norm_num
      rw [h3] at hmul
      simpa using hmul.symm
    have hsq_le : ((Y r).Q) ^ 2 ≤
        (K / ((layerSize c (r.val + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      have h := Real.rpow_le_rpow (le_of_lt hQp) hQle (by norm_num : (0 : ℝ) ≤ 2)
      simpa [Real.rpow_natCast] using h
    have hQ2 : ((Y r).Q) ^ 2 ≤
        K ^ 2 / ((layerSize c (r.val + 1) : ℕ) : ℝ) ^ 3 := by
      rw [div_pow, hℓpow_sq] at hsq_le
      exact hsq_le
    have hmul : ((Y r).Q) ^ 2 * ((layerSize c (r.val + 1) : ℕ) : ℝ) ^ 3 ≤ K ^ 2 := by
      have hℓ3pos : (0 : ℝ) < ((layerSize c (r.val + 1) : ℕ) : ℝ) ^ 3 := by positivity
      rw [le_div_iff₀ hℓ3pos] at hQ2
      exact hQ2
    rw [FinDist.zpow_neg_two_eq (ne_of_gt hQp)]
    rw [div_le_div_iff₀ (pow_pos hKpos 2) (pow_pos hQp 2)]
    have hmul' : (((layerSize c (r.val + 1) : ℕ) : ℝ) ^ 3) * ((Y r).Q) ^ 2 ≤ K ^ 2 := by
      nlinarith
    simpa using hmul'
  have hS_lower : (∑ r : Fin m, (((layerSize c (r.val + 1) : ℕ) : ℝ) ^ 3)) / K ^ 2 ≤
      S_inv := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro r _
    exact hterm_lower r
  have hActive_le_sum : activeM c ≤
      ∑ r : Fin m, (((layerSize c (r.val + 1) : ℕ) : ℝ) ^ 3) := by
    have hle_k : m ≤ k := maxMult_le c
    have hfin_eq : (∑ r : Fin m, (((layerSize c (r.val + 1) : ℕ) : ℝ) ^ 3)) =
        ∑ r ∈ Finset.range m, (((layerSize c (r + 1) : ℕ) : ℝ) ^ 3) := by
      rw [Fin.sum_univ_eq_sum_range (fun r => (((layerSize c (r + 1) : ℕ) : ℝ) ^ 3)) m]
    have hrange_eq : (∑ r ∈ Finset.range k,
          (((layerSize c (r + 1) : ℕ) : ℝ) ^ 3)) =
        ∑ r ∈ Finset.range m, (((layerSize c (r + 1) : ℕ) : ℝ) ^ 3) := by
      symm
      apply Finset.sum_subset
      · intro r hr
        rw [Finset.mem_range] at hr ⊢
        omega
      · intro r hrk hrm
        have hge : m ≤ r := by
          by_contra hnot
          have hlt : r < m := Nat.lt_of_not_ge hnot
          exact hrm (Finset.mem_range.mpr hlt)
        have hzero : layerSize c (r + 1) = 0 :=
          layerSize_eq_zero_of_gt_maxMult c (by omega)
        simp [hzero]
    rw [hfin_eq, ← hrange_eq]
    exact activeM_le_sum_layer_cubes c
  have hS_lower_active : activeM c / K ^ 2 ≤ S_inv := by
    have hK2nonneg : 0 ≤ K ^ 2 := by positivity
    refine le_trans ?_ hS_lower
    exact div_le_div_of_nonneg_right hActive_le_sum hK2nonneg
  have hApos : 0 < activeM c := activeM_pos c hk
  have hsqrt_le : Real.sqrt (activeM c / K ^ 2) ≤ Real.sqrt S_inv :=
    Real.sqrt_le_sqrt hS_lower_active
  have hsqrt_div : Real.sqrt (activeM c / K ^ 2) =
      Real.sqrt (activeM c) / K := by
    rw [Real.sqrt_div (le_of_lt hApos) (K ^ 2)]
    congr 1
    rw [show K ^ 2 = K * K from sq K]
    rw [Real.sqrt_mul (le_of_lt hKpos)]
    exact Real.mul_self_sqrt (le_of_lt hKpos)
  have hsqrt_pos : 0 < Real.sqrt S_inv := lt_of_lt_of_le
    (by rw [hsqrt_div]; exact div_pos (Real.sqrt_pos.mpr hApos) hKpos) hsqrt_le
  have hsqrtA_pos : 0 < Real.sqrt (activeM c) := Real.sqrt_pos.mpr hApos
  have hrec_pos : 0 < 1 / Real.sqrt S_inv := by positivity
  have hinv_le : 1 / Real.sqrt S_inv ≤ K / Real.sqrt (activeM c) := by
    have h1 : Real.sqrt (activeM c) / K ≤ Real.sqrt S_inv := by
      rw [← hsqrt_div]
      exact hsqrt_le
    rw [div_le_div_iff₀ hsqrt_pos hsqrtA_pos]
    -- 1 * sqrt(activeM) ≤ K * sqrt(S_inv)
    have := (div_le_iff₀ hKpos).mp h1
    linarith
  have hboundQ : (FinDist.sumDist Y).Q ≤ C / Real.sqrt (activeM c) := by
    calc
      (FinDist.sumDist Y).Q ≤ C0 / Real.sqrt S_inv := hRenyi'
      _ = C0 * (1 / Real.sqrt S_inv) := by ring
      _ ≤ C0 * (K / Real.sqrt (activeM c)) := by
            apply mul_le_mul_of_nonneg_left hinv_le (le_of_lt hC0pos)
      _ = C / Real.sqrt (activeM c) := by dsimp [C]; ring
  have hprob_target : ((Finset.univ.filter fun ε : Fin k → Bool =>
        (∑ j : Fin k, (if ε j then (1 : ℝ) else (-1 : ℝ)) * c j) = x).card : ℝ) /
        ((2 : ℝ) ^ k) =
      (rademacherDistOn (fun j : Fin k => c j)).prob x := by
    rw [rademacherDistOn_prob]
    simp [Fintype.card_fin]
  have hQeq : (FinDist.sumDist Y).Q = (rademacherDistOn (fun j : Fin k => c j)).Q := by
    apply le_antisymm
    · obtain ⟨y, hy⟩ := (FinDist.sumDist Y).exists_atom_eq_Q
      rw [← hy, layer_sumDist_prob_eq hk c y]
      exact (rademacherDistOn (fun j : Fin k => c j)).prob_le_Q y
    · obtain ⟨y, hy⟩ := (rademacherDistOn (fun j : Fin k => c j)).exists_atom_eq_Q
      rw [← hy, ← layer_sumDist_prob_eq hk c y]
      exact (FinDist.sumDist Y).prob_le_Q y
  rw [hprob_target]
  refine le_trans ?_ hboundQ
  rw [hQeq]
  exact (rademacherDistOn (fun j : Fin k => c j)).prob_le_Q x

/-! ## I.i.d. uniform distributions on `n`-point sets and layer decomposition -/

noncomputable def iidFinDistOn {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (w : α → ℝ) : FinDist :=
  uniformMapDist
    (α := (α → Fin n))
    (by
      have h : Fintype.card (α → Fin n) = n ^ Fintype.card α := by
        rw [Fintype.card_fun, Fintype.card_fin]
      rw [h]
      positivity)
    (fun f : α → Fin n => ∑ j : α, w j * a (f j))

lemma iidFinDistOn_prob {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (w : α → ℝ) (x : ℝ) :
    (iidFinDistOn hn a w).prob x =
      ((Finset.univ.filter fun f : α → Fin n =>
        (∑ j : α, w j * a (f j)) = x).card : ℝ) /
        ((n : ℝ) ^ (Fintype.card α)) := by
  classical
  unfold iidFinDistOn uniformMapDist
  change (((Finset.univ.filter fun f : α → Fin n =>
      (∑ j : α, w j * a (f j)) = x).card : ℝ) /
      (Fintype.card (α → Fin n) : ℝ)) = _
  have hcard : ((Fintype.card (α → Fin n) : ℕ) : ℝ) =
      (n : ℝ) ^ (Fintype.card α) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    norm_num
  rw [hcard]

lemma iidFinDistOn_Q_le_half {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : Function.Injective a)
    (w : α → ℝ) (hw0 : ∀ j, w j ≠ 0) :
    (iidFinDistOn (by omega : 0 < n) a w).Q ≤ 1 / 2 := by
  classical
  have hn0 : 0 < n := by omega
  obtain ⟨a0⟩ := (inferInstance : Nonempty α)
  let term : (α → Fin n) → α → ℝ := fun f j => w j * a (f j)
  let F : (α → Fin n) → ℝ := fun f => ∑ j : α, term f j
  let flip : (α → Fin n) → (α → Fin n) := fun f =>
    Function.update f a0 (finRotate n (f a0))
  have hrot_ne : ∀ v : Fin n, finRotate n v ≠ v := by
    intro v
    have hmem : v ∈ (finRotate n).supportFinset := by
      rw [supportFinset_finRotate_of_le hn]
      simp
    simpa using hmem
  have hflip_inj : Function.Injective flip := by
    intro f g h
    funext j
    by_cases hj : j = a0
    · subst j
      have h0 : finRotate n (f a0) = finRotate n (g a0) := by
        simpa [flip] using congrFun h a0
      exact (finRotate n).injective h0
    · have h0 := congrFun h j
      simpa [flip, Function.update_of_ne hj] using h0
  have hflip_ne : ∀ f, F (flip f) ≠ F f := by
    intro f
    have hdiff : F (flip f) - F f = term (flip f) a0 - term f a0 := by
      dsimp [F]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_eq_single a0
      · intro j _ hj
        have hupd : flip f j = f j := by
          simp [flip, Function.update_of_ne hj]
        simp [term, hupd]
      · intro hnot
        exact (hnot (Finset.mem_univ a0)).elim
    have hterm_ne : term (flip f) a0 - term f a0 ≠ 0 := by
      have hval : term (flip f) a0 = w a0 * a (finRotate n (f a0)) := by
        simp [term, flip]
      have hfval : term f a0 = w a0 * a (f a0) := rfl
      rw [hval, hfval]
      have hane : a (finRotate n (f a0)) ≠ a (f a0) :=
        fun h => hrot_ne (f a0) (ha h)
      have hdiffa : a (finRotate n (f a0)) - a (f a0) ≠ 0 := sub_ne_zero.mpr hane
      have hfac : w a0 * a (finRotate n (f a0)) - w a0 * a (f a0) =
          w a0 * (a (finRotate n (f a0)) - a (f a0)) := by ring
      rw [hfac]
      exact mul_ne_zero (hw0 a0) hdiffa
    intro heq
    apply hterm_ne
    rw [← hdiff, heq, sub_self]
  obtain ⟨x, hx⟩ := (iidFinDistOn hn0 a w).exists_atom_eq_Q
  rw [← hx, iidFinDistOn_prob]
  let S : Finset (α → Fin n) :=
    Finset.univ.filter fun f => F f = x
  have hS : ((Finset.univ.filter fun f : α → Fin n => F f = x).card : ℝ) = (S.card : ℝ) := rfl
  rw [hS]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ Fintype.card α)]
  have hdisj : Disjoint S (S.image flip) := by
    rw [Finset.disjoint_left]
    intro f hf hfimg
    rcases Finset.mem_image.mp hfimg with ⟨g, hgS, rfl⟩
    have hfF : F (flip g) = x := (Finset.mem_filter.mp hf).2
    have hgF : F g = x := (Finset.mem_filter.mp hgS).2
    exact hflip_ne g (hfF.trans hgF.symm)
  have himgcard : (S.image flip).card = S.card := by
    apply Finset.card_image_of_injOn
    intro f _ g _ h
    exact hflip_inj h
  have hunion : (S ∪ S.image flip).card = S.card + S.card := by
    rw [Finset.card_union_of_disjoint hdisj, himgcard]
  have hle : (S ∪ S.image flip).card ≤ Fintype.card (α → Fin n) := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have h2 : 2 * S.card ≤ Fintype.card (α → Fin n) := by omega
  have hcard_fun : ((Fintype.card (α → Fin n) : ℕ) : ℝ) =
      (n : ℝ) ^ Fintype.card α := by
    rw [Fintype.card_fun, Fintype.card_fin]
    norm_num
  have h2real : 2 * (S.card : ℝ) ≤ (n : ℝ) ^ Fintype.card α := by
    have hcast : ((2 * S.card : ℕ) : ℝ) ≤ (Fintype.card (α → Fin n) : ℝ) := by
      exact_mod_cast h2
    rw [hcard_fun] at hcast
    push_cast at hcast
    exact hcast
  have hnpos : (0 : ℝ) < (n : ℝ) ^ Fintype.card α := by positivity
  nlinarith

noncomputable def layerIidDist {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (a : Fin n → ℝ) (b : Fin k → ℝ) (r : Fin (maxMult b)) : FinDist :=
  iidFinDistOn (by omega : 0 < n) a
    (fun j : {i : Fin k // layerIdxOf hk b i = r} => b j.1)

lemma layerIidDist_Q_le_half {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (a : Fin n → ℝ) (ha : Function.Injective a) (b : Fin k → ℝ)
    (hb : ∀ j, b j ≠ 0) (r : Fin (maxMult b)) :
    (layerIidDist hn hk a b r).Q ≤ 1 / 2 := by
  classical
  haveI : Nonempty {j : Fin k // layerIdxOf hk b j = r} := by
    obtain ⟨j, hj⟩ := layerSubtype_exists hk b r
    exact ⟨⟨j, hj⟩⟩
  exact iidFinDistOn_Q_le_half hn a ha _ (fun j => hb j.1)

lemma layerIidDist_prob_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (a : Fin n → ℝ) (_ha : Function.Injective a) (C1 : ℝ) (_hC1 : 0 < C1)
    (hdist : ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ k → ∀ (v : Fin ℓ → ℝ),
      Function.Injective v → (∀ i, v i ≠ 0) → ∀ (x : ℝ),
        iidAtomProb a v x ≤ C1 / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))))
    (b : Fin k → ℝ) (hb : ∀ j, b j ≠ 0)
    (r : Fin (maxMult b)) (x : ℝ) :
    (layerIidDist hn hk a b r).prob x ≤
      C1 / ((n : ℝ) * (((layerSize b (r.val + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
  classical
  let L := {j : Fin k // layerIdxOf hk b j = r}
  let eL : L ≃ Fin (Fintype.card L) := Fintype.equivFin L
  let ℓ : ℕ := Fintype.card L
  let w' : Fin ℓ → ℝ := fun i => b (eL.symm i).1
  have hcardL : layerSize b (r.val + 1) = ℓ := by
    rw [← layerFintype_card hk b r]
  have hℓpos : 1 ≤ ℓ := by
    rw [← hcardL]
    exact layerSize_pos hk b r
  have hℓle : ℓ ≤ k := by
    have h := Fintype.card_le_of_injective (fun j : L => j.1) Subtype.val_injective
    simpa [ℓ, L] using h
  have hw'0 : ∀ i, w' i ≠ 0 := fun i => hb _
  have hw'inj : Function.Injective w' := by
    intro i1 i2 h
    have hval : (eL.symm i1).1 = (eL.symm i2).1 := by
      by_contra hne
      have hlayer1 : layerOf b (eL.symm i1).1 = r.val + 1 := by
        have hs := layerIdxOf_spec hk b (eL.symm i1).1
        rw [(eL.symm i1).2] at hs
        exact hs
      have hlayer2 : layerOf b (eL.symm i2).1 = r.val + 1 := by
        have hs := layerIdxOf_spec hk b (eL.symm i2).1
        rw [(eL.symm i2).2] at hs
        exact hs
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := layerOf_lt_of_val_eq_lt b h hlt
        omega
      · have := layerOf_lt_of_val_eq_lt b h.symm hgt
        omega
    have hsub : eL.symm i1 = eL.symm i2 := Subtype.ext hval
    exact eL.symm.injective hsub
  have hdist' := hdist ℓ hℓpos hℓle w' hw'inj hw'0 x
  have hprob_eq : (layerIidDist hn hk a b r).prob x = iidAtomProb a w' x := by
    unfold layerIidDist iidAtomProb
    rw [iidFinDistOn_prob]
    have hcard : Fintype.card L = ℓ := rfl
    have hcard_num : (Finset.univ.filter fun f : L → Fin n =>
          (∑ j : L, b j.1 * a (f j)) = x).card =
        (Finset.univ.filter fun g : Fin ℓ → Fin n =>
          (∑ i : Fin ℓ, w' i * a (g i)) = x).card := by
      rw [FinDist.card_filter_eq_subtype, FinDist.card_filter_eq_subtype]
      apply Fintype.card_congr
      let E : (L → Fin n) ≃ (Fin ℓ → Fin n) :=
        Equiv.arrowCongr eL (Equiv.refl (Fin n))
      have hE_sum : ∀ f : L → Fin n,
          (∑ i : Fin ℓ, w' i * a (E f i)) =
            ∑ j : L, b j.1 * a (f j) := by
        intro f
        rw [← Equiv.sum_comp eL.symm (fun j : L => b j.1 * a (f j))]
        apply Finset.sum_congr rfl
        intro i _
        simp [E, w']
      exact Equiv.subtypeEquiv E (fun f => by rw [hE_sum f])
    rw [hcard_num]
  rw [hprob_eq]
  simpa [hcardL, ℓ] using hdist'

lemma layer_iid_sumDist_prob_eq {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (a : Fin n → ℝ) (b : Fin k → ℝ) (x : ℝ) :
    (FinDist.sumDist (layerIidDist hn hk a b)).prob x = iidAtomProb a b x := by
  classical
  have hn0 : 0 < n := by omega
  let m := maxMult b
  let L : Fin m → Type := fun r => {j : Fin k // layerIdxOf hk b j = r}
  let w : ∀ r, L r → ℝ := fun r j => b j.1
  let f : ∀ r, (L r → Fin n) → ℝ := fun r ξ =>
    ∑ j : L r, w r j * a (ξ j)
  have hcard : ∀ r : Fin m, 0 < Fintype.card (L r → Fin n) := by
    intro r
    have h : Fintype.card (L r → Fin n) = n ^ Fintype.card (L r) := by
      rw [Fintype.card_fun, Fintype.card_fin]
    rw [h]
    positivity
  have hYe : layerIidDist hn hk a b =
      fun r : Fin m => uniformMapDist (hcard r) (f r) := by
    funext r
    unfold layerIidDist iidFinDistOn
    rfl
  let G : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun ξ : Fin k → Fin n =>
      (∑ j : Fin k, b j * a (ξ j)) = x
  let P : Finset ((r : Fin m) → L r → Fin n) :=
    Finset.univ.filter fun c : (r : Fin m) → L r → Fin n =>
      (∑ r : Fin m, f r (c r)) = x
  let eSigma : Sigma L ≃ Fin k := Equiv.sigmaFiberEquiv (layerIdxOf hk b)
  let e1 : (Fin k → Fin n) ≃ (Sigma L → Fin n) :=
    Equiv.arrowCongr eSigma.symm (Equiv.refl (Fin n))
  let e2 : (Sigma L → Fin n) ≃ ((r : Fin m) → L r → Fin n) :=
    Equiv.piCurry (fun (r : Fin m) (j : L r) => Fin n)
  let e : (Fin k → Fin n) ≃ ((r : Fin m) → L r → Fin n) := e1.trans e2
  have hEval : ∀ (ξ : Fin k → Fin n) (r : Fin m) (j : L r),
      (e ξ r) j = ξ (eSigma ⟨r, j⟩) := by
    intro ξ r j
    simp [e, e1, e2, Equiv.arrowCongr, Equiv.piCurry, Sigma.curry]
  have hval : ∀ ξ : Fin k → Fin n,
      (∑ j : Fin k, b j * a (ξ j)) = ∑ r : Fin m, f r (e ξ r) := by
    intro ξ
    have hstep : (∑ r : Fin m, f r (e ξ r)) =
        ∑ r : Fin m, ∑ j : L r,
          b (eSigma ⟨r, j⟩) * a (ξ (eSigma ⟨r, j⟩)) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro j _
      rw [hEval ξ r j]
      rw [Equiv.sigmaFiberEquiv_apply (layerIdxOf hk b) ⟨r, j⟩]
    rw [hstep]
    rw [← Fintype.sum_sigma
      (fun z : Sigma L => b (eSigma z) * a (ξ (eSigma z)))]
    exact (Equiv.sum_comp eSigma
      (fun j : Fin k => b j * a (ξ j))).symm
  have hcardGP : G.card = P.card := by
    rw [FinDist.card_filter_eq_subtype, FinDist.card_filter_eq_subtype]
    apply Fintype.card_congr
    exact Equiv.subtypeEquiv e (fun ξ => by rw [hval ξ])
  have hsumcard : ∑ r : Fin m, Fintype.card (L r) = k := by
    have h := Fintype.card_congr eSigma.symm
    rw [Fintype.card_fin, Fintype.card_sigma] at h
    exact h.symm
  have hden : (∏ r : Fin m, (Fintype.card (L r → Fin n) : ℝ)) =
      (n : ℝ) ^ k := by
    have hterm : ∀ r : Fin m,
        (Fintype.card (L r → Fin n) : ℝ) = (n : ℝ) ^ (Fintype.card (L r)) := by
      intro r
      have hnat : Fintype.card (L r → Fin n) = n ^ Fintype.card (L r) := by
        rw [Fintype.card_fun, Fintype.card_fin]
      rw [hnat, Nat.cast_pow]
    calc
      (∏ r : Fin m, (Fintype.card (L r → Fin n) : ℝ))
          = ∏ r : Fin m, (n : ℝ) ^ (Fintype.card (L r)) := by
            apply Finset.prod_congr rfl
            intro r _
            exact hterm r
      _ = (n : ℝ) ^ (∑ r : Fin m, Fintype.card (L r)) := by
            rw [Finset.prod_pow_eq_pow_sum]
      _ = (n : ℝ) ^ k := by rw [hsumcard]
  have hsum := FinDist.sumDist_uniformMapDist_prob (m := m)
    (α := fun r : Fin m => L r → Fin n) hcard f x
  rw [← hYe] at hsum
  rw [hsum, hden, ← hcardGP]
  unfold iidAtomProb G
  simp

theorem theorem_target1_local_multiset_reduction {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (a : Fin n → ℝ) (ha : Function.Injective a) (C₁ : ℝ) (hC₁ : 0 < C₁)
    (hdist : ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ k → ∀ (v : Fin ℓ → ℝ),
      Function.Injective v → (∀ i, v i ≠ 0) → ∀ (x : ℝ),
        iidAtomProb a v x ≤ C₁ / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))))
    (b : Fin k → ℝ) (hb : ∀ j, b j ≠ 0) (x : ℝ) :
    iidAtomProb a b x ≤
      ((2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2))) * C₁) /
        ((n : ℝ) * Real.sqrt (activeM b)) := by
  classical
  let C0 : ℝ := 2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2))
  have hC0pos : 0 < C0 := by
    dsimp [C0]
    positivity
  let m := maxMult b
  have hm : 1 ≤ m := maxMult_pos hk b
  let Y : Fin m → FinDist := layerIidDist hn hk a b
  have hQYhalf : ∀ r : Fin m, (Y r).Q ≤ 1 / 2 := fun r =>
    layerIidDist_Q_le_half hn hk a ha b hb r
  have hRenyi := theorem_target1_discrete_renyi_epi hm Y hQYhalf
  let S_inv : ℝ := ∑ r : Fin m, ((Y r).Q) ^ (-2 : ℤ)
  have hRenyi' : (FinDist.sumDist Y).Q ≤ C0 / Real.sqrt S_inv := by
    simpa [C0, S_inv] using hRenyi
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hterm_lower : ∀ r : Fin m,
      ((n : ℝ) ^ 2 / C₁ ^ 2) * (((layerSize b (r.val + 1) : ℕ) : ℝ) ^ 3) ≤
        ((Y r).Q) ^ (-2 : ℤ) := by
    intro r
    have hℓposN := layerSize_pos hk b r
    have hℓpos : (0 : ℝ) < ((layerSize b (r.val + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < layerSize b (r.val + 1) by omega)
    have hQp : 0 < (Y r).Q := (Y r).Q_pos
    have hQle : (Y r).Q ≤
        C₁ / ((n : ℝ) * (((layerSize b (r.val + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
      obtain ⟨x0, hx0⟩ := (Y r).exists_atom_eq_Q
      rw [← hx0]
      exact layerIidDist_prob_le hn hk a ha C₁ hC₁ hdist b hb r x0
    have hℓpow_sq : ((((layerSize b (r.val + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ^ 2) =
        ((layerSize b (r.val + 1) : ℕ) : ℝ) ^ 3 := by
      have hmul := Real.rpow_mul (le_of_lt hℓpos) (3 / 2 : ℝ) (2 : ℝ)
      have h3 : (3 / 2 : ℝ) * 2 = 3 := by norm_num
      rw [h3] at hmul
      simpa using hmul.symm
    have hsq_le : ((Y r).Q) ^ 2 ≤
        (C₁ / ((n : ℝ) * (((layerSize b (r.val + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ)))) ^ 2 := by
      have h := Real.rpow_le_rpow (le_of_lt hQp) hQle (by norm_num : (0 : ℝ) ≤ 2)
      simpa [Real.rpow_natCast] using h
    have hden_eq : (C₁ / ((n : ℝ) *
          (((layerSize b (r.val + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ)))) ^ 2 =
        C₁ ^ 2 / ((n : ℝ) ^ 2 * ((layerSize b (r.val + 1) : ℕ) : ℝ) ^ 3) := by
      rw [div_pow, mul_pow, hℓpow_sq]
    rw [hden_eq] at hsq_le
    have hdenpos : 0 < (n : ℝ) ^ 2 * ((layerSize b (r.val + 1) : ℕ) : ℝ) ^ 3 := by
      positivity
    rw [le_div_iff₀ hdenpos] at hsq_le
    rw [FinDist.zpow_neg_two_eq (ne_of_gt hQp)]
    have hC1sqpos : 0 < C₁ ^ 2 := pow_pos hC₁ 2
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hC1sqpos (pow_pos hQp 2)]
    nlinarith [hsq_le]
  have hS_lower : ((n : ℝ) ^ 2 / C₁ ^ 2) *
      (∑ r : Fin m, (((layerSize b (r.val + 1) : ℕ) : ℝ) ^ 3)) ≤ S_inv := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun r _ => hterm_lower r)
  have hActive_le_sum : activeM b ≤
      ∑ r : Fin m, (((layerSize b (r.val + 1) : ℕ) : ℝ) ^ 3) := by
    have hle_k : m ≤ k := maxMult_le b
    have hfin_eq : (∑ r : Fin m, (((layerSize b (r.val + 1) : ℕ) : ℝ) ^ 3)) =
        ∑ r ∈ Finset.range m, (((layerSize b (r + 1) : ℕ) : ℝ) ^ 3) := by
      rw [Fin.sum_univ_eq_sum_range (fun r => (((layerSize b (r + 1) : ℕ) : ℝ) ^ 3)) m]
    have hrange_eq : (∑ r ∈ Finset.range k,
          (((layerSize b (r + 1) : ℕ) : ℝ) ^ 3)) =
        ∑ r ∈ Finset.range m, (((layerSize b (r + 1) : ℕ) : ℝ) ^ 3) := by
      symm
      apply Finset.sum_subset
      · intro r hr
        rw [Finset.mem_range] at hr ⊢
        omega
      · intro r hrk hrm
        have hge : m ≤ r := by
          by_contra hnot
          have hlt : r < m := Nat.lt_of_not_ge hnot
          exact hrm (Finset.mem_range.mpr hlt)
        have hzero : layerSize b (r + 1) = 0 :=
          layerSize_eq_zero_of_gt_maxMult b (by omega)
        simp [hzero]
    rw [hfin_eq, ← hrange_eq]
    exact activeM_le_sum_layer_cubes b
  have hpre_nonneg : 0 ≤ (n : ℝ) ^ 2 / C₁ ^ 2 := by positivity
  have hS_lower_active : ((n : ℝ) ^ 2 / C₁ ^ 2) * activeM b ≤ S_inv := by
    refine le_trans ?_ hS_lower
    exact mul_le_mul_of_nonneg_left hActive_le_sum hpre_nonneg
  have hApos : 0 < activeM b := activeM_pos b hk
  have hsqrt_le : Real.sqrt (((n : ℝ) ^ 2 / C₁ ^ 2) * activeM b) ≤ Real.sqrt S_inv :=
    Real.sqrt_le_sqrt hS_lower_active
  have hsqrt_coef : Real.sqrt ((n : ℝ) ^ 2 / C₁ ^ 2) = (n : ℝ) / C₁ := by
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2) (C₁ ^ 2)]
    rw [Real.sqrt_sq (le_of_lt hnpos), Real.sqrt_sq (le_of_lt hC₁)]
  have hsqrt_pre : Real.sqrt (((n : ℝ) ^ 2 / C₁ ^ 2) * activeM b) =
      (n : ℝ) / C₁ * Real.sqrt (activeM b) := by
    rw [Real.sqrt_mul hpre_nonneg, hsqrt_coef]
  have hsqrtA_pos : 0 < Real.sqrt (activeM b) := Real.sqrt_pos.mpr hApos
  have hsqrtS_pos : 0 < Real.sqrt S_inv :=
    lt_of_lt_of_le (by rw [hsqrt_pre]; positivity) hsqrt_le
  have hinv_le : 1 / Real.sqrt S_inv ≤ C₁ / ((n : ℝ) * Real.sqrt (activeM b)) := by
    have h1 : (n : ℝ) / C₁ * Real.sqrt (activeM b) ≤ Real.sqrt S_inv := by
      rw [← hsqrt_pre]
      exact hsqrt_le
    have h1' : (n : ℝ) * Real.sqrt (activeM b) ≤ C₁ * Real.sqrt S_inv := by
      have h1'' : ((n : ℝ) * Real.sqrt (activeM b)) / C₁ ≤ Real.sqrt S_inv := by
        calc
          ((n : ℝ) * Real.sqrt (activeM b)) / C₁ =
              (n : ℝ) / C₁ * Real.sqrt (activeM b) := by ring
          _ ≤ Real.sqrt S_inv := h1
      simpa [mul_comm] using (div_le_iff₀ hC₁).mp h1''
    rw [div_le_div_iff₀ hsqrtS_pos (by positivity : (0 : ℝ) < (n : ℝ) * Real.sqrt (activeM b))]
    simpa using h1'
  have hboundQ : (FinDist.sumDist Y).Q ≤
      C0 * C₁ / ((n : ℝ) * Real.sqrt (activeM b)) := by
    calc
      (FinDist.sumDist Y).Q ≤ C0 / Real.sqrt S_inv := hRenyi'
      _ = C0 * (1 / Real.sqrt S_inv) := by ring
      _ ≤ C0 * (C₁ / ((n : ℝ) * Real.sqrt (activeM b))) := by
            apply mul_le_mul_of_nonneg_left hinv_le (le_of_lt hC0pos)
      _ = C0 * C₁ / ((n : ℝ) * Real.sqrt (activeM b)) := by ring
  have hlaw := layer_iid_sumDist_prob_eq hn hk a b x
  rw [← hlaw]
  change (FinDist.sumDist Y).prob x ≤ _
  refine le_trans ((FinDist.sumDist Y).prob_le_Q x) ?_
  simpa [C0] using hboundQ

/-! ## Erdős–Moser distinct-weight bound on `{0, ..., n-1}` -/

def uintCount {r : ℕ} (w : Fin r → ℤ) (L : ℕ) (z : ℤ) : ℕ :=
  (Finset.univ.filter fun u : Fin r → Fin (2 ^ L) =>
    ((∑ i : Fin r, w i * ((u i).val : ℤ)) = z)).card

def fin2EquivBool : Fin 2 ≃ Bool where
  toFun x := decide (x.val = 1)
  invFun b := if b then (1 : Fin 2) else (0 : Fin 2)
  left_inv x := by fin_cases x <;> rfl
  right_inv b := by cases b <;> rfl

lemma fin2_sign_eq (x : Fin 2) :
    (if fin2EquivBool x then (1 : ℤ) else (-1 : ℤ)) = 2 * (x.val : ℤ) - 1 := by
  fin_cases x <;> rfl

lemma uintCount_one_le {r : ℕ} (hr : 1 ≤ r) (w : Fin r → ℤ)
    (hinj : Function.Injective w) (hw0 : ∀ i, w i ≠ 0) (z : ℤ) :
    (uintCount w 1 z : ℝ) ≤
      (2 : ℝ) ^ ((r - 1) * 1 + 1) * (4 * stanleyConst / ((r : ℝ) ^ (3 / 2 : ℝ))) := by
  classical
  let E : (Fin r → Fin 2) ≃ (Fin r → Bool) :=
    Equiv.arrowCongr (Equiv.refl (Fin r)) fin2EquivBool
  have hsum : ∀ u : Fin r → Fin 2,
      (∑ i : Fin r, (if E u i then (1 : ℤ) else (-1 : ℤ)) * w i) =
        2 * (∑ i : Fin r, w i * ((u i).val : ℤ)) - ∑ i : Fin r, w i := by
    intro u
    calc
      (∑ i : Fin r, (if E u i then (1 : ℤ) else (-1 : ℤ)) * w i)
          = ∑ i : Fin r, ((2 * ((u i).val : ℤ) - 1) * w i) := by
            apply Finset.sum_congr rfl
            intro i _
            have hE : E u i = fin2EquivBool (u i) := rfl
            rw [hE, fin2_sign_eq]
      _ = ∑ i : Fin r, (2 * (w i * ((u i).val : ℤ)) - w i) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = 2 * (∑ i : Fin r, w i * ((u i).val : ℤ)) - ∑ i : Fin r, w i := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcard : (Finset.univ.filter fun u : Fin r → Fin 2 =>
        (∑ i : Fin r, w i * ((u i).val : ℤ)) = z).card =
      (Finset.univ.filter fun ε : Fin r → Bool =>
        (∑ i : Fin r, (if ε i then (1 : ℤ) else (-1 : ℤ)) * w i) =
          2 * z - ∑ i : Fin r, w i).card := by
    rw [FinDist.card_filter_eq_subtype, FinDist.card_filter_eq_subtype]
    apply Fintype.card_congr
    refine Equiv.subtypeEquiv E ?_
    intro u
    rw [hsum u]
    constructor
    · intro h; linarith
    · intro h; linarith
  let wR : Fin r → ℝ := fun i => (w i : ℝ)
  have hwRinj : Function.Injective wR := by
    intro a b h
    dsimp [wR] at h
    exact hinj (by exact_mod_cast h)
  have hwR0 : ∀ i, wR i ≠ 0 := by
    intro i h
    dsimp [wR] at h
    exact hw0 i (by exact_mod_cast h)
  have hcard_real : (Finset.univ.filter fun ε : Fin r → Bool =>
        (∑ i : Fin r, (if ε i then (1 : ℤ) else (-1 : ℤ)) * w i) =
          2 * z - ∑ i : Fin r, w i).card =
      (Finset.univ.filter fun ε : Fin r → Bool =>
        (∑ i : Fin r, (if ε i then (1 : ℝ) else (-1 : ℝ)) * wR i) =
          2 * (z : ℝ) - ∑ i : Fin r, wR i).card := by
    rw [FinDist.card_filter_eq_subtype, FinDist.card_filter_eq_subtype]
    apply Fintype.card_congr
    refine Equiv.subtypeEquiv (Equiv.refl _) ?_
    intro ε
    have h1 : ((∑ i : Fin r, (if ε i then (1 : ℤ) else (-1 : ℤ)) * w i : ℤ) : ℝ) =
        ∑ i : Fin r, (if ε i then (1 : ℝ) else (-1 : ℝ)) * wR i := by
      push_cast
      rfl
    have h2 : ((2 * z - ∑ i : Fin r, w i : ℤ) : ℝ) =
        2 * (z : ℝ) - ∑ i : Fin r, wR i := by
      push_cast
      rfl
    constructor
    · intro h
      have h' : ((∑ i : Fin r, (if ε i then (1 : ℤ) else (-1 : ℤ)) * w i : ℤ) : ℝ) =
          ((2 * z - ∑ i : Fin r, w i : ℤ) : ℝ) := by exact_mod_cast h
      rw [h1, h2] at h'
      exact h'
    · intro h
      have h' : ((∑ i : Fin r, (if ε i then (1 : ℤ) else (-1 : ℤ)) * w i : ℤ) : ℝ) =
          ((2 * z - ∑ i : Fin r, w i : ℤ) : ℝ) := by
        rw [h1, h2]
        exact h
      exact_mod_cast h'
  have hR := rademacher_distinct_bound hr wR hwRinj hwR0
    (2 * (z : ℝ) - ∑ i : Fin r, wR i)
  have hcount : (uintCount w 1 z : ℝ) =
      ((Finset.univ.filter fun ε : Fin r → Bool =>
        (∑ i : Fin r, (if ε i then (1 : ℝ) else (-1 : ℝ)) * wR i) =
          2 * (z : ℝ) - ∑ i : Fin r, wR i).card : ℝ) := by
    unfold uintCount
    exact_mod_cast hcard.trans hcard_real
  rw [hcount]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  calc
    ((Finset.univ.filter fun ε : Fin r → Bool =>
        (∑ i : Fin r, (if ε i then (1 : ℝ) else (-1 : ℝ)) * wR i) =
          2 * (z : ℝ) - ∑ i : Fin r, wR i).card : ℝ)
        = (((Finset.univ.filter fun ε : Fin r → Bool =>
            (∑ i : Fin r, (if ε i then (1 : ℝ) else (-1 : ℝ)) * wR i) =
              2 * (z : ℝ) - ∑ i : Fin r, wR i).card : ℝ) / (2 : ℝ) ^ r) *
              (2 : ℝ) ^ r := by
          field_simp [ne_of_gt h2pos]
    _ ≤ (4 * stanleyConst / ((r : ℝ) ^ (3 / 2 : ℝ))) * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right hR (le_of_lt h2pos)
    _ = (2 : ℝ) ^ ((r - 1) * 1 + 1) *
          (4 * stanleyConst / ((r : ℝ) ^ (3 / 2 : ℝ))) := by
          have hexp : (r - 1) * 1 + 1 = r := by omega
          rw [hexp]
          ring

lemma normalize_odd_or_zero {r : ℕ} (hr : 1 ≤ r) :
    ∀ (w : Fin r → ℤ), (∀ i, w i ≠ 0) → Function.Injective w →
      ∀ (L : ℕ) (z : ℤ),
        uintCount w L z = 0 ∨
          ∃ (w' : Fin r → ℤ) (z' : ℤ),
            (∀ i, w' i ≠ 0) ∧ Function.Injective w' ∧
              (∃ i0 : Fin r, Odd (w' i0)) ∧
              uintCount w L z = uintCount w' L z' := by
  classical
  let measure : (Fin r → ℤ) → ℕ := fun w => ∑ i : Fin r, (w i).natAbs
  have main : ∀ N : ℕ, ∀ (w : Fin r → ℤ), measure w = N →
      (∀ i, w i ≠ 0) → Function.Injective w → ∀ (L : ℕ) (z : ℤ),
        uintCount w L z = 0 ∨
          ∃ (w' : Fin r → ℤ) (z' : ℤ),
            (∀ i, w' i ≠ 0) ∧ Function.Injective w' ∧
              (∃ i0 : Fin r, Odd (w' i0)) ∧
              uintCount w L z = uintCount w' L z' := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro w hwN hw0 hinj L z
      by_cases hodd : ∃ i0 : Fin r, Odd (w i0)
      · exact Or.inr ⟨w, z, hw0, hinj, hodd, rfl⟩
      · have heven : ∀ i, Even (w i) := by
          intro i
          rcases Int.even_or_odd (w i) with he | ho
          · exact he
          · exact (hodd ⟨i, ho⟩).elim
        by_cases hzeven : Even z
        · let q : Fin r → ℤ := fun i =>
            Classical.choose (even_iff_two_dvd.mp (heven i))
          have hqeq : ∀ i, w i = 2 * q i := by
            intro i
            exact Classical.choose_spec (even_iff_two_dvd.mp (heven i))
          let zq : ℤ := Classical.choose (even_iff_two_dvd.mp hzeven)
          have hzeq : z = 2 * zq :=
            Classical.choose_spec (even_iff_two_dvd.mp hzeven)
          have hq0 : ∀ i, q i ≠ 0 := by
            intro i h
            apply hw0 i
            rw [hqeq i, h]
            norm_num
          have hqinj : Function.Injective q := by
            intro i j h
            apply hinj
            rw [hqeq i, hqeq j, h]
          have hmeas_eq : measure w = 2 * measure q := by
            dsimp [measure]
            calc
              (∑ i : Fin r, (w i).natAbs)
                  = ∑ i : Fin r, (2 * q i).natAbs := by
                    apply Finset.sum_congr rfl
                    intro i _
                    rw [hqeq i]
              _ = ∑ i : Fin r, 2 * (q i).natAbs := by
                    apply Finset.sum_congr rfl
                    intro i _
                    rw [Int.natAbs_mul]
                    norm_num
              _ = 2 * ∑ i : Fin r, (q i).natAbs := by
                    rw [Finset.mul_sum]
          have hqpos : 0 < measure q := by
            let i0 : Fin r := ⟨0, by omega⟩
            have hsingle := Finset.single_le_sum
              (s := (Finset.univ : Finset (Fin r)))
              (f := fun i => (q i).natAbs)
              (fun i _ => Nat.zero_le _) (Finset.mem_univ i0)
            have hpos : 0 < (q i0).natAbs := Int.natAbs_pos.mpr (hq0 i0)
            have hsumpos : 0 < ∑ i : Fin r, (q i).natAbs := lt_of_lt_of_le hpos hsingle
            simpa [measure] using hsumpos
          have hNq : measure q < N := by
            rw [hwN] at hmeas_eq
            omega
          have hcount_eq : uintCount w L z = uintCount q L zq := by
            unfold uintCount
            have hset : (Finset.univ.filter fun u : Fin r → Fin (2 ^ L) =>
                ((∑ i : Fin r, w i * ((u i).val : ℤ)) = z)) =
                (Finset.univ.filter fun u : Fin r → Fin (2 ^ L) =>
                ((∑ i : Fin r, q i * ((u i).val : ℤ)) = zq)) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hsumw : (∑ i : Fin r, w i * ((u i).val : ℤ)) =
                  2 * (∑ i : Fin r, q i * ((u i).val : ℤ)) := by
                calc
                  (∑ i : Fin r, w i * ((u i).val : ℤ))
                      = ∑ i : Fin r, (2 * q i) * ((u i).val : ℤ) := by
                        apply Finset.sum_congr rfl
                        intro i _
                        rw [hqeq i]
                  _ = 2 * (∑ i : Fin r, q i * ((u i).val : ℤ)) := by
                        rw [Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro i _
                        ring
              rw [hsumw, hzeq]
              constructor
              · intro h
                exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h
              · intro h
                rw [h]
            rw [hset]
          rcases ih (measure q) hNq q rfl hq0 hqinj L zq with hcase | hcase
          · exact Or.inl (by rw [hcount_eq, hcase])
          · rcases hcase with ⟨w', z', hw'0, hw'inj, hw'odd, hcount'⟩
            exact Or.inr ⟨w', z', hw'0, hw'inj, hw'odd, by rw [hcount_eq, hcount']⟩
        · have hzero : uintCount w L z = 0 := by
            unfold uintCount
            have hempty : (Finset.univ.filter fun u : Fin r → Fin (2 ^ L) =>
                ((∑ i : Fin r, w i * ((u i).val : ℤ)) = z)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro u _ hsum
              have hev : Even (∑ i : Fin r, w i * ((u i).val : ℤ)) := by
                apply Finset.even_sum
                intro i _
                exact Even.mul_right (heven i) ((u i).val : ℤ)
              rw [hsum] at hev
              exact hzeven hev
            simp [hempty]
          exact Or.inl hzero
  intro w hw0 hinj L z
  exact main (measure w) w rfl hw0 hinj L z

private lemma odd_mul_two_ne {a n : ℤ} (ha : Odd a) (h : a = 2 * n) : False := by
  have h1 : a % 2 = 1 := Int.odd_iff.mp ha
  have h2 : a % 2 = 0 := by
    rw [h, Int.mul_emod]
    norm_num
  omega

lemma odd_pivot_count_le {r L : ℕ} (w : Fin r → ℤ) (i0 : Fin r)
    (hodd : Odd (w i0)) (z : ℤ) {B : ℝ}
    (hB : ∀ z' : ℤ, (uintCount w L z' : ℝ) ≤ B) :
    (uintCount w (L + 1) z : ℝ) ≤ (2 : ℝ) ^ (r - 1) * B := by
  classical
  let U := Fin r → Fin (2 ^ (L + 1))
  let V := Fin r → Fin (2 ^ L)
  let Bbits := Fin r → Fin 2
  let C := {j : Fin r // j ≠ i0} → Fin 2
  let bitOf : U → Bbits := fun u i =>
    ⟨(u i).val % 2, Nat.mod_lt _ (by norm_num)⟩
  have hquot_lt : ∀ (u : U) (i : Fin r), (u i).val / 2 < 2 ^ L := by
    intro u i
    apply Nat.div_lt_of_lt_mul
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := pow_succ' 2 L
    exact hpow ▸ (u i).isLt
  let quotOf : U → V := fun u i => ⟨(u i).val / 2, hquot_lt u i⟩
  have hdecomp_u : ∀ (u : U) (i : Fin r),
      (u i).val = (bitOf u i).val + 2 * (quotOf u i).val := by
    intro u i
    have h := Nat.div_add_mod (u i).val 2
    dsimp [bitOf, quotOf]
    omega
  let sumV : V → ℤ := fun v => ∑ i : Fin r, w i * ((v i).val : ℤ)
  let sumB : Bbits → ℤ := fun b => ∑ i : Fin r, w i * ((b i).val : ℤ)
  have hsum_u : ∀ u : U,
      (∑ i : Fin r, w i * ((u i).val : ℤ)) =
        sumB (bitOf u) + 2 * sumV (quotOf u) := by
    intro u
    dsimp [sumB, sumV]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hd := hdecomp_u u i
    have hdZ : ((u i).val : ℤ) =
        ((bitOf u i).val : ℤ) + 2 * ((quotOf u i).val : ℤ) := by
      exact_mod_cast hd
    rw [hdZ]
    ring
  let bitVec : C → Fin 2 → Bbits := fun c b0 j =>
    if h : j = i0 then b0 else c ⟨j, h⟩
  let rest0 : C → ℤ := fun c => sumB (bitVec c 0)
  let rest1 : C → ℤ := fun c => sumB (bitVec c 1)
  have hrest1 : ∀ c : C, rest1 c = rest0 c + w i0 := by
    intro c
    have hdiff : rest1 c - rest0 c = w i0 := by
      dsimp [rest1, rest0, sumB]
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i0]
      · simp [bitVec]
      · intro j _ hj
        have hne : j ≠ i0 := hj
        simp [bitVec, hne]
      · intro hnot
        exact (hnot (Finset.mem_univ i0)).elim
    linarith
  have hrest_bit : ∀ (c : C) (b : Fin 2),
      sumB (bitVec c b) = rest0 c + w i0 * (b.val : ℤ) := by
    intro c b
    fin_cases b
    · simp [bitVec, rest0]
    · simp [rest1, hrest1 c]
  let pivDiv : C → Prop := fun c => (2 : ℤ) ∣ (z - rest0 c)
  have hpivDiv1 : ∀ c : C, ¬ pivDiv c → (2 : ℤ) ∣ (z - rest1 c) := by
    intro c hc
    have hoddz : Odd (z - rest0 c) := by
      apply Int.not_even_iff_odd.mp
      intro he
      exact hc (even_iff_two_dvd.mp he)
    have heven : Even (z - rest1 c) := by
      have h := Odd.sub_odd hoddz hodd
      rw [hrest1 c]
      have hrew : z - (rest0 c + w i0) = z - rest0 c - w i0 := by ring
      rw [hrew]
      exact h
    exact even_iff_two_dvd.mp heven
  let pivotBit : C → Fin 2 := fun c => if pivDiv c then (0 : Fin 2) else (1 : Fin 2)
  let targetL : C → ℤ := fun c =>
    if h : pivDiv c then Classical.choose h
    else Classical.choose (hpivDiv1 c h)
  have hpiv_eq : ∀ c : C, z = sumB (bitVec c (pivotBit c)) + 2 * targetL c := by
    intro c
    dsimp [pivotBit, targetL]
    by_cases h : pivDiv c
    · rw [if_pos h, dif_pos h]
      have hq := Classical.choose_spec h
      linarith
    · rw [if_neg h, dif_neg h]
      have hq := Classical.choose_spec (hpivDiv1 c h)
      have hrew : z - rest1 c = 2 * Classical.choose (hpivDiv1 c h) := hq
      have hr1 := hrest1 c
      dsimp [rest1] at hr1
      linarith
  -- parity determines the pivot bit
  have hbit_pivot : ∀ (u : U), (∑ i : Fin r, w i * ((u i).val : ℤ)) = z →
      let c : C := fun j => bitOf u j.1
      bitOf u i0 = pivotBit c := by
    intro u hzu c
    -- bitOf u = bitVec c (bitOf u i0)
    have hbitvec : bitOf u = bitVec c (bitOf u i0) := by
      funext j
      by_cases hj : j = i0
      · subst hj; simp [bitVec]
      · simp [bitVec, c, hj]
    have heq1 : sumB (bitVec c (bitOf u i0)) + 2 * sumV (quotOf u) = z := by
      have hs := hsum_u u
      rw [hbitvec] at hs
      rw [← hs, hzu]
    have heq2 := hpiv_eq c
    have hdiff : sumB (bitVec c (bitOf u i0)) - sumB (bitVec c (pivotBit c)) =
        2 * (targetL c - sumV (quotOf u)) := by linarith
    rw [hrest_bit c (bitOf u i0), hrest_bit c (pivotBit c)] at hdiff
    have hfac : rest0 c + w i0 * ((bitOf u i0).val : ℤ) -
        (rest0 c + w i0 * ((pivotBit c).val : ℤ)) =
        w i0 * (((bitOf u i0).val : ℤ) - ((pivotBit c).val : ℤ)) := by ring
    rw [hfac] at hdiff
    have hv0 : (bitOf u i0).val = 0 ∨ (bitOf u i0).val = 1 := by
      have := (bitOf u i0).isLt; omega
    have pv0 : (pivotBit c).val = 0 ∨ (pivotBit c).val = 1 := by
      have := (pivotBit c).isLt; omega
    rcases hv0 with hb | hb <;> rcases pv0 with hp | hp
    · apply Fin.ext; omega
    · exfalso; rw [hb, hp] at hdiff
      have hwmul : w i0 * (-1) = 2 * (targetL c - sumV (quotOf u)) := by
        simpa using hdiff
      have hoddneg : Odd (w i0 * (-1)) := by
        exact Odd.mul hodd ⟨-1, by norm_num⟩
      exact odd_mul_two_ne hoddneg hwmul
    · exfalso; rw [hb, hp] at hdiff
      have hwmul : w i0 = 2 * (targetL c - sumV (quotOf u)) := by
        simpa using hdiff
      exact odd_mul_two_ne hodd hwmul
    · apply Fin.ext; omega
  -- define the injection into the sigma type
  let D := {u : U // (∑ i : Fin r, w i * ((u i).val : ℤ)) = z}
  let T := Sigma fun c : C => {v : V // sumV v = targetL c}
  have hcardD : (uintCount w (L + 1) z : ℝ) = (Fintype.card D : ℝ) := by
    unfold uintCount
    have h := FinDist.card_filter_eq_subtype
      (p := fun u : Fin r → Fin (2 ^ (L + 1)) =>
        (∑ i : Fin r, w i * ((u i).val : ℤ)) = z)
    exact_mod_cast h
  have hPhi_target : ∀ u : U,
      (∑ i : Fin r, w i * ((u i).val : ℤ)) = z →
        sumV (quotOf u) = targetL (fun j => bitOf u j.1) := by
    intro u hu
    let c : C := fun j => bitOf u j.1
    have hp : bitOf u i0 = pivotBit c := by
      have := hbit_pivot u hu
      simpa [c] using this
    have hb0 : bitOf u = bitVec c (bitOf u i0) := by
      funext j
      by_cases hj : j = i0
      · subst hj; simp [bitVec]
      · simp [bitVec, c, hj]
    have hsum := hsum_u u
    have hsum' : sumB (bitVec c (pivotBit c)) + 2 * sumV (quotOf u) = z := by
      rw [← hp, ← hb0]
      rw [← hsum, hu]
    have hpiv := hpiv_eq c
    have h2 : 2 * sumV (quotOf u) = 2 * targetL c := by linarith
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2
  let Phi : D → T := fun u =>
    ⟨fun j => bitOf u.1 j.1, ⟨quotOf u.1, hPhi_target u.1 u.2⟩⟩
  have hPhi_inj : Function.Injective Phi := by
    intro u1 u2 h
    let c1 : C := fun j => bitOf u1.1 j.1
    let c2 : C := fun j => bitOf u2.1 j.1
    have hfst : c1 = c2 := by
      have := congrArg Sigma.fst h
      simpa [Phi, c1, c2] using this
    have hsnd_heq : (⟨quotOf u1.1, hPhi_target u1.1 u1.2⟩ :
        {v : V // sumV v = targetL c1}) ≍
        (⟨quotOf u2.1, hPhi_target u2.1 u2.2⟩ :
        {v : V // sumV v = targetL c2}) := by
      have hh := h
      simp only [Phi] at hh
      exact (Sigma.mk.injEq _ _ _ _).mp hh |>.2
    have hpred : ∀ v : V, (sumV v = targetL c1) ↔ (sumV v = targetL c2) :=
      fun v => by rw [hfst]
    have hv : quotOf u1.1 = quotOf u2.1 := by
      exact (Subtype.heq_iff_coe_eq hpred).mp hsnd_heq
    have hbit : bitOf u1.1 = bitOf u2.1 := by
      funext i
      by_cases hi : i = i0
      · rw [hi]
        have hp1 := hbit_pivot u1.1 u1.2
        have hp2 := hbit_pivot u2.1 u2.2
        have hp1' : bitOf u1.1 i0 = pivotBit c1 := by simpa [c1] using hp1
        have hp2' : bitOf u2.1 i0 = pivotBit c2 := by simpa [c2] using hp2
        rw [hp1', hp2', hfst]
      · have hc := congrFun hfst ⟨i, hi⟩
        simpa [c1, c2] using hc
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hd1 := hdecomp_u u1.1 i
    have hd2 := hdecomp_u u2.1 i
    have hbval : (bitOf u1.1 i).val = (bitOf u2.1 i).val :=
      congrArg Fin.val (congrFun hbit i)
    have hqval : (quotOf u1.1 i).val = (quotOf u2.1 i).val :=
      congrArg Fin.val (congrFun hv i)
    rw [hd1, hd2, hbval, hqval]
  have hcard_le : Fintype.card D ≤ Fintype.card T :=
    Fintype.card_le_of_injective Phi hPhi_inj
  have hfiber_card : ∀ c : C,
      Fintype.card {v : V // sumV v = targetL c} = uintCount w L (targetL c) := by
    intro c
    unfold uintCount
    have h := FinDist.card_filter_eq_subtype
      (p := fun v : Fin r → Fin (2 ^ L) =>
        (∑ i : Fin r, w i * ((v i).val : ℤ)) = targetL c)
    exact h.symm
  have hCcard : Fintype.card C = 2 ^ (r - 1) := by
    dsimp [C]
    have hsub : Fintype.card {j : Fin r // j ≠ i0} = r - 1 := by
      rw [Fintype.card_subtype_compl (fun j : Fin r => j = i0)]
      have h1 : Fintype.card {j : Fin r // j = i0} = 1 := by
        exact Fintype.card_unique
      rw [h1, Fintype.card_fin]
    rw [Fintype.card_fun, Fintype.card_fin, hsub]
  have hTcard : (Fintype.card T : ℝ) ≤ (2 : ℝ) ^ (r - 1) * B := by
    have hsum : (Fintype.card T : ℝ) =
        ∑ c : C, (Fintype.card {v : V // sumV v = targetL c} : ℝ) := by
      rw [Fintype.card_sigma]
      push_cast
      rfl
    rw [hsum]
    have hfiber_le : ∀ c : C,
        (Fintype.card {v : V // sumV v = targetL c} : ℝ) ≤ B := by
      intro c
      rw [hfiber_card c]
      exact hB _
    calc
      (∑ c : C, (Fintype.card {v : V // sumV v = targetL c} : ℝ))
          ≤ ∑ _c : C, B := Finset.sum_le_sum (fun c _ => hfiber_le c)
      _ = (Fintype.card C : ℝ) * B := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp
      _ = (2 : ℝ) ^ (r - 1) * B := by
            rw [hCcard]
            norm_num
  calc
    (uintCount w (L + 1) z : ℝ) = (Fintype.card D : ℝ) := hcardD
    _ ≤ (Fintype.card T : ℝ) := by exact_mod_cast hcard_le
    _ ≤ (2 : ℝ) ^ (r - 1) * B := hTcard

lemma bit_strip_count_le {r L : ℕ} (hr : 1 ≤ r) (hL : 1 ≤ L)
    (w : Fin r → ℤ) (hw0 : ∀ i, w i ≠ 0) (hinj : Function.Injective w) (z : ℤ) :
    (uintCount w L z : ℝ) ≤
      (2 : ℝ) ^ ((r - 1) * L + 1) *
        (4 * stanleyConst / ((r : ℝ) ^ (3 / 2 : ℝ))) := by
  classical
  let Bf : ℕ → ℝ := fun n =>
    (2 : ℝ) ^ ((r - 1) * n + 1) *
      (4 * stanleyConst / ((r : ℝ) ^ (3 / 2 : ℝ)))
  have hBf_nonneg : ∀ n, 0 ≤ Bf n := by
    intro n
    dsimp [Bf]
    have hS : 0 < stanleyConst := stanleyConst_pos
    positivity
  have main : ∀ L : ℕ, 1 ≤ L → ∀ (w : Fin r → ℤ),
      (∀ i, w i ≠ 0) → Function.Injective w →
      ∀ z : ℤ, (uintCount w L z : ℝ) ≤ Bf L := by
    intro L
    induction L with
    | zero => intro h; omega
    | succ L ih =>
      intro hL w hw0 hinj z
      cases L with
      | zero =>
        have hbase := uintCount_one_le hr w hinj hw0 z
        simpa [Bf] using hbase
      | succ L0 =>
        have hprev : ∀ (w : Fin r → ℤ), (∀ i, w i ≠ 0) →
            Function.Injective w → ∀ z : ℤ,
              (uintCount w (L0 + 1) z : ℝ) ≤ Bf (L0 + 1) :=
          ih (by omega)
        have hlevel : L0 + 1 + 1 = L0 + 2 := rfl
        rcases normalize_odd_or_zero hr w hw0 hinj (L0 + 2) z with hzero | hcase
        · rw [hzero]
          simpa using hBf_nonneg (L0 + 2)
        · obtain ⟨w', z', hprops⟩ := hcase
          obtain ⟨hw'0, hrest⟩ := hprops
          obtain ⟨hw'inj, hrest2⟩ := hrest
          obtain ⟨⟨i0, hodd⟩, hcount⟩ := hrest2
          change (uintCount w (L0 + 2) z : ℝ) ≤ Bf (L0 + 2)
          rw [hcount]
          have hB : ∀ z'' : ℤ, (uintCount w' (L0 + 1) z'' : ℝ) ≤ Bf (L0 + 1) :=
            fun z'' => hprev w' hw'0 hw'inj z''
          have hoddle := odd_pivot_count_le (L := L0 + 1) w' i0 hodd z' hB
          have hpow_eq : (2 : ℝ) ^ (r - 1) * Bf (L0 + 1) = Bf (L0 + 2) := by
            let Cst : ℝ := 4 * stanleyConst / ((r : ℝ) ^ (3 / 2 : ℝ))
            have hexp : (r - 1) + ((r - 1) * (L0 + 1) + 1) =
                (r - 1) * (L0 + 2) + 1 := by ring
            calc
              (2 : ℝ) ^ (r - 1) * Bf (L0 + 1)
                  = ((2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ ((r - 1) * (L0 + 1) + 1)) *
                      Cst := by
                        dsimp [Bf, Cst]
                        ring
              _ = (2 : ℝ) ^ ((r - 1) + ((r - 1) * (L0 + 1) + 1)) * Cst := by
                        rw [← pow_add]
              _ = (2 : ℝ) ^ ((r - 1) * (L0 + 2) + 1) * Cst := by rw [hexp]
              _ = Bf (L0 + 2) := by dsimp [Bf, Cst]
          rw [← hpow_eq]
          exact hoddle
  exact main L hL w hw0 hinj z

private lemma choose_shift_identity {ℓ r : ℕ} (_hr : r ≤ ℓ) :
    (Nat.choose (ℓ + 2) (r + 2) : ℝ) * ((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) =
      (Nat.choose ℓ r : ℝ) * ((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 2 : ℕ) : ℝ) := by
  have h1 := Nat.add_one_mul_choose_eq (ℓ + 1) (r + 1)
  have h2 := Nat.add_one_mul_choose_eq ℓ r
  have h1' : ((ℓ + 2 : ℕ) : ℝ) * (Nat.choose (ℓ + 1) (r + 1) : ℝ) =
      (Nat.choose (ℓ + 2) (r + 2) : ℝ) * ((r + 2 : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2' : ((ℓ + 1 : ℕ) : ℝ) * (Nat.choose ℓ r : ℝ) =
      (Nat.choose (ℓ + 1) (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
    exact_mod_cast h2
  calc
    (Nat.choose (ℓ + 2) (r + 2) : ℝ) * ((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)
        = ((Nat.choose (ℓ + 2) (r + 2) : ℝ) * ((r + 2 : ℕ) : ℝ)) *
            ((r + 1 : ℕ) : ℝ) := by ring
    _ = (((ℓ + 2 : ℕ) : ℝ) * (Nat.choose (ℓ + 1) (r + 1) : ℝ)) *
            ((r + 1 : ℕ) : ℝ) := by rw [← h1']
    _ = ((ℓ + 2 : ℕ) : ℝ) *
          (((ℓ + 1 : ℕ) : ℝ) * (Nat.choose ℓ r : ℝ)) := by
          rw [h2']; ring
    _ = (Nat.choose ℓ r : ℝ) * ((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 2 : ℕ) : ℝ) := by ring

lemma binomial_neg_moment_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {p q : ℝ}
    (hp : 0 < p) (hpq : p + q = 1) (hq : 0 ≤ q) :
    (∑ r ∈ Finset.range (ℓ + 1),
      ((Nat.choose ℓ r : ℝ) * p ^ r * q ^ (ℓ - r)) *
        (if r = 0 then (0 : ℝ) else (r : ℝ) ^ (-(3 / 2) : ℝ))) ≤
      (6 : ℝ) ^ ((3 / 4 : ℝ)) /
        (((ℓ : ℝ) ^ (3 / 2 : ℝ)) * (p ^ (3 / 2 : ℝ))) := by
  classical
  let w : ℕ → ℝ := fun r => (Nat.choose ℓ r : ℝ) * p ^ r * q ^ (ℓ - r)
  let Y : ℕ → ℝ := fun r =>
    if r = 0 then 0 else 1 / (((r : ℝ) + 1) * ((r : ℝ) + 2))
  have hw_nonneg : ∀ r ∈ Finset.range (ℓ + 1), 0 ≤ w r := by
    intro r _
    dsimp [w]
    have hchoose : (0 : ℝ) ≤ (Nat.choose ℓ r : ℝ) := by positivity
    have hpqr : 0 ≤ p ^ r * q ^ (ℓ - r) := by positivity
    positivity
  have hw_sum : (∑ r ∈ Finset.range (ℓ + 1), w r) = 1 := by
    have h := add_pow p q ℓ
    rw [hpq, one_pow] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro r _
    dsimp [w]
    ring
  have hY_nonneg : ∀ r ∈ Finset.range (ℓ + 1), 0 ≤ Y r := by
    intro r _
    dsimp [Y]
    split_ifs with hr
    · exact le_rfl
    · have hrpos : 0 < (r : ℝ) := by
        have : 0 < r := Nat.pos_of_ne_zero hr
        exact_mod_cast this
      positivity
  have hJ := (Real.concaveOn_rpow (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      (show (3 / 4 : ℝ) ≤ 1 by norm_num)).le_map_sum
    (t := Finset.range (ℓ + 1)) (w := w) (p := Y)
    (h₀ := hw_nonneg) (h₁ := hw_sum)
    (hmem := fun r hr => Set.mem_Ici.mpr (hY_nonneg r hr))
  have hJ' : (∑ r ∈ Finset.range (ℓ + 1), w r * (Y r) ^ (3 / 4 : ℝ)) ≤
      (∑ r ∈ Finset.range (ℓ + 1), w r * Y r) ^ (3 / 4 : ℝ) := by
    simpa [smul_eq_mul] using hJ
  -- bound the weighted average of Y
  have hEY_le : (∑ r ∈ Finset.range (ℓ + 1), w r * Y r) ≤
      1 / ((ℓ : ℝ) ^ 2 * p ^ 2) := by
    have hY_le : ∀ r ∈ Finset.range (ℓ + 1),
        Y r ≤ 1 / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
      intro r _
      dsimp [Y]
      split_ifs with hr
      · positivity
      · exact le_rfl
    have hEY_le1 : (∑ r ∈ Finset.range (ℓ + 1), w r * Y r) ≤
        ∑ r ∈ Finset.range (ℓ + 1),
          w r * (1 / (((r : ℝ) + 1) * ((r : ℝ) + 2))) := by
      apply Finset.sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_left (hY_le r hr) (hw_nonneg r hr)
    have hterm : ∀ r ∈ Finset.range (ℓ + 1),
        w r * (1 / (((r : ℝ) + 1) * ((r : ℝ) + 2))) =
          ((Nat.choose (ℓ + 2) (r + 2) : ℝ) * p ^ (r + 2) * q ^ (ℓ - r)) /
            (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) * p ^ 2) := by
      intro r hr
      have hrle : r ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hc := choose_shift_identity hrle
      have hc' : (Nat.choose ℓ r : ℝ) * (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) =
          (Nat.choose (ℓ + 2) (r + 2) : ℝ) * (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
        simpa [mul_assoc] using hc.symm
      have hpne : p ≠ 0 := ne_of_gt hp
      have hden1 : (((r : ℝ) + 1) * ((r : ℝ) + 2)) ≠ 0 := by positivity
      have hden2 : (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) * p ^ 2) ≠ 0 := by positivity
      have hDrpos : 0 < (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by positivity
      have hchoose_eq : (Nat.choose (ℓ + 2) (r + 2) : ℝ) =
          ((Nat.choose ℓ r : ℝ) * (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2))) /
            (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
        rw [eq_div_iff (ne_of_gt hDrpos)]
        linarith [hc']
      dsimp [w]
      rw [hchoose_eq]
      rw [pow_add p r 2]
      field_simp [hden1, hden2, hpne]
    have hsum_terms : (∑ r ∈ Finset.range (ℓ + 1),
          w r * (1 / (((r : ℝ) + 1) * ((r : ℝ) + 2)))) =
        (∑ r ∈ Finset.range (ℓ + 1),
          (Nat.choose (ℓ + 2) (r + 2) : ℝ) * p ^ (r + 2) * q ^ (ℓ - r)) /
          (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) * p ^ 2) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_div]
    have hnum_le : (∑ r ∈ Finset.range (ℓ + 1),
          (Nat.choose (ℓ + 2) (r + 2) : ℝ) * p ^ (r + 2) * q ^ (ℓ - r)) ≤ 1 := by
      have hfull := add_pow p q (ℓ + 2)
      rw [hpq, one_pow] at hfull
      rw [hfull]
      have hsplit := Finset.sum_range_add
        (fun j : ℕ => p ^ j * q ^ (ℓ + 2 - j) * (Nat.choose (ℓ + 2) j : ℝ))
        2 (ℓ + 1)
      rw [show 2 + (ℓ + 1) = ℓ + 3 by omega] at hsplit
      rw [hsplit]
      have hnonneg : 0 ≤ ∑ j ∈ Finset.range 2,
          p ^ j * q ^ (ℓ + 2 - j) * (Nat.choose (ℓ + 2) j : ℝ) := by
        apply Finset.sum_nonneg
        intro j _
        positivity
      have hsum_eq : (∑ r ∈ Finset.range (ℓ + 1),
            (Nat.choose (ℓ + 2) (r + 2) : ℝ) * p ^ (r + 2) * q ^ (ℓ - r)) =
          ∑ k ∈ Finset.range (ℓ + 1),
            p ^ (2 + k) * q ^ (ℓ + 2 - (2 + k)) *
              (Nat.choose (ℓ + 2) (2 + k) : ℝ) := by
        apply Finset.sum_congr rfl
        intro r _
        have hexp : ℓ + 2 - (2 + r) = ℓ - r := by omega
        rw [hexp, show 2 + r = r + 2 by omega]
        ring
      rw [hsum_eq]
      linarith
    have hstep1 : (∑ r ∈ Finset.range (ℓ + 1),
          w r * (1 / (((r : ℝ) + 1) * ((r : ℝ) + 2)))) ≤
        1 / (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) * p ^ 2) := by
      rw [hsum_terms]
      exact div_le_div_of_nonneg_right hnum_le (by positivity)
    have hstep2 : 1 / (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) * p ^ 2) ≤
        1 / ((ℓ : ℝ) ^ 2 * p ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      nlinarith [sq_nonneg (p : ℝ), sq_nonneg (ℓ : ℝ)]
    exact le_trans hEY_le1 (le_trans hstep1 hstep2)
  -- pointwise comparison of negative powers
  have hpoint : ∀ r ∈ Finset.range (ℓ + 1),
      w r * (if r = 0 then (0 : ℝ) else (r : ℝ) ^ (-(3 / 2) : ℝ)) ≤
        (6 : ℝ) ^ ((3 / 4 : ℝ)) * (w r * (Y r) ^ (3 / 4 : ℝ)) := by
    intro r hr
    by_cases h0 : r = 0
    · subst r
      simp [Y, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
    · have hrposN : 0 < r := Nat.pos_of_ne_zero h0
      have hrpos : 0 < (r : ℝ) := by exact_mod_cast hrposN
      have hrpow_neg : (r : ℝ) ^ (-(2 : ℝ)) = 1 / (r : ℝ) ^ 2 := by
        rw [show (-(2 : ℝ)) = -(2 : ℝ) from rfl, Real.rpow_neg (le_of_lt hrpos) (2 : ℝ)]
        rw [show ((r : ℝ) ^ (2 : ℝ)) = (r : ℝ) ^ 2 from by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
        exact (one_div ((r : ℝ) ^ 2)).symm
      have hY_eq : Y r = 1 / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
        dsimp [Y]
        rw [if_neg h0]
      have hrpow2_le : (r : ℝ) ^ (-(2 : ℝ)) ≤ 6 * Y r := by
        rw [hrpow_neg, hY_eq, mul_one_div]
        rw [div_le_div_iff₀ (pow_pos hrpos 2) (by positivity)]
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
        nlinarith
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hrpos) _) hrpow2_le
        (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have hleft : ((r : ℝ) ^ (-(2 : ℝ))) ^ (3 / 4 : ℝ) =
          (r : ℝ) ^ (-(3 / 2) : ℝ) := by
        rw [← Real.rpow_mul (le_of_lt hrpos)]
        norm_num
      have hright : (6 * Y r) ^ (3 / 4 : ℝ) =
          (6 : ℝ) ^ ((3 / 4 : ℝ)) * (Y r) ^ (3 / 4 : ℝ) := by
        exact Real.mul_rpow (by norm_num) (hY_nonneg r hr)
      rw [hleft, hright] at hpow
      have hwr_nonneg : 0 ≤ w r := hw_nonneg r hr
      have h1 := mul_le_mul_of_nonneg_left hpow hwr_nonneg
      calc
        w r * (if r = 0 then (0 : ℝ) else (r : ℝ) ^ (-(3 / 2) : ℝ))
            = w r * (r : ℝ) ^ (-(3 / 2) : ℝ) := by rw [if_neg h0]
        _ ≤ w r * ((6 : ℝ) ^ ((3 / 4 : ℝ)) * (Y r) ^ (3 / 4 : ℝ)) := h1
        _ = (6 : ℝ) ^ ((3 / 4 : ℝ)) * (w r * (Y r) ^ (3 / 4 : ℝ)) := by ring
  have hsum_le : (∑ r ∈ Finset.range (ℓ + 1),
        w r * (if r = 0 then (0 : ℝ) else (r : ℝ) ^ (-(3 / 2) : ℝ))) ≤
      (6 : ℝ) ^ ((3 / 4 : ℝ)) *
        (∑ r ∈ Finset.range (ℓ + 1), w r * (Y r) ^ (3 / 4 : ℝ)) := by
    calc
      (∑ r ∈ Finset.range (ℓ + 1),
          w r * (if r = 0 then (0 : ℝ) else (r : ℝ) ^ (-(3 / 2) : ℝ)))
          ≤ ∑ r ∈ Finset.range (ℓ + 1),
              (6 : ℝ) ^ ((3 / 4 : ℝ)) * (w r * (Y r) ^ (3 / 4 : ℝ)) :=
            Finset.sum_le_sum hpoint
      _ = (6 : ℝ) ^ ((3 / 4 : ℝ)) *
            (∑ r ∈ Finset.range (ℓ + 1), w r * (Y r) ^ (3 / 4 : ℝ)) := by
            rw [Finset.mul_sum]
  have hEY_nonneg : 0 ≤ ∑ r ∈ Finset.range (ℓ + 1), w r * Y r := by
    apply Finset.sum_nonneg
    intro r hr
    exact mul_nonneg (hw_nonneg r hr) (hY_nonneg r hr)
  have hYpow_le : (∑ r ∈ Finset.range (ℓ + 1), w r * (Y r) ^ (3 / 4 : ℝ)) ≤
      (1 / ((ℓ : ℝ) ^ 2 * p ^ 2)) ^ (3 / 4 : ℝ) := by
    exact le_trans hJ' (Real.rpow_le_rpow hEY_nonneg hEY_le (by norm_num))
  have hℓpos : 0 < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hpow_algebra : (1 / ((ℓ : ℝ) ^ 2 * p ^ 2)) ^ (3 / 4 : ℝ) =
      1 / ((ℓ : ℝ) ^ (3 / 2 : ℝ) * p ^ (3 / 2 : ℝ)) := by
    have hden_nonneg : 0 ≤ (ℓ : ℝ) ^ 2 * p ^ 2 := by positivity
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) hden_nonneg (3 / 4 : ℝ)]
    rw [Real.one_rpow]
    have hmul : ((ℓ : ℝ) ^ 2 * p ^ 2) ^ (3 / 4 : ℝ) =
        ((ℓ : ℝ) ^ 2) ^ (3 / 4 : ℝ) * (p ^ 2) ^ (3 / 4 : ℝ) :=
      Real.mul_rpow (by positivity) (by positivity)
    rw [hmul]
    have h1 : ((ℓ : ℝ) ^ 2) ^ (3 / 4 : ℝ) = (ℓ : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (ℓ : ℝ) 2]
      rw [← Real.rpow_mul (le_of_lt hℓpos)]
      norm_num
    have h2 : (p ^ 2) ^ (3 / 4 : ℝ) = p ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast p 2]
      rw [← Real.rpow_mul (le_of_lt hp)]
      norm_num
    rw [h1, h2]
  calc
    (∑ r ∈ Finset.range (ℓ + 1),
        w r * (if r = 0 then (0 : ℝ) else (r : ℝ) ^ (-(3 / 2) : ℝ)))
        ≤ (6 : ℝ) ^ ((3 / 4 : ℝ)) *
            (∑ r ∈ Finset.range (ℓ + 1), w r * (Y r) ^ (3 / 4 : ℝ)) := hsum_le
    _ ≤ (6 : ℝ) ^ ((3 / 4 : ℝ)) *
          (1 / ((ℓ : ℝ) ^ (3 / 2 : ℝ) * p ^ (3 / 2 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
          rw [← hpow_algebra]
          exact hYpow_le
    _ = (6 : ℝ) ^ ((3 / 4 : ℝ)) /
          (((ℓ : ℝ) ^ (3 / 2 : ℝ)) * (p ^ (3 / 2 : ℝ))) := by ring

def intIidCount (n : ℕ) {ℓ : ℕ} (w : Fin ℓ → ℤ) (y : ℤ) : ℕ :=
  (Finset.univ.filter fun u : Fin ℓ → Fin n =>
    ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)).card

def intIidProb (n : ℕ) {ℓ : ℕ} (w : Fin ℓ → ℤ) (y : ℤ) : ℝ :=
  (intIidCount n w y : ℝ) / ((n : ℝ) ^ ℓ)

noncomputable def coordMultiset {n ℓ : ℕ} (v : Fin ℓ → ℝ)
    (u : Fin ℓ → Fin n) : Multiset ℝ :=
  ∑ i : Fin ℓ, Multiset.replicate (u i).val (v i)

lemma coordMultiset_card {n ℓ : ℕ} (v : Fin ℓ → ℝ) (u : Fin ℓ → Fin n) :
    (coordMultiset v u).card = ∑ i : Fin ℓ, (u i).val := by
  unfold coordMultiset
  rw [Multiset.card_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Multiset.card_replicate _ _

lemma coordMultiset_sum {n ℓ : ℕ} (v : Fin ℓ → ℝ) (u : Fin ℓ → Fin n) :
    (coordMultiset v u).sum = ∑ i : Fin ℓ, (u i).val * v i := by
  classical
  let sumHom : Multiset ℝ →+ ℝ :=
    { toFun := Multiset.sum
      map_zero' := by simp [Multiset.sum_zero]
      map_add' := fun s t => Multiset.sum_add s t }
  unfold coordMultiset
  have h := map_sum sumHom
    (fun i : Fin ℓ => Multiset.replicate (u i).val (v i)) Finset.univ
  rw [show (∑ i : Fin ℓ, Multiset.replicate (u i).val (v i)).sum =
      sumHom (∑ i : Fin ℓ, Multiset.replicate (u i).val (v i)) from rfl]
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  change Multiset.sum (Multiset.replicate (u i).val (v i)) = (u i).val * v i
  simp [Multiset.sum_replicate, nsmul_eq_mul]

lemma coordMultiset_mem {n ℓ : ℕ} (v : Fin ℓ → ℝ) (u : Fin ℓ → Fin n)
    {x : ℝ} (hx : x ∈ coordMultiset v u) : x ∈ insert 0 (Finset.univ.image v) := by
  unfold coordMultiset at hx
  rw [Multiset.mem_sum] at hx
  rcases hx with ⟨i, _, hi⟩
  rw [Multiset.mem_replicate] at hi
  rw [hi.2]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

lemma coordMultiset_map_sum {n ℓ : ℕ} (φ : ℝ → ℤ) (v : Fin ℓ → ℝ)
    (u : Fin ℓ → Fin n) :
    ((coordMultiset v u).map φ).sum =
      ∑ i : Fin ℓ, φ (v i) * ((u i).val : ℤ) := by
  classical
  let sumHom : Multiset ℤ →+ ℤ :=
    { toFun := Multiset.sum
      map_zero' := by simp [Multiset.sum_zero]
      map_add' := fun s t => Multiset.sum_add s t }
  let mapHom : Multiset ℝ →+ Multiset ℤ :=
    { toFun := Multiset.map φ
      map_zero' := by simp
      map_add' := fun s t => Multiset.map_add φ s t }
  let f : Multiset ℝ →+ ℤ := sumHom.comp mapHom
  unfold coordMultiset
  have h := map_sum f
    (fun i : Fin ℓ => Multiset.replicate (u i).val (v i)) Finset.univ
  change f (∑ i : Fin ℓ, Multiset.replicate (u i).val (v i)) = _
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  change ((Multiset.replicate (u i).val (v i)).map φ).sum = _
  simp [Multiset.map_replicate, Multiset.sum_replicate]
  ring

lemma freiman_reduce_iid {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ)
    (v : Fin ℓ → ℝ) (hinj : Function.Injective v) (hv0 : ∀ i, v i ≠ 0) :
    ∃ w : Fin ℓ → ℤ, (∀ i, w i ≠ 0) ∧ Function.Injective w ∧
      ∀ x : ℝ, (∃ u0 : Fin ℓ → Fin n, (∑ i : Fin ℓ, v i * ((u0 i).val : ℝ)) = x) →
        ∃ y : ℤ, intIidCount n w y =
          (Finset.univ.filter fun u : Fin ℓ → Fin n =>
            (∑ i : Fin ℓ, v i * ((u i).val : ℝ)) = x).card := by
  classical
  let V : Finset ℝ := insert 0 (Finset.univ.image v)
  let K : ℕ := ℓ * (n - 1)
  obtain ⟨φ, hφ0, hφeq⟩ := tao_vu_freiman_iso_Z V K
  let w : Fin ℓ → ℤ := fun i => φ (v i)
  have hvKmem : ∀ i, v i ∈ V := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have h0V : (0 : ℝ) ∈ V := Finset.mem_insert_self _ _
  have hcard_le : ∀ u : Fin ℓ → Fin n, (coordMultiset v u).card ≤ K := by
    intro u
    rw [coordMultiset_card]
    have hterm : ∀ i : Fin ℓ, (u i).val ≤ n - 1 := by
      intro i
      have := (u i).isLt
      omega
    calc
      (∑ i : Fin ℓ, (u i).val) ≤ ∑ _i : Fin ℓ, (n - 1) :=
        Finset.sum_le_sum (fun i _ => hterm i)
      _ = ℓ * (n - 1) := by simp
      _ = K := rfl
  have hKpos : 1 ≤ K := by
    dsimp [K]
    have hn1 : 1 ≤ n - 1 := by omega
    calc
      1 = 1 * 1 := by norm_num
      _ ≤ ℓ * (n - 1) := Nat.mul_le_mul hℓ hn1
  have hwinj : Function.Injective w := by
    intro i j h
    have hmem1 : ∀ x ∈ ({v i} : Multiset ℝ), x ∈ V := by
      intro x hx
      rw [Multiset.mem_singleton] at hx
      subst hx
      exact hvKmem i
    have hmem2 : ∀ x ∈ ({v j} : Multiset ℝ), x ∈ V := by
      intro x hx
      rw [Multiset.mem_singleton] at hx
      subst hx
      exact hvKmem j
    have hc1 : ({v i} : Multiset ℝ).card ≤ K := by
      rw [Multiset.card_singleton]
      exact hKpos
    have hc2 : ({v j} : Multiset ℝ).card ≤ K := by
      rw [Multiset.card_singleton]
      exact hKpos
    have hiff := hφeq {v i} {v j} hmem1 hmem2 hc1 hc2
    have hmapped : (({v i} : Multiset ℝ).map φ).sum =
        (({v j} : Multiset ℝ).map φ).sum := by
      simp [w] at h
      simpa using h
    have hsum : ({v i} : Multiset ℝ).sum = ({v j} : Multiset ℝ).sum :=
      hiff.mpr hmapped
    exact hinj (by simpa using hsum)
  have hw0 : ∀ i, w i ≠ 0 := by
    intro i h
    have hmem1 : ∀ x ∈ ({v i} : Multiset ℝ), x ∈ V := by
      intro x hx
      rw [Multiset.mem_singleton] at hx
      subst hx
      exact hvKmem i
    have hmem2 : ∀ x ∈ ({0} : Multiset ℝ), x ∈ V := by
      intro x hx
      rw [Multiset.mem_singleton] at hx
      subst hx
      exact h0V
    have hc1 : ({v i} : Multiset ℝ).card ≤ K := by
      rw [Multiset.card_singleton]
      exact hKpos
    have hc2 : ({0} : Multiset ℝ).card ≤ K := by
      rw [Multiset.card_singleton]
      exact hKpos
    have hiff := hφeq {v i} {0} hmem1 hmem2 hc1 hc2
    have hmapped : (({v i} : Multiset ℝ).map φ).sum =
        (({0} : Multiset ℝ).map φ).sum := by
      simp [w, hφ0] at h ⊢
      simpa using h
    have hsum : ({v i} : Multiset ℝ).sum = ({0} : Multiset ℝ).sum :=
      hiff.mpr hmapped
    have hvi : v i = 0 := by simpa using hsum
    exact hv0 i hvi
  refine ⟨w, hw0, hwinj, ?_⟩
  intro x hx
  rcases hx with ⟨u0, hu0⟩
  let y : ℤ := ∑ i : Fin ℓ, w i * ((u0 i).val : ℤ)
  refine ⟨y, ?_⟩
  have hsum' : ∀ u : Fin ℓ → Fin n,
      (coordMultiset v u).sum = ∑ i : Fin ℓ, v i * ((u i).val : ℝ) := by
    intro u
    rw [coordMultiset_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hmap' : ∀ u : Fin ℓ → Fin n,
      ((coordMultiset v u).map φ).sum =
        ∑ i : Fin ℓ, w i * ((u i).val : ℤ) := by
    intro u
    rw [coordMultiset_map_sum]
  have hcond : ∀ u : Fin ℓ → Fin n,
      ((∑ i : Fin ℓ, v i * ((u i).val : ℝ)) = x) ↔
        ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y) := by
    intro u
    have hsumu := hsum' u
    have hmapi := hmap' u
    have hiff := hφeq (coordMultiset v u) (coordMultiset v u0)
      (fun z hz => coordMultiset_mem v u hz)
      (fun z hz => coordMultiset_mem v u0 hz)
      (hcard_le u) (hcard_le u0)
    have hx_eq : x = (coordMultiset v u0).sum := by
      rw [hsum' u0, hu0]
    have hy_eq : y = ((coordMultiset v u0).map φ).sum := by
      dsimp [y]
      rw [hmap' u0]
    rw [hx_eq, hy_eq, ← hsumu, ← hmapi]
    exact hiff
  change (Finset.univ.filter fun u : Fin ℓ → Fin n =>
      ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)).card =
    (Finset.univ.filter fun u : Fin ℓ → Fin n =>
      ((∑ i : Fin ℓ, v i * ((u i).val : ℝ)) = x)).card
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (hcond u).symm

def lowSetOf (n B ℓ : ℕ) (u : Fin ℓ → Fin n) : Finset (Fin ℓ) :=
  Finset.univ.filter fun i => (u i).val < B

private lemma count_fixed_lowSet_le {n B n' ℓ L : ℕ}
    (hBeq : B = 2 ^ L) (hnEq : n = B + n') (hL : 1 ≤ L)
    (J : Finset (Fin ℓ)) (hJ : J.Nonempty)
    (w : Fin ℓ → ℤ) (hw0 : ∀ i, w i ≠ 0) (hinj : Function.Injective w) (y : ℤ) :
    ((Finset.univ.filter fun u : Fin ℓ → Fin n =>
        lowSetOf n B ℓ u = J ∧
          ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)).card : ℝ) ≤
      ((n' : ℝ) ^ (ℓ - J.card)) *
        ((2 : ℝ) ^ ((J.card - 1) * L + 1) *
          (4 * stanleyConst / ((J.card : ℝ) ^ (3 / 2 : ℝ)))) := by
  classical
  have hJcard : 1 ≤ J.card := Finset.card_pos.mpr hJ
  let A := {i : Fin ℓ // i ∈ J}
  let C := {i : Fin ℓ // i ∉ J}
  letI : Fintype A := Subtype.fintype (fun i : Fin ℓ => i ∈ J)
  letI : Fintype C := Subtype.fintype (fun i : Fin ℓ => i ∉ J)
  let eJ : A ≃ Fin J.card := J.equivFin
  let wJ : Fin J.card → ℤ := fun k => w (eJ.symm k).1
  have hwJ0 : ∀ k, wJ k ≠ 0 := fun k => hw0 _
  have hwJinj : Function.Injective wJ := by
    intro k1 k2 h
    have hval : (eJ.symm k1).1 = (eJ.symm k2).1 := hinj h
    have hsub : eJ.symm k1 = eJ.symm k2 := Subtype.ext hval
    exact eJ.symm.injective hsub
  have hBpos : 0 < B := by
    rw [hBeq]
    positivity
  let targetA : (C → Fin n') → ℤ := fun o =>
    y - ∑ i : C, w i.1 * ((B : ℤ) + ((o i).val : ℤ))
  let insideSum : (A → Fin B) → ℤ := fun a =>
    ∑ i : A, w i.1 * ((a i).val : ℤ)
  have hinside_card : ∀ z : ℤ,
      Fintype.card {a : A → Fin B // insideSum a = z} = uintCount wJ L z := by
    intro z
    let E : (A → Fin B) ≃ (Fin J.card → Fin B) :=
      Equiv.arrowCongr eJ (Equiv.refl (Fin B))
    have hE_sum : ∀ a : A → Fin B,
        (∑ k : Fin J.card, wJ k * ((E a k).val : ℤ)) = insideSum a := by
      intro a
      dsimp [wJ, insideSum]
      rw [← Equiv.sum_comp eJ.symm
        (fun i : A => w i.1 * ((a i).val : ℤ))]
      apply Finset.sum_congr rfl
      intro k _
      simp [E]
    have hfilt : (Finset.univ.filter fun a : A → Fin B => insideSum a = z).card =
        (Finset.univ.filter fun g : Fin J.card → Fin B =>
          (∑ k : Fin J.card, wJ k * ((g k).val : ℤ)) = z).card := by
      rw [FinDist.card_filter_eq_subtype, FinDist.card_filter_eq_subtype]
      apply Fintype.card_congr
      exact Equiv.subtypeEquiv E (fun a => by rw [hE_sum a])
    unfold uintCount
    rw [← hBeq]
    calc
      Fintype.card {a : A → Fin B // insideSum a = z}
          = (Finset.univ.filter fun a : A → Fin B => insideSum a = z).card :=
            (FinDist.card_filter_eq_subtype
              (p := fun a : A → Fin B => insideSum a = z)).symm
      _ = (Finset.univ.filter fun g : Fin J.card → Fin B =>
            (∑ k : Fin J.card, wJ k * ((g k).val : ℤ)) = z).card := hfilt
  let D := {u : Fin ℓ → Fin n //
    lowSetOf n B ℓ u = J ∧ ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)}
  let T := Sigma fun o : C → Fin n' => {a : A → Fin B // insideSum a = targetA o}
  have hDcard : ((Finset.univ.filter fun u : Fin ℓ → Fin n =>
        lowSetOf n B ℓ u = J ∧
          ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)).card : ℝ) =
      (Fintype.card D : ℝ) := by
    have h := FinDist.card_filter_eq_subtype
      (p := fun u : Fin ℓ → Fin n =>
        lowSetOf n B ℓ u = J ∧ ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y))
    exact_mod_cast h
  have hPhi_inj : ∃ Phi : D → T, Function.Injective Phi := by
    let oOf : D → (C → Fin n') := fun u i =>
      ⟨(u.1 i.1).val - B, by
        have hlow : lowSetOf n B ℓ u.1 = J := u.2.1
        have hnot : (u.1 i.1).val < B → False := by
          intro hlt
          have hmem : i.1 ∈ lowSetOf n B ℓ u.1 := by
            simp [lowSetOf, hlt]
          rw [hlow] at hmem
          exact i.2 hmem
        have hge : B ≤ (u.1 i.1).val := Nat.le_of_not_gt hnot
        have hltn : (u.1 i.1).val < n := (u.1 i.1).isLt
        omega⟩
    let aOf : D → (A → Fin B) := fun u i =>
      ⟨(u.1 i.1).val, by
        have hlow : lowSetOf n B ℓ u.1 = J := u.2.1
        have hmem : i.1 ∈ lowSetOf n B ℓ u.1 := by
          rw [hlow]
          exact i.2
        simpa [lowSetOf] using hmem⟩
    have htarget : ∀ u : D, insideSum (aOf u) = targetA (oOf u) := by
      intro u
      have hsplit : (∑ i : A, w i.1 * ((u.1 i.1).val : ℤ)) +
          (∑ i : C, w i.1 * ((u.1 i.1).val : ℤ)) =
          ∑ i : Fin ℓ, w i * ((u.1 i).val : ℤ) :=
        Fintype.sum_subtype_add_sum_subtype
          (fun i : Fin ℓ => i ∈ J)
          (fun i : Fin ℓ => w i * ((u.1 i).val : ℤ))
      have hA : (∑ i : A, w i.1 * ((u.1 i.1).val : ℤ)) = insideSum (aOf u) := rfl
      have hC : (∑ i : C, w i.1 * ((u.1 i.1).val : ℤ)) =
          ∑ i : C, w i.1 * ((B : ℤ) + ((oOf u i).val : ℤ)) := by
        apply Finset.sum_congr rfl
        intro i _
        have hlow : lowSetOf n B ℓ u.1 = J := u.2.1
        have hnot : (u.1 i.1).val < B → False := by
          intro hlt
          have hmem : i.1 ∈ lowSetOf n B ℓ u.1 := by simp [lowSetOf, hlt]
          rw [hlow] at hmem
          exact i.2 hmem
        have hge : B ≤ (u.1 i.1).val := Nat.le_of_not_gt hnot
        have hval_nat : (u.1 i.1).val = B + (oOf u i).val := by
          dsimp [oOf]
          omega
        have hval_int : ((u.1 i.1).val : ℤ) =
            (B : ℤ) + ((oOf u i).val : ℤ) := by
          exact_mod_cast hval_nat
        rw [hval_int]
      have hsum := u.2.2
      rw [← hsplit] at hsum
      rw [hC] at hsum
      dsimp [insideSum, targetA] at hA ⊢
      rw [← hA]
      exact (eq_sub_iff_add_eq).mpr hsum
    let Phi : D → T := fun u =>
      ⟨oOf u, ⟨aOf u, htarget u⟩⟩
    refine ⟨Phi, ?_⟩
    intro u1 u2 h
    have hO : oOf u1 = oOf u2 := by
      have := congrArg Sigma.fst h
      simpa [Phi] using this
    have hAheq : (⟨aOf u1, htarget u1⟩ :
        {a : A → Fin B // insideSum a = targetA (oOf u1)}) ≍
        (⟨aOf u2, htarget u2⟩ :
        {a : A → Fin B // insideSum a = targetA (oOf u2)}) := by
      have hh := h
      simp only [Phi] at hh
      exact (Sigma.mk.injEq _ _ _ _).mp hh |>.2
    have hpred : ∀ a : A → Fin B,
        (insideSum a = targetA (oOf u1)) ↔ (insideSum a = targetA (oOf u2)) :=
      fun a => by rw [hO]
    have hA : aOf u1 = aOf u2 := (Subtype.heq_iff_coe_eq hpred).mp hAheq
    apply Subtype.ext
    funext i
    apply Fin.ext
    by_cases hi : i ∈ J
    · have h1 := congrFun hA ⟨i, hi⟩
      have hv := congrArg Fin.val h1
      simpa [aOf] using hv
    · have h1 := congrFun hO ⟨i, hi⟩
      have hv := congrArg Fin.val h1
      have hlow1 : lowSetOf n B ℓ u1.1 = J := u1.2.1
      have hlow2 : lowSetOf n B ℓ u2.1 = J := u2.2.1
      have hge1 : B ≤ (u1.1 i).val := by
        by_contra hnot
        have hlt : (u1.1 i).val < B := Nat.lt_of_not_ge hnot
        have hmem : i ∈ lowSetOf n B ℓ u1.1 := by simp [lowSetOf, hlt]
        rw [hlow1] at hmem
        exact hi hmem
      have hge2 : B ≤ (u2.1 i).val := by
        by_contra hnot
        have hlt : (u2.1 i).val < B := Nat.lt_of_not_ge hnot
        have hmem : i ∈ lowSetOf n B ℓ u2.1 := by simp [lowSetOf, hlt]
        rw [hlow2] at hmem
        exact hi hmem
      have hu1 : (u1.1 i).val = B + (oOf u1 ⟨i, hi⟩).val := by
        dsimp [oOf]
        omega
      have hu2 : (u2.1 i).val = B + (oOf u2 ⟨i, hi⟩).val := by
        dsimp [oOf]
        omega
      rw [hu1, hu2, hv]
  rcases hPhi_inj with ⟨Phi, hPhi_inj⟩
  have hcard_le : Fintype.card D ≤ Fintype.card T :=
    Fintype.card_le_of_injective Phi hPhi_inj
  have hCcard : Fintype.card C = ℓ - J.card := by
    rw [Fintype.card_subtype_compl (fun i : Fin ℓ => i ∈ J)]
    have hJc : Fintype.card {i : Fin ℓ // i ∈ J} = J.card := by
      rw [Fintype.card_subtype]
      simp
    rw [hJc, Fintype.card_fin]
  have hTcard : (Fintype.card T : ℝ) ≤
      (n' : ℝ) ^ (ℓ - J.card) *
        ((2 : ℝ) ^ ((J.card - 1) * L + 1) *
          (4 * stanleyConst / ((J.card : ℝ) ^ (3 / 2 : ℝ)))) := by
    have hsum : (Fintype.card T : ℝ) =
        ∑ o : C → Fin n',
          (Fintype.card {a : A → Fin B // insideSum a = targetA o} : ℝ) := by
      rw [Fintype.card_sigma]
      push_cast
      rfl
    rw [hsum]
    have hbound : ∀ o : C → Fin n',
        (Fintype.card {a : A → Fin B // insideSum a = targetA o} : ℝ) ≤
          (2 : ℝ) ^ ((J.card - 1) * L + 1) *
            (4 * stanleyConst / ((J.card : ℝ) ^ (3 / 2 : ℝ))) := by
      intro o
      rw [hinside_card (targetA o)]
      exact bit_strip_count_le hJcard hL wJ hwJ0 hwJinj (targetA o)
    calc
      (∑ o : C → Fin n',
          (Fintype.card {a : A → Fin B // insideSum a = targetA o} : ℝ))
          ≤ ∑ _o : C → Fin n',
              ((2 : ℝ) ^ ((J.card - 1) * L + 1) *
                (4 * stanleyConst / ((J.card : ℝ) ^ (3 / 2 : ℝ)))) :=
            Finset.sum_le_sum (fun o _ => hbound o)
      _ = (Fintype.card (C → Fin n') : ℝ) *
            ((2 : ℝ) ^ ((J.card - 1) * L + 1) *
              (4 * stanleyConst / ((J.card : ℝ) ^ (3 / 2 : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp
      _ = (n' : ℝ) ^ (ℓ - J.card) *
            ((2 : ℝ) ^ ((J.card - 1) * L + 1) *
              (4 * stanleyConst / ((J.card : ℝ) ^ (3 / 2 : ℝ)))) := by
            congr 1
            rw [Fintype.card_fun, Fintype.card_fin, hCcard]
            rw [Nat.cast_pow]
  calc
    ((Finset.univ.filter fun u : Fin ℓ → Fin n =>
        lowSetOf n B ℓ u = J ∧
          ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)).card : ℝ)
        = (Fintype.card D : ℝ) := hDcard
    _ ≤ (Fintype.card T : ℝ) := by exact_mod_cast hcard_le
    _ ≤ _ := hTcard

private lemma count_lowSet_empty_eq {n B n' ℓ : ℕ} (hnEq : n = B + n')
    (w : Fin ℓ → ℤ) (y : ℤ) :
    (Finset.univ.filter fun u : Fin ℓ → Fin n =>
      lowSetOf n B ℓ u = ∅ ∧
        ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)).card =
      intIidCount n' w (y - (B : ℤ) * ∑ i : Fin ℓ, w i) := by
  classical
  let y' : ℤ := y - (B : ℤ) * ∑ i : Fin ℓ, w i
  let D0 := {u : Fin ℓ → Fin n //
    lowSetOf n B ℓ u = ∅ ∧ ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)}
  let D' := {v : Fin ℓ → Fin n' //
    (∑ i : Fin ℓ, w i * ((v i).val : ℤ)) = y'}
  have hcard0 : (Finset.univ.filter fun u : Fin ℓ → Fin n =>
        lowSetOf n B ℓ u = ∅ ∧
          ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)).card =
      Fintype.card D0 := by
    exact FinDist.card_filter_eq_subtype
      (p := fun u : Fin ℓ → Fin n =>
        lowSetOf n B ℓ u = ∅ ∧ ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y))
  have hcard' : (Finset.univ.filter fun v : Fin ℓ → Fin n' =>
        (∑ i : Fin ℓ, w i * ((v i).val : ℤ)) = y').card =
      Fintype.card D' := by
    exact FinDist.card_filter_eq_subtype
      (p := fun v : Fin ℓ → Fin n' =>
        (∑ i : Fin ℓ, w i * ((v i).val : ℤ)) = y')
  have hge : ∀ (u : D0) (i : Fin ℓ), B ≤ (u.1 i).val := by
    intro u i
    by_contra hnot
    have hlt : (u.1 i).val < B := Nat.lt_of_not_ge hnot
    have hmem : i ∈ lowSetOf n B ℓ u.1 := by simp [lowSetOf, hlt]
    rw [u.2.1] at hmem
    simp at hmem
  have hsum_shift : ∀ (u : D0) (g : Fin ℓ → ℕ),
      (∀ i, (u.1 i).val = B + g i) →
      (∑ i : Fin ℓ, w i * ((u.1 i).val : ℤ)) =
        (B : ℤ) * (∑ i : Fin ℓ, w i) +
          ∑ i : Fin ℓ, w i * (g i : ℤ) := by
    intro u g hg
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hgi : ((u.1 i).val : ℤ) = (B : ℤ) + (g i : ℤ) := by
      rw [hg i]
      push_cast
      rfl
    rw [hgi]
    ring
  let toFun : D0 → D' := fun u =>
    ⟨fun i => ⟨(u.1 i).val - B, by
        have h := hge u i
        have hlt := (u.1 i).isLt
        omega⟩, by
      have hg : ∀ i, (u.1 i).val = B + ((u.1 i).val - B) := fun i => by
        have h := hge u i
        omega
      have hsh := hsum_shift u (fun i => (u.1 i).val - B) hg
      have hsum := u.2.2
      dsimp [y']
      linarith⟩
  let invFun : D' → D0 := fun v =>
    ⟨fun i => ⟨B + (v.1 i).val, by
        have h := (v.1 i).isLt
        omega⟩, by
      constructor
      · ext i
        simp [lowSetOf]
      · have hg : ∀ i, (B + (v.1 i).val) = B + (v.1 i).val := fun _ => rfl
        have hsh : (∑ i : Fin ℓ,
              w i * (((B + (v.1 i).val : ℕ) : ℤ))) =
            (B : ℤ) * (∑ i : Fin ℓ, w i) +
              ∑ i : Fin ℓ, w i * ((v.1 i).val : ℤ) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
        have hsum := v.2
        dsimp [y', y'] at hsum
        linarith⟩
  have left_inv : Function.LeftInverse invFun toFun := by
    intro u
    apply Subtype.ext
    funext i
    apply Fin.ext
    have h := hge u i
    dsimp [invFun, toFun]
    omega
  have right_inv : Function.RightInverse invFun toFun := by
    intro v
    apply Subtype.ext
    funext i
    apply Fin.ext
    dsimp [invFun, toFun]
    omega
  have heq : D0 ≃ D' :=
    { toFun := toFun
      invFun := invFun
      left_inv := left_inv
      right_inv := right_inv }
  have hcard_eq : Fintype.card D0 = Fintype.card D' := Fintype.card_congr heq
  have hint : intIidCount n' w y' = Fintype.card D' := by
    unfold intIidCount
    exact hcard'
  rw [hcard0, hint]
  exact hcard_eq

private lemma cube_le_nine_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : ℓ ^ 3 ≤ 9 ^ (ℓ - 1) := by
  have main : ∀ m, 1 ≤ m → (m + 1) ^ 3 ≤ 9 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
        have hle : m + 2 ≤ 2 * (m + 1) := by omega
        have hpow : (m + 2) ^ 3 ≤ (2 * (m + 1)) ^ 3 :=
          Nat.pow_le_pow_left hle 3
        have h2 : (2 * (m + 1)) ^ 3 = 8 * (m + 1) ^ 3 := by ring
        rw [h2] at hpow
        calc
          (m + 2) ^ 3 ≤ 8 * (m + 1) ^ 3 := hpow
          _ ≤ 9 * (m + 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 9 * 9 ^ m := Nat.mul_le_mul_left _ ih
          _ = 9 ^ (m + 1) := by rw [pow_succ]; ring
  have h := main (ℓ - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ ℓ)] at h
  exact h

private lemma three_pow_sub_one_ge {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (ℓ : ℝ) ^ (3 / 2 : ℝ) ≤ (3 : ℝ) ^ (ℓ - 1) := by
  have hnat := cube_le_nine_pow hℓ
  have hcast : (ℓ : ℝ) ^ 3 ≤ (9 : ℝ) ^ (ℓ - 1) := by
    exact_mod_cast hnat
  have h9eq : (9 : ℝ) ^ (ℓ - 1) = ((3 : ℝ) ^ (ℓ - 1)) ^ 2 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    congr 1
    omega
  have hcubeR : (ℓ : ℝ) ^ 3 ≤ ((3 : ℝ) ^ (ℓ - 1)) ^ 2 := by
    rw [← h9eq]
    exact hcast
  have hsqrt := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) ^ 3)
    hcubeR (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))
  have hp1 : ((ℓ : ℝ) ^ 3) ^ (1 / 2 : ℝ) = (ℓ : ℝ) ^ (3 / 2 : ℝ) := by
    have hℓnonneg : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
    rw [show ((ℓ : ℝ) ^ 3) = (ℓ : ℝ) ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
    rw [← Real.rpow_mul hℓnonneg ((3 : ℕ) : ℝ) (1 / 2 : ℝ)]
    norm_num
  have hp2 : (((3 : ℝ) ^ (ℓ - 1)) ^ 2) ^ (1 / 2 : ℝ) = (3 : ℝ) ^ (ℓ - 1) := by
    have hxnonneg : (0 : ℝ) ≤ (3 : ℝ) ^ (ℓ - 1) := by positivity
    rw [show (((3 : ℝ) ^ (ℓ - 1)) ^ 2) =
        ((3 : ℝ) ^ (ℓ - 1)) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
    rw [← Real.rpow_mul hxnonneg ((2 : ℕ) : ℝ) (1 / 2 : ℝ)]
    norm_num
  rw [hp1, hp2] at hsqrt
  exact hsqrt

private lemma nonempty_binom_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {n B n' : ℝ}
    (hn : 0 < n) (hB : 0 < B) (hBle : B ≤ n) (hnEq : n = B + n')
    (hBgt : n < 2 * B) :
    (∑ j ∈ Finset.range (ℓ + 1),
      if j = 0 then (0 : ℝ) else
        (Nat.choose ℓ j : ℝ) * n' ^ (ℓ - j) * ((2 : ℝ) * B ^ (j - 1)) *
          (4 * stanleyConst / (j : ℝ) ^ (3 / 2 : ℝ)))
    ≤ n ^ ℓ * (64 * stanleyConst * (6 : ℝ) ^ (3 / 4 : ℝ) /
        (n * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
  classical
  let p : ℝ := B / n
  let q : ℝ := n' / n
  have hp : 0 < p := by positivity
  have hn'nonneg : 0 ≤ n' := by linarith
  have hq : 0 ≤ q := by positivity
  have hp_le1 : p ≤ 1 := by
    dsimp [p]; rw [div_le_one hn]; exact hBle
  have hpq : p + q = 1 := by
    dsimp [p, q]; field_simp [ne_of_gt hn]; linarith
  have hp_gt_half : (1 / 2 : ℝ) < p := by
    dsimp [p]; rw [lt_div_iff₀ hn]; linarith
  have hSpos : 0 < stanleyConst := stanleyConst_pos
  have h64pos : (0 : ℝ) < (6 : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hp_pow : (1 : ℝ) ≤ 8 * p ^ (5 / 2 : ℝ) := by
    have hp3_lt : (1 / 8 : ℝ) < p ^ 3 := by
      have hcube : (1 / 2 : ℝ) ^ 3 < p ^ 3 :=
        pow_lt_pow_left₀ hp_gt_half (by positivity) (by norm_num)
      norm_num at hcube
      linarith
    have hle : p ^ 3 ≤ p ^ (5 / 2 : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_ge (x := p) (y := (3 : ℝ))
        (z := (5 / 2 : ℝ)) hp hp_le1 (by norm_num)
      simpa [Real.rpow_natCast] using h
    nlinarith
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hn_ne : n ≠ 0 := ne_of_gt hn
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hB_eq : B = p * n := by
    dsimp [p]; field_simp [hn_ne]
  have hn'_eq : n' = q * n := by
    dsimp [q]; field_simp [hn_ne]
  have hterm : ∀ j ∈ Finset.range (ℓ + 1),
      (if j = 0 then (0 : ℝ) else
        (Nat.choose ℓ j : ℝ) * n' ^ (ℓ - j) * ((2 : ℝ) * B ^ (j - 1)) *
          (4 * stanleyConst / (j : ℝ) ^ (3 / 2 : ℝ)))
      = n ^ ℓ * (8 * stanleyConst / B) *
        ((Nat.choose ℓ j : ℝ) * p ^ j * q ^ (ℓ - j) *
          (if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-(3 / 2) : ℝ))) := by
    intro j hj
    by_cases h0 : j = 0
    · subst j; simp
    · rw [if_neg h0, if_neg h0]
      have hjposN : 0 < j := Nat.pos_of_ne_zero h0
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hjposN
      have hjle : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hneg : (j : ℝ) ^ (-(3 / 2) : ℝ) = 1 / (j : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Real.rpow_neg (le_of_lt hjpos) (3 / 2 : ℝ)]
        ring
      have hpow_n : n ^ (ℓ - j) * n ^ (j - 1) * n = n ^ ℓ := by
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
      have hpj : p ^ j = p ^ (j - 1) * p := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hB_eq, hn'_eq, mul_pow, mul_pow, hpj, hneg]
      have hp32pos : 0 < p ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hp _
      field_simp [hn_ne, hB_ne, hp_ne, ne_of_gt hjpos]
      calc
        (Nat.choose ℓ j : ℝ) * q ^ (ℓ - j) * n ^ (ℓ - j) * 2 *
              n ^ (j - 1) * 4 * n
            = (Nat.choose ℓ j : ℝ) * q ^ (ℓ - j) * 8 *
                (n ^ (ℓ - j) * n ^ (j - 1) * n) := by ring
        _ = (Nat.choose ℓ j : ℝ) * q ^ (ℓ - j) * 8 * n ^ ℓ := by
              rw [hpow_n]
        _ = (Nat.choose ℓ j : ℝ) * q ^ (ℓ - j) * n ^ ℓ * 8 := by ring
  have hsum_eq : (∑ j ∈ Finset.range (ℓ + 1),
      if j = 0 then (0 : ℝ) else
        (Nat.choose ℓ j : ℝ) * n' ^ (ℓ - j) * ((2 : ℝ) * B ^ (j - 1)) *
          (4 * stanleyConst / (j : ℝ) ^ (3 / 2 : ℝ))) =
      n ^ ℓ * (8 * stanleyConst / B) *
        (∑ j ∈ Finset.range (ℓ + 1),
          (Nat.choose ℓ j : ℝ) * p ^ j * q ^ (ℓ - j) *
            (if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-(3 / 2) : ℝ))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  have hbin := binomial_neg_moment_bound hℓ hp hpq hq
  have hcoef : 8 / (B * p ^ (3 / 2 : ℝ)) ≤ 64 / n := by
    rw [hB_eq]
    have hp32pos : 0 < p ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hp _
    have hp52_eq : p ^ (5 / 2 : ℝ) = p * p ^ (3 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hp,
        Real.rpow_one]
    have hden : 0 < p * n * p ^ (3 / 2 : ℝ) := by positivity
    rw [div_le_div_iff₀ hden hn]
    calc
      8 * n = (8 * n) * 1 := by ring
      _ ≤ (8 * n) * (8 * p ^ (5 / 2 : ℝ)) := by
            apply mul_le_mul_of_nonneg_left hp_pow
            positivity
      _ = 64 * (p * n * p ^ (3 / 2 : ℝ)) := by
            rw [hp52_eq]
            ring
  calc
    (∑ j ∈ Finset.range (ℓ + 1),
      if j = 0 then (0 : ℝ) else
        (Nat.choose ℓ j : ℝ) * n' ^ (ℓ - j) * ((2 : ℝ) * B ^ (j - 1)) *
          (4 * stanleyConst / (j : ℝ) ^ (3 / 2 : ℝ)))
        = n ^ ℓ * (8 * stanleyConst / B) *
          (∑ j ∈ Finset.range (ℓ + 1),
            (Nat.choose ℓ j : ℝ) * p ^ j * q ^ (ℓ - j) *
              (if j = 0 then (0 : ℝ) else (j : ℝ) ^ (-(3 / 2) : ℝ))) := hsum_eq
    _ ≤ n ^ ℓ * (8 * stanleyConst / B) *
          ((6 : ℝ) ^ (3 / 4 : ℝ) /
            ((ℓ : ℝ) ^ (3 / 2 : ℝ) * p ^ (3 / 2 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left hbin
        positivity
    _ = n ^ ℓ * (stanleyConst * (6 : ℝ) ^ (3 / 4 : ℝ) / (ℓ : ℝ) ^ (3 / 2 : ℝ)) *
          (8 / (B * p ^ (3 / 2 : ℝ))) := by
        field_simp [hB_ne, ne_of_gt (show (0:ℝ) < (ℓ:ℝ) by exact_mod_cast (show 0<ℓ by omega)), hp_ne]
    _ ≤ n ^ ℓ * (stanleyConst * (6 : ℝ) ^ (3 / 4 : ℝ) / (ℓ : ℝ) ^ (3 / 2 : ℝ)) *
          (64 / n) := by
        apply mul_le_mul_of_nonneg_left hcoef
        positivity
    _ = n ^ ℓ * (64 * stanleyConst * (6 : ℝ) ^ (3 / 4 : ℝ) /
          (n * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
        field_simp [hn_ne, ne_of_gt (show (0:ℝ) < (ℓ:ℝ) by exact_mod_cast (show 0<ℓ by omega))]

noncomputable def conjWConst : ℝ :=
  128 * stanleyConst * (6 : ℝ) ^ (3 / 4 : ℝ) + 4

lemma conjWConst_pos : 0 < conjWConst := by
  unfold conjWConst
  have hS : 0 < stanleyConst := stanleyConst_pos
  have hc : 0 < (6 : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  positivity

lemma conjWConst_ge_four : 4 ≤ conjWConst := by
  unfold conjWConst
  have hS : 0 ≤ stanleyConst := le_of_lt stanleyConst_pos
  have hc : 0 ≤ (6 : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_nonneg (by norm_num) _
  nlinarith [mul_nonneg hS hc]

lemma conjWConst_ge_one : 1 ≤ conjWConst := by
  have := conjWConst_ge_four
  linarith

lemma conjWConst_base : 4 * stanleyConst ≤ conjWConst / 2 := by
  unfold conjWConst
  have hS : 0 < stanleyConst := stanleyConst_pos
  have hc : 1 ≤ (6 : ℝ) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  have hS0 : (0 : ℝ) ≤ stanleyConst := le_of_lt hS
  have hmul : 128 * stanleyConst ≤ 128 * stanleyConst * (6 : ℝ) ^ (3 / 4 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hc
      (by positivity : (0 : ℝ) ≤ 128 * stanleyConst)
    simpa [mul_assoc] using this
  linarith

lemma conjWConst_nonempty : 64 * stanleyConst * (6 : ℝ) ^ (3 / 4 : ℝ) + 1 ≤
    conjWConst / 2 := by
  unfold conjWConst
  linarith

private lemma lowSet_nonempty_sum_le {n ℓ L B n' : ℕ}
    (hn : 3 ≤ n) (hℓ : 2 ≤ ℓ) (hBeq : B = 2 ^ L) (hL : 1 ≤ L)
    (hnEq : n = B + n') (hnlt : n < 2 * B)
    (w : Fin ℓ → ℤ) (hw0 : ∀ i, w i ≠ 0) (hinj : Function.Injective w) (y : ℤ) :
    (∑ J ∈ ((Finset.univ : Finset (Fin ℓ)).powerset.erase ∅),
      ((Finset.univ.filter fun u : Fin ℓ → Fin n =>
        lowSetOf n B ℓ u = J ∧
          ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)).card : ℝ)) ≤
      (n : ℝ) ^ ℓ * (64 * stanleyConst * (6 : ℝ) ^ (3 / 4 : ℝ) /
        ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
  classical
  let U : Finset (Fin ℓ) := Finset.univ
  let G : Finset (Fin ℓ) → Finset (Fin ℓ → Fin n) := fun J =>
    Finset.univ.filter fun u : Fin ℓ → Fin n =>
      lowSetOf n B ℓ u = J ∧
        ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)
  let g : Finset (Fin ℓ) → ℝ := fun J => (G J).card
  let hH : Finset (Fin ℓ) → ℝ := fun J => if J = ∅ then 0 else g J
  have hsum_erase : (∑ J ∈ U.powerset.erase ∅, g J) =
      ∑ J ∈ U.powerset, hH J := by
    calc
      (∑ J ∈ U.powerset.erase ∅, g J)
          = ∑ J ∈ U.powerset.erase ∅, hH J := by
            apply Finset.sum_congr rfl
            intro J hJ
            have hne : J ≠ ∅ := (Finset.mem_erase.mp hJ).1
            simp [hH, hne]
      _ = ∑ J ∈ U.powerset, hH J :=
            Finset.sum_erase U.powerset (f := hH) (a := ∅) (by simp [hH])
  have hsum_powerset : (∑ J ∈ U.powerset, hH J) =
      ∑ j ∈ Finset.range (ℓ + 1),
        ∑ J ∈ Finset.powersetCard j U, hH J := by
    rw [Finset.sum_powerset]
    simp [U]
  have hBreal : (B : ℝ) = (2 : ℝ) ^ L := by
    rw [hBeq]
    push_cast
    rfl
  have hgroup_bound : ∀ j ∈ Finset.range (ℓ + 1),
      (∑ J ∈ Finset.powersetCard j U, hH J) ≤
        if j = 0 then (0 : ℝ) else
          (Nat.choose ℓ j : ℝ) * (n' : ℝ) ^ (ℓ - j) *
            ((2 : ℝ) * (B : ℝ) ^ (j - 1)) *
              (4 * stanleyConst / (j : ℝ) ^ (3 / 2 : ℝ)) := by
    intro j hj
    by_cases h0 : j = 0
    · subst j
      rw [if_pos rfl]
      have hset : Finset.powersetCard 0 U = {∅} := by
        ext J
        simp [U]
      rw [hset]
      simp [hH]
    · rw [if_neg h0]
      have hjposN : 0 < j := Nat.pos_of_ne_zero h0
      let maxT : ℝ := (n' : ℝ) ^ (ℓ - j) *
          ((2 : ℝ) * (B : ℝ) ^ (j - 1)) *
            (4 * stanleyConst / (j : ℝ) ^ (3 / 2 : ℝ))
      have hpowB : (2 : ℝ) ^ ((j - 1) * L + 1) =
          (2 : ℝ) * (B : ℝ) ^ (j - 1) := by
        rw [pow_add, pow_one, mul_comm (j - 1) L, pow_mul, ← hBreal]
        ring
      have heach : ∀ J ∈ Finset.powersetCard j U, hH J ≤ maxT := by
        intro J hJmem
        have hJcard : J.card = j := (Finset.mem_powersetCard.mp hJmem).2
        have hJne : J ≠ ∅ := by
          intro h
          have hc0 : J.card = 0 := by rw [h]; simp
          omega
        have hJpos : 0 < J.card := by omega
        have hcount := count_fixed_lowSet_le hBeq hnEq hL J
          (Finset.card_pos.mp hJpos) w hw0 hinj y
        simp only [hH, if_neg hJne]
        dsimp [g]
        change ((G J).card : ℝ) ≤ maxT
        calc
          ((G J).card : ℝ) ≤
              (n' : ℝ) ^ (ℓ - J.card) *
                ((2 : ℝ) ^ ((J.card - 1) * L + 1) *
                  (4 * stanleyConst / (J.card : ℝ) ^ (3 / 2 : ℝ))) := hcount
          _ = (n' : ℝ) ^ (ℓ - j) *
                ((2 : ℝ) ^ ((j - 1) * L + 1) *
                  (4 * stanleyConst / (j : ℝ) ^ (3 / 2 : ℝ))) := by
                rw [hJcard]
          _ = (n' : ℝ) ^ (ℓ - j) *
                ((2 * (B : ℝ) ^ (j - 1)) *
                  (4 * stanleyConst / (j : ℝ) ^ (3 / 2 : ℝ))) := by
                rw [hpowB]
          _ = maxT := by
                dsimp [maxT]
                ring
      calc
        (∑ J ∈ Finset.powersetCard j U, hH J)
            ≤ ∑ _J ∈ Finset.powersetCard j U, maxT :=
              Finset.sum_le_sum (fun J hJmem => heach J hJmem)
        _ = (Finset.powersetCard j U).card * maxT := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (Nat.choose ℓ j : ℝ) * maxT := by
              rw [Finset.card_powersetCard]
              simp [U]
        _ = (Nat.choose ℓ j : ℝ) * (n' : ℝ) ^ (ℓ - j) *
              ((2 : ℝ) * (B : ℝ) ^ (j - 1)) *
                (4 * stanleyConst / (j : ℝ) ^ (3 / 2 : ℝ)) := by
              dsimp [maxT]
              ring
  calc
    (∑ J ∈ U.powerset.erase ∅, g J) = ∑ J ∈ U.powerset, hH J := hsum_erase
    _ = ∑ j ∈ Finset.range (ℓ + 1),
          ∑ J ∈ Finset.powersetCard j U, hH J := hsum_powerset
    _ ≤ ∑ j ∈ Finset.range (ℓ + 1),
          (if j = 0 then (0 : ℝ) else
            (Nat.choose ℓ j : ℝ) * (n' : ℝ) ^ (ℓ - j) *
              ((2 : ℝ) * (B : ℝ) ^ (j - 1)) *
                (4 * stanleyConst / (j : ℝ) ^ (3 / 2 : ℝ))) :=
          Finset.sum_le_sum hgroup_bound
    _ ≤ (n : ℝ) ^ ℓ * (64 * stanleyConst * (6 : ℝ) ^ (3 / 4 : ℝ) /
          ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
        have hnR : (0 : ℝ) < (n : ℝ) := by
          exact_mod_cast (show 0 < n by omega)
        have hBR : (0 : ℝ) < (B : ℝ) := by
          have hB0 : 0 < B := by
            rw [hBeq]
            positivity
          exact_mod_cast hB0
        have hBleR : (B : ℝ) ≤ (n : ℝ) := by
          have hBle : B ≤ n := by omega
          exact_mod_cast hBle
        have hnEqR : (n : ℝ) = (B : ℝ) + (n' : ℝ) := by exact_mod_cast hnEq
        have hnltR : (n : ℝ) < 2 * (B : ℝ) := by exact_mod_cast hnlt
        exact nonempty_binom_bound (by omega) hnR hBR hBleR hnEqR hnltR

private lemma lowSet_empty_prob_le {n ℓ B n' : ℕ}
    (hn : 3 ≤ n) (hℓ : 2 ≤ ℓ) (hnEq : n = B + n')
    (hnlt : n < 2 * B)
    (w : Fin ℓ → ℤ) (y : ℤ)
    (hprev : ∀ y' : ℤ, 2 ≤ n' →
      intIidProb n' w y' ≤
        conjWConst / ((n' : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) :
    ((Finset.univ.filter fun u : Fin ℓ → Fin n =>
        lowSetOf n B ℓ u = ∅ ∧
          ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)).card : ℝ) /
        (n : ℝ) ^ ℓ ≤
      (if n' = 1 then (1 : ℝ) else conjWConst / 2) /
        ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
  classical
  have hnpos : 0 < n := by omega
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hℓpos : 0 < ℓ := by omega
  have hℓRpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓpos
  have hLpowpos : 0 < (ℓ : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hℓRpos _
  have hdenRpos : 0 < (n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hCWpos : 0 < conjWConst := conjWConst_pos
  by_cases hn'2 : 2 ≤ n'
  · let y' : ℤ := y - (B : ℤ) * ∑ i : Fin ℓ, w i
    have hcount := count_lowSet_empty_eq hnEq w y
    have hn'Rpos : (0 : ℝ) < (n' : ℝ) := by
      exact_mod_cast (show 0 < n' by omega)
    have hnorm : (intIidCount n' w y' : ℝ) =
        ((n' : ℝ) ^ ℓ) * intIidProb n' w y' := by
      unfold intIidProb
      have hn'pow_ne : ((n' : ℝ) ^ ℓ) ≠ 0 := by positivity
      field_simp [hn'pow_ne]
    have hcount_le : (intIidCount n' w y' : ℝ) ≤
        ((n' : ℝ) ^ ℓ) *
          (conjWConst / ((n' : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left (hprev y' hn'2) (by positivity)
    have hratio : ((n' : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
      have hnat : n' * 2 ≤ n := by omega
      have hreal : (n' : ℝ) * 2 ≤ (n : ℝ) := by exact_mod_cast hnat
      rw [div_le_iff₀ hnRpos]
      linarith
    have hratio_nonneg : 0 ≤ (n' : ℝ) / (n : ℝ) := by positivity
    have hpow_le : ((n' : ℝ) / (n : ℝ)) ^ (ℓ - 1) ≤ 1 / 2 := by
      have hle_r : ((n' : ℝ) / (n : ℝ)) ^ (ℓ - 1) ≤ (n' : ℝ) / (n : ℝ) :=
        pow_le_of_le_one hratio_nonneg (le_trans hratio (by norm_num)) (by omega)
      exact le_trans hle_r hratio
    have hℓeq : ℓ = (ℓ - 1) + 1 := by omega
    have hn'pow : (n' : ℝ) ^ ℓ = (n' : ℝ) * (n' : ℝ) ^ (ℓ - 1) := by
      nth_rewrite 1 [hℓeq]
      rw [pow_succ']
    have hnpow : (n : ℝ) ^ ℓ = (n : ℝ) * (n : ℝ) ^ (ℓ - 1) := by
      nth_rewrite 1 [hℓeq]
      rw [pow_succ']
    have hmain : (intIidCount n' w y' : ℝ) / (n : ℝ) ^ ℓ ≤
        (1 / 2 : ℝ) *
          (conjWConst / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
      calc
        (intIidCount n' w y' : ℝ) / (n : ℝ) ^ ℓ
            ≤ (((n' : ℝ) ^ ℓ) *
                (conjWConst / ((n' : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ)))) /
                  (n : ℝ) ^ ℓ :=
              div_le_div_of_nonneg_right hcount_le (by positivity)
        _ = ((n' : ℝ) / (n : ℝ)) ^ (ℓ - 1) *
              (conjWConst / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
              rw [hn'pow, hnpow, div_pow]
              field_simp [ne_of_gt hn'Rpos, ne_of_gt hnRpos, ne_of_gt hLpowpos,
                ne_of_gt hCWpos]
        _ ≤ (1 / 2 : ℝ) *
              (conjWConst / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
              apply mul_le_mul_of_nonneg_right hpow_le
              positivity
    have hfin : (1 / 2 : ℝ) *
        (conjWConst / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) =
        (conjWConst / 2) / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
      field_simp [ne_of_gt hdenRpos]
    rw [hfin] at hmain
    rw [if_neg (by omega : n' ≠ 1)]
    rw [hcount]
    dsimp [y'] at hmain
    exact hmain
  · have hn'le1 : n' ≤ 1 := by omega
    have hcases : n' = 0 ∨ n' = 1 := by omega
    rcases hcases with h0 | h1
    · subst n'
      have hzero : (Finset.univ.filter fun u : Fin ℓ → Fin n =>
          lowSetOf n B ℓ u = ∅ ∧
            ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ hprop
        obtain ⟨hlow, _hsum⟩ := hprop
        let i0 : Fin ℓ := ⟨0, by omega⟩
        have hltn : (u i0).val < n := (u i0).isLt
        have hltB : (u i0).val < B := by omega
        have hmem : i0 ∈ lowSetOf n B ℓ u := by simp [lowSetOf, hltB]
        rw [hlow] at hmem
        simp at hmem
      rw [hzero]
      simp only [Nat.cast_zero, zero_div]
      positivity
    · subst n'
      let Femp : Finset (Fin ℓ → Fin n) :=
        Finset.univ.filter fun u =>
          lowSetOf n B ℓ u = ∅ ∧
            ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)
      have hcard_le1 : Femp.card ≤ 1 := by
        dsimp [Femp]
        rw [Finset.card_le_one]
        intro u hu v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        have hlowu : lowSetOf n B ℓ u = ∅ := hu.1
        have hlowv : lowSetOf n B ℓ v = ∅ := hv.1
        have hval_eq : ∀ i, (u i).val = B := by
          intro i
          have hltn : (u i).val < n := (u i).isLt
          have hnot : ¬ (u i).val < B := by
            intro hlt
            have hmem : i ∈ lowSetOf n B ℓ u := by simp [lowSetOf, hlt]
            rw [hlowu] at hmem
            simp at hmem
          have hge : B ≤ (u i).val := Nat.le_of_not_gt hnot
          omega
        have hval_eqv : ∀ i, (v i).val = B := by
          intro i
          have hltn : (v i).val < n := (v i).isLt
          have hnot : ¬ (v i).val < B := by
            intro hlt
            have hmem : i ∈ lowSetOf n B ℓ v := by simp [lowSetOf, hlt]
            rw [hlowv] at hmem
            simp at hmem
          have hge : B ≤ (v i).val := Nat.le_of_not_gt hnot
          omega
        funext i
        apply Fin.ext
        rw [hval_eq i, hval_eqv i]
      have hcardR : (Femp.card : ℝ) ≤ 1 := by
        exact_mod_cast hcard_le1
      have hden_le : (n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ ℓ := by
        have hpow_le : (ℓ : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (ℓ - 1) := by
          have h3 := three_pow_sub_one_ge hℓ
          have h3n : (3 : ℝ) ^ (ℓ - 1) ≤ (n : ℝ) ^ (ℓ - 1) :=
            pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3)
              (by exact_mod_cast (show 3 ≤ n by omega)) (ℓ - 1)
          exact le_trans h3 h3n
        have hnpow : (n : ℝ) ^ ℓ = (n : ℝ) * (n : ℝ) ^ (ℓ - 1) := by
          have hℓeq : ℓ = (ℓ - 1) + 1 := by omega
          nth_rewrite 1 [hℓeq]
          rw [pow_succ']
        rw [hnpow]
        exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have hprob_le : (Femp.card : ℝ) / (n : ℝ) ^ ℓ ≤
          1 / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
        calc
          (Femp.card : ℝ) / (n : ℝ) ^ ℓ
              ≤ 1 / (n : ℝ) ^ ℓ :=
                div_le_div_of_nonneg_right hcardR (by positivity)
          _ ≤ 1 / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ)) :=
                one_div_le_one_div_of_le hdenRpos hden_le
      simpa [Femp, if_pos rfl] using hprob_le

private lemma intIidProb_step {n ℓ : ℕ} (hn : 3 ≤ n) (hℓ : 2 ≤ ℓ)
    (w : Fin ℓ → ℤ) (hw0 : ∀ i, w i ≠ 0) (hinj : Function.Injective w) (y : ℤ)
    (hprev : ∀ y' : ℤ, 2 ≤ n - 2 ^ Nat.log 2 n →
      intIidProb (n - 2 ^ Nat.log 2 n) w y' ≤
        conjWConst / ((((n - 2 ^ Nat.log 2 n : ℕ) : ℝ) *
          (ℓ : ℝ) ^ (3 / 2 : ℝ)))) :
    intIidProb n w y ≤
      conjWConst / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
  classical
  let L := Nat.log 2 n
  let B := 2 ^ L
  let n' := n - B
  have hnpos : 0 < n := by omega
  have hBle : B ≤ n := by
    dsimp [B, L]
    exact Nat.pow_log_le_self 2 (by omega)
  have hnlt : n < 2 * B := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num : 1 < 2) n
    have hpow : 2 ^ (Nat.log 2 n).succ = 2 * 2 ^ Nat.log 2 n :=
      pow_succ' 2 (Nat.log 2 n)
    rw [hpow] at h
    dsimp [B, L]
    exact h
  have hL : 1 ≤ L := by
    have hpos : 0 < Nat.log 2 n :=
      Nat.log_pos_iff.mpr ⟨by omega, by norm_num⟩
    dsimp [L]
    omega
  have hBge2 : 2 ≤ B := by
    have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) hL
    dsimp [B]
    simpa using h
  have hnEq : n = B + n' := by
    dsimp [n']
    omega
  have hn'lt_half : 2 * n' < n := by
    dsimp [n']
    omega
  let F : Finset (Fin ℓ → Fin n) := Finset.univ.filter fun u =>
    (∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y
  have hpart : F.card =
      ∑ J ∈ (Finset.univ : Finset (Fin ℓ)).powerset,
        (F.filter fun u => lowSetOf n B ℓ u = J).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := F) (t := (Finset.univ : Finset (Fin ℓ)).powerset)
      (f := fun u : Fin ℓ → Fin n => lowSetOf n B ℓ u)
      (H := fun u _hu => by simp)
    simpa [F] using h
  let Sset : Finset (Finset (Fin ℓ)) := (Finset.univ : Finset (Fin ℓ)).powerset
  have hempty_mem : (∅ : Finset (Fin ℓ)) ∈ Sset := by simp [Sset]
  have hsplit : F.card =
      (F.filter fun u => lowSetOf n B ℓ u = ∅).card +
      ∑ J ∈ Sset.erase ∅,
        (F.filter fun u => lowSetOf n B ℓ u = J).card := by
    rw [hpart]
    exact (Finset.add_sum_erase Sset
      (fun J => (F.filter fun u => lowSetOf n B ℓ u = J).card)
      hempty_mem).symm
  have hempty_filter_eq : (F.filter fun u => lowSetOf n B ℓ u = ∅) =
      Finset.univ.filter (fun u : Fin ℓ → Fin n =>
        lowSetOf n B ℓ u = ∅ ∧
          ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)) := by
    dsimp [F]
    rw [Finset.filter_filter]
    apply Finset.ext
    intro u
    simp [and_comm]
  have hempty_le : ((F.filter fun u => lowSetOf n B ℓ u = ∅).card : ℝ) /
        (n : ℝ) ^ ℓ ≤
      (if n' = 1 then (1 : ℝ) else conjWConst / 2) /
        ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [hempty_filter_eq]
    exact lowSet_empty_prob_le hn hℓ hnEq hnlt w y (by
      intro y' hy'
      dsimp [n', B, L] at hy' ⊢
      exact hprev y' hy')
  have hnonempty_filter : ∀ J : Finset (Fin ℓ),
      (F.filter fun u => lowSetOf n B ℓ u = J) =
      Finset.univ.filter (fun u : Fin ℓ → Fin n =>
        lowSetOf n B ℓ u = J ∧
          ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)) := by
    intro J
    dsimp [F]
    rw [Finset.filter_filter]
    apply Finset.ext
    intro u
    simp [and_comm]
  have hnonempty_sum_eq : (∑ J ∈ Sset.erase ∅,
        ((F.filter fun u => lowSetOf n B ℓ u = J).card : ℝ)) =
      ∑ J ∈ ((Finset.univ : Finset (Fin ℓ)).powerset.erase ∅),
        ((Finset.univ.filter fun u : Fin ℓ → Fin n =>
          lowSetOf n B ℓ u = J ∧
            ((∑ i : Fin ℓ, w i * ((u i).val : ℤ)) = y)).card : ℝ) := by
    apply Finset.sum_congr rfl
    intro J _
    rw [hnonempty_filter J]
  have hnonempty_le : (∑ J ∈ Sset.erase ∅,
        ((F.filter fun u => lowSetOf n B ℓ u = J).card : ℝ)) ≤
      (n : ℝ) ^ ℓ * (64 * stanleyConst * (6 : ℝ) ^ (3 / 4 : ℝ) /
        ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
    rw [hnonempty_sum_eq]
    exact lowSet_nonempty_sum_le hn hℓ rfl hL hnEq hnlt w hw0 hinj y
  have hQpos : (0 : ℝ) < (n : ℝ) ^ ℓ := by positivity
  have hPpos : (0 : ℝ) < (n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hCWpos : 0 < conjWConst := conjWConst_pos
  have hempty_card : ((F.filter fun u => lowSetOf n B ℓ u = ∅).card : ℝ) ≤
      (n : ℝ) ^ ℓ *
        ((if n' = 1 then (1 : ℝ) else conjWConst / 2) /
          ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
    have h := (div_le_iff₀ hQpos).mp hempty_le
    calc
      ((F.filter fun u => lowSetOf n B ℓ u = ∅).card : ℝ)
          ≤ ((if n' = 1 then (1 : ℝ) else conjWConst / 2) /
              ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) * (n : ℝ) ^ ℓ := h
      _ = (n : ℝ) ^ ℓ *
            ((if n' = 1 then (1 : ℝ) else conjWConst / 2) /
              ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := by ring
  have hsplitR : (F.card : ℝ) =
      ((F.filter fun u => lowSetOf n B ℓ u = ∅).card : ℝ) +
      ∑ J ∈ Sset.erase ∅,
        ((F.filter fun u => lowSetOf n B ℓ u = J).card : ℝ) := by
    rw [hsplit]
    push_cast
    rfl
  have hFcard_bound : (F.card : ℝ) ≤
      (n : ℝ) ^ ℓ *
        (conjWConst / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
    rw [hsplitR]
    by_cases h1 : n' = 1
    · rw [if_pos h1] at hempty_card
      have hsum_le := add_le_add hempty_card hnonempty_le
      refine le_trans hsum_le ?_
      have hcoef : 1 + 64 * stanleyConst * (6 : ℝ) ^ (3 / 4 : ℝ) ≤
          conjWConst := by
        have := conjWConst_nonempty
        linarith
      calc
        (n : ℝ) ^ ℓ * (1 / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) +
            (n : ℝ) ^ ℓ *
              (64 * stanleyConst * (6 : ℝ) ^ (3 / 4 : ℝ) /
                ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ)))
            = (n : ℝ) ^ ℓ *
                ((1 + 64 * stanleyConst * (6 : ℝ) ^ (3 / 4 : ℝ)) /
                  ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
              field_simp [ne_of_gt hPpos]
        _ ≤ (n : ℝ) ^ ℓ *
              (conjWConst / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hQpos)
              exact div_le_div_of_nonneg_right hcoef (le_of_lt hPpos)
    · rw [if_neg h1] at hempty_card
      have hsum_le := add_le_add hempty_card hnonempty_le
      refine le_trans hsum_le ?_
      have hcoef : conjWConst / 2 +
          64 * stanleyConst * (6 : ℝ) ^ (3 / 4 : ℝ) ≤ conjWConst := by
        have := conjWConst_nonempty
        have := conjWConst_pos
        linarith
      calc
        (n : ℝ) ^ ℓ * ((conjWConst / 2) /
              ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) +
            (n : ℝ) ^ ℓ *
              (64 * stanleyConst * (6 : ℝ) ^ (3 / 4 : ℝ) /
                ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ)))
            = (n : ℝ) ^ ℓ *
                ((conjWConst / 2 +
                    64 * stanleyConst * (6 : ℝ) ^ (3 / 4 : ℝ)) /
                  ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
              field_simp [ne_of_gt hPpos]
        _ ≤ (n : ℝ) ^ ℓ *
              (conjWConst / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hQpos)
              exact div_le_div_of_nonneg_right hcoef (le_of_lt hPpos)
  unfold intIidProb intIidCount
  change (F.card : ℝ) / (n : ℝ) ^ ℓ ≤
    conjWConst / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))
  apply (div_le_iff₀ hQpos).mpr
  calc
    (F.card : ℝ) ≤ (n : ℝ) ^ ℓ *
        (conjWConst / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) := hFcard_bound
    _ = (conjWConst / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))) *
        (n : ℝ) ^ ℓ := by ring

private lemma intIidProb_one_le {n : ℕ} (hn : 2 ≤ n)
    (w : Fin 1 → ℤ) (hw0 : ∀ i, w i ≠ 0) (y : ℤ) :
    intIidProb n w y ≤ 1 / (n : ℝ) := by
  classical
  have hcnt : intIidCount n w y ≤ 1 := by
    unfold intIidCount
    rw [Finset.card_le_one]
    intro u hu v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have hsumu : w 0 * ((u 0).val : ℤ) = y := by simpa using hu
    have hsumv : w 0 * ((v 0).val : ℤ) = y := by simpa using hv
    have hmul : w 0 * ((u 0).val : ℤ) = w 0 * ((v 0).val : ℤ) :=
      hsumu.trans hsumv.symm
    have hvalZ : ((u 0).val : ℤ) = ((v 0).val : ℤ) :=
      mul_left_cancel₀ (hw0 0) hmul
    have hval : (u 0).val = (v 0).val := by exact_mod_cast hvalZ
    funext i
    apply Fin.ext
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [hi]
    exact hval
  have hnposR : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hcntR : (intIidCount n w y : ℝ) ≤ 1 := by exact_mod_cast hcnt
  unfold intIidProb
  calc
    (intIidCount n w y : ℝ) / (n : ℝ) ^ 1
        ≤ 1 / (n : ℝ) := by
          simpa using div_le_div_of_nonneg_right hcntR (le_of_lt hnposR)

private lemma intIidProb_two_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (w : Fin ℓ → ℤ) (hw0 : ∀ i, w i ≠ 0) (hinj : Function.Injective w) (y : ℤ) :
    intIidProb 2 w y ≤
      conjWConst / ((2 : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
  classical
  have h2eq : intIidProb 2 w y = (uintCount w 1 y : ℝ) / (2 : ℝ) ^ ℓ := by
    unfold intIidProb intIidCount uintCount
    norm_num
    rfl
  have hbound := uintCount_one_le hℓ w hinj hw0 y
  have hpow_eq : (2 : ℝ) ^ ((ℓ - 1) * 1 + 1) = (2 : ℝ) ^ ℓ := by
    congr 1
    omega
  rw [hpow_eq] at hbound
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hprob_le : (uintCount w 1 y : ℝ) / (2 : ℝ) ^ ℓ ≤
      4 * stanleyConst / (ℓ : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      (uintCount w 1 y : ℝ) / (2 : ℝ) ^ ℓ
          ≤ ((2 : ℝ) ^ ℓ * (4 * stanleyConst / (ℓ : ℝ) ^ (3 / 2 : ℝ))) /
              (2 : ℝ) ^ ℓ :=
            div_le_div_of_nonneg_right hbound (by positivity)
      _ = 4 * stanleyConst / (ℓ : ℝ) ^ (3 / 2 : ℝ) := by
            field_simp [ne_of_gt h2pos]
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by
    exact_mod_cast (show 0 < ℓ by omega)
  have hLpowpos : 0 < (ℓ : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hℓpos _
  have hcoef : 4 * stanleyConst ≤ conjWConst / 2 := conjWConst_base
  calc
    intIidProb 2 w y = (uintCount w 1 y : ℝ) / (2 : ℝ) ^ ℓ := h2eq
    _ ≤ 4 * stanleyConst / (ℓ : ℝ) ^ (3 / 2 : ℝ) := hprob_le
    _ ≤ (conjWConst / 2) / (ℓ : ℝ) ^ (3 / 2 : ℝ) :=
          div_le_div_of_nonneg_right hcoef (le_of_lt hLpowpos)
    _ = conjWConst / ((2 : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [div_div]

private lemma intIid_bound_aux :
    ∀ n, 2 ≤ n → ∀ ℓ, 1 ≤ ℓ → ∀ (w : Fin ℓ → ℤ),
      (∀ i, w i ≠ 0) → Function.Injective w → ∀ y : ℤ,
        intIidProb n w y ≤
          conjWConst / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn ℓ hℓ w hw0 hinj y
    by_cases hℓ1 : ℓ = 1
    · subst ℓ
      have h := intIidProb_one_le hn w hw0 y
      have hnpos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (show 0 < n by omega)
      have h1 : (1 : ℝ) ≤ conjWConst := conjWConst_ge_one
      have hle : (1 : ℝ) / (n : ℝ) ≤
          conjWConst / ((n : ℝ) * ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
        have hpow1 : ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = 1 := by
          norm_num
        rw [hpow1, mul_one]
        exact div_le_div_of_nonneg_right h1 (le_of_lt hnpos)
      exact le_trans h hle
    · have hℓ2 : 2 ≤ ℓ := by omega
      by_cases hn2 : n = 2
      · subst n
        exact intIidProb_two_le hℓ w hw0 hinj y
      · have hn3 : 3 ≤ n := by omega
        apply intIidProb_step hn3 hℓ2 w hw0 hinj y
        intro y' hy'
        have hn'lt : n - 2 ^ Nat.log 2 n < n := by
          have hBle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
          have hBpos : 0 < 2 ^ Nat.log 2 n := by positivity
          omega
        exact ih (n - 2 ^ Nat.log 2 n) hn'lt hy' ℓ hℓ w hw0 hinj y'

theorem theorem_target1_conjectureW_distinct :
    ∃ C_W : ℝ, 0 < C_W ∧
      ∀ (n ℓ : ℕ), 2 ≤ n → 1 ≤ ℓ → ∀ (v : Fin ℓ → ℝ),
        Function.Injective v → (∀ i, v i ≠ 0) → ∀ (x : ℝ),
          iidAtomProb (fun i : Fin n => (i.val : ℝ)) v x ≤
            C_W / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
  classical
  refine ⟨conjWConst, conjWConst_pos, ?_⟩
  intro n ℓ hn hℓ v hinj hv0 x
  obtain ⟨w, hw0, hwinj, hreduce⟩ := freiman_reduce_iid hn hℓ v hinj hv0
  let F : Finset (Fin ℓ → Fin n) :=
    Finset.univ.filter fun f : Fin ℓ → Fin n =>
      (∑ r : Fin ℓ, v r * ((f r).val : ℝ)) = x
  have hprob_eq : iidAtomProb (fun i : Fin n => (i.val : ℝ)) v x =
      (F.card : ℝ) / (n : ℝ) ^ ℓ := by
    unfold iidAtomProb
    rfl
  rw [hprob_eq]
  by_cases hne : F.Nonempty
  · rcases hne with ⟨u0, hu0⟩
    have hu0mem : u0 ∈ F := hu0
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hu0mem
    obtain ⟨y, hycard⟩ := hreduce x ⟨u0, hu0mem⟩
    have hcard_eq : (F.card : ℝ) = (intIidCount n w y : ℝ) := by
      rw [hycard]
    rw [hcard_eq]
    change intIidProb n w y ≤
      conjWConst / ((n : ℝ) * (ℓ : ℝ) ^ (3 / 2 : ℝ))
    exact intIid_bound_aux n hn ℓ hℓ w hw0 hwinj y
  · have hFempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hcard0 : (F.card : ℝ) = 0 := by
      rw [hFempty]
      simp
    rw [hcard0, zero_div]
    have hnR : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (show 0 < n by omega)
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := by
      exact_mod_cast (show 0 < ℓ by omega)
    have hLpos : 0 < (ℓ : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hℓR _
    exact le_of_lt (div_pos conjWConst_pos (mul_pos hnR hLpos))

theorem theorem_target1_conjectureW_multiset :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n k : ℕ), 2 ≤ n → 1 ≤ k → ∀ (b : Fin k → ℝ),
        (∀ j, b j ≠ 0) → ∀ (x : ℝ),
          iidAtomProb (fun i : Fin n => (i.val : ℝ)) b x ≤
            C / ((n : ℝ) * Real.sqrt (activeM b)) := by
  classical
  obtain ⟨C_W, hCWpos, hdistall⟩ := theorem_target1_conjectureW_distinct
  have hconst_pos : 0 < 2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2)) := by
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h32 : 0 ≤ Real.sqrt (3 / 2) := Real.sqrt_nonneg _
    positivity
  refine ⟨(2 * Real.sqrt 2 * (1 + 3 * Real.sqrt (3 / 2))) * C_W,
    mul_pos hconst_pos hCWpos, ?_⟩
  intro n k hn hk b hb x
  let a : Fin n → ℝ := fun i => (i.val : ℝ)
  have ha : Function.Injective a := by
    intro i j h
    dsimp [a] at h
    apply Fin.ext
    exact_mod_cast h
  have hdist : ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ k → ∀ (v : Fin ℓ → ℝ),
      Function.Injective v → (∀ i, v i ≠ 0) → ∀ (x : ℝ),
        iidAtomProb a v x ≤
          C_W / ((n : ℝ) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))) := by
    intro ℓ hℓ1 _hℓk v hinj hv0 x
    exact hdistall n ℓ hn hℓ1 v hinj hv0 x
  exact theorem_target1_local_multiset_reduction hn hk a ha C_W hCWpos hdist b hb x


private lemma sum_fin_indicator_sq_zero {n L : ℕ} (hL : L ≤ n) :
    (∑ i : Fin n, if i.val < L then ((i.val : ℝ) ^ 2) else 0) =
      ∑ i ∈ Finset.range (L - 1), (((i + 1 : ℕ) : ℝ) ^ 2) := by
  classical
  have hfilt : (∑ i : Fin n, if i.val < L then ((i.val : ℝ) ^ 2) else 0) =
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < L),
        ((i.val : ℝ) ^ 2) := by
    symm
    rw [Finset.sum_filter]
  rw [hfilt]
  let emb : Fin L → Fin n := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hL⟩
  have hbij : (∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < L),
        ((i.val : ℝ) ^ 2)) =
      ∑ j : Fin L, ((j.val : ℝ) ^ 2) := by
    symm
    apply Finset.sum_bij (fun j _ => emb j)
    · intro j _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [emb, j.isLt]⟩
    · intro j1 _ j2 _ h
      have hv : (emb j1).val = (emb j2).val := congrArg Fin.val h
      apply Fin.ext
      simpa [emb] using hv
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨⟨i.val, hi.2⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      rfl
    · intro j _
      rfl
  rw [hbij]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℝ) ^ 2) L]
  cases L with
  | zero => simp
  | succ m =>
      rw [Nat.succ_sub_one, Finset.sum_range_succ']
      simp

private lemma multisetM_eq_sum_layer_sq {n : ℕ} (w : Fin n → ℝ) :
    multisetM w = ∑ r ∈ Finset.range n,
      ∑ i ∈ Finset.range (layerSize w (r + 1) - 1), (((i + 1 : ℕ) : ℝ) ^ 2) := by
  classical
  unfold multisetM
  have hterm : ∀ i : Fin (sortedMult w).length,
      (((sortedMult w).get i : ℕ) : ℝ) =
        ∑ r ∈ Finset.range n,
          (if r + 1 ≤ (sortedMult w).get i then (1 : ℝ) else 0) := by
    intro i
    have hle : (sortedMult w).get i ≤ n := sortedMult_get_le_card w i
    exact nat_cast_eq_sum_range_ite hle
  have hstep : (∑ i : Fin (sortedMult w).length,
      ((i.val : ℕ) : ℝ) ^ 2 * ((sortedMult w).get i : ℝ)) =
      ∑ i : Fin (sortedMult w).length,
        ∑ r ∈ Finset.range n,
          ((i.val : ℕ) : ℝ) ^ 2 *
            (if r + 1 ≤ (sortedMult w).get i then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hterm i, Finset.mul_sum]
  rw [hstep]
  have hswap : (∑ i : Fin (sortedMult w).length,
        ∑ r ∈ Finset.range n,
          ((i.val : ℕ) : ℝ) ^ 2 *
            (if r + 1 ≤ (sortedMult w).get i then (1 : ℝ) else 0)) =
      ∑ r ∈ Finset.range n,
        ∑ i : Fin (sortedMult w).length,
          (if r + 1 ≤ (sortedMult w).get i then
            ((i.val : ℕ) : ℝ) ^ 2 else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [hswap]
  apply Finset.sum_congr rfl
  intro r hr
  have hr1 : 1 ≤ r + 1 := by omega
  have hrew : (∑ i : Fin (sortedMult w).length,
      (if r + 1 ≤ (sortedMult w).get i then ((i.val : ℕ) : ℝ) ^ 2 else 0)) =
      ∑ i : Fin (sortedMult w).length,
        if i.val < layerSize w (r + 1) then ((i.val : ℕ) : ℝ) ^ 2 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    have hiff := layerSize_eq_iff w hr1 i
    exact if_congr hiff rfl rfl
  rw [hrew]
  exact sum_fin_indicator_sq_zero (layerSize_le_length w (r + 1))

private lemma activeM_eq_sum_layer_sq {k : ℕ} (b : Fin k → ℝ) :
    activeM b = ∑ r ∈ Finset.range k,
      ∑ i ∈ Finset.range (layerSize b (r + 1)), (((i + 1 : ℕ) : ℝ) ^ 2) := by
  classical
  unfold activeM
  have hterm : ∀ i : Fin (sortedMult b).length,
      (((sortedMult b).get i : ℕ) : ℝ) =
        ∑ r ∈ Finset.range k,
          (if r + 1 ≤ (sortedMult b).get i then (1 : ℝ) else 0) := by
    intro i
    have hle : (sortedMult b).get i ≤ k := sortedMult_get_le_card b i
    exact nat_cast_eq_sum_range_ite hle
  have hstep : (∑ i : Fin (sortedMult b).length,
      ((i.val + 1 : ℕ) : ℝ) ^ 2 * ((sortedMult b).get i : ℝ)) =
      ∑ i : Fin (sortedMult b).length,
        ∑ r ∈ Finset.range k,
          ((i.val + 1 : ℕ) : ℝ) ^ 2 *
            (if r + 1 ≤ (sortedMult b).get i then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hterm i, Finset.mul_sum]
  rw [hstep]
  have hswap : (∑ i : Fin (sortedMult b).length,
        ∑ r ∈ Finset.range k,
          ((i.val + 1 : ℕ) : ℝ) ^ 2 *
            (if r + 1 ≤ (sortedMult b).get i then (1 : ℝ) else 0)) =
      ∑ r ∈ Finset.range k,
        ∑ i : Fin (sortedMult b).length,
          (if r + 1 ≤ (sortedMult b).get i then
            ((i.val + 1 : ℕ) : ℝ) ^ 2 else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [hswap]
  apply Finset.sum_congr rfl
  intro r hr
  have hr1 : 1 ≤ r + 1 := by omega
  have hrew : (∑ i : Fin (sortedMult b).length,
      (if r + 1 ≤ (sortedMult b).get i then
        ((i.val + 1 : ℕ) : ℝ) ^ 2 else 0)) =
      ∑ i : Fin (sortedMult b).length,
        if i.val < layerSize b (r + 1) then
          ((i.val + 1 : ℕ) : ℝ) ^ 2 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    have hiff := layerSize_eq_iff b hr1 i
    exact if_congr hiff rfl rfl
  rw [hrew]
  exact (sum_fin_indicator_sq (layerSize_le_length b (r + 1))).trans (sum_range_sq_succ (layerSize b (r + 1))).symm

private lemma exists_sparse_tuple_data {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) :
    ∃ (c0 : ℝ) (eFin : Fin (n - maxMult w) → Fin n)
      (b : Fin (n - maxMult w) → ℝ),
      (Finset.univ.filter fun j : Fin n => w j = c0).card = maxMult w ∧
      Function.Injective eFin ∧
      (∀ r, w (eFin r) ≠ c0) ∧
      (∀ r, b r = w (eFin r) - c0) ∧
      (∀ r, b r ≠ 0) ∧
      activeM b = multisetM w := by
  classical
  let m := maxMult w
  let k := n - m
  have hm_pos : 1 ≤ m := maxMult_pos hn w
  have hm_le : m ≤ n := maxMult_le w
  obtain ⟨c0, hc0⟩ := exists_fiber_card_eq_maxMult hn w
  let Z : Finset (Fin n) := Finset.univ.filter fun i => w i = c0
  have hZcard : Z.card = m := by simpa [Z, m] using hc0
  let U : Finset (Fin n) := Finset.univ \ Z
  have hUcard : U.card = k := by
    dsimp only [U, k]
    rw [Finset.card_sdiff]
    simp [hZcard]
  have hcard_subtype : Fintype.card {i : Fin n // i ∈ U} = k := by
    rw [Fintype.card_coe, hUcard]
  let eEquiv : {i : Fin n // i ∈ U} ≃ Fin k :=
    Fintype.equivFinOfCardEq hcard_subtype
  let eFin : Fin k → Fin n := fun r => (eEquiv.symm r).1
  have heFin : Function.Injective eFin := by
    intro r1 r2 h
    exact eEquiv.symm.injective (Subtype.ext h)
  let b : Fin k → ℝ := fun r => w (eFin r) - c0
  have hb : ∀ r, b r ≠ 0 := by
    intro r hzero
    dsimp only [b] at hzero
    have hw : w (eFin r) = c0 := by linarith
    have hmemZ : eFin r ∈ Z := by simp [Z, hw]
    have hmemU : eFin r ∈ U := (eEquiv.symm r).2
    simp only [U, Finset.mem_sdiff] at hmemU
    exact hmemU.2 hmemZ
  have hmult_b : ∀ v : ℝ, v ≠ 0 → multOf b v = multOf w (v + c0) := by
    intro v hv
    have h1 : multOf b v = Fintype.card {r : Fin k // b r = v} := by
      unfold multOf
      exact FinDist.card_filter_eq_subtype (p := fun r : Fin k => b r = v)
    have h2 : multOf w (v + c0) = Fintype.card {j : Fin n // w j = v + c0} := by
      unfold multOf
      exact FinDist.card_filter_eq_subtype (p := fun j : Fin n => w j = v + c0)
    rw [h1, h2]
    let T : {r : Fin k // b r = v} → {j : Fin n // w j = v + c0} :=
      fun r => ⟨eFin r.1, by
        have h := r.2
        dsimp [b] at h
        linarith⟩
    have hT_inj : Function.Injective T := by
      intro r1 r2 h
      apply Subtype.ext
      apply heFin
      exact congrArg (fun x : {j : Fin n // w j = v + c0} => x.1) h
    have hT_surj : Function.Surjective T := by
      intro j
      have hjU : j.1 ∈ U := by
        simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        intro hmemZ
        have hwc : w j.1 = c0 := by simpa [Z] using hmemZ
        have hvc : v + c0 = c0 := by linarith [j.2]
        exact hv (by linarith)
      let r0 : Fin k := eEquiv ⟨j.1, hjU⟩
      have he0 : eFin r0 = j.1 := by
        dsimp [eFin, r0]
        rw [eEquiv.symm_apply_apply]
      have hb0 : b r0 = v := by
        dsimp [b]
        rw [he0]
        linarith [j.2]
      refine ⟨⟨r0, hb0⟩, ?_⟩
      apply Subtype.ext
      dsimp [T]
      exact he0
    exact Fintype.card_congr (Equiv.ofBijective T ⟨hT_inj, hT_surj⟩)
  have hlayer_b_eq : ∀ r, 1 ≤ r →
      layerSize b r =
        (((Finset.univ.image w).erase c0).filter fun u => r ≤ multOf w u).card := by
    intro r hr
    rw [layerSize_eq_distinct_filter b hr]
    let Fb : Finset ℝ :=
      (Finset.univ.image b).filter fun v => r ≤ multOf b v
    let Fw : Finset ℝ :=
      ((Finset.univ.image w).erase c0).filter fun u => r ≤ multOf w u
    have hbij : Fb.card = Fw.card := by
      apply Finset.card_bij (fun v _ => v + c0)
      · intro v hv
        have hv_filt := Finset.mem_filter.mp hv
        obtain ⟨hv_img, hvr⟩ := hv_filt
        rcases Finset.mem_image.mp hv_img with ⟨r0, _, rfl⟩
        have hv0 : b r0 ≠ 0 := hb r0
        simp only [Fw, Finset.mem_filter, Finset.mem_erase]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro hc
          exact hv0 (by linarith : b r0 = 0)
        · exact Finset.mem_image.mpr ⟨eFin r0, Finset.mem_univ _, by
            dsimp [b]
            ring⟩
        · rw [← hmult_b (b r0) hv0]
          exact hvr
      · intro v1 _ v2 _ h
        linarith
      · intro u hu
        simp only [Fw, Finset.mem_filter, Finset.mem_erase] at hu
        obtain ⟨⟨hune, huimg⟩, hur⟩ := hu
        rcases Finset.mem_image.mp huimg with ⟨j, _, hwj⟩
        have hjU : j ∈ U := by
          simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro hmemZ
          have hwc : w j = c0 := by simpa [Z] using hmemZ
          apply hune
          rw [← hwj, hwc]
        let r0 : Fin k := eEquiv ⟨j, hjU⟩
        have he0 : eFin r0 = j := by
          dsimp [eFin, r0]
          rw [eEquiv.symm_apply_apply]
        let v : ℝ := b r0
        have hv0 : v ≠ 0 := hb r0
        have hvc : v + c0 = u := by
          dsimp [v, b]
          rw [he0]
          linarith [hwj]
        have hvFb : v ∈ Fb := by
          simp only [Fb, Finset.mem_filter]
          refine ⟨Finset.mem_image.mpr ⟨r0, Finset.mem_univ _, rfl⟩, ?_⟩
          rw [hmult_b v hv0, hvc]
          exact hur
        exact ⟨v, hvFb, hvc⟩
    simpa [Fb, Fw] using hbij
  have hc0img : c0 ∈ Finset.univ.image w := by
    have hZpos : 0 < Z.card := by omega
    obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hZpos
    refine Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, ?_⟩
    exact (Finset.mem_filter.mp hj0).2
  have hmult_c0 : multOf w c0 = m := by
    simpa [multOf, Z, m] using hZcard
  have hlayer_add : ∀ r, 1 ≤ r → r ≤ m → layerSize w r = layerSize b r + 1 := by
    intro r hr hrm
    rw [layerSize_eq_distinct_filter w hr, hlayer_b_eq r hr]
    let Fw : Finset ℝ :=
      ((Finset.univ.image w).erase c0).filter fun u => r ≤ multOf w u
    have hPc0 : r ≤ multOf w c0 := by omega
    have hset : (Finset.univ.image w).filter (fun u => r ≤ multOf w u) =
        insert c0 Fw := by
      ext u
      constructor
      · intro hu
        rw [Finset.mem_filter] at hu
        obtain ⟨huimg, hPu⟩ := hu
        by_cases huc : u = c0
        · rw [huc]
          exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          simp only [Fw, Finset.mem_filter, Finset.mem_erase]
          exact ⟨⟨huc, huimg⟩, hPu⟩
      · intro hu
        rw [Finset.mem_insert] at hu
        rcases hu with rfl | hu'
        · rw [Finset.mem_filter]
          exact ⟨hc0img, hPc0⟩
        · simp only [Fw, Finset.mem_filter, Finset.mem_erase] at hu'
          rw [Finset.mem_filter]
          exact ⟨hu'.1.2, hu'.2⟩
    rw [hset, Finset.card_insert_of_notMem (by simp [Fw])]
  have hlayer_b_zero : ∀ r, m < r → layerSize b r = 0 := by
    intro r hrm
    have hr1 : 1 ≤ r := le_trans hm_pos (le_of_lt hrm)
    rw [hlayer_b_eq r hr1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u huERase hPu
    rw [Finset.mem_erase] at huERase
    have huimg : u ∈ Finset.univ.image w := huERase.2
    have hle : multOf w u ≤ m := by
      simpa [multOf, m] using fiber_card_le_maxMult w u
    omega
  have hactive_ext : activeM b = ∑ r ∈ Finset.range n,
      ∑ i ∈ Finset.range (layerSize b (r + 1)), (((i + 1 : ℕ) : ℝ) ^ 2) := by
    rw [activeM_eq_sum_layer_sq b]
    have hsub : Finset.range k ⊆ Finset.range n := by
      rw [Finset.range_subset_range]
      omega
    rw [Finset.sum_subset hsub ?_]
    intro r hr hrnot
    have hkr : k ≤ r := by
      rw [Finset.mem_range] at hr hrnot
      omega
    have hmax : maxMult b < r + 1 := by
      have := maxMult_le b
      omega
    have hzero := layerSize_eq_zero_of_gt_maxMult b hmax
    rw [hzero]
    simp
  have heFin_ne : ∀ r, w (eFin r) ≠ c0 := by
    intro r hwc
    apply hb r
    dsimp [b]
    rw [hwc]
    ring
  refine ⟨c0, eFin, b, ?_, heFin, heFin_ne, (fun r => rfl), hb, ?_⟩
  · simpa [Z] using hZcard
  rw [hactive_ext, multisetM_eq_sum_layer_sq w]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hrm : r < m
  · have hr1 : 1 ≤ r + 1 := by omega
    have hle_m : r + 1 ≤ m := by omega
    rw [hlayer_add (r + 1) hr1 hle_m, Nat.add_sub_cancel]
  · have hmr : m ≤ r := by omega
    have hLw : layerSize w (r + 1) = 0 :=
      layerSize_eq_zero_of_gt_maxMult w (by omega)
    have hLb : layerSize b (r + 1) = 0 := hlayer_b_zero (r + 1) (by omega)
    rw [hLw, hLb]


private lemma card_perm_fiber_le {n k : ℕ} (e : Fin k → Fin n)
    (he : Function.Injective e) (g : Fin k → Fin n → ℝ) (y : ℝ) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        (∑ r : Fin k, g r (π (e r))) = y).card ≤
      (Finset.univ.filter fun f : Fin k → Fin n =>
        Function.Injective f ∧ (∑ r : Fin k, g r (f r)) = y).card *
        Nat.factorial (n - k) := by
  classical
  let P : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      (∑ r : Fin k, g r (π (e r))) = y
  let I : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun f : Fin k → Fin n =>
      Function.Injective f ∧ (∑ r : Fin k, g r (f r)) = y
  let rfun : Equiv.Perm (Fin n) → (Fin k → Fin n) := fun π r => π (e r)
  let img : Finset (Fin k → Fin n) := P.image rfun
  have himg_sub : img ⊆ I := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨π, hπ, rfl⟩
    simp only [P, I, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    refine ⟨?_, hπ⟩
    intro r₁ r₂ h
    exact he (π.injective h)
  have hpart : P.card = ∑ f ∈ img, (P.filter fun π => rfun π = f).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := rfun) (s := P) (t := img) ?_
    intro π hπ
    exact Finset.mem_image.mpr ⟨π, hπ, rfl⟩
  have hfiber : ∀ f ∈ img, (P.filter fun π => rfun π = f).card ≤
      Nat.factorial (n - k) := by
    intro f hf
    have hfI : f ∈ I := himg_sub hf
    have hf_inj : Function.Injective f := (Finset.mem_filter.mp hfI).2.1
    let Uset : Finset (Fin n) := Finset.univ.image e
    have hUcard : Uset.card = k := by
      dsimp only [Uset]
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a _ b _ h
        exact he h
    let Z : Finset (Fin n) := Finset.univ \ Uset
    let imf : Finset (Fin n) := Finset.univ.image f
    have himcard : imf.card = k := by
      dsimp only [imf]
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a _ b _ h
        exact hf_inj h
    let Y : Finset (Fin n) := Finset.univ \ imf
    have hZcard : Z.card = n - k := by
      dsimp only [Z]
      rw [Finset.card_sdiff]
      simp [hUcard]
    have hYcard : Y.card = n - k := by
      dsimp only [Y]
      rw [Finset.card_sdiff]
      simp [himcard]
    let eZ : {z // z ∈ Z} ≃ Fin (n - k) :=
      Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hZcard)
    let eY : {y // y ∈ Y} ≃ Fin (n - k) :=
      Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hYcard)
    let β : {z // z ∈ Z} ≃ {y // y ∈ Y} := eZ.trans eY.symm
    let eπOf : (π : Equiv.Perm (Fin n)) → rfun π = f →
        ({z // z ∈ Z} ≃ {y // y ∈ Y}) := fun π h =>
      { toFun := fun z =>
          ⟨π z.1, by
            have hyY : π z.1 ∈ Y := by
              simp only [Y, Finset.mem_sdiff, Finset.mem_univ, true_and]
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨r, -, hfr⟩
              have hznot : z.1 ∉ Uset := by
                have hz := z.2
                simp only [Z, Finset.mem_sdiff, Finset.mem_univ, true_and] at hz
                exact hz
              apply hznot
              simp only [Uset, Finset.mem_image]
              refine ⟨r, Finset.mem_univ _, ?_⟩
              apply π.injective
              have hrfun : π (e r) = f r := by
                simpa [rfun] using congrFun h r
              rw [hrfun, hfr]
            exact hyY⟩
        invFun := fun yy =>
          ⟨π.symm yy.1, by
            have hzZ : π.symm yy.1 ∈ Z := by
              simp only [Z, Finset.mem_sdiff, Finset.mem_univ, true_and]
              intro hmemU
              simp only [Uset, Finset.mem_image] at hmemU
              rcases hmemU with ⟨r, -, hr⟩
              have hyNot : yy.1 ∉ imf := by
                have h := yy.2
                simp only [Y, Finset.mem_sdiff, Finset.mem_univ, true_and] at h
                exact h
              exact hyNot (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by
                have hrfun : π (e r) = f r := by
                  simpa [rfun] using congrFun h r
                calc f r = π (e r) := hrfun.symm
                  _ = π (π.symm yy.1) := by rw [hr]
                  _ = yy.1 := by simp⟩)
            exact hzZ⟩
        left_inv := by
          intro z
          apply Subtype.ext
          simp
        right_inv := by
          intro yy
          apply Subtype.ext
          simp }
    let mapσ : Equiv.Perm (Fin n) → Equiv.Perm {z // z ∈ Z} := fun π =>
      if h : rfun π = f then (eπOf π h).trans β.symm else Equiv.refl _
    have hmap_inj : Set.InjOn mapσ ↑(P.filter fun π => rfun π = f) := by
      intro π1 hπ1 π2 hπ2 hEq
      have hπ1' : π1 ∈ P.filter fun π => rfun π = f := by simpa using hπ1
      have hπ2' : π2 ∈ P.filter fun π => rfun π = f := by simpa using hπ2
      have hπ1f : rfun π1 = f := (Finset.mem_filter.mp hπ1').2
      have hπ2f : rfun π2 = f := (Finset.mem_filter.mp hπ2').2
      have hσ1 : mapσ π1 = (eπOf π1 hπ1f).trans β.symm := by simp [mapσ, hπ1f]
      have hσ2 : mapσ π2 = (eπOf π2 hπ2f).trans β.symm := by simp [mapσ, hπ2f]
      rw [hσ1, hσ2] at hEq
      apply Equiv.ext
      intro i
      by_cases hi : i ∈ Uset
      · rcases (Finset.mem_image.mp hi) with ⟨r, -, hr⟩
        calc
          π1 i = π1 (e r) := by rw [← hr]
          _ = f r := congrFun hπ1f r
          _ = π2 (e r) := (congrFun hπ2f r).symm
          _ = π2 i := by rw [← hr]
      · have hiZ : i ∈ Z := by
          simp only [Z, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact hi
        let z : {z // z ∈ Z} := ⟨i, hiZ⟩
        have hzEq := congrArg (fun σ : Equiv.Perm {z // z ∈ Z} => σ z) hEq
        have hzEq2 := congrArg β hzEq
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at hzEq2
        have hval := congrArg Subtype.val hzEq2
        simpa [eπOf, z] using hval
    have hcard_fiber : (P.filter fun π => rfun π = f).card ≤ Nat.factorial (n - k) := by
      have hmaps : Set.MapsTo mapσ ↑(P.filter fun π => rfun π = f)
          ↑(Finset.univ : Finset (Equiv.Perm {z // z ∈ Z})) := by
        intro π _
        simp
      have hle := Finset.card_le_card_of_injOn mapσ hmaps hmap_inj
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_coe, hZcard] at hle
      exact hle
    exact hcard_fiber
  calc
    P.card = ∑ f ∈ img, (P.filter fun π => rfun π = f).card := hpart
    _ ≤ ∑ f ∈ img, Nat.factorial (n - k) := Finset.sum_le_sum hfiber
    _ = img.card * Nat.factorial (n - k) := by
          rw [Finset.sum_const]
          simp
    _ ≤ I.card * Nat.factorial (n - k) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card himg_sub)

private lemma descFactorial_ge_half_pow {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hk2 : (k : ℝ) ≤ Real.sqrt (n : ℝ)) :
    ((n : ℝ) ^ k) / (Nat.descFactorial n k : ℝ) ≤ 2 := by
  have hkn : k ≤ n := by
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    have hkR : (k : ℝ) ≤ (n : ℝ) := le_trans hk2 hsqrt_le
    exact_mod_cast hkR
  let f : ℕ → ℝ := fun j => (j : ℝ) / (n : ℝ)
  have hnonneg : ∀ j ∈ Finset.range k, 0 ≤ f j := by
    intro j _
    dsimp only [f]
    positivity
  have hle1 : ∀ j ∈ Finset.range k, f j ≤ 1 := by
    intro j hj
    have hjlt : j < k := Finset.mem_range.mp hj
    dsimp only [f]
    rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ))]
    have : j ≤ n := le_trans (le_of_lt hjlt) hkn
    exact_mod_cast this
  have hprod_ge : (∏ j ∈ Finset.range k, (1 - f j)) ≥ 1 - ∑ j ∈ Finset.range k, f j := by
    have hgen : ∀ s : Finset ℕ, (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ 1) →
        1 - ∑ j ∈ s, f j ≤ ∏ j ∈ s, (1 - f j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        intro hnn hleS
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ih' := ih
          (fun j hj => hnn j (Finset.mem_insert_of_mem hj))
          (fun j hj => hleS j (Finset.mem_insert_of_mem hj))
        have hga : 0 ≤ f a := hnn a (Finset.mem_insert_self a s)
        have hle : f a ≤ 1 := hleS a (Finset.mem_insert_self a s)
        have hs_nonneg : 0 ≤ ∑ j ∈ s, f j :=
          Finset.sum_nonneg (fun j hj => hnn j (Finset.mem_insert_of_mem hj))
        have hstep1 : 1 - (f a + ∑ j ∈ s, f j) ≤
            (1 - ∑ j ∈ s, f j) * (1 - f a) := by
          nlinarith [mul_nonneg hs_nonneg hga]
        have hstep2 : (1 - ∑ j ∈ s, f j) * (1 - f a) ≤
            (∏ j ∈ s, (1 - f j)) * (1 - f a) :=
          mul_le_mul_of_nonneg_right ih' (by linarith)
        have hswap : (∏ j ∈ s, (1 - f j)) * (1 - f a) =
            (1 - f a) * ∏ j ∈ s, (1 - f j) := mul_comm _ _
        rw [hswap] at hstep2
        exact le_trans hstep1 hstep2
    exact hgen (Finset.range k) hnonneg hle1
  have hsum_f : (∑ j ∈ Finset.range k, f j) =
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
    dsimp only [f]
    rw [← Finset.sum_div]
    have hsum_two : (∑ j ∈ Finset.range k, (j : ℝ)) * 2 =
        (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      have h := Finset.sum_range_id_mul_two k
      have hcast := congrArg (fun x : ℕ => (x : ℝ)) h
      push_cast at hcast
      simpa using hcast
    have hsum_half : (∑ j ∈ Finset.range k, (j : ℝ)) =
        (k : ℝ) * ((k - 1 : ℕ) : ℝ) / 2 := by
      linarith
    rw [hsum_half]
    field_simp
  have hsum_le : (∑ j ∈ Finset.range k, f j) ≤ 1 / 2 := by
    rw [hsum_f]
    have hkk : ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ (n : ℝ) := by
      have hk2R : (k : ℝ) ^ 2 ≤ (n : ℝ) := by
        have hsq : ((Real.sqrt (n : ℝ)) ^ 2) = (n : ℝ) := Real.sq_sqrt (by positivity)
        have hk2' := hk2
        nlinarith [hk2', Real.sqrt_nonneg (n : ℝ), hsq]
      have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk]
        norm_num
      rw [hkm]
      nlinarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    nlinarith
  have hcast_prod : (Nat.descFactorial n k : ℝ) =
      ∏ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range]
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro j hj
    have hjle : j ≤ n := le_trans (le_of_lt (Finset.mem_range.mp hj)) hkn
    exact Nat.cast_sub hjle
  have hprod_rw : (∏ j ∈ Finset.range k, (1 - f j)) =
      (Nat.descFactorial n k : ℝ) / (n : ℝ) ^ k := by
    rw [hcast_prod]
    have hden : (n : ℝ) ^ k = ∏ j ∈ Finset.range k, (n : ℝ) := by
      simp [Finset.prod_const, Finset.card_range]
    rw [hden, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    dsimp only [f]
    field_simp
  have hprod_ge_half : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range k, (1 - f j) := by
    have := hprod_ge
    linarith
  have hdesc_ge : (n : ℝ) ^ k / 2 ≤ (Nat.descFactorial n k : ℝ) := by
    rw [hprod_rw] at hprod_ge_half
    have hnpow : 0 < (n : ℝ) ^ k := by positivity
    have h2 := mul_le_mul_of_nonneg_right hprod_ge_half (le_of_lt hnpow)
    rw [div_mul_cancel₀ _ (ne_of_gt hnpow)] at h2
    linarith
  have hdesc_pos : 0 < (Nat.descFactorial n k : ℝ) := by
    have hnpow : 0 < (n : ℝ) ^ k := by positivity
    linarith
  rw [div_le_iff₀ hdesc_pos]
  linarith

private lemma iidAtomProb_affine_eq {n k : ℕ} (a₀ d : ℝ) (hd : d ≠ 0)
    (b : Fin k → ℝ) (y : ℝ) :
    iidAtomProb (fun i : Fin n => a₀ + d * (i.val : ℝ)) b y =
      iidAtomProb (fun i : Fin n => (i.val : ℝ)) b
        ((y - a₀ * ∑ r : Fin k, b r) / d) := by
  classical
  unfold iidAtomProb
  have hsum_eq : ∀ f : Fin k → Fin n,
      (∑ r : Fin k, b r * (a₀ + d * ((f r).val : ℝ))) =
        a₀ * (∑ r : Fin k, b r) +
          d * (∑ r : Fin k, b r * ((f r).val : ℝ)) := by
    intro f
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hcard : (Finset.univ.filter fun f : Fin k → Fin n =>
        (∑ r : Fin k, b r * (a₀ + d * ((f r).val : ℝ))) = y).card =
      (Finset.univ.filter fun f : Fin k → Fin n =>
        (∑ r : Fin k, b r * ((f r).val : ℝ)) =
          (y - a₀ * (∑ r : Fin k, b r)) / d).card := by
    apply congrArg Finset.card
    apply Finset.ext
    intro f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsum_eq f]
    constructor
    · intro h
      rw [eq_div_iff hd]
      linarith
    · intro h
      have h' : (∑ r : Fin k, b r * ((f r).val : ℝ)) * d =
          y - a₀ * (∑ r : Fin k, b r) := (eq_div_iff hd).mp h
      linarith
  rw [hcard]

theorem theorem_target1_sparse_AP_hpz :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (a₀ d : ℝ), d ≠ 0 →
        ∀ (w : Fin n → ℝ), 1 ≤ n - maxMult w →
          ((n - maxMult w : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) → ∀ (x : ℝ),
            permAtomProb w (fun i : Fin n => a₀ + d * (i.val : ℝ)) x ≤
              C / ((n : ℝ) * Real.sqrt (multisetM w)) := by
  classical
  obtain ⟨C₂, hC₂pos, hC₂bound⟩ := theorem_target1_conjectureW_multiset
  refine ⟨2 * C₂, ?_, ?_⟩
  · exact mul_pos (by norm_num) hC₂pos
  intro n hn a₀ d hd w hk1 hk2 x
  let k : ℕ := n - maxMult w
  have hkpos : 1 ≤ k := by simpa [k] using hk1
  have hk_le_n : k ≤ n := by
    dsimp [k]
    have := maxMult_le w
    omega
  have hk2' : (k : ℝ) ≤ Real.sqrt (n : ℝ) := by simpa [k] using hk2
  obtain ⟨c0, eFin, b, hZcard, heFin, heFin_ne, hbdef, hb, hactive⟩ :=
    exists_sparse_tuple_data (by omega : 1 ≤ n) w
  let a : Fin n → ℝ := fun i => a₀ + d * (i.val : ℝ)
  change permAtomProb w a x ≤ (2 * C₂) / ((n : ℝ) * Real.sqrt (multisetM w))
  let Z : Finset (Fin n) := Finset.univ.filter fun i => w i = c0
  have hZcard' : Z.card = maxMult w := by simpa [Z] using hZcard
  let U : Finset (Fin n) := Finset.univ \ Z
  have hUcard : U.card = k := by
    dsimp only [U, k]
    rw [Finset.card_sdiff]
    simp [hZcard']
  have hb_def : ∀ r : Fin k, b r = w (eFin r) - c0 := hbdef
  let S : ℝ := ∑ i : Fin n, a i
  let y : ℝ := x - c0 * S
  have hpermSum : ∀ π : Equiv.Perm (Fin n),
      permSum w a π = c0 * S + ∑ r : Fin k, b r * a (π (eFin r)) := by
    intro π
    unfold permSum
    have hsplit : (∑ i : Fin n, w i * a (π i)) =
        ∑ i : Fin n, (c0 * a (π i) + (w i - c0) * a (π i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsplit, Finset.sum_add_distrib]
    have hc0sum : (∑ i : Fin n, c0 * a (π i)) = c0 * S := by
      dsimp only [S]
      rw [← Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp π (fun i : Fin n => a i)
    have hsumZ : (∑ i ∈ Z, (w i - c0) * a (π i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hwi : w i = c0 := (Finset.mem_filter.mp hi).2
      simp [hwi]
    have hsum_split : (∑ i : Fin n, (w i - c0) * a (π i)) =
        ∑ i ∈ Z, (w i - c0) * a (π i) + ∑ i ∈ U, (w i - c0) * a (π i) := by
      have h := Finset.sum_sdiff (s₁ := Z) (s₂ := (Finset.univ : Finset (Fin n)))
        (f := fun i : Fin n => (w i - c0) * a (π i)) (Finset.subset_univ Z)
      rw [← h, add_comm]
    have hsumU : (∑ i ∈ U, (w i - c0) * a (π i)) =
        ∑ r : Fin k, b r * a (π (eFin r)) := by
      rw [Finset.sum_subtype (p := fun i : Fin n => i ∈ U) U (by intro i; rfl)
        (fun i => (w i - c0) * a (π i))]
      let eTo : Fin k → {i : Fin n // i ∈ U} := fun r =>
        ⟨eFin r, by
          simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro hmemZ
          have hwc : w (eFin r) = c0 := by simpa [Z] using hmemZ
          exact heFin_ne r hwc⟩
      have hcardU : Fintype.card {i : Fin n // i ∈ U} = k := by
        rw [Fintype.card_coe, hUcard]
      have hbij : Function.Bijective eTo := by
        rw [Fintype.bijective_iff_injective_and_card]
        constructor
        · intro r1 r2 h
          apply heFin
          exact congrArg (fun x : {i : Fin n // i ∈ U} => x.1) h
        · simp [hcardU]
      let eUEquiv : Fin k ≃ {i : Fin n // i ∈ U} := Equiv.ofBijective eTo hbij
      calc
        (∑ i : {i : Fin n // i ∈ U}, (w i.1 - c0) * a (π i.1))
            = ∑ r : Fin k, (w (eFin r) - c0) * a (π (eFin r)) := by
              rw [← Equiv.sum_comp eUEquiv
                (fun i : {i : Fin n // i ∈ U} => (w i.1 - c0) * a (π i.1))]
              apply Finset.sum_congr rfl
              intro r _
              dsimp [eUEquiv, eTo]
        _ = ∑ r : Fin k, b r * a (π (eFin r)) := by
              apply Finset.sum_congr rfl
              intro r _
              rw [hb_def r]
    rw [hc0sum]
    congr 1
    rw [hsum_split, hsumZ, zero_add, hsumU]
  let P : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      (∑ r : Fin k, b r * a (π (eFin r))) = y
  have hpermAtom : permAtomProb w a x = (P.card : ℝ) / (Nat.factorial n : ℝ) := by
    unfold permAtomProb
    have hfilter : (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        permSum w a π = x) = P := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
      rw [hpermSum π]
      constructor
      · intro h
        dsimp only [y]
        linarith
      · intro h
        linarith
    rw [hfilter]
  let A : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun f : Fin k → Fin n =>
      (∑ r : Fin k, b r * a (f r)) = y
  let I : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun f : Fin k → Fin n =>
      Function.Injective f ∧ (∑ r : Fin k, b r * a (f r)) = y
  have hcard_perm := card_perm_fiber_le eFin heFin
    (fun r i => b r * a i) y
  have hP_le : P.card ≤ I.card * Nat.factorial (n - k) := by
    simpa [P, I] using hcard_perm
  have hIA : I ⊆ A := by
    intro f hf
    simp only [I, A, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact hf.2
  have hP_A : (P.card : ℝ) ≤
      (A.card : ℝ) * (Nat.factorial (n - k) : ℝ) := by
    calc
      (P.card : ℝ) ≤ ((I.card * Nat.factorial (n - k) : ℕ) : ℝ) := by
        exact_mod_cast hP_le
      _ = (I.card : ℝ) * (Nat.factorial (n - k) : ℝ) := by push_cast; ring
      _ ≤ (A.card : ℝ) * (Nat.factorial (n - k) : ℝ) := by
        have hIA' : (I.card : ℝ) ≤ (A.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hIA
        exact mul_le_mul_of_nonneg_right hIA' (by positivity)
  have hfactR : (Nat.factorial (n - k) : ℝ) * (Nat.descFactorial n k : ℝ) =
      (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk_le_n
  have hdesc_pos : 0 < (Nat.descFactorial n k : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hk_le_n
  have hperm_le_A : permAtomProb w a x ≤
      (A.card : ℝ) / (Nat.descFactorial n k : ℝ) := by
    rw [hpermAtom]
    calc
      (P.card : ℝ) / (Nat.factorial n : ℝ)
          ≤ ((A.card : ℝ) * (Nat.factorial (n - k) : ℝ)) /
              (Nat.factorial n : ℝ) := by
            apply div_le_div_of_nonneg_right hP_A (by positivity)
      _ = (A.card : ℝ) / (Nat.descFactorial n k : ℝ) := by
            rw [← hfactR]
            have hfacnk : (Nat.factorial (n - k) : ℝ) ≠ 0 := by positivity
            field_simp [hfacnk, hdesc_pos.ne']
  have hA_le : (A.card : ℝ) / (Nat.descFactorial n k : ℝ) ≤
      2 * iidAtomProb a b y := by
    have hnpow_pos : 0 < (n : ℝ) ^ k := by positivity
    have hratio := descFactorial_ge_half_pow hn hkpos hk2'
    have hiidA : iidAtomProb a b y = (A.card : ℝ) / (n : ℝ) ^ k := rfl
    rw [hiidA]
    calc
      (A.card : ℝ) / (Nat.descFactorial n k : ℝ)
          = ((A.card : ℝ) / (n : ℝ) ^ k) *
              ((n : ℝ) ^ k / (Nat.descFactorial n k : ℝ)) := by
            field_simp [hdesc_pos.ne', hnpow_pos.ne']
      _ ≤ ((A.card : ℝ) / (n : ℝ) ^ k) * 2 := by
            apply mul_le_mul_of_nonneg_left hratio
            positivity
      _ = 2 * ((A.card : ℝ) / (n : ℝ) ^ k) := by ring
  let y' : ℝ := (y - a₀ * ∑ r : Fin k, b r) / d
  have hiid_affine : iidAtomProb a b y =
      iidAtomProb (fun i : Fin n => (i.val : ℝ)) b y' := by
    dsimp [a, y']
    exact iidAtomProb_affine_eq a₀ d hd b y
  have hiid_bound := hC₂bound n k hn hkpos b hb y'
  rw [hactive] at hiid_bound
  calc
    permAtomProb w a x
        ≤ (A.card : ℝ) / (Nat.descFactorial n k : ℝ) := hperm_le_A
    _ ≤ 2 * iidAtomProb a b y := hA_le
    _ = 2 * iidAtomProb (fun i : Fin n => (i.val : ℝ)) b y' := by
          rw [hiid_affine]
    _ ≤ 2 * (C₂ / ((n : ℝ) * Real.sqrt (multisetM w))) :=
          mul_le_mul_of_nonneg_left hiid_bound (by norm_num)
    _ = (2 * C₂) / ((n : ℝ) * Real.sqrt (multisetM w)) := by ring
end

end PermAnticoncentration
