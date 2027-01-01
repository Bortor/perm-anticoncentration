module

public import PermAnticoncentration.Defs

@[expose] public section

open scoped BigOperators
open scoped Classical

namespace PermAnticoncentration

noncomputable section

/-- Exact atom probability for a weighted i.i.d. sum over `[n]^k`. -/
def iidAtomProb {n k : ℕ} (a : Fin n → ℝ) (b : Fin k → ℝ) (x : ℝ) : ℝ :=
  ((Finset.univ.filter fun f : Fin k → Fin n => (∑ r : Fin k, b r * a (f r)) = x).card : ℝ) /
    ((n : ℝ) ^ k)

/-- Maximum multiplicity of a real tuple indexed by `Fin n`. -/
def maxMult {n : ℕ} (w : Fin n → ℝ) : ℕ :=
  if n = 0 then 0
  else Finset.univ.sup (fun i : Fin n => (Finset.univ.filter fun j : Fin n => w j = w i).card)

/-- Any level set of `w` has cardinality at most `maxMult w`. -/
lemma fiber_card_le_maxMult {n : ℕ} (w : Fin n → ℝ) (c : ℝ) :
    (Finset.univ.filter fun j : Fin n => w j = c).card ≤ maxMult w := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [maxMult]
  · rw [maxMult]
    simp only [hn, ↓reduceIte]
    by_cases hc : ∃ i : Fin n, w i = c
    · rcases hc with ⟨i, rfl⟩
      exact Finset.le_sup (f := fun i : Fin n =>
        (Finset.univ.filter fun j : Fin n => w j = w i).card) (Finset.mem_univ i)
    · have hc' : ∀ j : Fin n, w j ≠ c := fun j h => hc ⟨j, h⟩
      have hempty : (Finset.univ.filter fun j : Fin n => w j = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _
        exact hc' j
      simp [hempty]

/-- `maxMult w` is attained by the level set of some value. -/
lemma exists_fiber_card_eq_maxMult {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) :
    ∃ c : ℝ, (Finset.univ.filter fun j : Fin n => w j = c).card = maxMult w := by
  classical
  have hn0 : n ≠ 0 := by omega
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
    Finset.univ_nonempty
    (fun i : Fin n => (Finset.univ.filter fun j : Fin n => w j = w i).card)
  refine ⟨w i, ?_⟩
  rw [maxMult]
  simp only [hn0, ↓reduceIte]
  exact hi.symm

/-- For nonempty tuples, the maximum multiplicity is positive. -/
lemma maxMult_pos {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) : 1 ≤ maxMult w := by
  classical
  have hn0 : n ≠ 0 := by omega
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
    Finset.univ_nonempty
    (fun i : Fin n => (Finset.univ.filter fun j : Fin n => w j = w i).card)
  have hpos : 1 ≤ (Finset.univ.filter fun j : Fin n => w j = w i).card := by
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [maxMult]
  simp only [hn0, ↓reduceIte]
  rw [hi]
  exact hpos

/-- The maximum multiplicity never exceeds the tuple length. -/
lemma maxMult_le {n : ℕ} (w : Fin n → ℝ) : maxMult w ≤ n := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [maxMult]
  · rw [maxMult]
    simp only [hn, ↓reduceIte]
    rw [Finset.sup_le_iff]
    intro i _
    calc (Finset.univ.filter fun j : Fin n => w j = w i).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp

/-! ### Reindexing invariance of permutation atom probabilities -/

private lemma permSum_comp_mul_right {n : ℕ} (w v : Fin n → ℝ) (e π : Equiv.Perm (Fin n)) :
    permSum (fun i => w (e i)) v π = permSum w v (π * e.symm) := by
  unfold permSum
  simp only [Equiv.Perm.mul_apply]
  rw [← Equiv.sum_comp e (fun j => w j * v (π (e.symm j)))]
  apply Finset.sum_congr rfl
  intro i _
  simp

private lemma permSum_comp_mul_left {n : ℕ} (w v : Fin n → ℝ) (e π : Equiv.Perm (Fin n)) :
    permSum w (fun i => v (e i)) π = permSum w v (e * π) := by
  unfold permSum
  apply Finset.sum_congr rfl
  intro i _
  simp [Equiv.Perm.mul_apply]

lemma permAtomProb_comp_left {n : ℕ} (w v : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (x : ℝ) :
    permAtomProb (fun i => w (e i)) v x = permAtomProb w v x := by
  have hcard :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        permSum (fun i => w (e i)) v π = x).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => permSum w v π = x).card := by
    apply Finset.card_bij (fun π _ => π * e.symm)
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rw [← permSum_comp_mul_right]
      exact hπ
    · intro π₁ _ π₂ _ h
      have hcancel : ∀ σ : Equiv.Perm (Fin n), (σ * e.symm) * e = σ := by
        intro σ
        ext i
        simp [Equiv.Perm.mul_apply]
      exact (hcancel π₁).symm.trans ((congrArg (fun σ : Equiv.Perm (Fin n) => σ * e) h).trans
        (hcancel π₂))
    · intro σ hσ
      refine ⟨σ * e, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rw [permSum_comp_mul_right]
        have hmul : (σ * e) * e.symm = σ := by
          ext i
          simp [Equiv.Perm.mul_apply]
        rw [hmul]
        exact hσ
      · ext i
        simp [Equiv.Perm.mul_apply]
  simp [permAtomProb, hcard]

lemma permAtomProb_comp_right {n : ℕ} (w v : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (x : ℝ) :
    permAtomProb w (fun i => v (e i)) x = permAtomProb w v x := by
  have hcard :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
        permSum w (fun i => v (e i)) π = x).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => permSum w v π = x).card := by
    apply Finset.card_bij (fun π _ => e * π)
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rw [← permSum_comp_mul_left]
      exact hπ
    · intro π₁ _ π₂ _ h
      have hcancel : ∀ σ : Equiv.Perm (Fin n), e.symm * (e * σ) = σ := by
        intro σ
        ext i
        simp [Equiv.Perm.mul_apply]
      exact (hcancel π₁).symm.trans ((congrArg (fun σ : Equiv.Perm (Fin n) => e.symm * σ) h).trans
        (hcancel π₂))
    · intro σ hσ
      refine ⟨e.symm * σ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rw [permSum_comp_mul_left]
        have hmul : e * (e.symm * σ) = σ := by
          ext i
          simp [Equiv.Perm.mul_apply]
        rw [hmul]
        exact hσ
      · ext i
        simp [Equiv.Perm.mul_apply]
  simp [permAtomProb, hcard]

private lemma strictMono_of_monotone_injective {n : ℕ} {f : Fin n → ℝ}
    (hf : Monotone f) (hinj : Function.Injective f) : StrictMono f := by
  intro i j hij
  have hle : f i ≤ f j := hf hij.le
  have hne : f i ≠ f j := fun h => (ne_of_lt hij) (hinj h)
  exact lt_of_le_of_ne hle hne

/-! ### Symmetric chain decomposition and the Sperner bound -/

/-- A chain in a partially ordered type, presented by an increasing enumeration. -/
structure SChain (α : Type*) [PartialOrder α] where
  len : ℕ
  hlen : 0 < len
  pt : Fin len → α
  mono : ∀ i j : Fin len, i ≤ j → pt i ≤ pt j
  inj : Function.Injective pt

namespace SChain

variable {α : Type*} [PartialOrder α]

/-- The underlying finset of a chain. -/
def pts [Fintype α] (c : SChain α) : Finset α :=
  Finset.univ.image c.pt

lemma mem_pts [Fintype α] (c : SChain α) (x : α) :
    x ∈ c.pts ↔ ∃ i : Fin c.len, c.pt i = x := by
  simp [pts]

end SChain

/-- A symmetric chain decomposition of a finite ranked poset. -/
structure SCD (α : Type*) [PartialOrder α] [Fintype α] (rk : α → ℕ) (R : ℕ) where
  chains : Finset (SChain α)
  cover : ∀ x : α, ∃ c ∈ chains, x ∈ c.pts
  disjoint : ∀ c ∈ chains, ∀ d ∈ chains, c ≠ d →
    ∀ x : α, ¬ (x ∈ c.pts ∧ x ∈ d.pts)
  rank : ∀ c ∈ chains, ∃ r : ℕ,
    (∀ i : Fin c.len, rk (c.pt i) = r + i.val) ∧ 2 * r + (c.len - 1) = R

lemma SCD.exists_mid_mem {α : Type*} [PartialOrder α] [Fintype α]
    {rk : α → ℕ} {R : ℕ} (D : SCD α rk R) {c : SChain α} (hc : c ∈ D.chains) :
    ∃ i : Fin c.len, rk (c.pt i) = R / 2 := by
  obtain ⟨r, hr, hsym⟩ := D.rank c hc
  have h1 : r ≤ R / 2 := by omega
  have h2 : R / 2 - r < c.len := by
    have hlen := c.hlen
    omega
  refine ⟨⟨R / 2 - r, h2⟩, ?_⟩
  have hi : (⟨R / 2 - r, h2⟩ : Fin c.len).val = R / 2 - r := rfl
  rw [hr ⟨R / 2 - r, h2⟩, hi]
  omega

/-- Sperner-type bound from a symmetric chain decomposition. -/
lemma SCD.card_antichain_le {α : Type*} [PartialOrder α] [Fintype α]
    {rk : α → ℕ} {R : ℕ} (D : SCD α rk R) (A : Finset α)
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) :
    A.card ≤ (Finset.univ.filter fun x : α => rk x = R / 2).card := by
  classical
  have hchain_unique : ∀ c ∈ D.chains, ∀ x ∈ A, ∀ y ∈ A,
      x ∈ c.pts → y ∈ c.pts → x = y := by
    intro c hc x hx y hy hxc hyc
    rcases (SChain.mem_pts c x).mp hxc with ⟨i, rfl⟩
    rcases (SChain.mem_pts c y).mp hyc with ⟨j, rfl⟩
    rcases le_total i j with hij | hij
    · exact hA _ hx _ hy (c.mono i j hij)
    · exact (hA _ hy _ hx (c.mono j i hij)).symm
  let chainOf : α → SChain α := fun z => Classical.choose (D.cover z)
  have chainOf_mem : ∀ z, chainOf z ∈ D.chains := fun z =>
    (Classical.choose_spec (D.cover z)).1
  have chainOf_cov : ∀ z, z ∈ (chainOf z).pts := fun z =>
    (Classical.choose_spec (D.cover z)).2
  let f : {x // x ∈ A} → {c // c ∈ D.chains} := fun x => ⟨chainOf x.1, chainOf_mem x.1⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hval : chainOf x.1 = chainOf y.1 := congrArg Subtype.val hxy
    apply Subtype.ext
    exact hchain_unique (chainOf x.1) (chainOf_mem x.1) x.1 x.2 y.1 y.2
      (chainOf_cov x.1) (by simpa [hval] using chainOf_cov y.1)
  have hcardA : A.card ≤ D.chains.card := by
    have h := Fintype.card_le_of_injective f hf_inj
    simpa [Fintype.card_coe] using h
  let midSet : Finset α := Finset.univ.filter fun x : α => rk x = R / 2
  let midPt : {c // c ∈ D.chains} → α := fun c =>
    c.1.pt (Classical.choose (D.exists_mid_mem c.2))
  have midPt_mem : ∀ c, midPt c ∈ midSet := by
    intro c
    simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Classical.choose_spec (D.exists_mid_mem c.2)
  let g : {c // c ∈ D.chains} → {x // x ∈ midSet} := fun c => ⟨midPt c, midPt_mem c⟩
  have hg_inj : Function.Injective g := by
    intro c1 c2 h
    have hpt : midPt c1 = midPt c2 := congrArg Subtype.val h
    have hc1 : midPt c1 ∈ c1.1.pts :=
      (SChain.mem_pts c1.1 (midPt c1)).mpr
        ⟨Classical.choose (D.exists_mid_mem c1.2), by simp [midPt]⟩
    have hc2 : midPt c1 ∈ c2.1.pts :=
      (SChain.mem_pts c2.1 (midPt c1)).mpr
        ⟨Classical.choose (D.exists_mid_mem c2.2), by simpa [midPt] using hpt.symm⟩
    by_cases hcc : c1.1 = c2.1
    · apply Subtype.ext
      exact hcc
    · exact (D.disjoint c1.1 c1.2 c2.1 c2.2 hcc (midPt c1) ⟨hc1, hc2⟩).elim
  have hcardMid : D.chains.card ≤ midSet.card := by
    have h := Fintype.card_le_of_injective g hg_inj
    simpa [Fintype.card_coe] using h
  exact le_trans hcardA hcardMid

/-! ### Constructing symmetric chain decompositions of products -/

namespace SChain

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- Swap the two coordinates of a chain. -/
def swap (c : SChain (α × β)) : SChain (β × α) where
  len := c.len
  hlen := c.hlen
  pt i := ((c.pt i).2, (c.pt i).1)
  mono := by
    intro i j hij
    have h := c.mono i j hij
    exact Prod.mk_le_mk.mpr ⟨h.2, h.1⟩
  inj := by
    intro i j hij
    apply c.inj
    exact Prod.ext (congrArg Prod.snd hij) (congrArg Prod.fst hij)

/-- The `t`-th L-shaped chain in the product of two chains `C` and `D`,
assuming `C.len ≤ D.len`. -/
def prodChainL (C : SChain α) (D : SChain β) (hCD : C.len ≤ D.len)
    (t : ℕ) (ht : t < C.len) : SChain (α × β) :=
  let idx : Fin (C.len + D.len - 1 - 2 * t) → α × β := fun i =>
    if hi : i.val ≤ D.len - 1 - t then
      (C.pt ⟨t, ht⟩, D.pt ⟨i.val, by have := i.isLt; omega⟩)
    else
      (C.pt ⟨t + (i.val - (D.len - 1 - t)), by have := i.isLt; omega⟩,
       D.pt ⟨D.len - 1 - t, by omega⟩)
  { len := C.len + D.len - 1 - 2 * t
    hlen := by
      have hC := C.hlen
      have hD := D.hlen
      omega
    pt := idx
    mono := by
      intro i j hij
      have hijv : i.val ≤ j.val := hij
      dsimp only [idx]
      by_cases hj : j.val ≤ D.len - 1 - t
      · have hi : i.val ≤ D.len - 1 - t := le_trans hijv hj
        rw [dif_pos hi, dif_pos hj]
        exact Prod.mk_le_mk.mpr
          ⟨le_rfl, D.mono _ _ (Fin.mk_le_mk.mpr (by omega))⟩
      · by_cases hi : i.val ≤ D.len - 1 - t
        · rw [dif_pos hi, dif_neg hj]
          exact Prod.mk_le_mk.mpr
            ⟨C.mono _ _ (Fin.mk_le_mk.mpr (by omega)),
             D.mono _ _ (Fin.mk_le_mk.mpr (by omega))⟩
        · rw [dif_neg hi, dif_neg hj]
          exact Prod.mk_le_mk.mpr
            ⟨C.mono _ _ (Fin.mk_le_mk.mpr (by omega)), le_rfl⟩
    inj := by
      intro i j hij
      dsimp only [idx] at hij
      by_cases hi : i.val ≤ D.len - 1 - t
      · by_cases hj : j.val ≤ D.len - 1 - t
        · rw [dif_pos hi, dif_pos hj] at hij
          have h2 := congrArg Prod.snd hij
          have hval : i.val = j.val := by
            have h' := congrArg Fin.val (D.inj h2)
            simpa using h'
          exact Fin.ext hval
        · rw [dif_pos hi, dif_neg hj] at hij
          have h1 := congrArg Prod.fst hij
          have hval : t = t + (j.val - (D.len - 1 - t)) := by
            have h' := congrArg Fin.val (C.inj h1)
            simpa using h'
          omega
      · by_cases hj : j.val ≤ D.len - 1 - t
        · rw [dif_neg hi, dif_pos hj] at hij
          have h1 := congrArg Prod.fst hij
          have hval : t = t + (i.val - (D.len - 1 - t)) := by
            have h' := congrArg Fin.val (C.inj h1)
            simpa using h'
          omega
        · rw [dif_neg hi, dif_neg hj] at hij
          have h1 := congrArg Prod.fst hij
          have hval : t + (i.val - (D.len - 1 - t)) =
              t + (j.val - (D.len - 1 - t)) := by
            have h' := congrArg Fin.val (C.inj h1)
            simpa using h'
          exact Fin.ext (by omega) }

lemma prodChainL_rank (C : SChain α) (D : SChain β) (hCD : C.len ≤ D.len)
    (t : ℕ) (ht : t < C.len) (rkα : α → ℕ) (rkβ : β → ℕ) (r1 r2 : ℕ)
    (hC : ∀ i : Fin C.len, rkα (C.pt i) = r1 + i.val)
    (hD : ∀ i : Fin D.len, rkβ (D.pt i) = r2 + i.val) :
    ∀ i : Fin (C.len + D.len - 1 - 2 * t),
      rkα ((prodChainL C D hCD t ht).pt i).1 +
        rkβ ((prodChainL C D hCD t ht).pt i).2 = r1 + r2 + t + i.val := by
  intro i
  dsimp only [prodChainL]
  by_cases hi : i.val ≤ D.len - 1 - t
  · rw [dif_pos hi]
    dsimp only
    rw [hC, hD]
    dsimp only
    omega
  · rw [dif_neg hi]
    dsimp only
    rw [hC, hD]
    dsimp only
    omega

lemma prodChainL_sym (C : SChain α) (D : SChain β) (hCD : C.len ≤ D.len)
    (t : ℕ) (ht : t < C.len) (r1 r2 R1 R2 : ℕ)
    (h1 : 2 * r1 + (C.len - 1) = R1)
    (h2 : 2 * r2 + (D.len - 1) = R2) :
    2 * (r1 + r2 + t) + ((prodChainL C D hCD t ht).len - 1) = R1 + R2 := by
  have hC := C.hlen
  have hD := D.hlen
  change 2 * (r1 + r2 + t) + (C.len + D.len - 1 - 2 * t - 1) = R1 + R2
  omega

/-- Membership of a point of the product chain in the `t`-th L-shaped chain. -/
lemma prodChainL_mem_pts_iff [Fintype α] [Fintype β]
    (C : SChain α) (D : SChain β) (hCD : C.len ≤ D.len)
    (t : ℕ) (ht : t < C.len) (i : Fin C.len) (j : Fin D.len) :
    (C.pt i, D.pt j) ∈ (prodChainL C D hCD t ht).pts ↔
      (i.val = t ∧ j.val ≤ D.len - 1 - t) ∨
        (j.val = D.len - 1 - t ∧ t < i.val) := by
  constructor
  · intro h
    rcases (SChain.mem_pts _ _).mp h with ⟨k, hk⟩
    dsimp only [prodChainL] at hk
    by_cases hkcond : k.val ≤ D.len - 1 - t
    · rw [dif_pos hkcond] at hk
      simp only [Prod.mk.injEq] at hk
      have hi := congrArg Fin.val (C.inj hk.1)
      have hj := congrArg Fin.val (D.inj hk.2)
      dsimp only at hi hj
      left
      exact ⟨by omega, by omega⟩
    · rw [dif_neg hkcond] at hk
      simp only [Prod.mk.injEq] at hk
      have hdi := congrArg Fin.val (C.inj hk.1)
      have hdj := congrArg Fin.val (D.inj hk.2)
      dsimp only at hdi hdj
      right
      exact ⟨by omega, by omega⟩
  · intro h
    rcases h with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · -- vertical part
      have hlt : j.val < (prodChainL C D hCD t ht).len := by
        dsimp only [prodChainL]
        omega
      refine (SChain.mem_pts (prodChainL C D hCD t ht) _).mpr ⟨⟨j.val, hlt⟩, ?_⟩
      dsimp only [prodChainL]
      rw [dif_pos (by omega)]
      apply Prod.ext
      · apply congrArg C.pt
        apply Fin.ext
        change t = i.val
        omega
      · apply congrArg D.pt
        apply Fin.ext
        change j.val = j.val
        rfl
    · -- horizontal part
      have hlt : D.len - 1 - t + (i.val - t) < (prodChainL C D hCD t ht).len := by
        dsimp only [prodChainL]
        omega
      refine (SChain.mem_pts (prodChainL C D hCD t ht) _).mpr
        ⟨⟨D.len - 1 - t + (i.val - t), hlt⟩, ?_⟩
      dsimp only [prodChainL]
      rw [dif_neg (by omega)]
      apply Prod.ext
      · apply congrArg C.pt
        apply Fin.ext
        change t + (D.len - 1 - t + (i.val - t) - (D.len - 1 - t)) = i.val
        omega
      · apply congrArg D.pt
        apply Fin.ext
        change D.len - 1 - t = j.val
        omega

/-- For a fixed pair of indices, the `L`-shape parameter `t` is unique. -/
lemma prodChainL_t_unique [Fintype α] [Fintype β]
    (C : SChain α) (D : SChain β) (hCD : C.len ≤ D.len)
    (t₁ t₂ : ℕ) (ht₁ : t₁ < C.len) (ht₂ : t₂ < C.len)
    (i : Fin C.len) (j : Fin D.len)
    (h₁ : (C.pt i, D.pt j) ∈ (prodChainL C D hCD t₁ ht₁).pts)
    (h₂ : (C.pt i, D.pt j) ∈ (prodChainL C D hCD t₂ ht₂).pts) :
    t₁ = t₂ := by
  have h1' := (prodChainL_mem_pts_iff C D hCD t₁ ht₁ i j).mp h₁
  have h2' := (prodChainL_mem_pts_iff C D hCD t₂ ht₂ i j).mp h₂
  rcases h1' with ⟨h₁i, h₁j⟩ | ⟨h₁j, h₁i⟩ <;>
    rcases h2' with ⟨h₂i, h₂j⟩ | ⟨h₂j, h₂i⟩ <;> omega

/-- The L-shaped product chain, with the shorter chain on the left. -/
def prodChain (C : SChain α) (D : SChain β) (t : ℕ)
    (htC : t < C.len) (htD : t < D.len) : SChain (α × β) :=
  if h : C.len ≤ D.len then prodChainL C D h t htC
  else (prodChainL D C (le_of_not_ge h) t htD).swap

lemma prodChain_len (C : SChain α) (D : SChain β) (t : ℕ)
    (htC : t < C.len) (htD : t < D.len) :
    (prodChain C D t htC htD).len = C.len + D.len - 1 - 2 * t := by
  unfold prodChain
  split_ifs with h
  · rfl
  · change D.len + C.len - 1 - 2 * t = C.len + D.len - 1 - 2 * t
    omega

lemma swap_mem_pts [Fintype α] [Fintype β]
    (c : SChain (α × β)) (x : α) (y : β) :
    (y, x) ∈ c.swap.pts ↔ (x, y) ∈ c.pts := by
  constructor <;> intro h
  · rcases (SChain.mem_pts c.swap (y, x)).mp h with ⟨i, hi⟩
    exact (SChain.mem_pts c (x, y)).mpr
      ⟨i, Prod.ext (congrArg Prod.snd hi) (congrArg Prod.fst hi)⟩
  · rcases (SChain.mem_pts c (x, y)).mp h with ⟨i, hi⟩
    exact (SChain.mem_pts c.swap (y, x)).mpr
      ⟨i, Prod.ext (congrArg Prod.snd hi) (congrArg Prod.fst hi)⟩

lemma prodChain_rank (C : SChain α) (D : SChain β) (t : ℕ)
    (htC : t < C.len) (htD : t < D.len) (rkα : α → ℕ) (rkβ : β → ℕ)
    (r1 r2 : ℕ)
    (hC : ∀ i : Fin C.len, rkα (C.pt i) = r1 + i.val)
    (hD : ∀ i : Fin D.len, rkβ (D.pt i) = r2 + i.val) :
    ∀ i : Fin (prodChain C D t htC htD).len,
      rkα ((prodChain C D t htC htD).pt i).1 +
        rkβ ((prodChain C D t htC htD).pt i).2 = r1 + r2 + t + i.val := by
  by_cases h : C.len ≤ D.len
  · have hpc : prodChain C D t htC htD = prodChainL C D h t htC := by
      simp [prodChain, h]
    rw [hpc]
    exact prodChainL_rank C D h t htC rkα rkβ r1 r2 hC hD
  · have hpc : prodChain C D t htC htD =
        (prodChainL D C (le_of_not_ge h) t htD).swap := by
      simp [prodChain, h]
    rw [hpc]
    intro i
    have hrank := prodChainL_rank D C (le_of_not_ge h) t htD rkβ rkα r2 r1 hD hC i
    change rkα ((prodChainL D C (le_of_not_ge h) t htD).pt i).2 +
      rkβ ((prodChainL D C (le_of_not_ge h) t htD).pt i).1 = r1 + r2 + t + i.val
    omega

lemma prodChain_sym (C : SChain α) (D : SChain β) (t : ℕ)
    (htC : t < C.len) (htD : t < D.len) (r1 r2 R1 R2 : ℕ)
    (h1 : 2 * r1 + (C.len - 1) = R1)
    (h2 : 2 * r2 + (D.len - 1) = R2) :
    2 * (r1 + r2 + t) + ((prodChain C D t htC htD).len - 1) = R1 + R2 := by
  rw [prodChain_len]
  have hC := C.hlen
  have hD := D.hlen
  omega

lemma prodChainL_fst_mem [Fintype α] [Fintype β]
    (C : SChain α) (D : SChain β) (hCD : C.len ≤ D.len)
    (t : ℕ) (ht : t < C.len) (z : α × β)
    (hz : z ∈ (prodChainL C D hCD t ht).pts) : z.1 ∈ C.pts := by
  rcases (SChain.mem_pts _ _).mp hz with ⟨i, rfl⟩
  dsimp only [prodChainL]
  split_ifs with hi <;> dsimp only
  · exact (SChain.mem_pts C _).mpr ⟨⟨t, ht⟩, rfl⟩
  · exact (SChain.mem_pts C _).mpr
      ⟨⟨t + (i.val - (D.len - 1 - t)), by omega⟩, rfl⟩

lemma prodChainL_snd_mem [Fintype α] [Fintype β]
    (C : SChain α) (D : SChain β) (hCD : C.len ≤ D.len)
    (t : ℕ) (ht : t < C.len) (z : α × β)
    (hz : z ∈ (prodChainL C D hCD t ht).pts) : z.2 ∈ D.pts := by
  rcases (SChain.mem_pts _ _).mp hz with ⟨i, rfl⟩
  dsimp only [prodChainL]
  split_ifs with hi <;> dsimp only
  · exact (SChain.mem_pts D _).mpr ⟨⟨i.val, by omega⟩, rfl⟩
  · exact (SChain.mem_pts D _).mpr ⟨⟨D.len - 1 - t, by omega⟩, rfl⟩

lemma prodChain_fst_mem [Fintype α] [Fintype β]
    (C : SChain α) (D : SChain β) (t : ℕ)
    (htC : t < C.len) (htD : t < D.len) (z : α × β)
    (hz : z ∈ (prodChain C D t htC htD).pts) : z.1 ∈ C.pts := by
  rcases z with ⟨x, y⟩
  by_cases h : C.len ≤ D.len
  · have hpc : prodChain C D t htC htD = prodChainL C D h t htC := by
      simp [prodChain, h]
    rw [hpc] at hz
    exact prodChainL_fst_mem C D h t htC (x, y) hz
  · have hpc : prodChain C D t htC htD =
        (prodChainL D C (le_of_not_ge h) t htD).swap := by
      simp [prodChain, h]
    rw [hpc] at hz
    have hmem : (y, x) ∈ (prodChainL D C (le_of_not_ge h) t htD).pts :=
      (swap_mem_pts (prodChainL D C (le_of_not_ge h) t htD) y x).mp hz
    exact prodChainL_snd_mem D C (le_of_not_ge h) t htD (y, x) hmem

lemma prodChain_snd_mem [Fintype α] [Fintype β]
    (C : SChain α) (D : SChain β) (t : ℕ)
    (htC : t < C.len) (htD : t < D.len) (z : α × β)
    (hz : z ∈ (prodChain C D t htC htD).pts) : z.2 ∈ D.pts := by
  rcases z with ⟨x, y⟩
  by_cases h : C.len ≤ D.len
  · have hpc : prodChain C D t htC htD = prodChainL C D h t htC := by
      simp [prodChain, h]
    rw [hpc] at hz
    exact prodChainL_snd_mem C D h t htC (x, y) hz
  · have hpc : prodChain C D t htC htD =
        (prodChainL D C (le_of_not_ge h) t htD).swap := by
      simp [prodChain, h]
    rw [hpc] at hz
    have hmem : (y, x) ∈ (prodChainL D C (le_of_not_ge h) t htD).pts :=
      (swap_mem_pts (prodChainL D C (le_of_not_ge h) t htD) y x).mp hz
    exact prodChainL_fst_mem D C (le_of_not_ge h) t htD (y, x) hmem

lemma prodChain_mem_pts_of_indices [Fintype α] [Fintype β]
    (C : SChain α) (D : SChain β) (i : Fin C.len) (j : Fin D.len) :
    ∃ (t : ℕ) (htC : t < C.len) (htD : t < D.len),
      (C.pt i, D.pt j) ∈ (prodChain C D t htC htD).pts := by
  by_cases h : C.len ≤ D.len
  · by_cases hij : i.val + j.val ≤ D.len - 1
    · refine ⟨i.val, i.isLt, lt_of_lt_of_le i.isLt h, ?_⟩
      have hpc : prodChain C D i.val i.isLt (lt_of_lt_of_le i.isLt h) =
          prodChainL C D h i.val i.isLt := by simp [prodChain, h]
      rw [hpc]
      exact (prodChainL_mem_pts_iff C D h i.val i.isLt i j).mpr
        (Or.inl ⟨rfl, by omega⟩)
    · refine ⟨D.len - 1 - j.val, by omega, by omega, ?_⟩
      have hpc : prodChain C D (D.len - 1 - j.val) (by omega) (by omega) =
          prodChainL C D h (D.len - 1 - j.val) (by omega) := by simp [prodChain, h]
      rw [hpc]
      exact (prodChainL_mem_pts_iff C D h (D.len - 1 - j.val) (by omega) i j).mpr
        (Or.inr ⟨by omega, by omega⟩)
  · have hDC : D.len ≤ C.len := le_of_not_ge h
    by_cases hji : j.val + i.val ≤ C.len - 1
    · refine ⟨j.val, by have := j.isLt; omega, j.isLt, ?_⟩
      have hpc : prodChain C D j.val (by have := j.isLt; omega) j.isLt =
          (prodChainL D C hDC j.val j.isLt).swap := by simp [prodChain, h]
      rw [hpc]
      have hmem : (D.pt j, C.pt i) ∈ (prodChainL D C hDC j.val j.isLt).pts :=
        (prodChainL_mem_pts_iff D C hDC j.val j.isLt j i).mpr (Or.inl ⟨rfl, by omega⟩)
      exact (swap_mem_pts (prodChainL D C hDC j.val j.isLt) (D.pt j) (C.pt i)).mpr hmem
    · refine ⟨C.len - 1 - i.val, by omega, by omega, ?_⟩
      have hpc : prodChain C D (C.len - 1 - i.val) (by omega) (by omega) =
          (prodChainL D C hDC (C.len - 1 - i.val) (by omega)).swap := by
        simp [prodChain, h]
      rw [hpc]
      have hmem : (D.pt j, C.pt i) ∈
          (prodChainL D C hDC (C.len - 1 - i.val) (by omega)).pts :=
        (prodChainL_mem_pts_iff D C hDC (C.len - 1 - i.val) (by omega) j i).mpr
          (Or.inr ⟨by omega, by omega⟩)
      exact (swap_mem_pts (prodChainL D C hDC (C.len - 1 - i.val) (by omega))
        (D.pt j) (C.pt i)).mpr hmem

lemma prodChain_mem_same_t [Fintype α] [Fintype β]
    (C : SChain α) (D : SChain β) (t₁ t₂ : ℕ)
    (ht1C : t₁ < C.len) (ht1D : t₁ < D.len)
    (ht2C : t₂ < C.len) (ht2D : t₂ < D.len)
    (i : Fin C.len) (j : Fin D.len)
    (h₁ : (C.pt i, D.pt j) ∈ (prodChain C D t₁ ht1C ht1D).pts)
    (h₂ : (C.pt i, D.pt j) ∈ (prodChain C D t₂ ht2C ht2D).pts) :
    t₁ = t₂ := by
  by_cases h : C.len ≤ D.len
  · have hpc1 : prodChain C D t₁ ht1C ht1D = prodChainL C D h t₁ ht1C := by
      simp [prodChain, h]
    have hpc2 : prodChain C D t₂ ht2C ht2D = prodChainL C D h t₂ ht2C := by
      simp [prodChain, h]
    rw [hpc1] at h₁
    rw [hpc2] at h₂
    exact prodChainL_t_unique C D h t₁ t₂ ht1C ht2C i j h₁ h₂
  · have hDC : D.len ≤ C.len := le_of_not_ge h
    have hpc1 : prodChain C D t₁ ht1C ht1D =
        (prodChainL D C hDC t₁ ht1D).swap := by simp [prodChain, h]
    have hpc2 : prodChain C D t₂ ht2C ht2D =
        (prodChainL D C hDC t₂ ht2D).swap := by simp [prodChain, h]
    rw [hpc1] at h₁
    rw [hpc2] at h₂
    have h₁' : (D.pt j, C.pt i) ∈ (prodChainL D C hDC t₁ ht1D).pts :=
      (swap_mem_pts (prodChainL D C hDC t₁ ht1D) (D.pt j) (C.pt i)).mp h₁
    have h₂' : (D.pt j, C.pt i) ∈ (prodChainL D C hDC t₂ ht2D).pts :=
      (swap_mem_pts (prodChainL D C hDC t₂ ht2D) (D.pt j) (C.pt i)).mp h₂
    exact prodChainL_t_unique D C hDC t₁ t₂ ht1D ht2D j i h₁' h₂'

end SChain

/-- Product of two symmetric chain decompositions. -/
def SCD.prod {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
    {rkα : α → ℕ} {rkβ : β → ℕ} {Rα Rβ : ℕ}
    (Dα : SCD α rkα Rα) (Dβ : SCD β rkβ Rβ) :
    SCD (α × β) (fun z => rkα z.1 + rkβ z.2) (Rα + Rβ) := by
  classical
  let chains : Finset (SChain (α × β)) :=
    Dα.chains.biUnion fun C =>
      Dβ.chains.biUnion fun D =>
        (Finset.univ : Finset (Fin (min C.len D.len))).image fun t =>
          SChain.prodChain C D t.val
            (lt_of_lt_of_le t.isLt (Nat.min_le_left _ _))
            (lt_of_lt_of_le t.isLt (Nat.min_le_right _ _))
  refine { chains := chains, cover := ?_, disjoint := ?_, rank := ?_ }
  · intro x
    obtain ⟨C, hC, hxC⟩ := Dα.cover x.1
    obtain ⟨D, hD, hxD⟩ := Dβ.cover x.2
    rcases (SChain.mem_pts C x.1).mp hxC with ⟨i, hi⟩
    rcases (SChain.mem_pts D x.2).mp hxD with ⟨j, hj⟩
    obtain ⟨t, htC, htD, hmem⟩ := SChain.prodChain_mem_pts_of_indices C D i j
    let tfin : Fin (min C.len D.len) := ⟨t, lt_min htC htD⟩
    have hchain_mem : SChain.prodChain C D tfin.val
        (lt_of_lt_of_le tfin.isLt (Nat.min_le_left _ _))
        (lt_of_lt_of_le tfin.isLt (Nat.min_le_right _ _)) ∈ chains := by
      apply Finset.mem_biUnion.mpr
      refine ⟨C, hC, ?_⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨D, hD, ?_⟩
      exact Finset.mem_image.mpr ⟨tfin, Finset.mem_univ _, rfl⟩
    refine ⟨_, hchain_mem, ?_⟩
    have hxpair : x = (C.pt i, D.pt j) := Prod.ext hi.symm hj.symm
    rw [hxpair]
    change (C.pt i, D.pt j) ∈ (SChain.prodChain C D t htC htD).pts
    exact hmem
  · intro c1 hc1 c2 hc2 hne x hx
    rcases Finset.mem_biUnion.mp hc1 with ⟨C1, hC1, hc1'⟩
    rcases Finset.mem_biUnion.mp hc1' with ⟨D1, hD1, hc1''⟩
    rcases Finset.mem_image.mp hc1'' with ⟨t1, -, rfl⟩
    rcases Finset.mem_biUnion.mp hc2 with ⟨C2, hC2, hc2'⟩
    rcases Finset.mem_biUnion.mp hc2' with ⟨D2, hD2, hc2''⟩
    rcases Finset.mem_image.mp hc2'' with ⟨t2, -, rfl⟩
    obtain ⟨hx1, hx2⟩ := hx
    have hx1f : x.1 ∈ C1.pts := SChain.prodChain_fst_mem C1 D1 t1.val _ _ x hx1
    have hx1s : x.2 ∈ D1.pts := SChain.prodChain_snd_mem C1 D1 t1.val _ _ x hx1
    have hx2f : x.1 ∈ C2.pts := SChain.prodChain_fst_mem C2 D2 t2.val _ _ x hx2
    have hx2s : x.2 ∈ D2.pts := SChain.prodChain_snd_mem C2 D2 t2.val _ _ x hx2
    have hCeq : C1 = C2 := by
      by_contra hCne
      exact Dα.disjoint C1 hC1 C2 hC2 hCne x.1 ⟨hx1f, hx2f⟩
    have hDeq : D1 = D2 := by
      by_contra hDne
      exact Dβ.disjoint D1 hD1 D2 hD2 hDne x.2 ⟨hx1s, hx2s⟩
    subst hCeq
    subst hDeq
    rcases (SChain.mem_pts C1 x.1).mp hx1f with ⟨i, hi⟩
    rcases (SChain.mem_pts D1 x.2).mp hx1s with ⟨j, hj⟩
    have hxpair : x = (C1.pt i, D1.pt j) := Prod.ext hi.symm hj.symm
    have hx1' : (C1.pt i, D1.pt j) ∈
        (SChain.prodChain C1 D1 t1.val
          (lt_of_lt_of_le t1.isLt (Nat.min_le_left _ _))
          (lt_of_lt_of_le t1.isLt (Nat.min_le_right _ _))).pts := by
      rw [hxpair] at hx1
      exact hx1
    have hx2' : (C1.pt i, D1.pt j) ∈
        (SChain.prodChain C1 D1 t2.val
          (lt_of_lt_of_le t2.isLt (Nat.min_le_left _ _))
          (lt_of_lt_of_le t2.isLt (Nat.min_le_right _ _))).pts := by
      rw [hxpair] at hx2
      exact hx2
    have ht : t1.val = t2.val :=
      SChain.prodChain_mem_same_t C1 D1 t1.val t2.val
        (lt_of_lt_of_le t1.isLt (Nat.min_le_left _ _))
        (lt_of_lt_of_le t1.isLt (Nat.min_le_right _ _))
        (lt_of_lt_of_le t2.isLt (Nat.min_le_left _ _))
        (lt_of_lt_of_le t2.isLt (Nat.min_le_right _ _))
        i j hx1' hx2'
    have htfin : t1 = t2 := Fin.ext ht
    exact hne (by rw [htfin])
  · intro c hc
    rcases Finset.mem_biUnion.mp hc with ⟨C, hC, hc'⟩
    rcases Finset.mem_biUnion.mp hc' with ⟨D, hD, hc''⟩
    rcases Finset.mem_image.mp hc'' with ⟨t, -, rfl⟩
    obtain ⟨r1, hr1, hs1⟩ := Dα.rank C hC
    obtain ⟨r2, hr2, hs2⟩ := Dβ.rank D hD
    refine ⟨r1 + r2 + t.val, ?_, ?_⟩
    · intro i
      exact SChain.prodChain_rank C D t.val
        (lt_of_lt_of_le t.isLt (Nat.min_le_left _ _))
        (lt_of_lt_of_le t.isLt (Nat.min_le_right _ _))
        rkα rkβ r1 r2 hr1 hr2 i
    · exact SChain.prodChain_sym C D t.val
        (lt_of_lt_of_le t.isLt (Nat.min_le_left _ _))
        (lt_of_lt_of_le t.isLt (Nat.min_le_right _ _))
        r1 r2 Rα Rβ hs1 hs2

/-! ### Transporting chain decompositions along order isomorphisms -/

namespace SChain

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- Map a chain along an order-preserving equivalence. -/
def mapEquiv (e : α ≃ β) (he : ∀ x y : α, x ≤ y ↔ e x ≤ e y)
    (c : SChain α) : SChain β where
  len := c.len
  hlen := c.hlen
  pt i := e (c.pt i)
  mono := by
    intro i j hij
    exact (he _ _).mp (c.mono i j hij)
  inj := by
    intro i j hij
    exact c.inj (e.injective hij)

end SChain

/-- Transport a symmetric chain decomposition along an order isomorphism. -/
def SCD.transfer {α β : Type*} [PartialOrder α] [PartialOrder β]
    [Fintype α] [Fintype β] {rkα : α → ℕ} {rkβ : β → ℕ} {R : ℕ}
    (D : SCD α rkα R) (e : α ≃ β)
    (he : ∀ x y : α, x ≤ y ↔ e x ≤ e y)
    (hrk : ∀ x : α, rkβ (e x) = rkα x) :
    SCD β rkβ R := by
  classical
  let f : SChain α → SChain β := fun c => c.mapEquiv e he
  let chains : Finset (SChain β) := D.chains.image f
  refine { chains := chains, cover := ?_, disjoint := ?_, rank := ?_ }
  · intro y
    obtain ⟨c, hc, hy⟩ := D.cover (e.symm y)
    refine ⟨f c, Finset.mem_image.mpr ⟨c, hc, rfl⟩, ?_⟩
    rcases (SChain.mem_pts c (e.symm y)).mp hy with ⟨i, hi⟩
    exact (SChain.mem_pts (f c) y).mpr ⟨i, by
      change e (c.pt i) = y
      rw [hi]
      simp⟩
  · intro c1 hc1 c2 hc2 hne x hx
    rcases Finset.mem_image.mp hc1 with ⟨d1, hd1, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨d2, hd2, rfl⟩
    obtain ⟨hx1, hx2⟩ := hx
    have h1 : e.symm x ∈ d1.pts := by
      rcases (SChain.mem_pts (f d1) x).mp hx1 with ⟨i, hi⟩
      refine (SChain.mem_pts d1 (e.symm x)).mpr ⟨i, ?_⟩
      apply e.injective
      simpa [f, SChain.mapEquiv, hi]
    have h2 : e.symm x ∈ d2.pts := by
      rcases (SChain.mem_pts (f d2) x).mp hx2 with ⟨i, hi⟩
      refine (SChain.mem_pts d2 (e.symm x)).mpr ⟨i, ?_⟩
      apply e.injective
      simpa [f, SChain.mapEquiv, hi]
    have hd : d1 = d2 := by
      by_contra hdne
      exact D.disjoint d1 hd1 d2 hd2 hdne (e.symm x) ⟨h1, h2⟩
    subst hd
    exact hne rfl
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨d, hd, rfl⟩
    obtain ⟨r, hr, hsym⟩ := D.rank d hd
    refine ⟨r, ?_, hsym⟩
    intro i
    change rkβ (e (d.pt i)) = r + i.val
    rw [hrk, hr i]

/-- Split a function on `Fin (k+1)` into its value at `0` and its tail. -/
def finSuccProdEquiv (n k : ℕ) :
    (Fin (k + 1) → Fin n) ≃ (Fin n × (Fin k → Fin n)) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := fun i => Fin.cases p.1 (fun j => p.2 j) i
  left_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp
  right_inv p := by
    rcases p with ⟨a, g⟩
    apply Prod.ext
    · simp
    · funext j
      simp

lemma finSuccProdEquiv_le_iff (n k : ℕ) (f g : Fin (k + 1) → Fin n) :
    f ≤ g ↔ finSuccProdEquiv n k f ≤ finSuccProdEquiv n k g := by
  constructor
  · intro h
    exact Prod.mk_le_mk.mpr ⟨h 0, fun i => h i.succ⟩
  · intro h i
    refine Fin.cases ?_ ?_ i
    · exact h.1
    · intro j
      exact h.2 j

lemma rank_finSuccProdEquiv_symm (n k : ℕ) (z : Fin n × (Fin k → Fin n)) :
    (∑ i : Fin (k + 1), (((finSuccProdEquiv n k).symm z) i).val) =
      z.1.val + ∑ i : Fin k, (z.2 i).val := by
  rcases z with ⟨a, g⟩
  have hsymm : (finSuccProdEquiv n k).symm (a, g) =
      (fun i : Fin (k + 1) => Fin.cases a g i) := rfl
  rw [hsymm]
  rw [Fin.sum_univ_succ]
  simp [Fin.cases_zero, Fin.cases_succ]

/-! ### Symmetric chain decomposition of `[n]^k` -/

/-- Symmetric chain decomposition of the single chain `Fin n`. -/
def scdFin (n : ℕ) (hn : 1 ≤ n) : SCD (Fin n) (fun i => i.val) (n - 1) := by
  classical
  let c : SChain (Fin n) :=
    { len := n
      hlen := by omega
      pt := id
      mono := by intro i j h; exact h
      inj := by intro i j h; exact h }
  refine { chains := {c}, cover := ?_, disjoint := ?_, rank := ?_ }
  · intro x
    refine ⟨c, by simp, ?_⟩
    exact (SChain.mem_pts c x).mpr ⟨x, rfl⟩
  · intro c1 hc1 c2 hc2 hne x hx
    simp only [Finset.mem_singleton] at hc1 hc2
    subst hc1
    subst hc2
    exact hne rfl
  · intro c' hc'
    simp only [Finset.mem_singleton] at hc'
    subst hc'
    refine ⟨0, ?_, ?_⟩
    · intro i
      simp [c]
    · simp [c]

/-- Symmetric chain decomposition of the singleton `Fin 0 → Fin n`. -/
def scdFinZero (n : ℕ) :
    SCD (Fin 0 → Fin n) (fun f => ∑ r : Fin 0, (f r).val) 0 := by
  classical
  let c : SChain (Fin 0 → Fin n) :=
    { len := 1
      hlen := by omega
      pt := fun _ => fun j : Fin 0 => Fin.elim0 j
      mono := by
        intro i j hij
        apply le_of_eq
        funext r
        exact Fin.elim0 r
      inj := by
        intro i j hij
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        omega }
  refine { chains := {c}, cover := ?_, disjoint := ?_, rank := ?_ }
  · intro x
    refine ⟨c, by simp, ?_⟩
    refine (SChain.mem_pts c x).mpr ⟨⟨0, by simp [c]⟩, ?_⟩
    funext r
    exact Fin.elim0 r
  · intro c1 hc1 c2 hc2 hne x hx
    simp only [Finset.mem_singleton] at hc1 hc2
    subst hc1
    subst hc2
    exact hne rfl
  · intro c' hc'
    simp only [Finset.mem_singleton] at hc'
    subst hc'
    refine ⟨0, ?_, ?_⟩
    · intro i
      have hc_len : c.len = 1 := rfl
      simp only [c, Fin.sum_univ_zero]
      have hi := i.isLt
      omega
    · simp [c]

/-- Symmetric chain decomposition of `[n]^k = Fin k → Fin n`. -/
def scdFinFun (n : ℕ) (hn : 1 ≤ n) :
    (k : ℕ) → SCD (Fin k → Fin n) (fun f => ∑ r : Fin k, (f r).val) (k * (n - 1))
  | 0 => by
      simpa using scdFinZero n
  | k + 1 => by
      let Dp := SCD.prod (scdFin n hn) (scdFinFun n hn k)
      have hR : (n - 1) + k * (n - 1) = (k + 1) * (n - 1) := by
        rw [add_comm, ← Nat.succ_mul]
      have Dp' : SCD (Fin n × (Fin k → Fin n))
          (fun z : Fin n × (Fin k → Fin n) =>
            z.1.val + ∑ i : Fin k, (z.2 i).val) ((k + 1) * (n - 1)) := by
        simpa [hR] using Dp
      refine SCD.transfer Dp' (finSuccProdEquiv n k).symm ?_ ?_
      · intro z w
        rw [finSuccProdEquiv_le_iff n k ((finSuccProdEquiv n k).symm z)
          ((finSuccProdEquiv n k).symm w)]
        simp
      · intro z
        exact rank_finSuccProdEquiv_symm n k z

/-! ### Theorem 1A: reduction to the middle layer of `[n]^k` -/

private lemma sum_strict_mono_coord {k n : ℕ} (c : Fin k → Fin n → ℝ)
    (hc : ∀ r, StrictMono (c r)) {g h : Fin k → Fin n}
    (hle : g ≤ h) (hne : g ≠ h) :
    (∑ r : Fin k, c r (g r)) < (∑ r : Fin k, c r (h r)) := by
  apply Finset.sum_lt_sum
  · intro r _
    exact (hc r).monotone (hle r)
  · obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
    have hlt : g r < h r := lt_of_le_of_ne (hle r) hr
    exact ⟨r, Finset.mem_univ _, hc r hlt⟩

private lemma iid_level_is_antichain {k n : ℕ} (c : Fin k → Fin n → ℝ)
    (hc : ∀ r, StrictMono (c r)) (x : ℝ) :
    ∀ g ∈ (Finset.univ.filter fun g : Fin k → Fin n =>
      (∑ r : Fin k, c r (g r)) = x),
    ∀ h ∈ (Finset.univ.filter fun h : Fin k → Fin n =>
      (∑ r : Fin k, c r (h r)) = x),
    g ≤ h → g = h := by
  intro g hg h hh hle
  by_contra hne
  have hgx : (∑ r, c r (g r)) = x := (Finset.mem_filter.mp hg).2
  have hhx : (∑ r, c r (h r)) = x := (Finset.mem_filter.mp hh).2
  have hlt := sum_strict_mono_coord c hc hle hne
  linarith

lemma iidAtomProb_le_mid_layer {n k : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℝ) (ha : Function.Injective a)
    (b : Fin k → ℝ) (hb : ∀ r, b r ≠ 0) (x : ℝ) :
    iidAtomProb a b x ≤
      (((Finset.univ.filter fun g : Fin k → Fin n =>
        (∑ r : Fin k, (g r).val) = k * (n - 1) / 2).card : ℝ) / ((n : ℝ) ^ k)) := by
  classical
  let sA : Equiv.Perm (Fin n) := Tuple.sort a
  let a' : Fin n → ℝ := fun i => a (sA i)
  have ha'_mono : Monotone a' := Tuple.monotone_sort a
  have ha'_inj : Function.Injective a' := by
    intro i j h
    exact sA.injective (ha h)
  have ha'_strict : StrictMono a' := strictMono_of_monotone_injective ha'_mono ha'_inj
  let eor : Fin k → Equiv.Perm (Fin n) := fun r =>
    if 0 < b r then Equiv.refl (Fin n) else Fin.revPerm
  let c : Fin k → Fin n → ℝ := fun r i => b r * a' (eor r i)
  have hc : ∀ r, StrictMono (c r) := by
    intro r
    by_cases hpos : 0 < b r
    · have he : eor r = Equiv.refl (Fin n) := by simp [eor, hpos]
      intro i j hij
      simp only [c, he, Equiv.refl_apply]
      exact mul_lt_mul_of_pos_left (ha'_strict hij) hpos
    · have hle0 : b r ≤ 0 := le_of_not_gt hpos
      have hneg : b r < 0 := lt_of_le_of_ne hle0 (hb r)
      have he : eor r = Fin.revPerm := by simp [eor, hpos]
      intro i j hij
      have hrev : (Fin.rev j) < (Fin.rev i) := Fin.rev_lt_rev.mpr hij
      have hlt : a' (Fin.rev j) < a' (Fin.rev i) := ha'_strict hrev
      simp only [c, he, Fin.revPerm]
      exact mul_lt_mul_of_neg_left hlt hneg
  let Φ : (Fin k → Fin n) ≃ (Fin k → Fin n) :=
    { toFun := fun f r => (eor r).symm (sA.symm (f r))
      invFun := fun g r => sA (eor r (g r))
      left_inv := by
        intro f
        funext r
        simp
      right_inv := by
        intro g
        funext r
        simp }
  have hsum_c : ∀ f : Fin k → Fin n,
      (∑ r : Fin k, c r (Φ f r)) = ∑ r : Fin k, b r * a (f r) := by
    intro f
    apply Finset.sum_congr rfl
    intro r _
    simp only [c, Φ, a']
    simp
  let F : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun f : Fin k → Fin n => (∑ r : Fin k, b r * a (f r)) = x
  let G : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun g : Fin k → Fin n => (∑ r : Fin k, c r (g r)) = x
  have hcardFG : F.card = G.card := by
    apply Finset.card_bij (fun f _ => Φ f)
    · intro f hf
      simp only [F, G, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      rw [hsum_c]
      exact hf
    · intro f1 _ f2 _ h
      exact Φ.injective h
    · intro g hg
      refine ⟨Φ.symm g, ?_, by simp⟩
      simp only [F, G, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [← hsum_c (Φ.symm g)]
      simpa using hg
  have hanti : ∀ g ∈ G, ∀ h ∈ G, g ≤ h → g = h :=
    iid_level_is_antichain c hc x
  have hD : SCD (Fin k → Fin n) (fun g => ∑ r : Fin k, (g r).val) (k * (n - 1)) :=
    scdFinFun n (by omega) k
  have hbound := SCD.card_antichain_le hD G hanti
  have hcard_le : (G.card : ℝ) ≤
      ((Finset.univ.filter fun g : Fin k → Fin n =>
        (∑ r : Fin k, (g r).val) = k * (n - 1) / 2).card : ℝ) := by
    exact_mod_cast hbound
  have hiid : iidAtomProb a b x = (F.card : ℝ) / ((n : ℝ) ^ k) := rfl
  rw [hiid, hcardFG]
  exact div_le_div_of_nonneg_right hcard_le (by positivity)

/-! ### Counting the middle layer: auxiliary lemmas -/

private lemma add_mul_lt_add_mul_of_lt {m a b T₁ T₂ : ℕ}
    (ha : a < m) (hT : T₁ < T₂) :
    a + m * T₁ < b + m * T₂ := by
  have h1 : a + m * T₁ < m + m * T₁ := by omega
  have h2 : m + m * T₁ = m * (T₁ + 1) := by ring
  have h3 : m * (T₁ + 1) ≤ m * T₂ := Nat.mul_le_mul_left m (by omega)
  have h4 : m * T₂ ≤ b + m * T₂ := by omega
  omega

private lemma eq_of_add_mul_lt {m a b T₁ T₂ : ℕ}
    (ha : a < m) (hb : b < m) (h : a + m * T₁ = b + m * T₂) :
    T₁ = T₂ ∧ a = b := by
  have hT : T₁ = T₂ := by
    rcases lt_trichotomy T₁ T₂ with hlt | heq | hgt
    · exact (ne_of_lt (add_mul_lt_add_mul_of_lt (m := m) (b := b) ha hlt)) h |>.elim
    · exact heq
    · exact (ne_of_lt (add_mul_lt_add_mul_of_lt (m := m) (b := a) hb hgt)) h.symm |>.elim
  subst hT
  exact ⟨rfl, by omega⟩

private lemma card_bool_support_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ℕ) :
    (Finset.univ.filter fun ξ : ι → Bool =>
      (Finset.univ.filter fun i : ι => ξ i = true).card = T).card =
      Nat.choose (Fintype.card ι) T := by
  classical
  have hbij : (Finset.univ.filter fun ξ : ι → Bool =>
        (Finset.univ.filter fun i : ι => ξ i = true).card = T).card =
      (Finset.powersetCard T (Finset.univ : Finset ι)).card := by
    apply Finset.card_bij
      (fun (ξ : ι → Bool) _ => Finset.univ.filter fun i : ι => ξ i = true)
    · intro ξ hξ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hξ⟩
    · intro ξ₁ _ ξ₂ _ h
      funext i
      have hmem : (i ∈ Finset.univ.filter fun j : ι => ξ₁ j = true) ↔
          (i ∈ Finset.univ.filter fun j : ι => ξ₂ j = true) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1 : ξ₁ i <;> cases h2 : ξ₂ i <;> simp_all
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨fun i => decide (i ∈ S), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hf : (Finset.univ.filter fun i : ι => decide (i ∈ S) = true) = S := by
          ext i
          simp
        rw [hf]
        exact hS.2
      · ext i
        simp
  rw [hbij, Finset.card_powersetCard]
  simp

private lemma two_mul_div_two_le (n : ℕ) : 2 * (n / 2) ≤ n := by omega

private lemma le_two_mul_div_two_add_one (n : ℕ) : n ≤ 2 * (n / 2) + 1 := by omega

private lemma div_two_pos {n : ℕ} (hn : 2 ≤ n) : 0 < n / 2 := by omega

private lemma n_le_three_mul_div_two {n : ℕ} (hn : 2 ≤ n) : n ≤ 3 * (n / 2) := by omega

private lemma fin_val_lt_or_eq_two_mul_div (n : ℕ) (v : Fin n) :
    v.val < 2 * (n / 2) ∨ v.val = 2 * (n / 2) := by
  have h1 := two_mul_div_two_le n
  have h2 := le_two_mul_div_two_add_one n
  have h3 := v.isLt
  omega

private def lowBit (m x : ℕ) : ℕ := if m ≤ x then 1 else 0

private def lowRem (m x : ℕ) : ℕ := x - m * lowBit m x

private lemma lowBit_le_one (m x : ℕ) : lowBit m x ≤ 1 := by
  unfold lowBit
  split_ifs <;> omega

private lemma low_val_eq (m x : ℕ) : x = lowRem m x + m * lowBit m x := by
  unfold lowRem lowBit
  split_ifs with h
  · omega
  · omega

private lemma lowRem_lt {m x : ℕ} (hx : x < 2 * m) : lowRem m x < m := by
  unfold lowRem lowBit
  split_ifs with h
  · omega
  · omega

private lemma lowRem_lt_two_mul {m x : ℕ} (hx : x < 2 * m) : lowRem m x < 2 * m := by
  unfold lowRem lowBit
  split_ifs <;> omega

private def lowSet (m : ℕ) {n k : ℕ} (g : Fin k → Fin n) : Finset (Fin k) :=
  Finset.univ.filter fun r => (g r).val < 2 * m

private lemma fin_val_lt_or_eq_two_mul {n m : ℕ} (h2m : 2 * m ≤ n) (hup : n ≤ 2 * m + 1)
    (v : Fin n) : v.val < 2 * m ∨ v.val = 2 * m := by
  have := v.isLt
  omega

private lemma val_eq_two_mul_of_not_mem_lowSet {n m k : ℕ}
    (h2m : 2 * m ≤ n) (hup : n ≤ 2 * m + 1)
    {g : Fin k → Fin n} {r : Fin k} (hr : r ∉ lowSet m g) :
    (g r).val = 2 * m := by
  rcases fin_val_lt_or_eq_two_mul h2m hup (g r) with h | h
  · exact (hr (by simp [lowSet, h])).elim
  · exact h

private lemma sum_lowBit_eq_card_filter {n m k : ℕ} (J : Finset (Fin k))
    (g : Fin k → Fin n) :
    (∑ r ∈ J, lowBit m (g r).val) =
      (J.filter fun r => m ≤ (g r).val).card := by
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro r _
  unfold lowBit
  split_ifs <;> simp

private lemma sum_val_decomp_of_lowSet_eq {n m k : ℕ}
    (h2m : 2 * m ≤ n) (hup : n ≤ 2 * m + 1)
    {g : Fin k → Fin n} {J : Finset (Fin k)} (hJ : J.Nonempty)
    (hlow : lowSet m g = J) :
    (∑ r : Fin k, (g r).val) =
      2 * m * (k - J.card) +
        (∑ r ∈ J.erase (J.min' hJ), lowRem m (g r).val) +
        lowRem m (g (J.min' hJ)).val +
        m * (J.filter fun r => m ≤ (g r).val).card := by
  classical
  let j0 := J.min' hJ
  have hj0 : j0 ∈ J := Finset.min'_mem J hJ
  have hsplit : (∑ r : Fin k, (g r).val) =
      (∑ r ∈ J, (g r).val) + (∑ r ∈ (Finset.univ \ J), (g r).val) := by
    have h := Finset.sum_sdiff (s₁ := J) (s₂ := (Finset.univ : Finset (Fin k)))
      (f := fun r : Fin k => (g r).val) (Finset.subset_univ J)
    rw [← h, add_comm]
  have hJsum : (∑ r ∈ J, (g r).val) =
      (∑ r ∈ J, lowRem m (g r).val) + m * ∑ r ∈ J, lowBit m (g r).val := by
    calc
      (∑ r ∈ J, (g r).val)
          = ∑ r ∈ J, (lowRem m (g r).val + m * lowBit m (g r).val) := by
            apply Finset.sum_congr rfl
            intro r _
            exact low_val_eq m (g r).val
      _ = (∑ r ∈ J, lowRem m (g r).val) + (∑ r ∈ J, m * lowBit m (g r).val) :=
            Finset.sum_add_distrib
      _ = (∑ r ∈ J, lowRem m (g r).val) + m * ∑ r ∈ J, lowBit m (g r).val := by
            rw [← Finset.mul_sum]
  have hrem_split : (∑ r ∈ J, lowRem m (g r).val) =
      (∑ r ∈ J.erase j0, lowRem m (g r).val) + lowRem m (g j0).val := by
    rw [← Finset.sum_erase_add J (fun r => lowRem m (g r).val) hj0]
  have hcomp : (∑ r ∈ (Finset.univ \ J), (g r).val) = 2 * m * (k - J.card) := by
    have hconst : ∀ r ∈ (Finset.univ \ J), (g r).val = 2 * m := by
      intro r hr
      have hrnot : r ∉ J := (Finset.mem_sdiff.mp hr).2
      exact val_eq_two_mul_of_not_mem_lowSet h2m hup (by simpa [hlow] using hrnot)
    have hcard : (Finset.univ \ J).card = k - J.card := by
      simp [Finset.card_sdiff]
    rw [Finset.sum_eq_card_nsmul hconst]
    simp [hcard]
    ring
  dsimp only [j0] at hrem_split ⊢
  rw [hsplit, hJsum, hrem_split, sum_lowBit_eq_card_filter, hcomp]
  omega

private lemma fiber_card_le_of_nonempty {n m k : ℕ}
    (h2m : 2 * m ≤ n) (hup : n ≤ 2 * m + 1) (hm : 0 < m)
    (J : Finset (Fin k)) (hJ : J.Nonempty) :
    ((Finset.univ.filter fun g : Fin k → Fin n =>
        (∑ r : Fin k, (g r).val) = k * (n - 1) / 2 ∧ lowSet m g = J).card : ℕ) ≤
      m ^ (J.card - 1) * Nat.choose J.card (J.card / 2) := by
  classical
  let F : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun g : Fin k → Fin n =>
      (∑ r : Fin k, (g r).val) = k * (n - 1) / 2 ∧ lowSet m g = J
  change F.card ≤ m ^ (J.card - 1) * Nat.choose J.card (J.card / 2)
  let j0 : Fin k := J.min' hJ
  have hj0 : j0 ∈ J := Finset.min'_mem J hJ
  let E : Finset (Fin k) := J.erase j0
  have hEcard : E.card = J.card - 1 := by
    dsimp only [E]
    exact Finset.card_erase_of_mem hj0
  let remFin : Fin n → Fin m := fun v =>
    if h : v.val < 2 * m then ⟨lowRem m v.val, lowRem_lt h⟩ else ⟨0, hm⟩
  have hremFin_low : ∀ (v : Fin n) (h : v.val < 2 * m),
      (remFin v).val = lowRem m v.val := by
    intro v h
    dsimp only [remFin]
    rw [dif_pos h]
  let rho : (Fin k → Fin n) → ({r // r ∈ E} → Fin m) :=
    fun g r => remFin (g r.1)
  have hfiber : ∀ ρ : ({r // r ∈ E} → Fin m),
      (F.filter fun g => rho g = ρ).card ≤ Nat.choose J.card (J.card / 2) := by
    intro ρ
    let Fρ : Finset (Fin k → Fin n) := F.filter fun g => rho g = ρ
    change Fρ.card ≤ Nat.choose J.card (J.card / 2)
    let Sfun : (Fin k → Fin n) → Finset (Fin k) :=
      fun g => J.filter fun r => m ≤ (g r).val
    have hSfun_subset : ∀ g, Sfun g ⊆ J := fun g => Finset.filter_subset _ _
    have hinj : Set.InjOn Sfun (Fρ : Set (Fin k → Fin n)) := by
      intro g hg h hh hEq
      have hgF : g ∈ F := (Finset.mem_filter.mp hg).1
      have hhF : h ∈ F := (Finset.mem_filter.mp hh).1
      have hgρ : rho g = ρ := (Finset.mem_filter.mp hg).2
      have hhρ : rho h = ρ := (Finset.mem_filter.mp hh).2
      have hgM : (∑ r : Fin k, (g r).val) = k * (n - 1) / 2 :=
        (Finset.mem_filter.mp hgF).2.1
      have hhM : (∑ r : Fin k, (h r).val) = k * (n - 1) / 2 :=
        (Finset.mem_filter.mp hhF).2.1
      have hgLow : lowSet m g = J := (Finset.mem_filter.mp hgF).2.2
      have hhLow : lowSet m h = J := (Finset.mem_filter.mp hhF).2.2
      have hneq : ∀ r : Fin k, r ≠ j0 → g r = h r := by
        intro r hrne
        apply Fin.ext
        by_cases hrJ : r ∈ J
        · have hrE : r ∈ E := Finset.mem_erase.mpr ⟨hrne, hrJ⟩
          have hrho := congrFun (hgρ.trans hhρ.symm) ⟨r, hrE⟩
          simp only [rho] at hrho
          have hremEq : (remFin (g r)).val = (remFin (h r)).val :=
            congrArg Fin.val hrho
          have hglow : (g r).val < 2 * m := by
            have : r ∈ lowSet m g := by rw [hgLow]; exact hrJ
            simpa [lowSet] using this
          have hhlow : (h r).val < 2 * m := by
            have : r ∈ lowSet m h := by rw [hhLow]; exact hrJ
            simpa [lowSet] using this
          have hremG : (remFin (g r)).val = lowRem m (g r).val :=
            hremFin_low (g r) hglow
          have hremH : (remFin (h r)).val = lowRem m (h r).val :=
            hremFin_low (h r) hhlow
          have hremEq' : lowRem m (g r).val = lowRem m (h r).val := by
            rw [← hremG, ← hremH]
            exact hremEq
          have hmem : m ≤ (g r).val ↔ m ≤ (h r).val := by
            have : r ∈ Sfun g ↔ r ∈ Sfun h := by rw [hEq]
            simpa [Sfun, Finset.mem_filter, hrJ] using this
          have hbitEq : lowBit m (g r).val = lowBit m (h r).val := by
            by_cases hgbit : m ≤ (g r).val
            · have hhbit : m ≤ (h r).val := hmem.mp hgbit
              simp [lowBit, hgbit, hhbit]
            · have hhbit : ¬ m ≤ (h r).val := fun hh' => hgbit (hmem.mpr hh')
              simp [lowBit, hgbit, hhbit]
          calc
            (g r).val = lowRem m (g r).val + m * lowBit m (g r).val :=
              low_val_eq m (g r).val
            _ = lowRem m (h r).val + m * lowBit m (h r).val := by rw [hremEq', hbitEq]
            _ = (h r).val := (low_val_eq m (h r).val).symm
        · have hglow : r ∉ lowSet m g := by simpa [hgLow] using hrJ
          have hhlow : r ∉ lowSet m h := by simpa [hhLow] using hrJ
          rw [val_eq_two_mul_of_not_mem_lowSet h2m hup hglow,
              val_eq_two_mul_of_not_mem_lowSet h2m hup hhlow]
      funext r
      by_cases hr : r = j0
      · subst hr
        apply Fin.ext
        have hsumErase : (∑ x ∈ Finset.univ.erase j0, (g x).val) =
            ∑ x ∈ Finset.univ.erase j0, (h x).val := by
          apply Finset.sum_congr rfl
          intro x hx
          exact congrArg Fin.val (hneq x (Finset.ne_of_mem_erase hx))
        have hg_split : (g j0).val + ∑ x ∈ Finset.univ.erase j0, (g x).val =
            k * (n - 1) / 2 := by
          simpa [hgM] using
            (Finset.add_sum_erase (Finset.univ : Finset (Fin k))
              (fun x => (g x).val) (Finset.mem_univ j0))
        have hh_split : (h j0).val + ∑ x ∈ Finset.univ.erase j0, (h x).val =
            k * (n - 1) / 2 := by
          simpa [hhM] using
            (Finset.add_sum_erase (Finset.univ : Finset (Fin k))
              (fun x => (h x).val) (Finset.mem_univ j0))
        have h1 := hg_split.trans hh_split.symm
        rw [hsumErase] at h1
        exact Nat.add_right_cancel h1
      · exact hneq r hr
    have hcard_mem : ∀ g ∈ Fρ, ∀ h ∈ Fρ, (Sfun g).card = (Sfun h).card := by
      intro g hg h hh
      have hgF : g ∈ F := (Finset.mem_filter.mp hg).1
      have hhF : h ∈ F := (Finset.mem_filter.mp hh).1
      have hgM : (∑ r : Fin k, (g r).val) = k * (n - 1) / 2 :=
        (Finset.mem_filter.mp hgF).2.1
      have hhM : (∑ r : Fin k, (h r).val) = k * (n - 1) / 2 :=
        (Finset.mem_filter.mp hhF).2.1
      have hgLow : lowSet m g = J := (Finset.mem_filter.mp hgF).2.2
      have hhLow : lowSet m h = J := (Finset.mem_filter.mp hhF).2.2
      have hg_rho : rho g = ρ := (Finset.mem_filter.mp hg).2
      have hh_rho : rho h = ρ := (Finset.mem_filter.mp hh).2
      have hg_dec := sum_val_decomp_of_lowSet_eq h2m hup hJ hgLow
      have hh_dec := sum_val_decomp_of_lowSet_eq h2m hup hJ hhLow
      have hRE : ∀ {x : Fin k → Fin n}, x ∈ F → rho x = ρ →
          (∑ r ∈ E, lowRem m (x r).val) =
          ∑ r : {y // y ∈ E}, (ρ r).val := by
        intro x hxF hxrho
        have hxLow : lowSet m x = J := (Finset.mem_filter.mp hxF).2.2
        rw [Finset.sum_subtype (p := fun y : Fin k => y ∈ E) E (by intro y; rfl)
          (fun r => lowRem m (x r).val)]
        apply Finset.sum_congr rfl
        intro r _
        have hrJ : r.1 ∈ J := (Finset.mem_erase.mp r.2).2
        have hlow : (x r.1).val < 2 * m := by
          have : r.1 ∈ lowSet m x := by rw [hxLow]; exact hrJ
          simpa [lowSet] using this
        have hrho := congrFun hxrho r
        simp only [rho] at hrho
        rw [← hremFin_low (x r.1) hlow]
        exact congrArg Fin.val hrho
      have hREg := hRE hgF hg_rho
      have hREh := hRE hhF hh_rho
      rw [hREg] at hg_dec
      rw [hREh] at hh_dec
      have hEq : lowRem m (g j0).val + m * (Sfun g).card =
          lowRem m (h j0).val + m * (Sfun h).card := by
        have hgEq : k * (n - 1) / 2 =
            (2 * m * (k - J.card) + ∑ r : {y // y ∈ E}, (ρ r).val) +
              lowRem m (g j0).val + m * (Sfun g).card :=
          hgM.symm.trans hg_dec
        have hhEq : k * (n - 1) / 2 =
            (2 * m * (k - J.card) + ∑ r : {y // y ∈ E}, (ρ r).val) +
              lowRem m (h j0).val + m * (Sfun h).card :=
          hhM.symm.trans hh_dec
        omega
      have hg_rem_lt : lowRem m (g j0).val < m := by
        apply lowRem_lt
        have : j0 ∈ lowSet m g := by rw [hgLow]; exact hj0
        simpa [lowSet] using this
      have hh_rem_lt : lowRem m (h j0).val < m := by
        apply lowRem_lt
        have : j0 ∈ lowSet m h := by rw [hhLow]; exact hj0
        simpa [lowSet] using this
      exact (eq_of_add_mul_lt hg_rem_lt hh_rem_lt hEq).1
    let img : Finset (Finset (Fin k)) := Fρ.image Sfun
    have hcard_img : Fρ.card = img.card := (Finset.card_image_of_injOn hinj).symm
    by_cases hFnon : Fρ.Nonempty
    · obtain ⟨g0, hg0⟩ := hFnon
      have hsub : img ⊆ Finset.powersetCard (Sfun g0).card J := by
        intro S hS
        rcases Finset.mem_image.mp hS with ⟨g, hg, rfl⟩
        rw [Finset.mem_powersetCard]
        exact ⟨hSfun_subset g, hcard_mem g hg g0 hg0⟩
      calc
        Fρ.card = img.card := hcard_img
        _ ≤ (Finset.powersetCard (Sfun g0).card J).card := Finset.card_le_card hsub
        _ = Nat.choose J.card (Sfun g0).card := by rw [Finset.card_powersetCard]
        _ ≤ Nat.choose J.card (J.card / 2) := Nat.choose_le_middle _ _
    · have hempty : Fρ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFnon
      rw [hempty]
      exact Nat.zero_le _
  have hpartition : F.card =
      ∑ ρ ∈ (Finset.univ : Finset ({r // r ∈ E} → Fin m)),
        (F.filter fun g => rho g = ρ).card := by
    exact Finset.card_eq_sum_card_fiberwise (f := rho) (s := F)
      (t := Finset.univ) (fun g _ => Finset.mem_univ (rho g))
  have hsum_bound : F.card ≤
      Fintype.card ({r // r ∈ E} → Fin m) * Nat.choose J.card (J.card / 2) := by
    rw [hpartition]
    calc
      (∑ ρ ∈ (Finset.univ : Finset ({r // r ∈ E} → Fin m)),
          (F.filter fun g => rho g = ρ).card)
          ≤ ∑ ρ ∈ (Finset.univ : Finset ({r // r ∈ E} → Fin m)),
              Nat.choose J.card (J.card / 2) := by
            apply Finset.sum_le_sum
            intro ρ _
            exact hfiber ρ
      _ = Fintype.card ({r // r ∈ E} → Fin m) * Nat.choose J.card (J.card / 2) := by
            simp
  have hcardfun : Fintype.card ({r // r ∈ E} → Fin m) = m ^ (J.card - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hEcard]
  rw [hcardfun] at hsum_bound
  exact hsum_bound

private lemma centralBinom_sq_mul_le (t : ℕ) :
    (Nat.centralBinom t) ^ 2 * (2 * t + 1) ≤ 16 ^ t := by
  induction t with
  | zero => norm_num [Nat.centralBinom]
  | succ t ih =>
    have hrel := Nat.succ_mul_centralBinom_succ t
    have hmain : (t + 1) ^ 2 * ((Nat.centralBinom (t + 1)) ^ 2 * (2 * (t + 1) + 1)) =
        4 * (2 * t + 1) * (2 * t + 3) * ((Nat.centralBinom t) ^ 2 * (2 * t + 1)) := by
      have hrel' : ((t + 1) * Nat.centralBinom (t + 1)) ^ 2 =
          (2 * (2 * t + 1) * Nat.centralBinom t) ^ 2 := by rw [hrel]
      nlinarith [hrel', sq_nonneg (Nat.centralBinom t : ℤ)]
    have hle : 4 * (2 * t + 1) * (2 * t + 3) ≤ 16 * (t + 1) ^ 2 := by nlinarith
    have hpos : 0 < (t + 1) ^ 2 := by positivity
    have hstep : (t + 1) ^ 2 * ((Nat.centralBinom (t + 1)) ^ 2 * (2 * (t + 1) + 1)) ≤
        (t + 1) ^ 2 * (16 * ((Nat.centralBinom t) ^ 2 * (2 * t + 1))) := by
      rw [hmain]
      calc
        4 * (2 * t + 1) * (2 * t + 3) * ((Nat.centralBinom t) ^ 2 * (2 * t + 1))
            ≤ 16 * (t + 1) ^ 2 * ((Nat.centralBinom t) ^ 2 * (2 * t + 1)) :=
              Nat.mul_le_mul_right _ hle
        _ = (t + 1) ^ 2 * (16 * ((Nat.centralBinom t) ^ 2 * (2 * t + 1))) := by ring
    have hcancel := Nat.le_of_mul_le_mul_left hstep hpos
    calc
      (Nat.centralBinom (t + 1)) ^ 2 * (2 * (t + 1) + 1)
          ≤ 16 * ((Nat.centralBinom t) ^ 2 * (2 * t + 1)) := hcancel
      _ ≤ 16 * 16 ^ t := Nat.mul_le_mul_left 16 ih
      _ = 16 ^ (t + 1) := by ring

private lemma centralReal_sq_le_one {t : ℕ} (ht : 1 ≤ t) :
    ((Nat.centralBinom t : ℝ) / (4 : ℝ) ^ t) ^ 2 ≤ 1 / (2 * (t : ℝ) + 1) := by
  have hnat := centralBinom_sq_mul_le t
  have hreal : ((Nat.centralBinom t : ℝ)) ^ 2 * (2 * (t : ℝ) + 1) ≤ (16 : ℝ) ^ t := by
    exact_mod_cast hnat
  have h16 : ((4 : ℝ) ^ t) ^ 2 = (16 : ℝ) ^ t := by
    rw [← pow_mul]
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]
    congr 1
    omega
  have hkey : (((Nat.centralBinom t : ℝ) / (4 : ℝ) ^ t) ^ 2) * (2 * (t : ℝ) + 1) ≤ 1 := by
    rw [div_pow, div_mul_eq_mul_div]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((4 : ℝ) ^ t) ^ 2)]
    rw [one_mul, h16]
    exact hreal
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (t : ℝ) + 1)).mpr hkey

private lemma le_inv_sqrt_of_sq_le {a : ℝ} {x : ℕ} (ha : 0 ≤ a)
    (hsq : a ^ 2 ≤ 1 / (x : ℝ)) : a ≤ 1 / Real.sqrt (x : ℝ) := by
  have hrhs : 0 ≤ 1 / Real.sqrt (x : ℝ) := by positivity
  apply (sq_le_sq₀ ha hrhs).mp
  rw [div_pow, Real.sq_sqrt (by positivity), one_pow, one_div]
  simpa [one_div] using hsq

private lemma choose_two_mul_add_one_eq (s : ℕ) :
    2 * Nat.choose (2 * s + 1) s = Nat.centralBinom (s + 1) := by
  have hsym : Nat.choose (2 * s + 1) (s + 1) = Nat.choose (2 * s + 1) s := by
    have hsub : 2 * s + 1 - s = s + 1 := by omega
    rw [← hsub, Nat.choose_symm (by omega : s ≤ 2 * s + 1)]
  have hsucc : Nat.choose (2 * (s + 1)) (s + 1) =
      Nat.choose (2 * s + 1) s + Nat.choose (2 * s + 1) (s + 1) := by
    rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega]
    rw [Nat.choose_succ_succ]
  change 2 * Nat.choose (2 * s + 1) s = Nat.choose (2 * (s + 1)) (s + 1)
  rw [hsucc, hsym, two_mul]

private lemma beta_even_le {s : ℕ} (hs : 1 ≤ s) :
    (Nat.choose (2 * s) s : ℝ) / (2 : ℝ) ^ (2 * s) ≤
      1 / Real.sqrt ((2 * s + 1 : ℕ) : ℝ) := by
  have hden : (2 : ℝ) ^ (2 * s) = (4 : ℝ) ^ s := by
    rw [pow_mul]
    norm_num
  change (Nat.centralBinom s : ℝ) / (2 : ℝ) ^ (2 * s) ≤
    1 / Real.sqrt ((2 * s + 1 : ℕ) : ℝ)
  rw [hden]
  apply le_inv_sqrt_of_sq_le (by positivity)
  have hsq := centralReal_sq_le_one (t := s) hs
  have hcast : ((2 * s + 1 : ℕ) : ℝ) = 2 * (s : ℝ) + 1 := by push_cast; ring
  rwa [hcast]

private lemma beta_odd_le (s : ℕ) :
    (Nat.choose (2 * s + 1) s : ℝ) / (2 : ℝ) ^ (2 * s + 1) ≤
      1 / Real.sqrt ((2 * s + 2 : ℕ) : ℝ) := by
  have h2 : (2 : ℝ) * (Nat.choose (2 * s + 1) s : ℝ) =
      (Nat.centralBinom (s + 1) : ℝ) := by
    exact_mod_cast choose_two_mul_add_one_eq s
  have hden : (2 : ℝ) ^ (2 * s + 1) = 2 * (4 : ℝ) ^ s := by
    rw [pow_succ, pow_mul]
    ring
  have hlhs : (Nat.choose (2 * s + 1) s : ℝ) / (2 : ℝ) ^ (2 * s + 1) =
      (Nat.centralBinom (s + 1) : ℝ) / (4 : ℝ) ^ (s + 1) := by
    rw [hden, pow_succ', ← h2]
    have h4 : (4 : ℝ) ^ s ≠ 0 := by positivity
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    field_simp
    norm_num
  rw [hlhs]
  have hsq := centralReal_sq_le_one (t := s + 1) (by omega : 1 ≤ s + 1)
  have hcast : ((2 * s + 2 : ℕ) : ℝ) = 2 * ((s : ℝ) + 1) := by push_cast; ring
  have hsq2 : (((Nat.centralBinom (s + 1) : ℝ) / (4 : ℝ) ^ (s + 1)) ^ 2) ≤
      1 / ((2 * s + 2 : ℕ) : ℝ) := by
    calc
      (((Nat.centralBinom (s + 1) : ℝ) / (4 : ℝ) ^ (s + 1)) ^ 2)
          ≤ 1 / (2 * ((s + 1 : ℕ) : ℝ) + 1) := hsq
      _ ≤ 1 / ((2 * s + 2 : ℕ) : ℝ) := by
        rw [hcast]
        push_cast
        gcongr
        linarith
  apply le_inv_sqrt_of_sq_le (by positivity)
  exact hsq2

private lemma beta_le_inv_sqrt {j : ℕ} (hj : 1 ≤ j) :
    (Nat.choose j (j / 2) : ℝ) / (2 : ℝ) ^ j ≤
      1 / Real.sqrt ((j + 1 : ℕ) : ℝ) := by
  rcases Nat.mod_two_eq_zero_or_one j with hpar | hpar
  · have hjeq : j = 2 * (j / 2) := by omega
    have hs : 1 ≤ j / 2 := by omega
    have hdiv : (2 * (j / 2)) / 2 = j / 2 := by omega
    rw [hjeq, hdiv]
    exact beta_even_le hs
  · have hjeq : j = 2 * (j / 2) + 1 := by omega
    have hdiv : (2 * (j / 2) + 1) / 2 = j / 2 := by omega
    have harg : (2 * (j / 2) + 1 + 1 : ℕ) = 2 * (j / 2) + 2 := by omega
    rw [hjeq, hdiv, harg]
    exact beta_odd_le (j / 2)

private lemma fiber_empty_card_le_one {n m k : ℕ}
    (h2m : 2 * m ≤ n) (hup : n ≤ 2 * m + 1) :
    (Finset.univ.filter fun g : Fin k → Fin n =>
        (∑ r : Fin k, (g r).val) = k * (n - 1) / 2 ∧ lowSet m g = ∅).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro g hg h hh
  have hgLow : lowSet m g = ∅ := (Finset.mem_filter.mp hg).2.2
  have hhLow : lowSet m h = ∅ := (Finset.mem_filter.mp hh).2.2
  funext r
  apply Fin.ext
  have hgnot : r ∉ lowSet m g := by rw [hgLow]; simp
  have hhnot : r ∉ lowSet m h := by rw [hhLow]; simp
  calc
    (g r).val = 2 * m := val_eq_two_mul_of_not_mem_lowSet h2m hup hgnot
    _ = (h r).val := (val_eq_two_mul_of_not_mem_lowSet h2m hup hhnot).symm

private lemma lowSet_eq_univ_of_eq_two_mul {n m k : ℕ} (hn : n = 2 * m)
    (g : Fin k → Fin n) : lowSet m g = Finset.univ := by
  ext r
  simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt : (g r).val < n := (g r).isLt
  have h2 : (g r).val < 2 * m := by omega
  exact ⟨fun _ => trivial, fun _ => h2⟩

private lemma mid_layer_card_le_nat_odd {n m k : ℕ}
    (h2m : 2 * m ≤ n) (hup : n ≤ 2 * m + 1) (hm : 0 < m) :
    (Finset.univ.filter fun g : Fin k → Fin n =>
        (∑ r : Fin k, (g r).val) = k * (n - 1) / 2).card ≤
      1 + ∑ j ∈ Finset.range k,
        Nat.choose k (j + 1) * (m ^ j * Nat.choose (j + 1) ((j + 1) / 2)) := by
  classical
  let S : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun g : Fin k → Fin n =>
      (∑ r : Fin k, (g r).val) = k * (n - 1) / 2
  change S.card ≤ _
  let P : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powerset
  let U : ℕ → ℕ := fun j => if j = 0 then 1 else m ^ (j - 1) * Nat.choose j (j / 2)
  have hpart : S.card = ∑ J ∈ P, (S.filter fun g => lowSet m g = J).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := fun g : Fin k → Fin n => lowSet m g)
      (s := S) (t := P) ?_
    intro g _
    simp [P]
  have hle : ∀ J ∈ P, (S.filter fun g => lowSet m g = J).card ≤ U J.card := by
    intro J _
    by_cases hJempty : J = ∅
    · subst J
      have hEq : S.filter (fun g => lowSet m g = ∅) =
          Finset.univ.filter fun g : Fin k → Fin n =>
            (∑ r : Fin k, (g r).val) = k * (n - 1) / 2 ∧ lowSet m g = ∅ := by
        ext g
        simp [S]
      rw [hEq]
      have h1 := fiber_empty_card_le_one (k := k) h2m hup
      have hU : U (∅ : Finset (Fin k)).card = 1 := by simp [U]
      rw [hU]
      exact h1
    · have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJempty
      have hEq : S.filter (fun g => lowSet m g = J) =
          Finset.univ.filter fun g : Fin k → Fin n =>
            (∑ r : Fin k, (g r).val) = k * (n - 1) / 2 ∧ lowSet m g = J := by
        ext g
        simp [S]
      rw [hEq]
      have h1 := fiber_card_le_of_nonempty h2m hup hm J hJne
      have hcardne : J.card ≠ 0 := by
        intro hzero
        exact hJempty (Finset.card_eq_zero.mp hzero)
      have hU : U J.card = m ^ (J.card - 1) * Nat.choose J.card (J.card / 2) := by
        simp [U, hcardne]
      rw [hU]
      exact h1
  calc
    S.card = ∑ J ∈ P, (S.filter fun g => lowSet m g = J).card := hpart
    _ ≤ ∑ J ∈ P, U J.card := Finset.sum_le_sum hle
    _ = ∑ j ∈ Finset.range (k + 1),
          ∑ J ∈ Finset.powersetCard j (Finset.univ : Finset (Fin k)), U J.card := by
        dsimp only [P]
        rw [Finset.sum_powerset]
        simp only [Finset.card_univ, Fintype.card_fin]
    _ = ∑ j ∈ Finset.range (k + 1),
          ∑ J ∈ Finset.powersetCard j (Finset.univ : Finset (Fin k)), U j := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro J hJ
        rw [(Finset.mem_powersetCard.mp hJ).2]
    _ = ∑ j ∈ Finset.range (k + 1), Nat.choose k j * U j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_const, Finset.card_powersetCard]
        simp
    _ = 1 + ∑ j ∈ Finset.range k,
          Nat.choose k (j + 1) * (m ^ j * Nat.choose (j + 1) ((j + 1) / 2)) := by
        rw [Finset.sum_range_succ']
        simp [U, Nat.choose_zero_right]
        omega

private lemma mid_layer_card_le_nat_even {n m k : ℕ}
    (h2m : 2 * m ≤ n) (hup : n ≤ 2 * m + 1) (heven : n = 2 * m)
    (hm : 0 < m) (hk : 1 ≤ k) :
    (Finset.univ.filter fun g : Fin k → Fin n =>
        (∑ r : Fin k, (g r).val) = k * (n - 1) / 2).card ≤
      m ^ (k - 1) * Nat.choose k (k / 2) := by
  classical
  let S : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun g : Fin k → Fin n =>
      (∑ r : Fin k, (g r).val) = k * (n - 1) / 2
  change S.card ≤ _
  have hEq : S = Finset.univ.filter fun g : Fin k → Fin n =>
      (∑ r : Fin k, (g r).val) = k * (n - 1) / 2 ∧ lowSet m g = Finset.univ := by
    ext g
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨h, lowSet_eq_univ_of_eq_two_mul heven g⟩
    · intro h
      exact h.1
  rw [hEq]
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have h := fiber_card_le_of_nonempty h2m hup hm
    (Finset.univ : Finset (Fin k)) Finset.univ_nonempty
  simpa [Finset.card_univ, Fintype.card_fin] using h

private lemma expect_inv_succ_le {k : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p + q = 1)
    (hq : 0 ≤ q) :
    (∑ i ∈ Finset.range (k + 1),
      (Nat.choose k i : ℝ) * p ^ i * q ^ (k - i) / ((i : ℝ) + 1)) ≤
      1 / (((k : ℝ) + 1) * p) := by
  have hkp : 0 < ((k : ℝ) + 1) * p := by positivity
  rw [le_div_iff₀ hkp]
  rw [Finset.sum_mul]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      ((Nat.choose k i : ℝ) * p ^ i * q ^ (k - i) / ((i : ℝ) + 1)) * (((k : ℝ) + 1) * p) =
        (Nat.choose (k + 1) (i + 1) : ℝ) * p ^ (i + 1) * q ^ (k - i) := by
    intro i hi
    have hcoef : ((k : ℝ) + 1) * (Nat.choose k i : ℝ) =
        (Nat.choose (k + 1) (i + 1) : ℝ) * ((i : ℝ) + 1) := by
      have h := Nat.add_one_mul_choose_eq k i
      exact_mod_cast h
    have hine : ((i : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hine]
    rw [pow_succ p i]
    linear_combination (p ^ i * p * q ^ (k - i)) * hcoef
  rw [Finset.sum_congr rfl hterm]
  let term : ℕ → ℝ := fun j => (Nat.choose (k + 1) j : ℝ) * p ^ j * q ^ ((k + 1) - j)
  have htotal : (∑ j ∈ Finset.range ((k + 1) + 1), term j) = 1 := by
    have h := add_pow p q (k + 1)
    rw [hpq, one_pow] at h
    have hmatch : (∑ j ∈ Finset.range ((k + 1) + 1), term j) =
        ∑ m ∈ Finset.range ((k + 1) + 1),
          p ^ m * q ^ ((k + 1) - m) * (Nat.choose (k + 1) m : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [term]
      ring
    rw [hmatch]
    exact h.symm
  have hnonneg : ∀ j ∈ Finset.range ((k + 1) + 1), 0 ≤ term j := by
    intro j _
    dsimp only [term]
    positivity
  have hsub_eq : (∑ i ∈ Finset.range (k + 1),
      (Nat.choose (k + 1) (i + 1) : ℝ) * p ^ (i + 1) * q ^ (k - i)) =
      ∑ i ∈ Finset.range (k + 1), term (i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp only [term]
    have hexp : (k + 1) - (i + 1) = k - i := by omega
    rw [hexp]
  rw [hsub_eq]
  have hsplit := Finset.sum_range_succ' term (k + 1)
  have h0 : 0 ≤ term 0 := hnonneg 0 (Finset.mem_range.mpr (by omega))
  linarith

private lemma binomial_weighted_beta_le {k : ℕ} (hk : 1 ≤ k) {p q : ℝ}
    (hp : (2 : ℝ) / 3 ≤ p) (hpq : p + q = 1) (hq : 0 ≤ q) :
    (∑ i ∈ Finset.range (k + 1),
      (Nat.choose k i : ℝ) * p ^ i * q ^ (k - i) *
        (if i = 0 then 1 else (Nat.choose i (i / 2) : ℝ) / (2 : ℝ) ^ i)) ≤
      Real.sqrt (3 / (2 * (k : ℝ))) := by
  classical
  let w : ℕ → ℝ := fun i => (Nat.choose k i : ℝ) * p ^ i * q ^ (k - i)
  let beta : ℕ → ℝ := fun i =>
    if i = 0 then 1 else (Nat.choose i (i / 2) : ℝ) / (2 : ℝ) ^ i
  let f : ℕ → ℝ := fun i => 1 / Real.sqrt ((i : ℝ) + 1)
  have hp0 : 0 < p := by nlinarith
  have hw_nonneg : ∀ i, 0 ≤ w i := by
    intro i
    dsimp only [w]
    positivity
  have hf_nonneg : ∀ i, 0 ≤ f i := by
    intro i
    dsimp only [f]
    positivity
  have hw_sum : (∑ i ∈ Finset.range (k + 1), w i) = 1 := by
    have h := add_pow p q k
    rw [hpq, one_pow] at h
    have hmatch : (∑ i ∈ Finset.range (k + 1), w i) =
        ∑ m ∈ Finset.range (k + 1), p ^ m * q ^ (k - m) * (Nat.choose k m : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [w]
      ring
    rw [hmatch]
    exact h.symm
  have hbeta_le : ∀ i ∈ Finset.range (k + 1), beta i ≤ f i := by
    intro i _
    by_cases hi0 : i = 0
    · subst i
      simp [beta, f]
    · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
      dsimp only [beta, f]
      rw [if_neg hi0]
      simpa [Nat.cast_add, Nat.cast_one] using beta_le_inv_sqrt hi1
  have hsum_le_f : (∑ i ∈ Finset.range (k + 1), w i * beta i) ≤
      ∑ i ∈ Finset.range (k + 1), w i * f i := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (hbeta_le i hi) (hw_nonneg i)
  have hCS : (∑ i ∈ Finset.range (k + 1), w i * f i) ^ 2 ≤
      (∑ i ∈ Finset.range (k + 1), w i) *
        (∑ i ∈ Finset.range (k + 1), w i * (f i) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.range (k + 1))
      (f := fun i => Real.sqrt (w i))
      (g := fun i => Real.sqrt (w i) * f i)
    have hleft : (∑ i ∈ Finset.range (k + 1),
        Real.sqrt (w i) * (Real.sqrt (w i) * f i)) =
        ∑ i ∈ Finset.range (k + 1), w i * f i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nonneg i)]
    have hright1 : (∑ i ∈ Finset.range (k + 1), (Real.sqrt (w i)) ^ 2) =
        ∑ i ∈ Finset.range (k + 1), w i := by
      apply Finset.sum_congr rfl
      intro i _
      exact Real.sq_sqrt (hw_nonneg i)
    have hright2 : (∑ i ∈ Finset.range (k + 1), (Real.sqrt (w i) * f i) ^ 2) =
        ∑ i ∈ Finset.range (k + 1), w i * (f i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, Real.sq_sqrt (hw_nonneg i)]
    rw [hleft, hright1, hright2] at h
    exact h
  have hf_sq : ∀ i, (f i) ^ 2 = 1 / ((i : ℝ) + 1) := by
    intro i
    dsimp only [f]
    rw [div_pow, Real.sq_sqrt (by positivity), one_pow, one_div]
  have hsum_f2 : (∑ i ∈ Finset.range (k + 1), w i * (f i) ^ 2) =
      ∑ i ∈ Finset.range (k + 1),
        (Nat.choose k i : ℝ) * p ^ i * q ^ (k - i) / ((i : ℝ) + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [w]
    rw [hf_sq, mul_one_div]
  have hE_le : (∑ i ∈ Finset.range (k + 1), w i * (f i) ^ 2) ≤ 3 / (2 * (k : ℝ)) := by
    rw [hsum_f2]
    calc
      (∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * p ^ i * q ^ (k - i) / ((i : ℝ) + 1))
          ≤ 1 / (((k : ℝ) + 1) * p) := expect_inv_succ_le hp0 hpq hq
      _ ≤ 3 / (2 * (k : ℝ)) := by
        have hkp : 0 < ((k : ℝ) + 1) * p := by positivity
        have h2k : 0 < (2 : ℝ) * (k : ℝ) := by
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          positivity
        rw [div_le_div_iff₀ hkp h2k]
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        nlinarith
  have hCS' : (∑ i ∈ Finset.range (k + 1), w i * f i) ^ 2 ≤ 3 / (2 * (k : ℝ)) := by
    calc
      (∑ i ∈ Finset.range (k + 1), w i * f i) ^ 2
          ≤ 1 * (∑ i ∈ Finset.range (k + 1), w i * (f i) ^ 2) := by
            simpa [hw_sum] using hCS
      _ = ∑ i ∈ Finset.range (k + 1), w i * (f i) ^ 2 := one_mul _
      _ ≤ 3 / (2 * (k : ℝ)) := hE_le
  have hnonneg_sum : 0 ≤ ∑ i ∈ Finset.range (k + 1), w i * f i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw_nonneg i) (hf_nonneg i)
  have hfinal : (∑ i ∈ Finset.range (k + 1), w i * f i) ≤
      Real.sqrt (3 / (2 * (k : ℝ))) :=
    (Real.le_sqrt hnonneg_sum (by positivity)).mpr hCS'
  exact le_trans hsum_le_f hfinal

private lemma inv_pow_le_inv_mul_sqrt {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ((1 : ℝ) / (n : ℝ)) ^ k ≤ 1 / ((n : ℝ) * Real.sqrt (k : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
  have hk_le : k ≤ n ^ (k - 1) := by
    have h2 : k ≤ 2 ^ (k - 1) := by
      have h : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
      omega
    have hpow : 2 ^ (k - 1) ≤ n ^ (k - 1) :=
      Nat.pow_le_pow_left (by omega : 2 ≤ n) (k - 1)
    omega
  have hk_real : (k : ℝ) ≤ (n : ℝ) ^ (k - 1) := by exact_mod_cast hk_le
  have hsqrt_le_k : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hsqrt_le_pow : Real.sqrt (k : ℝ) ≤ (n : ℝ) ^ (k - 1) :=
    le_trans hsqrt_le_k hk_real
  have hnpow : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ']
  rw [one_div_pow, div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ k)
    (by positivity : (0 : ℝ) < (n : ℝ) * Real.sqrt (k : ℝ))]
  rw [one_mul, one_mul, hnpow]
  nlinarith

lemma mid_layer_card_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (((Finset.univ.filter fun g : Fin k → Fin n =>
        (∑ r : Fin k, (g r).val) = k * (n - 1) / 2).card : ℝ) / ((n : ℝ) ^ k)) ≤
      (1 + 3 * Real.sqrt (3 / 2)) / ((n : ℝ) * Real.sqrt (k : ℝ)) := by
  classical
  set m : ℕ := n / 2 with hm_def
  have hm_pos : 0 < m := by omega
  have h2m : 2 * m ≤ n := by omega
  have hup : n ≤ 2 * m + 1 := by omega
  have hnm : n ≤ 3 * m := by
    have := n_le_three_mul_div_two hn
    simpa [hm_def] using this
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_posR
  have hnmR : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hnm
  have hinv_m : 1 / (m : ℝ) ≤ 3 / (n : ℝ) := by
    rw [div_le_div_iff₀ hm_posR hn_posR]
    linarith
  have hcoef : (3 : ℝ) ≤ 1 + 3 * Real.sqrt (3 / 2) := by
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (3 / 2) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  have hsqrt_rewrite : Real.sqrt (3 / (2 * (k : ℝ))) =
      Real.sqrt (3 / 2) / Real.sqrt (k : ℝ) := by
    have harg : (3 : ℝ) / (2 * (k : ℝ)) = ((3 : ℝ) / 2) / (k : ℝ) := by
      field_simp
    rw [harg, Real.sqrt_div (by norm_num) (k : ℝ)]
  have hfinal_alg :
      1 / ((n : ℝ) * Real.sqrt (k : ℝ)) +
        (3 / (n : ℝ)) * Real.sqrt (3 / (2 * (k : ℝ))) =
      (1 + 3 * Real.sqrt (3 / 2)) / ((n : ℝ) * Real.sqrt (k : ℝ)) := by
    rw [hsqrt_rewrite]
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
    have hks : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt hsqrt_k_pos
    field_simp
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · -- even case
    have heven : n = 2 * m := by
      have hmval : m = n / 2 := hm_def
      omega
    have hcard := mid_layer_card_le_nat_even h2m hup heven hm_pos hk
    have hcardR : ((Finset.univ.filter fun g : Fin k → Fin n =>
          (∑ r : Fin k, (g r).val) = k * (n - 1) / 2).card : ℝ) ≤
        (m : ℝ) ^ (k - 1) * (Nat.choose k (k / 2) : ℝ) := by
      exact_mod_cast hcard
    have hden_eq : (n : ℝ) ^ k = (2 : ℝ) ^ k * (m : ℝ) ^ k := by
      rw [heven]
      push_cast
      rw [mul_pow]
    have hmpow : (m : ℝ) ^ k = (m : ℝ) * (m : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ']
    have hrow : ((m : ℝ) ^ (k - 1) * (Nat.choose k (k / 2) : ℝ)) * (m : ℝ) =
        ((Nat.choose k (k / 2) : ℝ) / (2 : ℝ) ^ k) *
          ((2 : ℝ) ^ k * (m : ℝ) ^ k) := by
      rw [hmpow]
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_posR
      have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hmne, h2ne]
    have hdiv_le : ((Finset.univ.filter fun g : Fin k → Fin n =>
          (∑ r : Fin k, (g r).val) = k * (n - 1) / 2).card : ℝ) / ((n : ℝ) ^ k) ≤
        ((Nat.choose k (k / 2) : ℝ) / (2 : ℝ) ^ k) / (m : ℝ) := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ k) hm_posR]
      rw [hden_eq]
      calc
        ((Finset.univ.filter fun g : Fin k → Fin n =>
            (∑ r : Fin k, (g r).val) = k * (n - 1) / 2).card : ℝ) * (m : ℝ)
            ≤ ((m : ℝ) ^ (k - 1) * (Nat.choose k (k / 2) : ℝ)) * (m : ℝ) := by
              exact mul_le_mul_of_nonneg_right hcardR (le_of_lt hm_posR)
        _ = ((Nat.choose k (k / 2) : ℝ) / (2 : ℝ) ^ k) *
              ((2 : ℝ) ^ k * (m : ℝ) ^ k) := hrow
    have hbeta_le := beta_le_inv_sqrt hk
    have hbeta_div : ((Nat.choose k (k / 2) : ℝ) / (2 : ℝ) ^ k) / (m : ℝ) ≤
        1 / ((m : ℝ) * Real.sqrt (k : ℝ)) := by
      have hs1 : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        apply Real.sqrt_le_sqrt
        push_cast
        linarith
      calc
        ((Nat.choose k (k / 2) : ℝ) / (2 : ℝ) ^ k) / (m : ℝ)
            = ((Nat.choose k (k / 2) : ℝ) / (2 : ℝ) ^ k) * (1 / (m : ℝ)) := by ring
        _ ≤ (1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) * (1 / (m : ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              simpa [Nat.cast_add, Nat.cast_one] using hbeta_le
        _ = 1 / ((m : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by field_simp
        _ ≤ 1 / ((m : ℝ) * Real.sqrt (k : ℝ)) := by
              apply div_le_div_of_nonneg_left (by norm_num)
              · positivity
              · nlinarith [hm_posR, hs1]
    have hto3 : ((Finset.univ.filter fun g : Fin k → Fin n =>
          (∑ r : Fin k, (g r).val) = k * (n - 1) / 2).card : ℝ) / ((n : ℝ) ^ k) ≤
        3 / ((n : ℝ) * Real.sqrt (k : ℝ)) := by
      calc
        _ ≤ 1 / ((m : ℝ) * Real.sqrt (k : ℝ)) := le_trans hdiv_le hbeta_div
        _ = (1 / (m : ℝ)) * (1 / Real.sqrt (k : ℝ)) := by field_simp
        _ ≤ (3 / (n : ℝ)) * (1 / Real.sqrt (k : ℝ)) := by
              apply mul_le_mul_of_nonneg_right hinv_m (by positivity)
        _ = 3 / ((n : ℝ) * Real.sqrt (k : ℝ)) := by field_simp
    have htarget : 3 / ((n : ℝ) * Real.sqrt (k : ℝ)) ≤
        (1 + 3 * Real.sqrt (3 / 2)) / ((n : ℝ) * Real.sqrt (k : ℝ)) := by
      have hD : 0 < (n : ℝ) * Real.sqrt (k : ℝ) := by positivity
      rw [div_le_div_iff₀ hD hD]
      nlinarith
    exact le_trans hto3 htarget
  · -- odd case
    have hodd : n = 2 * m + 1 := by
      have hmval : m = n / 2 := hm_def
      omega
    have hcard := mid_layer_card_le_nat_odd h2m hup hm_pos (k := k)
    have hcardR : ((Finset.univ.filter fun g : Fin k → Fin n =>
          (∑ r : Fin k, (g r).val) = k * (n - 1) / 2).card : ℝ) ≤
        1 + ∑ j ∈ Finset.range k,
          (Nat.choose k (j + 1) : ℝ) * ((m : ℝ) ^ j * (Nat.choose (j + 1) ((j + 1) / 2) : ℝ)) := by
      exact_mod_cast hcard
    let p : ℝ := 2 * (m : ℝ) / (n : ℝ)
    let q : ℝ := 1 / (n : ℝ)
    let beta : ℕ → ℝ := fun i =>
      if i = 0 then 1 else (Nat.choose i (i / 2) : ℝ) / (2 : ℝ) ^ i
    let term : ℕ → ℝ := fun i =>
      (Nat.choose k i : ℝ) * p ^ i * q ^ (k - i) * beta i
    have hn_cast : (n : ℝ) = 2 * (m : ℝ) + 1 := by
      have h : (n : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hodd
      simpa using h
    have hpq : p + q = 1 := by
      dsimp only [p, q]
      rw [hn_cast]
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_posR
      field_simp
    have hp_ge : (2 : ℝ) / 3 ≤ p := by
      dsimp only [p]
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hn_posR]
      have : 2 * (m : ℝ) * 3 ≥ 2 * (n : ℝ) := by nlinarith
      nlinarith
    have hq_nonneg : 0 ≤ q := by dsimp only [q]; positivity
    have hsum_term : (∑ j ∈ Finset.range k,
          (Nat.choose k (j + 1) : ℝ) *
            ((m : ℝ) ^ j * (Nat.choose (j + 1) ((j + 1) / 2) : ℝ))) =
        (1 / (m : ℝ)) * (∑ j ∈ Finset.range k, term (j + 1)) * (n : ℝ) ^ k := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      dsimp only [term, p, q, beta]
      rw [if_neg (by omega : j + 1 ≠ 0)]
      rw [hn_cast]
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_posR
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      have hdenne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      have hdenpow : (2 * (m : ℝ) + 1) ^ k =
          (2 * (m : ℝ) + 1) ^ (j + 1) * (2 * (m : ℝ) + 1) ^ (k - (j + 1)) := by
        rw [← pow_add, show (j + 1) + (k - (j + 1)) = k by omega]
      have hmpow' : (m : ℝ) ^ (j + 1) = (m : ℝ) * (m : ℝ) ^ j := by
        rw [pow_succ']
      rw [hdenpow, div_pow, one_div_pow, mul_pow, hmpow']
      field_simp [hmne, h2ne, hdenne]
    have hsum_le_full : (∑ j ∈ Finset.range k, term (j + 1)) ≤
        ∑ i ∈ Finset.range (k + 1), term i := by
      have hsplit := Finset.sum_range_succ' term k
      have hterm0 : 0 ≤ term 0 := by
        dsimp only [term, beta]
        simp
        positivity
      linarith
    have hfull_le := binomial_weighted_beta_le hk hp_ge hpq hq_nonneg
    have hweighted : (∑ i ∈ Finset.range (k + 1), term i) ≤
        Real.sqrt (3 / (2 * (k : ℝ))) := by
      simpa [term, beta, p, q] using hfull_le
    have hdiv_card : ((Finset.univ.filter fun g : Fin k → Fin n =>
          (∑ r : Fin k, (g r).val) = k * (n - 1) / 2).card : ℝ) / ((n : ℝ) ^ k) ≤
        1 / (n : ℝ) ^ k + (1 / (m : ℝ)) * Real.sqrt (3 / (2 * (k : ℝ))) := by
      have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := by positivity
      rw [div_le_iff₀ hnk_pos]
      calc
        ((Finset.univ.filter fun g : Fin k → Fin n =>
            (∑ r : Fin k, (g r).val) = k * (n - 1) / 2).card : ℝ)
            ≤ 1 + ∑ j ∈ Finset.range k,
                (Nat.choose k (j + 1) : ℝ) *
                  ((m : ℝ) ^ j * (Nat.choose (j + 1) ((j + 1) / 2) : ℝ)) := hcardR
        _ = (1 / (n : ℝ) ^ k + (1 / (m : ℝ)) * (∑ j ∈ Finset.range k, term (j + 1))) *
              (n : ℝ) ^ k := by
            rw [hsum_term]
            have hnkne : (n : ℝ) ^ k ≠ 0 := ne_of_gt hnk_pos
            field_simp [hnkne]
        _ ≤ (1 / (n : ℝ) ^ k + (1 / (m : ℝ)) * Real.sqrt (3 / (2 * (k : ℝ)))) *
              (n : ℝ) ^ k := by
            have hS : (∑ j ∈ Finset.range k, term (j + 1)) ≤
                Real.sqrt (3 / (2 * (k : ℝ))) := le_trans hsum_le_full hweighted
            have hA : 0 ≤ 1 / (m : ℝ) := by positivity
            have hmul := mul_le_mul_of_nonneg_left hS hA
            exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hmul) (by positivity)
    have hqpow : (1 / (n : ℝ)) ^ k ≤ 1 / ((n : ℝ) * Real.sqrt (k : ℝ)) :=
      inv_pow_le_inv_mul_sqrt hn hk
    have hmul_le : (1 / (m : ℝ)) * Real.sqrt (3 / (2 * (k : ℝ))) ≤
        (3 / (n : ℝ)) * Real.sqrt (3 / (2 * (k : ℝ))) :=
      mul_le_mul_of_nonneg_right hinv_m (by positivity)
    have hcombined : 1 / (n : ℝ) ^ k + (1 / (m : ℝ)) * Real.sqrt (3 / (2 * (k : ℝ))) ≤
        (1 + 3 * Real.sqrt (3 / 2)) / ((n : ℝ) * Real.sqrt (k : ℝ)) := by
      have h1 : 1 / (n : ℝ) ^ k ≤ 1 / ((n : ℝ) * Real.sqrt (k : ℝ)) := by
        have := hqpow
        rwa [one_div_pow] at this
      have h2 : (1 / (m : ℝ)) * Real.sqrt (3 / (2 * (k : ℝ))) ≤
          3 * Real.sqrt (3 / 2) / ((n : ℝ) * Real.sqrt (k : ℝ)) := by
        calc
          (1 / (m : ℝ)) * Real.sqrt (3 / (2 * (k : ℝ)))
              ≤ (3 / (n : ℝ)) * Real.sqrt (3 / (2 * (k : ℝ))) := hmul_le
          _ = 3 * Real.sqrt (3 / 2) / ((n : ℝ) * Real.sqrt (k : ℝ)) := by
                rw [hsqrt_rewrite]
                have hnne : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
                have hksne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt hsqrt_k_pos
                field_simp [hnne, hksne]
      calc
        1 / (n : ℝ) ^ k + (1 / (m : ℝ)) * Real.sqrt (3 / (2 * (k : ℝ)))
            ≤ 1 / ((n : ℝ) * Real.sqrt (k : ℝ)) +
                3 * Real.sqrt (3 / 2) / ((n : ℝ) * Real.sqrt (k : ℝ)) := add_le_add h1 h2
        _ = (1 + 3 * Real.sqrt (3 / 2)) / ((n : ℝ) * Real.sqrt (k : ℝ)) := by
              rw [← add_div]
    exact le_trans hdiv_card hcombined

/-! ### Sparse permutation bound -/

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

/-! ### Theorem 1A: i.i.d. and sparse permutation bounds -/

theorem theorem_target1A_iid_scd {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (a : Fin n → ℝ) (ha : Function.Injective a)
    (b : Fin k → ℝ) (hb : ∀ r, b r ≠ 0) (x : ℝ) :
    iidAtomProb a b x ≤
      (1 + 3 * Real.sqrt (3 / 2)) / ((n : ℝ) * Real.sqrt (k : ℝ)) := by
  exact le_trans (iidAtomProb_le_mid_layer hn a ha b hb x) (mid_layer_card_le hn hk)

theorem theorem_target1A_sparse_perm {n : ℕ} (hn : 2 ≤ n)
    (a w : Fin n → ℝ) (ha : Function.Injective a)
    (hk1 : 1 ≤ n - maxMult w)
    (hk2 : ((n - maxMult w : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ)) (x : ℝ) :
    permAtomProb w a x ≤
      (2 * (1 + 3 * Real.sqrt (3 / 2))) /
        ((n : ℝ) * Real.sqrt ((n - maxMult w : ℕ) : ℝ)) := by
  classical
  let m : ℕ := maxMult w
  let k : ℕ := n - m
  have hm_pos : 1 ≤ m := by
    dsimp only [m]
    exact maxMult_pos (by omega) w
  have hm_le : m ≤ n := by
    dsimp only [m]
    exact maxMult_le w
  have hkpos : 1 ≤ k := by simpa [k, m] using hk1
  have hk_le_n : k ≤ n := by dsimp only [k]; omega
  have hk2' : (k : ℝ) ≤ Real.sqrt (n : ℝ) := by simpa [k, m] using hk2
  obtain ⟨c0, hc0⟩ := exists_fiber_card_eq_maxMult (by omega : 1 ≤ n) w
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
        ∑ r : Fin k, (w (eFin r) - c0) * a (π (eFin r)) := by
      rw [Finset.sum_subtype (p := fun i : Fin n => i ∈ U) U (by intro i; rfl)
        (fun i => (w i - c0) * a (π i))]
      exact (Equiv.sum_comp eEquiv.symm
        (fun i : {i : Fin n // i ∈ U} => (w i.1 - c0) * a (π i.1))).symm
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
    -- hcard_perm has LHS with explicit filter, definitionally P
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
  have hperm_le_A : permAtomProb w a x ≤ (A.card : ℝ) / (Nat.descFactorial n k : ℝ) := by
    rw [hpermAtom]
    calc
      (P.card : ℝ) / (Nat.factorial n : ℝ)
          ≤ ((A.card : ℝ) * (Nat.factorial (n - k) : ℝ)) / (Nat.factorial n : ℝ) := by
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
          = ((A.card : ℝ) / (n : ℝ) ^ k) * ((n : ℝ) ^ k / (Nat.descFactorial n k : ℝ)) := by
            field_simp [hdesc_pos.ne', hnpow_pos.ne']
      _ ≤ ((A.card : ℝ) / (n : ℝ) ^ k) * 2 := by
            apply mul_le_mul_of_nonneg_left hratio
            positivity
      _ = 2 * ((A.card : ℝ) / (n : ℝ) ^ k) := by ring
  have hiid_bound := theorem_target1A_iid_scd hn hkpos a ha b hb y
  calc
    permAtomProb w a x
        ≤ (A.card : ℝ) / (Nat.descFactorial n k : ℝ) := hperm_le_A
    _ ≤ 2 * iidAtomProb a b y := hA_le
    _ ≤ 2 * ((1 + 3 * Real.sqrt (3 / 2)) / ((n : ℝ) * Real.sqrt (k : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hiid_bound (by norm_num)
    _ = (2 * (1 + 3 * Real.sqrt (3 / 2))) /
          ((n : ℝ) * Real.sqrt ((n - maxMult w : ℕ) : ℝ)) := by
          simp [k, m]
          ring

/-! ### Index selection for Pawlowski stability -/

private lemma card_filter_val_lt {n t : ℕ} (ht : t ≤ n) :
    (Finset.univ.filter fun j : Fin n => j.val < t).card = t := by
  classical
  let f : Fin t → Fin n := fun k => ⟨k.val, by have := k.isLt; omega⟩
  have hset : (Finset.univ.filter fun j : Fin n => j.val < t) =
      Finset.univ.image f := by
    ext j
    constructor
    · intro hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, by apply Fin.ext; rfl⟩
    · intro hj
      rcases Finset.mem_image.mp hj with ⟨k, -, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact k.isLt
  rw [hset, Finset.card_image_of_injOn]
  · simp
  · intro k1 _ k2 _ h
    apply Fin.ext
    exact congrArg (fun x : Fin n => x.val) h

private lemma card_filter_val_le (i : Fin n) :
    (Finset.univ.filter fun j : Fin n => j.val ≤ i.val).card = i.val + 1 := by
  have hset : (Finset.univ.filter fun j : Fin n => j.val ≤ i.val) =
      Finset.univ.filter fun j : Fin n => j.val < i.val + 1 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hset]
  exact card_filter_val_lt (by have := i.isLt; omega)

private lemma mem_of_downward_closed_iff {n : ℕ} {S : Finset (Fin n)}
    (hdown : ∀ i j : Fin n, i ∈ S → j ≤ i → j ∈ S) (i : Fin n) :
    i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have hTsub : (Finset.univ.filter fun j : Fin n => j.val ≤ i.val) ⊆ S := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hdown i j hi (Fin.le_def.mpr hj)
    have hcard := Finset.card_le_card hTsub
    rw [card_filter_val_le i] at hcard
    omega
  · intro hi
    by_contra hnot
    have hSsub : S ⊆ Finset.univ.filter fun j : Fin n => j.val < i.val := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      have hle : i ≤ j := Fin.le_def.mpr (by omega)
      exact hnot (hdown j i hj hle)
    have hcard := Finset.card_le_card hSsub
    rw [card_filter_val_lt (by have := i.isLt; omega)] at hcard
    omega

private lemma sqrt_div_four (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (x / 4) = Real.sqrt x / 2 := by
  rw [Real.sqrt_div hx 4]
  norm_num

private lemma bound_from_min_ge_quarter {n k mn : ℕ} (hn : 2 ≤ n)
    (hmin : (k : ℝ) / 4 ≤ (mn : ℝ)) :
    ((n : ℝ) * Real.sqrt (k : ℝ)) / (4 * Real.sqrt 2) ≤
      ((n - 1 : ℕ) : ℝ) * Real.sqrt ((mn : ℕ) : ℝ) := by
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hsqrt_min : Real.sqrt (k : ℝ) / 2 ≤ Real.sqrt (mn : ℝ) := by
    have h := Real.sqrt_le_sqrt hmin
    rw [sqrt_div_four (k : ℝ) hk0] at h
    exact h
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := lt_of_lt_of_le zero_lt_one hsqrt2
  have hsqrtk0 : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hcoef : (n : ℝ) / 4 ≤ ((n - 1 : ℕ) : ℝ) / 2 := by
    rw [hnsub]
    linarith
  have hmid : ((n : ℝ) * Real.sqrt (k : ℝ)) / 4 ≤
      ((n - 1 : ℕ) : ℝ) * (Real.sqrt (k : ℝ) / 2) := by
    have := mul_le_mul_of_nonneg_right hcoef hsqrtk0
    nlinarith
  have hfirst : ((n : ℝ) * Real.sqrt (k : ℝ)) / (4 * Real.sqrt 2) ≤
      ((n : ℝ) * Real.sqrt (k : ℝ)) / 4 := by
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by nlinarith [hsqrt2])
  have hmid2 : ((n : ℝ) * Real.sqrt (k : ℝ)) / 4 ≤
      ((n - 1 : ℕ) : ℝ) * Real.sqrt (mn : ℝ) := by
    have hnonneg : 0 ≤ ((n - 1 : ℕ) : ℝ) := by positivity
    calc
      ((n : ℝ) * Real.sqrt (k : ℝ)) / 4
          ≤ ((n - 1 : ℕ) : ℝ) * (Real.sqrt (k : ℝ) / 2) := hmid
      _ ≤ ((n - 1 : ℕ) : ℝ) * Real.sqrt (mn : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_min hnonneg
  exact le_trans hfirst hmid2

private lemma sqrt_div_eight (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (x / 8) = Real.sqrt x / (2 * Real.sqrt 2) := by
  have h8 : Real.sqrt (8 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  rw [Real.sqrt_div hx 8, h8]

private lemma bound_from_min_ge_eighth {n k mn : ℕ} (hn : 3 ≤ n) (hkn : k ≤ n)
    (hmin : (n : ℝ) / 8 ≤ (mn : ℝ)) :
    ((n : ℝ) * Real.sqrt (k : ℝ)) / (4 * Real.sqrt 2) ≤
      ((n - 1 : ℕ) : ℝ) * Real.sqrt ((mn : ℕ) : ℝ) := by
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hsqrt_min : Real.sqrt (n : ℝ) / (2 * Real.sqrt 2) ≤ Real.sqrt (mn : ℝ) := by
    have h := Real.sqrt_le_sqrt hmin
    rw [sqrt_div_eight (n : ℝ) hn0] at h
    exact h
  have hsqrt_kn : Real.sqrt (k : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast hkn
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := lt_of_lt_of_le zero_lt_one hsqrt2
  have hsqrtk0 : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hnonneg : 0 ≤ ((n - 1 : ℕ) : ℝ) := by positivity
  have hstep1 : ((n : ℝ) * Real.sqrt (k : ℝ)) / (4 * Real.sqrt 2) ≤
      ((n : ℝ) * Real.sqrt (n : ℝ)) / (4 * Real.sqrt 2) := by
    apply div_le_div_of_nonneg_right
    · exact mul_le_mul_of_nonneg_left hsqrt_kn hn0
    · positivity
  have hstep2 : ((n : ℝ) * Real.sqrt (n : ℝ)) / (4 * Real.sqrt 2) ≤
      ((n - 1 : ℕ) : ℝ) * (Real.sqrt (n : ℝ) / (2 * Real.sqrt 2)) := by
    have hcoef : (n : ℝ) / (4 * Real.sqrt 2) ≤
        ((n - 1 : ℕ) : ℝ) / (2 * Real.sqrt 2) := by
      rw [hnsub]
      have h2pos : 0 < 2 * Real.sqrt 2 := by positivity
      apply (div_le_div_iff₀ (by positivity : 0 < 4 * Real.sqrt 2) h2pos).mpr
      nlinarith
    have h := mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg (n : ℝ))
    have hL : (n : ℝ) / (4 * Real.sqrt 2) * Real.sqrt (n : ℝ) =
        ((n : ℝ) * Real.sqrt (n : ℝ)) / (4 * Real.sqrt 2) := by
      field_simp
    have hR : ((n - 1 : ℕ) : ℝ) / (2 * Real.sqrt 2) * Real.sqrt (n : ℝ) =
        ((n - 1 : ℕ) : ℝ) * (Real.sqrt (n : ℝ) / (2 * Real.sqrt 2)) := by
      field_simp
    rwa [hL, hR] at h
  have hstep3 : ((n - 1 : ℕ) : ℝ) * (Real.sqrt (n : ℝ) / (2 * Real.sqrt 2)) ≤
      ((n - 1 : ℕ) : ℝ) * Real.sqrt (mn : ℝ) :=
    mul_le_mul_of_nonneg_left hsqrt_min hnonneg
  exact le_trans hstep1 (le_trans hstep2 hstep3)

theorem lemma_1_1_index_selection {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ)
    (hw : Monotone w) (hk1 : 2 ≤ n - maxMult w) (hk2 : n - maxMult w ≤ n - 1) :
    ∃ i₁ i₂ : ℕ, 1 ≤ i₁ ∧ 1 ≤ i₂ ∧ i₁ + i₂ = n - 1 ∧
      (∃ h1 : i₁ - 1 < n, ∃ h2 : n - i₂ - 1 < n,
        w ⟨i₁ - 1, h1⟩ < w ⟨n - i₂ - 1, h2⟩) ∧
      ((n : ℝ) * Real.sqrt ((n - maxMult w : ℕ) : ℝ)) / (4 * Real.sqrt 2) ≤
        ((i₁ + i₂ : ℕ) : ℝ) * Real.sqrt ((min i₁ i₂ : ℕ) : ℝ) := by
  classical
  let m : ℕ := maxMult w
  let k : ℕ := n - m
  have hm1 : 1 ≤ m := by
    dsimp only [m]
    exact maxMult_pos (by omega) w
  have hmle : m ≤ n := by
    dsimp only [m]
    exact maxMult_le w
  have hkpos : 2 ≤ k := by simpa [k, m] using hk1
  have hkle : k ≤ n - 1 := by simpa [k, m] using hk2
  have hmk : n = m + k := by dsimp only [k]; omega
  obtain ⟨c, hc⟩ := exists_fiber_card_eq_maxMult (by omega : 1 ≤ n) w
  have hc_m : (Finset.univ.filter fun i : Fin n => w i = c).card = m := by
    simpa [m] using hc
  let Slt : Finset (Fin n) := Finset.univ.filter fun i => w i < c
  let Sle : Finset (Fin n) := Finset.univ.filter fun i => w i ≤ c
  have hL_down : ∀ i j : Fin n, i ∈ Slt → j ≤ i → j ∈ Slt := by
    intro i j hi hji
    simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_le_of_lt (hw hji) hi
  have hLe_down : ∀ i j : Fin n, i ∈ Sle → j ≤ i → j ∈ Sle := by
    intro i j hi hji
    simp only [Sle, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact le_trans (hw hji) hi
  let L : ℕ := Slt.card
  have hSlt_iff : ∀ i : Fin n, i ∈ Slt ↔ i.val < L := by
    intro i
    simpa [L] using mem_of_downward_closed_iff hL_down i
  have hSle_iff_val : ∀ i : Fin n, i ∈ Sle ↔ i.val < Sle.card := by
    intro i
    exact mem_of_downward_closed_iff hLe_down i
  have hdiff : Sle \ Slt = Finset.univ.filter fun i : Fin n => w i = c := by
    ext i
    simp only [Finset.mem_sdiff, Slt, Sle, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact le_antisymm h1 (not_lt.mp h2)
    · intro h
      exact ⟨by linarith, by linarith⟩
  have hsub : Slt ⊆ Sle := by
    intro i hi
    simp only [Slt, Sle, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    linarith
  have hSle_card : Sle.card = L + m := by
    have hcardDiff : (Sle \ Slt).card = m := by
      rw [hdiff]
      exact hc_m
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub] at hcardDiff
    dsimp only [L] at hcardDiff ⊢
    have hsubcard : Slt.card ≤ Sle.card := Finset.card_le_card hsub
    omega
  have hL_le_k : L ≤ k := by
    have hleN : Sle.card ≤ n := by
      simpa using Finset.card_le_univ Sle
    omega
  let P : ℕ := k - L
  have hLP : L + P = k := by dsimp only [P]; omega
  have hlt_iff : ∀ i : Fin n, w i < c ↔ i.val < L := by
    intro i
    simpa [Slt] using hSlt_iff i
  have hle_iff : ∀ i : Fin n, w i ≤ c ↔ i.val < L + m := by
    intro i
    have := hSle_iff_val i
    have hmem : i ∈ Sle ↔ w i ≤ c := by simp [Sle]
    rw [hmem, hSle_card] at this
    exact this
  have hgt_iff : ∀ i : Fin n, c < w i ↔ L + m ≤ i.val := by
    intro i
    constructor
    · intro h
      by_contra hnot
      have := (hle_iff i).mpr (by omega : i.val < L + m)
      linarith
    · intro h
      by_contra hnot
      have hle : w i ≤ c := le_of_not_gt hnot
      have := (hle_iff i).mp hle
      omega
  have heq_iff : ∀ i : Fin n, w i = c ↔ L ≤ i.val ∧ i.val < L + m := by
    intro i
    constructor
    · intro h
      constructor
      · by_contra hnot
        have hlt : i.val < L := by omega
        have := (hlt_iff i).mpr hlt
        linarith
      · exact (hle_iff i).mp (le_of_eq h)
    · rintro ⟨h1, h2⟩
      have hle : w i ≤ c := (hle_iff i).mpr h2
      have hnot : ¬ w i < c := by
        intro hltc
        have := (hlt_iff i).mp hltc
        omega
      exact le_antisymm hle (not_lt.mp hnot)
  let Good : ℕ → Prop := fun s =>
    1 ≤ s ∧ s ≤ n - 2 ∧
      (∃ h1 : s - 1 < n, ∃ h2 : s < n, w ⟨s - 1, h1⟩ < w ⟨s, h2⟩) ∧
      ((n : ℝ) * Real.sqrt (k : ℝ)) / (4 * Real.sqrt 2) ≤
        ((n - 1 : ℕ) : ℝ) * Real.sqrt ((min s (n - 1 - s) : ℕ) : ℝ)
  have quarter_of_nat : ∀ mn : ℕ, k ≤ 4 * mn →
      ((n : ℝ) * Real.sqrt (k : ℝ)) / (4 * Real.sqrt 2) ≤
        ((n - 1 : ℕ) : ℝ) * Real.sqrt ((mn : ℕ) : ℝ) := by
    intro mn h
    apply bound_from_min_ge_quarter (by omega : 2 ≤ n)
    have hR : (k : ℝ) ≤ 4 * (mn : ℝ) := by exact_mod_cast h
    linarith
  have eighth_of_nat : ∀ mn : ℕ, n ≤ 8 * mn →
      ((n : ℝ) * Real.sqrt (k : ℝ)) / (4 * Real.sqrt 2) ≤
        ((n - 1 : ℕ) : ℝ) * Real.sqrt ((mn : ℕ) : ℝ) := by
    intro mn h
    apply bound_from_min_ge_eighth hn (by omega : k ≤ n)
    have hR : (n : ℝ) ≤ 8 * (mn : ℝ) := by exact_mod_cast h
    linarith
  have hGood : ∃ s, Good s := by
    by_cases hhalf : 2 * k ≤ n
    · -- Case k ≤ n/2
      have hk_le_m : k ≤ m := by omega
      have hm2 : 2 ≤ m := le_trans hkpos hk_le_m
      by_cases hPL : L ≤ P
      · by_cases hP2 : 2 ≤ P
        · -- Subcase 1a
          let s : ℕ := L + m
          have hs1 : 1 ≤ s := by omega
          have hs2 : s ≤ n - 2 := by omega
          have hstrict : ∃ h1 : s - 1 < n, ∃ h2 : s < n,
              w ⟨s - 1, h1⟩ < w ⟨s, h2⟩ := by
            have h1c : w ⟨s - 1, by omega⟩ = c := by
              rw [heq_iff]
              constructor <;> dsimp only [s] <;> omega
            have h2c : c < w ⟨s, by omega⟩ := by
              exact (hgt_iff ⟨s, by omega⟩).mpr (by dsimp only [s]; omega)
            exact ⟨by omega, by omega, lt_of_eq_of_lt h1c h2c⟩
          have hmin_eq : min s (n - 1 - s) = P - 1 := by
            dsimp only [s]
            omega
          have hk4 : k ≤ 4 * (P - 1) := by omega
          have hbound : ((n : ℝ) * Real.sqrt (k : ℝ)) / (4 * Real.sqrt 2) ≤
              ((n - 1 : ℕ) : ℝ) * Real.sqrt ((min s (n - 1 - s) : ℕ) : ℝ) := by
            rw [hmin_eq]
            exact quarter_of_nat (P - 1) hk4
          exact ⟨s, hs1, hs2, hstrict, hbound⟩
        · -- Subcase 1b: P ≤ 1 and P ≥ L
          have hP1 : P = 1 := by omega
          have hL1 : L = 1 := by omega
          have hk2 : k = 2 := by omega
          let s : ℕ := 1
          have hs1 : 1 ≤ s := by omega
          have hs2 : s ≤ n - 2 := by omega
          have hstrict : ∃ h1 : s - 1 < n, ∃ h2 : s < n,
              w ⟨s - 1, h1⟩ < w ⟨s, h2⟩ := by
            have h1c : w ⟨s - 1, by omega⟩ < c := by
              rw [hlt_iff]
              dsimp only [s]
              omega
            have h2c : w ⟨s, by omega⟩ = c := by
              rw [heq_iff]
              dsimp only [s]
              constructor <;> omega
            exact ⟨by omega, by omega, lt_of_lt_of_eq h1c h2c.symm⟩
          have hmin_eq : min s (n - 1 - s) = 1 := by
            dsimp only [s]
            omega
          have hbound : ((n : ℝ) * Real.sqrt (k : ℝ)) / (4 * Real.sqrt 2) ≤
              ((n - 1 : ℕ) : ℝ) * Real.sqrt ((min s (n - 1 - s) : ℕ) : ℝ) := by
            rw [hmin_eq]
            apply quarter_of_nat 1
            omega
          exact ⟨s, hs1, hs2, hstrict, hbound⟩
      · -- Subcase 1c: L > P
        have hLPgt : P < L := by omega
        let s : ℕ := L
        have hs1 : 1 ≤ s := by omega
        have hs2 : s ≤ n - 2 := by omega
        have hstrict : ∃ h1 : s - 1 < n, ∃ h2 : s < n,
            w ⟨s - 1, h1⟩ < w ⟨s, h2⟩ := by
          have h1c : w ⟨s - 1, by omega⟩ < c := by
            rw [hlt_iff]
            dsimp only [s]
            omega
          have h2c : w ⟨s, by omega⟩ = c := by
            rw [heq_iff]
            dsimp only [s]
            constructor <;> omega
          exact ⟨by omega, by omega, lt_of_lt_of_eq h1c h2c.symm⟩
        have hmin_ge : L - 1 ≤ min s (n - 1 - s) := by
          dsimp only [s]
          apply le_min
          · omega
          · omega
        have hk4 : k ≤ 4 * (L - 1) := by omega
        have hbound : ((n : ℝ) * Real.sqrt (k : ℝ)) / (4 * Real.sqrt 2) ≤
            ((n - 1 : ℕ) : ℝ) * Real.sqrt ((min s (n - 1 - s) : ℕ) : ℝ) := by
          apply quarter_of_nat (min s (n - 1 - s))
          omega
        exact ⟨s, hs1, hs2, hstrict, hbound⟩
    · -- Case k > n/2
      have hkgt : n < 2 * k := by omega
      have hmk_sub : m = n - k := by dsimp only [k]; omega
      let t : ℕ := (n + 3) / 4
      have ht1 : 1 ≤ t := by dsimp only [t]; omega
      have ht_ge : n ≤ 4 * t := by dsimp only [t]; omega
      have htm : t + m ≤ n - 1 := by
        dsimp only [t]
        omega
      let ι : Fin (m + 1) → Fin n := fun j =>
        ⟨t - 1 + j.val, by have := j.isLt; omega⟩
      let A : Finset (Fin n) :=
        Finset.univ.filter fun i : Fin n => t - 1 ≤ i.val ∧ i.val < t + m
      have hAset : A = Finset.univ.image ι := by
        ext i
        constructor
        · intro hi
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine Finset.mem_image.mpr
            ⟨⟨i.val - (t - 1), by omega⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          simp only [ι]
          omega
        · intro hi
          rcases Finset.mem_image.mp hi with ⟨j, -, rfl⟩
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, ι]
          have := j.isLt
          omega
      have hAcard : A.card = m + 1 := by
        rw [hAset, Finset.card_image_of_injOn]
        · simp
        · intro j1 _ j2 _ h
          apply Fin.ext
          have hv := congrArg Fin.val h
          simp only [ι] at hv
          omega
      have hadj_strict : ∃ j : Fin m,
          w (ι ⟨j.val, by omega⟩) < w (ι ⟨j.val + 1, by omega⟩) := by
        by_contra h
        have hadj_eq : ∀ (j : ℕ) (hj : j < m),
            w (ι ⟨j + 1, by omega⟩) = w (ι ⟨j, by omega⟩) := by
          intro j hj
          have hle : w (ι ⟨j, by omega⟩) ≤ w (ι ⟨j + 1, by omega⟩) := by
            apply hw
            apply Fin.le_def.mpr
            change t - 1 + j ≤ t - 1 + (j + 1)
            omega
          have hnot : ¬ w (ι ⟨j, by omega⟩) < w (ι ⟨j + 1, by omega⟩) := by
            intro hlt
            exact h ⟨⟨j, hj⟩, hlt⟩
          exact le_antisymm (le_of_not_gt hnot) hle
        have hconst : ∀ (j : ℕ) (hj : j ≤ m),
            w (ι ⟨j, by omega⟩) = w (ι ⟨0, by omega⟩) := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ih =>
            intro hj
            have hjm : j < m := by omega
            rw [hadj_eq j hjm, ih (by omega)]
        have hAsub : A ⊆ Finset.univ.filter fun i : Fin n =>
            w i = w (ι ⟨0, by omega⟩) := by
          intro i hi
          rw [hAset] at hi
          rcases Finset.mem_image.mp hi with ⟨j, -, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hconst j.val (by have := j.isLt; omega)
        have hcard_le := Finset.card_le_card hAsub
        have hfiber_le := fiber_card_le_maxMult w (w (ι ⟨0, by omega⟩))
        have hmax : maxMult w = m := rfl
        omega
      obtain ⟨j, hjlt⟩ := hadj_strict
      let s : ℕ := t + j.val
      have hs1 : 1 ≤ s := by omega
      have hs2 : s ≤ n - 2 := by
        have hjltm : j.val < m := j.isLt
        omega
      have hstrict : ∃ h1 : s - 1 < n, ∃ h2 : s < n,
          w ⟨s - 1, h1⟩ < w ⟨s, h2⟩ := by
        have e1 : (⟨s - 1, by omega⟩ : Fin n) = ι ⟨j.val, by omega⟩ := by
          apply Fin.ext
          simp only [ι, s]
          omega
        have e2 : (⟨s, by omega⟩ : Fin n) = ι ⟨j.val + 1, by omega⟩ := by
          apply Fin.ext
          simp only [ι, s]
          omega
        refine ⟨by omega, by omega, ?_⟩
        rw [e1, e2]
        exact hjlt
      have hs_ge_t : t ≤ s := by dsimp only [s]; omega
      have hi2_nat : n - 1 ≤ 4 * (n - 1 - s) := by
        have := j.isLt
        dsimp only [s]
        omega
      have h8s : n ≤ 8 * s := by omega
      have h8min : n ≤ 8 * min s (n - 1 - s) := by
        rcases le_total s (n - 1 - s) with hle | hle
        · rw [min_eq_left hle]
          exact h8s
        · rw [min_eq_right hle]
          omega
      have hbound : ((n : ℝ) * Real.sqrt (k : ℝ)) / (4 * Real.sqrt 2) ≤
          ((n - 1 : ℕ) : ℝ) * Real.sqrt ((min s (n - 1 - s) : ℕ) : ℝ) :=
        eighth_of_nat (min s (n - 1 - s)) h8min
      exact ⟨s, hs1, hs2, hstrict, hbound⟩
  obtain ⟨s, hs1, hs2, hstrict, hbound⟩ := hGood
  refine ⟨s, n - 1 - s, hs1, by omega, by omega, ?_, ?_⟩
  · rcases hstrict with ⟨h1, h2, hlt⟩
    have e1 : (⟨s - 1, by omega⟩ : Fin n) = ⟨s - 1, h1⟩ := Fin.ext rfl
    have e2 : (⟨n - (n - 1 - s) - 1, by omega⟩ : Fin n) = ⟨s, h2⟩ := by
      apply Fin.ext
      change n - (n - 1 - s) - 1 = s
      omega
    refine ⟨by omega, by omega, ?_⟩
    rw [e1, e2]
    exact hlt
  · have hsum : s + (n - 1 - s) = n - 1 := by omega
    simpa [hsum, k, m] using hbound

/-! ### Theorem 1B and the stability corollary -/

private lemma fiber_card_comp_perm {n : ℕ} (w : Fin n → ℝ)
    (e : Equiv.Perm (Fin n)) (c : ℝ) :
    (Finset.univ.filter fun j : Fin n => w (e j) = c).card =
      (Finset.univ.filter fun i : Fin n => w i = c).card := by
  apply Finset.card_bij (fun j _ => e j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j1 _ j2 _ h
    exact e.injective h
  · intro i hi
    refine ⟨e.symm i, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa using hi

private lemma maxMult_comp_perm_aux {n : ℕ} (w : Fin n → ℝ)
    (e : Equiv.Perm (Fin n)) :
    maxMult (fun i => w (e i)) ≤ maxMult w := by
  by_cases hn : n = 0
  · subst n
    simp [maxMult]
  · obtain ⟨c, hc⟩ := exists_fiber_card_eq_maxMult (by omega : 1 ≤ n)
      (fun i => w (e i))
    rw [← hc, fiber_card_comp_perm w e c]
    exact fiber_card_le_maxMult w c

private lemma maxMult_comp_perm {n : ℕ} (w : Fin n → ℝ)
    (e : Equiv.Perm (Fin n)) :
    maxMult (fun i => w (e i)) = maxMult w := by
  apply le_antisymm (maxMult_comp_perm_aux w e)
  have h := maxMult_comp_perm_aux (fun i => w (e i)) e.symm
  have hfun : (fun i => (fun j => w (e j)) (e.symm i)) = w := by
    funext i
    simp
  rwa [hfun] at h

end

end PermAnticoncentration
