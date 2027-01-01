module

public import Mathlib

@[expose] public section

open scoped BigOperators
open scoped IntermediateField

namespace PermAnticoncentration

noncomputable section

set_option maxHeartbeats 2000000

/-! ### Schur's theorem on prime divisors of polynomial values -/

private lemma exists_abs_eval_gt (f : Polynomial ℤ) (hdeg : 1 ≤ f.natDegree) (B : ℤ) :
    ∃ k : ℤ, B < |f.eval k| := by
  have htd : Filter.TendstoCofinite (fun k : ℤ => f.eval k) :=
    Polynomial.tendstoCofinite_of_natDegree_ne_zero f (by omega)
  by_contra h
  push Not at h
  let s : Set ℤ := Set.Icc (-B) B
  have hsf : s.Finite := Set.finite_Icc (-B) B
  have hpre : (fun k : ℤ => f.eval k) ⁻¹' s = Set.univ := by
    ext k
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact abs_le.mp (h k)
  have hf : (Set.univ : Set ℤ).Finite := by
    rw [← hpre]
    exact Filter.TendstoCofinite.finite_preimage (fun k : ℤ => f.eval k) hsf
  exact Set.infinite_univ hf

private lemma schur_prime_dvd_eval (f : Polynomial ℤ) (hf : 1 ≤ f.natDegree) (M : ℕ) :
    ∃ p : ℕ, p.Prime ∧ M < p ∧ ∃ m : ℤ, (p : ℤ) ∣ f.eval m := by
  classical
  by_cases h0 : f.eval 0 = 0
  · obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes (M + 1)
    refine ⟨p, hpprime, by omega, 0, ?_⟩
    rw [h0]
    exact dvd_zero _
  · set c : ℤ := f.eval 0 with hc
    have hcne : c ≠ 0 := h0
    let K : ℕ := Nat.factorial M
    have hKposN : 0 < K := Nat.factorial_pos M
    have hKpos : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hKposN
    let a : ℤ := (K : ℤ) * c
    have hane : a ≠ 0 := mul_ne_zero (ne_of_gt hKpos) hcne
    let lin : Polynomial ℤ := Polynomial.C a * Polynomial.X
    have hlin : lin.natDegree = 1 := Polynomial.natDegree_C_mul_X a hane
    let q : Polynomial ℤ := f.comp lin
    have hqdeg : 1 ≤ q.natDegree := by
      rw [show q = f.comp lin from rfl, Polynomial.natDegree_comp, hlin]
      simpa using hf
    obtain ⟨k, hk⟩ := exists_abs_eval_gt q hqdeg |c|
    have hqeval : q.eval k = f.eval (a * k) := by
      simp [q, lin, Polynomial.eval_comp, mul_comm]
    let f' : Polynomial ℤ := f - Polynomial.C c
    have hf'coeff : f'.coeff 0 = 0 := by
      simp [f', hc, Polynomial.coeff_zero_eq_eval_zero]
    obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hf'coeff
    have heval : f.eval (a * k) = c + (a * k) * r.eval (a * k) := by
      have h := congrArg (Polynomial.eval (a * k)) hr
      simp [f', hc, Polynomial.eval_mul] at h
      linarith
    let g : ℤ := 1 + (K : ℤ) * k * r.eval (a * k)
    have hq_eq_cg : q.eval k = c * g := by
      rw [hqeval, heval]
      dsimp [g, a]
      ring
    have hg_abs : 1 < |g| := by
      have hcabs : 0 < |c| := abs_pos.mpr hcne
      have hmul : |c| * |g| > |c| * 1 := by
        rw [← abs_mul, ← hq_eq_cg, mul_one]
        exact hk
      nlinarith
    let n : ℕ := g.natAbs
    have hn_gt : 1 < n := by
      have h : (1 : ℤ) < (n : ℤ) := by
        rw [show (n : ℤ) = |g| by rw [Int.abs_eq_natAbs]]
        exact hg_abs
      exact_mod_cast h
    have hn_ne1 : n ≠ 1 := by omega
    obtain ⟨p, hpprime, hpdvdn⟩ := Nat.exists_prime_and_dvd hn_ne1
    have hpdvdg : (p : ℤ) ∣ g := by
      have h1 : (p : ℤ) ∣ ((g.natAbs : ℕ) : ℤ) := by exact_mod_cast hpdvdn
      exact (Int.dvd_natAbs).mp h1
    have hKdvdgm1 : (K : ℤ) ∣ g - 1 := by
      refine ⟨k * r.eval (a * k), ?_⟩
      dsimp [g]
      ring
    have hpgtM : M < p := by
      by_contra hle
      have hple : p ≤ M := le_of_not_gt hle
      have hp0 : 0 < p := hpprime.pos
      have hpK : p ∣ K := Nat.dvd_factorial hp0 hple
      have hpKint : (p : ℤ) ∣ (K : ℤ) := by exact_mod_cast hpK
      have hpdvdgm1 : (p : ℤ) ∣ g - 1 := dvd_trans hpKint hKdvdgm1
      have hpdvd1 : (p : ℤ) ∣ 1 := by
        have := Int.dvd_sub hpdvdg hpdvdgm1
        convert this using 1
        ring
      have hp1 : p ∣ 1 := Int.ofNat_dvd.mp hpdvd1
      exact hpprime.not_dvd_one hp1
    refine ⟨p, hpprime, hpgtM, a * k, ?_⟩
    rw [← hqeval, hq_eq_cg]
    exact dvd_mul_of_dvd_right hpdvdg c

/-! ### Clearing denominators of multivariate polynomials over `ℚ` -/

private lemma exists_int_scale {σ : Type*} (p : MvPolynomial σ ℚ) :
    ∃ (M : ℕ) (pZ : MvPolynomial σ ℤ), 0 < M ∧
      pZ.map (Int.castRingHom ℚ) = (M : ℚ) • p := by
  classical
  let M : ℕ := ∏ m ∈ p.support, (p.coeff m).den
  have hMpos : 0 < M := by
    apply Finset.prod_pos
    intro m hm
    exact (p.coeff m).den_pos
  let cZ : (σ →₀ ℕ) → ℤ := fun m =>
    (Nat.div M (p.coeff m).den : ℤ) * (p.coeff m).num
  let pZ : MvPolynomial σ ℤ := ∑ m ∈ p.support, MvPolynomial.monomial m (cZ m)
  have hcZ_coeff : ∀ m (hm : m ∈ p.support),
      ((cZ m : ℤ) : ℚ) = (M : ℚ) * p.coeff m := by
    intro m hm
    set q : ℚ := p.coeff m with hq
    have hdiv : q.den ∣ M := by
      dsimp [M, q]
      exact Finset.dvd_prod_of_mem (fun m => (p.coeff m).den) hm
    have hMd : ((Nat.div M q.den * q.den : ℕ) : ℚ) = (M : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdiv)
    have hMdiv : (M : ℚ) = ((Nat.div M q.den : ℕ) : ℚ) * (q.den : ℚ) := by
      rw [← Nat.cast_mul]
      exact hMd.symm
    have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have hcast : ((cZ m : ℤ) : ℚ) = ((Nat.div M q.den : ℕ) : ℚ) * (q.num : ℚ) := by
      dsimp [cZ]
      rw [show p.coeff m = q from hq.symm]
      rw [Int.cast_mul, Int.cast_natCast]
    rw [hcast]
    calc
      ((Nat.div M q.den : ℕ) : ℚ) * (q.num : ℚ)
          = (M : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
            rw [hMdiv]
            field_simp [hden]
      _ = (M : ℚ) * q := by
            rw [Rat.num_div_den q]
  refine ⟨M, pZ, hMpos, ?_⟩
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul]
  have hcoeffZ : pZ.coeff m =
      ∑ m' ∈ p.support, if m = m' then cZ m' else 0 := by
    dsimp [pZ]
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro m' hm'
    rw [MvPolynomial.coeff_monomial]
  rw [hcoeffZ]
  change ((∑ m' ∈ p.support, if m = m' then cZ m' else 0 : ℤ) : ℚ) =
    (M : ℚ) * p.coeff m
  have hsum_cast : ((∑ m' ∈ p.support, if m = m' then cZ m' else 0 : ℤ) : ℚ) =
      ∑ m' ∈ p.support, if m = m' then ((cZ m' : ℤ) : ℚ) else 0 := by
    push_cast
    apply Finset.sum_congr rfl
    intro m' hm'
    by_cases h : m = m'
    · subst h; simp
    · simp [h]
  rw [hsum_cast]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp [hcZ_coeff m hm]
    · intro m' hm' hne
      simp [Ne.symm hne]
    · intro hnot
      exact (hnot hm).elim
  · have hsum : (∑ m' ∈ p.support, if m = m' then ((cZ m' : ℤ) : ℚ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro m' hm'
      have hne : m ≠ m' := fun h => hm (h ▸ hm')
      simp [hne]
    rw [hsum]
    have hcoeff0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    simp [hcoeff0]

/-! ### Nonzero integer evaluations of nonzero multivariate polynomials -/

private lemma eval_poly_eval_finSucc (d : ℕ) (t : Fin d → ℤ) (x : ℤ)
    (Q : Polynomial (MvPolynomial (Fin d) ℤ)) :
    MvPolynomial.eval t (Polynomial.eval (MvPolynomial.C x) Q) =
      Polynomial.eval x (Q.map (MvPolynomial.eval t)) := by
  have h := Polynomial.hom_eval₂ (p := Q) (R := MvPolynomial (Fin d) ℤ)
    (f := RingHom.id (MvPolynomial (Fin d) ℤ)) (g := MvPolynomial.eval t) (x := MvPolynomial.C x)
  simpa [Polynomial.eval₂_eq_eval_map] using h

private lemma exists_eval_ne_zero_finset {d : ℕ}
    (F : Finset (MvPolynomial (Fin d) ℤ))
    (hF : ∀ P ∈ F, P ≠ 0) :
    ∃ t : Fin d → ℤ, ∀ P ∈ F, MvPolynomial.eval t P ≠ 0 := by
  classical
  induction d with
  | zero =>
      refine ⟨Fin.elim0, ?_⟩
      have heq : (MvPolynomial.eval (Fin.elim0 : Fin 0 → ℤ) : MvPolynomial (Fin 0) ℤ →+* ℤ) =
          (MvPolynomial.isEmptyRingEquiv ℤ (Fin 0) : MvPolynomial (Fin 0) ℤ →+* ℤ) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro i; exact Fin.elim0 i
      intro P hP hzero
      have hpzero : ((MvPolynomial.isEmptyRingEquiv ℤ (Fin 0) :
          MvPolynomial (Fin 0) ℤ →+* ℤ)) P = 0 := by
        have hval : (MvPolynomial.eval (Fin.elim0 : Fin 0 → ℤ)) P =
            ((MvPolynomial.isEmptyRingEquiv ℤ (Fin 0) :
              MvPolynomial (Fin 0) ℤ →+* ℤ)) P :=
          congrArg (fun f : MvPolynomial (Fin 0) ℤ →+* ℤ => f P) heq
        rw [← hval]
        exact hzero
      exact hF P hP ((MvPolynomial.isEmptyRingEquiv ℤ (Fin 0)).injective (by simpa using hpzero))
  | succ d ih =>
      let Q : Finset (MvPolynomial (Fin d) ℤ) :=
        F.biUnion fun P => ((MvPolynomial.finSuccEquiv ℤ d P).support.image
          (MvPolynomial.finSuccEquiv ℤ d P).coeff)
      let C : Finset (MvPolynomial (Fin d) ℤ) := Q.filter fun c => c ≠ 0
      have hC : ∀ c ∈ C, c ≠ 0 := fun c hc => (Finset.mem_filter.mp hc).2
      obtain ⟨t, ht⟩ := ih C hC
      have hQne : ∀ P ∈ F, (MvPolynomial.finSuccEquiv ℤ d P).map (MvPolynomial.eval t) ≠ 0 := by
        intro P hP
        have hPne : P ≠ 0 := hF P hP
        have hQpne : MvPolynomial.finSuccEquiv ℤ d P ≠ 0 :=
          (MvPolynomial.finSuccEquiv ℤ d).injective.ne hPne
        intro hzero
        have hsupp : (MvPolynomial.finSuccEquiv ℤ d P).support.Nonempty := by
          exact Finset.nonempty_iff_ne_empty.mpr (by
            intro hempty
            apply hQpne
            exact Polynomial.support_eq_empty.mp hempty)
        obtain ⟨n, hn⟩ := hsupp
        have hcoeff_ne : (MvPolynomial.finSuccEquiv ℤ d P).coeff n ≠ 0 :=
          Polynomial.mem_support_iff.mp hn
        have hc_mem_Q : (MvPolynomial.finSuccEquiv ℤ d P).coeff n ∈ Q := by
          apply Finset.mem_biUnion.mpr
          refine ⟨P, hP, ?_⟩
          exact Finset.mem_image.mpr ⟨n, hn, rfl⟩
        have hc_mem_C : (MvPolynomial.finSuccEquiv ℤ d P).coeff n ∈ C :=
          Finset.mem_filter.mpr ⟨hc_mem_Q, hcoeff_ne⟩
        have hc_eval_ne := ht _ hc_mem_C
        have hzero_coeff := congrArg (fun q : Polynomial ℤ => q.coeff n) hzero
        have hcoeff_map : ((MvPolynomial.finSuccEquiv ℤ d P).map (MvPolynomial.eval t)).coeff n =
            MvPolynomial.eval t ((MvPolynomial.finSuccEquiv ℤ d P).coeff n) := by
          rw [Polynomial.coeff_map]
        rw [Polynomial.coeff_zero, hcoeff_map] at hzero_coeff
        exact hc_eval_ne hzero_coeff
      let bad : Finset ℤ := F.attach.biUnion fun P =>
        ((Polynomial.finite_setOf_isRoot (hQne P.1 P.2)).toFinset)
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset bad
      refine ⟨Fin.cons x t, ?_⟩
      intro P hP hzero
      have hnotroot : ¬ ((MvPolynomial.finSuccEquiv ℤ d P).map (MvPolynomial.eval t)).IsRoot x := by
        intro hroot
        apply hx
        apply Finset.mem_biUnion.mpr
        refine ⟨⟨P, hP⟩, Finset.mem_attach F ⟨P, hP⟩, ?_⟩
        exact (Set.Finite.mem_toFinset (Polynomial.finite_setOf_isRoot (hQne P hP))).mpr hroot
      have hrel : MvPolynomial.eval (Fin.cons x t) P =
          Polynomial.eval x ((MvPolynomial.finSuccEquiv ℤ d P).map (MvPolynomial.eval t)) := by
        have h := MvPolynomial.eval_polynomial_eval_finSuccEquiv (R := ℤ) (n := d)
          (x := t) (f := P) (q := MvPolynomial.C x)
        have htx : MvPolynomial.eval t (MvPolynomial.C x) = x := by simp
        have hfun : (fun i : Fin (d+1) =>
            Fin.cases (MvPolynomial.eval t (MvPolynomial.C x)) t i) = Fin.cons x t := by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        rw [hfun] at h
        rw [eval_poly_eval_finSucc] at h
        exact h.symm
      rw [hrel] at hzero
      exact hnotroot hzero

/-! ### Algebraic transfer to the field generated by `τ` -/

private lemma isAlgebraic_intermediateField_adjoin {F : Type*} [Field F] {E : Type*} [Field E] [Algebra F E]
    {ι : Type*} {τ : ι → E}
    (h : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range τ)) E) (x : E) :
    IsAlgebraic (IntermediateField.adjoin F (Set.range τ)) x := by
  classical
  let R0 : Subalgebra F E := Algebra.adjoin F (Set.range τ)
  let F0 : IntermediateField F E := IntermediateField.adjoin F (Set.range τ)
  have hx : IsAlgebraic R0 x := h.isAlgebraic x
  obtain ⟨p, hpne, hp⟩ := hx
  have hle : R0 ≤ F0.toSubalgebra := IntermediateField.algebra_adjoin_le_adjoin F (Set.range τ)
  let inc : R0 →+* F0 := {
    toFun := fun y => ⟨y.1, hle y.2⟩
    map_one' := by ext; rfl
    map_mul' := by intro y z; ext; rfl
    map_zero' := by ext; rfl
    map_add' := by intro y z; ext; rfl
  }
  have hinc : Function.Injective inc := by
    intro y z hyz
    apply Subtype.ext
    exact congrArg (fun q : F0 => (q : E)) hyz
  refine ⟨p.map inc, ?_, ?_⟩
  · exact (Polynomial.map_eq_zero_iff hinc).not.mpr hpne
  · have hdef : Polynomial.aeval x (p.map inc) =
        Polynomial.eval₂ (algebraMap F0 E) x (p.map inc) := by rw [Polynomial.aeval_def]
    rw [hdef, Polynomial.eval₂_map]
    have hcomp : (algebraMap F0 E).comp inc = algebraMap R0 E := by
      ext y; rfl
    rw [hcomp, ← Polynomial.aeval_def]
    exact hp

/-! ### Transcendence basis data -/

private lemma adjoin_image_subtype_eq_top (S : Finset ℝ) :
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (S : Set ℝ)
    let sK : Set K := {x : K | (x : ℝ) ∈ S}
    IntermediateField.adjoin ℚ sK = ⊤ := by
  classical
  intro K sK
  rw [eq_top_iff]
  intro x hx
  have hxK : (x : ℝ) ∈ IntermediateField.adjoin ℚ (S : Set ℝ) := x.2
  let F : IntermediateField ℚ K := IntermediateField.adjoin ℚ sK
  let p : ∀ y ∈ IntermediateField.adjoin ℚ (S : Set ℝ), Prop :=
    fun y hy => (⟨y, hy⟩ : K) ∈ F
  have hp := IntermediateField.adjoin_induction (F := ℚ) (s := (S : Set ℝ)) (motive := p)
    (fun y hy => by
      have hyK : y ∈ K := IntermediateField.subset_adjoin ℚ (S : Set ℝ) hy
      exact IntermediateField.subset_adjoin ℚ sK (show (⟨y, hyK⟩ : K) ∈ sK from hy))
    (fun q => by
      have hq : algebraMap ℚ K q ∈ F := IntermediateField.algebraMap_mem F q
      have heq : (algebraMap ℚ K q : K) = (⟨algebraMap ℚ ℝ q, IntermediateField.algebraMap_mem K q⟩ : K) := Subtype.ext rfl
      simpa [p] using heq.symm ▸ hq)
    (fun y z hy hz ihy ihz => by simp [p] at ihy ihz ⊢; exact add_mem ihy ihz)
    (fun y hy ihy => by simp [p] at ihy ⊢; exact inv_mem ihy)
    (fun y z hy hz ihy ihz => by simp [p] at ihy ihz ⊢; exact mul_mem ihy ihz)
    hxK
  exact hp

private lemma exists_transcendence_data (S : Finset ℝ) :
    ∃ (d : ℕ) (τ : Fin d → IntermediateField.adjoin ℚ (S : Set ℝ)),
      Function.Injective τ ∧
      (∀ i, (τ i : ℝ) ∈ S) ∧
      AlgebraicIndependent ℚ τ ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range τ))
        (IntermediateField.adjoin ℚ (S : Set ℝ)) := by
  classical
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (S : Set ℝ)
  let sK : Set K := {x : K | (x : ℝ) ∈ S}
  have htop : IntermediateField.adjoin ℚ sK = ⊤ := adjoin_image_subtype_eq_top S
  have hR0_alg : Algebra.IsAlgebraic (Algebra.adjoin ℚ sK) K := by
    constructor
    intro x
    have hx : x ∈ IntermediateField.adjoin ℚ sK := by rw [htop]; trivial
    obtain ⟨r, hr, sa, hsa, rfl⟩ := (IntermediateField.mem_adjoin_iff_div (F := ℚ) (E := K) (S := sK)).mp hx
    by_cases hs0 : sa = 0
    · subst sa
      have hx0 : r / (0 : K) = 0 := by simp
      rw [hx0]
      exact isAlgebraic_zero (R := Algebra.adjoin ℚ sK) (A := K)
    · let R0 := Algebra.adjoin ℚ sK
      let sR : R0 := ⟨sa, hsa⟩
      let rR : R0 := ⟨r, hr⟩
      have hsR0 : sR ≠ 0 := fun h => hs0 (congrArg Subtype.val h)
      refine ⟨Polynomial.X * Polynomial.C sR - Polynomial.C rR, ?_, ?_⟩
      · intro hzero
        have hcoeff : (Polynomial.X * Polynomial.C sR - Polynomial.C rR).coeff 1 = sR := by simp
        rw [hzero, Polynomial.coeff_zero] at hcoeff
        exact hsR0 hcoeff.symm
      · change Polynomial.aeval (R := R0) (A := K) (r / sa) (Polynomial.X * Polynomial.C sR - Polynomial.C rR) = 0
        simp [Polynomial.aeval_def, sR, rR]
        field_simp [hs0]
        ring
  obtain ⟨t, hts, htb⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (A := K) sK
  have hSfin : sK.Finite := by
    exact Set.Finite.preimage (fun x hx y hy h => Subtype.ext h) S.finite_toSet
  have hfin : t.Finite := hSfin.subset hts
  letI : Fintype t := hfin.fintype
  let d := Fintype.card t
  let e : Fin d ≃ t := (Fintype.equivFin t).symm
  let τ : Fin d → K := fun i => (e i).1
  have hτ_inj : Function.Injective τ := fun i j hij => e.injective (Subtype.ext hij)
  have hτ_mem : ∀ i, (τ i : ℝ) ∈ S := fun i => hts (e i).2
  have hAI : AlgebraicIndependent ℚ τ := by
    have h := htb.1.comp e (fun i j hij => e.injective hij)
    simpa [τ, Function.comp_def] using h
  have hAlgK : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range τ)) K := by
    have htbAlg := htb.isAlgebraic
    have hrange : Set.range (Subtype.val : t → K) = Set.range τ := by
      ext x; constructor
      · rintro ⟨y, rfl⟩; exact ⟨e.symm y, by simp [τ]⟩
      · rintro ⟨i, rfl⟩; exact ⟨e i, rfl⟩
    rw [hrange] at htbAlg
    constructor
    intro x
    exact isAlgebraic_intermediateField_adjoin htbAlg x
  exact ⟨d, τ, hτ_inj, hτ_mem, hAI, hAlgK⟩

/-! ### Integer polynomial representatives of elements of `ℚ(τ)` -/

private lemma exists_frac_mvpoly {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (τ : Fin d → K) (x : IntermediateField.adjoin ℚ (Set.range τ)) :
    ∃ A B : MvPolynomial (Fin d) ℤ, B ≠ 0 ∧
      (x : K) = (MvPolynomial.aeval τ (A.map (Int.castRingHom ℚ)) : K) /
             (MvPolynomial.aeval τ (B.map (Int.castRingHom ℚ)) : K) := by
  classical
  let F0 : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range τ)
  haveI hKchar : CharZero K :=
    charZero_of_injective_algebraMap (RingHom.injective (algebraMap ℚ K))
  have hx : (x : K) ∈ F0 := x.2
  obtain ⟨r, hr, s, hs, hxs⟩ :=
    (IntermediateField.mem_adjoin_iff_div (F := ℚ) (E := K) (S := Set.range τ)).mp hx
  by_cases hs0 : s = 0
  · subst s
    have hx0 : (x : K) = 0 := by rw [hxs]; simp
    refine ⟨0, 1, by simp, ?_⟩
    simp [hx0]
  · obtain ⟨R, hR⟩ : ∃ R : MvPolynomial (Fin d) ℚ, MvPolynomial.aeval τ R = r := by
      have hr' : r ∈ (MvPolynomial.aeval (R := ℚ) τ).range := by
        simpa [Algebra.adjoin_range_eq_range_aeval] using hr
      obtain ⟨R, hR⟩ := hr'
      exact ⟨R, hR⟩
    obtain ⟨S, hS⟩ : ∃ S : MvPolynomial (Fin d) ℚ, MvPolynomial.aeval τ S = s := by
      have hs' : s ∈ (MvPolynomial.aeval (R := ℚ) τ).range := by
        simpa [Algebra.adjoin_range_eq_range_aeval] using hs
      obtain ⟨S, hS⟩ := hs'
      exact ⟨S, hS⟩
    obtain ⟨MR, RZ, hMRpos, hRZ⟩ := exists_int_scale R
    obtain ⟨MS, SZ, hMSpos, hSZ⟩ := exists_int_scale S
    let A : MvPolynomial (Fin d) ℤ := MvPolynomial.C (MS : ℤ) * RZ
    let B : MvPolynomial (Fin d) ℤ := MvPolynomial.C (MR : ℤ) * SZ
    have hRZ_eval : MvPolynomial.aeval τ (RZ.map (Int.castRingHom ℚ)) = (MR : ℚ) * r := by
      rw [hRZ]
      have hlin : MvPolynomial.aeval (R := ℚ) τ ((MR : ℚ) • R) = (MR : ℚ) • MvPolynomial.aeval (R := ℚ) τ R :=
        map_smul (MvPolynomial.aeval (R := ℚ) τ) (MR : ℚ) R
      rw [hlin, hR, Algebra.smul_def]
      simp
    have hSZ_eval : MvPolynomial.aeval τ (SZ.map (Int.castRingHom ℚ)) = (MS : ℚ) * s := by
      rw [hSZ]
      have hlin : MvPolynomial.aeval (R := ℚ) τ ((MS : ℚ) • S) = (MS : ℚ) • MvPolynomial.aeval (R := ℚ) τ S :=
        map_smul (MvPolynomial.aeval (R := ℚ) τ) (MS : ℚ) S
      rw [hlin, hS, Algebra.smul_def]
      simp
    have hA_eval : MvPolynomial.aeval τ (A.map (Int.castRingHom ℚ)) =
        (MS : ℚ) * ((MR : ℚ) * r) := by
      simp [A, map_mul, hRZ_eval]
    have hB_eval : MvPolynomial.aeval τ (B.map (Int.castRingHom ℚ)) =
        (MR : ℚ) * ((MS : ℚ) * s) := by
      simp [B, map_mul, hSZ_eval]
    have hBne : B ≠ 0 := by
      intro hB0
      have : MvPolynomial.aeval τ (B.map (Int.castRingHom ℚ)) = 0 := by simp [hB0]
      rw [hB_eval] at this
      have hMRK : ((MR : ℚ) : K) ≠ 0 := by exact_mod_cast hMRpos.ne'
      have hMSK : ((MS : ℚ) : K) ≠ 0 := by exact_mod_cast hMSpos.ne'
      have h1 : ((MS : ℚ) : K) * s = 0 := (mul_eq_zero.mp this).resolve_left hMRK
      exact hs0 ((mul_eq_zero.mp h1).resolve_left hMSK)
    refine ⟨A, B, hBne, ?_⟩
    rw [hA_eval, hB_eval, hxs]
    have hMRK : ((MR : ℚ) : K) ≠ 0 := by exact_mod_cast hMRpos.ne'
    have hMSK : ((MS : ℚ) : K) ≠ 0 := by exact_mod_cast hMSpos.ne'
    field_simp [hMRK, hMSK, hs0]

/-! ### The evaluation map from integer polynomials in `τ` -/

def evalT {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K] (τ : Fin d → K) :
    MvPolynomial (Fin d) ℤ →+* K :=
  (MvPolynomial.aeval (R := ℚ) τ).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ))

private lemma evalT_apply {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (τ : Fin d → K) (A : MvPolynomial (Fin d) ℤ) :
    evalT τ A = MvPolynomial.aeval (R := ℚ) τ (A.map (Int.castRingHom ℚ)) := rfl

private lemma evalT_injective {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (τ : Fin d → K) (hAI : AlgebraicIndependent ℚ τ) : Function.Injective (evalT τ) := by
  intro A B hAB
  have h0 : MvPolynomial.aeval (R := ℚ) τ ((A - B).map (Int.castRingHom ℚ)) = 0 := by
    simp [evalT] at hAB
    simpa [map_sub] using sub_eq_zero.mpr hAB
  have hinj := (algebraicIndependent_iff_injective_aeval.mp hAI)
  have hmap0 : (A - B).map (Int.castRingHom ℚ) = 0 := hinj (by simpa using h0)
  have hInt : Function.Injective (Int.castRingHom ℚ) := by
    intro a b h
    have h' : (a : ℚ) = (b : ℚ) := h
    exact_mod_cast h'
  have hAB0 : A - B = 0 :=
    (MvPolynomial.map_injective (Int.castRingHom ℚ) hInt) (by simpa using hmap0)
  exact sub_eq_zero.mp hAB0

lemma evalT_mem_adjoin {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (τ : Fin d → K) (A : MvPolynomial (Fin d) ℤ) :
    evalT τ A ∈ IntermediateField.adjoin ℚ (Set.range τ) := by
  have hmem : evalT τ A ∈ Algebra.adjoin ℚ (Set.range τ) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨A.map (Int.castRingHom ℚ), rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range τ) hmem

def evalTF0 {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (τ : Fin d → K) : MvPolynomial (Fin d) ℤ →+* IntermediateField.adjoin ℚ (Set.range τ) where
  toFun A := ⟨evalT τ A, evalT_mem_adjoin τ A⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' A B := Subtype.ext (map_mul _ A B)
  map_zero' := Subtype.ext (map_zero _)
  map_add' A B := Subtype.ext (map_add _ A B)

private lemma evalTF0_apply {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (τ : Fin d → K) (A : MvPolynomial (Fin d) ℤ) :
    (evalTF0 τ A : K) = evalT τ A := rfl

private lemma evalTF0_injective {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (τ : Fin d → K) (hAI : AlgebraicIndependent ℚ τ) : Function.Injective (evalTF0 τ) := by
  intro A B hAB
  apply evalT_injective τ hAI
  exact congrArg (fun x : IntermediateField.adjoin ℚ (Set.range τ) => (x : K)) hAB

private lemma clear_poly_coeff_generic {A : Type*} [CommRing A] [IsDomain A]
    {F : Type*} [Field F] (f : A →+* F) (hf_inj : Function.Injective f)
    (hfrac : ∀ c : F, ∃ a b : A, b ≠ 0 ∧ c = f a / f b) :
    ∀ p : Polynomial F, ∃ (D : A) (P : Polynomial A),
      D ≠ 0 ∧ P.map f = Polynomial.C (f D) * p := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨D1, P1, hD1, hP1⟩ := hp
      obtain ⟨D2, P2, hD2, hP2⟩ := hq
      refine ⟨D1 * D2, P1 * Polynomial.C D2 + P2 * Polynomial.C D1,
        mul_ne_zero hD1 hD2, ?_⟩
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hP1, hP2]
      simp only [Polynomial.map_C, map_mul]
      ring
  | monomial n a =>
      obtain ⟨A0, B0, hB0, hAB0⟩ := hfrac a
      refine ⟨B0, Polynomial.C A0 * Polynomial.X ^ n, hB0, ?_⟩
      have hfB : f B0 ≠ 0 := fun h => hB0 (hf_inj (by simpa using h))
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, hAB0]
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      rw [show Polynomial.C (f B0) * (Polynomial.C (f A0 / f B0) * Polynomial.X ^ n)
          = Polynomial.C (f B0) * Polynomial.C (f A0 / f B0) * Polynomial.X ^ n by ring]
      rw [← Polynomial.C_mul]
      have hcancel : f B0 * (f A0 / f B0) = f A0 := by field_simp [hfB]
      rw [hcancel]

private lemma isIntegral_aeval_of_isIntegral {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {β : K} (hβ : IsIntegral R β) (P : Polynomial R) :
    IsIntegral R (Polynomial.aeval β P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa [map_add] using hp.add hq
  | monomial n a =>
      rw [Polynomial.aeval_monomial]
      exact (isIntegral_algebraMap).mul (hβ.pow n)

private def monDeg {ι : Type*} (s : ι →₀ ℕ) : ℕ :=
  s.sum (fun _ e => e)

private lemma monDeg_eq_sum {ι : Type*} [Fintype ι] (s : ι →₀ ℕ) :
    monDeg s = ∑ i, s i := by
  dsimp [monDeg]
  rw [Finsupp.sum_fintype]
  intro i
  rfl

private noncomputable def RGpoly {A0 : Type*} [CommRing A0]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Dtot : A0) (Afun : ι → Polynomial A0) (G : MvPolynomial ι ℤ) : Polynomial A0 :=
  ∑ s ∈ G.support,
    Polynomial.C (((G.coeff s : ℤ) : A0) *
        Dtot ^ (G.totalDegree - monDeg s)) *
      ∏ i : ι, (Afun i) ^ (s i)

private lemma eval_RGpoly {A0 R : Type*} [CommRing A0] [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Dtot : A0) (Afun : ι → Polynomial A0) (G : MvPolynomial ι ℤ)
    (coeffEval : A0 →+* R) (x : R) (y : ι → R)
    (hC : ∀ z : ℤ, coeffEval (z : A0) = (z : R))
    (hA : ∀ i, Polynomial.eval₂ coeffEval x (Afun i) = coeffEval Dtot * y i) :
    Polynomial.eval₂ coeffEval x (RGpoly Dtot Afun G) =
      coeffEval Dtot ^ G.totalDegree * MvPolynomial.eval₂ (Int.castRingHom R) y G := by
  classical
  let e := Polynomial.eval₂RingHom coeffEval x
  have heC : ∀ a : A0, e (Polynomial.C a) = coeffEval a := fun a => by
    change Polynomial.eval₂ coeffEval x (Polynomial.C a) = coeffEval a
    rw [Polynomial.eval₂_C]
  have h1 : e (RGpoly Dtot Afun G) =
      ∑ s ∈ G.support,
        coeffEval (((G.coeff s : ℤ) : A0) *
            Dtot ^ (G.totalDegree - monDeg s)) *
          ∏ i : ι, (e (Afun i)) ^ (s i) := by
    dsimp [RGpoly]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [map_mul, heC]
    congr 1
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rw [map_pow]
  change e (RGpoly Dtot Afun G) =
    coeffEval Dtot ^ G.totalDegree * MvPolynomial.eval₂ (Int.castRingHom R) y G
  rw [h1]
  have hAe : ∀ i, e (Afun i) = coeffEval Dtot * y i := fun i => by
    change Polynomial.eval₂ coeffEval x (Afun i) = coeffEval Dtot * y i
    exact hA i
  simp_rw [hAe]
  have hprod_factor : ∀ s : ι →₀ ℕ,
      (∏ i : ι, (coeffEval Dtot * y i) ^ (s i)) =
        coeffEval Dtot ^ monDeg s * ∏ i : ι, y i ^ (s i) := by
    intro s
    rw [show (∏ i : ι, (coeffEval Dtot * y i) ^ (s i)) =
        ∏ i : ι, ((coeffEval Dtot) ^ (s i) * y i ^ (s i)) by
      apply Finset.prod_congr rfl
      intro i hi
      rw [mul_pow]]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_pow_eq_pow_sum, monDeg_eq_sum]
  have hterm : ∀ s ∈ G.support,
      coeffEval (((G.coeff s : ℤ) : A0) *
          Dtot ^ (G.totalDegree - monDeg s)) *
          ∏ i : ι, (coeffEval Dtot * y i) ^ (s i) =
        coeffEval Dtot ^ G.totalDegree *
          (((G.coeff s : ℤ) : R) * ∏ i : ι, y i ^ (s i)) := by
    intro s hs
    have hdle : monDeg s ≤ G.totalDegree := by
      simpa [monDeg] using MvPolynomial.le_totalDegree hs
    have hpow : coeffEval Dtot ^ (G.totalDegree - monDeg s) *
        coeffEval Dtot ^ monDeg s = coeffEval Dtot ^ G.totalDegree := by
      rw [← pow_add, Nat.sub_add_cancel hdle]
    rw [hprod_factor s]
    rw [map_mul, map_pow, hC]
    calc
      ((G.coeff s : ℤ) : R) *
          coeffEval Dtot ^ (G.totalDegree - monDeg s) *
          (coeffEval Dtot ^ monDeg s * ∏ i : ι, y i ^ (s i))
          = ((G.coeff s : ℤ) : R) *
              (coeffEval Dtot ^ (G.totalDegree - monDeg s) *
                coeffEval Dtot ^ monDeg s) *
              (∏ i : ι, y i ^ (s i)) := by ring
      _ = ((G.coeff s : ℤ) : R) * coeffEval Dtot ^ G.totalDegree *
              (∏ i : ι, y i ^ (s i)) := by rw [hpow]
      _ = coeffEval Dtot ^ G.totalDegree *
              (((G.coeff s : ℤ) : R) * ∏ i : ι, y i ^ (s i)) := by ring
  calc
    (∑ s ∈ G.support,
        coeffEval (((G.coeff s : ℤ) : A0) *
            Dtot ^ (G.totalDegree - monDeg s)) *
          ∏ i : ι, (coeffEval Dtot * y i) ^ (s i))
        = ∑ s ∈ G.support,
            coeffEval Dtot ^ G.totalDegree *
              (((G.coeff s : ℤ) : R) * ∏ i : ι, y i ^ (s i)) :=
          Finset.sum_congr rfl hterm
    _ = coeffEval Dtot ^ G.totalDegree *
          ∑ s ∈ G.support,
            (((G.coeff s : ℤ) : R) * ∏ i : ι, y i ^ (s i)) := by
          rw [Finset.mul_sum]
    _ = coeffEval Dtot ^ G.totalDegree *
          MvPolynomial.eval₂ (Int.castRingHom R) y G := by
          congr 1
          rw [MvPolynomial.eval₂_eq]
          apply Finset.sum_congr rfl
          intro s hs
          congr 1
          symm
          apply Finset.prod_subset (Finset.subset_univ s.support)
          intro i hiUniv hiNotSupp
          have hzero : s i = 0 := by
            by_contra h
            exact hiNotSupp (Finsupp.mem_support_iff.mpr h)
          simp [hzero]

private lemma evalTF0_fraction {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (τ : Fin d → K) :
    ∀ c : IntermediateField.adjoin ℚ (Set.range τ),
      ∃ a b : MvPolynomial (Fin d) ℤ, b ≠ 0 ∧
        c = evalTF0 τ a / evalTF0 τ b := by
  intro c
  obtain ⟨A, B, hBne, hc⟩ := exists_frac_mvpoly τ c
  refine ⟨A, B, hBne, ?_⟩
  apply Subtype.ext
  change (c : K) = (evalTF0 τ A : K) / (evalTF0 τ B : K)
  rw [evalTF0_apply, evalTF0_apply]
  exact hc

private lemma clear_poly_coeff {d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (τ : Fin d → K) (hAI : AlgebraicIndependent ℚ τ) (p : Polynomial (IntermediateField.adjoin ℚ (Set.range τ))) :
    ∃ (D : MvPolynomial (Fin d) ℤ) (P : Polynomial (MvPolynomial (Fin d) ℤ)),
      D ≠ 0 ∧ P.map (evalTF0 τ) =
        Polynomial.C (evalTF0 τ D) * p :=
  clear_poly_coeff_generic (evalTF0 τ) (evalTF0_injective τ hAI) (evalTF0_fraction τ) p

theorem exists_splitting_prime_ringHom (S Δ : Finset ℝ)
    (hΔ_sub : ∀ δ ∈ Δ, δ ∈ Subring.closure (S : Set ℝ))
    (hΔ_ne : ∀ δ ∈ Δ, δ ≠ 0) (P₀ : ℕ) :
    ∃ (p : ℕ), p.Prime ∧ P₀ ≤ p ∧ p ≠ 2 ∧
      ∃ φ : Subring.closure (S : Set ℝ) →+* ZMod p,
        ∀ δ (hδ : δ ∈ Δ), φ ⟨δ, hΔ_sub δ hδ⟩ ≠ 0 := by
  classical
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (S : Set ℝ)
  obtain ⟨d, τ, hτ_inj, hτ_mem, hAI, hAlgF0⟩ := exists_transcendence_data S
  let F0 : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range τ)
  let A0 := MvPolynomial (Fin d) ℤ
  let evalK : A0 →+* K := evalT τ
  let evalF : A0 →+* F0 := evalTF0 τ
  have hEvalInj : Function.Injective evalK := evalT_injective τ hAI
  have hEvalFInj : Function.Injective evalF := evalTF0_injective τ hAI
  letI : Algebra A0 K := evalK.toAlgebra
  letI : Algebra A0 F0 := evalF.toAlgebra
  have hAlgebraK : algebraMap A0 K = evalK := RingHom.algebraMap_toAlgebra evalK
  have hAlgebraF : algebraMap A0 F0 = evalF := RingHom.algebraMap_toAlgebra evalF
  haveI hTower : IsScalarTower A0 F0 K := by
    apply IsScalarTower.of_algebraMap_eq
    intro A
    change evalK A = (evalF A : K)
    rfl
  have hFrac : IsFractionRing A0 F0 := by
    haveI hfaith : FaithfulSMul A0 F0 := by
      rw [faithfulSMul_iff_algebraMap_injective]
      rw [hAlgebraF]
      exact hEvalFInj
    apply IsFractionRing.of_field A0 F0
    intro z
    obtain ⟨A, B, hBne, hz⟩ := exists_frac_mvpoly τ z
    refine ⟨A, B, ?_⟩
    apply Subtype.ext
    change (z : K) = ((algebraMap A0 F0 A : F0) / (algebraMap A0 F0 B : F0) : K)
    rw [hAlgebraF]
    change (z : K) = (evalF A : K) / (evalF B : K)
    change (z : K) = evalK A / evalK B
    exact hz
  let sK : Set K := {x : K | (x : ℝ) ∈ S}
  have hSfin : sK.Finite := by
    exact Set.Finite.preimage (fun x hx y hy h => Subtype.ext h) S.finite_toSet
  have htopQ : IntermediateField.adjoin ℚ sK = ⊤ := adjoin_image_subtype_eq_top S
  have htopF0 : IntermediateField.adjoin F0 sK = ⊤ := by
    let G : IntermediateField ℚ K := (IntermediateField.adjoin F0 sK).restrictScalars ℚ
    have hle : IntermediateField.adjoin ℚ sK ≤ G := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      exact IntermediateField.subset_adjoin F0 sK hx
    have hG : G = ⊤ := top_le_iff.mp (htopQ ▸ hle)
    rw [eq_top_iff]
    intro x hx
    have hxG : x ∈ G := by rw [hG]; trivial
    exact hxG
  haveI : Finite sK := hSfin.to_subtype
  have hInt : ∀ x ∈ sK, IsIntegral F0 x := fun x hx =>
    isAlgebraic_iff_isIntegral.mp (hAlgF0.isAlgebraic x)
  have hfd_adjoin : FiniteDimensional F0 (IntermediateField.adjoin F0 sK) :=
    IntermediateField.finiteDimensional_adjoin (K := F0) (L := K) (S := sK) hInt
  let eTop : (IntermediateField.adjoin F0 sK) ≃ₐ[F0] K :=
    (IntermediateField.equivOfEq htopF0).trans IntermediateField.topEquiv
  have hfd : FiniteDimensional F0 K := eTop.toLinearEquiv.finiteDimensional
  haveI hIntAll : Algebra.IsIntegral F0 K := Algebra.IsIntegral.of_finite F0 K
  haveI hCharF0 : CharZero F0 :=
    charZero_of_injective_algebraMap (RingHom.injective (algebraMap ℚ F0))
  haveI hSep : Algebra.IsSeparable F0 K := Algebra.IsSeparable.of_integral F0 K
  obtain ⟨α0, hα0⟩ := Field.exists_primitive_element F0 K
  let α : K := if α0 = 0 then 1 else α0
  have hαne : α ≠ 0 := by
    by_cases h0 : α0 = 0
    · simp [α, h0]
    · simp [α, h0]
  have hαprim : F0⟮α⟯ = ⊤ := by
    by_cases h0 : α0 = 0
    · have hbot1 : F0⟮(1 : K)⟯ = ⊥ := by
        apply IntermediateField.adjoin_simple_eq_bot_iff.mpr
        exact IntermediateField.mem_bot.mpr ⟨1, by simp⟩
      have hbot0 : F0⟮(0 : K)⟯ = ⊥ := by
        apply IntermediateField.adjoin_simple_eq_bot_iff.mpr
        exact IntermediateField.mem_bot.mpr ⟨0, by simp⟩
      have h1 : F0⟮(1 : K)⟯ = ⊤ := by
        rw [hbot1, ← hα0, h0, hbot0]
      simpa [α, h0] using h1
    · simpa [α, h0] using hα0
  have hαint : IsIntegral F0 α := IsIntegral.of_finite F0 α
  let fα : Polynomial F0 := minpoly F0 α
  have hfαmonic : fα.Monic := minpoly.monic hαint
  have hrpos : 0 < fα.natDegree := minpoly.natDegree_pos hαint
  let r : ℕ := fα.natDegree
  have hrpos' : 0 < r := hrpos
  have hcoeff_frac : ∀ i : ℕ, ∃ A B : A0, B ≠ 0 ∧
      fα.coeff i = evalF A / evalF B := fun i => evalTF0_fraction τ (fα.coeff i)
  choose Ai Bi hBi hAi using hcoeff_frac
  let D : A0 := ∏ i ∈ Finset.range r, Bi i
  have hDne : D ≠ 0 := by
    dsimp [D]
    exact Finset.prod_ne_zero_iff.mpr (fun i hi => hBi i)
  let DF : F0 := evalF D
  let DK : K := evalK D
  have hDFK : (DF : K) = DK := rfl
  have hDKne : DK ≠ 0 := fun h => hDne (hEvalInj (by simpa [DK] using h))
  have hDFne : DF ≠ 0 := fun h => hDKne (by
    have := congrArg (fun x : F0 => (x : K)) h
    simp [DF, hDFK] at this
    exact this)
  let β : K := DK * α
  have hβne : β ≠ 0 := mul_ne_zero hDKne hαne
  have hβprim : F0⟮β⟯ = ⊤ := by
    apply le_antisymm le_top
    rw [← hαprim]
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have hβmem : β ∈ F0⟮β⟯ := IntermediateField.mem_adjoin_simple_self F0 β
    have hDFmem : (DF : K) ∈ F0⟮β⟯ := by
      simpa using IntermediateField.algebraMap_mem (F0⟮β⟯) DF
    have hinv : (DF : K)⁻¹ ∈ F0⟮β⟯ := inv_mem hDFmem
    have hmul : (DF : K)⁻¹ * β ∈ F0⟮β⟯ := mul_mem hinv hβmem
    have hcalc : (DF : K)⁻¹ * β = α := by
      dsimp [β]
      rw [hDFK]
      field_simp [hDKne]
    rw [← hcalc]
    exact hmul
  let Ei : ℕ → A0 := fun i => ∏ j ∈ (Finset.range r).erase i, Bi j
  let hiCoeff : ℕ → A0 := fun i =>
    if i < r then Ai i * Ei i * D ^ (r - i - 1) else 0
  let Hβ : Polynomial A0 :=
    Polynomial.X ^ r + ∑ i ∈ Finset.range r, Polynomial.monomial i (hiCoeff i)
  have hHβ_coeff : ∀ n : ℕ,
      Hβ.coeff n = (if n = r then 1 else 0) +
        (if n < r then hiCoeff n else 0) := by
    intro n
    change (Polynomial.X ^ r + ∑ i ∈ Finset.range r, Polynomial.monomial i (hiCoeff i)).coeff n = _
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    congr 1
    by_cases hn : n < r
    · rw [Finset.sum_eq_single n]
      · simp [hn, hiCoeff]
      · intro i hi hne
        simp [Polynomial.coeff_monomial, hne]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr hn)).elim
    · have hzero : ∀ i ∈ Finset.range r,
          (Polynomial.monomial i (hiCoeff i)).coeff n = 0 := by
        intro i hi
        have hir : i < r := Finset.mem_range.mp hi
        have hne : i ≠ n := by omega
        simp [Polynomial.coeff_monomial, hne]
      rw [Finset.sum_eq_zero hzero]
      simp [hn]
  have hHβ_monic : Hβ.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hdeg : Hβ.natDegree = r := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        have hNr : r < N := by omega
        rw [hHβ_coeff N]
        have h1 : N ≠ r := by omega
        have h2 : ¬ N < r := by omega
        simp [h1, h2]
      · rw [hHβ_coeff r]
        have h1 : ¬ r < r := by omega
        simp
    rw [hdeg, hHβ_coeff r]
    have h1 : ¬ r < r := by omega
    simp
  have hβint : IsIntegral A0 β := by
    refine ⟨Hβ, hHβ_monic, ?_⟩
    have hscale := Polynomial.scaleRoots_aeval_eq_zero (R := F0) (A := K)
      (p := fα) (a := α) (r := DF) (minpoly.aeval F0 α)
    have hscale' : (Polynomial.aeval β (fα.scaleRoots DF)) = 0 := by
      convert hscale using 2
      dsimp [β]
      rw [hDFK]
    have hmapK : Hβ.map (algebraMap A0 K) = (fα.scaleRoots DF).map (algebraMap F0 K) := by
      apply Polynomial.ext
      intro n
      rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_scaleRoots]
      by_cases hnr : n < r
      · have hnmem : n ∈ Finset.range r := Finset.mem_range.mpr hnr
        have hcoeffH : Hβ.coeff n = hiCoeff n := by
          rw [hHβ_coeff n]
          have h1 : n ≠ r := by omega
          have h2 : n < r := hnr
          simp [h1, h2]
        rw [hcoeffH]
        dsimp [hiCoeff]
        rw [if_pos hnr]
        have hAi_eval : evalK (Ai n) = (fα.coeff n : K) * evalK (Bi n) := by
          have hcoeffK : (fα.coeff n : K) = evalK (Ai n) / evalK (Bi n) := by
            have hF' : (fα.coeff n : K) =
                (evalF (Ai n) : K) / (evalF (Bi n) : K) :=
              congrArg (fun x : F0 => (x : K)) (hAi n)
            change (fα.coeff n : K) = evalK (Ai n) / evalK (Bi n) at hF'
            exact hF'
          have hBneK : evalK (Bi n) ≠ 0 := fun h => hBi n (hEvalInj (by simpa using h))
          rw [hcoeffK, div_mul_cancel₀ _ hBneK]
        have hD_split : evalK D = evalK (Bi n) * evalK (Ei n) := by
          dsimp [D, Ei]
          simp only [map_prod]
          rw [← Finset.mul_prod_erase (s := Finset.range r)
            (f := fun j => evalK (Bi j)) hnmem]
        rw [hAlgebraK]
        simp only [map_mul, map_pow]
        rw [hDFK]
        dsimp [DK]
        rw [hAi_eval, hD_split]
        have hexp : r - n = (r - n - 1) + 1 := by omega
        rw [show fα.natDegree - n = (r - n - 1) + 1 by omega, pow_succ]
        have hexp2 : r - n - 1 + 1 - 1 = r - n - 1 := by omega
        rw [hexp2]
        ring
      · by_cases hnr' : n = r
        · subst n
          have hcoeffH : Hβ.coeff r = 1 := by
            rw [hHβ_coeff r]
            have h1 : ¬ r < r := by omega
            simp
          rw [hcoeffH]
          have hc : fα.coeff r = 1 := by
            show fα.leadingCoeff = 1
            exact hfαmonic
          rw [show r - r = 0 by omega, pow_zero, mul_one, hc]
          simp
        · have hnrgt : r < n := by omega
          have hcoeffH : Hβ.coeff n = 0 := by
            rw [hHβ_coeff n]
            have h1 : n ≠ r := by omega
            have h2 : ¬ n < r := by omega
            simp [h1, h2]
          rw [hcoeffH, map_zero]
          have hc0 : fα.coeff n = 0 := by
            apply Polynomial.coeff_eq_zero_of_natDegree_lt
            dsimp [r] at hnrgt
            exact hnrgt
          rw [hc0, zero_mul, map_zero]
    have hstep : Polynomial.eval₂ (algebraMap A0 K) β Hβ =
        Polynomial.eval₂ (RingHom.id K) β (Hβ.map (algebraMap A0 K)) := by
      rw [Polynomial.eval₂_map]
      rfl
    rw [hstep, hmapK, Polynomial.eval₂_map]
    simp only [RingHom.id_comp]
    simpa [Polynomial.aeval_def] using hscale'
  have haeval_map : ∀ (P : Polynomial A0) (x : K),
      Polynomial.aeval x P = Polynomial.aeval x (P.map evalF) := by
    intro P x
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
  have coeff0_ne_zero_of_integral : ∀ (x : K), IsIntegral A0 x → x ≠ 0 →
      (minpoly A0 x).coeff 0 ≠ 0 := by
    intro x hxint hxne h0
    have hmap0 : ((minpoly A0 x).map (algebraMap A0 F0)).coeff 0 = 0 := by
      rw [Polynomial.coeff_map, h0, map_zero]
    have heq : minpoly F0 x = (minpoly A0 x).map (algebraMap A0 F0) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' (R := A0) (S := K) F0 hxint
    rw [← heq] at hmap0
    exact minpoly.coeff_zero_ne_zero (IsIntegral.of_finite F0 x) hxne hmap0
  let mS : ℕ := S.card
  let σ : Fin mS → S := fun i => (Finset.equivFinOfCardEq rfl).symm i
  have hσ_inj : Function.Injective σ := by
    intro i j hij
    exact (Finset.equivFinOfCardEq (s := S) rfl).symm.injective hij
  let sKfun : Fin mS → K := fun i =>
    ⟨(σ i : ℝ), IntermediateField.subset_adjoin ℚ (S : Set ℝ) (σ i).2⟩
  have h_exists : ∀ i : Fin mS, ∃ (P : Polynomial A0) (D : A0),
      D ≠ 0 ∧ Polynomial.aeval β P = evalK D * sKfun i := by
    intro i
    let s : K := sKfun i
    have hs_mem : s ∈ F0⟮β⟯ := by rw [hβprim]; trivial
    obtain ⟨r, q, hsq⟩ :=
      (IntermediateField.mem_adjoin_simple_iff (F := F0) (α := β) (x := s)).mp hs_mem
    by_cases hs0 : s = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      simp only [map_zero, map_one, one_mul]
      exact hs0.symm
    · have hqne : Polynomial.aeval β q ≠ 0 := by
        intro hq0
        apply hs0
        rw [hsq]
        simp [hq0]
      obtain ⟨Dr, Pr, hDrne, hPr⟩ := clear_poly_coeff τ hAI r
      obtain ⟨Dq, Pq, hDqne, hPq⟩ := clear_poly_coeff τ hAI q
      have hDrKne : evalK Dr ≠ 0 := fun h => hDrne (hEvalInj (by simpa using h))
      have hDqKne : evalK Dq ≠ 0 := fun h => hDqne (hEvalInj (by simpa using h))
      have hPr_eval : Polynomial.aeval β Pr = (evalK Dr) * (Polynomial.aeval β r) := by
        rw [haeval_map Pr β, hPr]
        simp only [map_mul, Polynomial.aeval_C]
        change (evalK Dr) * (Polynomial.aeval β r) = _
        rfl
      have hPq_eval : Polynomial.aeval β Pq = (evalK Dq) * (Polynomial.aeval β q) := by
        rw [haeval_map Pq β, hPq]
        simp only [map_mul, Polynomial.aeval_C]
        change (evalK Dq) * (Polynomial.aeval β q) = _
        rfl
      let Aterm : Polynomial A0 := Polynomial.C Dq * Pr
      let Bterm : Polynomial A0 := Polynomial.C Dr * Pq
      have hA_eval : Polynomial.aeval β Aterm = (evalK Dq) * Polynomial.aeval β Pr := by
        dsimp [Aterm]
        rw [map_mul, Polynomial.aeval_C]
        change (evalK Dq) * Polynomial.aeval β Pr = _
        rfl
      have hB_eval : Polynomial.aeval β Bterm = (evalK Dr) * Polynomial.aeval β Pq := by
        dsimp [Bterm]
        rw [map_mul, Polynomial.aeval_C]
        change (evalK Dr) * Polynomial.aeval β Pq = _
        rfl
      have hBne : Polynomial.aeval β Bterm ≠ 0 := by
        rw [hB_eval, hPq_eval]
        exact mul_ne_zero hDrKne (mul_ne_zero hDqKne hqne)
      have hAB : s = Polynomial.aeval β Aterm / Polynomial.aeval β Bterm := by
        rw [hsq, hA_eval, hB_eval, hPr_eval, hPq_eval]
        field_simp [hDrKne, hDqKne, hqne]
      let bVal : K := Polynomial.aeval β Bterm
      have hbint : IsIntegral A0 bVal :=
        isIntegral_aeval_of_isIntegral hβint Bterm
      have hc0ne : (minpoly A0 bVal).coeff 0 ≠ 0 :=
        coeff0_ne_zero_of_integral bVal hbint (by
          intro h0
          exact hBne h0)
      let mb : Polynomial A0 := minpoly A0 bVal
      let c0 : A0 := mb.coeff 0
      have hc0ne' : c0 ≠ 0 := hc0ne
      have hdvd : Polynomial.X ∣ mb - Polynomial.C c0 := by
        rw [Polynomial.X_dvd_iff]
        simp [c0]
      obtain ⟨Q, hQ⟩ := hdvd
      have hmb_eq : mb = Polynomial.C c0 + Polynomial.X * Q := by
        rw [← hQ]
        ring
      have hQ_eval : bVal * Polynomial.aeval bVal Q = -(evalK c0) := by
        have hmb_aeval : Polynomial.aeval bVal mb = 0 := minpoly.aeval A0 bVal
        rw [hmb_eq] at hmb_aeval
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hmb_aeval
        change (algebraMap A0 K c0) + bVal * Polynomial.aeval bVal Q = 0 at hmb_aeval
        rw [hAlgebraK] at hmb_aeval
        linarith
      let Tpoly : Polynomial A0 := -(Q.comp Bterm)
      have hT_eval : bVal * Polynomial.aeval β Tpoly = evalK c0 := by
        dsimp [Tpoly]
        rw [map_neg, Polynomial.aeval_comp]
        have hq := hQ_eval
        dsimp [bVal] at hq
        linarith
      let Ps : Polynomial A0 := Aterm * Tpoly
      refine ⟨Ps, c0, hc0ne', ?_⟩
      have ha_eq : Polynomial.aeval β Aterm = bVal * s := by
        rw [hAB, mul_div_cancel₀ _ hBne]
      calc
        Polynomial.aeval β Ps = Polynomial.aeval β Aterm * Polynomial.aeval β Tpoly := by
          dsimp [Ps]
          rw [map_mul]
        _ = (bVal * s) * Polynomial.aeval β Tpoly := by rw [ha_eq]
        _ = s * (bVal * Polynomial.aeval β Tpoly) := by ring
        _ = s * evalK c0 := by rw [hT_eval]
        _ = evalK c0 * s := by ring
  choose Pfun Dfun hDfun hPfun using h_exists
  let Dtot : A0 := ∏ i : Fin mS, Dfun i
  have hDtotne : Dtot ≠ 0 := by
    dsimp [Dtot]
    exact Finset.prod_ne_zero_iff.mpr (fun i hi => hDfun i)
  let DtotK : K := evalK Dtot
  have hDtotKne : DtotK ≠ 0 :=
    fun h => hDtotne (hEvalInj (by simpa [DtotK] using h))
  let EiFun : Fin mS → A0 := fun i =>
    ∏ j ∈ (Finset.univ : Finset (Fin mS)).erase i, Dfun j
  let Afun : Fin mS → Polynomial A0 := fun i =>
    Polynomial.C (EiFun i) * Pfun i
  have hAfun_eval : ∀ i, Polynomial.aeval β (Afun i) = DtotK * sKfun i := by
    intro i
    dsimp [Afun]
    rw [map_mul, Polynomial.aeval_C, hPfun i]
    have hsplit : Dtot = Dfun i * EiFun i := by
      dsimp [Dtot, EiFun]
      rw [← Finset.mul_prod_erase (s := Finset.univ) (f := Dfun)
        (Finset.mem_univ i)]
    have hsplitK : evalK Dtot = evalK (Dfun i) * evalK (EiFun i) := by
      rw [hsplit, map_mul]
    change (algebraMap A0 K (EiFun i)) * (evalK (Dfun i) * sKfun i) =
      evalK Dtot * sKfun i
    rw [hAlgebraK, hsplitK]
    ring
  -- Real and K-valued evaluations of polynomials in the generators of S
  let σR : Fin mS → ℝ := fun i => (σ i : ℝ)
  let evR : MvPolynomial (Fin mS) ℤ →+* ℝ :=
    MvPolynomial.eval₂Hom (Int.castRingHom ℝ) σR
  let evS : MvPolynomial (Fin mS) ℤ →+* K :=
    MvPolynomial.eval₂Hom (Int.castRingHom K) sKfun
  have hσ_surj : Function.Surjective σ := by
    intro s
    refine ⟨(Finset.equivFinOfCardEq (s := S) rfl) s, ?_⟩
    exact (Finset.equivFinOfCardEq (s := S) rfl).symm_apply_apply s
  have hrange : evR.range = Subring.closure (S : Set ℝ) := by
    apply le_antisymm
    · rintro x ⟨G, rfl⟩
      let R0 : Subring ℝ := Subring.closure (S : Set ℝ)
      have hint : ∀ a : ℤ, (a : ℝ) ∈ R0 := by
        intro a
        have := Subring.zsmul_mem R0 (Subring.one_mem R0) a
        have h : a • (1 : ℝ) = (a : ℝ) := by simp
        rwa [h] at this
      change evR G ∈ R0
      induction G using MvPolynomial.induction_on with
      | C a =>
          have hCval : evR (MvPolynomial.C a) = (a : ℝ) := by simp [evR]
          rw [hCval]
          exact hint a
      | add p q hp hq =>
          simp only [map_add]
          exact R0.add_mem hp hq
      | mul_X p n hp =>
          simp only [map_mul]
          apply R0.mul_mem hp
          have hXval : evR (MvPolynomial.X n) = σR n := by simp [evR]
          rw [hXval]
          exact Subring.subset_closure (σ n).2
    · rw [Subring.closure_le]
      intro s hs
      obtain ⟨i, hi⟩ := hσ_surj ⟨s, hs⟩
      refine ⟨MvPolynomial.X i, ?_⟩
      have hval : σR i = s := congrArg Subtype.val hi
      simp [evR, MvPolynomial.eval₂Hom_X', hval]
  have hevS_eq_evR : ∀ G : MvPolynomial (Fin mS) ℤ,
      (evS G : ℝ) = evR G := by
    intro G
    let evSK : MvPolynomial (Fin mS) ℤ →+* ℝ :=
      (IntermediateField.val K).toRingHom.comp evS
    have hcomp : evSK = evR := by
      apply MvPolynomial.ringHom_ext
      · intro z
        simp [evSK, evS, evR]
      · intro i
        simp [evSK, evS, evR, sKfun, σR]
    exact congrArg (fun f => f G) hcomp
  have hclosureK : Subring.closure (S : Set ℝ) ≤ K.toSubfield.toSubring := by
    rw [Subring.closure_le]
    intro x hx
    exact IntermediateField.subset_adjoin ℚ (S : Set ℝ) hx
  have hG_exists : ∀ δ (hδ : δ ∈ Δ),
      ∃ G : MvPolynomial (Fin mS) ℤ, evR G = δ := by
    intro δ hδ
    have hδR : δ ∈ Subring.closure (S : Set ℝ) := hΔ_sub δ hδ
    have hδrange : δ ∈ evR.range := by rw [hrange]; exact hδR
    rcases hδrange with ⟨G, hG⟩
    exact ⟨G, hG⟩
  choose Gfun hGfun using hG_exists
  have hG_S_eval : ∀ δ (hδ : δ ∈ Δ),
      evS (Gfun δ hδ) = ⟨δ, hclosureK (hΔ_sub δ hδ)⟩ := by
    intro δ hδ
    apply Subtype.ext
    change (evS (Gfun δ hδ) : ℝ) = δ
    rw [hevS_eq_evR]
    exact hGfun δ hδ
  have hRδ_eval_β : ∀ δ (hδ : δ ∈ Δ),
      Polynomial.eval₂ evalK β (RGpoly Dtot Afun (Gfun δ hδ)) =
        DtotK ^ (Gfun δ hδ).totalDegree *
          MvPolynomial.eval₂ (Int.castRingHom K) sKfun (Gfun δ hδ) := by
    intro δ hδ
    have hC_K : ∀ z : ℤ, evalK (z : A0) = (z : K) := by
      intro z
      have hz : (z : A0) = MvPolynomial.C z := by simp [A0]
      rw [hz]
      simp [evalK, evalT]
    have hA_K : ∀ i, Polynomial.eval₂ evalK β (Afun i) = evalK Dtot * sKfun i := by
      intro i
      have h := hAfun_eval i
      rw [Polynomial.aeval_def, hAlgebraK] at h
      exact h
    exact eval_RGpoly Dtot Afun (Gfun δ hδ) evalK β sKfun hC_K hA_K
  let Fβ : Polynomial A0 := minpoly A0 β
  have hFβmonic : Fβ.Monic := minpoly.monic hβint
  have hminβ_map : minpoly F0 β = Fβ.map evalF := by
    have h := minpoly.isIntegrallyClosed_eq_field_fractions' (R := A0) (S := K) F0 hβint
    rw [hAlgebraF] at h
    exact h
  have h_bezout_exists : ∀ δ (hδ : δ ∈ Δ),
      ∃ (D : A0) (P Q : Polynomial A0),
        D ≠ 0 ∧ P * Fβ + Q * RGpoly Dtot Afun (Gfun δ hδ) = Polynomial.C D := by
    intro δ hδ
    let Rδ : Polynomial A0 := RGpoly Dtot Afun (Gfun δ hδ)
    have hRδ_eval_ne : Polynomial.eval₂ evalK β Rδ ≠ 0 := by
      intro hzero
      change Polynomial.eval₂ evalK β (RGpoly Dtot Afun (Gfun δ hδ)) = 0 at hzero
      rw [hRδ_eval_β δ hδ] at hzero
      have hδKne : (⟨δ, hclosureK (hΔ_sub δ hδ)⟩ : K) ≠ 0 := by
        intro h0
        exact hΔ_ne δ hδ (congrArg Subtype.val h0)
      have hGval : MvPolynomial.eval₂ (Int.castRingHom K) sKfun (Gfun δ hδ) =
          ⟨δ, hclosureK (hΔ_sub δ hδ)⟩ := by
        change evS (Gfun δ hδ) = _
        exact hG_S_eval δ hδ
      rw [hGval] at hzero
      exact mul_ne_zero (pow_ne_zero _ hDtotKne) hδKne hzero
    have hmap_eval : Polynomial.aeval β (Rδ.map evalF) =
        Polynomial.eval₂ evalK β Rδ := by
      dsimp [Rδ]
      rw [← haeval_map (RGpoly Dtot Afun (Gfun δ hδ)) β,
        Polynomial.aeval_def, hAlgebraK]
    have hIrred : Irreducible (minpoly F0 β) :=
      minpoly.irreducible (IsIntegral.of_finite F0 β)
    have hnotdvd : ¬ (minpoly F0 β) ∣ Rδ.map evalF := by
      intro hdvd
      rcases hdvd with ⟨Q, hQ⟩
      have hzero : Polynomial.aeval β (Rδ.map evalF) = 0 := by
        rw [hQ, map_mul, minpoly.aeval, zero_mul]
      rw [hmap_eval] at hzero
      exact hRδ_eval_ne hzero
    have hcop : IsCoprime (minpoly F0 β) (Rδ.map evalF) :=
      (hIrred.isCoprime_or_dvd (Rδ.map evalF)).resolve_right hnotdvd
    rcases hcop with ⟨U, V, hUV⟩
    obtain ⟨Du, Pu, hDune, hPu⟩ := clear_poly_coeff τ hAI U
    obtain ⟨Dv, Pv, hDvne, hPv⟩ := clear_poly_coeff τ hAI V
    let Duv : A0 := Du * Dv
    let Puz : Polynomial A0 := Pu * Polynomial.C Dv
    let Pvz : Polynomial A0 := Pv * Polynomial.C Du
    have hDuvne : Duv ≠ 0 := mul_ne_zero hDune hDvne
    have hPuz_map : Puz.map evalF = Polynomial.C (evalF Duv) * U := by
      dsimp [Puz, Duv]
      rw [Polynomial.map_mul, hPu, Polynomial.map_C, map_mul,
        Polynomial.C_mul]
      ring
    have hPvz_map : Pvz.map evalF = Polynomial.C (evalF Duv) * V := by
      dsimp [Pvz, Duv]
      rw [Polynomial.map_mul, hPv, Polynomial.map_C, map_mul,
        Polynomial.C_mul]
      ring
    have hident_map : (Puz * Fβ + Pvz * Rδ).map evalF =
        (Polynomial.C Duv).map evalF := by
      have hprod1 : (Puz * Fβ).map evalF = Puz.map evalF * Fβ.map evalF := by
        rw [Polynomial.map_mul]
      have hprod2 : (Pvz * Rδ).map evalF = Pvz.map evalF * Rδ.map evalF := by
        rw [Polynomial.map_mul]
      rw [Polynomial.map_add, hprod1, hprod2, hPuz_map, hPvz_map,
        Polynomial.map_C, ← hminβ_map]
      calc
        Polynomial.C (evalF Duv) * U * minpoly F0 β +
            Polynomial.C (evalF Duv) * V * (Rδ.map evalF)
          = Polynomial.C (evalF Duv) *
              (U * minpoly F0 β + V * (Rδ.map evalF)) := by ring
        _ = Polynomial.C (evalF Duv) * 1 := by rw [hUV]
        _ = Polynomial.C (evalF Duv) := by rw [mul_one]
    have hident : Puz * Fβ + Pvz * Rδ = Polynomial.C Duv :=
      (Polynomial.map_injective evalF hEvalFInj) hident_map
    refine ⟨Duv, Puz, Pvz, hDuvne, ?_⟩
    simpa [Rδ] using hident
  choose DuvFun PuzFun PvzFun hbez using h_bezout_exists
  let avoid : Finset A0 :=
    insert Dtot (Δ.attach.image (fun x => DuvFun x.1 x.2))
  have hAvoid : ∀ P ∈ avoid, P ≠ 0 := by
    intro P hP
    rcases Finset.mem_insert.mp hP with rfl | hPim
    · exact hDtotne
    · rcases Finset.mem_image.mp hPim with ⟨x, hx, rfl⟩
      exact (hbez x.1 x.2).1
  obtain ⟨t0, ht0⟩ := exists_eval_ne_zero_finset avoid hAvoid
  let spec : A0 →+* ℤ := MvPolynomial.eval t0
  let Mbig : ℕ := max P₀ (max 2 (avoid.sup (fun P => (spec P).natAbs)))
  have hMbig_P0 : P₀ ≤ Mbig := le_max_left _ _
  have hMbig_2 : 2 ≤ Mbig := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMbig_abs : ∀ P ∈ avoid, (spec P).natAbs ≤ Mbig := by
    intro P hP
    have h1 : (spec P).natAbs ≤ avoid.sup (fun Q => (spec Q).natAbs) :=
      Finset.le_sup (f := fun Q => (spec Q).natAbs) hP
    have h2 : avoid.sup (fun Q => (spec Q).natAbs) ≤ Mbig :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    exact le_trans h1 h2
  have hFβ_deg : 1 ≤ (Fβ.map spec).natDegree := by
    rw [hFβmonic.natDegree_map spec]
    exact minpoly.natDegree_pos hβint
  obtain ⟨p, hpprime, hpgt, m0, hpdiv⟩ :=
    schur_prime_dvd_eval (Fβ.map spec) hFβ_deg Mbig
  have hpgtP0 : P₀ ≤ p := le_trans hMbig_P0 (le_of_lt hpgt)
  have hpprime2 : p ≠ 2 := by
    have : 2 < p := lt_of_le_of_lt hMbig_2 hpgt
    omega
  haveI hpFact : Fact p.Prime := ⟨hpprime⟩
  let evalT0 : A0 →+* ZMod p := (Int.castRingHom (ZMod p)).comp spec
  have hspec_mod_ne : ∀ P ∈ avoid, ((spec P : ℤ) : ZMod p) ≠ 0 := by
    intro P hP hmod
    have hdvd : (p : ℤ) ∣ spec P := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
    have hnat : p ∣ (spec P).natAbs := (Int.natCast_dvd).mp hdvd
    have hPne : spec P ≠ 0 := ht0 P hP
    have hpos : 0 < (spec P).natAbs := Int.natAbs_pos.mpr hPne
    have hle : p ≤ (spec P).natAbs := Nat.le_of_dvd hpos hnat
    have hlt : (spec P).natAbs ≤ Mbig := hMbig_abs P hP
    omega
  let DtotZ : ZMod p := evalT0 Dtot
  have hDtotZ_ne : DtotZ ≠ 0 := by
    have h := hspec_mod_ne Dtot (by simp [avoid])
    simpa [DtotZ, evalT0] using h
  have hDuv_in_avoid : ∀ δ (hδ : δ ∈ Δ), DuvFun δ hδ ∈ avoid := by
    intro δ hδ
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨⟨δ, hδ⟩, Finset.mem_attach Δ ⟨δ, hδ⟩, rfl⟩
  have hDuvZ_ne : ∀ δ (hδ : δ ∈ Δ), evalT0 (DuvFun δ hδ) ≠ 0 := by
    intro δ hδ
    have h := hspec_mod_ne (DuvFun δ hδ) (hDuv_in_avoid δ hδ)
    simpa [evalT0] using h
  let val : Fin mS → ZMod p := fun i =>
    Polynomial.eval₂ evalT0 (m0 : ZMod p) (Afun i) / DtotZ
  let ψ : MvPolynomial (Fin mS) ℤ →+* ZMod p :=
    MvPolynomial.eval₂Hom (Int.castRingHom (ZMod p)) val
  have hC_Zp : ∀ z : ℤ, evalT0 (z : A0) = (z : ZMod p) := by
    intro z
    have hz : (z : A0) = MvPolynomial.C z := by simp [A0]
    rw [hz]
    simp [evalT0, spec]
  have hA_Zp : ∀ i, Polynomial.eval₂ evalT0 (m0 : ZMod p) (Afun i) =
      evalT0 Dtot * val i := by
    intro i
    dsimp [val]
    change Polynomial.eval₂ evalT0 (m0 : ZMod p) (Afun i) =
      DtotZ * (Polynomial.eval₂ evalT0 (m0 : ZMod p) (Afun i) / DtotZ)
    rw [mul_div_cancel₀ _ hDtotZ_ne]
  have hRG_spec : ∀ G : MvPolynomial (Fin mS) ℤ,
      Polynomial.eval₂ evalT0 (m0 : ZMod p) (RGpoly Dtot Afun G) =
        DtotZ ^ G.totalDegree * ψ G := by
    intro G
    have h := eval_RGpoly Dtot Afun G evalT0 (m0 : ZMod p) val hC_Zp hA_Zp
    simpa [ψ, DtotZ] using h
  have hF_spec_zero : Polynomial.eval₂ evalT0 (m0 : ZMod p) Fβ = 0 := by
    have hcast : Polynomial.eval₂ evalT0 (m0 : ZMod p) Fβ =
        Polynomial.eval₂ (Int.castRingHom (ZMod p)) (m0 : ZMod p) (Fβ.map spec) := by
      exact (Polynomial.eval₂_map (p := Fβ) (f := spec)
        (g := Int.castRingHom (ZMod p)) (x := (m0 : ZMod p))).symm
    have h2 : Polynomial.eval₂ (Int.castRingHom (ZMod p)) (m0 : ZMod p) (Fβ.map spec) =
        ((Polynomial.eval m0 (Fβ.map spec) : ℤ) : ZMod p) := by
      have h := Polynomial.hom_eval₂ (p := Fβ.map spec) (R := ℤ)
        (f := RingHom.id ℤ) (g := Int.castRingHom (ZMod p)) (x := m0)
      simp only [Int.coe_castRingHom] at h
      rw [Polynomial.eval₂_id] at h
      exact h.symm
    have hzero_cast : (((Polynomial.eval m0 (Fβ.map spec) : ℤ) : ZMod p)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpdiv
    rw [hcast, h2, hzero_cast]
  have hC_K : ∀ z : ℤ, evalK (z : A0) = (z : K) := by
    intro z
    have hz : (z : A0) = MvPolynomial.C z := by simp [A0]
    rw [hz]
    simp [evalK, evalT]
  have hA_K : ∀ i, Polynomial.eval₂ evalK β (Afun i) = evalK Dtot * sKfun i := by
    intro i
    have h := hAfun_eval i
    rw [Polynomial.aeval_def, hAlgebraK] at h
    exact h
  have hker_ψ : ∀ G : MvPolynomial (Fin mS) ℤ, evR G = 0 → ψ G = 0 := by
    intro G hG0
    let RG : Polynomial A0 := RGpoly Dtot Afun G
    have hRG_evalK : Polynomial.eval₂ evalK β RG = 0 := by
      have h := eval_RGpoly Dtot Afun G evalK β sKfun hC_K hA_K
      have hevS0 : evS G = 0 := by
        apply Subtype.ext
        change (evS G : ℝ) = 0
        rw [hevS_eq_evR, hG0]
      calc
        Polynomial.eval₂ evalK β RG
            = DtotK ^ G.totalDegree * evS G := by
                simpa [RG, evS] using h
        _ = 0 := by rw [hevS0, mul_zero]
    have hRG_aeval : Polynomial.aeval β RG = 0 := by
      rw [Polynomial.aeval_def, hAlgebraK]
      exact hRG_evalK
    haveI hTF : Module.IsTorsionFree A0 K := by
      constructor
      intro r hr x y hxy
      have hrne : algebraMap A0 K r ≠ 0 := by
        intro hzero
        apply hr.ne_zero
        exact hEvalInj (by simpa [hAlgebraK] using hzero)
      change r • x = r • y at hxy
      rw [Algebra.smul_def, Algebra.smul_def] at hxy
      exact mul_left_cancel₀ hrne hxy
    have hdvd : Fβ ∣ RG := minpoly.isIntegrallyClosed_dvd hβint hRG_aeval
    rcases hdvd with ⟨Q, hQ⟩
    have hRG_spec0 : Polynomial.eval₂ evalT0 (m0 : ZMod p) RG = 0 := by
      rw [hQ, Polynomial.eval₂_mul, hF_spec_zero, zero_mul]
    have hprod0 : DtotZ ^ G.totalDegree * ψ G = 0 := by
      rw [← hRG_spec G]
      exact hRG_spec0
    exact (mul_eq_zero.mp hprod0).resolve_left (pow_ne_zero _ hDtotZ_ne)
  have hψ_Gne : ∀ δ (hδ : δ ∈ Δ), ψ (Gfun δ hδ) ≠ 0 := by
    intro δ hδ hψ0
    have heval := congrArg (Polynomial.eval₂RingHom evalT0 (m0 : ZMod p))
      (hbez δ hδ).2
    change Polynomial.eval₂ evalT0 (m0 : ZMod p)
        (PuzFun δ hδ * Fβ + PvzFun δ hδ * RGpoly Dtot Afun (Gfun δ hδ)) =
      Polynomial.eval₂ evalT0 (m0 : ZMod p) (Polynomial.C (DuvFun δ hδ)) at heval
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at heval
    rw [hF_spec_zero, hRG_spec, hψ0] at heval
    simp only [mul_zero, add_zero] at heval
    exact hDuvZ_ne δ hδ heval.symm
  let f : MvPolynomial (Fin mS) ℤ →+* Subring.closure (S : Set ℝ) :=
    RingHom.codRestrict evR (Subring.closure (S : Set ℝ)) (fun G => by
      have hmem : evR G ∈ evR.range := ⟨G, rfl⟩
      rw [hrange] at hmem
      exact hmem)
  have hf_surj : Function.Surjective f := by
    intro x
    have hxrange : (x : ℝ) ∈ evR.range := by
      rw [hrange]
      exact x.2
    rcases hxrange with ⟨G, hG⟩
    refine ⟨G, ?_⟩
    apply Subtype.ext
    exact hG
  have hker : RingHom.ker f ≤ RingHom.ker ψ := by
    intro G hGker
    have hfG0 : f G = 0 := RingHom.mem_ker.mp hGker
    have hevR0 : evR G = 0 := by
      have := congrArg (fun x : Subring.closure (S : Set ℝ) => (x : ℝ)) hfG0
      simpa [f] using this
    exact RingHom.mem_ker.mpr (hker_ψ G hevR0)
  let φ : Subring.closure (S : Set ℝ) →+* ZMod p :=
    f.liftOfSurjective hf_surj ⟨ψ, hker⟩
  refine ⟨p, hpprime, hpgtP0, hpprime2, φ, ?_⟩
  intro δ hδ
  have hfG : f (Gfun δ hδ) = ⟨δ, hΔ_sub δ hδ⟩ := by
    apply Subtype.ext
    exact hGfun δ hδ
  have hφ_eq : φ (f (Gfun δ hδ)) = ψ (Gfun δ hδ) := by
    simpa [φ] using
      (RingHom.liftOfSurjective_comp_apply f hf_surj ⟨ψ, hker⟩ (Gfun δ hδ))
  rw [← hfG, hφ_eq]
  exact hψ_Gne δ hδ

end

end PermAnticoncentration
