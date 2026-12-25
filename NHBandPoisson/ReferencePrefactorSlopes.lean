module

public import NHBandPoisson.ShareComparisons
public import NHBandPoisson.IncrementMeasure

/-! Uniform log slopes for the positive comparison terms in Appendix C. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {ℓ : ℕ}

/-- A log-mass difference uses each bond increment with coefficient at most one. -/
theorem abs_ringLogMassDiff_sub_le (y y' : RingIncrements ℓ) (a b : Fin ℓ) :
    |ringLogMassDiff y a b - ringLogMassDiff y' a b| ≤ ∑ i, |y.val i - y'.val i| := by
  let d (i : Fin ℓ) := y.val i - y'.val i
  let c (i : Fin ℓ) : ℝ := (if i.val < a.val then 1 else 0) - (if i.val < b.val then 1 else 0)
  have h (i : Fin ℓ) : |c i| ≤ 1 := by unfold c; split_ifs <;> norm_num
  have he : ringLogMassDiff y a b - ringLogMassDiff y' a b = ∑ i, c i * d i := by
    calc
      _ = (∑ i ∈ prefixBonds a, d i) - ∑ i ∈ prefixBonds b, d i := by
        simp only [ringLogMassDiff, d, Finset.sum_sub_distrib]
        ring
      _ = _ := by
        simp only [c, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
        rw [prefixBonds, prefixBonds, Finset.sum_filter, Finset.sum_filter]
  rw [he]
  calc
    _ ≤ ∑ i, |c i * d i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (h i)

/-- The scale-free mass factor from the spectral block and deleted bond. -/
noncomputable def referenceCycleMassFactor (y : RingIncrements ℓ)
    (spectralBlock deletedBond : Fin ℓ) : ℝ :=
  Real.exp ((ringLogMassDiff y spectralBlock deletedBond +
    ringLogMassDiff y spectralBlock (finRotate ℓ deletedBond)) / 2)

private theorem referenceCycleMassFactor_le (y y' : RingIncrements ℓ)
    (k e : Fin ℓ) :
    referenceCycleMassFactor y k e ≤
      Real.exp (∑ i, |y.val i - y'.val i|) * referenceCycleMassFactor y' k e := by
  unfold referenceCycleMassFactor
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := (le_abs_self _).trans (abs_ringLogMassDiff_sub_le y y' k e)
  have h2 := (le_abs_self _).trans (abs_ringLogMassDiff_sub_le y y' k (finRotate ℓ e))
  linarith only [h1, h2]

/-- The mass-dependent factor for one comparison term after deleting the
spectral row and a cycle bond. -/
noncomputable def referenceCycleTerm (y : RingIncrements ℓ) (k e : Fin ℓ)
    (E : Fin ℓ → Finset (Fin 3)) (b : Fin ℓ → ℝ) (q : ℝ) : ℝ :=
  referenceCycleMassFactor y k e *
    ∏ i, referenceLocalMinor (y.val ((finRotate ℓ).symm i)) (y.val i) (b i) q (E i)

theorem referenceCycleTerm_pos (y : RingIncrements ℓ) (k e : Fin ℓ)
    (E : Fin ℓ → Finset (Fin 3)) (b : Fin ℓ → ℝ) (q : ℝ)
    (hE : ∀ i, 1 ∉ E i) (hb : ∀ i, 0 ≤ b i) (hq : 0 ≤ q) :
    0 < referenceCycleTerm y k e E b q := by
  unfold referenceCycleTerm referenceCycleMassFactor
  exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ ↦ referenceLocalMinor_pos _ _ (hb i) hq (hE i))

/-- The relative change of a comparison term costs at most a fixed constant
times the total absolute increment change, independently of the width. -/
theorem referenceCycleTerm_le (y y' : RingIncrements ℓ) (k e : Fin ℓ)
    (E : Fin ℓ → Finset (Fin 3)) (b : Fin ℓ → ℝ) (q : ℝ)
    (hE : ∀ i, 1 ∉ E i) (hb : ∀ i, 0 ≤ b i) (hq : 0 ≤ q) :
    referenceCycleTerm y k e E b q ≤
      Real.exp (15 * ∑ i, |y.val i - y'.val i|) * referenceCycleTerm y' k e E b q := by
  let d (i : Fin ℓ) := |y.val i - y'.val i|
  let D := ∑ i, d i
  let L (i : Fin ℓ) := referenceLocalMinor (y.val ((finRotate ℓ).symm i)) (y.val i) (b i) q (E i)
  let L' (i : Fin ℓ) := referenceLocalMinor (y'.val ((finRotate ℓ).symm i)) (y'.val i) (b i) q (E i)
  have hL (i : Fin ℓ) : 0 ≤ L i := (referenceLocalMinor_pos _ _ (hb i) hq (hE i)).le
  have hL' (i : Fin ℓ) : 0 ≤ L' i := (referenceLocalMinor_pos _ _ (hb i) hq (hE i)).le
  have hsum : (∑ i, 7 * (d ((finRotate ℓ).symm i) + d i)) = 14 * D := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp (finRotate ℓ).symm d]
    unfold D
    ring
  have hprod : (∏ i, L i) ≤ Real.exp (14 * D) * ∏ i, L' i := by
    calc
      _ ≤ ∏ i, Real.exp (7 * (d ((finRotate ℓ).symm i) + d i)) * L' i :=
        Finset.prod_le_prod₀ (fun i _ ↦ hL i) (fun i _ ↦ referenceLocalMinor_le _ _ _ _ (hb i) hq _)
      _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, hsum]
  change referenceCycleMassFactor y k e * (∏ i, L i) ≤
    Real.exp (15 * D) * (referenceCycleMassFactor y' k e * ∏ i, L' i)
  calc
    _ ≤ (Real.exp D * referenceCycleMassFactor y' k e) * (Real.exp (14 * D) * ∏ i, L' i) :=
      mul_le_mul (referenceCycleMassFactor_le y y' k e) hprod
        (Finset.prod_nonneg fun i _ ↦ hL i)
        (by unfold referenceCycleMassFactor; positivity)
    _ = _ := by
      rw [show 15 * D = D + 14 * D by ring, Real.exp_add]
      ring

/-- Positive sums of uniformly controlled comparison terms have bounded
log slopes in the total absolute increment distance. -/
theorem log_sum_referenceCycleTerm_sub_le {T : Type*} [Fintype T]
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t)
    (k e : T → Fin ℓ) (E : T → Fin ℓ → Finset (Fin 3))
    (b : T → Fin ℓ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hE : ∀ t i, 1 ∉ E t i) (hb : ∀ t i, 0 ≤ b t i)
    {y y' : RingIncrements ℓ}
    (hy : 0 < ∑ t, w t * referenceCycleTerm y (k t) (e t) (E t) (b t) q)
    (hy' : 0 < ∑ t, w t * referenceCycleTerm y' (k t) (e t) (E t) (b t) q) :
    Real.log (∑ t, w t * referenceCycleTerm y (k t) (e t) (E t) (b t) q) -
      Real.log (∑ t, w t * referenceCycleTerm y' (k t) (e t) (E t) (b t) q) ≤
      15 * ∑ i, |y.val i - y'.val i| := by
  let L := 15 * ∑ i, |y.val i - y'.val i|
  let G (s : RingIncrements ℓ) := ∑ t, w t * referenceCycleTerm s (k t) (e t) (E t) (b t) q
  have h : G y ≤ Real.exp L * G y' := by
    unfold G
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hh := mul_le_mul_of_nonneg_left
      (referenceCycleTerm_le y y' (k t) (e t) (E t) (b t) q (hE t) (hb t) hq) (hw t)
    simpa only [L, mul_left_comm] using hh
  have hl := (Real.log_le_log hy h)
  rw [Real.log_mul (Real.exp_ne_zero _) hy'.ne', Real.log_exp] at hl
  change Real.log (G y) - Real.log (G y') ≤ L
  linarith only [hl]

end NHBandPoisson
