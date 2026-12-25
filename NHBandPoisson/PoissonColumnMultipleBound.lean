module

public import NHBandPoisson.OpenShortPathSecondMoment
public import NHBandPoisson.IndependentWindowPoissonMomentError

/-! Lemma 6.2(ii), uniform over disk centers, radii and all positive
widths. Bounding log(2m) by twice the square root of m leaves a relative
error bounded by a constant times the square root of r m. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

/-- The integrand is the full count on the event of two or more hits. -/
theorem integrable_openDiskMultipleHit (W n : ℕ) (z : ℂ) (r : ℝ) :
    Integrable (fun A : BandMatrix W n ↦ multipleHitCount (eigenvalueCountIn A (ball z r):ℝ))
      (openMatrixLaw W n) :=
  FinitePlanarPoisson.integrable_multipleHitCount_finitePointWindowCount
    (openMatrixLaw W n) measurable_orderedEigenvalues (measurableSet_ball (x:=z) (ε:=r))

/-- Uniform form of the second regime of Lemma 6.2. The number of blocks
diverges and the product of the radius and the number of sites tends to
zero. The bandwidth may vary arbitrarily. -/
def OpenFarMultipleHit (δ : ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, 0 < M ∧ ∀ W n : ℕ, 0 < W → M ≤ n →
    ∀ z : ℂ, ∀ r > 0, ball z r ⊆ bulk (δ/2) → r*((W*n:ℕ):ℝ) ≤ 1/(M:ℝ) →
    expectedOpenDiskMultipleHit W n z r ≤ ε*((W*n:ℕ):ℝ)*(Real.pi*r^2)

private theorem column_log_le_sqrt {m : ℝ} (hm : 0 < m) :
    Real.log (2*m) ≤ 2*Real.sqrt m := by
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hm)
  rw [Real.log_sqrt hm.le] at hs
  rw [Real.log_mul (by norm_num) hm.ne']
  linarith only [hs,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem poisson_column_multiple_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ D ≥ 0, ∃ M : ℕ, 0 < M ∧ ∀ W n : ℕ, 0 < W → M ≤ n →
    ∀ z : ℂ, ∀ r > 0, ball z r ⊆ bulk (δ/2) →
    let m := ((W*n:ℕ):ℝ)
    expectedOpenDiskMultipleHit W n z r ≤ D * Real.sqrt (2 * (r*m)) * m * (Real.pi*r^2) := by
  obtain ⟨_,_,_,_,D,hD,M,_,_,h⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  refine ⟨D,hD,M+1,by omega,?_⟩
  intro W n hw hn z r hr hz m
  have hn' : 0 < n := by omega
  have hm : 0 < m := by unfold m; positivity
  have hs : r*Real.sqrt m*Real.log (2*m) ≤ 2*(r*m) := by
    refine (mul_le_mul_of_nonneg_left (column_log_le_sqrt hm) (by positivity : 0 ≤ r*Real.sqrt m)).trans_eq ?_
    calc
      _ = 2*(r*(Real.sqrt m)^2) := by ring
      _ = _ := by rw [Real.sq_sqrt hm.le]
  refine (h W n hw (by omega) z r hr hz).trans ?_
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs)
    (by positivity : 0 ≤ D*m*(Real.pi*r^2))).trans_eq (by ring)

theorem openFarMultipleHit {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    OpenFarMultipleHit δ := by
  obtain ⟨D,hD,N,hN,h⟩ := poisson_column_multiple_bound hδ hδ'
  intro ε hε
  have ht : Tendsto (fun M : ℕ ↦ D * Real.sqrt (2 * (1/(M:ℝ)))) atTop (𝓝 0) := by
    have hu := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_def,one_div,mul_zero,Real.sqrt_zero] using (hu.const_mul 2).sqrt.const_mul D
  obtain ⟨M,hM,hsmall⟩ := ((eventually_ge_atTop N).and (ht.eventually_le_const hε)).exists
  refine ⟨M,hN.trans_le hM,?_⟩
  intro W n hw hn z r hr hz hs
  refine (h W n hw (hM.trans hn) z r hr hz).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))) hD).trans hsmall

end NHBandPoisson
