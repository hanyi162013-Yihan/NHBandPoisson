module

public import NHBandPoisson.BandFactorialDensityTransfer
public import NHBandPoisson.GinibreWindowVariationLimit
public import NHBandPoisson.PoissonPointProcessLimit
public import Mathlib.LinearAlgebra.Vandermonde

/-! The implication in §12.2 from the wide-band factorial correlation
estimate to convergence of the actual band spectral configurations. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Matrix Metric Set
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

def ginibreUnfoldingScale (W L : ℕ) : ℝ := Real.sqrt ((W*L:ℕ):ℝ)

def ginibreCorrelationErrorScale (W L : ℕ) : ℝ := ginibreUnfoldingScale W L / W

theorem tendsto_ginibreCorrelationErrorScale_zero (W L : ℕ → ℕ)
    (h : Tendsto (fun n ↦ (W n:ℝ) / ginibreUnfoldingScale (W n) (L n)) atTop atTop) :
    Tendsto (fun n ↦ ginibreCorrelationErrorScale (W n) (L n)) atTop (𝓝 0) := by
  simpa only [ginibreCorrelationErrorScale,Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp h

def squaredVandermonde {k : ℕ} (x : Fin k → ℂ) : ℝ :=
  ‖(Matrix.vandermonde x).det‖ ^ 2

theorem continuous_squaredVandermonde (k : ℕ) :
    Continuous (fun x : Fin k → ℂ ↦ squaredVandermonde x) := by
  have h : Continuous (fun x : Fin k → ℂ ↦ Matrix.vandermonde x) :=
    continuous_matrix fun i j ↦ (continuous_apply i).pow j.val
  exact h.matrix_det.norm.pow 2

/-- The factorial correlations needed for the final implication in Theorem 1.5.
The estimate uses the paper's unfolding, including the Vandermonde factor. -/
structure RingGinibreCorrelationData (W L : ℕ → ℕ) (δ : ℝ) where
  density : ℕ → ℂ → (k : ℕ) → (Fin k → ℂ) → ℝ
  factorial_density : ∀ k : ℕ, 0 < k → ∀ᶠ n in atTop, ∀ a ∈ bulk δ,
    Measurable (density n a k) ∧ (∀ x, 0 ≤ density n a k x) ∧
    bandSpectralFactorialIntensity (matrixLaw (W n) (L n)) k (ginibreUnfoldingScale (W n) (L n)) a =
      (windowTupleMeasure volume k).withDensity (fun x ↦ ENNReal.ofReal (density n a k x))
  estimate : ∀ k : ℕ, 0 < k → ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ n in atTop, ∀ a ∈ bulk δ, ∀ (x : Fin k → ℂ), (∀ i, ‖x i‖ ≤ R) →
      |density n a k x - ginibreFactorialDensity x| ≤
        C * ginibreCorrelationErrorScale (W n) (L n) * squaredVandermonde x

/-- A locally finite configuration law with the Ginibre factorial densities on
every bounded Borel window, represented there by a finite enumeration. -/
def HasGinibreWindowLaws (G : ProbabilityMeasure PlanarVagueMeasure) : Prop :=
  ∀ B : Set ℂ, MeasurableSet B → Bornology.IsBounded B →
    ∃ P : ProbabilityMeasure WindowConfigurationState,
      (P : Measure WindowConfigurationState).map FinitePlanarPoisson.configuration =
        (G : Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B) ∧
      HasWindowFactorialDensities (P : Measure WindowConfigurationState) (volume.restrict B)
        (fun _ ↦ ginibreFactorialDensity)

set_option maxHeartbeats 3000000 in
theorem RingGinibreCorrelationData.eventually_integral_abs_density_defect_lt
    {W L : ℕ → ℕ} {δ : ℝ} (h : RingGinibreCorrelationData W L δ)
    (hScale : Tendsto (fun n ↦ ginibreCorrelationErrorScale (W n) (L n)) atTop (𝓝 0))
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B)
    (k : ℕ) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ bulk δ,
      (∫ x, |h.density n a k x - ginibreFactorialDensity x|
        ∂windowTupleMeasure (volume.restrict B) k) < ε := by
  obtain ⟨R',hR'⟩ := hBound.subset_closedBall (0:ℂ)
  let R := max R' 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hSub : B ⊆ closedBall 0 R := hR'.trans (closedBall_subset_closedBall (le_max_left _ _))
  let K := windowTupleSet (closedBall (0:ℂ) R) k
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (continuous_squaredVandermonde k).continuousOn
  obtain ⟨C,hC,hEstimate⟩ := h.estimate k hk R hR
  let σ : Measure ℂ := volume.restrict B
  let ψ := windowTupleMeasure σ k
  have hBfin : (volume : Measure ℂ) B ≠ ⊤ := ne_top_of_le_ne_top
    (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne (measure_mono hSub)
  let _ : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr hBfin
  let _ : IsFiniteMeasure ψ := inferInstanceAs (IsFiniteMeasure (Measure.pi (fun _ : Fin k ↦ σ)))
  have hT : Tendsto (fun n ↦ (C*(max M 0)*ψ.real univ) * ginibreCorrelationErrorScale (W n) (L n))
      atTop (𝓝 0) := by simpa only [mul_zero] using hScale.const_mul _
  filter_upwards [hEstimate,hT.eventually (gt_mem_nhds hε)] with n hn hSmall a ha
  let c := C*ginibreCorrelationErrorScale (W n) (L n)*(max M 0)
  have hc₀ : 0 ≤ C*ginibreCorrelationErrorScale (W n) (L n) :=
    mul_nonneg hC (by unfold ginibreCorrelationErrorScale ginibreUnfoldingScale; positivity)
  have hMem : ∀ᵐ x ∂ψ, x ∈ windowTupleSet B k := by
    change ∀ᵐ x ∂windowTupleMeasure (volume.restrict B) k, x ∈ windowTupleSet B k
    rw [windowTupleMeasure_restrict_volume]
    exact ae_restrict_mem (measurableSet_windowTupleSet hB k)
  have hPt : ∀ᵐ x ∂ψ, |h.density n a k x - ginibreFactorialDensity x| ≤ c := by
    filter_upwards [hMem] with x hx
    have hKx : x ∈ K := fun i hi ↦ hSub (hx i hi)
    have hV : squaredVandermonde x ≤ max M 0 := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ squaredVandermonde x from sq_nonneg _)] using
        (hM x hKx).trans (le_max_left _ _)
    have hx' (i : Fin k) : ‖x i‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hKx i (mem_univ _)
    exact (hn a ha x hx').trans (mul_le_mul_of_nonneg_left hV hc₀)
  have hMono := integral_mono_of_nonneg
    (Eventually.of_forall fun x : Fin k → ℂ ↦ abs_nonneg (h.density n a k x - ginibreFactorialDensity x))
    (integrable_const (μ := ψ) c) hPt
  rw [integral_const,smul_eq_mul] at hMono
  exact hMono.trans_lt (hSmall.trans_eq' (by dsimp [c]; ring))

set_option maxHeartbeats 2300000 in
theorem eventually_uniform_ringGinibreWindowTests_of_correlationData
    {W L : ℕ → ℕ} {δ : ℝ} (h : RingGinibreCorrelationData W L δ)
    (hScale : Tendsto (fun n ↦ ginibreCorrelationErrorScale (W n) (L n)) atTop (𝓝 0))
    {G : ProbabilityMeasure PlanarVagueMeasure} (hG : HasGinibreWindowLaws G)
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ bulk δ, ∀ f : PlanarVagueMeasure → ℝ, Measurable f →
      (∀ p, 0 ≤ f p ∧ f p ≤ 1) →
      |(∫ p : PlanarVagueMeasure, f (p.restrict B) ∂scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
          (ginibreUnfoldingScale (W n) (L n)) a) -
        (∫ p : PlanarVagueMeasure, f (p.restrict B) ∂(G : Measure PlanarVagueMeasure))| < ε := by
  let σ : Measure ℂ := volume.restrict B
  obtain ⟨R,hR⟩ := hBound.subset_closedBall (0:ℂ)
  let _ : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne (measure_mono hR))
  let μ (n : ℕ) (a : ℂ) :=
    bandWindowStateLaw (matrixLaw (W n) (L n)) (ginibreUnfoldingScale (W n) (L n)) a B
  let _ : ∀ n a, IsProbabilityMeasure (μ n a) := fun n a ↦
    bandWindowStateLaw_isProbabilityMeasure (matrixLaw (W n) (L n)) _ a hB
  obtain ⟨P,hP,hPD⟩ := hG B hB hBound
  have hD (k : ℕ) (hk : 0 < k) : ∀ᶠ n in atTop, ∀ a ∈ bulk δ,
      HasWindowFactorialDensityAt (μ n a) σ k (h.density n a k) := by
    filter_upwards [h.factorial_density k hk] with n hn a ha
    obtain ⟨hM,h₀,hD⟩ := hn a ha
    exact bandWindowStateLaw_hasWindowFactorialDensityAt_of_withDensity _ _ a hB _ hM h₀ hD
  filter_upwards [eventually_uniform_ginibreWindowTests_of_factorialDensities σ μ P h.density hD hPD
    (fun k hk ε hε ↦ h.eventually_integral_abs_density_defect_lt hScale hB hBound k hk hε) hε]
    with n hn a ha f hf hf₀
  have hObs := hn a ha f hf hf₀
  let A (X : BandMatrix (W n) (L n)) := PlanarVagueMeasure.ofFinite
    (fun j ↦ (ginibreUnfoldingScale (W n) (L n):ℂ)*(orderedEigenvalues X j-a))
  have hA : Measurable A := PlanarVagueMeasure.continuous_ofFinite.measurable.comp
    (measurable_scaledBandEigenvalues _ a)
  have hS := FinitePlanarPoisson.continuous_configuration.measurable
  have hRest := PlanarVagueMeasure.measurable_restrict hB
  rw [← integral_map hS.aemeasurable hf.aestronglyMeasurable,
    ← integral_map hS.aemeasurable hf.aestronglyMeasurable] at hObs
  have hEq : (μ n a).map FinitePlanarPoisson.configuration =
      (matrixLaw (W n) (L n)).map (fun X ↦ (A X).restrict B) :=
    bandWindowStateLaw_map_configuration _ _ _ hB
  rw [hEq,hP] at hObs
  change |(∫ p, f (p.restrict B) ∂(matrixLaw (W n) (L n)).map A) -
    (∫ p, f (p.restrict B) ∂(G : Measure PlanarVagueMeasure))| < ε
  rw [← integral_map hRest.aemeasurable hf.aestronglyMeasurable,
    ← integral_map hRest.aemeasurable hf.aestronglyMeasurable,
    Measure.map_map hRest hA]
  exact hObs

end NHBandPoisson
