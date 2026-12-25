module

public import NHBandPoisson.BulkDensityAtOrigin
public import NHBandPoisson.RingLaplaceDilation
public import NHBandPoisson.PoissonPointProcessLimit

/-! Near the origin the point process can be unfolded at the explicit
scale `sqrt(N / π)` from the paragraph following Theorem 1.4. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators CompactlySupported Topology

namespace NHBandPoisson

set_option maxHeartbeats 1900000 in
theorem poisson_explicitOriginScale_pointProcess_of_bulkLower
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (hLower : ∃ c>0, ∀ W : ℕ, 1≤W → ∀ z∈bulk δ, c≤bulkMeanDensityLimit W z)
    (W L : ℕ → ℕ) (z : ℕ → ℂ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hz : ∀ n,z n∈bulk δ) (hWide : Tendsto W atTop atTop)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hBandwidth : Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    (hCenter : Tendsto (fun n ↦ ‖z n‖*(W n:ℝ)*Real.sqrt (Real.log (2*(W n:ℝ)))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)/Real.pi)) (z n)) atTop (𝓝 unitPlanarPoissonLaw) := by
  obtain ⟨c,hc,hPos⟩ := hLower
  obtain ⟨C,hC,B,hB,D,hD,M,hUpper,hOpen,hMultiple⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  let ν (n : ℕ) := bulkMeanDensityLimit (W n) (z n)
  let N (n : ℕ) := (((W n*L n:ℕ):ℝ))
  let s (n : ℕ) := Real.sqrt (N n*ν n)
  let r (n : ℕ) := Real.sqrt ((1/Real.pi)/ν n)
  have hν (n : ℕ) : 0<ν n := hc.trans_le (hPos _ (hW n) _ (hz n))
  have hDensity := tendsto_bulkMeanDensityLimit_near_zero W z hWide hCenter
  have hr : Tendsto r atTop (𝓝 1) := by
    have hπ : (1:ℝ)/Real.pi≠0 := by positivity
    have hD' := (tendsto_const_nhds (x := (1:ℝ)/Real.pi)).div hDensity hπ
    have hDiv : Tendsto (fun n ↦ ((1:ℝ)/Real.pi)/ν n) atTop (𝓝 1) := by
      change Tendsto ((fun _ : ℕ ↦ (1:ℝ)/Real.pi)/ν) atTop (𝓝 1)
      simpa only [div_self hπ] using hD' 
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hDiv
  have hEq (n : ℕ) : r n*s n=Real.sqrt (N n/Real.pi) := by
    unfold r s
    rw [← Real.sqrt_mul (div_nonneg (one_div_pos.mpr Real.pi_pos).le (hν n).le)]
    congr 1
    field_simp [(hν n).ne']
  have hMean (b : ℂ → ℝ) (hb : Continuous b) (hbC : HasCompactSupport b)
      (hb₀ : ∀ w,0≤b w) (hb₁ : ∀ w,b w≤1) :
      ∃ U>0, ∀ᶠ n in atTop,
        (∫ A : BandMatrix (W n) (L n),∑ j,b ((s n:ℂ)*(orderedEigenvalues A j-z n))
          ∂matrixLaw (W n) (L n))≤U := by
    let I := ∫ w : ℂ,b w
    have hI : 0≤I := integral_nonneg hb₀
    have h := poisson_unfoldedRingTest_tendsto hδ hδ' hc hC hB
      (fun w hw u hu ↦ hPos _ (by omega) _ hu) hUpper W L z hz hW hL hN hBandwidth hb hbC hb₀ hb₁
    refine ⟨I+1, by positivity,?_⟩
    exact ((tendsto_order.mp h).2 (I+1) (by linarith)).mono fun _ ht ↦ ht.le
  apply PlanarVagueMeasure.tendsto_of_laplace unitPlanarPoissonLaw_innerRegular
  intro f
  simp_rw [integral_scaledBandSpectralPointProcessLaw_laplace,integral_unitPlanarPoissonLaw_laplace]
  let g : ℂ → ℝ := f.val
  change Tendsto (fun n ↦ ∫ A : BandMatrix (W n) (L n),
    Real.exp (-∑ j, g ((Real.sqrt (N n/Real.pi):ℂ)*(orderedEigenvalues A j-z n)))
      ∂matrixLaw (W n) (L n)) atTop (𝓝 (unitPlanarPoissonLaplace g))
  have hP := poisson_ringSpectralLaplace_tendsto_of_density_and_multipleHits (f := g) hδ hδ'
    hc hC hD hB (fun w hw u hu ↦ hPos _ (by omega) _ hu) hUpper hOpen hMultiple W L z hz hW hL hN hBandwidth
    f.val.continuous f.val.hasCompactSupport f.property
  have hGap := tendsto_ringLaplace_dilation_gap W L z s r hr hMean (f := g)
    f.val.continuous f.val.hasCompactSupport f.property
  simp_rw [hEq] at hGap
  unfold ringSpectralLaplace at hP
  have h := hGap.add hP
  simpa only [sub_add_cancel,zero_add,N,s,ν] using h

end NHBandPoisson
