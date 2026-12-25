module

public import NHBandPoisson.VaryingDilationBorelCountLimit
public import NHBandPoisson.ProportionalOpenLeafLimits

/-! A proportional subpath has total variation convergence of its
Borel window counts at the parent unfolding. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 1600000 in
theorem tendstoUniformly_proportionalOpenBorelCounts
    (hOpen : BulkPoissonBorelWindowCountVariationLimit openMatrixLaw bulkMeanDensityLimit)
    (hMean : BulkGrowingWindowMeanUpper openMatrixLaw)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L L' : ℕ → ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hL' : ∀ n,4≤L' n) (hLe : ∀ n,L' n≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (p : Ioi (0:ℝ)) (hP : Tendsto (fun n ↦ (L' n:ℝ)/(L n:ℝ)) atTop (𝓝 (p:ℝ)))
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) {m : ℕ} {B : Fin m → Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) :
    TendstoUniformly (fun n Q ↦ (scaledBandWindowCountVectorLaw (openMatrixLaw (W n) (L' n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n) B).real Q)
      (fun Q ↦ ((proportionalPlanarPoissonLaw p : Measure PlanarVagueMeasure).map
        (planarVagueWindowCountVector B)).real Q) atTop := by
  let N n := W n*L n
  let M n := W n*L' n
  have hW₀ n : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hN₀ n : 0<N n := Nat.mul_pos (hW₀ n) ((by decide : 0<4).trans_le (hL n))
  have hM₀ n : 0<M n := Nat.mul_pos (hW₀ n) ((by decide : 0<4).trans_le (hL' n))
  have hMN n : M n≤N n := Nat.mul_le_mul_left _ (hLe n)
  have hRatio : Tendsto (fun n ↦ (M n:ℝ)/(N n:ℝ)) atTop (𝓝 (p:ℝ)) := by
    refine hP.congr' (Eventually.of_forall fun n ↦ ?_)
    have hWr : (W n:ℝ)≠0 := by exact_mod_cast (hW₀ n).ne'
    change (L' n:ℝ)/(L n:ℝ)=((W n*L' n:ℕ):ℝ)/((W n*L n:ℕ):ℝ)
    push_cast
    rw [mul_div_mul_left _ _ hWr]
  have hMAtTop := tendsto_size_atTop_of_proportion p.property hN hRatio
  have hScaleM := tendsto_poissonBandwidthRatio_of_proportion p.property hN hScale hMN hRatio
  let q (n : ℕ) : Ioi (0:ℝ) := ⟨(M n:ℝ)/(N n:ℝ),
    div_pos (by exact_mod_cast hM₀ n) (by exact_mod_cast hN₀ n)⟩
  let s n := Real.sqrt ((M n:ℝ)*bulkMeanDensityLimit (W n) (z n))
  let μ n := openMatrixLaw (W n) (L' n)
  have hD : Tendsto (fun n ↦ inverseSqrtScale (q n)) atTop (𝓝 (inverseSqrtScale p)) :=
    continuous_inverseSqrtScale.continuousAt.tendsto.comp (tendsto_subtype_rng.mpr hRatio)
  have hTV (U : Fin m → Set ℂ) (hU : ∀ i,MeasurableSet (U i)) (hUb : ∀ i,Bornology.IsBounded (U i)) :
      TendstoUniformly (fun n Q ↦ (scaledBandWindowCountVectorLaw (μ n) (s n) (z n) U).real Q)
        (fun Q ↦ (PlanarPoissonSample.borelWindowCountVectorLaw U).real Q) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hVar := hOpen δ hδ hδ' W L' hW hL' hMAtTop hScaleM m U hU hUb
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hVar ε hε] with n hn Q
    exact hn (z n,Q) ⟨hz n,mem_univ _⟩
  obtain ⟨C,hC,b,hb,hU⟩ := hMean δ hδ hδ' W L' hW hL' hMAtTop hScaleM
  have hUpper R (hR : 0<R) : ∃ C≥0,∀ᶠ n in atTop,∀ T⊆closedBall (0:ℂ) R,MeasurableSet T →
      (∫ A,(scaledBandWindowCount (s n) (z n) T A:ℝ) ∂μ n)≤C*volume.real T := by
    have hθ : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (M n) (R+1)) atTop (𝓝 0) := by
      unfold poissonObservationErrorScale
      simpa only [Real.sqrt_zero,mul_zero] using
        (hScaleM.sqrt.sqrt.const_mul ((1+(R+1))^2*Real.sqrt (1+(R+1))))
    refine ⟨C,hC,?_⟩
    filter_upwards [hU,(tendsto_order.mp hθ).2 b hb] with n hn hSmall T hT hTm
    exact hn R hR hSmall.le (z n) (hz n) T hTm hT
  have h := tendstoUniformly_dilatedBandWindowCounts μ s z hD hB hBb hTV hUpper
  have hs n : (inverseSqrtScale (q n):ℝ)*s n=
      Real.sqrt ((N n:ℝ)*bulkMeanDensityLimit (W n) (z n)) :=
    inverseSqrtScale_mul_sqrt_of_proportion (hN₀ n) (hM₀ n) _
  simp_rw [hs] at h
  exact h

end NHBandPoisson
