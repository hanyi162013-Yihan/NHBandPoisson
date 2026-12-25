module

public import NHBandPoisson.PhysicalLocationWholeSpectrumLaw
public import NHBandPoisson.LaplaceProductLaw
public import NHBandPoisson.LocallyFiniteVagueSecondCountable

/-! The maximizer-marked and barycenter-marked spectra, measured on
the same matrices, converge jointly to the same marked process. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric Topology
open scoped Topology NNReal CompactlySupported

namespace NHBandPoisson

open LocallyFiniteBorelObservation

private def boundedTest (f : CompactLaplaceTest OrientedBarycenterPoint) :
    FiniteBorelObservation.Test OrientedBarycenterPoint :=
  f.val.toBoundedContinuousFunction.comp Real.toNNReal Real.lipschitzWith_toNNReal

private theorem coe_boundedTest (f : CompactLaplaceTest OrientedBarycenterPoint)
    (p : OrientedBarycenterPoint) : (boundedTest f p:ℝ)=f.val p :=
  Real.coe_toNNReal _ (f.property p)

private theorem laplace_finite_eq (f : CompactLaplaceTest OrientedBarycenterPoint)
    (p : BarycenterObservation) :
    (laplace (finite p) f:ℝ)=(FiniteBorelObservation.laplace p (boundedTest f):ℝ) := by
  rw [FiniteBorelObservation.laplace_coe_eq_exp_integral]
  change Real.exp (-(∫ x,f.val x ∂(p.finiteMeasure:Measure _)))=_
  simp_rw [coe_boundedTest]

theorem tendsto_integral_abs_wholeLocationLaplace_gap
    (hMax : BulkPeriodicEigenvectorMaximizersAgree)
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ) (f : CompactLaplaceTest OrientedBarycenterPoint) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ ∫ A,|(laplace (wholePeriodicMaximizerObservation (s n) (z n) A) f:ℝ)-
      (laplace (wholePeriodicBarycenterObservation (s n) (z n) A) f:ℝ)| ∂matrixLaw (W n) (L n))
      atTop (𝓝 0) := by
  intro s
  obtain ⟨k,hk⟩ := exists_nat_spectral_bound_on_tsupport f.val
  let B := ball (0:ℂ) k
  have hOut (p : OrientedBarycenterPoint) (hp : p.2.1∉B) : f.val p=0 := by
    have hp' : (k:ℝ)≤‖p.2.1‖ := by simpa [B,mem_ball,dist_zero_right,not_lt] using hp
    exact hk p.1 p.2.1 p.2.2 hp'
  have hAbs := tendsto_integral_abs_maximizerLaplace_sub_barycenter hMax hMean
    hδ hδ' W L hW hL hN hScale z hz (B:=B) measurableSet_ball isBounded_ball (boundedTest f)
  apply hAbs.congr
  intro n
  apply integral_congr_ae
  exact ae_of_all _ fun A ↦ by
    have hBary :
        (laplace (wholePeriodicBarycenterObservation (s n) (z n) A) f:ℝ)=
          (FiniteBorelObservation.laplace (periodicBarycenterObservation (s n) (z n) B A) (boundedTest f):ℝ) := by
      rw [← laplace_finite_eq]
      change Real.exp (-testIntegral f.val (wholeOrientedObservation
        (periodicBarycenterAtoms (s n) (z n) A)))=_
      rw [testIntegral_wholeOrientedObservation_eq_window A f.val hOut]
      rfl
    have hMax :
        (laplace (wholePeriodicMaximizerObservation (s n) (z n) A) f:ℝ)=
          (FiniteBorelObservation.laplace (periodicMaximizerObservation (s n) (z n) B A) (boundedTest f):ℝ) := by
      rw [← laplace_finite_eq]
      change Real.exp (-testIntegral f.val (wholeOrientedObservation
        (periodicMaximizerAtoms (s n) (z n) A)))=_
      rw [testIntegral_wholeOrientedObservation_eq_window A f.val hOut]
      have hEq : windowOrientedObservation B (periodicMaximizerAtoms (s n) (z n)) A=
          periodicMaximizerObservation (s n) (z n) B A := by
        unfold windowOrientedObservation periodicMaximizerObservation
        simp_rw [periodicMaximizerAtoms_spectrum_eq_barycenter]
      rw [hEq]
      rfl
    simp only [hMax,hBary]
    rfl

def diagonalWholeMarkedPoissonLaw : ProbabilityMeasure (MarkedVagueSpectrum×MarkedVagueSpectrum) :=
  wholeMarkedPoissonLaw.map (fun p ↦ (p,p))

theorem diagonalWholeMarkedPoissonLaw_innerRegular :
    (diagonalWholeMarkedPoissonLaw:Measure (MarkedVagueSpectrum×MarkedVagueSpectrum)).InnerRegularWRT IsCompact IsOpen :=
  innerRegular_probabilityMeasure_map_continuous wholeMarkedPoissonLaw (continuous_id.prodMk continuous_id)
    wholeMarkedPoissonLaw_innerRegular

def BulkPeriodicWholeLocationJointLawLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
        ((measurable_wholePeriodicBarycenterObservation (s n) (z n)).prodMk
          (measurable_wholePeriodicMaximizerObservation (s n) (z n)))) atTop (𝓝 diagonalWholeMarkedPoissonLaw)

theorem bulkPeriodicWholeLocationJointLawLimit_of_wholeLaw
    (hWhole : BulkPeriodicWholeLocationLawLimit)
    (hMax : BulkPeriodicEigenvectorMaximizersAgree)
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) :
    BulkPeriodicWholeLocationJointLawLimit := by
  intro δ hδ hδ' W L hW hL hN hScale z hz s
  let A n := wholePeriodicBarycenterObservation (W:=W n) (L:=L n) (s n) (z n)
  let M n := wholePeriodicMaximizerObservation (W:=W n) (L:=L n) (s n) (z n)
  let μ n := matrixLaw (W n) (L n)
  have hA n : Measurable (A n) := measurable_wholePeriodicBarycenterObservation (s n) (z n)
  have hM n : Measurable (M n) := measurable_wholePeriodicMaximizerObservation (s n) (z n)
  have hEmb : IsEmbedding (laplace (X:=OrientedBarycenterPoint)) :=
    ⟨isInducing_laplace,injective_laplace⟩
  apply tendsto_of_productLaplace laplace hEmb laplace_zero laplace_add diagonalWholeMarkedPoissonLaw_innerRegular
  intro f
  let U (p : MarkedVagueSpectrum) := (laplace p f.1:ℝ)
  let V (p : MarkedVagueSpectrum) := (laplace p f.2:ℝ)
  have hMeas (g : CompactLaplaceTest OrientedBarycenterPoint) :
      Measurable (fun p : MarkedVagueSpectrum ↦ (laplace p g:ℝ)) :=
    (continuous_subtype_val.comp ((continuous_apply g).comp continuous_laplace)).measurable
  let H n (a : BandMatrix (W n) (L n)) := U (A n a)*V (M n a)
  let G n (a : BandMatrix (W n) (L n)) := U (A n a)*V (A n a)
  let gap n (a : BandMatrix (W n) (L n)) := |V (M n a)-V (A n a)|
  have hH n : Measurable (H n) := ((hMeas f.1).comp (hA n)).mul ((hMeas f.2).comp (hM n))
  have hG n : Measurable (G n) := ((hMeas f.1).comp (hA n)).mul ((hMeas f.2).comp (hA n))
  have hGap n : Measurable (gap n) :=
    continuous_abs.measurable.comp (((hMeas f.2).comp (hM n)).sub ((hMeas f.2).comp (hA n)))
  have hBound (p q : MarkedVagueSpectrum) : U p*V q∈Icc (0:ℝ) 1 :=
    (productLaplace laplace (p,q) f).property
  have hD n : |(∫ a,H n a ∂μ n)-(∫ a,G n a ∂μ n)|≤∫ a,gap n a ∂μ n := by
    apply (abs_integral_sub_le_integral_abs (μ n) (hH n) (hG n)
      (fun a ↦ hBound (A n a) (M n a)) (fun a ↦ hBound (A n a) (A n a))).trans
    have hI : Integrable (gap n) (μ n) := by
      apply Integrable.of_bound (hGap n).aestronglyMeasurable 1
      exact ae_of_all _ fun a ↦ by
        change ‖|V (M n a)-V (A n a)|‖≤1
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        simpa only [sub_zero] using abs_sub_le_of_le_of_le
          (laplace (M n a) f.2).property.1 (laplace (M n a) f.2).property.2
          (laplace (A n a) f.2).property.1 (laplace (A n a) f.2).property.2
    apply integral_mono_of_nonneg (ae_of_all _ fun a ↦ abs_nonneg (H n a-G n a)) hI
    exact ae_of_all _ fun a ↦ by
      change |U (A n a)*V (M n a)-U (A n a)*V (A n a)|≤|V (M n a)-V (A n a)|
      rw [← mul_sub,abs_mul,abs_of_nonneg (laplace (A n a) f.1).property.1]
      exact mul_le_of_le_one_left (abs_nonneg _) (laplace (A n a) f.1).property.2
  have hAbs : Tendsto (fun n ↦ ∫ a,gap n a ∂μ n) atTop (𝓝 0) :=
    tendsto_integral_abs_wholeLocationLaplace_gap hMax hMean hδ hδ' W L hW hL hN hScale z hz f.2
  have hDiff : Tendsto (fun n ↦ (∫ a,H n a ∂μ n)-(∫ a,G n a ∂μ n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hAbs ε hε] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ ↦ abs_nonneg _))] at hn
    rw [Real.dist_eq,sub_zero]
    exact (hD n).trans_lt hn
  let T : C(MarkedVagueSpectrum,Icc (0:ℝ) 1) :=
    ⟨fun p ↦ laplace p (f.1+f.2),(continuous_apply _).comp continuous_laplace⟩
  let F : BoundedContinuousFunction MarkedVagueSpectrum ℝ :=
    (BoundedContinuousFunction.mkOfCompact ⟨Subtype.val,continuous_subtype_val⟩).compContinuous T
  have hF (p : MarkedVagueSpectrum) : F p=U p*V p := laplace_add p f.1 f.2
  have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (hWhole δ hδ hδ' W L hW hL hN hScale z hz).1 F
  have hEq n : (∫ p,F p ∂observationLaw (μ n) (hA n))=∫ a,G n a ∂μ n := by
    change (∫ p,F p ∂(μ n).map (A n))=_
    rw [integral_map (μ:=μ n) (hA n).aemeasurable F.continuous.aestronglyMeasurable]
    simp_rw [hF]
    rfl
  change Tendsto (fun n ↦ ∫ p,F p ∂observationLaw (μ n) (hA n)) atTop (𝓝 (∫ p,F p ∂wholeMarkedPoissonLaw)) at hT
  simp_rw [hEq] at hT
  have hSum := hDiff.add hT
  simp only [sub_add_cancel,zero_add] at hSum
  have hProd : Continuous (fun p : MarkedVagueSpectrum×MarkedVagueSpectrum ↦
      (productLaplace laplace p f:ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp
      (isEmbedding_productLaplace laplace hEmb laplace_zero).continuous)
  have hTarget : (∫ p,(productLaplace laplace p f:ℝ) ∂diagonalWholeMarkedPoissonLaw)=
      ∫ p,F p ∂wholeMarkedPoissonLaw := by
    change (∫ p,(productLaplace laplace p f:ℝ) ∂
      (wholeMarkedPoissonLaw:Measure MarkedVagueSpectrum).map (fun p ↦ (p,p)))=_
    have hDiag : Measurable (fun p : MarkedVagueSpectrum ↦ (p,p)) :=
      (continuous_id.prodMk continuous_id).measurable
    rw [integral_map (μ:=(wholeMarkedPoissonLaw:Measure MarkedVagueSpectrum))
      hDiag.aemeasurable hProd.aestronglyMeasurable]
    simp_rw [hF]
    rfl
  rw [hTarget]
  apply hSum.congr
  intro n
  change (∫ a,H n a ∂μ n)=
    ∫ p,(productLaplace laplace p f:ℝ) ∂(μ n).map (fun a ↦ (A n a,M n a))
  rw [integral_map (μ:=μ n) ((hA n).prodMk (hM n)).aemeasurable hProd.aestronglyMeasurable]
  rfl

end NHBandPoisson
