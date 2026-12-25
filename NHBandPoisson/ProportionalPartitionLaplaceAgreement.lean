module

public import NHBandPoisson.ProportionalPartitionDiskAgreement

/-! On the same periodic matrix sample, the parent spectrum and the
superposed cut spectra have the same limiting Laplace observables. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology CompactlySupported BigOperators

namespace NHBandPoisson

open PlanarVagueMeasure

variable {I : Type*} [Fintype I] {W L : ℕ}

theorem OpenPathPartition.superpose_labeledLeafConfiguration_ring
    (P : OpenPathPartition L) (e : I ≃ P.Leaf) (s : ℝ) (z : ℂ) (A : BandMatrix W L) :
    superpose (P.labeledLeafConfiguration e s z (cutPeriodicWrap A))=
      ofFinite (P.unfoldedRingLeafEigenvalues s z A) := by
  apply ext_measure
  change (∑ i,∑ j,Measure.dirac ((s:ℂ)*(orderedEigenvalues (P.leafMatrix (cutPeriodicWrap A) (e i)) j-z)))=
    ∑ j,Measure.dirac (P.unfoldedRingLeafEigenvalues s z A j)
  rw [Fintype.sum_sigma]
  exact e.sum_comp (fun l ↦ ∑ j,Measure.dirac (P.unfoldedRingLeafEigenvalues s z A ⟨l,j⟩))

set_option maxHeartbeats 1800000 in
theorem tendsto_integral_abs_ringPartitionLaplaceDifference
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ → ℕ) (P : ∀ n,OpenPathPartition (L n))
    (e : ∀ n,I ≃ (P n).Leaf) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (p : I → Ioi (0:ℝ))
    (hP : ∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ)))
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) (f : PlanarLaplaceTest) :
    Tendsto (fun n ↦
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      ∫ A : BandMatrix (W n) (L n),
        |(laplace (ofFinite (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z n))) f:ℝ)-
          (laplace (superpose ((P n).labeledLeafConfiguration (e n) s (z n) (cutPeriodicWrap A))) f:ℝ)|
          ∂matrixLaw (W n) (L n)) atTop (𝓝 0) := by
  obtain ⟨c,hc,hν⟩ := hLower δ hδ hδ'
  let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  let Ω n := BandMatrix (W n) (L n)
  let μ (n : ℕ) : Measure (Ω n) := matrixLaw (W n) (L n)
  let X (n : ℕ) (A : Ω n) j := (s n:ℂ)*(orderedEigenvalues A j-z n)
  let Y (n : ℕ) (A : Ω n) := (P n).unfoldedRingLeafEigenvalues (s n) (z n) A
  have hX n : Measurable (X n) := measurable_unfoldedRingEigenvalues (s n) (z n)
  have hY n : Measurable (Y n) := (P n).measurable_unfoldedRingLeafEigenvalues (s n) (z n)
  have hDiff R (hR : 0<R) r (hr : 0<r) (ε : ℝ) (hε : 0<ε) :
      ∀ᶠ n in atTop,∀ u : ℂ,‖u‖≤R →
        (∫ A,|configurationDiskCount (X n A) u r-configurationDiskCount (Y n A) u r| ∂μ n)≤ε := by
    filter_upwards [eventually_proportionalPartition_diskCounts_close hδ hδ' hc W L P e hW hL hN hScale
      hν p hP R r hR hr hε] with n hn u hu
    exact hn (z n) (hz n) u hu
  have hBounds := (bulkGrowingWindowMeanUpper_ring_and_open_of_bulkLower hLower).1
  obtain ⟨C,hC,b,hb,hMean⟩ := hBounds δ hδ hδ' W L hW hL hN hScale
  have hMass R (hR : 0<R) : ∃ M≥0,∀ᶠ n in atTop,
      (∫ A,configurationDiskCount (X n A) 0 R+configurationDiskCount (Y n A) 0 R ∂μ n)≤M := by
    let V := volume.real (ball (0:ℂ) R)
    have hθ : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R+1)) atTop (𝓝 0) := by
      unfold poissonObservationErrorScale
      simpa only [Real.sqrt_zero,mul_zero] using
        (hScale.sqrt.sqrt.const_mul ((1+(R+1))^2*Real.sqrt (1+(R+1))))
    refine ⟨2*C*V+1,by unfold V; positivity,?_⟩
    filter_upwards [hMean,(tendsto_order.mp hθ).2 b hb,hDiff R hR R hR 1 zero_lt_one] with n hMn hSmall hDn
    let F (A : Ω n) := configurationDiskCount (X n A) 0 R
    let G (A : Ω n) := configurationDiskCount (Y n A) 0 R
    have hF : Integrable F (μ n) := integrable_configurationDiskCount (μ n) (hX n) 0 R
    have hG : Integrable G (μ n) := integrable_configurationDiskCount (μ n) (hY n) 0 R
    have hY := hDn (0:ℂ) (by simpa using hR.le)
    have hXbd : (∫ A,F A ∂μ n)≤C*V := by
      have h := hMn R hR hSmall.le (z n) (hz n) (ball 0 R) measurableSet_ball ball_subset_closedBall
      have he A : F A=(scaledBandWindowCount (s n) (z n) (ball 0 R) A:ℝ) :=
        (scaledBandWindowCount_cast_eq_sum (s n) (z n) _ A).symm
      simp_rw [he]
      exact h
    change (∫ A,F A+G A ∂μ n)≤_
    have hAbs : Integrable (fun A ↦ |F A-G A|) (μ n) := (hF.sub hG).abs
    have hBound : (∫ A,F A+G A ∂μ n)≤∫ A,2*F A+|F A-G A| ∂μ n := by
      apply integral_mono (hF.add hG) ((hF.const_mul 2).add hAbs)
      intro A
      change F A+G A≤2*F A+|F A-G A|
      linarith only [neg_le_abs (F A-G A)]
    rw [integral_add (hF.const_mul 2) hAbs,integral_const_mul] at hBound
    exact hBound.trans (by linarith only [hXbd,show (∫ A,|F A-G A| ∂μ n)≤1 from hY])
  have hMain := tendsto_integral_abs_configurationFunction_sub_zero μ X Y hX hY hMass hDiff
    f.val.continuous f.val.hasCompactSupport f.property (fun a ↦ Real.exp (-a))
    (fun _ _ ha hb ↦ abs_exp_neg_sub_exp_neg_le ha hb)
    (fun n ↦ integrable_configurationLaplace (μ n) (hX n) f.val.continuous.measurable f.property)
    (fun n ↦ integrable_configurationLaplace (μ n) (hY n) f.val.continuous.measurable f.property)
  refine hMain.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  apply integral_congr_ae
  apply ae_of_all
  intro A
  change |Real.exp (-(∑ j,f.val (X n A j)))-Real.exp (-(∑ j,f.val (Y n A j)))|=
    |(laplace (ofFinite (X n A)) f:ℝ)-
      (laplace (superpose ((P n).labeledLeafConfiguration (e n) (s n) (z n) (cutPeriodicWrap A))) f:ℝ)|
  rw [(P n).superpose_labeledLeafConfiguration_ring (e n),show
    (laplace (ofFinite (X n A)) f:ℝ)=Real.exp (-(∑ j,f.val (X n A j))) by
      change Real.exp (-testIntegral f.val (ofFinite (X n A)))=_
      rw [testIntegral_ofFinite],
    show (laplace (ofFinite (Y n A)) f:ℝ)=Real.exp (-(∑ j,f.val (Y n A j))) by
      change Real.exp (-testIntegral f.val (ofFinite (Y n A)))=_
      rw [testIntegral_ofFinite]]

end NHBandPoisson
