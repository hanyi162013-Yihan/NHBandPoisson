module

public import NHBandPoisson.CrossoverBulkMovingClippedSection
public import NHBandPoisson.CrossoverBulkClippedMarginalTransfer
public import NHBandPoisson.CrossoverBulkMovingHardAngular
public import NHBandPoisson.CrossoverBulkMovingPositiveProbability

/-! The exact heat and positive references supply the marginal
convergence estimates for the moving Schur source tests. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Y[" l "]" => J[l]→G
local notation "E[" l "]" => (J[l]→M)×(Y[l]×(Fin l→X))

set_option maxHeartbeats 9700000 in
theorem CrossoverBulkCompactChartData.exists_crossoverBulkMovingClippedReference_errors
    {δ τ εU : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ) (hεU : 0<εU)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (d : ℕ→F→ℂ) (d₀ : F→ℂ) (hd : Tendsto d atTop (𝓝 d₀))
    (hDt : ∀ n,(diagonal (d n)).trace=0) (hD₀ : (diagonal d₀).trace=0)
    (ζ : G→M) (hζ : Measurable ζ) (Z : ∀ n,Y[l n]→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (hChart : CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) εU ζ Z)
    (b : ℕ→ℝ) (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0)) :
    let q n := ‖a n‖^2
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let ν n := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
      (crossoverBulkHardAngularLikelihood εU (t n) (W n) (q n) ζ (Z n))
    let γ n (v : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n v)
    let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    ∃ ε₀>0,∀ ε>0,ε≤ε₀ →
      let κ n := (ginibreFrameHierarchicalLaw (l n) (q n) (W n:ℝ) (hK n) (k+1)).withDensity
        (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n))
      ∀ (μ : ∀ n,Measure (J[l n]→M)) {C R : ℝ≥0∞}, C≠⊤ → R≠⊤ →
      (∀ᶠ n in atTop,(μ n) univ*(ν n) univ≤C ∧ (μ n) univ*(κ n) univ≤R) →
      ∀ (u : G),
      let ρ n := (μ n).prod ((ν n).prod (κ n))
      let Cut n := crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ u) (Z n) (b n)
      let U n (d : F→ℂ) (y : Y[l n]) :=
        Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n)
          (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y) 0 i.val))
      let P n (T : M) (v : Fin (l n)→X) :=
        crossoverSourcePositiveShiftedExponent (W n) (a n) T (x n v)
      (∀ e>0,Tendsto (fun n ↦ ρ n {v : E[l n] | v∈Cut n ∧ e<‖U n (d n) v.2.1-U n d₀ v.2.1‖})
        atTop (𝓝 0)) ∧
      ∀ (T : ℕ→M) (T₀ : M),Tendsto T atTop (𝓝 T₀) → (∀ n,(T n).trace=0) → T₀.trace=0 →
        ∀ e>0,Tendsto (fun n ↦ ρ n {v : E[l n] | v∈Cut n ∧ e < |P n (T n) v.2.2-P n T₀ v.2.2|})
          atTop (𝓝 0) := by
  intro q t ν γ x hK
  have hq n : q n∈Icc (0:ℝ) (1-δ) := ⟨sq_nonneg _,by unfold q; linarith only [hBulk n]⟩
  have hq₀ : ‖a₀‖^2<1 := by linarith only [hA,hδ]
  have ht n : 0<t n := crossoverBulkCompactHeatStep_pos (Nat.cast_pos.mpr (hW n))
    ((hq n).2.trans_lt (sub_lt_self _ hδ))
  let ν₀ n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
  let : ∀ n,IsProbabilityMeasure (ν₀ n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let : ∀ n,SFinite (ν n) := fun _ ↦ Measure.withDensity.instSFinite
  obtain ⟨ε₀,hε₀,hP⟩ := exists_tendsto_measure_crossoverBulkClippedPositiveSource_moving_all_sources
    a (sq_nonneg ‖a₀‖) hδ hδ₁ (fun n ↦ (hq n).2) (ha.norm.pow 2) l W hl hW hWide hτ hRatio hK b hb₀ hb
  obtain ⟨e₀,he₀,heU,K,hK₀,hAngular⟩ := hChart.exists_eventually_bulkMovingHardAngularMoment hδ hδ₁ hτ
    a a₀ ha hA hBulk l hl (fun n ↦ (W n:ℝ)) (fun n ↦ Nat.cast_pos.mpr (hW n)) hWide hRatio
    d d₀ hd hDt hD₀ 1 ζ hζ Z hZ hεU
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε hε' κ μ C R hC hR hMass u ρ Cut U P
  let : ∀ n,SFinite (κ n) := fun _ ↦ Measure.withDensity.instSFinite
  refine ⟨?_,?_⟩
  · let S (n : ℕ) : Set Y[l n] := crossoverRetainedAngularChart e₀
    have hS n : MeasurableSet (S n) := measurableSet_crossoverRetainedAngularChart e₀
    have hU n (d : F→ℂ) : Measurable (U n d) :=
      Complex.continuous_exp.measurable.comp ((measurable_crossoverSchurShiftedRadialExponent
        (a n) d (W n)).comp (measurable_pi_iff.mpr fun i ↦ measurable_const.mul
          ((measurable_ginibreGroupIntervalProduct _ 0 i.val).comp
            (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)))))
    have hSupp n : ∀ᵐ y ∂ν n,y∈crossoverRetainedAngularChart εU := by
      let S₀ : Set Y[l n] := crossoverRetainedAngularChart εU
      have hS₀ : MeasurableSet S₀ := measurableSet_crossoverRetainedAngularChart εU
      rw [ae_iff]
      change ((ν₀ n).withDensity (crossoverBulkHardAngularLikelihood εU (t n) (W n) (q n) ζ (Z n))) S₀ᶜ=0
      rw [withDensity_apply _ hS₀.compl]
      refine setLIntegral_eq_zero hS₀.compl (fun y hy ↦ ?_)
      unfold crossoverBulkHardAngularLikelihood
      rw [indicator_of_notMem (show y∉crossoverRetainedAngularChart εU from hy),ENNReal.ofReal_zero]
      rfl
    have hOn : ∀ᶠ n in atTop,∀ᵐ v ∂ρ n,v∈Cut n → v.2.1∈S n := by
      filter_upwards [eventually_crossoverBulkRetained_heatSteps_lt l (sub_nonneg.mpr hδ₁)
        (sub_lt_self _ hδ) he₀ q hq ζ Z hChart b hb] with n hn
      have hPr : ∀ᵐ v : E[l n] ∂ρ n,v.2.1∈crossoverRetainedAngularChart εU :=
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae (hSupp n)
      exact hPr.mono fun v hv hc ↦ hn u v hc hv
    have hMean : Tendsto (fun n ↦ ∫⁻ y in S n,‖U n (d n) y-U n d₀ y‖ₑ ∂ν n)
        atTop (𝓝 0) := by
      let D n := ENNReal.ofReal (3*‖d n-d₀‖)*K
      have hD : Tendsto D atTop (𝓝 0) := by
        have hDiff := tendsto_iff_norm_sub_tendsto_zero.mp hd
        have h := (ENNReal.tendsto_ofReal (hDiff.const_mul 3))
        rw [mul_zero,ENNReal.ofReal_zero] at h
        simpa only [D,zero_mul] using ENNReal.Tendsto.mul_const h (Or.inr hK₀)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
        (.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [hAngular e₀ he₀ le_rfl] with n hn
      have hRef : ((ν₀ n).withDensity (crossoverBulkHardAngularLikelihood e₀ (t n) (W n) (q n) ζ (Z n))) =
          (ν n).restrict (S n) :=
        withDensity_crossoverBulkHardAngularLikelihood_eq_restrict heU _ _ _ ζ (Z n) (ν₀ n)
      rw [← hRef]
      simpa only [pow_one,D] using hn u
    exact tendsto_measure_crossoverBulkRetainedAngularMarginal_sub l u Z b μ ν κ hR
      (hMass.mono fun _ h ↦ h.2) S hS (fun n ↦ U n (d n)) (fun n ↦ U n d₀)
      (fun n ↦ hU n _) (fun n ↦ hU n _) hOn hMean
  · intro T T₀ hT hTt hT₀
    exact tendsto_measure_crossoverBulkRetainedPositiveMarginal_sub l u Z b hb μ ν κ hC
      (hMass.mono fun _ h ↦ h.1) (fun n ↦ P n (T n)) (fun n ↦ P n T₀)
      (hP ε hε hε' T T₀ hT hTt hT₀)

end NHBandPoisson
