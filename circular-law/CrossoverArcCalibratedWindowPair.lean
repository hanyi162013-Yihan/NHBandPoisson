module

public import CrossoverArcWindowCircleCalibration
public import NHBandPoisson.CrossoverArcDensityPairLimit
public import NHBandPoisson.CrossoverArcRootSumJensen

/-! The calibrated circle envelope gives the paper's window factorial
moment bound once the zero-mark window intensity is identified. -/

@[expose] public noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace NHBandPoisson

theorem crossoverArcIntervalWindowCompanionMoment_zero_eq_mass {l : ℕ}
    (k : ℕ) (d : unitInterval) (a : Fin (l+1)→ℂ) {D : Set ℂ} (hD : MeasurableSet D) :
    crossoverArcIntervalWindowCompanionMoment k 0 d a D =
      crossoverRingArcWindowRootMeasure (W:=1+k) (crossoverArcDiscreteInterval l d) a
        (crossoverArcIntervalMicroscopicScale l k : ℂ) D univ := by
  rw [← lintegral_one,lintegral_crossoverRingArcWindowRootMeasure _ _ _ hD _ measurable_const]
  unfold crossoverArcIntervalWindowCompanionMoment
  dsimp only
  apply lintegral_congr
  intro X
  apply tsum_congr
  intro root
  have hRoot := eval_zero_crossoverArcPinnedCompanionPolynomial _ _ root.property.2
  have h (z : ℂ) : ((Prod.snd : BandMatrix (1+k) (l+1) × ℂ→ℂ) ⁻¹' D).indicator
      (fun _ ↦ (1:ℝ≥0∞)) (X,z)=D.indicator (fun _ ↦ (1:ℝ≥0∞)) z := by
    by_cases hz : z∈D <;> simp [hz]
  rw [h]
  simp [crossoverRingArcGaugedCompanionMark,hRoot]

theorem crossoverArcIntervalWindowCompanionMoment_zero_eq_count {l : ℕ}
    (k : ℕ) (d : unitInterval) (a : Fin (l+1)→ℂ) {D : Set ℂ} (hD : MeasurableSet D) :
    crossoverArcIntervalWindowCompanionMoment k 0 d a D =
      ∫⁻ X : BandMatrix (1+k) (l+1),
        (crossoverArcWindowEquationCount (crossoverArcDiscreteInterval l d) X a
          (crossoverArcIntervalMicroscopicScale l k : ℂ) D:ℝ≥0∞) ∂matrixLaw (1+k) (l+1) := by
  rw [crossoverArcIntervalWindowCompanionMoment_zero_eq_mass k d a hD]
  have hε : (crossoverArcIntervalMicroscopicScale l k : ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (by unfold crossoverArcIntervalMicroscopicScale; positivity)
  exact crossoverRingArcWindowRootMeasure_mass_eq_expectedCount (by omega : 0<1+k) _ _ hε hD

set_option maxHeartbeats 1800000 in
theorem eventually_crossoverArcIntervalWindowFactorial_le_shortArc
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (hd : 0<(d:ℝ)) (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ}
    (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) {D : Set ℂ} (hD : IsCompact D)
    (hVol : 0<(volume D).toReal) {δ : ℝ} (hδ : 0<δ) (hDiam : ∀ u∈D,∀ v∈D,‖v-u‖≤δ)
    (hMass : Tendsto (fun n ↦ crossoverArcIntervalWindowCompanionMoment (k n) 0 d (a n) D) atTop
      (𝓝 (ENNReal.ofReal ((d:ℝ)*(volume D).toReal/Real.pi)))) :
    ∀ η>0,∀ᶠ n in atTop,
      let N (X : BandMatrix (1+k n) (l n+1)) := crossoverArcWindowEquationCount
        (crossoverArcDiscreteInterval (l n) d) X (a n) (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) D
      (∫⁻ X,((N X*(N X-1):ℕ):ℝ≥0∞) ∂matrixLaw (1+k n) (l n+1)) ≤
        ENNReal.ofReal ((2*(volume D).toReal*δ^2/(Real.pi*Real.log 2))*d*(d+(3*τ/2)*d^2/6)+η) := by
  intro η hη
  let v := (volume D).toReal
  let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
  let P₀ := (d:ℝ)*v/Real.pi
  let C₀ := P₀*Real.exp (4*δ^2*(d+S*d^2/6))
  let P n := (crossoverArcIntervalWindowCompanionMoment (k n) 0 d (a n) D).toReal
  have hP₀ : 0<P₀ := div_pos (mul_pos hd hVol) Real.pi_pos
  have hC₀ : 0<C₀ := mul_pos hP₀ (Real.exp_pos _)
  have hP : Tendsto P atTop (𝓝 P₀) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hMass
    change Tendsto P atTop (𝓝 (ENNReal.ofReal P₀).toReal) at h
    rwa [ENNReal.toReal_ofReal hP₀.le] at h
  have hEq := crossoverArcWindowJensenValue_eq_paperBound (T:=(S:ℝ)) (δ:=δ) hd hVol
  let f (C : ℝ) := P₀*(Real.log (C/P₀)/(2*Real.log 2))
  have hf : ContinuousAt f C₀ := by
    unfold f
    exact (ContinuousAt.div_const (ContinuousAt.log (continuous_id.continuousAt.div_const P₀)
      (div_pos hC₀ hP₀).ne') _).const_mul P₀
  have hNear : ∀ᶠ C in 𝓝[>] C₀,f C<f C₀+η/2 :=
    (hf.tendsto.eventually_lt_const (lt_add_of_pos_right _ (half_pos hη))).filter_mono nhdsWithin_le_nhds
  have hAbove : ∀ᶠ C in 𝓝[>] C₀,C₀<C := self_mem_nhdsWithin
  obtain ⟨C,hC,hF⟩ := (hAbove.and hNear).exists
  have hCpos : 0<C := hC₀.trans hC
  have hS : 0<S := by change 0<3*τ/2; positivity
  have ht : 0<S⁻¹ := inv_pos.mpr hS
  have hM := (crossoverArcShortArcSecondMoment_bounds (continuous_crossoverArcCircleHeatValue ht)
    (crossoverArcCircleHeatValue_nonneg _) (crossoverArcCircleHeatValue_periodic _)
    (integral_crossoverArcCircleHeatValue ht) hd d.property.2 S.coe_nonneg (sq_nonneg (2*δ))).2
  have hC' : ENNReal.ofReal (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹)
      S d ((2*δ)^2)/Real.pi)<ENNReal.ofReal (C/v) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (div_pos hCpos hVol)).mpr
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right hM Real.pi_pos.le)
    apply (lt_div_iff₀ hVol).mpr
    convert hC using 1
    unfold C₀ P₀
    rw [show ((d:ℝ)+(S:ℝ)*(d:ℝ)^2/6)*(2*δ)^2=4*δ^2*((d:ℝ)+(S:ℝ)*(d:ℝ)^2/6) by ring]
    unfold v
    ring
  obtain ⟨R,hR⟩ := hD.isBounded.subset_closedBall (0:ℂ)
  have hRad : ∀ z∈D,‖z‖ ≤ max R 0 := fun z hz ↦
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hR hz : ‖z‖≤R).trans (le_max_left _ _)
  have hVolT : volume D≠⊤ := hD.measure_lt_top.ne
  have hVolE : ENNReal.ofReal v=volume D := ENNReal.ofReal_toReal hVolT
  have hCE : ENNReal.ofReal (C/v)*volume D=ENNReal.ofReal C := by
    rw [← hVolE,← ENNReal.ofReal_mul (div_nonneg hCpos.le hVol.le),div_mul_cancel₀ _ hVol.ne']
  have hCir := eventually_crossoverArcIntervalWindowCompanionMoment_le_sphere hτ l k hl hk hLen hRatio
    d (mul_pos zero_lt_two hδ) hB (le_max_right R 0) hC' hD.measurableSet hRad
  have hFin : ∀ᶠ n in atTop,crossoverArcIntervalWindowCompanionMoment (k n) 0 d (a n) D≠⊤ := by
    filter_upwards [hMass.eventually_lt_const ENNReal.ofReal_lt_top] with n hn using hn.ne
  let pair n : ℝ≥0∞ := ∫⁻ X : BandMatrix (1+k n) (l n+1),
    (let N := crossoverArcWindowEquationCount (crossoverArcDiscreteInterval (l n) d) X (a n)
      (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ) D
     ((N*(N-1):ℕ):ℝ≥0∞)) ∂matrixLaw (1+k n) (l n+1)
  have hPair : ∀ᶠ n in atTop,pair n≤ENNReal.ofReal (P n*(Real.log (C/P n)/(2*Real.log 2))) := by
    filter_upwards [hCir,hFin,hP.eventually_const_lt hP₀] with n hn hnFin hnPos
    let A := crossoverArcDiscreteInterval (l n) d
    have hA : A.Nonempty := ⟨_,Finset.mem_Iic.mpr le_rfl⟩
    have hε : (crossoverArcIntervalMicroscopicScale (l n) (k n):ℂ)≠0 :=
      Complex.ofReal_ne_zero.mpr (by unfold crossoverArcIntervalMicroscopicScale; positivity)
    refine lintegral_crossoverRingArcWindowFactorial_le_rootSumCircle A hA (a n) hε _
      (measurable_crossoverArcIntervalPinGauge d (a n)) hD hδ hnPos hCpos hDiam ?_ ?_
    · rw [← crossoverArcIntervalWindowCompanionMoment_zero_eq_mass (k n) d (a n) hD.measurableSet]
      exact (ENNReal.ofReal_toReal hnFin).symm
    · intro w hw
      exact (hn _ (ha n) w hw).trans_eq hCE
  have hLim := eventually_crossoverArcPair_le_of_windowJensen pair P (fun _ ↦ C) hP₀ hCpos
    hP tendsto_const_nhds hPair (η/2) (half_pos hη)
  filter_upwards [hLim] with n hn
  apply hn.trans
  apply ENNReal.ofReal_le_ofReal
  change f C+η/2≤_
  change P₀*(Real.log (C₀/P₀)/(2*Real.log 2)) = _ at hEq
  change f C<f C₀+η/2 at hF
  change f C₀ = _ at hEq
  rw [hEq] at hF
  change f C < (2*(volume D).toReal*δ^2/(Real.pi*Real.log 2))*d*(d+(3*τ/2)*d^2/6)+η/2 at hF
  linarith only [hF]

end NHBandPoisson
