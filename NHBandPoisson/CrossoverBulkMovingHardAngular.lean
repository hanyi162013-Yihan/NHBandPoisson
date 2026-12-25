module

public import NHBandPoisson.CrossoverBulkHardSourceMoment
public import NHBandPoisson.CrossoverBulkMovingAngularSource
public import NHBandPoisson.CrossoverSchurWeightedSmallEvents

/-! The hard Haar reference controls the change in the angular weight
for moving offsets, uniformly in the anchor. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "Y[" l "]" => J[l]→G

set_option maxHeartbeats 9000000 in
theorem CrossoverBulkCompactChartData.exists_eventually_bulkMovingHardAngularMoment
    {δ τ ε : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWide : Tendsto W atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (d : ℕ→F→ℂ) (d₀ : F→ℂ) (hd : Tendsto d atTop (𝓝 d₀))
    (hD : ∀ n,(Matrix.diagonal (d n)).trace=0) (hD₀ : (Matrix.diagonal d₀).trace=0)
    (j : ℕ) (ζ : G→M) (hζ : Measurable ζ)
    (Z : ∀ n,Y[l n]→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (hChart : CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) ε ζ Z) (hε : 0<ε) :
    let q n := ‖a n‖^2
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let γ (n : ℕ) (y : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n y)
    let f n u (d : F→ℂ) (y : Y[l n]) :=
      Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n)
        (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y) 0 i.val))
    ∃ b₀>0,b₀≤ε ∧ ∃ K : ℝ≥0∞,K≠⊤ ∧ ∀ b>0,b≤b₀ →
      let ν n := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
        (crossoverBulkHardAngularLikelihood b (t n) (W n) (q n) ζ (Z n))
      ∀ᶠ n in atTop,∀ u : G,
        (∫⁻ y,‖f n u (d n) y-f n u d₀ y‖ₑ^j ∂ν n)≤
          (ENNReal.ofReal (3*‖d n-d₀‖))^j*K := by
  intro q t γ f
  let q₀ := ‖a₀‖^2
  have hq₀ : q₀<1 := by unfold q₀; linarith only [hA,hδ]
  have hQ : Tendsto q atTop (𝓝 q₀) := ha.norm.pow 2
  have hRange n : q n∈Icc (0:ℝ) (1-δ) := ⟨sq_nonneg _,by unfold q; linarith only [hBulk n]⟩
  have hq₁ n : q n<1 := (hRange n).2.trans_lt (sub_lt_self _ hδ)
  have hRatio₀ : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hRatio
  obtain ⟨ht,hHeat,ht₀,hWt,hTime⟩ := tendsto_crossoverBulkCompactHeatSchedule
    (fun n ↦ l n+1) W q hW hWide hq₀ hQ hq₁ hRatio₀
  let S := 3/(2*(1-q₀))
  let T := τ*S
  have hT : 0<T := mul_pos hτ (by unfold S; positivity)
  have hTime' : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T) := by
    simpa only [Nat.cast_add,Nat.cast_one,S,T] using hTime
  have hLn : ∀ᶠ n in atTop,3≤l n+1 := (hl.eventually_ge_atTop 2).mono fun _ h ↦ by omega
  let B := Real.sqrt (2/τ)
  have hB : 0≤B := Real.sqrt_nonneg _
  have hScale : ∀ᶠ n in atTop,W n*(Real.sqrt (W n*(l n+1:ℝ)))⁻¹≤B :=
    (hRatio.eventually_const_le (half_lt_self hτ)).mono fun n hn ↦
      bulk_angular_source_scale_le (by positivity) (hW n) hτ hn
  have han n : ‖a n‖≤1 := le_of_sq_le_sq (by linarith only [hBulk n,hδ]) zero_le_one
  obtain ⟨R₀,C,hR₀,hC,hBound⟩ := exists_norm_exp_crossoverBulkMovingAngularSource_sub_le
    (Nat.succ_pos k) zero_le_one hB (norm_nonneg d₀)
  obtain ⟨e,he',hHerm,hExp,_,_⟩ := hChart.reference_log
  have hLog u (hu : ginibreAngularStepEnergy u<ε) :
      ζ u=ginibreHermitianLogNear u.val ∧ ginibreMatrixExponential (Complex.I • ζ u)=u.val :=
    ⟨hChart.log_near u hu,hExp u (hu.trans_le he')⟩
  obtain ⟨m,A,hm,hm₁,hAm,hMem⟩ := hChart.memory_bound
  obtain ⟨s,F₀,hs,hsε,hF₀,hSq⟩ := exists_eventually_integral_sq_crossoverCompactChartLikelihood_le
    (k+1) (Nat.succ_pos k) hT (sub_nonneg.mpr hδ₁) (sub_lt_self _ hδ) hm hm₁ hAm hε
    l t W q ht ht₀ hW hTime' hl hWt hHeat hRange ζ hζ hHerm hLog Z hZ hChart.coordinate_transfer hMem
  let μ n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
  let w n := crossoverBulkHardAngularLikelihood s (t n) (W n) (q n) ζ (Z n)
  have hw n : Measurable (w n) := by
    have h := measurable_crossoverCompactChartLogAmplitude_comp (t n) (W n) (q n)
      (Z n) (fun y ↦ ζ ∘ y) id (hZ n)
        (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)) measurable_id
        (hChart.coordinate_transfer n)
    exact (h.exp.indicator (measurableSet_crossoverRetainedAngularChart s)).ennreal_ofReal
  have hW₂ : ∀ᶠ n in atTop,(∫⁻ y,(w n y)^2 ∂μ n)≤ENNReal.ofReal F₀ := by
    filter_upwards [(hSq s hs le_rfl).2] with n hn
    let w₀ (y : Y[l n]) := (crossoverRetainedAngularChart s).indicator
      (fun x ↦ Real.exp (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n x) (ζ ∘ x) x)) y
    have hNN y : 0≤w₀ y := indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) y
    change (∫⁻ y,(ENNReal.ofReal (w₀ y))^2 ∂μ n)≤_
    simp_rw [← ENNReal.ofReal_pow (hNN _)]
    have hI : Integrable (fun y ↦ (w₀ y)^2) (μ n) := hn.1
    have h₁ : (∫ y,(w₀ y)^2 ∂μ n)≤F₀ := hn.2
    rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h₁
  obtain ⟨R₁,hR₁,hClosed⟩ := exists_crossoverSourceCompactChart_closure (k+1)
    (sub_nonneg.mpr hδ₁) (sub_lt_self 1 hδ)
  obtain ⟨e₁,he₁,he₁ε,hSmall⟩ := exists_crossoverCenterCompactChart_radius_on_small_steps
    (k+1) l ζ Z hε (lt_min hR₀ hR₁) hm hm₁ hAm hChart.log_near hMem
  let E n (y : Y[l n]) := ∑ i,ginibreMatrixOperatorNorm (ginibreCyclicCoordinateMatrix (Z n y) i)^2
  let C₁ := (j:ℝ)*C
  let g n (y : Y[l n]) := ENNReal.ofReal (Real.exp (C₁*(1+E n y)))
  have hE n : Measurable (E n) := Finset.measurable_fun_sum _ fun i _ ↦
    (((measurable_ginibreScalarMatrixOperatorNorm (k+1)).comp
      ((measurable_pi_apply i).comp (measurable_crossoverCenterAngularChartMatrix (hZ n))))).pow_const 2
  have hg n : Measurable (g n) := (((measurable_const.add (hE n)).const_mul _).exp).ennreal_ofReal
  obtain ⟨P,hP,hExpE⟩ := exists_eventually_lintegral_exp_crossoverBulkChartDecodedAngularOperatorEnergy_le
    hT (A:=2*C₁) (by unfold C₁; positivity) l hl t ht ht₀ hTime' q ζ Z hChart
  let P₁ := ENNReal.ofReal (Real.exp (2*C₁))*P
  have hP₁ : P₁≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP
  have hSq' : ∀ᶠ n in atTop,(∫⁻ y,(g n y)^2 ∂μ n)≤P₁ := by
    filter_upwards [hExpE] with n hn
    have heq (y : Y[l n]) : (g n y)^2=ENNReal.ofReal (Real.exp (2*C₁))*
        ENNReal.ofReal (Real.exp ((2*C₁)*E n y)) := by
      unfold g
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [heq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl hn
  let K := (ENNReal.ofReal F₀)^(1/2:ℝ)*P₁^(1/2:ℝ)
  have hK : K≠⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hP₁)
  refine ⟨min s e₁,lt_min hs he₁,(min_le_left _ _).trans hsε,K,hK,?_⟩
  intro b hb hb' ν
  have hd' : Tendsto (fun n ↦ ‖d n-d₀‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hd.sub_const d₀).norm
  filter_upwards [hLn,hScale,hWide.eventually_ge_atTop (k+1:ℝ),hd'.eventually_le_const one_pos,hW₂,hSq']
    with n hL hScale hWk hClose hW₂ hSq' u
  have hRef : ν n=((μ n).withDensity (w n)).restrict (crossoverRetainedAngularChart b) :=
    withDensity_crossoverBulkHardAngularLikelihood_eq_restrict (hb'.trans (min_le_left _ _)) _ _ _ _ _ _
  have hSupp : ∀ᵐ y ∂ν n,(∀ i,ginibreAngularStepEnergy (y i)<b) ∧ ginibreOrderedFinProduct y=1 := by
    rw [hRef]
    exact (ae_restrict_mem (measurableSet_crossoverRetainedAngularChart b)).and
      (ae_mono Measure.restrict_le_self ((withDensity_absolutelyContinuous (μ n) (w n)).ae_le
        (ae_ginibreSpectralHeatBridge_product_one _ _ _)))
  have hG : (∫⁻ y,g n y ∂ν n)≤K := by
    rw [hRef]
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    rw [lintegral_withDensity_eq_lintegral_mul _ (hw n) (hg n)]
    exact lintegral_mul_le_of_square_bounds _ (hw n) (hg n) hW₂ hSq'
  let c := ENNReal.ofReal (3*‖d n-d₀‖)
  have hPoint : ∀ᵐ y ∂ν n,‖f n u (d n) y-f n u d₀ y‖ₑ^j≤c^j*g n y := by
    filter_upwards [hSupp] with y hy
    have hStep i : ginibreAngularStepEnergy (y i)<e₁ :=
      (hy.1 i).trans_le (hb'.trans (min_le_right _ _))
    have hSmall' i := hSmall n y hStep i
    have hProd := hClosed (l n) (q n) (hRange n) (Z n y)
      (fun i ↦ (hSmall' i).trans (min_le_right _ _)) ζ y (fun _ ↦ hHerm _)
      (fun i ↦ hExp _ ((hStep i).trans_le (he₁ε.trans he'))) (hChart.coordinate_transfer n y) hy.2
    have h := hBound d₀ (d n) le_rfl hClose hD₀ (hD n) u (l n) hL (a n) (han n)
      (ginibreCyclicCoordinateMatrix (Z n y)) (isHermitian_ginibreCyclicCoordinateMatrix _)
      (fun i ↦ (hSmall' i).trans (min_le_left _ _)) hProd (W n) (hW n) (by simpa only [Nat.cast_succ] using hWk) hScale
    have hExpEq : ENNReal.ofReal (Real.exp (C*(1+E n y)))^j=g n y := by
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      unfold g C₁
      congr 2
      ring
    rw [← hExpEq,← mul_pow,← ofReal_norm,← ENNReal.ofReal_mul (by positivity)]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal h) _
  refine (lintegral_mono_ae hPoint).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  exact mul_le_mul' le_rfl hG

end NHBandPoisson
