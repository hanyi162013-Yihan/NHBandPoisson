module

public import NHBandPoisson.CrossoverBulkAngularSourceUnclipping
public import NHBandPoisson.CrossoverBulkRetainedClipMeasure
public import NHBandPoisson.CrossoverCompactClippedLikelihoodMoment

/-! The hard heat reference retains exponential moments of the modulus
of the shifted microscopic exponent. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "Y[" l "]" => J[l]→G
local notation "V[" l "]" => J[l]×(F×F)→ℝ

set_option maxHeartbeats 10200000 in
theorem CrossoverBulkCompactChartData.exists_eventually_bulkHardSourceAbsoluteExponentMoment_movingOffsets
    {δ τ ε : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWide : Tendsto W atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (d : ℕ→F→ℂ) (hd : ∀ n,(diagonal (d n)).trace=0)
    {V₀ : ℝ} (hV₀ : 0≤V₀) (hDn : ∀ᶠ n in atTop,‖d n‖≤V₀) (j : ℕ) (hj : 0<j)
    (ζ : G→M) (hζ : Measurable ζ) (Z : ∀ n,Y[l n]→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (hChart : CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) ε ζ Z) (hε : 0<ε) :
    let q n := ‖a n‖^2
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let T n (y : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n y)
    ∃ b₀>0,b₀≤ε ∧ ∃ C : ℝ≥0∞,C≠⊤ ∧ ∀ b>0,b≤b₀ →
      let ν n := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
        (crossoverBulkHardAngularLikelihood b (t n) (W n) (q n) ζ (Z n))
      ∀ᶠ n in atTop,∀ u : G,
        (∫⁻ y,ENNReal.ofReal (Real.exp ((j:ℝ)*‖crossoverSchurShiftedRadialExponent (a n) (d n) (W n)
          (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (T n y) 0 i.val)‖)) ∂ν n)≤C := by
  intro q t γ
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
  have hScale : ∀ᶠ n in atTop,W n*(Real.sqrt (W n*(l n+1:ℝ)))⁻¹≤Real.sqrt (2/τ) :=
    (hRatio.eventually_const_le (half_lt_self hτ)).mono fun n hn ↦
      bulk_angular_source_scale_le (by positivity) (hW n) hτ hn
  have han : ∀ᶠ n in atTop,‖a n‖≤1 :=
    .of_forall fun n ↦ by nlinarith only [hBulk n,hδ,norm_nonneg (a n)]
  obtain ⟨e,he',hHerm,hExp,_,_⟩ := hChart.reference_log
  have hLog u (hu : ginibreAngularStepEnergy u<ε) :
      ζ u=ginibreHermitianLogNear u.val ∧ ginibreMatrixExponential (Complex.I • ζ u)=u.val :=
    ⟨hChart.log_near u hu,hExp u (hu.trans_le he')⟩
  obtain ⟨m,A,hm,hm₁,hAm,hMem⟩ := hChart.memory_bound
  obtain ⟨s,F₀,hs,hsε,hF₀,hSq⟩ := exists_eventually_integral_sq_crossoverCompactChartLikelihood_le
    (k+1) (Nat.succ_pos _) hT (sub_nonneg.mpr hδ₁) (sub_lt_self _ hδ) hm hm₁ hAm hε
    l t W q ht ht₀ hW hTime' hl hWt hHeat hRange ζ hζ hHerm hLog Z hZ hChart.coordinate_transfer hMem
  let μ n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
  let w n := crossoverBulkHardAngularLikelihood s (t n) (W n) (q n) ζ (Z n)
  have hw n : Measurable (w n) := by
    have he := measurable_crossoverCompactChartLogAmplitude_comp (t n) (W n) (q n)
      (Z n) (fun y ↦ ζ ∘ y) id (hZ n)
        (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)) measurable_id
        (hChart.coordinate_transfer n)
    exact (he.exp.indicator (measurableSet_crossoverRetainedAngularChart s)).ennreal_ofReal
  have hW₂ : ∀ᶠ n in atTop,(∫⁻ y,(w n y)^2 ∂μ n)≤ENNReal.ofReal F₀ := by
    filter_upwards [(hSq s hs le_rfl).2] with n hn
    let w₀ (y : Y[l n]) := (crossoverRetainedAngularChart s).indicator
      (fun x ↦ Real.exp (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n x) (ζ ∘ x) x)) y
    have hNN y : 0≤w₀ y := indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) y
    have hI : Integrable (fun y ↦ (w₀ y)^2) (μ n) := hn.1
    have h₁ : (∫ y,(w₀ y)^2 ∂μ n)≤F₀ := hn.2
    change (∫⁻ y,(ENNReal.ofReal (w₀ y))^2 ∂μ n)≤_
    simp_rw [← ENNReal.ofReal_pow (hNN _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h₁
  obtain ⟨R₀,hR₀,K,hK,hMom⟩ :=
    exists_eventually_lintegral_crossoverBulkAngularAbsoluteExponent_pow_le_movingOffsets
      (Nat.succ_pos k) d hd hV₀ hDn j hj l hLn W hW (hWide.eventually_ge_atTop _) (Real.sqrt_nonneg _)
      hScale a han μ Z hZ w hw ENNReal.ofReal_ne_top hW₂
      (fun A₀ hA₀ ↦ exists_eventually_lintegral_exp_crossoverBulkChartDecodedAngularOperatorEnergy_le
        hT hA₀ l hl t ht ht₀ hTime' q ζ Z hChart)
  obtain ⟨R₁,hR₁,hClosed⟩ := exists_crossoverSourceCompactChart_closure (k+1)
    (sub_nonneg.mpr hδ₁) (sub_lt_self 1 hδ)
  obtain ⟨e₁,he₁,he₁ε,hSmall⟩ := exists_crossoverCenterCompactChart_radius_on_small_steps
    (k+1) l ζ Z hε (lt_min hR₀ hR₁) hm hm₁ hAm hChart.log_near hMem
  refine ⟨min s e₁,lt_min hs he₁,(min_le_left _ _).trans hsε,K,hK,?_⟩
  intro b hb hb' ν
  let D (n : ℕ) : Set Y[l n] := {y | (∀ i,ginibreAngularStepEnergy (y i)<b) ∧ ginibreOrderedFinProduct y=1}
  have hD n : MeasurableSet (D n) := (measurableSet_ginibreAngularSmallStepChart b).inter
    ((measurable_ginibreOrderedFinProduct (l n+1)) (measurableSet_singleton 1))
  have hMom' := hMom D hD (fun n y hy ↦ by
    have hStep i : ginibreAngularStepEnergy (y i)<e₁ := (hy.1 i).trans_le (hb'.trans (min_le_right _ _))
    have hBounds i := hSmall n y hStep i
    exact ⟨hClosed (l n) (q n) (hRange n) (Z n y)
      (fun i ↦ (hBounds i).trans (min_le_right _ _)) ζ y (fun _ ↦ hHerm _)
      (fun i ↦ hExp _ ((hStep i).trans_le (he₁ε.trans he'))) (hChart.coordinate_transfer n y) hy.2,
      fun i ↦ (hBounds i).trans (min_le_left _ _)⟩)
  filter_upwards [hMom'] with n hn
  intro u
  have hTry : ν n=((μ n).withDensity (w n)).restrict (crossoverRetainedAngularChart b) :=
    withDensity_crossoverBulkHardAngularLikelihood_eq_restrict (hb'.trans (min_le_left _ _)) _ _ _ _ _ _
  have hSupp : ∀ᵐ y ∂ν n,y∈D n := by
    rw [hTry]
    have hCl : ∀ᵐ y ∂(μ n).withDensity (w n),ginibreOrderedFinProduct y=1 :=
      (withDensity_absolutelyContinuous (μ n) (w n)).ae_le (ae_ginibreSpectralHeatBridge_product_one _ _ _)
    filter_upwards [ae_restrict_mem (measurableSet_crossoverRetainedAngularChart b),
      ae_mono Measure.restrict_le_self hCl] with y hy hz
    exact ⟨hy,hz⟩
  refine (lintegral_mono_ae (g:=fun y ↦ ENNReal.ofReal
    (‖(D n).indicator (fun x ↦ Real.exp ‖crossoverSchurShiftedRadialExponent (a n) (d n) (W n)
      (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n x) 0 i.val)‖) y‖^j)) ?_).trans ?_
  · filter_upwards [hSupp] with y hy
    rw [indicator_of_mem hy,Real.norm_of_nonneg (Real.exp_nonneg _),← Real.exp_nat_mul]
  · exact (lintegral_mono' (hTry.trans_le Measure.restrict_le_self) le_rfl).trans (hn u)

set_option maxHeartbeats 10200000 in
theorem CrossoverBulkCompactChartData.exists_eventually_bulkHardSourceAbsoluteExponentMoment
    {δ τ ε : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWide : Tendsto W atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (d : F→ℂ) (hd : (diagonal d).trace=0) (j : ℕ) (hj : 0<j)
    (ζ : G→M) (hζ : Measurable ζ) (Z : ∀ n,Y[l n]→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (hChart : CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) ε ζ Z) (hε : 0<ε) :
    let q n := ‖a n‖^2
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let T n (y : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n y)
    ∃ b₀>0,b₀≤ε ∧ ∃ C : ℝ≥0∞,C≠⊤ ∧ ∀ b>0,b≤b₀ →
      let ν n := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
        (crossoverBulkHardAngularLikelihood b (t n) (W n) (q n) ζ (Z n))
      ∀ᶠ n in atTop,∀ u : G,
        (∫⁻ y,ENNReal.ofReal (Real.exp ((j:ℝ)*‖crossoverSchurShiftedRadialExponent (a n) d (W n)
          (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (T n y) 0 i.val)‖)) ∂ν n)≤C :=
  hChart.exists_eventually_bulkHardSourceAbsoluteExponentMoment_movingOffsets hδ hδ₁ hτ a a₀ ha hA hBulk
    l hl W hW hWide hRatio (fun _ ↦ d) (fun _ ↦ hd) (norm_nonneg _) (.of_forall fun _ ↦ le_rfl)
    j hj ζ hζ Z hZ hε

end NHBandPoisson
