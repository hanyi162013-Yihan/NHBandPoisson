module

public import NHBandPoisson.CrossoverBulkCompactChartData
public import NHBandPoisson.CrossoverBulkCompactHeatSchedule
public import NHBandPoisson.CrossoverSourceCompactActualAngularLimit
public import NHBandPoisson.CrossoverSourceCompactAnchoredWeight
public import NHBandPoisson.CrossoverShiftedSchurAngularWeight
public import NHBandPoisson.CrossoverClippedInsertionMean
public import NHBandPoisson.CrossoverSourceCompactWeightedEvents

/-! On a common small-step chart the microscopic radial replacement
for a based angular loop converges to its orbital path weight. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => J[l]×(Fin k×Fin k)→ℝ

set_option maxHeartbeats 7000000 in
theorem exists_tendsto_integral_crossoverBulkCompact_shifted_radial_sub_orbital_anchored
    (k : ℕ) (hk : 0<k) (d : Fin k→ℂ) (hd : (Matrix.diagonal d).trace=0)
    {δ τ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ) (hq₀ : q₀<1)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) (1-δ))
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWide : Tendsto W atTop atTop)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (a : ℕ→ℂ) (ha : ∀ᶠ n in atTop,‖a n‖≤1) :
    let l n := 1+L n
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let Ω n := J[l n]→G[k]
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    ∀ (ε : ℝ),0<ε → ∀ (ζ : G[k]→M[k]) (Z : ∀ n,Ω n→V[k,l n]),
      CrossoverBulkCompactChartData k l q ε ζ Z →
    let γ (n : ℕ) (u : Ω n) := crossoverCompactDecodedChartIncrements (Z n u)
    let P (n : ℕ) (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (γ n u)
    let w (n : ℕ) (u : Ω n) := {y | ∀ i,ginibreAngularStepEnergy (y i)<ε}.indicator (fun y ↦
      Real.exp (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) u
    ∃ ε₀>0,ε₀≤ε ∧ ∀ e>0,e≤ε₀ → ∀ (u₀ : G[k]),
      let U (n : ℕ) (u : Ω n) (i : J[l n]) := u₀*ginibreGroupIntervalProduct (γ n u) 0 i.val
      let f (n : ℕ) (u : Ω n) := Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n) (U n u))-
        Complex.exp (crossoverSourceCompactAnchoredOrbitalExponent u₀ (Matrix.diagonal d) (P n u))
      let C (n : ℕ) : Set (Ω n) := {u | (∀ i,ginibreAngularStepEnergy (u i)<e) ∧ ginibreOrderedFinProduct u=1}
      (∀ᶠ n in atTop,Integrable (fun u ↦ w n u*‖(C n).indicator (f n) u‖) (ν n)) ∧
      Tendsto (fun n ↦ ∫ u,w n u*‖(C n).indicator (f n) u‖ ∂ν n) atTop (𝓝 0) := by
  intro l t Ω ν ε hε ζ Z hChart γ P w
  let Q := 1-δ
  have hQ : 0≤Q := sub_nonneg.mpr hδ₁
  have hQ₁ : Q<1 := sub_lt_self _ hδ
  obtain ⟨R,hR,hAgree⟩ := hChart.exists_eq_on_small_steps_of_regular hk hQ hQ₁ l q hRange ζ Z hε
  let S := (3:ℝ)/(2*(1-q₀))
  let T := τ*S
  have hS : 0<S := by unfold S; positivity
  have hT : 0<T := mul_pos hτ hS
  have ht₁ (n : ℕ) : q n<1 := (hRange n).2.trans_lt hQ₁
  obtain ⟨ht,_,ht₀,hWidth,hTime⟩ := tendsto_crossoverBulkCompactHeatSchedule
    (fun n ↦ 1+L n+1) W q hW hWide hq₀ hq ht₁ hRatio
  have hTime' : Tendsto (fun n ↦ (L n+2:ℝ)*t n) atTop (𝓝 T) := by
    refine hTime.congr fun n ↦ ?_
    congr 1
    simp only [Nat.cast_add,Nat.cast_one]
    ring
  have hRatio' : Tendsto (fun n ↦ (L n+2:ℝ)/W n) atTop (𝓝 τ) := by
    refine hRatio.congr fun n ↦ ?_
    congr 1
    simp only [Nat.cast_add,Nat.cast_one]
    ring
  have hScale (n : ℕ) : W n*(1-q n)/3=(2*t n)⁻¹ := by
    change W n*(1-q n)/3=(2*crossoverBulkCompactHeatStep (W n) (q n))⁻¹
    unfold crossoverBulkCompactHeatStep
    field_simp [(hW n).ne',(sub_pos.mpr (ht₁ n)).ne']
  obtain ⟨e',ζ',Z',he',hLog',hζ',hZ',hR',hTr',hActual⟩ :=
    exists_tendsto_integral_crossoverSourceCompact_actualAngularSource_on_radius_with_tightness_anchored k hk d hd
      (T:=T) (S:=S) hT hQ hQ₁ zero_le_one hτ hR L hL t W q ht ht₀ hW hWide hTime'
      hRatio' hWidth hScale hRange a ha
  obtain ⟨e₀,he₀,he₀ε,he₀e',hEq⟩ := hAgree ζ' Z' he' hLog' hTr' hR'
  refine ⟨e₀,he₀,he₀ε,?_⟩
  intro e he he₀' u₀ U f C
  let γ' n (u : Ω n) := crossoverCompactDecodedChartIncrements (Z' n u)
  let P' n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (γ' n u)
  let U' n (u : Ω n) (i : J[l n]) := u₀*ginibreGroupIntervalProduct (γ' n u) 0 i.val
  let w' n (u : Ω n) := (C n).indicator (fun y ↦
    Real.exp (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z' n y) (ζ' ∘ y) y)) u
  let F' n (u : Ω n) := Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n) (U' n u))
  let O' n (u : Ω n) := Complex.exp (crossoverSourceCompactAnchoredOrbitalExponent u₀ (Matrix.diagonal d) (P' n u))
  let J' n (u : Ω n) := w' n u*‖(C n).indicator (fun y ↦ F' n y-O' n y) u‖
  have hPoint n : J' n=(fun u ↦ w n u*‖(C n).indicator (f n) u‖) := by
    funext u
    by_cases hu : u∈C n
    · have hU : ∀ i,ginibreAngularStepEnergy (u i)<e := hu.1
      obtain ⟨hζ,hZ⟩ := hEq n u (fun i ↦ (hU i).trans_le he₀')
      have hCut : u∈{y : Ω n | ∀ i,ginibreAngularStepEnergy (y i)<ε} :=
        fun i ↦ (hU i).trans_le (he₀'.trans he₀ε)
      simp only [J',w',F',O',γ',P',U',γ,P,U,f,w,indicator_of_mem hu,indicator_of_mem hCut]
      rw [← hζ,← hZ]
    · simp only [J',w',indicator_of_notMem hu,norm_zero,mul_zero]
  obtain ⟨hInt,_,hL₁⟩ := hActual e he (he₀'.trans he₀e') u₀
  have hI : ∀ᶠ n in atTop,Integrable (J' n) (ν n) := by
    filter_upwards [hInt] with n hn
    have hProd : MeasurableSet {u : Ω n | ginibreOrderedFinProduct u=1} :=
      (measurable_ginibreOrderedFinProduct (l n+1)) (measurableSet_singleton 1)
    have hC : MeasurableSet (C n) := by
      change MeasurableSet ({u : Ω n | ∀ i,ginibreAngularStepEnergy (u i)<e} ∩
        {u : Ω n | ginibreOrderedFinProduct u=1})
      exact (measurableSet_ginibreAngularSmallStepChart e).inter hProd
    have hw' : Measurable (w' n) := ((measurable_crossoverCompactChartLogAmplitude_comp
      (t n) (W n) (q n) (Z' n) (fun y ↦ ζ' ∘ y) id (hZ' n)
      (measurable_pi_iff.mpr fun i ↦ hζ'.comp (measurable_pi_apply i)) measurable_id (hTr' n)).exp).indicator hC
    have hγ' : Measurable (γ' n) := measurable_crossoverCompactDecodedChartIncrements.comp (hZ' n)
    have hU' : Measurable (U' n) := measurable_pi_iff.mpr fun i ↦
      measurable_const.mul ((measurable_ginibreGroupIntervalProduct _ 0 i.val).comp hγ')
    have hF' : Measurable (F' n) :=
      Complex.continuous_exp.measurable.comp ((measurable_crossoverSchurShiftedRadialExponent _ _ _).comp hU')
    have hP' : Measurable (P' n) := (measurable_crossoverCompactBridgeInterpolatedPath _).comp hγ'
    have hO' : Measurable (O' n) := Complex.continuous_exp.measurable.comp
      ((continuous_crossoverSourceCompactAnchoredOrbitalExponent u₀ _).measurable.comp hP')
    have hM : Measurable (J' n) := hw'.mul (((hF'.sub hO').indicator hC).norm)
    let B := ‖crossoverSourceCompactAnchoredOrbitalWeight u₀ (Matrix.diagonal d)‖
    have hBound u : ‖O' n u‖≤B := by
      rw [show O' n u=crossoverSourceCompactAnchoredOrbitalWeight u₀ (Matrix.diagonal d) (P' n u) from
        (crossoverSourceCompactAnchoredOrbitalWeight_eq_exp_of_interpolated u₀ (Matrix.diagonal d) (l n) (γ' n u)).symm]
      exact BoundedContinuousFunction.norm_coe_le_norm _ _
    have hFInt : Integrable (fun u ↦ w' n u*‖(C n).indicator (F' n) u‖) (ν n) := hn.2
    have hWInt : Integrable (w' n) (ν n) := hn.1
    apply (hFInt.add (hWInt.norm.mul_const B)).mono' hM.aestronglyMeasurable
    exact .of_forall fun u ↦ by
      change ‖J' n u‖≤w' n u*‖(C n).indicator (F' n) u‖+‖w' n u‖*B
      rw [Real.norm_of_nonneg (show 0≤J' n u from mul_nonneg
        (indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _) (norm_nonneg _))]
      by_cases hu : u∈C n
      · have hw₀ : 0≤w' n u := indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _
        simp only [J',indicator_of_mem hu,Real.norm_of_nonneg hw₀,← mul_add]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl (hBound u))) hw₀
      · simp only [J',w',indicator_of_notMem hu,norm_zero,zero_mul,add_zero,le_rfl]
  refine ⟨hI.mono fun n hn ↦ hPoint n ▸ hn,?_⟩
  exact hL₁.congr fun n ↦ congrArg (fun f ↦ ∫ u,f u ∂ν n) (hPoint n)

set_option maxHeartbeats 7000000 in
theorem exists_tendsto_integral_crossoverBulkCompact_shifted_radial_sub_orbital
    (k : ℕ) (hk : 0<k) (d : Fin k→ℂ) (hd : (Matrix.diagonal d).trace=0)
    {δ τ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ) (hq₀ : q₀<1)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) (1-δ))
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWide : Tendsto W atTop atTop)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (a : ℕ→ℂ) (ha : ∀ᶠ n in atTop,‖a n‖≤1) :
    let l n := 1+L n
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let Ω n := J[l n]→G[k]
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    ∀ (ε : ℝ),0<ε → ∀ (ζ : G[k]→M[k]) (Z : ∀ n,Ω n→V[k,l n]),
      CrossoverBulkCompactChartData k l q ε ζ Z →
    let γ (n : ℕ) (u : Ω n) := crossoverCompactDecodedChartIncrements (Z n u)
    let P (n : ℕ) (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (γ n u)
    let U (n : ℕ) (u : Ω n) (i : J[l n]) := ginibreGroupIntervalProduct (γ n u) 0 i.val
    let w (n : ℕ) (u : Ω n) := {y | ∀ i,ginibreAngularStepEnergy (y i)<ε}.indicator (fun y ↦
      Real.exp (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) u
    let f (n : ℕ) (u : Ω n) := Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n) (U n u))-
      Complex.exp (crossoverSourceCompactOrbitalExponent (Matrix.diagonal d) (P n u))
    ∃ ε₀>0,ε₀≤ε ∧ ∀ e>0,e≤ε₀ →
      let C (n : ℕ) : Set (Ω n) := {u | (∀ i,ginibreAngularStepEnergy (u i)<e) ∧ ginibreOrderedFinProduct u=1}
      (∀ᶠ n in atTop,Integrable (fun u ↦ w n u*‖(C n).indicator (f n) u‖) (ν n)) ∧
      Tendsto (fun n ↦ ∫ u,w n u*‖(C n).indicator (f n) u‖ ∂ν n) atTop (𝓝 0) := by
  intro l t Ω ν ε hε ζ Z hChart γ P U w f
  obtain ⟨e,he,heε,h⟩ := exists_tendsto_integral_crossoverBulkCompact_shifted_radial_sub_orbital_anchored
    k hk d hd hδ hδ₁ hτ hq₀ q hq hRange L hL W hW hWide hRatio a ha ε hε ζ Z hChart
  refine ⟨e,he,heε,?_⟩
  intro e' he' he'e
  simpa only [one_mul,crossoverSourceCompactAnchoredOrbitalExponent_one] using h e' he' he'e 1

set_option maxHeartbeats 7200000 in
theorem exists_tendsto_integral_crossoverBulkCompact_clipped_radial_sub_orbital_anchored
    (k : ℕ) (hk : 0<k) (d : Fin k→ℂ) (hd : (Matrix.diagonal d).trace=0)
    {δ τ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ) (hq₀ : q₀<1)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) (1-δ))
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWide : Tendsto W atTop atTop)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (a : ℕ→ℂ) (ha : ∀ᶠ n in atTop,‖a n‖≤1) :
    let l n := 1+L n
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let Ω n := J[l n]→G[k]
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    ∀ (ε : ℝ),0<ε → ∀ (ζ : G[k]→M[k]) (Z : ∀ n,Ω n→V[k,l n]),
      CrossoverBulkCompactChartData k l q ε ζ Z → (∀ n,Measurable (Z n)) →
    let γ (n : ℕ) (u : Ω n) := crossoverCompactDecodedChartIncrements (Z n u)
    let P (n : ℕ) (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (γ n u)
    let w (n : ℕ) (u : Ω n) := {y | ∀ i,ginibreAngularStepEnergy (y i)<ε}.indicator (fun y ↦
      Real.exp (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) u
    (∀ n,Measurable (w n)) →
    (∃ D≥(0:ℝ),∀ᶠ n in atTop,Integrable (fun u ↦ (w n u)^2) (ν n) ∧
      (∫ u,(w n u)^2 ∂ν n)≤D) →
    ∃ ε₀>0,ε₀≤ε ∧ ∀ e>0,e≤ε₀ → ∀ (u₀ : G[k])
      (G₀ : BoundedContinuousFunction C(unitInterval,EuclideanSpace ℂ (Fin k×Fin k)) ℂ)
      (R : ℝ) (hR : 0<R),
      (∀ n u,G₀ (P n u)=Complex.exp (crossoverSourceCompactAnchoredOrbitalExponent u₀ (Matrix.diagonal d) (P n u))) →
      (∀ n u,‖G₀ (P n u)‖≤R) →
      let U (n : ℕ) (u : Ω n) (i : J[l n]) := u₀*ginibreGroupIntervalProduct (γ n u) 0 i.val
      let C (n : ℕ) : Set (Ω n) := {u | (∀ i,ginibreAngularStepEnergy (u i)<e) ∧ ginibreOrderedFinProduct u=1}
      let F (n : ℕ) (u : Ω n) := (C n).indicator
        (fun y ↦ crossoverComplexClip R hR (Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n) (U n y)))) u
      Tendsto (fun n ↦ ∫ u,‖F n u-G₀ (P n u)‖
        ∂(ν n).withDensity (fun y ↦ ENNReal.ofReal (w n y))) atTop (𝓝 0) := by
  intro l t Ω ν ε hε ζ Z hChart hZ γ P w hw hSq
  obtain ⟨ε₀,hε₀,hε₀ε,hRaw⟩ := exists_tendsto_integral_crossoverBulkCompact_shifted_radial_sub_orbital_anchored
    k hk d hd hδ hδ₁ hτ hq₀ q hq hRange L hL W hW hWide hRatio a ha ε hε ζ Z hChart
  refine ⟨ε₀,hε₀,hε₀ε,?_⟩
  intro e he heε u₀ G₀ R hR hB hBound U C F
  let H n (u : Ω n) := Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n) (U n u))
  let B n (u : Ω n) := G₀ (P n u)
  have hξ n : Measurable (γ n) := measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)
  have hH n : Measurable (H n) := Complex.continuous_exp.measurable.comp
    ((measurable_crossoverSchurShiftedRadialExponent _ _ _).comp (measurable_pi_iff.mpr fun i ↦
      measurable_const.mul ((measurable_ginibreGroupIntervalProduct _ 0 i.val).comp (hξ n))))
  have hBmeas n : Measurable (B n) := G₀.continuous.measurable.comp
    ((measurable_crossoverCompactBridgeInterpolatedPath _).comp (hξ n))
  have hW₀ n u : 0≤w n u := indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _
  have hC n : MeasurableSet (C n) := by
    change MeasurableSet ({u : Ω n | ∀ i,ginibreAngularStepEnergy (u i)<e} ∩
      {u : Ω n | ginibreOrderedFinProduct u=1})
    exact (measurableSet_ginibreAngularSmallStepChart e).inter
      ((measurable_ginibreOrderedFinProduct (l n+1)) (measurableSet_singleton 1))
  obtain ⟨D,hD,hsq⟩ := hSq
  let T := τ*((3:ℝ)/(2*(1-q₀)))
  have hT : 0<T := mul_pos hτ (div_pos (by norm_num) (mul_pos (by norm_num) (sub_pos.mpr hq₀)))
  have hq₁ (n : ℕ) : q n<1 := (hRange n).2.trans_lt (sub_lt_self _ hδ)
  obtain ⟨ht,_,ht₀,_,hTime⟩ := tendsto_crossoverBulkCompactHeatSchedule
    (fun n ↦ l n+1) W q hW hWide hq₀ hq hq₁ hRatio
  have hTime' : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hTime
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  have hWI : ∀ᶠ n in atTop,Integrable (w n) (ν n) := hsq.mono fun n hn ↦
    ((memLp_two_iff_integrable_sq (hw n).aestronglyMeasurable).mpr hn.1).integrable (by norm_num)
  have hExit := tendsto_measureReal_crossoverCompactBridge_exit_zero k hT he l t ht ht₀ hTime' hl
  have hTail : Tendsto (fun n ↦ (ν n).real (C n)ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_) hExit
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [ae_ginibreSpectralHeatBridge_product_one k (t n) (l n)] with u hClosed hOut
    by_contra hSmall
    apply hOut
    exact ⟨fun i ↦ lt_of_not_ge fun hi ↦ hSmall ⟨i,hi⟩,hClosed⟩
  have hTail' := tendsto_integral_crossoverSource_weighted_event_zero ν w hw hW₀
    (fun n ↦ (C n)ᶜ) hD hsq hTail
  have hB' n : (fun u ↦ H n u-B n u)=(fun u ↦ H n u-
      Complex.exp (crossoverSourceCompactAnchoredOrbitalExponent u₀ (Matrix.diagonal d) (P n u))) :=
    funext fun u ↦ congrArg (fun z ↦ H n u-z) (hB n u)
  obtain ⟨hI,hMean⟩ := hRaw e he heε u₀
  exact tendsto_integral_norm_crossoverComplexClip_restricted_sub_of_weighted_mean
    ν w hw hW₀ hWI C hC H B hH hBmeas hR
    hBound
    (hI.mono fun n hn ↦ by rw [hB' n]; exact hn)
    (hMean.congr fun n ↦ by rw [hB' n]) hTail'

set_option maxHeartbeats 7200000 in
theorem exists_tendsto_integral_crossoverBulkCompact_clipped_radial_sub_orbital
    (k : ℕ) (hk : 0<k) (d : Fin k→ℂ) (hd : (Matrix.diagonal d).trace=0)
    {δ τ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ) (hq₀ : q₀<1)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) (1-δ))
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWide : Tendsto W atTop atTop)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (a : ℕ→ℂ) (ha : ∀ᶠ n in atTop,‖a n‖≤1) :
    let l n := 1+L n
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let Ω n := J[l n]→G[k]
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    ∀ (ε : ℝ),0<ε → ∀ (ζ : G[k]→M[k]) (Z : ∀ n,Ω n→V[k,l n]),
      CrossoverBulkCompactChartData k l q ε ζ Z → (∀ n,Measurable (Z n)) →
    let γ (n : ℕ) (u : Ω n) := crossoverCompactDecodedChartIncrements (Z n u)
    let P (n : ℕ) (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (γ n u)
    let U (n : ℕ) (u : Ω n) (i : J[l n]) := ginibreGroupIntervalProduct (γ n u) 0 i.val
    let w (n : ℕ) (u : Ω n) := {y | ∀ i,ginibreAngularStepEnergy (y i)<ε}.indicator (fun y ↦
      Real.exp (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) u
    (∀ n,Measurable (w n)) →
    (∃ D≥(0:ℝ),∀ᶠ n in atTop,Integrable (fun u ↦ (w n u)^2) (ν n) ∧
      (∫ u,(w n u)^2 ∂ν n)≤D) →
    let G₀ := crossoverSourceCompactOrbitalWeight (Matrix.diagonal d)
    let R := max 1 ‖G₀‖
    let hR : 0<R := zero_lt_one.trans_le (le_max_left _ _)
    ∃ ε₀>0,ε₀≤ε ∧ ∀ e>0,e≤ε₀ →
      let C (n : ℕ) : Set (Ω n) := {u | (∀ i,ginibreAngularStepEnergy (u i)<e) ∧ ginibreOrderedFinProduct u=1}
      let F (n : ℕ) (u : Ω n) := (C n).indicator
        (fun y ↦ crossoverComplexClip R hR (Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n) (U n y)))) u
      Tendsto (fun n ↦ ∫ u,‖F n u-G₀ (P n u)‖
        ∂(ν n).withDensity (fun y ↦ ENNReal.ofReal (w n y))) atTop (𝓝 0) := by
  intro l t Ω ν ε hε ζ Z hChart hZ γ P U w hw hSq G₀ R hR
  obtain ⟨e,he,heε,h⟩ := exists_tendsto_integral_crossoverBulkCompact_clipped_radial_sub_orbital_anchored
    k hk d hd hδ hδ₁ hτ hq₀ q hq hRange L hL W hW hWide hRatio a ha ε hε ζ Z hChart hZ hw hSq
  refine ⟨e,he,heε,?_⟩
  intro e' he' he'e
  have hWeight n u : G₀ (P n u)=
      Complex.exp (crossoverSourceCompactAnchoredOrbitalExponent 1 (Matrix.diagonal d) (P n u)) := by
    rw [crossoverSourceCompactAnchoredOrbitalExponent_one]
    exact crossoverSourceCompactOrbitalWeight_eq_exp_of_interpolated (Matrix.diagonal d) (l n) (γ n u)
  simpa only [one_mul] using h e' he' he'e 1 G₀ R hR hWeight
    (fun n u ↦ (G₀.norm_coe_le_norm _).trans (le_max_right _ _))

end NHBandPoisson
