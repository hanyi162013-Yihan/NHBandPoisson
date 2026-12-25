module

public import NHBandPoisson.CrossoverBulkCompactSourceReplacement
public import NHBandPoisson.CrossoverBulkAngularSourceMoments
public import NHBandPoisson.CrossoverBulkHeatChartEnergy
public import NHBandPoisson.CrossoverSourceUnclippingMoments

/-! The translated radial exponential can be unclipped on the small
closed angular chart in square mean for each starting unitary. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "V[" l "]" => J[l]×(F×F)→ℝ

theorem bulk_angular_source_scale_le {L W τ : ℝ}
    (hL : 0<L) (hW : 0<W) (hτ : 0<τ) (hR : τ/2≤L/W) :
    W*(Real.sqrt (W*L))⁻¹≤Real.sqrt (2/τ) := by
  rw [← div_eq_mul_inv,div_le_iff₀ (Real.sqrt_pos.2 (mul_pos hW hL))]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have h := (le_div_iff₀ hW).mp hR
  have h' := mul_le_mul_of_nonneg_left h (show 0≤(2/τ)*W by positivity)
  calc
    W^2 = ((2/τ)*W)*(τ/2*W) := by field_simp
    _ ≤ ((2/τ)*W)*L := h'
    _ = _ := by ring

set_option maxHeartbeats 8900000 in
theorem exists_crossoverBulkAngularSource_square_unclipping
    (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0)
    {δ τ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ) (hq₀ : q₀<1)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) (1-δ))
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWide : Tendsto W atTop atTop)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (a : ℕ→ℂ) (ha : ∀ᶠ n in atTop,‖a n‖≤1) :
    let l n := 1+L n
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let Ω n := J[l n]→G
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    ∀ (ε : ℝ),0<ε → ∀ (ζ : G→M) (Z : ∀ n,Ω n→V[l n]),
      CrossoverBulkCompactChartData (k+1) l q ε ζ Z → (∀ n,Measurable (Z n)) →
    let γ (n : ℕ) (y : Ω n) := crossoverCompactDecodedChartIncrements (Z n y)
    let w (n : ℕ) (y : Ω n) := {x | ∀ i,ginibreAngularStepEnergy (x i)<ε}.indicator
      (fun x ↦ Real.exp (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n x) (ζ ∘ x) x)) y
    let ν' n := (ν n).withDensity (fun y ↦ ENNReal.ofReal (w n y))
    (∀ n,Measurable (fun y ↦ ENNReal.ofReal (w n y))) →
    ∀ {B : ℝ≥0∞},B≠⊤ → (∀ᶠ n in atTop,(∫⁻ y,(ENNReal.ofReal (w n y))^2 ∂ν n)≤B) →
    ∃ e₀>0,e₀≤ε ∧ ∀ e>0,e≤e₀ →
      let C (n : ℕ) : Set (Ω n) := {y | (∀ i,ginibreAngularStepEnergy (y i)<e) ∧ ginibreOrderedFinProduct y=1}
      let U (n : ℕ) (u : G) (y : Ω n) := (C n).indicator (fun x ↦ Complex.exp
        (crossoverSchurShiftedRadialExponent (a n) d (W n)
          (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n x) 0 i.val))) y
      let R := Real.exp (crossoverSourceCompactOrbitalCap (Matrix.diagonal d))
      let hR : 0<R := Real.exp_pos _
      let E (n : ℕ) (u : G) (y : Ω n) := ‖U n u y-crossoverComplexClip R hR (U n u y)‖
      ∃ K : ℝ≥0∞,K≠⊤ ∧
        (∀ᶠ n in atTop,∀ u : G,(∫⁻ y,ENNReal.ofReal (‖U n u y‖^4) ∂ν' n)≤K) ∧
        ∀ u : G,(∀ᶠ n in atTop,Integrable (fun y ↦ (E n u y)^2) (ν' n)) ∧
          Tendsto (fun n ↦ ∫ y,(E n u y)^2 ∂ν' n) atTop (𝓝 0) := by
  intro l t Ω ν ε hε ζ Z hChart hZ γ w ν' hw B hB hW₂
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hLn : ∀ᶠ n in atTop,3≤l n+1 := (hl.eventually_ge_atTop 2).mono fun _ h ↦ by omega
  have hq₁ n : q n<1 := (hRange n).2.trans_lt (sub_lt_self _ hδ)
  let T := τ*((3:ℝ)/(2*(1-q₀)))
  have hT : 0<T := mul_pos hτ (by positivity)
  obtain ⟨ht,_,ht₀,_,hTime⟩ := tendsto_crossoverBulkCompactHeatSchedule
    (fun n ↦ l n+1) W q hW hWide hq₀ hq hq₁ hRatio
  have hTime' : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hTime
  have hRat : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one] using hRatio
  have hScale : ∀ᶠ n in atTop,W n*(Real.sqrt (W n*(l n+1:ℝ)))⁻¹≤Real.sqrt (2/τ) :=
    (hRat.eventually_const_le (half_lt_self hτ)).mono fun n hn ↦
      bulk_angular_source_scale_le (by positivity) (hW n) hτ hn
  obtain ⟨R₀,hR₀,K,hK,hMom⟩ := exists_eventually_lintegral_crossoverBulkAngularSource_pow_le
    (Nat.succ_pos k) d hd 4 (by decide) l hLn W hW (hWide.eventually_ge_atTop _) (Real.sqrt_nonneg _)
    hScale a ha ν Z hZ (fun n y ↦ ENNReal.ofReal (w n y)) hw hB hW₂
    (fun A hA ↦ exists_eventually_lintegral_exp_crossoverBulkChartDecodedAngularOperatorEnergy_le
      hT hA l hl t ht ht₀ hTime' q ζ Z hChart)
  obtain ⟨R₁,hR₁,hClosed⟩ := exists_crossoverSourceCompactChart_closure (k+1)
    (sub_nonneg.mpr hδ₁) (sub_lt_self 1 hδ)
  obtain ⟨m,A,hm,hm₁,hA,hMem⟩ := hChart.memory_bound
  obtain ⟨e₁,he₁,he₁ε,hSmall⟩ := exists_crossoverCenterCompactChart_radius_on_small_steps
    (k+1) l ζ Z hε (lt_min hR₀ hR₁) hm hm₁ hA hChart.log_near hMem
  obtain ⟨e₂,he₂,_,hRaw⟩ := exists_tendsto_integral_crossoverBulkCompact_shifted_radial_sub_orbital_anchored
    (k+1) (Nat.succ_pos k) d hd hδ hδ₁ hτ hq₀ q hq hRange L hL W hW hWide hRatio a ha ε hε ζ Z hChart
  refine ⟨min e₁ e₂,lt_min he₁ he₂,(min_le_left _ _).trans he₁ε,?_⟩
  intro e he he' C U R hR E
  have hC n : MeasurableSet (C n) := (measurableSet_ginibreAngularSmallStepChart e).inter
    ((measurable_ginibreOrderedFinProduct (l n+1)) (measurableSet_singleton 1))
  obtain ⟨e₃,hε₃,hHerm,hExp,_,_⟩ := hChart.reference_log
  have hMom' := hMom C hC (fun n y hy ↦ by
    have hStep i : ginibreAngularStepEnergy (y i)<e₁ := (hy.1 i).trans_le (he'.trans (min_le_left _ _))
    have hBounds i := hSmall n y hStep i
    exact ⟨hClosed (l n) (q n) (hRange n) (Z n y)
      (fun i ↦ (hBounds i).trans (min_le_right _ _)) ζ y (fun _ ↦ hHerm _)
      (fun i ↦ hExp _ ((hStep i).trans_le (he₁ε.trans hε₃))) (hChart.coordinate_transfer n y) hy.2,
      fun i ↦ (hBounds i).trans (min_le_left _ _)⟩)
  refine ⟨K,hK,hMom',?_⟩
  intro u
  let O := crossoverSourceCompactAnchoredOrbitalWeight u (Matrix.diagonal d)
  let Y n (y : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (γ n y)
  let V n := (C n).indicator (fun y ↦ O (Y n y))
  let A₀ n (y : Ω n) := Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n)
    (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y) 0 i.val))
  have hγ n : Measurable (γ n) := measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)
  have hU n : Measurable (U n u) := (Complex.continuous_exp.measurable.comp
    ((measurable_crossoverSchurShiftedRadialExponent _ _ _).comp (measurable_pi_iff.mpr fun i ↦
      measurable_const.mul ((measurable_ginibreGroupIntervalProduct _ 0 i.val).comp (hγ n))))).indicator (hC n)
  have hV n y : ‖V n y‖≤R := by
    by_cases hy : y∈C n
    · rw [show V n y=(C n).indicator (fun x ↦ O (Y n x)) y from rfl,indicator_of_mem hy]
      exact norm_crossoverSourceCompactAnchoredOrbitalWeight_le u (Matrix.diagonal d) _
    · simpa only [V,indicator_of_notMem hy,norm_zero] using hR.le
  have hNorm n y : ‖U n u y-V n y‖=‖(C n).indicator (fun x ↦ A₀ n x-
      Complex.exp (crossoverSourceCompactAnchoredOrbitalExponent u (Matrix.diagonal d) (Y n x))) y‖ := by
    by_cases hy : y∈C n
    · simp only [U,V,A₀,indicator_of_mem hy,O,Y,
        crossoverSourceCompactAnchoredOrbitalWeight_eq_exp_of_interpolated]
    · simp only [U,V,indicator_of_notMem hy,sub_zero]
  have hW₀ n y : 0≤w n y := indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _
  have hF n : ∀ᵐ y ∂ν n,ENNReal.ofReal (w n y)<⊤ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  obtain ⟨hI,hLim⟩ := hRaw e he (he'.trans (min_le_right _ _)) u
  have hI' : ∀ᶠ n in atTop,Integrable (fun y ↦ ‖U n u y-V n y‖) (ν' n) := by
    filter_upwards [hI] with n hn
    apply (integrable_withDensity_iff_integrable_smul' (hw n) (hF n)).mpr
    simpa only [ENNReal.toReal_ofReal (hW₀ n _),smul_eq_mul,hNorm] using hn
  have hLim' : Tendsto (fun n ↦ ∫ y,‖U n u y-V n y‖ ∂ν' n) atTop (𝓝 0) := by
    refine hLim.congr fun n ↦ ?_
    rw [integral_withDensity_eq_integral_toReal_smul (hw n) (hF n)]
    simp only [ENNReal.toReal_ofReal (hW₀ n _),smul_eq_mul,hNorm]
    rfl
  exact eventually_integrable_sq_and_tendsto_integral_sq_crossoverSource_clip_error ν' (fun n ↦ U n u) V
    hU hR hV hI' hLim' hK (hMom'.mono fun n hn ↦ hn u)

end NHBandPoisson
