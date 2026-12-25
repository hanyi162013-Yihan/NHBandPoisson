module

public import NHBandPoisson.CrossoverPositiveDefectHaarReadout
public import NHBandPoisson.CrossoverPositiveUnnormalizedPressure
public import NHBandPoisson.GinibreFrameTrueTangentMeasure

/-! At a positive critical aspect ratio the exact nonlinear positive frame
measure is contiguous to the quadratic reference. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

local notation "U[" k "," n "]" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))
local notation "X[" k "]" => (C(unitInterval, Fin k → ℝ) × C(unitInterval, Fin k → Fin k → ℂ))

theorem ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity (k l W : ℕ) (q : ℝ) :
    ginibreFrameTrueTangentMeasure k l W q =
      (ginibreFrameQuadraticTangentMeasure k l q W).withDensity (fun u ↦
        ENNReal.ofReal (Real.exp (-(W:ℝ)*ginibreFrameExactClosedRemainder q u))) := by
  unfold ginibreFrameTrueTangentMeasure ginibreFrameQuadraticTangentMeasure
  rw [← withDensity_mul _ (measurable_ginibreFrameQuadraticLikelihood _ _).ennreal_ofReal
    (((measurable_ginibreFrameExactClosedRemainder _).const_mul _).exp.ennreal_ofReal)]
  congr 1
  funext u
  exact ginibreFrameClosedLikelihood_eq_quadratic_mul_remainder W q u

private theorem setLIntegral_le_sqrt_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (B D : Set Ω) :
    (∫⁻ u in B ∩ D, f u ∂μ) ≤ (∫⁻ u in B, f u ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) * (μ D)^(1/2:ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (B ∩ D))
    Real.HolderConjugate.two_two hf.aemeasurable (g := fun _ ↦ (1:ℝ≥0∞)) measurable_const.aemeasurable
  simp only [Pi.mul_apply, mul_one, one_mul, ENNReal.one_rpow,lintegral_const,Measure.restrict_apply_univ] at h
  exact h.trans (mul_le_mul' (ENNReal.rpow_le_rpow
    (lintegral_mono_set inter_subset_left) (by norm_num)) (ENNReal.rpow_le_rpow
    (measure_mono inter_subset_right) (by norm_num)))

theorem tendsto_ginibreFrameTrueTangentMeasure_of_quadratic_null
    (k : ℕ) (q : ℕ → ℝ) {δ H : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hH : 0 < H)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ) (l W : ℕ → ℕ)
    (hL : Tendsto l atTop atTop) (hWide : Tendsto (fun n ↦ (W n : ℝ)) atTop atTop)
    (hRatio : ∀ᶠ n in atTop, ((l n+1:ℕ):ℝ) / (W n:ℝ) ≤ H)
    (S : ∀ n, Set U[k,l n])
    (hSmall : Tendsto (fun n ↦ ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) (S n))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ginibreFrameTrueTangentMeasure k (l n) (W n) (q n) (S n)) atTop (𝓝 0) := by
  let P n := ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n)
  let M n := ginibreFrameTrueTangentMeasure k (l n) (W n) (q n)
  let f (n : ℕ) (u : U[k,l n]) := ENNReal.ofReal (Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) u))
  have hf n : Measurable (f n) := (((measurable_ginibreFrameExactClosedRemainder _).const_mul _).exp).ennreal_ofReal
  obtain ⟨η,C,hη,hC,hBound⟩ := exists_lintegral_ginibreFrameExactClosedRemainder_le_of_ratio_le
    (H := H) hδ hδ' k 2
  let B (n : ℕ) : Set U[k,l n] := ginibreFrameClippingBox η
  let D n := toMeasurable (P n) (S n)
  have hD n : MeasurableSet (D n) := measurableSet_toMeasurable _ _
  have hB n : MeasurableSet (B n) := measurableSet_ginibreFrameClippingBox η
  have hTail := tendsto_lintegral_crossoverPositiveExactLikelihood_offBox k q hδ hδ' hH hη hq hBulk l W hL hWide hRatio
  change Tendsto (fun n ↦ ∫⁻ u in (B n)ᶜ, f n u ∂P n) atTop (𝓝 0) at hTail
  let K := (ENNReal.ofReal C)^(1/2:ℝ)
  have hK : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hsqrt : Tendsto (fun n ↦ (P n (S n))^(1/2:ℝ)) atTop (𝓝 0) := by
    simpa only [P,Function.comp_def,ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1/2:ℝ))] using
      (ENNReal.continuous_rpow_const (y := (1/2:ℝ))).continuousAt.tendsto.comp hSmall
  have hlim := ((ENNReal.continuous_const_mul hK).continuousAt.tendsto.comp hsqrt).add hTail
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [Function.comp_def,mul_zero,zero_add] using hlim) (.of_forall fun _ ↦ zero_le)
  filter_upwards [hRatio,hL.eventually_ge_atTop 2,hWide.eventually_gt_atTop 0] with n hR hLn hWn
  have hρ (u : U[k,l n]) : f n u ^ (2:ℝ) =
      ENNReal.ofReal (Real.exp (-(2:ℝ)*(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) u)) := by
    rw [show (2:ℝ) = (2:ℕ) by norm_num, ENNReal.rpow_natCast, pow_two]
    dsimp [f]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  have hMom : (∫⁻ u in B n, (f n u)^(2:ℝ) ∂P n) ≤ ENNReal.ofReal C := by
    simp_rw [hρ]
    exact hBound (by omega) (hq n) (hBulk n) hWn hη le_rfl (by simpa using hR)
  have hSub : S n ⊆ B n ∩ D n ∪ (B n)ᶜ := by
    intro u hu
    by_cases hx : u ∈ B n
    · exact Or.inl ⟨hx,subset_toMeasurable _ _ hu⟩
    · exact Or.inr hx
  calc
    M n (S n) ≤ M n (B n ∩ D n) + M n (B n)ᶜ := (measure_mono hSub).trans (measure_union_le _ _)
    _ = (∫⁻ u in B n ∩ D n, f n u ∂P n) + ∫⁻ u in (B n)ᶜ, f n u ∂P n := by
      dsimp only [M]
      rw [ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity,withDensity_apply _ ((hB n).inter (hD n)),
        withDensity_apply _ (hB n).compl]
    _ ≤ K*(P n (S n))^(1/2:ℝ) + ∫⁻ u in (B n)ᶜ, f n u ∂P n := by
      gcongr
      have e := setLIntegral_le_sqrt_moment (P n) (hf n) (B n) (D n)
      rw [show P n (D n) = P n (S n) from measure_toMeasurable _] at e
      exact e.trans (mul_le_mul' (ENNReal.rpow_le_rpow hMom (by norm_num)) le_rfl)

/-- At positive critical aspect the unnormalized nonlinear positive
partition has a finite, strictly positive limit. -/
theorem exists_tendsto_ginibreFrameTrueTangentMeasure_univ
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    ∃ m > 0, Tendsto (fun n ↦ ginibreFrameTrueTangentMeasure k (l n) (W n) (q n) univ)
      atTop (𝓝 (ENNReal.ofReal m)) := by
  obtain ⟨A,σ,hA,_,hTest⟩ := exists_tendsto_crossoverPositiveUnnormalizedLikelihoodTests k q
    hq₀ (le_of_tendsto hQL (.of_forall hBulk)) hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio
  let P n := ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n)
  let L (n : ℕ) (u : U[k,l n]) := Real.exp (-(W n:ℝ) * ginibreFrameExactClosedRemainder (q n) u)
  let c := Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2))
  let m := c * (A.mass:ℝ)
  have hAm : 0 < A.mass := pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff A).mpr hA)
  have hm : 0 < m := mul_pos (Real.exp_pos _) (by exact_mod_cast hAm)
  have hOne := hTest (BoundedContinuousFunction.const X[k+1] (1:ℂ))
  have hCL : Tendsto (fun n ↦ ((∫ u, L n u ∂P n : ℝ):ℂ)) atTop (𝓝 (m:ℂ)) := by
    simp only [BoundedContinuousFunction.const_apply, mul_one,integral_complex_ofReal,
      integral_const, Complex.real_smul] at hOne
    simpa only [m,c,L,P,Complex.ofReal_mul,Complex.ofReal_one,mul_one,FiniteMeasure.mass,
      measureReal_def,FiniteMeasure.coeFn_def,ENNReal.toReal] using hOne
  have hR : Tendsto (fun n ↦ ∫ u, L n u ∂P n) atTop (𝓝 m) := by
    simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.continuousAt.tendsto.comp hCL
  refine ⟨m,hm,(ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR).congr' ?_⟩
  filter_upwards [hR.eventually_const_lt hm] with n hn
  have hI : Integrable (L n) (P n) := by
    by_contra hi
    exact hn.ne' (integral_undef hi)
  rw [ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)

theorem tendsto_ginibreFrameNormalizedTrueTangentMeasure_of_quadratic_null
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (S : ∀ n, Set U[k,l n])
    (hSmall : Tendsto (fun n ↦ ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n)
      (hFin n)).normalize : Measure U[k,l n]).real (S n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) (q n) (S n))
      atTop (𝓝 0) := by
  let P n := ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n)
  let M n := crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)
  let T n := ginibreFrameTrueTangentMeasure k (l n) (W n) (q n)
  have hScale n : P n (S n) = ((M n).mass:ℝ≥0∞) * ((M n).normalize:Measure _) (S n) := by
    change ((M n : Measure _) (S n)) = _
    have e := congrArg (fun t : ℝ≥0 ↦ (t:ℝ≥0∞)) ((M n).self_eq_mass_mul_normalize (S n))
    simpa only [ENNReal.coe_mul,FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using e
  have hP : Tendsto (fun n ↦ ((M n).normalize:Measure _) (S n)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hSmall
    simpa only [Function.comp_def,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_zero,M] using h
  have hR := hRatio.eventually_le_const (lt_add_of_pos_right τ zero_lt_one)
  obtain ⟨C,hC,hBound⟩ := exists_ginibreFrameQuadraticTangentMeasure_univ_le (H := τ+1) hδ hδ' k
  have hRaw : Tendsto (fun n ↦ P n (S n)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp hP
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_def,mul_zero] using h) (.of_forall fun _ ↦ zero_le)
    filter_upwards [hR] with n hn
    rw [hScale]
    have hM : ((M n).mass:ℝ≥0∞) = P n univ := (M n).ennreal_coeFn_eq_coeFn_toMeasure univ
    rw [hM]
    exact mul_le_mul' (hBound (hq n) (hBulk n) (by exact_mod_cast hW n) hn) le_rfl
  have hT : Tendsto (fun n ↦ T n (S n)) atTop (𝓝 0) :=
    tendsto_ginibreFrameTrueTangentMeasure_of_quadratic_null k q hδ hδ' (by positivity : 0 < τ+1)
      hq hBulk l W hL hWide (by simpa using hR) S hRaw
  obtain ⟨m,hm,hMass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k q hq₀ hδ hδ' hq hBulk
    hQL l W hL hW hWide hτ hRatio
  have hC' : (ENNReal.ofReal (m/2))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (half_pos hm)).ne'
  have h := (ENNReal.continuous_const_mul hC').continuousAt.tendsto.comp hT
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [Function.comp_def,mul_zero] using h) (.of_forall fun _ ↦ zero_le)
  filter_upwards [hMass.eventually_const_le (ENNReal.ofReal_lt_ofReal_iff hm |>.mpr (half_lt_self hm))]
    with n hn
  rw [ginibreFrameNormalizedTrueTangentMeasure, Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr hn) le_rfl

end NHBandPoisson
