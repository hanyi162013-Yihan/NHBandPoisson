module

public import NHBandPoisson.CrossoverPositiveFrameContiguity

/-! The actual normalized nonlinear frame law, pushed to physical paths,
has the same bounded continuous test limit as the quadratic reference
at every fixed rank and positive critical ratio. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

local notation "U[" k "," n "]" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))
local notation "X[" k "]" => (C(unitInterval,Fin k→ℝ) × C(unitInterval,Fin k→Fin k→ℂ))

theorem integral_ginibreFrameNormalizedTrueTangentMeasure_eq_ratio {k l W : ℕ} {q : ℝ}
    (hF : ginibreFrameQuadraticTangentMeasure k l q W univ < ⊤)
    (f : U[k,l] → ℂ) :
    let M := crossoverQuadraticFrameArrayMeasure k l q W hF
    let μ := (M.normalize : Measure U[k,l])
    let L (v : U[k,l]) := Real.exp (-(W:ℝ)*ginibreFrameExactClosedRemainder q v)
    Integrable L μ →
      (∫ v, f v ∂ginibreFrameNormalizedTrueTangentMeasure k l W q) =
        (∫ v, (L v:ℂ)*f v ∂μ) / ((∫ v, L v ∂μ : ℝ):ℂ) := by
  intro M μ L hI
  have hL : Measurable L := ((measurable_ginibreFrameExactClosedRemainder q).const_mul _).exp
  have hp (v : U[k,l]) : 0 ≤ L v := Real.exp_nonneg _
  let D := μ.withDensity (fun v ↦ ENNReal.ofReal (L v))
  have hM : ginibreFrameQuadraticTangentMeasure k l q W = (M.mass:ℝ≥0∞) • μ :=
    congrArg (fun B : FiniteMeasure U[k,l] ↦ (B:Measure U[k,l])) M.self_eq_mass_smul_normalize
  have hT : ginibreFrameTrueTangentMeasure k l W q = (M.mass:ℝ≥0∞) • D := by
    rw [ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity,hM,withDensity_smul_measure]
  have hD : (D univ).toReal = ∫ v, L v ∂μ := by
    change (μ.withDensity _ univ).toReal = _
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hI
      (ae_of_all _ hp),ENNReal.toReal_ofReal (integral_nonneg hp)]
  have hZ : (∫ v, f v ∂D) = ∫ v, (L v:ℂ)*f v ∂μ := by
    rw [show D = μ.withDensity _ from rfl,integral_withDensity_eq_integral_toReal_smul hL.ennreal_ofReal
      (ae_of_all _ fun v ↦ ENNReal.ofReal_lt_top)]
    simp_rw [fun v ↦ ENNReal.toReal_ofReal (hp v),Complex.real_smul]
  have hmass : (M.mass:ℝ) ≠ 0 := by
    exact_mod_cast (FiniteMeasure.mass_nonzero_iff M).mpr (crossoverQuadraticFrameArrayMeasure_ne_zero k l q W hF)
  rw [ginibreFrameNormalizedTrueTangentMeasure,hT,Measure.smul_apply,smul_eq_mul,integral_smul_measure,
    integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.coe_toReal,hD,hZ]
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,mul_inv_rev,div_eq_inv_mul]
  rw [← mul_assoc, mul_assoc _ _ ((M.mass:ℝ):ℂ),inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hmass),mul_one]

theorem exists_tendsto_integral_ginibreFrameNormalizedTruePath
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top k (l n) hδ hδ' (hq n) (hBulk n)
      (by exact_mod_cast hW n : 0 < (W n:ℝ))
    let μ n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let Y n := crossoverClosedTangentStatePath (k+1) (l n)
    ∃ Q : ProbabilityMeasure X[k+1], Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 Q) ∧
      ∀ f : BoundedContinuousFunction X[k+1] ℂ, Tendsto
        (fun n ↦ ∫ v, f (Y n v) ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) (q n)) atTop
          (𝓝 (∫ y, f y ∂(Q : Measure X[k+1]))) := by
  intro hFin μ Y
  obtain ⟨σ,Q,hQ,hT⟩ := exists_tendsto_crossoverPositiveTrueLikelihoodTests_and_reference k q hq₀
    (le_of_tendsto hQL (.of_forall hBulk)) hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  let L (n : ℕ) (v : U[k,l n]) := Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) v)
  let c := Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2))
  have hc : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hOne := hT (BoundedContinuousFunction.const X[k+1] (1:ℂ))
  have hDen : Tendsto (fun n ↦ ((∫ v, L n v ∂(μ n:Measure U[k,l n]) : ℝ):ℂ)) atTop (𝓝 (c:ℂ)) := by
    simpa only [L,c,BoundedContinuousFunction.const_apply,mul_one,integral_complex_ofReal,integral_const,
      probReal_univ,one_smul] using hOne
  have hNZ := hDen.eventually_ne hc
  refine ⟨Q,hQ,fun f ↦ ?_⟩
  have h := (hT f).div hDen hc
  change Tendsto _ atTop (𝓝 (((c:ℂ)*(∫ y, f y ∂(Q:Measure X[k+1])))/(c:ℂ))) at h
  rw [mul_div_cancel_left₀ _ hc] at h
  apply h.congr'
  filter_upwards [hNZ] with n hn
  have hI : Integrable (L n) (μ n:Measure U[k,l n]) := by
    by_contra hi
    exact hn (by rw [integral_undef hi,Complex.ofReal_zero])
  exact (integral_ginibreFrameNormalizedTrueTangentMeasure_eq_ratio (hFin n) _ hI).symm

end NHBandPoisson
