module

public import NHBandPoisson.CrossoverConeQuadraticBridgeLimit
public import NHBandPoisson.CrossoverSourcePositiveTrueShiftedTests

/-! The uncut translated positive source tests converge against the
identified pinned heat law, with its exact pressure and normalization. -/

public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "U[" k "," l "]" => GinibreHermitianComponent k → RingIncrements (l+1)

theorem crossoverQuadraticFrameArray_normalize_map_eq_path_normalize
    (k l : ℕ) (q W : ℝ) (h : ginibreFrameQuadraticTangentMeasure k l q W univ<⊤) :
    ((crossoverQuadraticFrameArrayMeasure k l q W h).normalize).map
      (crossoverClosedTangentStatePath (k+1) l) = (crossoverQuadraticFramePathMeasure k l q W h).normalize := by
  let A := crossoverQuadraticFrameArrayMeasure k l q W h
  let Y := crossoverClosedTangentStatePath (k+1) l
  have hY : Measurable Y := measurable_crossoverClosedTangentStatePath _ _
  have hMass : (A.map Y).mass=A.mass := crossoverQuadraticFramePathMeasure_mass k l q W h
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map Y (A.normalize : Measure U[k+1,l]) = ((A.map Y).normalize : Measure X[k+1])
  rw [A.toMeasure_normalize_eq_of_nonzero (crossoverQuadraticFrameArrayMeasure_ne_zero k l q W h),
    (A.map Y).toMeasure_normalize_eq_of_nonzero (crossoverQuadraticFramePathMeasure_ne_zero k l q W h),
    Measure.map_smul (hf:=hY.aemeasurable),hMass]
  rfl

set_option maxHeartbeats 4300000 in
theorem tendsto_crossoverCone_truePositiveShiftedBridge_tests (k : ℕ)
    (a : ℕ → ℂ) {q₀ δ τ : ℝ} (hδ : 0<δ)
    (hBulk : ∀ n, ‖a n‖^2≤1-δ) (hQL : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (‖a n‖^2) (W n) univ<⊤)
    (D : M[k+1]) (hTrace : D.trace=0) (hUpper : D.IsUpperTriangular)
    {T : ℝ} (hT : 0<T) (hTime : 3*τ/(2*(1-q₀))=T) :
    let q n := ‖a n‖^2
    let μ n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let Y n := crossoverClosedTangentStatePath (k+1) (l n)
    let L n (u : U[k+1,l n]) := Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) u) *
      Real.exp (crossoverSourcePositiveShiftedExponent (W n:ℝ) (a n) D u)
    let Z n := ∫ u,L n u ∂(μ n : Measure U[k+1,l n])
    let Q := crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)
    let M₀ := ∫ x,Real.exp (-crossoverSourcePositiveContinuumCost D x) ∂(Q : Measure X[k+1])
    let c := Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+crossoverPositiveWickVariance k q₀/2))
    0<M₀ ∧ Tendsto Z atTop (𝓝 (c*M₀)) ∧
      (∀ᶠ n in atTop, Integrable (L n) (μ n : Measure U[k+1,l n]) ∧ 0<Z n) ∧
      ∀ ψ : BoundedContinuousFunction X[k+1] ℂ,
        let Iψ n := ∫ u, (L n u:ℂ)*ψ (Y n u) ∂(μ n : Measure U[k+1,l n])
        let Jψ := ∫ x, crossoverSourcePositiveContinuumWeight D x*ψ x ∂(Q : Measure X[k+1])
        Tendsto Iψ atTop (𝓝 ((c:ℂ)*Jψ)) ∧
          Tendsto (fun n ↦ Iψ n/(Z n:ℂ)) atTop (𝓝 (Jψ/(M₀:ℂ))) := by
  intro q μ Y L Z Q M₀ c
  have hq (n : ℕ) : 0≤q n := sq_nonneg _
  have hq₀ : 0≤q₀ := ge_of_tendsto hQL (Eventually.of_forall hq)
  have hδ' : δ≤1 := by linarith only [hBulk 0,hq 0]
  have hWr (n : ℕ) : 0<(W n:ℝ) := by exact_mod_cast hW n
  obtain ⟨σ,Q',hσ,hReference,hTest⟩ := exists_tendsto_crossoverPositiveTrueShiftedSourceTests k a hq₀ hδ hδ'
    hBulk hQL l W hL hW hWide hτ hRatio hFin D hTrace hUpper
  have hQ₀ := tendsto_crossoverQuadraticFramePathMeasure_normalize_endpointBridge_zero
    q hδ hq hBulk hQL l hL (fun n ↦ (W n:ℝ)) hWr hτ hRatio hT hTime (fun _ ↦ 0) k hFin
  have hQ : Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 Q) :=
    hQ₀.congr (fun n ↦ (crossoverQuadraticFrameArray_normalize_map_eq_path_normalize k (l n) (q n) (W n) (hFin n)).symm)
  have hEq : Q'=Q := tendsto_nhds_unique hReference hQ
  rw [hEq,hσ] at hTest
  let w (x : X[k+1]) := Real.exp (-crossoverSourcePositiveContinuumCost D x)
  have hWInt : Integrable w (Q : Measure X[k+1]) := by
    have hM : Measurable w := (continuous_crossoverSourcePositiveContinuumCost D).measurable.neg.exp
    refine (integrable_const (1:ℝ)).mono' hM.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (crossoverSourcePositiveContinuumCost_nonneg D x))
  have hM₀ : 0<M₀ := integral_exp_pos hWInt
  have hc : 0<c := Real.exp_pos _
  let one := BoundedContinuousFunction.const X[k+1] (1:ℂ)
  have hOne := hTest one
  change Tendsto (fun n ↦ ∫ u,(L n u:ℂ)*one (Y n u) ∂(μ n : Measure U[k+1,l n])) atTop
    (𝓝 ((c:ℂ)*(∫ x,(w x:ℂ)*one x ∂(Q : Measure X[k+1])))) at hOne
  have hDen : Tendsto (fun n ↦ (Z n:ℂ)) atTop (𝓝 ((c*M₀:ℝ):ℂ)) := by
    simpa only [one,BoundedContinuousFunction.const_apply,mul_one,integral_complex_ofReal,Complex.ofReal_mul,M₀,Z] using hOne
  have hMass : Tendsto Z atTop (𝓝 (c*M₀)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hDen
    simpa only [Function.comp_def,Complex.ofReal_re] using h
  refine ⟨hM₀,hMass,?_,?_⟩
  · filter_upwards [hMass.eventually_const_lt (half_lt_self (mul_pos hc hM₀))] with n hn
    have hZ : 0<Z n := (half_pos (mul_pos hc hM₀)).trans hn
    refine ⟨?_,hZ⟩
    by_contra! hI
    exact hZ.ne' (integral_undef hI)
  · intro ψ
    have hNum := hTest ψ
    refine ⟨hNum,?_⟩
    have hNZ : ((c*M₀:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (mul_pos hc hM₀).ne'
    have h := hNum.div hDen hNZ
    change Tendsto (fun n ↦ (∫ u,(L n u:ℂ)*ψ (Y n u) ∂(μ n : Measure U[k+1,l n]))/(Z n:ℂ))
      atTop (𝓝 (((c:ℂ)*(∫ x,crossoverSourcePositiveContinuumWeight D x*ψ x ∂(Q : Measure X[k+1])))/
        ((c*M₀:ℝ):ℂ))) at h
    rw [Complex.ofReal_mul,mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hc.ne')] at h
    exact h

end NHBandPoisson
