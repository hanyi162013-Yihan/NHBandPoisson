module

public import NHBandPoisson.CrossoverSourcePositiveActualShift

/-! The actual clipped positive integral with the translated source
converges against every bounded continuous test of the closed state. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal NNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => (C(unitInterval,Fin k→ℝ) × C(unitInterval,Fin k→Fin k→ℂ))
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

set_option maxHeartbeats 8100000 in
theorem exists_tendsto_crossoverPositiveClippedShiftedSourceTests
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (T : M[k+1]) (hT : T.trace = 0) (a : ℕ → ℂ) (ha : ∀ᶠ n in atTop, ‖a n‖ ≤ 1) :
    let μ (n : ℕ) := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let Y (n : ℕ) := crossoverClosedTangentStatePath (k+1) (l n)
    let f (n : ℕ) (u : U[k+1,l n]) := Real.exp (-W n*ginibreFrameExactClosedRemainder (q n) u)
    let g (n : ℕ) (u : U[k+1,l n]) := Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) T u)
    ∃ η₀ > 0, ∃ (σ : ℝ≥0) (Q : ProbabilityMeasure X[k+1]),
      (σ:ℝ) = crossoverPositiveWickVariance k q₀ ∧ Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 Q) ∧
      ∀ η > 0, η ≤ η₀ → ∀ ψ : BoundedContinuousFunction X[k+1] ℂ,
        Tendsto (fun n ↦ ∫ u in ginibreFrameClippingBox η, (f n u:ℂ)*(g n u:ℂ)*ψ (Y n u) ∂(μ n : Measure _)) atTop
          (𝓝 ((Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2)):ℂ)*
            ∫ x, crossoverSourcePositiveContinuumWeight T x*ψ x ∂(Q : Measure X[k+1]))) := by
  intro μ Y f g
  have hq₀' : q₀ ≤ 1-δ := le_of_tendsto hQL (.of_forall hBulk)
  obtain ⟨r,hr,σ,Q,hσ,hQ,hPressure⟩ := exists_tendsto_crossoverPositiveClippedLikelihoodTests_and_reference_with_variance
    k q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  obtain ⟨r',hr',hReplace⟩ := exists_integrableOn_and_tendsto_crossoverSourcePositive_shiftedSource_sub_zero
    q hq₀ hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio k hFin T hT a ha
  refine ⟨min r r',lt_min hr hr',σ,Q,hσ,hQ,?_⟩
  intro η hη hCut ψ
  obtain ⟨hI,hError⟩ := hReplace η hη (hCut.trans (min_le_right _ _))
  let v := crossoverSourcePositiveContinuumWeight T
  let b (n : ℕ) (u : U[k+1,l n]) := Real.exp (-crossoverSourcePositiveContinuumCost T (Y n u))
  let E (n : ℕ) : Set U[k+1,l n] := ginibreFrameClippingBox η
  let U (n : ℕ) (u : U[k+1,l n]) := (f n u:ℂ)*(g n u:ℂ)*ψ (Y n u)
  let V (n : ℕ) (u : U[k+1,l n]) := (f n u:ℂ)*(b n u:ℂ)*ψ (Y n u)
  have hV := hPressure hη (hCut.trans (min_le_left _ _)) (v*ψ)
  have hBase : Tendsto (fun n ↦ ∫ u in E n, V n u ∂(μ n : Measure _)) atTop
      (𝓝 ((Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2)):ℂ)*
        ∫ x, v x*ψ x ∂(Q : Measure X[k+1]))) := by
    change Tendsto (fun n ↦ ∫ u in E n, (f n u:ℂ)*(v (Y n u)*ψ (Y n u)) ∂(μ n : Measure _))
      atTop (𝓝 ((Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2)):ℂ)*
        ∫ x, v x*ψ x ∂(Q : Measure X[k+1]))) at hV
    have hEq (n : ℕ) (u : U[k+1,l n]) : V n u = (f n u:ℂ)*(v (Y n u)*ψ (Y n u)) := by
      change (f n u:ℂ)*(b n u:ℂ)*ψ (Y n u) = (f n u:ℂ)*((b n u:ℂ)*ψ (Y n u))
      exact mul_assoc _ _ _
    simpa only [hEq] using hV
  have hVmeas (n : ℕ) : Measurable (V n) := by
    let h := measurable_crossoverClosedTangentStatePath (k+1) (l n)
    have hf : Measurable (fun u ↦ (f n u:ℂ)) := Complex.continuous_ofReal.measurable.comp
      ((measurable_ginibreFrameExactClosedRemainder _).const_mul _).exp
    exact (hf.mul (v.continuous.measurable.comp h)).mul (ψ.continuous.measurable.comp h)
  have hUmeas (n : ℕ) : Measurable (U n) := by
    let h := measurable_crossoverClosedTangentStatePath (k+1) (l n)
    have hf : Measurable (fun u ↦ (f n u:ℂ)) := Complex.continuous_ofReal.measurable.comp
      ((measurable_ginibreFrameExactClosedRemainder _).const_mul _).exp
    have hg : Measurable (fun u ↦ (g n u:ℂ)) := Complex.continuous_ofReal.measurable.comp
      (measurable_crossoverSourcePositiveShiftedExponent _ _ _ hT).exp
    exact (hf.mul hg).mul (ψ.continuous.measurable.comp h)
  have hBound : ∀ᶠ n in atTop, ‖(∫ u in E n, U n u ∂(μ n : Measure _)) - (∫ u in E n, V n u ∂(μ n : Measure _))‖ ≤
      ‖ψ‖*(∫ u in E n, f n u*|g n u-b n u| ∂(μ n : Measure _)) := by
    filter_upwards [hI] with n hn
    have hf₀ (u : U[k+1,l n]) : 0 ≤ f n u := Real.exp_nonneg _
    have hb (u : U[k+1,l n]) : ‖(b n u:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (crossoverSourcePositiveContinuumCost_nonneg _ _))
    have hB (u : U[k+1,l n]) : ‖V n u‖ ≤ f n u*‖ψ‖ := by
      unfold V
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hf₀ u)]
      exact mul_le_mul ((mul_le_mul_of_nonneg_left (hb u) (hf₀ u)).trans_eq (mul_one _))
        (BoundedContinuousFunction.norm_coe_le_norm ψ _) (norm_nonneg _) (hf₀ u)
    have hV' : IntegrableOn (V n) (E n) (μ n : Measure _) :=
      (hn.1.mul_const ‖ψ‖).mono' (hVmeas n).aestronglyMeasurable (.of_forall hB)
    have hD (u : U[k+1,l n]) : ‖U n u-V n u‖ ≤ ‖ψ‖*(f n u*|g n u-b n u|) := by
      unfold U V
      rw [← sub_mul,← mul_sub,norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (hf₀ u),Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm ψ _) (by positivity)).trans_eq (by ring)
    have hD' : IntegrableOn (fun u ↦ U n u-V n u) (E n) (μ n : Measure _) :=
      (hn.2.const_mul ‖ψ‖).mono' ((hUmeas n).sub (hVmeas n)).aestronglyMeasurable (.of_forall hD)
    have hU' : IntegrableOn (U n) (E n) (μ n : Measure _) := by
      have hEq : (fun u ↦ U n u-V n u) + V n = U n := by
        ext u
        exact sub_add_cancel _ _
      rw [← hEq]
      exact hD'.add hV'
    rw [← integral_sub hU' hV']
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hD'.norm (hn.2.const_mul _) hD).trans_eq ?_)
    rw [integral_const_mul]
  have hD₀ : Tendsto (fun n ↦ (∫ u in E n, U n u ∂(μ n : Measure _)) - (∫ u in E n, V n u ∂(μ n : Measure _))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hBound (by simpa only [mul_zero] using hError.const_mul ‖ψ‖)
  have h := hD₀.add hBase
  simpa only [zero_add,sub_add_cancel,E,U] using h

end NHBandPoisson
