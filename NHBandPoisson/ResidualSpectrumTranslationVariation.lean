module

public import NHBandPoisson.GaussianTraceTranslationVariation
public import NHBandPoisson.ResidualSpectrumObservation

/-! The joint eigenvalue and residual observation law has a uniform
translation bound at the scale of the independent trace Gaussian. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped NNReal Topology

namespace NHBandPoisson

variable {W L : ℕ} {X : Type*} [MeasurableSpace X]

theorem tvDist_residualSpectrumObservationLaw_translate_of_independentScalarShift
    (hW : 0 < W) (hL : 0 < L) (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    {σ : ℝ≥0} (hσ : 0 < σ) {F : BandMatrix W L → X} (hF : Measurable F) (a : ℂ) :
    let P := residualSpectrumObservationLaw (((circularGaussian σ).prod μ).map addScalarMatrix) F
    tvDist (P.map (fun p ↦ (p.1+a,p.2))) P ≤ Real.sqrt (Real.exp (‖a‖^2/(σ:ℝ))-1) := by
  dsimp only
  let γ := circularGaussian σ
  let Q := residualSpectrumObservationLaw μ F
  let S (u : ℂ × (ℂ × X)) := (u.2.1+u.1,u.2.2)
  let T (p : ℂ × X) := (p.1+a,p.2)
  let A (z : ℂ) := z+a
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_residualSpectrumObservationLaw hW hL μ hF
  have hA : Measurable A := measurable_id.add measurable_const
  have hS : Measurable S := (measurable_snd.fst.add measurable_fst).prodMk measurable_snd.snd
  have hT : Measurable T := (measurable_fst.add measurable_const).prodMk measurable_snd
  have hPair : Measurable (Prod.map A (id : ℂ × X → ℂ × X)) := by
    exact (hA.comp measurable_fst).prodMk measurable_snd
  have hTranslate : ((γ.prod Q).map S).map T = ((γ.map A).prod Q).map S := by
    rw [Measure.map_map hT hS]
    have hEq : T ∘ S = S ∘ Prod.map A id := by
      funext p
      change (p.2.1+p.1+a,p.2.2) = (p.2.1+(p.1+a),p.2.2)
      rw [add_assoc]
    rw [hEq, ← Measure.map_map hS hPair, ← Measure.map_prod_map γ Q hA measurable_id, Measure.map_id]
  rw [residualSpectrumObservationLaw_independent_scalarShift μ γ hF]
  change tvDist (((γ.prod Q).map S).map T) ((γ.prod Q).map S) ≤ _
  rw [hTranslate]
  refine (tvDist_map_le_of_measurable _ _ hS).trans ?_
  have hSwap := tvDist_map_le_of_measurable (Q.prod (γ.map A)) (Q.prod γ) measurable_swap
  rw [Measure.prod_swap, Measure.prod_swap, tvDist_prod_left_eq_of_probability] at hSwap
  exact hSwap.trans (tvDist_circularGaussian_translate_le hσ a)

theorem tvDist_ringResidualSpectrumObservationLaw_translate
    (hW : 0 < W) (hL : 0 < L) {F : BandMatrix W L → X} (hF : Measurable F) (a : ℂ) :
    let P := residualSpectrumObservationLaw (matrixLaw W L) F
    tvDist (P.map (fun p ↦ (p.1+a,p.2))) P ≤
      Real.sqrt (Real.exp (‖a‖^2/(traceShiftVariance W L:ℝ))-1) := by
  rw [matrixLaw_eq_map_independentTraceShift hW hL]
  exact tvDist_residualSpectrumObservationLaw_translate_of_independentScalarShift hW hL _
    (traceShiftVariance_pos hW hL) hF a

theorem tvDist_openResidualSpectrumObservationLaw_translate
    (hW : 0 < W) (hL : 0 < L) {F : BandMatrix W L → X} (hF : Measurable F) (a : ℂ) :
    let P := residualSpectrumObservationLaw (openMatrixLaw W L) F
    tvDist (P.map (fun p ↦ (p.1+a,p.2))) P ≤
      Real.sqrt (Real.exp (‖a‖^2/(traceShiftVariance W L:ℝ))-1) := by
  rw [openMatrixLaw_eq_map_independentTraceShift hW hL]
  exact tvDist_residualSpectrumObservationLaw_translate_of_independentScalarShift hW hL _
    (traceShiftVariance_pos hW hL) hF a

theorem tendsto_tvDist_residualSpectrumObservationLaw_translate_of_traceScale
    (W L : ℕ → ℕ) (hW : ∀ n, 0 < W n) (hL : ∀ n, 0 < L n)
    (F : ∀ n, BandMatrix (W n) (L n) → X) (hF : ∀ n, Measurable (F n))
    (a : ℕ → ℂ) (hSmall : Tendsto (fun n ↦ ‖a n‖^2/(traceShiftVariance (W n) (L n):ℝ))
      atTop (𝓝 0)) (openBoundary : ℕ → Bool) :
    let P (n : ℕ) := residualSpectrumObservationLaw
      (if openBoundary n then openMatrixLaw (W n) (L n) else matrixLaw (W n) (L n)) (F n)
    Tendsto (fun n ↦ tvDist ((P n).map (fun p ↦ (p.1+a n,p.2))) (P n)) atTop (𝓝 0) := by
  intro P
  have hB : Tendsto (fun n ↦ Real.sqrt (Real.exp (‖a n‖^2/(traceShiftVariance (W n) (L n):ℝ))-1))
      atTop (𝓝 0) := by
    have h := ((Real.continuous_exp.tendsto 0).comp hSmall).sub_const (1:ℝ)
    have h' := h.sqrt
    rw [Real.exp_zero, sub_self, Real.sqrt_zero] at h'
    exact h'
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) hB
  cases hb : openBoundary n
  · simpa [P,hb] using tvDist_ringResidualSpectrumObservationLaw_translate (hW n) (hL n) (hF n) (a n)
  · simpa [P,hb] using tvDist_openResidualSpectrumObservationLaw_translate (hW n) (hL n) (hF n) (a n)

end NHBandPoisson

