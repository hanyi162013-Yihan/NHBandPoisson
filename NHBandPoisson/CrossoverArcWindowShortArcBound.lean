module

public import NHBandPoisson.CrossoverArcActualJensen
public import NHBandPoisson.CrossoverArcWindowPalmPair

/-! The paper's short-arc coefficient bounds imply the window factorial
count estimate from a finite circle moment and intensity bound. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem crossoverRingArcShiftPalmMeasure_eq_mass_smul_probability {W l : ℕ} (hW : 0<W)
    (arc : Finset (Fin l)) (hArc : arc.Nonempty) (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0) (u : ℂ) :
    let ν := crossoverRingArcShiftPalmMeasure (W:=W) arc a ε u
    ν=(ν univ) • crossoverRingArcShiftPalmProbability arc a ε u := by
  intro ν
  have hPos := crossoverRingArcShiftPalmMeasure_univ_pos hW arc hArc a hε u
  have hTop := ((crossoverRingArcShiftPalmMeasure_univ_le hW arc hArc a hε u).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top W)
      (ENNReal.natCast_lt_top arc.card)) ENNReal.ofReal_lt_top)).ne
  change ν=(ν univ) • ((ν univ)⁻¹ • ν)
  rw [smul_smul,ENNReal.mul_inv_cancel hPos.ne' hTop,one_smul]

theorem lintegral_crossoverRingArcWindowFactorial_le_shortArcBound {W l : ℕ} (hW : 0<W)
    (arc : Finset (Fin l)) (hArc : arc.Nonempty) (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0)
    {D : Set ℂ} (hD : IsCompact D) {δ d T : ℝ} (hDiam : ∀ u∈D,∀ v∈D,‖v-u‖≤δ)
    (hδ : 0<δ) (hd : 0<d) (hd₁ : d≤1) (hT : 0<T)
    (c : ℂ→ℂ) (ρ : ℝ≥0∞)
    (hρ : ∀ u∈D,crossoverRingArcShiftPalmMeasure (W:=W) arc a ε u univ≤ρ)
    (hCircle : ∀ u∈D,∀ w∈sphere (0:ℂ) (2*δ),
      (∫⁻ A : BandMatrix W l,ENNReal.ofReal
        (‖crossoverTiltedPolynomial (crossoverArcPinnedCompanionPolynomial
          (crossoverRingArcPencilPolynomial arc A a ε) u) (c u) w‖^2)
        ∂crossoverRingArcShiftPalmProbability arc a ε u)≤
      ENNReal.ofReal (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue (Real.toNNReal T⁻¹))
        T d ((2*δ)^2)/d)) :
    let n (A : BandMatrix W l) := crossoverArcWindowEquationCount arc A a ε D
    (∫⁻ A,((n A*(n A-1):ℕ):ℝ≥0∞) ∂matrixLaw W l)≤
      ρ*volume D*ENNReal.ofReal ((2*δ^2/Real.log 2)*(d+T*d^2/6)) := by
  intro n
  let k := crossoverArcCircleHeatValue (Real.toNNReal T⁻¹)
  let C := crossoverArcShortArcSecondMoment k T d ((2*δ)^2)/d
  let B := ENNReal.ofReal ((2*δ^2/Real.log 2)*(d+T*d^2/6))
  have ht : 0<(Real.toNNReal T⁻¹ : ℝ≥0) := Real.toNNReal_pos.mpr (inv_pos.mpr hT)
  have hK := crossoverArcShortArcSecondMoment_bounds (continuous_crossoverArcCircleHeatValue ht)
    (crossoverArcCircleHeatValue_nonneg _) (crossoverArcCircleHeatValue_periodic _)
    (integral_crossoverArcCircleHeatValue ht) hd hd₁ hT.le (sq_nonneg (2*δ))
  have hC : 0<C := div_pos hK.1 hd
  have hLog : Real.log C/(2*Real.log 2)≤(2*δ^2/Real.log 2)*(d+T*d^2/6) := by
    have h := crossoverArcShortArcSecondMoment_log_le (continuous_crossoverArcCircleHeatValue ht)
      (crossoverArcCircleHeatValue_nonneg _) (crossoverArcCircleHeatValue_periodic _)
      (integral_crossoverArcCircleHeatValue ht) hd hd₁ hT.le (sq_nonneg (2*δ))
    have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
    calc
      _ ≤ (d+T*d^2/6)*(2*δ)^2/(2*Real.log 2) := div_le_div_of_nonneg_right h (by positivity)
      _ = _ := by ring
  have hLocal (u : ℂ) (hu : u∈D) :
      (∫⁻ A,(crossoverArcCompanionEquationCount arc A a ε u δ:ℝ≥0∞)
        ∂crossoverRingArcShiftPalmMeasure (W:=W) arc a ε u)≤ρ*B := by
    let g (A : BandMatrix W l) := (crossoverArcCompanionEquationCount arc A a ε u δ:ℝ≥0∞)
    have h := (lintegral_crossoverRingArcCompanionCount_le_log_circleMoment hW arc hArc a hε
      u (c u) hδ hC (hCircle u hu)).trans (ENNReal.ofReal_le_ofReal hLog)
    have hMeasure := crossoverRingArcShiftPalmMeasure_eq_mass_smul_probability hW arc hArc a hε u
    calc
      _ = (crossoverRingArcShiftPalmMeasure (W:=W) arc a ε u univ)*
          (∫⁻ A,g A ∂crossoverRingArcShiftPalmProbability arc a ε u) := by
        conv_lhs => rw [hMeasure,lintegral_smul_measure,smul_eq_mul]
      _ ≤ _ := by gcongr; exact hρ u hu
  calc
    _ ≤ ∫⁻ u in D,∫⁻ A,(crossoverArcCompanionEquationCount arc A a ε u δ:ℝ≥0∞)
        ∂crossoverRingArcShiftPalmMeasure (W:=W) arc a ε u :=
      lintegral_crossoverRingArcWindowFactorial_le_shiftPalm hW arc hArc a hε hD hDiam
    _ ≤ ∫⁻ _u in D,ρ*B := lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem hD.measurableSet] with u hu using hLocal u hu)
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]; unfold B; ac_rfl

end NHBandPoisson
