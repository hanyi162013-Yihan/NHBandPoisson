module

public import NHBandPoisson.RingProfileExponentialMoment
public import NHBandPoisson.GammaMarkedRegression

/-! Apply the increment exponential moment directly to the ordinary
Gaussian eigenpair counting measure. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 1100000 in
theorem exists_lintegral_expMaxIncrement_counting_le (p : ℕ) (δ : ℝ) (hδ : 0<δ) (hδ' : δ<1) :
    ∃ (C : ℝ) (W₀ : ℕ), 0<C ∧ 4≤W₀ ∧
      ∀ n k : ℕ, W₀≤n+2 → 4≤k+1 → k+1≤(n+2)^p →
        ∀ (i : Site (n+2) (k+1)) {f : ℂ → ℝ≥0∞}, Measurable f →
          (∀ z, z∉bulk δ → f z=0) →
          (∫⁻ e, ENNReal.ofReal (Real.exp (maxRingLogMassIncrement
            (pinnedVector i (pinnedCoordinates i e))))*f e.1 ∂rightEigenpairCountingMeasure (n+2) (k+1))≤
            ENNReal.ofReal C*∫⁻ e, f e.1 ∂rightEigenpairCountingMeasure (n+2) (k+1) := by
  obtain ⟨C,W₀,hC,hW₀,hMoment⟩ := exists_lintegral_expNorm_ringProfileWeight_le p δ hδ hδ'
  refine ⟨C,W₀,hC,hW₀,?_⟩
  intro n k hWidth hLen hPoly i f hf hSupp
  let P (y : Fin k → ℝ) := ENNReal.ofReal (Real.exp ‖(pinnedIncrementEquiv k y).val‖)
  let Q (y : RingIncrements (k+1)) := ENNReal.ofReal (Real.exp ‖y.val‖)
  let F (p : ℂ × (Fin k → ℝ)) := P p.2*f p.1
  have hQ : Measurable Q := ENNReal.measurable_ofReal.comp measurable_subtype_coe.norm.exp
  have hP : Measurable P := hQ.comp (pinnedIncrementEquiv k).continuous.measurable
  have hF : Measurable F := (hP.comp measurable_snd).mul (hf.comp measurable_fst)
  have hAe : ∀ᵐ e ∂rightEigenpairCountingMeasure (n+2) (k+1),
      ENNReal.ofReal (Real.exp (maxRingLogMassIncrement (pinnedVector i (pinnedCoordinates i e))))*f e.1
        =F (e.1,markedLogMassProfile e.2) := by
    filter_upwards [ae_counting_markedLogMassProfile_eq_pinned (by omega : 0<n+2) hLen i] with e he
    unfold maxRingLogMassIncrement F P
    rw [pinnedIncrementEquiv_val,he,logMassIncrements_eq_pinnedProfile]
    rfl
  rw [lintegral_congr_ae hAe,lintegral_countingMeasure_logMassDensity n k hLen hF]
  let U (p : ℂ × (Fin k → ℝ)) := f p.1
  have hU : Measurable U := hf.comp measurable_fst
  have hUnweighted := lintegral_countingMeasure_logMassDensity n k hLen hU
  change (∫⁻ e : EigenpairMark (n+2) (k+1), f e.1 ∂rightEigenpairCountingMeasure (n+2) (k+1))=
    pinnedChartMassConstant n k*∫⁻ z, ∫⁻ y : Fin k → ℝ, logProfileWeight n k (z,y)*f z at hUnweighted
  rw [hUnweighted]
  rw [mul_comm (ENNReal.ofReal C),mul_assoc]
  apply mul_le_mul' le_rfl
  let S (p : ℂ × (Fin k → ℝ)) := logProfileWeight n k p*f p.1
  have hS : Measurable S := (measurable_logProfileWeight n k).mul (hf.comp measurable_fst)
  have hI : Measurable (fun z : ℂ ↦ ∫⁻ y : Fin k → ℝ, S (z,y)) := hS.lintegral_prod_right'
  change _ ≤ (∫⁻ z, ∫⁻ y, S (z,y))*ENNReal.ofReal C
  rw [mul_comm _ (ENNReal.ofReal C),← lintegral_const_mul _ hI]
  apply lintegral_mono
  intro z
  change (∫⁻ y : Fin k → ℝ, logProfileWeight n k (z,y)*F (z,y))≤
    ENNReal.ofReal C*(∫⁻ y : Fin k → ℝ, logProfileWeight n k (z,y)*f z)
  by_cases hz : z∈bulk δ
  · have hR := measurable_ringProfileWeight n k z
    have hE := (pinnedIncrementEquiv k).continuous.measurable
    have hR' : Measurable (fun y : Fin k → ℝ ↦ ringProfileWeight n k z (pinnedIncrementEquiv k y)) := hR.comp hE
    let K := profileSpectralWeight n k z*f z
    have h₁ (y : Fin k → ℝ) : logProfileWeight n k (z,y)*F (z,y)=
        K*(P y*ringProfileWeight n k z (pinnedIncrementEquiv k y)) := by
      rw [logProfileWeight_eq_ringProfileWeight]
      unfold F K
      dsimp only
      ac_rfl
    have h₂ (y : Fin k → ℝ) : logProfileWeight n k (z,y)*f z=
        K*ringProfileWeight n k z (pinnedIncrementEquiv k y) := by
      rw [logProfileWeight_eq_ringProfileWeight]
      unfold K
      ac_rfl
    simp_rw [h₁,h₂]
    have hT : Measurable (fun y : Fin k → ℝ ↦ P y*ringProfileWeight n k z (pinnedIncrementEquiv k y)) :=
      hP.mul hR'
    have hYR : Measurable (fun y : RingIncrements (k+1) ↦ Q y*ringProfileWeight n k z y) :=
      hQ.mul hR
    have hEq := lintegral_pinnedIncrementMeasure hYR
    change (∫⁻ y, Q y*ringProfileWeight n k z y ∂pinnedIncrementMeasure k)=
      ∫⁻ y : Fin k → ℝ, P y*ringProfileWeight n k z (pinnedIncrementEquiv k y) at hEq
    rw [lintegral_const_mul _ hT,lintegral_const_mul _ hR',mul_left_comm (ENNReal.ofReal C),
      ← hEq,← lintegral_pinnedIncrementMeasure hR]
    exact mul_le_mul' le_rfl (hMoment n k hWidth hLen hPoly z hz)
  · simp [F,hSupp z hz]

end NHBandPoisson
