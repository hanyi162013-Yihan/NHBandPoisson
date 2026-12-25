module

public import NHBandPoisson.PoissonDirectionRingCounting

/-! Counting-measure transfer for an arbitrary nonnegative test of the
spectral point, log increments and deleted share. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


variable {m k : ℕ}

theorem counting_step (hk : 4≤k+1)
    {F : ℂ × RingIncrements (k+1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (p.1,pinnedIncrementEquiv k (markedLogMassProfile p.2))
      ∂rightEigenpairCountingMeasure (m+2) (k+1)) =
      pinnedChartMassConstant m k * ∫⁻ z, profileSpectralWeight m k z *
        ∫⁻ y, ringProfileWeight m k z y * F (z,y) ∂pinnedIncrementMeasure k := by
  let E := pinnedIncrementEquiv k
  have he : Measurable E := E.continuous.measurable
  let U (p : ℂ × (Fin k → ℝ)) := F (p.1,E p.2)
  have hU : Measurable U := hF.comp (measurable_fst.prodMk (he.comp measurable_snd))
  refine (lintegral_countingMeasure_logMassDensity m k hk hU).trans ?_
  apply congrArg (pinnedChartMassConstant m k * ·)
  refine lintegral_congr fun z ↦ ?_
  let J (y : RingIncrements (k+1)) := ringProfileWeight m k z y * F (z,y)
  have hJ : Measurable J := (measurable_ringProfileWeight m k z).mul
    (hF.comp (measurable_const.prodMk measurable_id))
  change _ = profileSpectralWeight m k z * ∫⁻ y,J y ∂pinnedIncrementMeasure k
  rw [lintegral_pinnedIncrementMeasure hJ,← lintegral_const_mul _ (show Measurable (fun x ↦ J (pinnedIncrementEquiv k x)) from hJ.comp he)]
  apply lintegral_congr
  intro y
  rw [logProfileWeight_eq_ringProfileWeight,mul_assoc]

set_option maxHeartbeats 800000 in
theorem counting_step_le (hk : 4≤k+1) {f : ℂ → ℝ≥0∞} (hf : Measurable f)
    {F : ℂ × RingIncrements (k+1) → ℝ≥0∞} (hF : Measurable F) {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (h : ∀ z, (∫⁻ y, ringProfileWeight m k z y * F (z,y) ∂pinnedIncrementMeasure k) ≤
      D * ∫⁻ y, ringProfileWeight m k z y * f z ∂pinnedIncrementMeasure k) :
    let μ := rightEigenpairCountingMeasure (m+2) (k+1)
    (∫⁻ p,F (p.1,pinnedIncrementEquiv k (markedLogMassProfile p.2)) ∂μ) ≤
      D * ∫⁻ p,f p.1 ∂μ := by
  intro μ
  let U (p : ℂ × RingIncrements (k+1)) := f p.1
  have hU : Measurable U := hf.comp measurable_fst
  refine (counting_step (m:=m) hk hF).le.trans ?_
  rw [show (∫⁻ p, f p.1 ∂μ) = _ from counting_step (m:=m) hk hU,mul_left_comm D,
    ← lintegral_const_mul' D _ hD]
  refine mul_le_mul' le_rfl (lintegral_mono fun z ↦ ?_)
  rw [mul_left_comm D]
  exact mul_le_mul' le_rfl (h z)

theorem counting_beta_le (hk : 4≤k+1) (i : Site (m+2) (k+1))
    {f : ℂ → ℝ≥0∞} (hf : Measurable f)
    {F : ℝ × ℂ × RingIncrements (k+1) → ℝ≥0∞} (hF : Measurable F)
    {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (h : ∀ u ∈ Ioo (0:ℝ) 1, ∀ z,
      (∫⁻ y, ringProfileWeight m k z y * (ENNReal.ofReal ((1-u)^m) * F (u,z,y))
        ∂pinnedIncrementMeasure k) ≤ D * ∫⁻ y, ringProfileWeight m k z y * f z ∂pinnedIncrementMeasure k) :
    let μ := rightEigenpairCountingMeasure (m+2) (k+1)
    (∫⁻ p, F (eigenlineCoordinateShares p.2 i.1 i.2,p.1,
      pinnedIncrementEquiv k (markedLogMassProfile p.2)) ∂μ) ≤
      ((m+1:ℕ):ℝ≥0∞) * (D * ∫⁻ p,f p.1 ∂μ) := by
  intro μ
  let : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [rightEigenpairCountingMeasure_univ]
    exact ENNReal.natCast_lt_top _⟩
  let J (p : ℝ × EigenpairMark (m+2) (k+1)) :=
    F (p.1,p.2.1,pinnedIncrementEquiv k (markedLogMassProfile p.2.2))
  have hJ : Measurable J := hF.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((pinnedIncrementEquiv k).continuous.measurable.comp
      (measurable_markedLogMassProfile.comp (measurable_snd.comp measurable_snd)))))
  refine (counting_share hk i hF).le.trans ?_
  change (∫⁻ u,∫⁻ p,J (u,p) ∂μ ∂kernelThetaLaw (m+1)) ≤ _
  rw [lintegral_kernelTheta_density m hJ.lintegral_prod_right']
  let b := ((m+1:ℕ):ℝ≥0∞) * (D * ∫⁻ p,f p.1 ∂μ)
  have h1 : (∫⁻ _ in Ioo (0:ℝ) 1, b) = b := by simp [Real.volume_Ioo]
  refine le_trans ?_ h1.le
  refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_assoc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have huF : Measurable (fun p : ℂ × RingIncrements (k+1) ↦ ENNReal.ofReal ((1-u)^m)*F (u,p)) :=
    measurable_const.mul (hF.comp (measurable_const.prodMk measurable_id))
  exact mul_le_mul' le_rfl (counting_step_le hk hf huF hD (h u hu))

end NHBandPoisson.DirectionRing

