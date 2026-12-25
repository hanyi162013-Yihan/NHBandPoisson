module

public import PeriodicBands.ComplexFlatProfileAnnealed
public import PeriodicBands.ComplexProfileAreaIntegrability
public import PeriodicBands.OriginalCircularLocalDistance

/-! # Annealed calibration and absolute comparison control the actual circular area error -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

theorem complex_circular_area_triangle {M : ℕ} (hM : 0 < M)
    (laws : Fin M × Fin M → CenteredUnitLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hDiag : ∀ i, 0 < S i i)
    {V : ℝ} (hRows : ∀ i, ∑ j, S i j ≤ V) (R : ℝ) :
    let μ := complexFlatEntryMeasure laws
    let s := Metric.closedBall (0 : ℂ) R
    let H := fun z => complexFlatProfileAnnealedLogDet laws S z / M
    let X := fun q : (Fin M × Fin M → ℂ) × ℂ => normalizedLogDet (complexVarianceProfileMatrix S 0 q.1) q.2
    Integrable (fun q => circularPotentialErrorAt (complexVarianceProfileMatrix S 0 q.1) q.2)
      (μ.prod (volume.restrict s)) ∧
      (∫ q, circularPotentialErrorAt (complexVarianceProfileMatrix S 0 q.1) q.2 ∂μ.prod (volume.restrict s)) ≤
        (∫ q, |H q.2 - X q| ∂μ.prod (volume.restrict s)) +
          ∫ z in s, |H z - horizontalEllipticPotential 0 z| := by
  letI : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  let μ := complexFlatEntryMeasure laws
  let s := Metric.closedBall (0 : ℂ) R
  let σ := (volume : Measure ℂ).restrict s
  letI : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (isCompact_closedBall (0 : ℂ) R).measure_ne_top⟩
  let H := fun z => complexFlatProfileAnnealedLogDet laws S z / M
  let X := fun q : (Fin M × Fin M → ℂ) × ℂ => normalizedLogDet (complexVarianceProfileMatrix S 0 q.1) q.2
  have hFinite : (volume : Measure ℂ) s ≠ ∞ := (isCompact_closedBall (0 : ℂ) R).measure_ne_top
  have hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R) (by fun_prop)
  have hH : Integrable H σ := (complex_flat_profile_annealed_integrableOn laws S hDiag s (R := R)
    (fun z hz => by simpa only [s, Metric.mem_closedBall, dist_zero_right] using hz)).div_const M
  have hCirc : Integrable (horizontalEllipticPotential 0) σ := ContinuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ℂ) R) (horizontalEllipticPotential_continuous (by norm_num) (by norm_num)).continuousOn
  have hTotal : (∑ i, ∑ j, S i j) ≤ V * M := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hRows i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using h
  have hLog := complex_profile_normalized_log_area_integrable hM laws S hS hTotal s hFinite hz2
  have hMP : MeasurePreserving Prod.snd (μ.prod σ) σ := measurePreserving_snd
  have hHP := hMP.integrable_comp_of_integrable hH
  have hCircP := hMP.integrable_comp_of_integrable hCirc
  have hGap := (hHP.sub hLog).abs
  have hCalib := hMP.integrable_comp_of_integrable (hH.sub hCirc).abs
  have hErr : Integrable (fun q => circularPotentialErrorAt (complexVarianceProfileMatrix S 0 q.1) q.2)
      (μ.prod σ) := (hLog.sub hCircP).abs
  have hPoint (q : (Fin M × Fin M → ℂ) × ℂ) :
      circularPotentialErrorAt (complexVarianceProfileMatrix S 0 q.1) q.2 ≤
        |H q.2 - X q| + |H q.2 - horizontalEllipticPotential 0 q.2| := by
    have h := abs_sub_le (X q) (H q.2) (horizontalEllipticPotential 0 q.2)
    rw [abs_sub_comm (X q) (H q.2)] at h
    exact h
  refine ⟨hErr, ?_⟩
  have h := integral_mono hErr (hGap.add hCalib) hPoint
  change (∫ q, circularPotentialErrorAt (complexVarianceProfileMatrix S 0 q.1) q.2 ∂μ.prod σ) ≤
    ∫ q, |H q.2 - X q| + |H q.2 - horizontalEllipticPotential 0 q.2| ∂μ.prod σ at h
  rw [integral_add (f := fun q => |H q.2 - X q|) (g := fun q => |H q.2 - horizontalEllipticPotential 0 q.2|)
    hGap hCalib, integral_fun_snd (fun z => |H z - horizontalEllipticPotential 0 z|), probReal_univ, one_smul] at h
  exact h

end PeriodicBands
