module

public import NHBandPoisson.GinibreFrameTriangularHaar

/-! The triangular Haar formula in ordinary log-diagonal coordinates has the factor 2^rank. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "X" => HermitianMatrixCoordinates k

def ginibreFrameDoubleDiagonal (k : ℕ) :
    HermitianMatrixCoordinates k →ₗ[ℝ] HermitianMatrixCoordinates k :=
  ((2:ℝ) • (LinearMap.id : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))).prodMap LinearMap.id

theorem ginibreFrameHaarLogDensity_doubleDiagonal (x : X) :
    ginibreFrameHaarLogDensity (ginibreFrameDoubleDiagonal k x) =
      2*∑ i : Fin k, ((k:ℝ)-1-2*(i.val:ℝ))*x.1 i := by
  unfold ginibreFrameHaarLogDensity
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change ((k:ℝ)-1-2*(i.val:ℝ))*(2*x.1 i)=_
    ring

theorem volume_map_ginibreFrameDoubleDiagonal (k : ℕ) :
    (volume : Measure (HermitianMatrixCoordinates k)).map (ginibreFrameDoubleDiagonal k) =
      ENNReal.ofReal (((2:ℝ)^k)⁻¹) • volume := by
  let G := ginibreFrameDoubleDiagonal k
  have hD : G.det=(2:ℝ)^k := by
    unfold G ginibreFrameDoubleDiagonal
    rw [LinearMap.det_prodMap,LinearMap.det_id,LinearMap.det_smul,LinearMap.det_id,mul_one,mul_one,
      Module.finrank_fin_fun]
  have hNZ : G.det≠0 := hD.symm ▸ pow_ne_zero _ (by norm_num)
  let μ : Measure (Fin k → ℝ) := volume
  let ν : Measure (FlagLowerEntry k → ℂ) := volume
  let _ : μ.IsAddHaarMeasure := inferInstanceAs ((volume : Measure (Fin k → ℝ)).IsAddHaarMeasure)
  let _ : ν.IsAddHaarMeasure := inferInstanceAs ((volume : Measure (FlagLowerEntry k → ℂ)).IsAddHaarMeasure)
  let _ : (volume : Measure (HermitianMatrixCoordinates k)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure μ ν
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hNZ,hD,abs_of_pos (by positivity)]

theorem lintegral_hermitianConeMeasure_eq_ginibreFrameOrdinaryHaar
    (k : ℕ) {f : HermitianMatrixCoordinates k → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂hermitianConeMeasure k) =
      (2:ℝ≥0∞)^k * ∫⁻ y : HermitianMatrixCoordinates k,
        ENNReal.ofReal (Real.exp (2*∑ i : Fin k, ((k:ℝ)-1-2*(i.val:ℝ))*y.1 i))*
          f (ginibreFrameGramCoordinates (ginibreFrameDoubleDiagonal k y)) := by
  let L := ginibreFrameDoubleDiagonal k
  let F (x : HermitianMatrixCoordinates k) :=
    ENNReal.ofReal (Real.exp (ginibreFrameHaarLogDensity x))*f (ginibreFrameGramCoordinates x)
  have hL : Measurable L := L.toContinuousLinearMap.continuous.measurable
  have hF : Measurable F :=
    ((Real.continuous_exp.comp continuous_ginibreFrameHaarLogDensity).measurable.ennreal_ofReal).mul
      (hf.comp measurable_ginibreFrameGramCoordinates)
  have h := lintegral_map (μ:=(volume : Measure (HermitianMatrixCoordinates k))) hF hL
  rw [volume_map_ginibreFrameDoubleDiagonal,lintegral_smul_measure,smul_eq_mul,
    ENNReal.ofReal_inv_of_pos (by positivity)] at h
  have hem : ENNReal.ofReal ((2:ℝ)^k)=(2:ℝ≥0∞)^k := by
    rw [ENNReal.ofReal_pow (by positivity)]
    norm_num
  rw [hem] at h
  rw [lintegral_hermitianConeMeasure_eq_ginibreFrameHaar k hf]
  simp_rw [← ginibreFrameHaarLogDensity_doubleDiagonal]
  change (∫⁻ x, F x)=(2:ℝ≥0∞)^k*∫⁻ y, F (L y)
  rw [← h,← mul_assoc,ENNReal.mul_inv_cancel (pow_ne_zero _ (by norm_num))
    (ENNReal.pow_ne_top (by norm_num)),one_mul]

end NHBandPoisson
