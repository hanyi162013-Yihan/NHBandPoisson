module

public import NHBandPoisson.GinibreFrameFreeRowJacobian

/-! The terminal factor in the free-row Jacobian cancels the Haar weight in that row. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "V" => (I → ℂ)
local notation "M" => Matrix I I ℂ
local notation "J" => Fin (n+1)
local notation "X" => (Fin n → V)

theorem isUnit_ginibreFrameMeanWeight_det (E : J → M)
    (hE : IsUnit (∑ i, E i).det) : IsUnit (ginibreFrameMeanWeight E).det := by
  unfold ginibreFrameMeanWeight
  rw [Matrix.det_smul]
  apply IsUnit.mul _ hE
  apply IsUnit.pow
  apply isUnit_iff_ne_zero.mpr
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))

private theorem ginibreFrameMeanWeight_inv (E : J → M) (hE : IsUnit (∑ i, E i).det) :
    (ginibreFrameMeanWeight E)⁻¹=(n+1:ℂ) • (∑ i, E i)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  unfold ginibreFrameMeanWeight
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_nonsing_inv _ hE]
  suffices h : Complex.ofReal ((n+1:ℝ)⁻¹) * (n+1:ℂ)=1 by rw [h,one_smul]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (inv_mul_cancel₀ (by positivity))

theorem det_real_ginibreFrameFreeRowShift_eq_ratio (E : J → M)
    (hE : IsUnit (∑ i, E i).det) :
    ((ginibreFrameFreeRowShift E).restrictScalars ℝ).det =
      Complex.normSq (E (Fin.last n)).det / Complex.normSq (ginibreFrameMeanWeight E).det := by
  rw [det_real_ginibreFrameFreeRowShift E hE,← Matrix.smul_mul,← ginibreFrameMeanWeight_inv E hE,
    Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,Complex.normSq_mul,Complex.normSq_inv]
  ring

theorem lintegral_ginibreFrameFreeRowShift_cancel (E : J → M)
    (hE : IsUnit (∑ i, E i).det) (hLast : IsUnit (E (Fin.last n)).det)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal ((Complex.normSq (E (Fin.last n)).det)⁻¹)*(∫⁻ x, f x) =
      ENNReal.ofReal ((Complex.normSq (ginibreFrameMeanWeight E).det)⁻¹) *
        ∫⁻ x, f (ginibreFrameFreeRowShift E x) := by
  let L := (ginibreFrameFreeRowShift E).restrictScalars ℝ
  let p := Complex.normSq (E (Fin.last n)).det
  let d := Complex.normSq (ginibreFrameMeanWeight E).det
  have hp : 0<p := Complex.normSq_pos.mpr hLast.ne_zero
  have hd : 0<d := Complex.normSq_pos.mpr (isUnit_ginibreFrameMeanWeight_det E hE).ne_zero
  have hD : L.det=p/d := det_real_ginibreFrameFreeRowShift_eq_ratio E hE
  have hD' : 0<L.det := by rw [hD]; positivity
  have hL : Measurable L := L.toContinuousLinearMap.continuous.measurable
  let _ : ∀ _ : Fin n, (volume : Measure V).IsAddHaarMeasure :=
    fun _ ↦ inferInstanceAs ((volume : Measure V).IsAddHaarMeasure)
  let _ : (volume : Measure X).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n ↦ (volume : Measure V))
  have hMap : (volume : Measure X).map L=ENNReal.ofReal ((p/d)⁻¹) • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hD'.ne',hD,
      abs_of_pos (inv_pos.mpr (div_pos hp hd))]
  have h := lintegral_map (μ:=(volume : Measure X)) hf hL
  rw [hMap,lintegral_smul_measure,smul_eq_mul] at h
  change ENNReal.ofReal p⁻¹*(∫⁻ x, f x)=ENNReal.ofReal d⁻¹*∫⁻ x, f (L x)
  rw [← h,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  have he : d⁻¹*(p/d)⁻¹=p⁻¹ := by rw [inv_div,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hd.ne',one_mul]
  rw [he]

end NHBandPoisson
