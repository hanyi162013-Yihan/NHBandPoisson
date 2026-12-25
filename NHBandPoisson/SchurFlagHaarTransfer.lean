module

public import NHBandPoisson.SchurFlagHaarJacobianCancellation
public import NHBandPoisson.SchurFlagSpectralBasisChange

/-! Reweighting the affine flag integral by its Haar density. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise ENNReal BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "F" => SchurFlagFrameCoords k m
local notation "Z" => Fin k → ℂ
local notation "P" => FlagLowerEntry k → ℂ

theorem schurFlagHaarChartDensity_pos_finite (u : F) :
    0 < schurFlagHaarChartDensity u ∧ schurFlagHaarChartDensity u ≠ ∞ := by
  let x : SchurFlagChartCoordinates k m := Sum.elim u 0
  obtain ⟨U,T,hT,hDet,hF⟩ := exists_schurFlagOrthonormalFrame x
  have he : schurFlagUnitaryColumns U * T = schurFlagFrameOfCoords u := hF
  rw [schurFlagHaarChartDensity_eq u U T hT hDet he]
  have hc : 0 < schurFlagReferenceVolumeFactor (k+m) k := by
    unfold schurFlagReferenceVolumeFactor
    exact Finset.prod_pos (fun _ _ ↦ by positivity)
  exact ⟨ENNReal.ofReal_pos.mpr (inv_pos.mpr (mul_pos hc (schurFlagHaarGramWeight_pos m T hT hDet))),
    ENNReal.ofReal_ne_top⟩

theorem schurFlagHaarChartDensity_inv_eq
    (u : F) (U : ComplexUnitary R) (T : Matrix (Fin k) (Fin k) ℂ)
    (hT : T.IsUpperTriangular) (hDet : T.det ≠ 0)
    (hU : schurFlagUnitaryColumns U * T = schurFlagFrameOfCoords u) :
    (schurFlagHaarChartDensity u)⁻¹ =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k) *
      ENNReal.ofReal (‖T.det‖ ^ (2*(k+m))) *
      ENNReal.ofReal |LinearMap.det ((schurFlagUpperConjugationMap T T⁻¹).restrictScalars ℝ)| := by
  have hc : 0 < schurFlagReferenceVolumeFactor (k+m) k := by
    unfold schurFlagReferenceVolumeFactor
    exact Finset.prod_pos (fun _ _ ↦ by positivity)
  rw [schurFlagHaarChartDensity_eq u U T hT hDet hU,
    ENNReal.ofReal_inv_of_pos (mul_pos hc (schurFlagHaarGramWeight_pos m T hT hDet)),inv_inv,
    schurFlagHaarGramWeight_eq_upperJacobian m T hT hDet,
    ENNReal.ofReal_mul hc.le,ENNReal.ofReal_mul (by positivity),mul_assoc]

set_option maxHeartbeats 2500000 in
/-- The determinant from the row constraints cancels the Haar chart
factor and the change of variables on the strictly upper entries. -/
theorem lintegral_schurFlagHaarTransfer
    (H : F × (Z × P) → ℝ≥0∞) (hH : Measurable H)
    (K : ComplexUnitary R → Z → P → ℝ≥0∞)
    (hGauge : ∀ᵐ U ∂complexUnitaryHaar R, ∃ T : Matrix (Fin k) (Fin k) ℂ,
      T.IsUpperTriangular ∧ T.det ≠ 0 ∧
      schurFlagUnitaryColumns U * T = schurFlagFrameOfCoords (schurFlagHaarReadout (schurFlagUnitaryColumns U)) ∧
      ∀ z v, H (schurFlagHaarReadout (schurFlagUnitaryColumns U),(z,v)) =
        (ENNReal.ofReal (‖T.det‖ ^ (2*(k+m))))⁻¹ * K U z (schurFlagSpectralBasisChange T z v)) :
    (∫⁻ y : F × (Z × P), H y) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k) *
        ∫⁻ U, (∫⁻ z : Z, ∫⁻ v : P, K U z v) ∂complexUnitaryHaar R := by
  let h (u : F) := schurFlagHaarChartDensity u
  let c := ENNReal.ofReal (schurFlagReferenceVolumeFactor (k+m) k)
  let A (u : F) := ∫⁻ y : Z × P, H (u,y)
  have hA : Measurable A := hH.lintegral_prod_right'
  have hO : Measurable (fun u : F ↦ (h u)⁻¹ * A u) :=
    measurable_schurFlagHaarChartDensity.inv.mul hA
  let read (U : ComplexUnitary R) := schurFlagHaarReadout (schurFlagUnitaryColumns U)
  have hRead : Measurable read :=
    measurable_schurFlagHaarReadout.comp (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hV : (∫⁻ u, A u) = ∫⁻ u, (h u)⁻¹ * A u ∂schurFlagHaarChartLaw k m := by
    rw [schurFlagHaarChartLaw_eq_withDensity,lintegral_withDensity_eq_lintegral_mul _ measurable_schurFlagHaarChartDensity hO]
    apply lintegral_congr
    intro u
    have ⟨hp,ht⟩ := schurFlagHaarChartDensity_pos_finite u
    exact (ENNReal.mul_inv_cancel_left hp.ne' ht).symm
  have hE : (fun U ↦ (h (read U))⁻¹ * A (read U)) =ᵐ[complexUnitaryHaar R]
      (fun U ↦ c * ∫⁻ z : Z, ∫⁻ v : P, K U z v) := by
    filter_upwards [hGauge] with U hU
    obtain ⟨T,hT,hDet,hQT,hF⟩ := hU
    let u := read U
    let J := ENNReal.ofReal |LinearMap.det ((schurFlagUpperConjugationMap T T⁻¹).restrictScalars ℝ)|
    let D := ENNReal.ofReal (‖T.det‖ ^ (2*(k+m)))
    have hD₀ : D ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hDet) _)).ne'
    have hD₁ : D ≠ ∞ := ENNReal.ofReal_ne_top
    have ht : (h u)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (schurFlagHaarChartDensity_pos_finite u).1.ne'
    have hSlice : Measurable (fun y : Z × P ↦ H (u,y)) :=
      hH.comp ((measurable_const (a := u)).prodMk measurable_id)
    change (h u)⁻¹ * A u = c * ∫⁻ z : Z, ∫⁻ v : P, K U z v
    unfold A
    change (h u)⁻¹ * (∫⁻ y : Z × P, H (u,y) ∂(volume : Measure Z).prod volume) = _
    rw [lintegral_prod _ hSlice.aemeasurable,← lintegral_const_mul' _ _ ht,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro z
    rw [← lintegral_const_mul' _ _ ht]
    have hW := schurFlagHaarChartDensity_inv_eq u U T hT hDet hQT
    have hIntegrand (v : P) : (h u)⁻¹ * H (u,(z,v)) =
        c * (J * K U z (schurFlagSpectralBasisChange T z v)) := by
      rw [show (h u)⁻¹ = c * D * J from hW,show H (u,(z,v)) =
        D⁻¹ * K U z (schurFlagSpectralBasisChange T z v) from hF z v]
      calc
        _ = c * (J * (D * D⁻¹) * K U z (schurFlagSpectralBasisChange T z v)) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hD₀ hD₁,mul_one]
    simp_rw [hIntegrand]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_schurFlagSpectralBasisChange T hT hDet z]
  calc
    _ = ∫⁻ u, A u := lintegral_prod _ hH.aemeasurable
    _ = ∫⁻ u, (h u)⁻¹ * A u ∂schurFlagHaarChartLaw k m := hV
    _ = ∫⁻ U, (h (read U))⁻¹ * A (read U) ∂complexUnitaryHaar R :=
      lintegral_map hO hRead
    _ = _ := by rw [lintegral_congr_ae hE,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end NHBandPoisson
