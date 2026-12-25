module

public import NHBandPoisson.HermitianConeInvertibleInvariance
public import NHBandPoisson.CrossoverCholeskyFrameCoordinates

/-! The ambient Hermitian cone volume is invariant under congruence by
any invertible matrix. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

theorem map_crossoverConeInvariantVolume_congruence_isUnit (k : ℕ)
    {A : Matrix (Fin (k+1)) (Fin (k+1)) ℂ} (hA : IsUnit A.det) :
    (crossoverConeInvariantVolume k).map (fun P ↦ A*P*Aᴴ)=crossoverConeInvariantVolume k := by
  let F (P : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) := A*P*Aᴴ
  let H := hermitianMatrixOfCoordinates (n:=k+1)
  let J := hermitianMatrixCongruence A
  have hF : Measurable F := ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hH : Measurable H := (continuous_hermitianMatrixOfCoordinates (k+1)).measurable
  have hJ : Measurable J := J.toContinuousLinearMap.continuous.measurable
  have hEq : F ∘ H=H ∘ J := funext fun x ↦ (hermitianMatrixOfCoordinates_congruence A x).symm
  simp only [crossoverConeInvariantVolume_eq_hermitianConeMeasure]
  change (_ • (hermitianConeMeasure (k+1)).map H).map F=_ • (hermitianConeMeasure (k+1)).map H
  rw [Measure.map_smul _ hF.aemeasurable,Measure.map_map hF hH,hEq,← Measure.map_map hH hJ,
    map_hermitianConeMeasure_congruence_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr hA)]

end NHBandPoisson
