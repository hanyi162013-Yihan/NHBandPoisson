module

public import NHBandPoisson.HermitianConeUnitaryInvariance

/-! Polar decomposition extends cone invariance from positive and unitary congruences to all invertibles. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix
open scoped ENNReal Matrix ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k

theorem map_hermitianConeMeasure_congruence_isUnit {T : M} (hT : IsUnit T) :
    (hermitianConeMeasure k).map (hermitianMatrixCongruence T)=hermitianConeMeasure k := by
  have hPos : (T*Tᴴ).PosDef := by
    simpa only [Matrix.mul_one,Matrix.star_eq_conjTranspose] using
      hT.posDef_star_right_conjugate_iff.mpr (Matrix.PosDef.one : (1:M).PosDef)
  obtain ⟨P,hP,hSq⟩ := exists_posDef_squareRoot hPos
  have hPD : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  let U := P⁻¹*T
  have hU : U*Uᴴ=1 := by
    unfold U
    rw [Matrix.conjTranspose_mul,hP.isHermitian.inv.eq]
    calc
      (P⁻¹*T)*(Tᴴ*P⁻¹) = P⁻¹*((T*Tᴴ)*P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hSq,Matrix.mul_assoc P P P⁻¹,Matrix.mul_nonsing_inv P hPD,Matrix.mul_one,
        Matrix.nonsing_inv_mul P hPD]
  let v : ComplexUnitary (Fin k) := ⟨U,Matrix.mem_unitaryGroup_iff.mpr hU⟩
  have hDecomp : T=P*v.val := by
    change T=P*(P⁻¹*T)
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv P hPD,Matrix.one_mul]
  have hL (S : M) : Measurable (hermitianMatrixCongruence S) :=
    (hermitianMatrixCongruence S).toContinuousLinearMap.continuous.measurable
  rw [hDecomp,hermitianMatrixCongruence_mul]
  change (hermitianConeMeasure k).map ((hermitianMatrixCongruence P) ∘
    (hermitianMatrixCongruence v.val))=hermitianConeMeasure k
  rw [← Measure.map_map (hL P) (hL v.val),
    map_hermitianConeMeasure_congruence_unitary, map_hermitianConeMeasure_congruence hP]

end NHBandPoisson
