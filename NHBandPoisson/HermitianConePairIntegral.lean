module

public import NHBandPoisson.HermitianConePairWeight
public import NHBandPoisson.ComplexWishartConeDensity

/-! The mass of a single positive-cone increment is independent of its starting point. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

theorem det_re_posDef_congruence {k : ℕ} {T : Matrix (Fin k) (Fin k) ℂ}
    (hT : T.PosDef) (A : Matrix (Fin k) (Fin k) ℂ) :
    (T*A*Tᴴ).det.re = T.det.re^2*A.det.re := by
  have hTdet : T.det = (T.det.re : ℂ) := by
    apply Complex.ext
    · simp
    · exact (Complex.pos_iff.mp hT.det_pos).2.symm
  rw [Matrix.det_mul,Matrix.det_mul,hT.isHermitian,hTdet]
  change (((T.det.re:ℂ) * A.det) * (T.det.re:ℂ)).re = _
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
  ring

theorem hermitianConePairWeight_congruence {k : ℕ} {T : Matrix (Fin k) (Fin k) ℂ}
    (hT : T.PosDef) (w : ℕ) (A B : Matrix (Fin k) (Fin k) ℂ) :
    hermitianConePairWeight w (T*A*Tᴴ) (T*B*Tᴴ) = hermitianConePairWeight w A B := by
  have hAvg : hermitianConePairAverage (T*A*Tᴴ) (T*B*Tᴴ) =
      T * hermitianConePairAverage A B * Tᴴ := by
    simp only [hermitianConePairAverage,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
  let c := T.det.re^2
  have hc : c ≠ 0 := pow_ne_zero _ (Complex.pos_iff.mp hT.det_pos).1.ne'
  have hn : (c*A.det.re)*(c*B.det.re)^2 = c^3*(A.det.re*B.det.re^2) := by ring
  unfold hermitianConePairWeight
  rw [hAvg,det_re_posDef_congruence hT,det_re_posDef_congruence hT,det_re_posDef_congruence hT]
  change ENNReal.ofReal (((c*A.det.re)*(c*B.det.re)^2/
    (c*(hermitianConePairAverage A B).det.re)^3)^w) = _
  rw [hn,mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ hc)]

theorem lintegral_hermitianConePairWeight_eq_one {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) (w : ℕ) :
    (∫⁻ x, hermitianConePairWeight w A (hermitianMatrixOfCoordinates x) ∂hermitianConeMeasure k) =
      ∫⁻ x, hermitianConePairWeight w 1 (hermitianMatrixOfCoordinates x) ∂hermitianConeMeasure k := by
  obtain ⟨T,hT,hTsq⟩ := exists_posDef_squareRoot hA
  let C := hermitianMatrixCongruence T
  let F (x : HermitianMatrixCoordinates k) := hermitianConePairWeight w A (hermitianMatrixOfCoordinates x)
  let J (x : HermitianMatrixCoordinates k) : Matrix (Fin k) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ :=
    (A,hermitianMatrixOfCoordinates x)
  have hJ : Measurable J := measurable_const.prodMk (continuous_hermitianMatrixOfCoordinates k).measurable
  let P (p : Matrix (Fin k) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ) := hermitianConePairWeight w p.1 p.2
  have hP : Measurable P := measurable_hermitianConePairWeight w
  have hF : Measurable F := by
    change Measurable (P ∘ J)
    exact hP.comp hJ
  have hC : Measurable C := C.toContinuousLinearMap.continuous.measurable
  have hC₁ : T * 1 * Tᴴ = A := by rw [Matrix.mul_one,hT.isHermitian,hTsq]
  have hEq (x : HermitianMatrixCoordinates k) :
      F (C x) = hermitianConePairWeight w 1 (hermitianMatrixOfCoordinates x) := by
    unfold F C
    rw [hermitianMatrixOfCoordinates_congruence,← hC₁]
    exact hermitianConePairWeight_congruence hT w 1 (hermitianMatrixOfCoordinates x)
  calc
    _ = ∫⁻ x, F (C x) ∂hermitianConeMeasure k := by
      rw [← lintegral_map hF hC,map_hermitianConeMeasure_congruence hT]
    _ = _ := lintegral_congr hEq

theorem lintegral_hermitianConePairWeight_posDef_ne_top {k w : ℕ}
    {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) (hw : k ≤ 2*w)
    (hSize : Module.finrank ℝ (HermitianMatrixCoordinates k) < w+k) :
    (∫⁻ x, hermitianConePairWeight w A (hermitianMatrixOfCoordinates x) ∂hermitianConeMeasure k) ≠ ⊤ := by
  rw [lintegral_hermitianConePairWeight_eq_one hA]
  exact lintegral_hermitianConePairWeight_one_ne_top hw hSize

end NHBandPoisson
