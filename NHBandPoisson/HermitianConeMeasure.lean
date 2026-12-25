module

public import NHBandPoisson.HermitianCongruenceJacobian
public import NHBandPoisson.ComplexWishartDensityCoordinates

/-! Congruence invariance of the measure with density det(A)^{-k} on the positive cone. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Unitary
open scoped ENNReal BigOperators ComplexOrder

namespace NHBandPoisson

theorem exists_posDef_squareRoot {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) :
    ∃ B : Matrix (Fin k) (Fin k) ℂ, B.PosDef ∧ B * B = A := by
  let U := hA.isHermitian.eigenvectorUnitary
  let d := hA.isHermitian.eigenvalues
  let D := Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ))
  let E := Matrix.diagonal (fun i ↦ (d i : ℂ))
  let F := Unitary.conjStarAlgAut ℂ _ U
  have hDpos : D.PosDef := by
    unfold D
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact Complex.pos_iff.mpr ⟨Real.sqrt_pos.mpr (hA.eigenvalues_pos i),rfl⟩
  have hDD : D*D = E := by
    unfold D E
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (hA.eigenvalues_pos i).le]
  refine ⟨F D,?_,?_⟩
  · rw [show F D = _ from Unitary.conjStarAlgAut_apply U D]
    change ((↑U : Matrix (Fin k) (Fin k) ℂ) * D * (↑U : Matrix (Fin k) (Fin k) ℂ)ᴴ).PosDef
    have hInv : IsUnit (↑U : Matrix (Fin k) (Fin k) ℂ) :=
      Unitary.isUnit_coe
    exact hInv.posDef_star_right_conjugate_iff.mpr hDpos
  · rw [← map_mul,hDD]
    exact hA.isHermitian.spectral_theorem.symm

def hermitianConeWeight {k : ℕ} (x : HermitianMatrixCoordinates k) : ℝ≥0∞ := by
  classical
  let A := hermitianMatrixOfCoordinates x
  exact if A.PosDef then ENNReal.ofReal ((A.det.re^k)⁻¹) else 0

theorem measurable_hermitianConeWeight (k : ℕ) :
    Measurable (hermitianConeWeight (k := k)) := by
  classical
  unfold hermitianConeWeight
  apply Measurable.ite (measurableSet_hermitianMatrixOfCoordinates_posDef k) _ measurable_const
  exact (((Complex.continuous_re.comp (continuous_hermitianMatrixOfCoordinates k).matrix_det).pow
    k).measurable.inv).ennreal_ofReal

def hermitianConeMeasure (k : ℕ) : Measure (HermitianMatrixCoordinates k) :=
  volume.withDensity hermitianConeWeight

theorem hermitianConeWeight_congruence {k : ℕ} {T : Matrix (Fin k) (Fin k) ℂ}
    (hT : T.PosDef) (x : HermitianMatrixCoordinates k) :
    hermitianConeWeight (hermitianMatrixCongruence T x) =
      ENNReal.ofReal ((T.det.re^(2*k))⁻¹) * hermitianConeWeight x := by
  classical
  let A := hermitianMatrixOfCoordinates x
  let B := hermitianMatrixOfCoordinates (hermitianMatrixCongruence T x)
  have hB : B = T*A*Tᴴ := hermitianMatrixOfCoordinates_congruence T x
  have hPD : B.PosDef ↔ A.PosDef := by
    rw [hB]
    exact hT.isUnit.posDef_star_right_conjugate_iff
  have hPos : 0 < T.det.re := (Complex.pos_iff.mp hT.det_pos).1
  have hTdet : T.det = (T.det.re : ℂ) := by
    apply Complex.ext
    · simp
    · exact (Complex.pos_iff.mp hT.det_pos).2.symm
  have hDet : B.det.re = T.det.re^2 * A.det.re := by
    rw [hB,Matrix.det_mul,Matrix.det_mul,hT.isHermitian,hTdet]
    change (((T.det.re:ℂ) * A.det) * (T.det.re:ℂ)).re = _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
    ring
  unfold hermitianConeWeight
  dsimp only
  change (if B.PosDef then ENNReal.ofReal ((B.det.re^k)⁻¹) else 0) =
    ENNReal.ofReal ((T.det.re^(2*k))⁻¹) * (if A.PosDef then ENNReal.ofReal ((A.det.re^k)⁻¹) else 0)
  rw [hPD]
  split_ifs
  · rw [hDet,mul_pow,← pow_mul,_root_.mul_inv_rev,mul_comm ((A.det.re^k)⁻¹),
      ENNReal.ofReal_mul (by positivity)]
  · rw [mul_zero]

/-- The invariant measure of the positive cone under positive congruences. -/
theorem map_hermitianConeMeasure_congruence {k : ℕ} {T : Matrix (Fin k) (Fin k) ℂ}
    (hT : T.PosDef) :
    (hermitianConeMeasure k).map (hermitianMatrixCongruence T) = hermitianConeMeasure k := by
  let C := hermitianMatrixCongruence T
  let c := ENNReal.ofReal ((T.det.re^(2*k))⁻¹)
  have hTpos : 0 < T.det.re := (Complex.pos_iff.mp hT.det_pos).1
  have hc₀ : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hc₁ : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hC : Measurable C := C.toContinuousLinearMap.continuous.measurable
  apply Measure.ext_of_lintegral
  intro f hf
  let g (x : HermitianMatrixCoordinates k) := hermitianConeWeight x * f x
  have hg : Measurable g := (measurable_hermitianConeWeight k).mul hf
  have hFc : Measurable (fun x ↦ f (C x)) := hf.comp hC
  rw [lintegral_map hf hC,hermitianConeMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_hermitianConeWeight k) hFc,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_hermitianConeWeight k) hf]
  have hEq (x : HermitianMatrixCoordinates k) :
      c * (hermitianConeWeight x * f (C x)) = g (C x) := by
    unfold g
    rw [hermitianConeWeight_congruence hT]
    exact (mul_assoc _ _ _).symm
  have hPull : c * (∫⁻ x, hermitianConeWeight x * f (C x)) = c * (∫⁻ x, g x) := by
    rw [← lintegral_const_mul' _ _ hc₁]
    simp_rw [hEq]
    rw [← lintegral_map hg hC,volume_map_hermitianMatrixCongruence_posDef hT,
      lintegral_smul_measure,smul_eq_mul]
  change (∫⁻ x, hermitianConeWeight x * f (C x)) = ∫⁻ x, g x
  have h := congrArg (fun t : ℝ≥0∞ ↦ c⁻¹*t) hPull
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel hc₀ hc₁,one_mul] using h

end NHBandPoisson
