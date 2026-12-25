module

public import NHBandPoisson.ComplexWishartConeDensity
public import NHBandPoisson.HermitianMatrixCongruence
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Real translation of the square Wishart weight into a determinant tilt on a restricted cone. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal ComplexOrder BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "H" => HermitianMatrixCoordinates k

/-- A test function restricted to the translated positive cone. -/
def complexWishartTranslatedConeTest (a : ℝ) (f : M → ℝ≥0∞) (A : M) : ℝ≥0∞ := by
  classical
  exact if (hermitianMatrixOfCoordinates (hermitianMatrixReadout (A-(a:ℂ) • (1:M)))).PosDef then
    f A else 0

theorem measurable_complexWishartTranslatedConeTest (a : ℝ) {f : M → ℝ≥0∞} (hf : Measurable f) :
    Measurable (complexWishartTranslatedConeTest a f) := by
  classical
  unfold complexWishartTranslatedConeTest
  apply Measurable.ite _ hf measurable_const
  exact (measurableSet_hermitianMatrixOfCoordinates_posDef k).preimage
    ((continuous_hermitianMatrixReadout k).comp (continuous_id.sub continuous_const)).measurable

private theorem posSemidef_real_smul_one (a : ℝ) (ha : 0 ≤ a) :
    ((a:ℂ) • (1:M)).PosSemidef := by
  rw [show (a:ℂ) • (1:M) = Matrix.diagonal (fun _ : Fin k ↦ (a:ℂ)) by
    ext i j
    by_cases h : i=j
    · subst j; simp
    · simp [h]]
  exact Matrix.PosSemidef.diagonal (fun _ ↦ Complex.nonneg_iff.mpr ⟨ha,rfl⟩)

set_option maxHeartbeats 2600000 in
/-- The exact aligned Wishart identity before rescaling by the band width. -/
theorem lintegral_complexWishartLaw_alignedShift (p : ℕ) (a : ℝ) (ha : 0 ≤ a)
    {f : M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ A, ENNReal.ofReal ((A+(a:ℂ) • (1:M)).det.re^p) * f (A+(a:ℂ) • (1:M))
      ∂complexWishartLaw k k) =
      (ENNReal.ofReal (Real.exp (a*k)) * complexWishartDeterminantTiltMass k p) *
      ∫⁻ A, complexWishartTranslatedConeTest a f A ∂complexWishartLaw (k+p) k := by
  classical
  let D := (a:ℂ) • (1:M)
  let d : H := hermitianMatrixReadout D
  let F (A : M) := ENNReal.ofReal ((A+D).det.re^p) * f (A+D)
  let G := complexWishartTranslatedConeTest a f
  let C := complexWishartSquareDensityConstant k
  let T := complexWishartDeterminantTiltMass k p
  let K := ENNReal.ofReal (Real.exp (a*k))
  have hH := (continuous_hermitianMatrixOfCoordinates k).measurable
  have hF : Measurable F := by
    exact ((Complex.continuous_re.comp
      (continuous_id.add continuous_const).matrix_det).pow _).measurable.ennreal_ofReal.mul
      (hf.comp (continuous_id.add continuous_const).measurable)
  have hG : Measurable G := measurable_complexWishartTranslatedConeTest a hf
  have hD : hermitianMatrixOfCoordinates d = D :=
    hermitianMatrixOfCoordinates_readout _ (posSemidef_real_smul_one (k := k) a ha).isHermitian
  have hSub (x : H) : hermitianMatrixOfCoordinates (x-d) = hermitianMatrixOfCoordinates x-D := by
    have h := (hermitianMatrixOfCoordinatesLinear k).map_sub x d
    change hermitianMatrixOfCoordinates (x-d) = hermitianMatrixOfCoordinates x -
      hermitianMatrixOfCoordinates d at h
    rwa [hD] at h
  have hTr : D.trace.re = a*k := by
    simp [D,Matrix.trace_smul,Matrix.trace_one,← Complex.ofReal_natCast,
      ← Complex.ofReal_mul]
  let w := complexWishartSquareWeight (k := k)
  let I (x : H) := w x * F (hermitianMatrixOfCoordinates x)
  have hI : Measurable I := (measurable_complexWishartSquareWeight k).mul (hF.comp hH)
  have hd : d.2 = 0 := by
    funext j
    change ((a:ℂ) • (1:M)) j.1 j.2.val = 0
    simp [j.2.property.ne]
  have hShiftMap : MeasurePreserving (fun x : H ↦ x-d) volume volume := by
    let := isAddHaarMeasure_volume_pi (Fin k)
    have h := (measurePreserving_add_right (volume : Measure (Fin k → ℝ)) (-d.1)).prod
      (MeasurePreserving.id (volume : Measure (FlagLowerEntry k → ℂ)))
    have he : Prod.map (fun x : Fin k → ℝ ↦ x + -d.1) id = (fun x : H ↦ x-d) := by
      funext x
      apply Prod.ext
      · exact (sub_eq_add_neg _ _).symm
      · change x.2 = x.2-d.2
        rw [hd,sub_zero]
    rw [← he]
    exact h
  have hShift : (∫⁻ x : H, I x) = ∫⁻ x, I (x-d) :=
    (hShiftMap.lintegral_comp hI).symm
  have hIm : Measurable (fun x : H ↦ I (x-d)) :=
    hI.comp (continuous_id.sub continuous_const).measurable
  change (∫⁻ A, F A ∂complexWishartLaw k k) = (K*T) * ∫⁻ A, G A ∂complexWishartLaw (k+p) k
  rw [lintegral_complexWishartLaw_square_eq_density k hF, lintegral_complexWishartLaw_eq_density k p hG]
  change C * (∫⁻ x, I x) = (K*T) * ∫⁻ x, complexWishartCoordinateDensity p x * G (hermitianMatrixOfCoordinates x)
  have hGm : Measurable (fun x : H ↦ complexWishartCoordinateDensity p x * G (hermitianMatrixOfCoordinates x)) :=
    (measurable_complexWishartCoordinateDensity k p).mul (hG.comp hH)
  rw [hShift,← lintegral_const_mul _ hIm,← lintegral_const_mul _ hGm]
  apply lintegral_congr
  intro x
  let A := hermitianMatrixOfCoordinates x
  have hF' : F (hermitianMatrixOfCoordinates (x-d)) = ENNReal.ofReal (A.det.re^p) * f A := by
    unfold F
    rw [hSub,sub_add_cancel]
  have hG' : G A = if (A-D).PosDef then f A else 0 := by
    unfold G complexWishartTranslatedConeTest
    have hA : (A-D).IsHermitian := (isHermitian_hermitianMatrixOfCoordinates x).sub
      (posSemidef_real_smul_one (k := k) a ha).isHermitian
    rw [hermitianMatrixOfCoordinates_readout _ hA]
  have hC : T * complexWishartDensityConstant k p = C := by
    unfold complexWishartDensityConstant
    rw [div_eq_mul_inv,mul_left_comm,ENNReal.mul_inv_cancel
      (complexWishartDeterminantTiltMass_ne_zero k p) (complexWishartDeterminantTiltMass_ne_top k p),mul_one]
  change C * (w (x-d) * F (hermitianMatrixOfCoordinates (x-d))) =
    (K*T) * (complexWishartCoordinateDensity p x * G A)
  rw [hF',hG']
  by_cases hp : (A-D).PosDef
  · have hA : A.PosDef := by
      have h : (A-D+D).PosDef := hp.add_posSemidef (posSemidef_real_smul_one (k := k) a ha)
      rwa [sub_add_cancel] at h
    have hW : w (x-d) = K*w x := by
      unfold w complexWishartSquareWeight K
      rw [hSub]
      change (if (A-D).PosDef then _ else _) = _ * (if A.PosDef then _ else _)
      rw [ite_eq_left hp,ite_eq_left hA,Matrix.trace_sub,Complex.sub_re,hTr,
        show -(A.trace.re-a*k) = a*k-A.trace.re by ring,sub_eq_add_neg,Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [hW,ite_eq_left hp]
    unfold complexWishartCoordinateDensity
    change C * ((K*w x)*(ENNReal.ofReal (A.det.re^p)*f A)) =
      (K*T)*(complexWishartDensityConstant k p*(w x*ENNReal.ofReal (A.det.re^p))*f A)
    rw [show (K*T)*(complexWishartDensityConstant k p*(w x*ENNReal.ofReal (A.det.re^p))*f A) =
        (T*complexWishartDensityConstant k p)*(K*w x*(ENNReal.ofReal (A.det.re^p)*f A)) by ac_rfl,hC]
  · have hW : w (x-d) = 0 := by
      unfold w complexWishartSquareWeight
      rw [hSub]
      exact ite_eq_right hp
    rw [hW,ite_eq_right hp]
    simp

end NHBandPoisson
