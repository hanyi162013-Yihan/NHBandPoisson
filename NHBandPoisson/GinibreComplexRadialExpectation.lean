module

public import NHBandPoisson.GinibreComplexRadialDomination
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The undisplaced positive-cone integral is exactly the rectangular Wishart expectation. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "H" => HermitianMatrixCoordinates k

theorem ginibreScaledWishartDensityConstant_ne_zero (w : ℝ) (hw : 0 < w) (k n : ℕ) :
    ginibreScaledWishartDensityConstant w k n ≠ 0 :=
  mul_ne_zero (complexWishartDensityConstant_ne_zero k n) (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem ginibreScaledWishartDensityConstant_ne_top (w : ℝ) (k n : ℕ) :
    ginibreScaledWishartDensityConstant w k n ≠ ⊤ :=
  ENNReal.mul_ne_top (complexWishartDensityConstant_ne_top k n) ENNReal.ofReal_ne_top

def ginibreRadialCone (k : ℕ) (q : ℝ) : Set (HermitianMatrixCoordinates k) :=
  {x | (hermitianMatrixOfCoordinates x-q • (1:Matrix (Fin k) (Fin k) ℂ)).PosDef}

theorem measurableSet_ginibreRadialCone (k : ℕ) (q : ℝ) :
    MeasurableSet (ginibreRadialCone k q) := by
  let S := q • (1:Matrix (Fin k) (Fin k) ℂ)
  let d := hermitianMatrixReadout S
  have hS : S.IsHermitian := Matrix.isHermitian_one.smul (IsSelfAdjoint.all q)
  have hd := hermitianMatrixOfCoordinates_readout S hS
  have h (x : HermitianMatrixCoordinates k) :
      hermitianMatrixOfCoordinates (x-d) = hermitianMatrixOfCoordinates x-S := by
    have h₀ := (hermitianMatrixOfCoordinatesLinear k).map_sub x d
    change hermitianMatrixOfCoordinates (x-d) = hermitianMatrixOfCoordinates x -
      hermitianMatrixOfCoordinates d at h₀
    rwa [hd] at h₀
  have hEq : ginibreRadialCone k q =
      (fun x : HermitianMatrixCoordinates k ↦ x-d) ⁻¹' {x | (hermitianMatrixOfCoordinates x).PosDef} := by
    ext x
    change (hermitianMatrixOfCoordinates x-S).PosDef ↔ (hermitianMatrixOfCoordinates (x-d)).PosDef
    rw [h]
  rw [hEq]
  exact (continuous_id.sub continuous_const).measurable (measurableSet_hermitianMatrixOfCoordinates_posDef k)

theorem ginibreScaledWishartLaw_eq_map_density (w : ℝ) (hw : 0 < w) (k n : ℕ) :
    ginibreScaledWishartLaw w (k+n) k =
      (volume.withDensity (fun x ↦ ginibreScaledWishartDensityConstant w k n *
        ginibreScaledWishartWeight w n x)).map hermitianMatrixOfCoordinates := by
  apply Measure.ext_of_lintegral
  intro f hf
  let C := ginibreScaledWishartDensityConstant w k n
  let g := ginibreScaledWishartWeight (k := k) w n
  have hA := (continuous_hermitianMatrixOfCoordinates k).measurable
  have hg := measurable_ginibreScaledWishartWeight w k n
  have hCg : Measurable (fun x : HermitianMatrixCoordinates k ↦ C*g x) := measurable_const.mul hg
  have hF : Measurable (fun x : HermitianMatrixCoordinates k ↦ f (hermitianMatrixOfCoordinates x)) :=
    hf.comp hA
  rw [lintegral_map hf hA,
    lintegral_withDensity_eq_lintegral_mul _ hCg hF,
    lintegral_ginibreScaledWishartLaw_eq_density w hw k n hf]
  simp only [Pi.mul_apply,mul_assoc]
  have hTest : Measurable (fun x : HermitianMatrixCoordinates k ↦
      g x * f (hermitianMatrixOfCoordinates x)) := hg.mul hF
  exact (lintegral_const_mul C hTest).symm

private theorem ginibreComplexRadialWeight_eq_smul {w : ℝ} {n : ℕ} (P : M → ℂ) (x : H)
    (hx : x ∈ ginibreRadialCone k 0) :
    ginibreComplexRadialWeight w n P (hermitianMatrixOfCoordinates x) =
      (ginibreScaledWishartWeight w n x).toReal • P (hermitianMatrixOfCoordinates x) := by
  classical
  let A := hermitianMatrixOfCoordinates x
  have hA : A.PosDef := by simpa [ginibreRadialCone,A] using hx
  have hTr : A.trace = (A.trace.re:ℂ) := by
    apply Complex.ext
    · simp
    · simp [A,Matrix.trace,Matrix.diag,Complex.im_sum]
  have hD : A.det = (A.det.re:ℂ) := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using (Complex.pos_iff.mp hA.det_pos).2.symm
  have hD₀ : 0 ≤ A.det.re := (Complex.pos_iff.mp hA.det_pos).1.le
  have hWeight : ginibreScaledWishartWeight w n x =
      ENNReal.ofReal (Real.exp (-w*A.trace.re)*A.det.re^n) := by
    unfold ginibreScaledWishartWeight
    change (if A.PosDef then _ else 0) = _
    rw [ite_eq_left hA]
  rw [hWeight,ENNReal.toReal_ofReal (by positivity)]
  change Complex.exp (-(w:ℂ)*A.trace)*A.det^n*P A =
    (Real.exp (-w*A.trace.re)*A.det.re^n) • P A
  rw [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_pow,← hD,← hTr]

theorem integral_ginibreScaledWishartLaw_eq_radialWeight (w : ℝ) (hw : 0 < w) (n : ℕ)
    (P : M → ℂ) (hP : Measurable P) :
    (∫ A, P A ∂ginibreScaledWishartLaw w (k+n) k) =
      (ginibreScaledWishartDensityConstant w k n).toReal •
        ∫ x in ginibreRadialCone k 0, ginibreComplexRadialWeight w n P
          (hermitianMatrixOfCoordinates x) := by
  let C := ginibreScaledWishartDensityConstant w k n
  let g := ginibreScaledWishartWeight (k:=k) w n
  let D := ginibreRadialCone k 0
  let A (x : H) := hermitianMatrixOfCoordinates x
  have hA : Measurable A := (continuous_hermitianMatrixOfCoordinates k).measurable
  have hD : MeasurableSet D := measurableSet_ginibreRadialCone k 0
  have hg := measurable_ginibreScaledWishartWeight w k n
  have hCg : Measurable (fun x : H ↦ C*g x) := measurable_const.mul hg
  have hFin : ∀ᵐ x : H ∂volume, C*g x < ⊤ := Filter.Eventually.of_forall fun x ↦ by
    have hG : g x ≠ ⊤ := by
      classical
      by_cases hx : (A x).PosDef <;> simp [g,ginibreScaledWishartWeight,A,hx]
    exact (ENNReal.mul_ne_top (ginibreScaledWishartDensityConstant_ne_top w k n) hG).lt_top
  rw [ginibreScaledWishartLaw_eq_map_density w hw k n, integral_map hA.aemeasurable hP.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hCg hFin]
  simp only [ENNReal.toReal_mul,mul_smul]
  rw [integral_smul,← integral_indicator hD]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      exact (ginibreComplexRadialWeight_eq_smul P x hx).symm
    · have hPD : ¬(A x).PosDef := by simpa [D,ginibreRadialCone,A] using hx
      have h0 : g x=0 := by
        classical
        unfold g ginibreScaledWishartWeight
        exact ite_eq_right hPD
      change (g x).toReal • P (A x) = _
      rw [h0,ENNReal.toReal_zero,zero_smul,indicator_of_notMem hx]

end NHBandPoisson
