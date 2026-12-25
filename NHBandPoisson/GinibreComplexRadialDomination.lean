module

public import NHBandPoisson.GinibreComplexRadialWeight
public import NHBandPoisson.GinibreScaledWishartDensity
public import NHBandPoisson.GinibreWishartNormTail

/-! Dominate integrals on complex-displaced radial domains by normalized Wishart tails. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "H" => HermitianMatrixCoordinates k

/-- A real Wishart integral dominates the entire radial weight on any
positive-cone domain after a small complex displacement. -/
theorem lintegral_ginibreComplexRadialWeight_shift_le (w : ℝ) (hw : 0 < w) (n : ℕ)
    (P : M → ℂ) (E : M) {b : ℝ} (hb : 0 ≤ b) (hE : ‖E‖ ≤ b)
    {D : Set H} (hD : MeasurableSet D) (hDP : ∀ x ∈ D, (hermitianMatrixOfCoordinates x).PosDef)
    {f : M → ℝ≥0∞} (hf : Measurable f)
    (hP : ∀ x ∈ D, ENNReal.ofReal ‖P (hermitianMatrixOfCoordinates x+E)‖ ≤
      f (hermitianMatrixOfCoordinates x+((k:ℝ)^3*b) • (1:M))) :
    ginibreScaledWishartDensityConstant w k n *
      (∫⁻ x in D, ENNReal.ofReal ‖ginibreComplexRadialWeight w n P
        (hermitianMatrixOfCoordinates x+E)‖) ≤
      ENNReal.ofReal (Real.exp (w*(k:ℝ)*(b+(k:ℝ)^3*b))) *
        ∫⁻ R, f R ∂ginibreScaledWishartLaw w (k+n) k := by
  classical
  let η := (k:ℝ)^3*b
  let A (x : H) := hermitianMatrixOfCoordinates x
  let d := hermitianMatrixReadout (η • (1:M))
  let c := ENNReal.ofReal (Real.exp (w*(k:ℝ)*(b+η)))
  let C := ginibreScaledWishartDensityConstant w k n
  let g (x : H) := ginibreScaledWishartWeight w n x * f (A x)
  have hη : 0 ≤ η := by positivity
  have hηP : (η • (1:M)).PosSemidef := Matrix.PosSemidef.one.smul hη
  have hA (x : H) : A (x+d) = A x+η • (1:M) := by
    have h := (hermitianMatrixOfCoordinatesLinear k).map_add x d
    change A (x+d) = A x+A d at h
    rwa [show A d = η • (1:M) from hermitianMatrixOfCoordinates_readout _ hηP.isHermitian] at h
  have hg : Measurable g := (measurable_ginibreScaledWishartWeight w k n).mul
    (hf.comp (continuous_hermitianMatrixOfCoordinates k).measurable)
  have hV : MeasurePreserving (fun x : H ↦ x+d) volume volume :=
    (measurePreserving_add_right (volume : Measure (Fin k → ℝ)) d.1).prod
      (measurePreserving_add_right (volume : Measure (FlagLowerEntry k → ℂ)) d.2)
  let I (x : H) := ENNReal.ofReal ‖ginibreComplexRadialWeight w n P (A x+E)‖
  have hBound (x : H) : D.indicator I x ≤ c*g (x+d) := by
    by_cases hx : x ∈ D
    · have hs := hDP x hx
      have ht : (A (x+d)).PosDef := by rw [hA]; exact hs.add_posSemidef hηP
      have hDet : 0 ≤ (A (x+d)).det.re := (Complex.pos_iff.mp ht.det_pos).1.le
      have hNorm := norm_ginibreComplexRadialWeight_add_le w hw.le n P (A x) E
        hs.posSemidef hb hE
      simp only [indicator_of_mem hx,I,g,ginibreScaledWishartWeight]
      change _ ≤ c*((if (A (x+d)).PosDef then
        ENNReal.ofReal (Real.exp (-w*(A (x+d)).trace.re)*(A (x+d)).det.re^n) else 0)*f (A (x+d)))
      rw [ite_eq_left ht]
      calc
        _ ≤ c * (ENNReal.ofReal
            (Real.exp (-w*(A (x+d)).trace.re)*(A (x+d)).det.re^n) *
              ENNReal.ofReal ‖P (A x+E)‖) := by
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-w*(A (x+d)).trace.re) *
            (A (x+d)).det.re^n),← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          rw [hA,← mul_assoc]
          exact hNorm
        _ ≤ _ := by
          have hTest := hP x hx
          rw [← hA] at hTest
          gcongr
    · simp [indicator_of_notMem hx]
  have hShift : (∫⁻ x : H, g (x+d)) = ∫⁻ x, g x := by
    rw [← lintegral_map hg hV.measurable,hV.map_eq]
  have hDom : (∫⁻ x in D, I x) ≤ c*(∫⁻ x, g x) := by
    rw [← lintegral_indicator hD]
    refine (lintegral_mono hBound).trans_eq ?_
    have hMeas : Measurable (fun x : H ↦ g (x+d)) := hg.comp hV.measurable
    rw [lintegral_const_mul _ hMeas,hShift]
  change C*(∫⁻ x in D, I x) ≤ c*_
  rw [lintegral_ginibreScaledWishartLaw_eq_density w hw k n hf]
  rw [mul_left_comm c C]
  exact mul_le_mul_right hDom C

theorem lintegral_ginibreComplexRadialWeight_outside_le (n : ℕ) (hk : 0 < k)
    (P : M → ℂ) (E : M) {b C ε : ℝ} (hb : 0 ≤ b) (hE : ‖E‖ ≤ b)
    (hC : 0 ≤ C) (hε : 0 < ε) (hε' : ε < 1) (p : ℕ) (hp : 4*p ≤ k+n)
    {D : Set H} (hD : MeasurableSet D) (hDP : ∀ x ∈ D, (hermitianMatrixOfCoordinates x).PosDef)
    (hFar : ∀ x ∈ D, 4*ε ≤ ‖hermitianMatrixOfCoordinates x+((k:ℝ)^3*b) • (1:M)-(1:M)‖)
    (hP : ∀ x ∈ D, ‖P (hermitianMatrixOfCoordinates x+E)‖ ≤
      C*(1+‖hermitianMatrixOfCoordinates x+((k:ℝ)^3*b) • (1:M)‖)^p) :
    let w : ℝ := ((k+n:ℕ):ℝ)
    ginibreScaledWishartDensityConstant w k n *
      (∫⁻ x in D, ENNReal.ofReal ‖ginibreComplexRadialWeight w n P
        (hermitianMatrixOfCoordinates x+E)‖) ≤
      ENNReal.ofReal (Real.exp (w*(k:ℝ)*(b+(k:ℝ)^3*b))) * ENNReal.ofReal C *
      (ENNReal.ofReal (Real.exp (4*(k:ℝ)*(p:ℝ)))^(1/2:ℝ) *
        ENNReal.ofReal (4*(k:ℝ)^2 * Real.exp (-ginibreWishartTwoSidedRate ε*w))^(1/2:ℝ)) := by
  let w : ℝ := ((k+n:ℕ):ℝ)
  let B := {R : M | 4*ε ≤ ‖R-(1:M)‖}
  let ν := ginibreScaledWishartLaw w (k+n) k
  let G (R : M) := ENNReal.ofReal ((1+‖R‖)^p)
  let f (R : M) := B.indicator (fun R ↦ ENNReal.ofReal C * G R) R
  have hDist : Continuous (fun R : M ↦ ‖R-(1:M)‖) := (continuous_id.sub continuous_const).norm
  have hMark : Continuous (fun R : M ↦ (1+‖R‖)^p) := (continuous_const.add continuous_norm).pow p
  have hB : MeasurableSet B := measurableSet_le measurable_const hDist.measurable
  have hG : Measurable G := hMark.measurable.ennreal_ofReal
  have hf : Measurable f := (measurable_const.mul hG).indicator hB
  have hw : 0 < w := Nat.cast_pos.mpr (by omega)
  refine (lintegral_ginibreComplexRadialWeight_shift_le w hw n P E hb hE hD hDP hf ?_).trans ?_
  · intro x hx
    unfold f G
    have hxB : hermitianMatrixOfCoordinates x+((k:ℝ)^3*b) • (1:M) ∈ B := hFar x hx
    rw [indicator_of_mem hxB,← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hP x hx)
  · change _ * (∫⁻ R, f R ∂ν) ≤ _
    unfold f
    rw [lintegral_indicator hB,lintegral_const_mul _ hG,← mul_assoc]
    exact mul_le_mul_right
      (lintegral_ginibreWishart_matrix_far_pow_le (k+n) hk (by omega) p hp hε hε') _

end NHBandPoisson
