module

public import NHBandPoisson.GinibreScaledWishart

/-! The positive-cone density for the width-normalized Wishart matrix. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Module
open scoped ENNReal ComplexOrder BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "H" => HermitianMatrixCoordinates k

def ginibreScaledWishartWeight (w : ℝ) (n : ℕ) (x : H) : ℝ≥0∞ := by
  classical
  let A := hermitianMatrixOfCoordinates x
  exact if A.PosDef then ENNReal.ofReal (Real.exp (-w*A.trace.re)*A.det.re^n) else 0

def ginibreScaledWishartDensityConstant (w : ℝ) (k n : ℕ) : ℝ≥0∞ :=
  complexWishartDensityConstant k n * ENNReal.ofReal (w^(finrank ℝ (HermitianMatrixCoordinates k)+k*n))

theorem measurable_ginibreScaledWishartWeight (w : ℝ) (k n : ℕ) :
    Measurable (ginibreScaledWishartWeight (k := k) w n) := by
  classical
  unfold ginibreScaledWishartWeight
  refine Measurable.ite (measurableSet_hermitianMatrixOfCoordinates_posDef k) ?_ measurable_const
  have h := continuous_hermitianMatrixOfCoordinates k
  exact ((Real.continuous_exp.comp ((Complex.continuous_re.comp h.matrix_trace).const_mul (-w))).mul
    ((Complex.continuous_re.comp h.matrix_det).pow n)).measurable.ennreal_ofReal

private theorem complexWishartCoordinateDensity_smul (w : ℝ) (hw : 0 < w) (n : ℕ) (x : H) :
    complexWishartCoordinateDensity n (w • x) =
      (complexWishartDensityConstant k n * ENNReal.ofReal (w^(k*n))) *
      ginibreScaledWishartWeight w n x := by
  classical
  let A := hermitianMatrixOfCoordinates x
  let B := hermitianMatrixOfCoordinates (w • x)
  have hB : B = w • A := (hermitianMatrixOfCoordinatesLinear k).map_smul w x
  have hPD : B.PosDef ↔ A.PosDef := by
    rw [hB]
    constructor
    · intro h
      have hh := h.smul (inv_pos.mpr hw)
      rwa [smul_smul,inv_mul_cancel₀ hw.ne',one_smul] at hh
    · exact fun h ↦ h.smul hw
  have hBC : B = (w:ℂ) • A := by
    rw [hB]
    ext i j
    exact Complex.real_smul
  have hTrace : B.trace.re = w*A.trace.re := by
    rw [hBC,Matrix.trace_smul]
    simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hDet : B.det.re = w^k*A.det.re := by
    rw [hBC,Matrix.det_smul,Fintype.card_fin,← Complex.ofReal_pow]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change complexWishartDensityConstant k n *
    ((if B.PosDef then ENNReal.ofReal (Real.exp (-B.trace.re)) else 0) *
      ENNReal.ofReal (B.det.re^n)) = _
  unfold ginibreScaledWishartWeight
  change _ = _ * (if A.PosDef then ENNReal.ofReal (Real.exp (-w*A.trace.re)*A.det.re^n) else 0)
  rw [hPD]
  split_ifs with h
  · rw [hTrace,hDet,mul_pow,← pow_mul]
    rw [show -(w*A.trace.re) = -w*A.trace.re by ring,
      ENNReal.ofReal_mul (pow_nonneg hw.le _),ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ring
  · simp

/-- Integrate a test function against the exact scaled rectangular Wishart density. -/
theorem lintegral_ginibreScaledWishartLaw_eq_density (w : ℝ) (hw : 0 < w) (k n : ℕ)
    {f : Matrix (Fin k) (Fin k) ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ A, f A ∂ginibreScaledWishartLaw w (k+n) k) =
      ginibreScaledWishartDensityConstant w k n *
        ∫⁻ x, ginibreScaledWishartWeight w n x * f (hermitianMatrixOfCoordinates x) := by
  let g (x : HermitianMatrixCoordinates k) :=
    ginibreScaledWishartWeight w n x * f (hermitianMatrixOfCoordinates x)
  let c := complexWishartDensityConstant k n * ENNReal.ofReal (w^(k*n))
  let d := finrank ℝ (HermitianMatrixCoordinates k)
  have hg : Measurable g := (measurable_ginibreScaledWishartWeight w k n).mul
    (hf.comp (continuous_hermitianMatrixOfCoordinates k).measurable)
  unfold ginibreScaledWishartLaw
  rw [lintegral_map hf (measurable_const_smul w⁻¹)]
  have hMeas : Measurable (fun A : Matrix (Fin k) (Fin k) ℂ ↦ f (w⁻¹ • A)) :=
    hf.comp (measurable_const_smul w⁻¹)
  rw [lintegral_complexWishartLaw_eq_density k n hMeas]
  have h (x : HermitianMatrixCoordinates k) :
      complexWishartCoordinateDensity n x * f (w⁻¹ • hermitianMatrixOfCoordinates x) =
      c * g (w⁻¹ • x) := by
    have hx : w • (w⁻¹ • x) = x := by rw [smul_smul,mul_inv_cancel₀ hw.ne',one_smul]
    have hx' := complexWishartCoordinateDensity_smul w hw n (w⁻¹ • x)
    rw [hx] at hx'
    have hA := (hermitianMatrixOfCoordinatesLinear k).map_smul w⁻¹ x
    change hermitianMatrixOfCoordinates (w⁻¹ • x) = w⁻¹ • hermitianMatrixOfCoordinates x at hA
    simp [g,c,hx',hA,mul_assoc]
  simp_rw [h]
  have hm : Measurable (fun x : HermitianMatrixCoordinates k ↦ g (w⁻¹ • x)) :=
    hg.comp (measurable_const_smul w⁻¹)
  let μ := (volume : Measure (Fin k → ℝ))
  let ν := (volume : Measure (FlagLowerEntry k → ℂ))
  let _ : μ.IsAddHaarMeasure := inferInstanceAs ((volume : Measure (Fin k → ℝ)).IsAddHaarMeasure)
  let _ : ν.IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure (FlagLowerEntry k → ℂ)).IsAddHaarMeasure)
  let _ : (volume : Measure (HermitianMatrixCoordinates k)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure μ ν
  rw [lintegral_const_mul _ hm,← lintegral_map hg
    (measurable_const_smul w⁻¹),Measure.map_addHaar_smul _ (inv_ne_zero hw.ne'),lintegral_smul_measure]
  change c*(ENNReal.ofReal |((w⁻¹)^d)⁻¹| * ∫⁻ x, g x) =
    ginibreScaledWishartDensityConstant w k n * ∫⁻ x, g x
  rw [inv_pow,inv_inv,abs_of_nonneg (pow_nonneg hw.le _),← mul_assoc]
  congr 1
  unfold c ginibreScaledWishartDensityConstant d
  rw [mul_assoc,← ENNReal.ofReal_mul (pow_nonneg hw.le _),← pow_add,add_comm (k*n)]

end NHBandPoisson
