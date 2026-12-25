module

public import NHBandPoisson.GinibreAlignedWishart
public import NHBandPoisson.GaussianRowArrayScaling

/-! The width-normalized Wishart identity and the aligned radial factor of Lemma 11.16. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal ComplexOrder BigOperators NNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreScaledWishartLaw (w : ℝ) (r k : ℕ) : Measure (Matrix (Fin k) (Fin k) ℂ) :=
  (complexWishartLaw r k).map (fun R ↦ (w⁻¹ : ℝ) • R)

def ginibreWishartTiltMass (w : ℝ) (k n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (w⁻¹^(k*n)) * complexWishartDeterminantTiltMass k n

private theorem posDef_real_inv_smul_iff (w : ℝ) (hw : 0 < w) (A : M) :
    ((w⁻¹ : ℝ) • A).PosDef ↔ A.PosDef := by
  constructor
  · intro h
    have ht := h.smul hw
    rwa [smul_smul,mul_inv_cancel₀ hw.ne',one_smul] at ht
  · intro h
    exact h.smul (inv_pos.mpr hw)

private theorem matrix_real_smul_eq_complex (c : ℝ) (A : M) :
    c • A = (c:ℂ) • A := by
  ext i j
  change c • A i j = (c:ℂ) * A i j
  exact Complex.real_smul

private theorem ginibreScaledWishart_translate (w q : ℝ) (hw : 0 < w) (A : M) :
    (w⁻¹ : ℝ) • A + (q:ℂ) • (1:M) = (w⁻¹ : ℝ) • (A+(w*q:ℝ) • (1:M)) := by
  rw [← matrix_real_smul_eq_complex q,smul_add,smul_smul,← mul_assoc,inv_mul_cancel₀ hw.ne',one_mul]

private theorem ginibreScaledWishart_coneTest (w q : ℝ) (hw : 0 < w) (f : M → ℝ≥0∞) (A : M) :
    complexWishartTranslatedConeTest q f ((w⁻¹ : ℝ) • A) =
      complexWishartTranslatedConeTest (w*q) (fun R : M ↦ f ((w⁻¹ : ℝ) • R)) A := by
  classical
  let H := (hermitianMatrixOfCoordinatesLinear k).comp (hermitianMatrixReadoutLinear k)
  have hShift : (w⁻¹ : ℝ) • A - (q:ℂ) • (1:M) =
      (w⁻¹ : ℝ) • (A-((w*q:ℝ):ℂ) • (1:M)) := by
    rw [← matrix_real_smul_eq_complex q,← matrix_real_smul_eq_complex (w*q),
      smul_sub,smul_smul,← mul_assoc,inv_mul_cancel₀ hw.ne',one_mul]
  unfold complexWishartTranslatedConeTest
  change (if (H ((w⁻¹ : ℝ) • A - (q:ℂ) • (1:M))).PosDef then f ((w⁻¹ : ℝ) • A) else 0) =
    if (H (A-((w*q:ℝ):ℂ) • (1:M))).PosDef then f ((w⁻¹ : ℝ) • A) else 0
  rw [hShift,map_smul,posDef_real_inv_smul_iff _ hw]

private theorem ginibreScaledWishart_detPow (w : ℝ) (hw : 0 < w) (n : ℕ) (A : M) :
    ENNReal.ofReal ((((w⁻¹ : ℝ) • A).det.re)^n) =
      ENNReal.ofReal (w⁻¹^(k*n)) * ENNReal.ofReal (A.det.re^n) := by
  rw [matrix_real_smul_eq_complex,Matrix.det_smul,Fintype.card_fin,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_pow,← pow_mul,
    ENNReal.ofReal_mul (by positivity)]

set_option maxHeartbeats 2600000 in
/-- The translated aligned weight is a rectangular Wishart weight restricted to the translated cone. -/
theorem lintegral_ginibreScaledWishart_alignedShift (w q : ℝ) (hw : 0 < w) (hq : 0 ≤ q) (n : ℕ)
    {f : M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ R, ENNReal.ofReal ((R+(q:ℂ) • (1:M)).det.re^n) * f (R+(q:ℂ) • (1:M))
      ∂ginibreScaledWishartLaw w k k) =
      (ginibreWishartTiltMass w k n * ENNReal.ofReal (Real.exp (w*q*k))) *
      ∫⁻ R, complexWishartTranslatedConeTest q f R ∂ginibreScaledWishartLaw w (k+n) k := by
  let S (R : M) := (w⁻¹ : ℝ) • R
  let g (R : M) := f (S R)
  let F (R : M) := ENNReal.ofReal ((R+(q:ℂ) • (1:M)).det.re^n) * f (R+(q:ℂ) • (1:M))
  let G := complexWishartTranslatedConeTest q f
  have hS : Measurable S := by
    change Measurable ((w⁻¹ : ℝ) • (id : M → M))
    exact (continuous_id.const_smul (w⁻¹ : ℝ)).measurable
  have hg : Measurable g := hf.comp hS
  have hF : Measurable F :=
    ((Complex.continuous_re.comp (continuous_id.add continuous_const).matrix_det).pow _).measurable.ennreal_ofReal.mul
      (hf.comp (continuous_id.add continuous_const).measurable)
  have hG : Measurable G := measurable_complexWishartTranslatedConeTest q hf
  change (∫⁻ R, F R ∂(complexWishartLaw k k).map S) =
    _ * ∫⁻ R, G R ∂(complexWishartLaw (k+n) k).map S
  rw [lintegral_map hF hS,lintegral_map hG hS]
  have hF' (R : M) : F (S R) = ENNReal.ofReal (w⁻¹^(k*n)) *
      (ENNReal.ofReal ((R+((w*q:ℝ):ℂ) • (1:M)).det.re^n) * g (R+((w*q:ℝ):ℂ) • (1:M))) := by
    unfold F S g
    rw [ginibreScaledWishart_translate w q hw]
    rw [matrix_real_smul_eq_complex (w*q) (1:M),ginibreScaledWishart_detPow w hw,mul_assoc]
  have hG' (R : M) : G (S R) = complexWishartTranslatedConeTest (w*q) g R :=
    ginibreScaledWishart_coneTest _ _ hw _ _
  have hMeas : Measurable (fun R : M ↦
      ENNReal.ofReal ((R+((w*q:ℝ):ℂ) • (1:M)).det.re^n) * g (R+((w*q:ℝ):ℂ) • (1:M))) :=
    ((Complex.continuous_re.comp (continuous_id.add continuous_const).matrix_det).pow _).measurable.ennreal_ofReal.mul
      (hg.comp (continuous_id.add continuous_const).measurable)
  simp_rw [hF',hG']
  rw [lintegral_const_mul _ hMeas,lintegral_complexWishartLaw_alignedShift n (w*q) (mul_nonneg hw.le hq) hg]
  unfold ginibreWishartTiltMass
  ac_rfl

private theorem complexWishartColumnGram_realScalar {r : ℕ}
    (c : ℝ) (X : Matrix (Fin k) (Fin r) ℂ) :
    complexWishartColumnGram ((c:ℂ) • X) = (c^2 : ℝ) • complexWishartColumnGram X := by
  rw [matrix_real_smul_eq_complex,complexWishartColumnGram,complexWishartColumnGram,
    Matrix.transpose_smul,Matrix.conjTranspose_smul,show star (c:ℂ) = (c:ℂ) from Complex.conj_ofReal c,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_pow,pow_two]

theorem ginibreScaledWishartLaw_eq_gaussianGram (w : ℝ≥0) (hw : 0 < w) (r k : ℕ) :
    ginibreScaledWishartLaw w r k =
      (circularGaussianRowArrayLaw (Fin k) (Fin r) (2*w)⁻¹).map complexWishartColumnGram := by
  have hw' : 0 < (w:ℝ) := hw
  let c := (Real.sqrt (w:ℝ))⁻¹
  have hc : c^2 = (w:ℝ)⁻¹ := by unfold c; rw [inv_pow,Real.sq_sqrt hw'.le]
  have hVar : (show ℝ≥0 from ⟨c^2,sq_nonneg c⟩) * (1/2) = (2*w)⁻¹ := by
    apply NNReal.eq
    change c^2 * (1/2) = (2*(w:ℝ))⁻¹
    rw [hc]
    field_simp [hw'.ne']
  have hG := measurePreserving_smul_circularGaussianRowArray (I := Fin k) (J := Fin r) (1/2) c
  rw [hVar] at hG
  have hS : Measurable (fun X : Matrix (Fin k) (Fin k) ℂ ↦ ((w:ℝ)⁻¹ : ℝ) • X) :=
    (continuous_id.const_smul (w:ℝ)⁻¹).measurable
  unfold ginibreScaledWishartLaw complexWishartLaw
  rw [← hG.map_eq,Measure.map_map hS continuous_complexWishartColumnGram.measurable,
    Measure.map_map continuous_complexWishartColumnGram.measurable hG.measurable]
  congr 1
  funext X
  simp only [Function.comp_apply,complexWishartColumnGram_realScalar,hc]

end NHBandPoisson
