module

public import NHBandPoisson.GinibreCayleySchurStep
public import NHBandPoisson.GinibreCayleyRadialConstants
public import NHBandPoisson.ComplexKernelGaussian

/-! Translation removes the imaginary part of the scalar Schur shift.
Multiplication by the Cayley denominator then removes the remaining
elliptic quadratic form and contributes its exact determinant. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate

namespace NHBandPoisson

theorem lintegral_ginibreCayleyDiagonal_fiber {a : ℝ} (ha : 0 < a) (v p : ℝ) :
    (∫⁻ t : ℝ, ENNReal.ofReal ((a^2+(t-v)^2)^(-p))) =
      ENNReal.ofReal (a^(1-2*p))*(∫⁻ t : ℝ, ENNReal.ofReal ((1+t^2)^(-p))) := by
  let f (t : ℝ) := ENNReal.ofReal ((a^2+t^2)^(-p))
  have hf : Measurable f := by unfold f; fun_prop
  let r (t : ℝ) := t-v
  have hR : MeasurePreserving r (volume : Measure ℝ) volume := by
    simpa only [r,sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-v)
  have hShift : (∫⁻ t, f (r t)) = ∫⁻ t, f t := by
    rw [← lintegral_map hf hR.measurable,hR.map_eq]
  have hMap : (volume : Measure ℝ).map (fun x : ℝ ↦ a*x) = ENNReal.ofReal a⁻¹ • volume := by
    change (volume : Measure ℝ).map (fun x : ℝ ↦ a • x)=_
    rw [map_addHaar_smul volume ha.ne',Module.finrank_self,pow_one,abs_inv,abs_of_pos ha]
  have hScale : (∫⁻ t, f t) = ENNReal.ofReal a*(∫⁻ t, f (a*t)) := by
    have haM : Measurable (fun t : ℝ ↦ a*t) := by fun_prop
    rw [← lintegral_map hf haM,hMap,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
      ← ENNReal.ofReal_mul ha.le,mul_inv_cancel₀ ha.ne',ENNReal.ofReal_one,one_mul]
  have hPoint (t : ℝ) : f (a*t) =
      ENNReal.ofReal (a^(-2*p))*ENNReal.ofReal ((1+t^2)^(-p)) := by
    unfold f
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _),
      show a^2+(a*t)^2=a^2*(1+t^2) by ring,Real.mul_rpow (sq_nonneg _) (by positivity),
      ← Real.rpow_natCast_mul ha.le]
    push_cast
    ring_nf
  change (∫⁻ t, f (r t)) = _
  rw [hShift,hScale]
  simp_rw [hPoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,← ENNReal.ofReal_mul ha.le]
  congr 2
  conv_lhs => lhs; rw [← Real.rpow_one a]
  rw [← Real.rpow_add ha]
  ring_nf

variable {m : ℕ}
local notation "F" => Fin m
local notation "M" => Matrix F F ℂ
local notation "V" => Matrix F (Fin 1) ℂ

def ginibreCayleyVectorColumn (z : F → ℂ) : V :=
  fun i _ ↦ z i

def ginibreCayleyEllipticQuadratic (H : M) (z : F → ℂ) : ℝ :=
  let Z := ginibreCayleyVectorColumn z
  ((Zᴴ*(ginibreCayleyGram H)⁻¹*Z) 0 0).re

theorem ginibreCayleyEllipticQuadratic_nonneg (H : M) (hH : H.IsHermitian) (z : F → ℂ) :
    0 ≤ ginibreCayleyEllipticQuadratic H z := by
  let Z := ginibreCayleyVectorColumn z
  have hG := (ginibreCayleyGram_posDef H hH).posSemidef.inv
  have h := (hG.conjTranspose_mul_mul_same Z).diag_nonneg (i:=0)
  exact (Complex.nonneg_iff.mp h).1

theorem ginibreCayleyEllipticQuadratic_mulVec (H : M) (hH : H.IsHermitian) (z : F → ℂ) :
    ginibreCayleyEllipticQuadratic H (ginibreCayleyDenominator H *ᵥ z) =
      ∑ i, ‖z i‖^2 := by
  let D := ginibreCayleyDenominator H
  let Z := ginibreCayleyVectorColumn z
  have hD := isUnit_det_ginibreCayleyDenominator H hH
  have hAdj : Dᴴ*D⁻¹ᴴ=1 := by
    rw [← Matrix.conjTranspose_mul,Matrix.nonsing_inv_mul _ hD,Matrix.conjTranspose_one]
  have hGram : Dᴴ*(ginibreCayleyGram H)⁻¹*D=1 := by
    rw [ginibreCayleyGram_inv H hH,← Matrix.mul_assoc Dᴴ D⁻¹ᴴ D⁻¹,hAdj,Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hD]
  have hCol : ginibreCayleyVectorColumn (D*ᵥz)=D*Z := rfl
  have hQ : (D*Z)ᴴ*(ginibreCayleyGram H)⁻¹*(D*Z)=Zᴴ*(Dᴴ*(ginibreCayleyGram H)⁻¹*D)*Z := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  unfold ginibreCayleyEllipticQuadratic
  change (((ginibreCayleyVectorColumn (D*ᵥz))ᴴ*(ginibreCayleyGram H)⁻¹*
    ginibreCayleyVectorColumn (D*ᵥz)) 0 0).re = _
  rw [hCol,hQ,hGram,Matrix.mul_one,Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (conj (z i)*z i).re=_
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]

theorem lintegral_ginibreCayleyEllipticRadial (H : M) (hH : H.IsHermitian) (p : ℝ) :
    (∫⁻ z : F → ℂ, ENNReal.ofReal ((1+ginibreCayleyEllipticQuadratic H z)^(-p))) =
      ENNReal.ofReal (‖(ginibreCayleyDenominator H).det‖^2)*
        (∫⁻ z : F → ℂ, ENNReal.ofReal ((1+∑ i, ‖z i‖^2)^(-p))) := by
  let f (z : F → ℂ) := ENNReal.ofReal ((1+ginibreCayleyEllipticQuadratic H z)^(-p))
  have hc : Continuous (fun z : F → ℂ ↦ ginibreCayleyEllipticQuadratic H z) := by
    unfold ginibreCayleyEllipticQuadratic ginibreCayleyVectorColumn
    fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  rw [show (fun z : F → ℂ ↦ ENNReal.ofReal ((1+ginibreCayleyEllipticQuadratic H z)^(-p)))=f from rfl,
    lintegral_complexMatrix_mulVec _ (isUnit_det_ginibreCayleyDenominator H hH).ne_zero hf]
  simp only [f,ginibreCayleyEllipticQuadratic_mulVec H hH]

end NHBandPoisson
