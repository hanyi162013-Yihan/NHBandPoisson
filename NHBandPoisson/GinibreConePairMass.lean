module

public import NHBandPoisson.GinibreConeBetaIntegral

/-! The normalized one-step weight on the cone has an exact Wishart beta mass. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k

private theorem det_re_real_smul (c : ℝ) (A : M) :
    ((Complex.ofReal c) • A).det.re=c^k*A.det.re := by
  rw [Matrix.det_smul,Fintype.card_fin,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

def ginibreConePairScale (k w : ℕ) : ℝ :=
  (3:ℝ)^(k*(3*w))/(2:ℝ)^(k*(2*w))

theorem hermitianConePairWeight_one_eq_beta (w : ℕ) {A : M} (hA : A.PosDef) :
    hermitianConePairWeight w 1 A =
      ENNReal.ofReal (ginibreConePairScale k w)*ginibreConeBetaWeight w (2*w) 1 ((2:ℂ) • A) := by
  have h₂ : (0:ℂ)<2 := Complex.pos_iff.mpr ⟨by norm_num,by norm_num⟩
  have hD : 0<((1:M)+(2:ℂ) • A).det.re :=
    (Complex.pos_iff.mp (Matrix.PosDef.one.add (hA.smul h₂)).det_pos).1
  have hAvg :
      (hermitianConePairAverage 1 A).det.re = ((3:ℝ)^k)⁻¹ * ((1:M)+(2:ℂ) • A).det.re := by
    unfold hermitianConePairAverage
    rw [show (1/3:ℂ)=Complex.ofReal ((3:ℝ)⁻¹) by simp [one_div],det_re_real_smul,inv_pow]
  have hScaled : ((2:ℂ) • A).det.re=(2:ℝ)^k*A.det.re := by
    simpa only [Complex.ofReal_ofNat] using det_re_real_smul 2 A
  unfold hermitianConePairWeight ginibreConeBetaWeight
  rw [hAvg,hScaled,Matrix.det_one, Complex.one_re,one_mul,one_pow,one_mul,
    ← ENNReal.ofReal_mul (by unfold ginibreConePairScale; positivity),div_pow,← pow_mul,
    ← pow_mul,show w+2*w=3*w by omega,mul_pow,mul_pow,inv_pow,← pow_mul,← pow_mul]
  congr 1
  unfold ginibreConePairScale
  field_simp [hD.ne']

set_option maxHeartbeats 1400000 in
theorem lintegral_hermitianConePairWeight_one_eq_wishartRatio (w : ℕ) (hw : k≤w) :
    (∫⁻ x : X, hermitianConePairWeight w 1 (hermitianMatrixOfCoordinates x) ∂hermitianConeMeasure k) =
      ENNReal.ofReal (ginibreConePairScale k w) *
        ((complexWishartDensityConstant k (w-k))⁻¹ * (complexWishartDensityConstant k (2*w-k))⁻¹ *
          complexWishartDensityConstant k (3*w-k)) := by
  let μ := hermitianConeMeasure k
  let E (p : M × M) := ginibreConeBetaWeight w (2*w) p.1 p.2
  let K (x : X) : M × M := (1,hermitianMatrixOfCoordinates x)
  let F := E ∘ K
  let s := Real.sqrt 2
  let T : M := (Complex.ofReal s) • 1
  let C := hermitianMatrixCongruence T
  have hs : 0<s := Real.sqrt_pos.mpr (by norm_num)
  have hT : T.PosDef := Matrix.PosDef.one.smul (Complex.pos_iff.mpr ⟨by simpa,by simp⟩)
  have hC : Measurable C := C.toContinuousLinearMap.continuous.measurable
  have hE : Measurable E := measurable_ginibreConeBetaWeight w (2*w)
  have hK : Measurable K :=
    (measurable_const : Measurable (fun _ : X ↦ (1:M))).prodMk
      (continuous_hermitianMatrixOfCoordinates k).measurable
  have hF : Measurable F := hE.comp hK
  have hScalar : Complex.ofReal s * Complex.ofReal s=2 := by
    rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hCong (x : X) : hermitianMatrixOfCoordinates (C x)=(2:ℂ) • hermitianMatrixOfCoordinates x := by
    have hStar : Tᴴ=T := hT.isHermitian
    change hermitianMatrixOfCoordinates (hermitianMatrixCongruence T x)=_
    rw [hermitianMatrixOfCoordinates_congruence,hStar]
    dsimp only [T]
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_smul,hScalar]
  have hAe : (fun x : X ↦ hermitianConePairWeight w 1 (hermitianMatrixOfCoordinates x)) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (ginibreConePairScale k w)*F (C x) := by
    filter_upwards [ae_hermitianConeMeasure_posDef k] with x hx
    change hermitianConePairWeight w 1 _ = ENNReal.ofReal (ginibreConePairScale k w) *
      ginibreConeBetaWeight w (2*w) 1 (hermitianMatrixOfCoordinates (C x))
    rw [hCong]
    exact hermitianConePairWeight_one_eq_beta w hx
  have hBeta := lintegral_ginibreConeBetaWeight (k:=k) (w-k) (2*w-k)
  have h₁ : k+(w-k)=w := Nat.add_sub_of_le hw
  have h₂ : k+(2*w-k)=2*w := Nat.add_sub_of_le (by omega)
  have h₃ : w+(2*w-k)=3*w-k := by omega
  rw [h₁,h₂,h₃] at hBeta
  rw [lintegral_congr_ae hAe,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_map hF hC]
  change ENNReal.ofReal (ginibreConePairScale k w)*(∫⁻ x : X, F x ∂μ.map C)=_
  rw [map_hermitianConeMeasure_congruence hT]
  exact congrArg (fun a ↦ ENNReal.ofReal (ginibreConePairScale k w)*a) hBeta

end NHBandPoisson
