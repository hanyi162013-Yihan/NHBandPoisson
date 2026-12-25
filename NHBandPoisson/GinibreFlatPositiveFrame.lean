module

public import NHBandPoisson.GinibrePositiveFrameCone

/-! The flat positive-frame partition is the exact complex matrix beta ratio. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin (n+1)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k
local notation "F" => (I → M)

def ginibreFlatPositiveAverage (A : F) : M :=
  Complex.ofReal ((n+1:ℝ)⁻¹) • ∑ i, A i

theorem ginibreFlatPositiveAverage_posDef (A : F) (hA : ∀ i, (A i).PosDef) :
    (ginibreFlatPositiveAverage A).PosDef := by
  apply (Matrix.posDef_sum Finset.univ_nonempty (fun i _ ↦ hA i)).smul
  refine Complex.pos_iff.mpr ⟨?_,(Complex.ofReal_im _).symm⟩
  rw [Complex.ofReal_re]
  exact inv_pos.mpr (by positivity)

def ginibreFlatPositiveFrameWeight (W : ℕ) (A : F) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(W:ℝ)*frameMassAction A (fun _ ↦ ginibreFlatPositiveAverage A)))

theorem measurable_ginibreFlatPositiveFrameWeight (W : ℕ) :
    Measurable (ginibreFlatPositiveFrameWeight (k:=k) (n:=n) W) := by
  let : BorelSpace M := inferInstanceAs (BorelSpace (Fin k → Fin k → ℂ))
  let : BorelSpace F := inferInstanceAs (BorelSpace (Fin (n+1) → Fin k → Fin k → ℂ))
  have hAvg : Continuous (ginibreFlatPositiveAverage (k:=k) (n:=n)) := by
    unfold ginibreFlatPositiveAverage
    have hSum : Continuous (fun A : F ↦ ∑ i, A i) :=
      continuous_finsetSum (Finset.univ : Finset I) fun i _ ↦ continuous_apply i
    exact hSum.const_smul (Complex.ofReal ((n+1:ℝ)⁻¹))
  have hLog (i : I) : Measurable (fun A : F ↦
      Real.log (ginibreFlatPositiveAverage A).det.re-Real.log (A i).det.re) :=
    (Real.measurable_log.comp (Complex.continuous_re.comp hAvg.matrix_det).measurable).sub
      (Real.measurable_log.comp (Complex.continuous_re.comp (continuous_apply i).matrix_det).measurable)
  have h := Finset.measurable_fun_sum (Finset.univ : Finset I) fun i _ ↦ hLog i
  exact (Real.measurable_exp.comp (h.const_mul (-(W:ℝ)))).ennreal_ofReal

theorem ginibreFlatPositiveFrameWeight_congruence (W : ℕ) {T : M} (hT : T.PosDef)
    (A : F) (hA : ∀ i, (A i).PosDef) :
    ginibreFlatPositiveFrameWeight W (fun i ↦ T*A i*Tᴴ) = ginibreFlatPositiveFrameWeight W A := by
  have hAvg : ginibreFlatPositiveAverage (fun i ↦ T*A i*Tᴴ) = T*ginibreFlatPositiveAverage A*Tᴴ := by
    simp only [ginibreFlatPositiveAverage,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  have h := frameMassMarkedAction_congruence hT A (fun _ ↦ ginibreFlatPositiveAverage A) hA
    (fun _ ↦ ginibreFlatPositiveAverage_posDef A hA) 0
  simp only [frameMassMarkedAction,zero_mul,add_zero] at h
  unfold ginibreFlatPositiveFrameWeight
  rw [hAvg,h]

private theorem exp_nat_mul_sum_log_det_posDef (W : ℕ) (A : F)
    (hA : ∀ i, (A i).PosDef) :
    Real.exp ((W:ℝ)*∑ i, Real.log (A i).det.re) = ∏ i, (A i).det.re^W := by
  rw [Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.exp_nat_mul,Real.exp_log (Complex.pos_iff.mp (hA i).det_pos).1]

theorem ginibreFlatPositiveFrameWeight_eq_ratio (W : ℕ) (A : F) (hA : ∀ i, (A i).PosDef) :
    ginibreFlatPositiveFrameWeight W A = ENNReal.ofReal
      ((∏ i, (A i).det.re^W)/(ginibreFlatPositiveAverage A).det.re^(W*(n+1))) := by
  let C (i : I) := ginibreFlatPositiveAverage A
  have hC (i : I) : (C i).PosDef := ginibreFlatPositiveAverage_posDef A hA
  have h : -(W:ℝ)*frameMassAction A C =
      (W:ℝ)*(∑ i, Real.log (A i).det.re) - (W:ℝ)*(∑ i, Real.log (C i).det.re) := by
    unfold frameMassAction
    rw [Finset.sum_sub_distrib]
    ring
  change ENNReal.ofReal (Real.exp (-(W:ℝ)*frameMassAction A C))=_
  rw [h,Real.exp_sub,exp_nat_mul_sum_log_det_posDef W A hA,exp_nat_mul_sum_log_det_posDef W C hC]
  unfold C
  simp [← pow_mul]

theorem det_re_ginibreFlatPositiveAverage (A : F) :
    (ginibreFlatPositiveAverage A).det.re = ((n+1:ℝ)^k)⁻¹*(∑ i, A i).det.re := by
  rw [ginibreFlatPositiveAverage,Matrix.det_smul,Fintype.card_fin,← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,inv_pow]

theorem complexWishartConeWeight_mul_ginibreFlatPositiveFrameWeight
    (W : ℕ) (A : F) (hA : ∀ i, (A i).PosDef) :
    complexWishartConeWeight (W*(n+1)) (∑ i, A i)*ginibreFlatPositiveFrameWeight W A =
      ENNReal.ofReal ((n+1:ℝ)^(k*(W*(n+1)))) * ∏ i, complexWishartConeWeight W (A i) := by
  let S := ∑ i, A i
  let N := W*(n+1)
  let c := (n+1:ℝ)^k
  have hS : S.PosDef := Matrix.posDef_sum Finset.univ_nonempty (fun i _ ↦ hA i)
  have hD : 0 < S.det.re := (Complex.pos_iff.mp hS.det_pos).1
  have hc : 0 < c := by unfold c; positivity
  have hA₁ (i : I) : 0 < (A i).det.re := (Complex.pos_iff.mp (hA i).det_pos).1
  unfold complexWishartConeWeight
  rw [ginibreFlatPositiveFrameWeight_eq_ratio W A hA,det_re_ginibreFlatPositiveAverage A,
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg (pow_nonneg (hA₁ i).le _) (Real.exp_nonneg _)),
    Finset.prod_mul_distrib,← Real.exp_sum]
  have hTr : ∑ i, -(A i).trace.re = -S.trace.re := by
    rw [Finset.sum_neg_distrib,Matrix.trace_sum,Complex.re_sum]
  rw [hTr,← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hD.le _) (Real.exp_nonneg _)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change (S.det.re^N*Real.exp (-S.trace.re))*((∏ i, (A i).det.re^W)/(c⁻¹*S.det.re)^N) =
    (n+1:ℝ)^(k*N)*((∏ i, (A i).det.re^W)*Real.exp (-S.trace.re))
  rw [pow_mul,mul_pow,inv_pow]
  field_simp [hc.ne',hD.ne']
  ring

def ginibreFlatPositiveFramePartition (W : ℕ) : ℝ≥0∞ :=
  ginibreConeSimplexPartition (ginibreFlatPositiveFrameWeight (k:=k) (n:=n) W)

theorem ginibreFlatPositiveFramePartition_eq_wishartRatio (p : ℕ) :
    ginibreFlatPositiveFramePartition (k:=k) (n:=n) (k+p) =
      ENNReal.ofReal ((n+1:ℝ)^(k*((k+p)*(n+1)))) *
        ((complexWishartDensityConstant k p)⁻¹)^(n+1) *
        complexWishartDensityConstant k ((k+p)*(n+1)-k) := by
  let W := k+p
  let N := W*(n+1)
  let α := ENNReal.ofReal ((n+1:ℝ)^(k*N))
  let B := complexWishartDensityConstant k p
  let C := complexWishartDensityConstant k (N-k)
  let Z := ginibreFlatPositiveFramePartition (k:=k) (n:=n) W
  let μ := hermitianConeMeasure k
  let R (x : X) := complexWishartConeWeight W (hermitianMatrixOfCoordinates x)
  have hR : Measurable R := (measurable_complexWishartConeWeight k W).comp
    (continuous_hermitianMatrixOfCoordinates k).measurable
  have hN : k≤N := by
    exact (Nat.le_add_right k p).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
  have hMass :
      (∫⁻ x : X, complexWishartConeWeight N (hermitianMatrixOfCoordinates x) ∂μ)=C⁻¹ := by
    have h := lintegral_complexWishartConeWeight_eq_inv k (N-k)
    rw [Nat.add_sub_of_le hN] at h
    exact h
  have h := lintegral_ginibreConeSimplex_disintegration (n:=n) N
    (measurable_ginibreFlatPositiveFrameWeight (k:=k) (n:=n) W)
    (fun _ hT A hA ↦ ginibreFlatPositiveFrameWeight_congruence W hT A hA)
  have hAE :
      (fun x : I → X ↦ complexWishartConeWeight N (∑ i, hermitianMatrixOfCoordinates (x i))*
          ginibreFlatPositiveFrameWeight W (fun i ↦ hermitianMatrixOfCoordinates (x i))) =ᵐ[Measure.pi
            (fun _ : I ↦ μ)] (fun x ↦ α*∏ i, R (x i)) := by
    filter_upwards [ae_hermitianConeMeasure_pi_posDef (n+1) k] with x hx
    exact complexWishartConeWeight_mul_ginibreFlatPositiveFrameWeight W _ hx
  have hProduct : (∫⁻ x : I → X, ∏ i, R (x i) ∂Measure.pi (fun _ : I ↦ μ)) =
      ∏ _ : I, ∫⁻ x, R x ∂μ := by
    let : MeasureSpace X := { toMeasurableSpace := inferInstance, volume := μ }
    let : SigmaFinite (volume : Measure X) := inferInstanceAs (SigmaFinite (hermitianConeMeasure k))
    exact lintegral_pi_prod (fun _ : I ↦ R) (fun _ ↦ hR)
  rw [lintegral_congr_ae hAE,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hProduct,hMass] at h
  simp_rw [show (∫⁻ x, R x ∂μ)=B⁻¹ from lintegral_complexWishartConeWeight_eq_inv k p,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  change α*B⁻¹^(n+1)=C⁻¹*Z at h
  have hC : C*C⁻¹=1 := ENNReal.mul_inv_cancel (complexWishartDensityConstant_ne_zero _ _)
    (complexWishartDensityConstant_ne_top _ _)
  change Z=α*B⁻¹^(n+1)*C
  have he := congrArg (fun z : ℝ≥0∞ ↦ C*z) h.symm
  change C*(C⁻¹*Z)=C*(α*B⁻¹^(n+1)) at he
  rw [← mul_assoc,hC,one_mul] at he
  exact he.trans (mul_comm _ _)

end NHBandPoisson
