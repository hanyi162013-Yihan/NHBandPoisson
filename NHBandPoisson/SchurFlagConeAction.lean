module

public import NHBandPoisson.SchurFlagWishartConeProduct
public import NHBandPoisson.HermitianConePairIntegral

/-! The density of the block Wishart field as an invariant cone action and a total Gram weight. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory MeasureTheory.Measure
open scoped ENNReal ComplexOrder BigOperators

namespace NHBandPoisson

variable {L k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k

def schurFlagConeActionWeight (W : ℕ) (A : Fin L → M) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(W:ℝ)*frameMassAction A (frameMassThreePointAverage (finRotate L) A)))

theorem measurable_schurFlagConeActionWeight (W : ℕ) :
    Measurable (schurFlagConeActionWeight (L := L) (k := k) W) := by
  have hDet : Measurable (fun A : M ↦ A.det.re) :=
    (Complex.continuous_re.comp (continuous_id.matrix_det :
      Continuous (fun A : Matrix (Fin k) (Fin k) ℂ ↦ A.det))).measurable
  have hEntry (i : Fin L) (a b : Fin k) : Measurable (fun A : Fin L → M ↦ A i a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (measurable_pi_apply i))
  have hAvg (i : Fin L) :
      Measurable (fun A : Fin L → M ↦ frameMassThreePointAverage (finRotate L) A i) := by
    apply measurable_pi_iff.mpr
    intro a
    apply measurable_pi_iff.mpr
    intro b
    change Measurable (fun A : Fin L → M ↦ (1/3:ℂ) *
      (A ((finRotate L).symm i) a b + A i a b + A (finRotate L i) a b))
    exact (((hEntry ((finRotate L).symm i) a b).add (hEntry i a b)).add
      (hEntry (finRotate L i) a b)).const_mul (1/3:ℂ)
  let g (i : Fin L) (A : Fin L → M) :=
    Real.log (frameMassThreePointAverage (finRotate L) A i).det.re - Real.log (A i).det.re
  have hg (i : Fin L) : Measurable (g i) :=
    (Real.measurable_log.comp (hDet.comp (hAvg i))).sub
      (Real.measurable_log.comp (hDet.comp (measurable_pi_apply i)))
  have hS : Measurable (fun A : Fin L → M ↦ ∑ i, g i A) :=
    Finset.measurable_fun_sum _ (fun i _ ↦ hg i)
  exact (Real.measurable_exp.comp (hS.const_mul (-(W:ℝ)))).ennreal_ofReal

theorem schurFlagConeActionWeight_congruence {T : M} (hT : T.PosDef) (W : ℕ)
    (A : Fin L → M) (hA : ∀ i, (A i).PosDef) :
    schurFlagConeActionWeight W (fun i ↦ T*A i*Tᴴ) = schurFlagConeActionWeight W A := by
  let e := finRotate L
  have hC (i : Fin L) :
      frameMassThreePointAverage e (fun i ↦ T*A i*Tᴴ) i =
        T * frameMassThreePointAverage e A i * Tᴴ := by
    simp only [frameMassThreePointAverage,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
  have hCoeff : T.det.re^2 ≠ 0 := pow_ne_zero _ (Complex.pos_iff.mp hT.det_pos).1.ne'
  have hD (B : M) (hB : B.PosDef) :
      Real.log (T*B*Tᴴ).det.re = Real.log (T.det.re^2) + Real.log B.det.re := by
    rw [det_re_posDef_congruence hT,Real.log_mul hCoeff (Complex.pos_iff.mp hB.det_pos).1.ne']
  unfold schurFlagConeActionWeight frameMassAction
  change ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i,
      (Real.log (frameMassThreePointAverage e (fun i ↦ T*A i*Tᴴ) i).det.re -
        Real.log (T*A i*Tᴴ).det.re))) = _
  simp_rw [hC,hD _ (frameMassThreePointAverage_posDef e A hA _),hD _ (hA _),add_sub_add_left_eq_sub]
  rfl

private theorem real_exp_nat_mul_sum_log_det (W : ℕ) (A : Fin L → M)
    (hA : ∀ i, (A i).PosDef) :
    Real.exp ((W:ℝ)*∑ i, Real.log (A i).det.re) = ∏ i, (A i).det.re^W := by
  rw [Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.exp_nat_mul,Real.exp_log (Complex.pos_iff.mp (hA i).det_pos).1]

theorem schurFlagConeActionWeight_eq_ratio (W : ℕ) (A : Fin L → M)
    (hA : ∀ i, (A i).PosDef) :
    schurFlagConeActionWeight W A =
      ENNReal.ofReal ((∏ i, (A i).det.re^W) /
        ∏ i, (frameMassThreePointAverage (finRotate L) A i).det.re^W) := by
  let e := finRotate L
  let C := frameMassThreePointAverage e A
  have hC : ∀ i, (C i).PosDef := frameMassThreePointAverage_posDef e A hA
  have h : -(W:ℝ)*frameMassAction A C =
      (W:ℝ)*(∑ i, Real.log (A i).det.re) - (W:ℝ)*(∑ i, Real.log (C i).det.re) := by
    unfold frameMassAction
    rw [Finset.sum_sub_distrib]
    ring
  unfold schurFlagConeActionWeight
  change ENNReal.ofReal (Real.exp (-(W:ℝ)*frameMassAction A C)) = _
  rw [h,Real.exp_sub,real_exp_nat_mul_sum_log_det W A hA,real_exp_nat_mul_sum_log_det W C hC]

theorem schurFlagWishartCovarianceReciprocal_mul_coneWeights (W : ℕ) (A : Fin L → M)
    (hA : ∀ i, (A i).PosDef) :
    (∏ i, complexWishartConeWeight W (A i)) * schurFlagWishartCovarianceReciprocal W A =
      complexWishartConeWeight (W*L) (∑ i, A i) * schurFlagConeActionWeight W A := by
  rw [schurFlagConeActionWeight_eq_ratio W A hA]
  unfold complexWishartConeWeight schurFlagWishartCovarianceReciprocal
  have hD (i : Fin L) : 0 < (A i).det.re := (Complex.pos_iff.mp (hA i).det_pos).1
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg (pow_nonneg (hD i).le _) (Real.exp_nonneg _)),
    Finset.prod_mul_distrib,← Real.exp_sum]
  have hTr : ∑ i, -(A i).trace.re = -(∑ i, A i).trace.re := by
    rw [Finset.sum_neg_distrib,Matrix.trace_sum,Complex.re_sum]
  have hs : (∑ i, A i).PosSemidef := Matrix.posSemidef_sum _ (fun i _ ↦ (hA i).posSemidef)
  have hd : 0 ≤ (∑ i, A i).det.re := (Complex.nonneg_iff.mp hs.det_nonneg).1
  have hP : 0 ≤ ∏ i, (A i).det.re^W := Finset.prod_nonneg fun i _ ↦ pow_nonneg (hD i).le _
  rw [hTr,← ENNReal.ofReal_mul (mul_nonneg hP (Real.exp_nonneg _)),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hd _) (Real.exp_nonneg _))]
  congr 1
  ring

theorem lintegral_schurFlagWishartCovarianceReciprocal_eq_coneAction (L k p : ℕ) :
    (∫⁻ A, schurFlagWishartCovarianceReciprocal (k+p) A
        ∂Measure.pi (fun _ : Fin L ↦ complexWishartLaw (k+p) k)) =
      (complexWishartDensityConstant k p)^L *
        ∫⁻ xs : Fin L → HermitianMatrixCoordinates k,
          complexWishartConeWeight ((k+p)*L) (∑ i, hermitianMatrixOfCoordinates (xs i)) *
          schurFlagConeActionWeight (k+p) (fun i ↦ hermitianMatrixOfCoordinates (xs i))
            ∂Measure.pi (fun _ : Fin L ↦ hermitianConeMeasure k) := by
  let C := complexWishartDensityConstant k p
  have hC : C^L ≠ ⊤ := ENNReal.pow_ne_top (complexWishartDensityConstant_ne_top k p)
  rw [lintegral_schurFlagWishartCovarianceReciprocal_eq_weighted_cone L k p,
    ← lintegral_const_mul' _ _ hC]
  apply lintegral_congr_ae
  filter_upwards [ae_hermitianConeMeasure_pi_posDef L k] with xs hx
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_assoc,
    schurFlagWishartCovarianceReciprocal_mul_coneWeights _ _ hx]

end NHBandPoisson
