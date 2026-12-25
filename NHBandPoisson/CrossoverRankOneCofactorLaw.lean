module

public import NHBandPoisson.CrossoverRankOneCofactorPinWeight
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The distribution of the Haar flag and omitted row is normalized by
the same intensity as the ordinary rank-one Palm law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
variable (d : (Fin 1 ⊕ Fin m) ≃ Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q
local notation "σ₀" => (6*(((1+k:ℕ):ℝ≥0)))⁻¹

include d q

theorem measurable_crossoverRankOneCenterBorder (a : R→ℂ) :
    Measurable (fun p : U×Y ↦ crossoverRankOneCenterBorder d q p.1 a p.2) := by
  let F (p : U×Y) := crossoverRankOneRegressedMatrix d q 0 p.1 p.2*p.1.val
  have hA := measurable_crossoverRankOneRegressedMatrix_at_pin d q 0
  have hB : Measurable (fun p : U×Y ↦ p.1.val) :=
    continuous_subtype_val.measurable.comp measurable_fst
  have hF : Measurable F := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [F,Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun k _ ↦ hA.eval_matrix.mul hB.eval_matrix
  have hU : Measurable (fun p : U×Y ↦ (F p).updateCol (Sum.inl 0) a) := by
    apply Measurable.of_eval_matrix
    intro i j
    by_cases h : j=Sum.inl 0
    · simp [h]
    · simpa [h] using (hF.eval_matrix (i:=i) (j:=j))
  exact (continuous_id.matrix_det.measurable).comp hU

def crossoverRankOneOmittedRowMass (σ : ℝ≥0) (u : U) (i : R) : ℝ≥0∞ :=
  ENNReal.ofReal (‖u.val i (Sum.inl 0)‖^2 * crossoverRankOneCenterCofactorWeight d q σ u i)

theorem measurable_crossoverRankOneOmittedRowMass (σ : ℝ≥0) :
    Measurable (fun p : U×R ↦ crossoverRankOneOmittedRowMass d q σ p.1 p.2) := by
  let ν := schurFlagRegressionSampleLaw S q σ
  let : SFinite ν := by unfold ν schurFlagRegressionSampleLaw; infer_instance
  apply measurable_from_prod_countable_left
  intro i
  have hMeasure : Measurable (fun u : U ↦ ∫⁻ x : Y,
      ENNReal.ofReal (‖crossoverRankOneCenterBorder d q u (Pi.single i 1) x‖^2) ∂ν) :=
    (((measurable_crossoverRankOneCenterBorder d q (Pi.single i 1)).norm.pow_const
      (2:ℕ)).ennreal_ofReal).lintegral_prod_right'
  have hE (u : U) : crossoverRankOneOmittedRowMass d q σ u i =
      ENNReal.ofReal (‖u.val i (Sum.inl 0)‖^2) *
        ∫⁻ x : Y, ENNReal.ofReal (‖crossoverRankOneCenterBorder d q u (Pi.single i 1) x‖^2) ∂ν := by
    unfold crossoverRankOneOmittedRowMass crossoverRankOneCenterCofactorWeight
    rw [ENNReal.ofReal_mul (sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal
        (integrable_sq_norm_crossoverRankOneCenterBorder d q σ u _) (ae_of_all _ fun _ ↦ sq_nonneg _)]
  simp_rw [hE]
  have hC : Measurable (fun u : U ↦ u.val i (Sum.inl 0)) :=
    continuous_subtype_val.measurable.eval_matrix
  exact ((hC.norm.pow_const (2:ℕ)).ennreal_ofReal).mul hMeasure

theorem sum_crossoverRankOneOmittedRowMass (σ : ℝ≥0) (u : U) :
    ∑ i, crossoverRankOneOmittedRowMass d q σ u i =
      ∫⁻ x : Y, ENNReal.ofReal (‖crossoverRankOnePinnedDet d q 0 0 (u,x)‖^2)
        ∂schurFlagRegressionSampleLaw S q σ := by
  have hInt : Integrable (fun x : Y ↦ ‖crossoverRankOnePinnedDet d q 0 0 (u,x)‖^2)
      (schurFlagRegressionSampleLaw S q σ) := by
    refine (integrable_sq_norm_crossoverRankOneCenterBorder d q σ u
      (u.val.col (Sum.inl 0))).congr (ae_of_all _ ?_)
    exact fun x ↦ congrArg (fun a : ℝ ↦ a^2) (norm_crossoverRankOneCenterBorder_unit d q u x)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ sq_nonneg _),
    integral_sq_crossoverRankOnePinnedDet_center d q σ u,
    ENNReal.ofReal_sum_of_nonneg]
  · rfl
  · exact fun i _ ↦ mul_nonneg (sq_nonneg _) (crossoverRankOneCenterCofactorWeight_nonneg d q σ u i)

def crossoverRankOneCenterCofactorLaw : Measure (U×R) :=
  (crossoverRankOnePinTestIntensity d q 0 0)⁻¹ •
    (ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) •
      ((complexUnitaryHaar R).prod Measure.count).withDensity
        (fun p ↦ crossoverRankOnePinConstraint d q 0 p.1 *
          crossoverRankOneOmittedRowMass d q σ₀ p.1 p.2))

theorem lintegral_crossoverRankOneCenterCofactorLaw {g : U×R→ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p,g p ∂crossoverRankOneCenterCofactorLaw d q) =
      (crossoverRankOnePinTestIntensity d q 0 0)⁻¹ *
      (ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) *
        ∫⁻ u : U,crossoverRankOnePinConstraint d q 0 u *
          ∑ i, crossoverRankOneOmittedRowMass d q σ₀ u i * g (u,i)
        ∂complexUnitaryHaar R) := by
  let f (p : U×R) := crossoverRankOnePinConstraint d q 0 p.1 *
    crossoverRankOneOmittedRowMass d q σ₀ p.1 p.2
  have hf : Measurable f := ((measurable_crossoverRankOnePinConstraint d q 0).comp
    measurable_fst).mul (measurable_crossoverRankOneOmittedRowMass d q σ₀)
  unfold crossoverRankOneCenterCofactorLaw
  rw [lintegral_smul_measure,lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ hf hg,
    lintegral_prod _ (hf.mul hg).aemeasurable]
  congr 2
  apply lintegral_congr
  intro u
  rw [lintegral_count,tsum_fintype,Finset.mul_sum]
  simp only [Pi.mul_apply,f,mul_assoc]

theorem map_fst_crossoverRankOneCenterCofactorLaw :
    (crossoverRankOneCenterCofactorLaw d q).map Prod.fst =
      (crossoverRankOneComplementPalmMeasure d q 0).map Prod.fst := by
  apply Measure.ext_of_lintegral
  intro g hg
  let F (p : U×Y) := ENNReal.ofReal (‖crossoverRankOnePinnedDet d q 0 0 p‖^2)
  have hF : Measurable F := ((measurable_crossoverRankOnePinnedDet d q 0 0).norm.pow_const
    (2:ℕ)).ennreal_ofReal
  rw [lintegral_map hg measurable_fst,lintegral_map hg measurable_fst,
    lintegral_crossoverRankOneCenterCofactorLaw d q
      (g:=fun p : U×R ↦ g p.1) (hg.comp measurable_fst),
    crossoverRankOneComplementPalmMeasure,lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (g:=fun p : U×Y ↦ g p.1) hF
      (hg.comp measurable_fst),
    lintegral_crossoverRankOneHaarPinMeasure_eq d q 0
      (g:=F * (fun p : U×Y ↦ g p.1)) (hF.mul (hg.comp measurable_fst)),smul_eq_mul]
  congr 2
  apply lintegral_congr
  intro u
  change crossoverRankOnePinConstraint d q 0 u *
      (∑ i, crossoverRankOneOmittedRowMass d q σ₀ u i * g u) =
    crossoverRankOnePinConstraint d q 0 u *
      (∫⁻ x : Y,F (u,x) * g u ∂schurFlagRegressionSampleLaw S q σ₀)
  rw [← Finset.sum_mul,sum_crossoverRankOneOmittedRowMass,
    lintegral_mul_const _ (f:=fun x : Y ↦ F (u,x))
      (hF.comp (measurable_const.prodMk measurable_id))]

theorem isProbabilityMeasure_crossoverRankOneCenterCofactorLaw
    (h0 : crossoverRankOnePinTestIntensity d q 0 0 ≠ 0)
    (hTop : crossoverRankOnePinTestIntensity d q 0 0 ≠ ⊤) :
    IsProbabilityMeasure (crossoverRankOneCenterCofactorLaw d q) := by
  let : IsProbabilityMeasure (crossoverRankOneComplementPalmMeasure d q 0) :=
    isProbabilityMeasure_crossoverRankOneComplementPalmMeasure d q h0 hTop
  apply (Measure.isProbabilityMeasure_map_iff (f:=Prod.fst) measurable_fst.aemeasurable).mp
  rw [map_fst_crossoverRankOneCenterCofactorLaw]
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance

end NHBandPoisson
