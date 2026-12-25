module

public import NHBandPoisson.CrossoverArcNoncentralSchurLikelihood
public import NHBandPoisson.CrossoverArcSpatialBorderSquare

/-! The positive spatial pin and border moments are jointly measurable
in the ordinary pin, the Haar frame, and the output column. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
variable (d : (Fin 1 ⊕ Fin m) ≃ Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q

private theorem measurable_arcUnitaryColumns :
    Measurable (schurFlagUnitaryColumns (k:=1) (m:=m)) :=
  (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable

theorem measurable_crossoverArcSchurSpatialPinDensity_family
    {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ≥0)
    {a : Ω→R→ℂ} {u : Ω→U} (ha : Measurable a) (hu : Measurable u) :
    Measurable (fun p ↦ crossoverArcSchurSpatialPinDensity d q γ (a p) (u p)) := by
  unfold crossoverArcSchurSpatialPinDensity
  refine Finset.measurable_fun_prod _ fun i _ ↦ ?_
  have hQ := (measurable_arcUnitaryColumns (m:=m)).comp hu
  refine measurable_gaussianConstraintRowDensity_family γ
    ((measurable_schurFlagSplitConstraint S q i).comp hQ) ?_
  refine Measurable.of_eval fun j ↦ ?_
  exact (ha.eval (a:=i)).mul (hQ.eval_matrix (i:=i) (j:=j))

theorem measurable_crossoverRankOneSpatialRegressedMatrix_family
    {Ω : Type*} [MeasurableSpace Ω] {a : Ω→R→ℂ} {u : Ω→U} {y : Ω→Y}
    (ha : Measurable a) (hu : Measurable u) (hy : Measurable y) :
    Measurable (fun p ↦ crossoverRankOneSpatialRegressedMatrix d q (a p) (u p) (y p)) := by
  unfold crossoverRankOneSpatialRegressedMatrix
  apply (measurable_schurFlagSplitRowsMatrix S q).comp
  apply Measurable.of_eval
  intro i
  have hQ := (measurable_arcUnitaryColumns (m:=m)).comp hu
  have hC := (measurable_schurFlagSplitConstraint S q i).comp hQ
  have hY := (measurable_pi_apply i).comp hy
  have hCY : Measurable (fun p ↦ schurFlagSplitConstraint S q (schurFlagUnitaryColumns (u p)) i *ᵥ y p i) := by
    apply Measurable.of_eval
    intro j
    simp only [Matrix.mulVec,dotProduct]
    exact Finset.measurable_fun_sum _ (fun t _ ↦ (hC.eval_matrix (i:=j) (j:=t)).mul (hY.eval (a:=t)))
  have hB : Measurable (fun p ↦ a p i • (schurFlagUnitaryColumns (u p)) i) := by
    apply Measurable.of_eval
    intro j
    exact (ha.eval (a:=i)).mul (hQ.eval_matrix (i:=i) (j:=j))
  exact (hY.sub (measurable_gaussianConstraintLift_family hC hCY)).add
    (measurable_gaussianConstraintLift_family hC hB)

theorem measurable_crossoverArcSpatialBorderSquaredMoment_family
    {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ≥0)
    {a z b : Ω→R→ℂ} {u : Ω→U}
    (ha : Measurable a) (hz : Measurable z) (hb : Measurable b) (hu : Measurable u) :
    Measurable (fun p ↦ crossoverArcSpatialBorderSquaredMoment d q γ (a p) (z p) (u p) (b p)) := by
  let X (p : Ω×Y) := crossoverRankOneSpatialRegressedMatrix d q (a p.1) (u p.1) p.2
  let D (p : Ω×Y) := Matrix.diagonal (z p.1)
  let E (p : Ω×Y) := (u p.1).val
  have hX : Measurable X := measurable_crossoverRankOneSpatialRegressedMatrix_family d q
    (ha.comp measurable_fst) (hu.comp measurable_fst) measurable_snd
  have hD : Measurable D := continuous_id.matrix_diagonal.measurable.comp (hz.comp measurable_fst)
  have hE : Measurable E := measurable_subtype_coe.comp (hu.comp measurable_fst)
  have hA : Measurable (fun p ↦ (X p-D p)*E p) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.mul_apply,Matrix.sub_apply]
    exact Finset.measurable_fun_sum _ fun t _ ↦
      ((hX.eval_matrix (i:=i) (j:=t)).sub (hD.eval_matrix (i:=i) (j:=t))).mul
        (hE.eval_matrix (i:=t) (j:=j))
  have hB : Measurable (fun p : Ω×Y ↦ ((X p-D p)*E p).updateCol (Sum.inl 0) (b p.1)) := by
    apply Measurable.of_eval_matrix
    intro i j
    by_cases hj : j = Sum.inl 0
    · subst j
      simp only [Matrix.updateCol_self]
      exact (hb.comp measurable_fst).eval (a:=i)
    · simp only [Matrix.updateCol_ne hj]
      exact hA.eval_matrix
  have hF : Measurable (fun p : Ω×Y ↦ ENNReal.ofReal
      (‖crossoverRankOneSpatialBorder d q (a p.1) (z p.1) (u p.1) (b p.1) p.2‖^2)) :=
    ((continuous_id.matrix_det.measurable.comp hB).norm.pow_const 2).ennreal_ofReal
  simp_rw [← lintegral_crossoverRankOneSpatialBorder_norm_sq]
  let : IsProbabilityMeasure (schurFlagRegressionSampleLaw S q γ) := by
    unfold schurFlagRegressionSampleLaw
    infer_instance
  exact hF.lintegral_prod_right'

end NHBandPoisson
