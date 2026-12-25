module

public import NHBandPoisson.RevisedCoreCompletionTail

/-! Resampling just the source row in the Gaussian completion controls
the norm seen at that source, uniformly in the interior geometry. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {W : ℕ}
local notation "R" => Site W 2
local notation "M" => BandMatrix W 2
local notation "σ" => ((6*(W:ℝ≥0))⁻¹)

def revisedCoreSource (V : Fin 2 → M) (i : R) (Z : M) :=
  ‖revisedCoreImage (V i.1) i (revisedCoreRestrict V Z)⁻¹‖

theorem measurable_revisedCoreSource (V : Fin 2 → M) (i : R) :
    Measurable (revisedCoreSource V i) := by
  have hm : Measurable (revisedCoreRestrict V) :=
    Measurable.of_eval_matrix _ fun j k ↦
      (continuous_id.matrix_mul (continuous_const (y:=V j.1))).measurable.eval_matrix (i:=j) (j:=k)
  exact ((continuous_revisedCoreImage _ _).measurable.comp
    (measurable_complexMatrixInverse.comp hm)).norm

theorem revisedCoreSource_update (V : Fin 2 → M) (i : R) (Z : M) (z : R → ℂ) :
    let c := V i.1 *ᵥ ((revisedCoreRestrict V Z).adjugate.col i)
    revisedCoreSource V i (Z.updateRow i z) =
      Real.sqrt (∑ j, ‖c j‖^2) * (‖gaussianRowAction c z‖^2)^(-(1/2:ℝ)) := by
  let A := revisedCoreRestrict V Z
  let B := revisedCoreRestrict V (Z.updateRow i z)
  let c := V i.1 *ᵥ A.adjugate.col i
  have he : Bᵀ = Aᵀ.updateCol i (z ᵥ* V i.1) := by
    ext j k
    by_cases hk : k = i
    · subst k
      simp [A,B,revisedCoreRestrict]
    · simp [A,B,revisedCoreRestrict,hk]
  have ha : B.adjugate.col i = A.adjugate.col i := by
    funext j
    have hh := revisedCore_adjugate_update Aᵀ i j (z ᵥ* V i.1)
    rw [← he,← Matrix.adjugate_transpose,← Matrix.adjugate_transpose] at hh
    exact hh
  have hd : B.det = gaussianRowAction c z := by
    rw [← Matrix.det_transpose,he,revisedCore_det_update,← Matrix.adjugate_transpose]
    change (z ᵥ* V i.1) ⬝ᵥ A.adjugate.col i = c ⬝ᵥ z
    rw [← Matrix.dotProduct_mulVec,dotProduct_comm]
  have hi : revisedCoreImage (V i.1) i B⁻¹ =
      B.det⁻¹ • (WithLp.toLp 2 c : EuclideanSpace ℂ R) := by
    change WithLp.toLp 2 (V i.1 *ᵥ (B⁻¹.col i)) = _
    have hv : B⁻¹.col i = B.det⁻¹ • A.adjugate.col i := by
      rw [← ha,Matrix.inv_def,Ring.inverse_eq_inv]
      rfl
    rw [hv,Matrix.mulVec_smul]
    rfl
  change ‖revisedCoreImage (V i.1) i B⁻¹‖ = Real.sqrt (∑ j, ‖c j‖^2) *
    (‖gaussianRowAction c z‖^2)^(-(1/2:ℝ))
  rw [hi,norm_smul,norm_inv,hd,Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg _),mul_comm]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.norm_sq_eq]

theorem revisedCore_source_bound (hW : 0 < W) (c : R → ℂ) :
    (∫⁻ z, ENNReal.ofReal (Real.sqrt (∑ j, ‖c j‖^2) *
      (‖gaussianRowAction c z‖^2)^(-(1/2:ℝ))) ∂Measure.pi (fun _ : R ↦ circularGaussian σ)) ≤
      ENNReal.ofReal (3 * Real.sqrt 3 * Real.sqrt W) := by
  by_cases hc : ∃ j, c j ≠ 0
  · have he := lintegral_gaussianRowAction_inverseSquaredPower_le
      (by positivity : 0 < σ) c hc 0 (by norm_num : (0:ℝ)<1/2) (by norm_num)
    simp only [sub_zero] at he
    simp_rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_of_nonneg_left he zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),show 1+(1-(1:ℝ)/2)⁻¹ = 3 by norm_num,
      Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,Real.sqrt_mul (by positivity),
      _root_.mul_inv_rev,show ((Real.sqrt (2 * (↑σ:ℝ)))⁻¹) = Real.sqrt 3 * Real.sqrt W by
        rw [← Real.sqrt_inv,← Real.sqrt_mul (by norm_num)]
        congr 1
        push_cast
        field_simp
        ring]
    apply ENNReal.ofReal_le_ofReal
    have hn : Real.sqrt (∑ j, ‖c j‖^2) ≠ 0 := by
      obtain ⟨j,hj⟩ := hc
      exact (Real.sqrt_pos_of_pos (Finset.sum_pos' (f:=fun j ↦ ‖c j‖^2) (fun _ _ ↦ sq_nonneg _)
        ⟨j,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hj)⟩)).ne'
    exact le_of_eq (by field_simp)
  · push Not at hc
    simp [hc]

end NHBandPoisson
