module

public import NHBandPoisson.RevisedCoreSignTail
public import NHBandPoisson.RevisedCoreMatrixMean

/-! Convert entry probabilities into a lower bound for the probability
that an observed column carries a fixed fraction of the squared mass
of the observation matrix. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem revisedCore_weighted_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (v : J → Ω → ℝ)
    (hv : ∀ j, Measurable (v j)) (hn : ∀ j x, 0 ≤ v j x) :
    (∑ j, w j * μ.real {x | 1/4 ≤ v j x}) ≤
      (∑ j, w j) * μ.real {x | (∑ j, w j)/256 ≤ ∑ j, v j x*w j} + (∑ j, w j)/64 := by
  let D := ∑ j, w j
  let S (j) := {x | 1/4 ≤ v j x}
  let U := {x | D/256 ≤ ∑ j, v j x*w j}
  have hs (j) : MeasurableSet (S j) := measurableSet_le measurable_const (hv j)
  have hu : MeasurableSet U := measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ fun j _ ↦ (hv j).mul_const _)
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ hw j
  let F (j) (x) := w j * (S j).indicator (1 : Ω → ℝ) x
  have hi (j) : Integrable (F j) μ := ((integrable_const _).indicator (hs j)).const_mul _
  have he (j) : ∫ x, F j x ∂μ = w j * μ.real (S j) := by
    unfold F
    rw [integral_const_mul,integral_indicator_one (hs j)]
  have hp (x : Ω) : ∑ j, F j x ≤ D * U.indicator (1 : Ω → ℝ) x + D/64 := by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx,Pi.one_apply,mul_one]
      refine le_trans (b:=D) (Finset.sum_le_sum ?_) (le_add_of_nonneg_right (by positivity))
      intro j _
      by_cases hj : x ∈ S j <;> simp [F,hj,hw]
    · rw [indicator_of_notMem hx,mul_zero,zero_add]
      have he' (j) : F j x ≤ 4 * (v j x * w j) := by
        by_cases hj : x ∈ S j
        · simp only [F,indicator_of_mem hj,Pi.one_apply,mul_one]
          have hl : 1/4 ≤ v j x := hj
          linarith [mul_le_mul_of_nonneg_right hl (hw j)]
        · simp only [F,indicator_of_notMem hj,mul_zero]
          exact mul_nonneg (by norm_num) (mul_nonneg (hn j x) (hw j))
      refine (Finset.sum_le_sum fun j _ ↦ he' j).trans ?_
      rw [← Finset.mul_sum]
      have hl : ∑ j, v j x*w j < D/256 := lt_of_not_ge hx
      linarith
  have hh := integral_mono (integrable_finsetSum _ (fun j _ ↦ hi j))
    ((((integrable_const _).indicator hu).const_mul D).add (integrable_const _)) hp
  rw [integral_finsetSum _ (fun j _ ↦ hi j),integral_add'
    (((show Integrable (1 : Ω → ℝ) μ from integrable_const _).indicator hu).const_mul D) (integrable_const (D/64)),
    integral_const_mul,integral_indicator_one hu,integral_const,probReal_univ,one_smul] at hh
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ (he j).symm)) hh

theorem revisedCoreImage_tail (μ : Measure (Matrix J J ℂ)) [IsProbabilityMeasure μ]
    (h : RevisedCoreRowSigns μ) (P : Matrix I J ℂ) (hP : 0 < matrixSquareMass P) (i : J) :
    (∑ j, (∑ k, ‖P k j‖^2) * μ.real {Y | 1/4 ≤ ‖Y j i‖^2}) ≤
      matrixSquareMass P * (12 * μ.real {Y |
        matrixSquareMass P/512 ≤ ‖revisedCoreImage P i Y‖^2}) + matrixSquareMass P/64 := by
  let w (j) := ∑ k, ‖P k j‖^2
  let v (j) (Y : Matrix J J ℂ) := ‖Y j i‖^2
  have hm (j) : Measurable (v j) := (measurable_id.eval_matrix (i:=j) (j:=i)).norm.pow_const 2
  refine (revisedCore_weighted_tail μ w (fun j ↦ by unfold w; positivity)
    v hm (fun _ _ ↦ sq_nonneg _)).trans (add_le_add ?_ le_rfl)
  apply mul_le_mul_of_nonneg_left _ hP.le
  let X (j) (Y : Matrix J J ℂ) := Y j i • (WithLp.toLp 2 (P.col j) : EuclideanSpace ℂ I)
  let S := {Y | matrixSquareMass P/512 ≤ ‖revisedCoreImage P i Y‖^2}
  have hs : MeasurableSet S := measurableSet_le measurable_const
    ((continuous_revisedCoreImage P i).measurable.norm.pow_const 2)
  let D (σ : J → Bool) := (fun Y ↦ diagonal (revisedCoreSign σ) * Y) ⁻¹' S
  refine revisedCore_sign_tail μ X (by positivity : 0 < matrixSquareMass P/256) _ D
    (measurableSet_le measurable_const (Finset.measurable_fun_sum _ fun j _ ↦ (hm j).mul_const _))
    (fun σ ↦ (h σ).measurable hs) ?_ ?_ ?_
  · intro Y hy
    have he (j) : ‖X j Y‖^2 = v j Y * w j := by
      rw [show X j Y = _ from rfl,norm_smul,mul_pow,EuclideanSpace.norm_sq_eq]
      rfl
    simp_rw [he]
    exact hy
  · intro Y σ hy
    change matrixSquareMass P/512 ≤ ‖revisedCoreImage P i (diagonal (revisedCoreSign σ) * Y)‖^2
    rw [revisedCoreImage_sign,show matrixSquareMass P/512 = matrixSquareMass P/256/2 by ring]
    exact hy
  · intro σ
    exact le_of_eq (congrArg ENNReal.toReal ((h σ).measure_preimage hs.nullMeasurableSet))

end NHBandPoisson
