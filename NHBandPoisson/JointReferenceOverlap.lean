module

public import NHBandPoisson.JointProjectiveMeasure
public import NHBandPoisson.JointConstraintRotatedGraph
public import NHBandPoisson.PolynomialNull

/-! Independent Gaussian line representatives avoid the zero-overlap
set, and their normalizations commute with reindexing. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace NHBandPoisson

variable {n : ℕ}

theorem normalizedGaussianDirection_comp_equiv {I J : Type*} [Fintype I] [Fintype J]
    (v : J → ℂ) (e : I ≃ J) :
    normalizedGaussianDirection (v ∘ e)=normalizedGaussianDirection v ∘ e := by
  unfold normalizedGaussianDirection
  rw [directionLengthSq_comp_equiv]
  rfl

theorem ae_sum_mul_gaussian_ne_zero {I : Type*} [Fintype I] [DecidableEq I]
    (l : I → ℂ) (j : I) (hj : l j≠0) :
    ∀ᵐ r ∂Measure.pi (fun _ : I ↦ circularGaussian (1/2)), (∑ i,l i*r i)≠0 := by
  let ν := circularGaussian (1/2)
  letI : NullSingletonClass ν := by
    unfold ν
    rw [circularGaussian_eq_withDensity (by norm_num : (1/2:ℝ≥0)≠0)]
    infer_instance
  let f : MvPolynomial I ℂ := ∑ i,MvPolynomial.C (l i)*MvPolynomial.X i
  have hEval (r : I → ℂ) : MvPolynomial.eval r f=∑ i,l i*r i := by simp [f]
  have hf : f≠0 := by
    intro h
    have h' := hEval (Pi.single j 1)
    rw [h,map_zero] at h'
    have hSum : (∑ i,l i*(Pi.single j (1:ℂ) : I → ℂ) i)=l j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · simp
    rw [hSum] at h'
    exact hj h'.symm
  filter_upwards [ae_eval_ne_zero_pi ν f hf] with r hr
  rwa [hEval] at hr

theorem ae_jointReferenceGaussianPair_overlap_ne_zero :
    ∀ᵐ p ∂(jointReferenceGaussian n).prod (jointReferenceGaussian n),
      (∑ j,normalizedGaussianDirection p.1 j*normalizedGaussianDirection p.2 j)≠0 := by
  let I := Fin (n+1)
  let μ := jointReferenceGaussian n
  have hM : Measurable (fun p : (I → ℂ) × (I → ℂ) ↦
      ∑ j,normalizedGaussianDirection p.1 j*normalizedGaussianDirection p.2 j) := by
    apply Finset.measurable_sum
    intro j _
    have h : Measurable (fun v : I → ℂ ↦ normalizedGaussianDirection v j) :=
      (measurable_pi_apply j).comp measurable_normalizedGaussianDirection
    exact (h.comp measurable_fst).mul (h.comp measurable_snd)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hM measurable_const).compl).mpr
  filter_upwards [ae_gaussianProjectiveAmbient_coords_ne_zero (I:=I)] with l hl
  filter_upwards [ae_sum_mul_gaussian_ne_zero l (Fin.last n) (hl _),
    ae_gaussianProjectiveAmbient_coords_ne_zero (I:=I)] with r hr hr'
  have hL : l≠0 := fun h ↦ hl (Fin.last n) (congrFun h _)
  have hR : r≠0 := fun h ↦ hr' (Fin.last n) (congrFun h _)
  intro he
  have h := norm_pinnedOverlap_sq_eq_normalized l r hL hR
  rw [he,norm_zero,zero_pow (by decide : 2≠0),mul_zero] at h
  exact hr (norm_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp h))

end NHBandPoisson
