module

public import NHBandPoisson.NondegenerateGaussianSupport
public import NHBandPoisson.MultivariateGaussianCoordinateLimit

/-! Coordinate boxes are positive continuity events for nonsingular Gaussian laws. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

def gaussianCoordinateBox (l u : I → ℝ) : Set (EuclideanSpace ℝ I) :=
  ⋂ i, (fun x : EuclideanSpace ℝ I ↦ x i) ⁻¹' Ioo (l i) (u i)

theorem isOpen_gaussianCoordinateBox (l u : I → ℝ) : IsOpen (gaussianCoordinateBox l u) :=
  isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

omit [Fintype I] in
theorem gaussianCoordinateBox_nonempty {l u : I → ℝ} (h : ∀ i, l i < u i) :
    (gaussianCoordinateBox l u).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i ↦ (l i + u i) / 2), mem_iInter.mpr fun i ↦ ?_⟩
  change l i < (l i + u i) / 2 ∧ (l i + u i) / 2 < u i
  exact ⟨by linarith [h i], by linarith [h i]⟩

theorem frontier_gaussianCoordinateBox_subset_faces (l u : I → ℝ) :
    frontier (gaussianCoordinateBox l u) ⊆
      ⋃ i, (fun x : EuclideanSpace ℝ I ↦ x i) ⁻¹' ({l i} ∪ {u i}) := by
  let C : Set (EuclideanSpace ℝ I) :=
    ⋂ i, (fun x : EuclideanSpace ℝ I ↦ x i) ⁻¹' Icc (l i) (u i)
  have hC : IsClosed C :=
    isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
  have hSub : gaussianCoordinateBox l u ⊆ C := fun x hx ↦
    mem_iInter.mpr fun i ↦ by
      have h : l i < x i ∧ x i < u i := mem_iInter.mp hx i
      exact ⟨h.1.le, h.2.le⟩
  intro x hx
  have hClosed := mem_iInter.mp (closure_minimal hSub hC hx.1)
  change x ∈ closure (gaussianCoordinateBox l u) \ interior (gaussianCoordinateBox l u) at hx
  rw [(isOpen_gaussianCoordinateBox l u).interior_eq] at hx
  have hN : ∃ i, ¬ (l i < x i ∧ x i < u i) := by
    by_contra! h
    exact hx.2 (mem_iInter.mpr h)
  obtain ⟨i, hi⟩ := hN
  have hCi : l i ≤ x i ∧ x i ≤ u i := hClosed i
  have hFace : x i = l i ∨ x i = u i := by
    by_contra! h
    exact hi ⟨lt_of_le_of_ne hCi.1 h.1.symm, lt_of_le_of_ne hCi.2 h.2⟩
  exact mem_iUnion.mpr ⟨i, by simpa only [mem_preimage, mem_union, mem_singleton_iff] using hFace⟩

variable [DecidableEq I]

theorem isOpenPosMeasure_multivariateGaussian_of_posDef (a : EuclideanSpace ℝ I)
    {A : Matrix I I ℝ} (hA : A.PosDef) : (multivariateGaussian a A).IsOpenPosMeasure := by
  let K : GaussianCovarianceCone I := ⟨A, hA.posSemidef⟩
  let : (multivariateGaussian (0 : EuclideanSpace ℝ I) A).IsOpenPosMeasure :=
    isOpenPosMeasure_multivariateGaussian_zero_of_posDef (K := K) hA
  rw [← multivariateGaussian_zero_map_add_right]
  exact (continuous_id.add continuous_const).isOpenPosMeasure_map
    (fun y ↦ ⟨y - a, sub_add_cancel y a⟩)

theorem multivariateGaussian_coordinateBox_pos (a : EuclideanSpace ℝ I) {A : Matrix I I ℝ}
    (hA : A.PosDef) {l u : I → ℝ} (h : ∀ i, l i < u i) :
    0 < (multivariateGaussian a A).real (gaussianCoordinateBox l u) := by
  let : (multivariateGaussian a A).IsOpenPosMeasure :=
    isOpenPosMeasure_multivariateGaussian_of_posDef a hA
  exact ENNReal.toReal_pos ((isOpen_gaussianCoordinateBox l u).measure_pos _
    (gaussianCoordinateBox_nonempty h)).ne' (measure_ne_top _ _)

theorem multivariateGaussian_coordinateBox_null_frontier (a : EuclideanSpace ℝ I)
    {A : Matrix I I ℝ} (hA : A.PosDef) (l u : I → ℝ) :
    multivariateGaussian a A (frontier (gaussianCoordinateBox l u)) = 0 := by
  apply measure_mono_null (frontier_gaussianCoordinateBox_subset_faces l u)
  apply measure_iUnion_null
  intro i
  have h := measurePreserving_eval_multivariateGaussian (μ := a) hA.posSemidef (i := i)
  rw [h.measure_preimage (((measurableSet_singleton (l i)).union (measurableSet_singleton (u i))).nullMeasurableSet)]
  have hV : (A i i).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hA.diag_pos).ne'
  exact gaussianReal_absolutelyContinuous _ hV
    (measure_union_null (measure_singleton _) (measure_singleton _))

end NHBandPoisson
