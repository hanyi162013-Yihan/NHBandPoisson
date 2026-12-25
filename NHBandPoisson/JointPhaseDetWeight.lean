module

public import NHBandPoisson.JointPhaseNoiseMoments
public import NHBandPoisson.RankOneDetAffineMean

/-! Fourth determinant moments after integrating the transverse Gaussian
in the aligned path coordinates. -/

@[expose] public section

open Set MeasureTheory
open scoped Matrix NNReal ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

abbrev PathPhaseMatrix (W n : ℕ) := Matrix (PathPhaseSite W n) (PathPhaseSite W n) ℂ

noncomputable def pathPhaseDetWeight (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (w : Fin (n+1) → ℂ) : ℝ :=
  ∫ x, ‖((pathPhaseLiftMatrix W A+(-z) • pathPhaseTransverseMean W u t w)+
    pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)).det‖^4 ∂pathPhaseNoiseLaw W n σ

theorem pathPhaseDetWeight_nonneg (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (w : Fin (n+1) → ℂ) :
    0≤pathPhaseDetWeight W σ u t z A w :=
  integral_nonneg (fun _ ↦ pow_nonneg (norm_nonneg _) _)

noncomputable def pathPhaseOtherVertexMean (W : ℕ) (u t : Fin (n+1) → ℝ) (w : Fin (n+1) → ℂ)
    (j : Fin (n+1)) : PathPhaseMatrix W n :=
  pathPhaseFixedMean W n+
    ∑ k∈Finset.univ.erase j, pathPhaseVertexMean W u t k (w k) (Real.sqrt (1-‖w k‖^2))

noncomputable def pathPhaseVertexTestMean (W : ℕ) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (w : Fin (n+1) → ℂ) (j : Fin (n+1)) (s r : ℝ) :
    PathPhaseMatrix W n :=
  pathPhaseLiftMatrix W A+
    (-z) • (pathPhaseOtherVertexMean W u t w j+pathPhaseVertexMean W u t j ((s:ℂ)*w j) r)

theorem pathPhaseReflect_vertexTestMean (u t : Fin (n+1) → ℝ) (z : ℂ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (w : Fin (n+1) → ℂ) (j : Fin (n+1)) (s r : ℝ) :
    pathPhaseReflect j (pathPhaseVertexTestMean W u t z A w j s r)=
      pathPhaseVertexTestMean W u t z A w j s (-r) := by
  have hO : pathPhaseReflect j (pathPhaseOtherVertexMean W u t w j)=pathPhaseOtherVertexMean W u t w j :=
    pathPhaseReflect_otherVertexMeans u t j w
  simp only [pathPhaseVertexTestMean,pathPhaseReflect_add,pathPhaseReflect_smul,pathPhaseReflect_liftMatrix,
    hO,pathPhaseReflect_vertexMean,ite_true]

theorem pathPhaseVertexTestMean_radial (u t : Fin (n+1) → ℝ) (z : ℂ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (w : Fin (n+1) → ℂ) (j : Fin (n+1)) (s : ℝ) :
    pathPhaseVertexTestMean W u t z A w j s (radialContractionRadius (‖w j‖^2) s)=
      pathPhaseLiftMatrix W A+(-z) • pathPhaseTransverseMean W u t (Function.update w j ((s:ℂ)*w j)) := by
  have hNorm : ‖(s:ℂ)*w j‖^2=‖w j‖^2*s^2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]
  simp only [pathPhaseVertexTestMean,pathPhaseOtherVertexMean,radialContractionRadius,
    pathPhaseTransverseMean_update,hNorm,add_assoc]

theorem integral_det_fourth_pathPhaseVertexTestMean_even (σ : ℝ≥0) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (w : Fin (n+1) → ℂ) (j : Fin (n+1)) (s r : ℝ) :
    (∫ x, ‖(pathPhaseVertexTestMean W u t z A w j s (-r)+
      pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)).det‖^4 ∂pathPhaseNoiseLaw W n σ)=
    ∫ x, ‖(pathPhaseVertexTestMean W u t z A w j s r+
      pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)).det‖^4 ∂pathPhaseNoiseLaw W n σ := by
  let μ := pathPhaseNoiseLaw W n σ
  let F (r : ℝ) (x : PathPhaseNoiseSample W n) :=
    ‖(pathPhaseVertexTestMean W u t z A w j s r+pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)).det‖^4
  have hF : AEStronglyMeasurable (F r) μ :=
    (integrable_det_pow_pathPhaseProjectNoise σ u t (pathPhaseVertexTestMean W u t z A w j s r) 4).aestronglyMeasurable
  have hPoint (x : PathPhaseNoiseSample W n) : F (-r) x=F r (pathPhaseNoiseSampleReflect j x) := by
    simp only [F,pathPhaseNoiseMatrix_sampleReflect,pathPhaseProjectNoise_reflect]
    rw [← norm_det_pathPhaseReflect j (pathPhaseVertexTestMean W u t z A w j s (-r)+
      pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)),
      pathPhaseReflect_add,pathPhaseReflect_vertexTestMean,neg_neg]
  change (∫ x, F (-r) x ∂μ)=∫ x, F r x ∂μ
  have hμ : MeasurePreserving (pathPhaseNoiseSampleReflect (W := W) j) μ μ :=
    measurePreserving_pathPhaseNoiseSampleReflect σ j
  calc
    _=∫ x, F r (pathPhaseNoiseSampleReflect j x) ∂μ := integral_congr_ae (ae_of_all _ hPoint)
    _=_ := by
      rw [← integral_map hμ.measurable.aemeasurable (hμ.map_eq.symm ▸ hF),hμ.map_eq]

end NHBandPoisson
