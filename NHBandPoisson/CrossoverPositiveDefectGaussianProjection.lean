module

public import NHBandPoisson.CrossoverPositiveDefectGaussian
public import NHBandPoisson.CrossoverOpenFrameGaussianColumns

/-! Removing specified sites induces a centered Gaussian with the
projected site covariance and the same component independence. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker

namespace NHBandPoisson

variable {J U : Type*} [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U]

def crossoverRetainedSiteMask (D : Finset J) (i : J) : ℝ :=
  if i ∈ D then 0 else 1

def crossoverRetainedSiteCovariance (D : Finset J) (S : Matrix J J ℝ) : Matrix J J ℝ :=
  gaussianDiagonalCovariance (crossoverRetainedSiteMask D) S

theorem crossoverRetainedSiteCovariance_bounds (D : Finset J) {S : Matrix J J ℝ} {v : ℝ}
    (hS : S.PosSemidef) (hSV : (v • 1-S).PosSemidef) (hv : 0 ≤ v) :
    (crossoverRetainedSiteCovariance D S).PosSemidef ∧
      (v • 1-crossoverRetainedSiteCovariance D S).PosSemidef := by
  let m := crossoverRetainedSiteMask D
  refine ⟨gaussianDiagonalCovariance_posSemidef m hS,?_⟩
  let c (i : J) := if i ∈ D then v else 0
  have hc : (Matrix.diagonal c).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i => by
    unfold c
    split <;> positivity
  have hBoth := (gaussianDiagonalCovariance_posSemidef m hSV).add hc
  convert hBoth using 1
  ext i j
  by_cases he : i=j
  · subst j
    by_cases hi : i∈D <;>
      simp [m,c,crossoverRetainedSiteCovariance,crossoverRetainedSiteMask,gaussianDiagonalCovariance,hi]
  · by_cases hi : i∈D <;> by_cases hj : j∈D <;>
      simp [m,c,crossoverRetainedSiteCovariance,crossoverRetainedSiteMask,gaussianDiagonalCovariance,
        hi,hj,he]

def crossoverRetainedSiteProjection (D : Finset J) :
    EuclideanSpace ℝ (J × U) →L[ℝ] EuclideanSpace ℝ (J × U) :=
  gaussianDiagonalMap (fun p => crossoverRetainedSiteMask D p.1)

theorem crossoverRetainedSiteProjection_apply (D : Finset J) (x : EuclideanSpace ℝ (J × U))
    (i : J) (p : U) :
    crossoverRetainedSiteProjection D x (i,p) = if i∈D then 0 else x (i,p) := by
  rw [crossoverRetainedSiteProjection,gaussianDiagonalMap_apply]
  by_cases hi : i∈D <;> simp [crossoverRetainedSiteMask,hi]

theorem measurePreserving_crossoverRetainedSiteProjection (D : Finset J)
    {S : Matrix J J ℝ} (hS : S.PosSemidef) :
    MeasurePreserving (crossoverRetainedSiteProjection (U:=U) D)
      (multivariateGaussian 0 (S ⊗ₖ (1 : Matrix U U ℝ)))
      (multivariateGaussian 0 (crossoverRetainedSiteCovariance D S ⊗ₖ (1 : Matrix U U ℝ))) := by
  let m (p : J × U) := crossoverRetainedSiteMask D p.1
  let T := S ⊗ₖ (1 : Matrix U U ℝ)
  have hT : T.PosSemidef :=
    hS.kronecker (Matrix.PosSemidef.one : (1 : Matrix U U ℝ).PosSemidef)
  have hMap := congrArg (fun p : ProbabilityMeasure (EuclideanSpace ℝ (J × U)) =>
    (p : Measure (EuclideanSpace ℝ (J × U))))
    (map_centeredMultivariateGaussianProbability_diagonal m hT)
  rw [ProbabilityMeasure.toMeasure_map] at hMap
  have hC : gaussianDiagonalCovariance m T =
      crossoverRetainedSiteCovariance D S ⊗ₖ (1 : Matrix U U ℝ) := by
    ext i j
    simp only [gaussianDiagonalCovariance,m,T,Matrix.kroneckerMap_apply,crossoverRetainedSiteCovariance]
    ring
  refine ⟨(crossoverRetainedSiteProjection D).continuous.measurable,?_⟩
  rw [← hC]
  exact hMap

theorem crossoverPositiveDefectCovariance_eq_tensor (k : ℕ) {n : ℕ}
    (q c W : ℝ) (D : Finset (Fin n)) :
    (2*W)⁻¹ • (crossoverPositiveDefectPrecision k q c D)⁻¹ =
      ((2*W)⁻¹ • (crossoverDefectPrecision q c D)⁻¹) ⊗ₖ
        (1 : Matrix (GinibreHermitianComponent (k+1)) (GinibreHermitianComponent (k+1)) ℝ) := by
  rw [crossoverPositiveDefectPrecision,Matrix.inv_kronecker,inv_one,← Matrix.smul_kronecker]

end NHBandPoisson
