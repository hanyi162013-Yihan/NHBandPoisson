module

public import NHBandPoisson.GaussianProductCovariance
public import NHBandPoisson.MultivariateGaussianDiagonalMap

/-! Reading a site covariance tensored with the component identity
as independent scalar site columns, with optional uniform scaling. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker

namespace NHBandPoisson

variable {J U : Type*} [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U]

def crossoverGaussianSiteColumns (x : EuclideanSpace ℝ (J × U)) (p : U) :
    EuclideanSpace ℝ J :=
  WithLp.toLp 2 (fun i => x (i,p))

def crossoverGaussianSiteFromColumns (a : ℝ) (x : U → EuclideanSpace ℝ J) :
    EuclideanSpace ℝ (J × U) :=
  WithLp.toLp 2 (fun p => a*x p.2 p.1)

theorem measurePreserving_crossoverGaussianSiteColumns {S : Matrix J J ℝ}
    (hS : S.PosSemidef) :
    MeasurePreserving (crossoverGaussianSiteColumns (J:=J) (U:=U))
      (multivariateGaussian 0 (S ⊗ₖ (1 : Matrix U U ℝ)))
      (Measure.pi fun _ : U => multivariateGaussian 0 S) := by
  let e (p : U × J) := p.swap
  have h := measurePreserving_euclideanCoordinateReadout_multivariateGaussian e
    (0 : EuclideanSpace ℝ (J × U)) (hS.kronecker (Matrix.PosSemidef.one : (1 : Matrix U U ℝ).PosSemidef))
  have hEq : (S ⊗ₖ (1 : Matrix U U ℝ)).submatrix e e =
      (rankBlockCovariance (fun _ : U => (⟨S,hS⟩ : GaussianCovarianceCone J))).val := by
    ext p q
    simp [e,rankBlockCovariance,rankBlockCovarianceMatrix,Matrix.one_apply,Matrix.kroneckerMap_apply]
  rw [map_zero,hEq] at h
  exact (measurePreserving_splitGaussianRanks (fun _ : U => ⟨S,hS⟩)).comp h

omit [DecidableEq J] [DecidableEq U] in
theorem measurable_crossoverGaussianSiteFromColumns (a : ℝ) :
    Measurable (crossoverGaussianSiteFromColumns (J:=J) (U:=U) a) := by
  apply (PiLp.continuous_toLp 2 (fun _ : J × U => ℝ)).measurable.comp
  exact measurable_pi_iff.mpr fun p =>
    ((PiLp.continuous_apply 2 (fun _ : J => ℝ) p.1).measurable.comp
      (measurable_pi_apply p.2)).const_mul a

theorem measurePreserving_crossoverGaussianSiteFromColumns (a : ℝ) {S : Matrix J J ℝ}
    (hS : S.PosSemidef) :
    MeasurePreserving (crossoverGaussianSiteFromColumns (J:=J) (U:=U) a)
      (Measure.pi fun _ : U => multivariateGaussian 0 S)
      (multivariateGaussian 0 (a^2 • (S ⊗ₖ (1 : Matrix U U ℝ)))) := by
  let F : Measure (EuclideanSpace ℝ (J × U)) :=
    multivariateGaussian 0 (S ⊗ₖ (1 : Matrix U U ℝ))
  let E := crossoverGaussianSiteColumns (J:=J) (U:=U)
  let M := crossoverGaussianSiteFromColumns (J:=J) (U:=U) a
  let G := gaussianDiagonalMap (fun _ : J × U => a)
  have hE := measurePreserving_crossoverGaussianSiteColumns (U:=U) hS
  have hM := measurable_crossoverGaussianSiteFromColumns (J:=J) (U:=U) a
  have hComp : M ∘ E = G := by
    funext x
    ext i
    exact (gaussianDiagonalMap_apply (fun _ : J × U => a) x i).symm
  have hG := congrArg (fun p : ProbabilityMeasure (EuclideanSpace ℝ (J × U)) =>
    (p : Measure (EuclideanSpace ℝ (J × U))))
    (map_centeredMultivariateGaussianProbability_diagonal (fun _ : J × U => a)
      (hS.kronecker (Matrix.PosSemidef.one : (1 : Matrix U U ℝ).PosSemidef)))
  rw [ProbabilityMeasure.toMeasure_map] at hG
  change F.map G = _ at hG
  refine ⟨hM,?_⟩
  rw [← hE.map_eq,Measure.map_map hM hE.measurable,hComp,hG]
  apply congrArg (multivariateGaussian (0 : EuclideanSpace ℝ (J × U)))
  ext i j
  change a*(S ⊗ₖ (1 : Matrix U U ℝ)) i j*a =
    a^2*(S ⊗ₖ (1 : Matrix U U ℝ)) i j
  ring

theorem crossoverGaussianSiteTensor_scaled_bounds {S : Matrix J J ℝ} {v a : ℝ}
    (hS : S.PosSemidef) (hV : (v • 1-S).PosSemidef) (hv : 0 ≤ v) (ha : a^2 ≤ 1) :
    let T := a^2 • (S ⊗ₖ (1 : Matrix U U ℝ))
    T.PosSemidef ∧ (v • 1-T).PosSemidef := by
  intro T
  refine ⟨(hS.kronecker (Matrix.PosSemidef.one : (1 : Matrix U U ℝ).PosSemidef)).smul (sq_nonneg a),?_⟩
  have hK := hV.kronecker (Matrix.PosSemidef.one : (1 : Matrix U U ℝ).PosSemidef)
  have he : (v • 1-S) ⊗ₖ (1 : Matrix U U ℝ) = v • 1-S ⊗ₖ (1 : Matrix U U ℝ) := by
    rw [← Matrix.one_kronecker_one,← Matrix.smul_kronecker]
    ext i j
    simp only [Matrix.sub_apply,Matrix.kroneckerMap_apply,sub_mul]
  rw [he] at hK
  have hh := (hK.smul (sq_nonneg a)).add
    ((Matrix.PosSemidef.one : (1 : Matrix (J × U) (J × U) ℝ).PosSemidef).smul
      (mul_nonneg (sub_nonneg.mpr ha) hv))
  convert hh using 1
  dsimp only [T]
  rw [smul_sub,smul_smul,sub_add_eq_add_sub,← add_smul]
  congr 2
  ring

end NHBandPoisson
