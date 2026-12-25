module

public import NHBandPoisson.MultivariateGaussianCoordinateLimit

/-! Adjacent site projections preserve a uniform Gaussian covariance bound. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace NHBandPoisson

variable {J K : Type*} [Fintype J] [Fintype K]
local notation "V" => EuclideanSpace ℝ (J × K)
local notation "E" => EuclideanSpace ℝ (Fin 2 × K)

def ginibreAdjacentCoordinateIndex (e : Equiv.Perm J) (i : J) (p : Fin 2 × K) : J × K :=
  (if p.1=0 then i else e.symm i,p.2)

omit [Fintype J] [Fintype K] in
theorem injective_ginibreAdjacentCoordinateIndex (e : Equiv.Perm J) (i : J)
    (hi : e.symm i≠i) : Function.Injective (ginibreAdjacentCoordinateIndex (K:=K) e i) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ h
  have hpq : p=q := congrArg Prod.snd h
  subst q
  have he := congrArg Prod.fst h
  fin_cases a <;> fin_cases b <;> simp [ginibreAdjacentCoordinateIndex,hi,Ne.symm hi] at he ⊢

def ginibreAdjacentCoordinateMap (e : Equiv.Perm J) (i : J) : V →L[ℝ] E :=
  gaussianCoordinateMap (ginibreAdjacentCoordinateIndex e i)

theorem sum_ginibreAdjacentCoordinateIndex (e : Equiv.Perm J) (f : J × K → ℝ) :
    (∑ i, ∑ p : Fin 2 × K, f (ginibreAdjacentCoordinateIndex e i p))=2*∑ z, f z := by
  have h (i : J) : (∑ p : Fin 2 × K, f (ginibreAdjacentCoordinateIndex e i p)) =
      (∑ p : K, f (i,p))+(∑ p : K, f (e.symm i,p)) := by
    rw [Fintype.sum_prod_type,Fin.sum_univ_two]
    simp [ginibreAdjacentCoordinateIndex]
  simp only [h,Finset.sum_add_distrib,
    Equiv.sum_comp e.symm (fun i ↦ ∑ p : K, f (i,p))]
  rw [Fintype.sum_prod_type]
  ring

theorem sum_ginibreAdjacentCoordinateMap_norm_sq (e : Equiv.Perm J) (x : V) :
    (∑ i, ‖ginibreAdjacentCoordinateMap e i x‖^2)=2*‖x‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,ginibreAdjacentCoordinateMap,gaussianCoordinateMap_apply]
  exact sum_ginibreAdjacentCoordinateIndex e (fun p ↦ (x p)^2)

variable [DecidableEq J] [DecidableEq K]

theorem multivariateGaussian_zero_map_ginibreAdjacentCoordinateMap
    {S : Matrix (J × K) (J × K) ℝ} (hS : S.PosSemidef) (e : Equiv.Perm J) (i : J) :
    (multivariateGaussian (0:V) S).map (ginibreAdjacentCoordinateMap e i) =
      multivariateGaussian (0:E)
        (S.submatrix (ginibreAdjacentCoordinateIndex e i) (ginibreAdjacentCoordinateIndex e i)) := by
  rw [ginibreAdjacentCoordinateMap,multivariateGaussian_map_gaussianCoordinateMap _ hS,map_zero]

omit [Fintype J] [Fintype K] in
theorem posSemidef_ginibreAdjacentCovariance_sub {v : ℝ≥0} {S : Matrix (J × K) (J × K) ℝ}
    (hS : ((v:ℝ) • (1:Matrix (J×K) (J×K) ℝ)-S).PosSemidef)
    (e : Equiv.Perm J) (i : J) (hi : e.symm i≠i) :
    ((v:ℝ) • (1:Matrix (Fin 2 × K) (Fin 2 × K) ℝ) -
        S.submatrix (ginibreAdjacentCoordinateIndex e i) (ginibreAdjacentCoordinateIndex e i)).PosSemidef := by
  let p := ginibreAdjacentCoordinateIndex (K:=K) e i
  have h := hS.submatrix p
  rw [Matrix.submatrix_sub,Matrix.submatrix_smul] at h
  change ((v:ℝ) • ((1:Matrix (J×K) (J×K) ℝ).submatrix p p)-S.submatrix p p).PosSemidef at h
  rw [Matrix.submatrix_one p (injective_ginibreAdjacentCoordinateIndex e i hi)] at h
  exact h

end NHBandPoisson
