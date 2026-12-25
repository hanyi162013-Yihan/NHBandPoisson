module

public import NHBandPoisson.GinibreSimplexExponentialLaw
public import NHBandPoisson.GinibreUnitaryReindex

/-! The first coordinates of the squared entries of a Haar unitary column have constant simplex density. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {n : ℕ}
local notation "I" => Fin (n+1)

def ginibreHaarColumnShares (j : I) (u : ComplexUnitary I) : I → ℝ :=
  fun i ↦ ‖u.val i j‖^2

theorem measurable_ginibreHaarColumnShares (j : I) : Measurable (ginibreHaarColumnShares j) := by
  let e : I → ℂ := Pi.single j 1
  have hT : Continuous (fun u : ComplexUnitary I ↦ u.val *ᵥ e) :=
    continuous_subtype_val.matrix_mulVec continuous_const
  have hEq : ginibreHaarColumnShares j = squaredDirectionShares ∘ (fun u : ComplexUnitary I ↦ u.val *ᵥ e) := by
    funext u i
    simp [ginibreHaarColumnShares,squaredDirectionShares,e]
  rw [hEq]
  exact measurable_squaredDirectionShares.comp hT.measurable

theorem map_ginibreHaarColumnShares (j : I) :
    (complexUnitaryHaar I).map (ginibreHaarColumnShares j) =
      sphericalCoordinateShareLaw (n+1) := by
  let e : I → ℂ := Pi.single j 1
  have he : directionLengthSq e=1 := by
    simp only [directionLengthSq,e,Pi.single_apply]
    simp_rw [apply_ite (fun z : ℂ ↦ ‖z‖^2)]
    simp
  let T (u : ComplexUnitary I) := u.val *ᵥ e
  have hT : Measurable T := (continuous_subtype_val.matrix_mulVec continuous_const).measurable
  have hEq : ginibreHaarColumnShares j = squaredDirectionShares ∘ T := by
    funext u i
    simp [ginibreHaarColumnShares,squaredDirectionShares,T,e]
  rw [hEq,← Measure.map_map measurable_squaredDirectionShares hT]
  have hLaw := map_complexUnitaryHaar_mulVec_eq_kernelSphereLaw he
  change (complexUnitaryHaar I).map T=kernelSphereLaw I at hLaw
  rw [hLaw,sphericalCoordinateShareLaw]

theorem sum_ginibreHaarColumnShares (j : I) (u : ComplexUnitary I) :
    ∑ i, ginibreHaarColumnShares j u i=1 := by
  let e : I → ℂ := Pi.single j 1
  have he : (∑ i, ‖e i‖^2)=1 := by
    simp only [e,Pi.single_apply]
    simp_rw [apply_ite (fun z : ℂ ↦ ‖z‖^2)]
    simp
  have h := sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one u.val
    (complexUnitary_conjTranspose_mul u) e
  simpa [ginibreHaarColumnShares,e,he] using h.trans he

theorem map_ginibreHaarColumnShares_openSimplex (j : I) :
    (complexUnitaryHaar I).map (fun u i ↦ ginibreHaarColumnShares j u i.castSucc) =
      (n.factorial:ℝ≥0∞) • (volume : Measure (Fin n → ℝ)).restrict (ginibreOpenSimplex n) := by
  let p (x : I → ℝ) (i : Fin n) := x i.castSucc
  have hp : Measurable p := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
  change (complexUnitaryHaar I).map (p ∘ ginibreHaarColumnShares j)=_
  rw [← Measure.map_map hp (measurable_ginibreHaarColumnShares j),
    map_ginibreHaarColumnShares,map_sphericalCoordinateShareLaw_openSimplex]

end NHBandPoisson
