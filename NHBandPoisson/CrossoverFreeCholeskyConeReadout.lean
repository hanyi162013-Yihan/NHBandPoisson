module

public import NHBandPoisson.CrossoverFreeCholeskyState

/-! Decoding a triangular path gives a continuous positive-cone path
with the determinant prescribed by the log diagonal coordinates. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

def crossoverCholeskyConeReadout (k : ℕ) (x : X[k]) : C(unitInterval,M[k]) :=
  let J (t : unitInterval) := crossoverPositiveShearPathWeight k (x,t)
  let hJ : Continuous J := (continuous_crossoverPositiveShearPathWeight k).comp
    (continuous_const.prodMk continuous_id)
  ⟨fun t ↦ J t*(J t)ᴴ,hJ.matrix_mul hJ.matrix_conjTranspose⟩

theorem continuous_crossoverCholeskyConeReadout (k : ℕ) :
    Continuous (crossoverCholeskyConeReadout k) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let J := crossoverPositiveShearPathWeight k
  have hJ : Continuous J := continuous_crossoverPositiveShearPathWeight k
  change Continuous (fun p : X[k]×unitInterval ↦ J p*(J p)ᴴ)
  exact hJ.matrix_mul hJ.matrix_conjTranspose

theorem posDef_crossoverCholeskyConeReadout (k : ℕ) (x : X[k]) (t : unitInterval) :
    (crossoverCholeskyConeReadout k x t).PosDef := by
  let J := crossoverPositiveShearPathWeight k (x,t)
  change (J*Jᴴ).PosDef
  have hJ : IsUnit J.det := isUnit_det_crossoverPositiveShearPathWeight k (x,t)
  apply (Matrix.posSemidef_self_mul_conjTranspose J).posDef_iff_det_ne_zero.mpr
  rw [Matrix.det_mul,Matrix.det_conjTranspose]
  exact mul_ne_zero hJ.ne_zero hJ.star.ne_zero

theorem det_crossoverCholeskyConeReadout (k : ℕ) (x : X[k]) (t : unitInterval) :
    (crossoverCholeskyConeReadout k x t).det=(Real.exp (2*(∑ i,x.1 t i)):ℂ) := by
  let J := crossoverPositiveShearPathWeight k (x,t)
  change (J*Jᴴ).det=_
  have hTri : J.IsLowerTriangular := (crossoverPositiveShearPathWeight_lower_and_diag k (x,t)).1
  have hDiag (i : Fin k) : J i i=(Real.exp (x.1 t i):ℂ) := by
    simp only [J,crossoverPositiveShearPathWeight,lt_irrefl,ite_false,ite_true]
  have hDet : J.det=(Real.exp (∑ i,x.1 t i):ℂ) := by
    rw [Matrix.det_of_isLowerTriangular _ hTri]
    simp only [hDiag,← Complex.ofReal_prod,← Real.exp_sum]
  rw [Matrix.det_mul,Matrix.det_conjTranspose,hDet,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul,← Real.exp_add]
  ring_nf

def crossoverFreeWeylConePathLaw {T : ℝ} (hT : 0<T) (k : ℕ) :
    ProbabilityMeasure C(unitInterval,M[k+1]) :=
  (crossoverFreeWeylCholeskyState hT k).map (crossoverCholeskyConeReadout (k+1))

end NHBandPoisson
