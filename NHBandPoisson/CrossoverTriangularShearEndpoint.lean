module

public import NHBandPoisson.CrossoverMatrixMeshEndpoint
public import NHBandPoisson.GinibreFrameClosingRowWeights

/-! Frozen triangular shear weights give a nondegenerate terminal
Gaussian for a positive-time uniform mesh. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

theorem gaussianComplexMatrixRealification_add {I J : Type*} (A B : Matrix I J ℂ) :
    gaussianComplexMatrixRealification (A+B)=
      gaussianComplexMatrixRealification A+gaussianComplexMatrixRealification B := by
  ext p q
  simp only [gaussianComplexMatrixRealification,Matrix.add_apply,Complex.add_re,Complex.add_im]
  split_ifs <;> ring

theorem gaussianComplexMatrixRealification_sum {I J S : Type*} (s : Finset S) (f : S→Matrix I J ℂ) :
    gaussianComplexMatrixRealification (∑ j∈s,f j)=∑ j∈s,gaussianComplexMatrixRealification (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussianComplexMatrixRealification_zero]
  | insert j s hj ih => simp only [Finset.sum_insert hj,gaussianComplexMatrixRealification_add,ih]

theorem isUnit_det_gaussianComplexMatrixRealification {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : IsUnit A.det) : IsUnit (gaussianComplexMatrixRealification A).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  refine isUnit_iff_exists_inv.mpr ⟨gaussianComplexMatrixRealification A⁻¹,?_⟩
  rw [← gaussianComplexMatrixRealification_mul,Matrix.mul_nonsing_inv A hA,
    gaussianComplexMatrixRealification_one]

set_option maxHeartbeats 6900000 in
theorem crossoverBrownianUniformTriangularShear_endpoint_posDef
    {k m : ℕ} {t : ℝ} (ht : 0<t)
    (B : Fin (m+1)→Matrix (Fin k) (Fin k) ℂ)
    (d : Fin (m+1)→Fin k→ℝ)
    (hB : ∀ j,(B j).IsLowerTriangular)
    (hDiag : ∀ j a,B j a a=(d j a:ℂ))
    (hPos : ∀ j a,0<d j a) :
    let a (i : Fin (m+1)) := crossoverGridEndpoint m i.castSucc
    let b (i : Fin (m+1)) := crossoverGridEndpoint m i.succ
    let w (i : Fin (m+1)) := gaussianComplexMatrixRealification (B i)ᴴ
    let Q := (ProbabilityMeasure.pi (fun _ : Fin k×Fin 2 ↦ crossoverBrownianFreeDriverLaw t)).map
      (crossoverMatrixMeshPath a b w)
    ((crossoverMatrixRowEndpointCrossMoment Q) 1).PosDef := by
  intro a b w Q
  apply crossoverBrownianMatrixMesh_endpoint_posDef ht
  let L := (m+1:ℝ)
  have hL : 0<L := by unfold L; positivity
  have hMesh (i : Fin (m+1)) : (b i:ℝ)-(a i:ℝ)=L⁻¹ := by
    change (i.succ.val:ℝ)/L-(i.val:ℝ)/L=L⁻¹
    rw [Fin.val_succ,Nat.cast_succ,← sub_div,add_sub_cancel_left,one_div]
  let S := ∑ i,B i
  have hS : IsUnit S.det := isUnit_det_ginibreFrameRowWeight_sum B d hB hDiag hPos
  have hStar : IsUnit (Sᴴ).det := by
    rw [Matrix.det_conjTranspose]
    exact hS.star
  have hReal := isUnit_det_gaussianComplexMatrixRealification Sᴴ hStar
  have hEq : (∑ i,((b i:ℝ)-(a i:ℝ)) • w i)=L⁻¹ • gaussianComplexMatrixRealification Sᴴ := by
    simp only [hMesh,← Finset.smul_sum]
    unfold S w
    rw [Matrix.conjTranspose_sum,gaussianComplexMatrixRealification_sum]
  rw [hEq,Matrix.det_smul]
  exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero hL.ne')).pow _).mul hReal

end NHBandPoisson
