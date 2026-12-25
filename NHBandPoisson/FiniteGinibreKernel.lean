module

public import NHBandPoisson.GinibreFeatureOrthonormal

/-! The finite-rank Ginibre projection kernel and its integral identities. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ComplexOrder ComplexConjugate

namespace NHBandPoisson

def finiteGinibreKernel (N : ℕ) (z w : ℂ) : ℂ :=
  ∑ i : Fin N, ginibreFeature i.val z * conj (ginibreFeature i.val w)

theorem finiteGinibreKernelMatrix (N k : ℕ) (z : Fin k → ℂ) :
    ginibreFeatureMatrix z N = Matrix.of (fun i j ↦ finiteGinibreKernel N (z i) (z j)) := by
  ext i j
  simp only [ginibreFeatureMatrix,Matrix.sum_apply,vecMulVec_apply,Function.comp_apply,
    Pi.star_apply,Complex.star_def,finiteGinibreKernel,Matrix.of_apply]
  exact Fin.sum_univ_eq_sum_range _ _ |>.symm

theorem integrable_finiteGinibreKernel_diag (N : ℕ) :
    Integrable (fun z ↦ finiteGinibreKernel N z z) :=
  integrable_finsetSum _ (fun j _ ↦ integrable_ginibreFeature_mul_conj j.val j.val)

theorem integral_finiteGinibreKernel_diag (N : ℕ) :
    (∫ z, finiteGinibreKernel N z z) = (N : ℂ) := by
  unfold finiteGinibreKernel
  rw [integral_finsetSum _ (fun j _ ↦ integrable_ginibreFeature_mul_conj j.val j.val)]
  simp [integral_ginibreFeature_mul_conj]

private theorem finiteGinibreKernel_mul_finiteGinibreKernel
    (N : ℕ) (z w u : ℂ) :
    finiteGinibreKernel N z u * finiteGinibreKernel N u w =
      ∑ i : Fin N, ∑ j : Fin N, (ginibreFeature i.val z * conj (ginibreFeature j.val w)) *
        (ginibreFeature j.val u * conj (ginibreFeature i.val u)) := by
  unfold finiteGinibreKernel
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ by ring)

theorem integrable_finiteGinibreKernel_mul (N : ℕ) (z w : ℂ) :
    Integrable (fun u ↦ finiteGinibreKernel N z u * finiteGinibreKernel N u w) := by
  simp_rw [finiteGinibreKernel_mul_finiteGinibreKernel]
  exact integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦
    (integrable_ginibreFeature_mul_conj j.val i.val).const_mul _))

theorem integral_finiteGinibreKernel_mul (N : ℕ) (z w : ℂ) :
    (∫ u, finiteGinibreKernel N z u * finiteGinibreKernel N u w) = finiteGinibreKernel N z w := by
  simp_rw [finiteGinibreKernel_mul_finiteGinibreKernel]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦
    (integrable_ginibreFeature_mul_conj j.val i.val).const_mul _))]
  unfold finiteGinibreKernel
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ ↦ (integrable_ginibreFeature_mul_conj j.val i.val).const_mul _)]
  simp_rw [integral_const_mul,integral_ginibreFeature_mul_conj]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Fin.val_ne_of_ne hji]
  · simp

end NHBandPoisson
