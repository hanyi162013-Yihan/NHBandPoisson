module

public import NHBandPoisson.GinibreCycleFourierUnitary
public import NHBandPoisson.GaussianRowFrameHaarLaw

/-! The constant Fourier mode is the average of the rotated Gaussian site array. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

def ginibreFlatFourierRotate (l : ℕ) (g : Matrix I (Fin (l+1)) ℂ) : Matrix I (Fin (l+1)) ℂ :=
  g*(ginibreUnitaryCycleFourier l).valᴴ

theorem measurePreserving_ginibreFlatFourierRotate [DecidableEq I] (l : ℕ) (σ : ℝ≥0) :
    MeasurePreserving (ginibreFlatFourierRotate l : Matrix I (Fin (l+1)) ℂ → _)
      (circularGaussianRowArrayLaw I (Fin (l+1)) σ) (circularGaussianRowArrayLaw I (Fin (l+1)) σ) :=
  measurePreserving_circularGaussianRowArray_mul_unitary σ (ginibreUnitaryCycleFourier l)⁻¹

theorem ginibreFlatFourierRotate_average (l : ℕ) (g : Matrix I (Fin (l+1)) ℂ) (p : I) :
    (((l+1:ℕ):ℂ))⁻¹*(∑ i, ginibreFlatFourierRotate l g p i) =
      (((Real.sqrt ((l+1:ℕ):ℝ))⁻¹:ℝ):ℂ)*g p 0 := by
  let U := (ginibreUnitaryCycleFourier l).val
  let c : ℂ := (((Real.sqrt ((l+1:ℕ):ℝ))⁻¹:ℝ):ℂ)
  have hU : Uᴴ*U=1 := Unitary.star_mul_self_of_mem (ginibreUnitaryCycleFourier l).property
  have hCol (i : Fin (l+1)) : U i 0=c := ginibreUnitaryCycleFourier_first_col l i
  have hc : c*c=(((l+1:ℕ):ℂ))⁻¹ := by
    rw [← pow_two]
    unfold c
    rw [← Complex.ofReal_pow,inv_pow,Real.sq_sqrt (by positivity),Complex.ofReal_inv,Complex.ofReal_natCast]
  have hSum (j : Fin (l+1)) : (∑ i, Uᴴ j i)*c=if j=0 then 1 else 0 := by
    have hh := congrFun (congrFun hU j) 0
    change (Uᴴ*U) j 0=(1:Matrix (Fin (l+1)) (Fin (l+1)) ℂ) j 0 at hh
    rw [Matrix.mul_apply,Matrix.one_apply] at hh
    simpa only [hCol,Finset.sum_mul] using hh
  have hw (j : Fin (l+1)) : (((l+1:ℕ):ℂ))⁻¹*(∑ i, Uᴴ j i)=if j=0 then c else 0 := by
    rw [← hc]
    calc
      _ = c*((∑ i, Uᴴ j i)*c) := by ring
      _ = _ := by rw [hSum]; split_ifs <;> simp
  change (((l+1:ℕ):ℂ))⁻¹*(∑ i, (g*Uᴴ) p i)=c*g p 0
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  calc
    _ = (((l+1:ℕ):ℂ))⁻¹*(∑ j, g p j*(∑ i, Uᴴ j i)) := by
      simp only [Finset.mul_sum]
    _ = ∑ j, g p j*((((l+1:ℕ):ℂ))⁻¹*(∑ i, Uᴴ j i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by
      simp_rw [hw,mul_ite,mul_zero]
      simp [mul_comm (g p 0)]

omit [Fintype I] in
theorem ginibreFlatFourierRotate_constantInput (l : ℕ) (g : I → ℂ) (p : I) (i : Fin (l+1)) :
    ginibreFlatFourierRotate l (Matrix.of (fun p j ↦ if j=0 then g p else 0)) p i =
      (((Real.sqrt ((l+1:ℕ):ℝ))⁻¹:ℝ):ℂ)*g p := by
  unfold ginibreFlatFourierRotate
  rw [Matrix.mul_apply,Finset.sum_eq_single 0]
  · simp [Matrix.conjTranspose_apply,ginibreUnitaryCycleFourier_first_col,mul_comm]
  · intro j _ hj
    simp [hj]
  · simp

end NHBandPoisson
