module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! A summable covariance bounds the linear form left after factoring
out a Gaussian endpoint in a cubic regression. The same bound applies
to products of independent centered shear coordinates. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem memLp_two_crossover_prod_mul {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω→ℝ} {g : Ξ→ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : Ω×Ξ ↦ f p.1*g p.2) 2 (μ.prod ν) := by
  have hM : AEStronglyMeasurable (fun p : Ω×Ξ ↦ f p.1*g p.2) (μ.prod ν) :=
    (hf.comp_fst ν).aestronglyMeasurable.mul (hg.comp_snd μ).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hM).mpr
  simp_rw [mul_pow]
  exact ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).mul_prod
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg)

theorem integral_sq_crossoverRegressionLinear_le {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (X : I→Ω→ℝ) (hX : ∀ j,MemLp (X j) 2 μ)
    {R : ℝ} (u : I→ℝ)
    (hRow : ∀ i,(∑ j,|∫ x,X i x*X j x ∂μ|)≤R) :
    (∫ x,(∑ j,u j*X j x)^2 ∂μ)≤R*∑ j,(u j)^2 := by
  let M (i j : I) := ∫ x,X i x*X j x ∂μ
  have hSymm (i j : I) : M i j=M j i := by simp only [M,mul_comm (X i _)]
  have hInt (i j : I) : Integrable (fun x ↦ (u i*X i x)*(u j*X j x)) μ :=
    ((hX i).const_mul _).integrable_mul ((hX j).const_mul _)
  have hRead (x : Ω) : (∑ j,u j*X j x)^2=∑ i,∑ j,(u i*X i x)*(u j*X j x) := by
    rw [pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [hRead]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hInt i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hInt _ j),mul_mul_mul_comm (u _) (X _ _) (u _) (X _ _),
    integral_const_mul]
  change (∑ i,∑ j,(u i*u j)*M i j)≤_
  have hp (i j : I) : (u i*u j)*M i j≤|M i j| * ((u i)^2+(u j)^2)/2 := by
    have hh : |u i| * |u j|≤((u i)^2+(u j)^2)/2 := by
      nlinarith only [sq_nonneg (|u i| - |u j|),sq_abs (u i),sq_abs (u j)]
    calc
      _ ≤ |(u i*u j)*M i j| := le_abs_self _
      _ = |M i j| * (|u i| * |u j|) := by rw [abs_mul,abs_mul,mul_comm (|u i| * |u j|)]
      _ ≤ |M i j| * (((u i)^2+(u j)^2)/2) := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
      _ = _ := by ring
  have hTrans : (∑ i,∑ j,|M i j| * (u j)^2)=(∑ i,∑ j,|M i j| * (u i)^2) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hSymm j i]
  calc
    _ ≤ ∑ i,∑ j,|M i j| * ((u i)^2+(u j)^2)/2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hp i j
    _ = ∑ i,∑ j,|M i j| * (u i)^2 := by
      simp only [mul_add]
      simp_rw [← Finset.sum_div,Finset.sum_add_distrib,hTrans]
      ring
    _ ≤ ∑ i,R*(u i)^2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hRow i) (sq_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

theorem integral_sq_crossoverRegressionProduct_le
    {Ω Ξ I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype I]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : I→Ω→ℝ) (Y : I→Ξ→ℝ) (hX : ∀ j,MemLp (X j) 2 μ) (hY : ∀ j,MemLp (Y j) 2 ν)
    {R S : ℝ} (hS : 0≤S) (u : I→ℝ)
    (hRow : ∀ i,(∑ j,|∫ x,X i x*X j x ∂μ|)≤R)
    (hBound : ∀ i j,|∫ y,Y i y*Y j y ∂ν|≤S) :
    (∫ p : Ω×Ξ,(∑ j,u j*(X j p.1*Y j p.2))^2 ∂μ.prod ν)≤R*S*∑ j,(u j)^2 := by
  let Z (i : I) (p : Ω×Ξ) := X i p.1*Y i p.2
  have hZ (i : I) : MemLp (Z i) 2 (μ.prod ν) :=
    memLp_two_crossover_prod_mul (hX i) (hY i)
  have hEntry (i j : I) : (∫ p,Z i p*Z j p ∂μ.prod ν)=
      (∫ x,X i x*X j x ∂μ)*(∫ y,Y i y*Y j y ∂ν) := by
    simp_rw [Z,mul_mul_mul_comm (X i _) (Y i _) (X j _) (Y j _)]
    exact integral_prod_mul (μ:=μ) (ν:=ν) (fun x ↦ X i x*X j x) (fun y ↦ Y i y*Y j y)
  apply integral_sq_crossoverRegressionLinear_le (μ.prod ν) Z hZ u
  intro i
  simp only [hEntry,abs_mul]
  calc
    _ ≤ ∑ j,|∫ x,X i x*X j x ∂μ| * S :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hBound i j) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hRow i) hS

end NHBandPoisson
