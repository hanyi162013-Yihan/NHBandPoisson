module

public import NHBandPoisson.CrossoverWickBlockCLT

/-! On an innovation block, every cubic Wick polynomial is
orthogonal to every linear observation. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "μ" => Measure.pi (fun _ : I ↦ gaussianReal 0 1)

theorem integrable_and_integral_crossoverWickTriple_mul_coord (u : Fin 3 → I) (i : I) :
    Integrable (fun x : I → ℝ ↦ crossoverWickTriple u x*x i) μ ∧
      (∫ x : I → ℝ, crossoverWickTriple u x*x i ∂μ)=0 := by
  let s (j : I) : Fin 4 := if j=i then 1 else 0
  have hcoord (x : I → ℝ) : (∏ j, crossoverWickHermite (s j) (x j)) = x i := by
    rw [Finset.prod_eq_single i]
    · simp [s,crossoverWickHermite]
    · intro j _ hj
      simp [s,crossoverWickHermite,hj]
    · simp
  have hEq : crossoverTripleMultiplicity u ≠ s := by
    intro h
    have h₁ : (∑ j, (s j).val)=1 := by
      rw [Finset.sum_eq_single i]
      · simp [s]
      · intro j _ hj
        simp [s,hj]
      · simp
    have h₃ := sum_crossoverTripleMultiplicity u
    rw [h,h₁] at h₃
    omega
  simp only [← hcoord,crossoverWickTriple]
  refine ⟨?_,?_⟩
  · simp_rw [← Finset.prod_mul_distrib]
    exact Integrable.fintype_prod (fun j ↦ integrable_crossoverWickHermite_mul _ _)
  · rw [integral_crossoverWickHermite_prod_mul,ite_eq_right hEq]

def crossoverGaussianLinearScore (v : I → ℝ) (x : I → ℝ) : ℝ :=
  ∑ j, v j*x j

theorem measurable_crossoverGaussianLinearScore (v : I → ℝ) :
    Measurable (crossoverGaussianLinearScore v) :=
  Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).const_mul _

theorem memLp_crossoverGaussianLinearScore_two (v : I → ℝ) :
    MemLp (crossoverGaussianLinearScore v) 2 (μ : Measure (I → ℝ)) := by
  have hI : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := by
    apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    exact integrable_pow_crossoverStdGaussian 2
  have h (j : I) : MemLp (fun x : I → ℝ ↦ v j*x j) 2 μ := by
    have hm := hI.comp_measurePreserving (measurePreserving_eval (fun _ : I ↦ gaussianReal 0 1) j)
    exact hm.const_smul (v j)
  exact memLp_finsetSum _ (fun j _ ↦ h j)

theorem integral_crossoverGaussianLinearScore (v : I → ℝ) :
    (∫ x : I → ℝ, crossoverGaussianLinearScore v x ∂μ)=0 := by
  have h (j : I) := measurePreserving_eval (fun _ : I ↦ gaussianReal 0 1) j
  have hI (j : I) : Integrable (fun x : I → ℝ ↦ x j) μ := by
    have hBase : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
      simpa only [pow_one] using integrable_pow_crossoverStdGaussian 1
    exact (h j).integrable_comp_of_integrable hBase
  have h₀ (j : I) : (∫ x : I → ℝ, x j ∂μ)=0 := by
    have he := integral_map (h j).aemeasurable (f := (id : ℝ → ℝ))
      measurable_id.aestronglyMeasurable
    rw [(h j).map_eq] at he
    change (∫ y : ℝ, y ∂gaussianReal 0 1)=(∫ x : I → ℝ, x j ∂μ) at he
    rw [integral_id_gaussianReal] at he
    exact he.symm
  unfold crossoverGaussianLinearScore
  rw [integral_finsetSum _ (fun j _ ↦ (hI j).const_mul _)]
  simp only [integral_const_mul,h₀,mul_zero,Finset.sum_const_zero]

theorem integral_crossoverWickBlockPolynomial_mul_linear {K : Type*}
    (B : Finset K) (u : K → Fin 3 → I) (c : K → ℝ) (v : I → ℝ) :
    (∫ x : I → ℝ, crossoverWickBlockPolynomial B u c x*crossoverGaussianLinearScore v x ∂μ)=0 := by
  unfold crossoverWickBlockPolynomial crossoverGaussianLinearScore
  simp_rw [Finset.sum_mul,Finset.mul_sum,mul_mul_mul_comm (c _) _ (v _) _]
  have hI (k : K) (j : I) :
      Integrable (fun x : I → ℝ ↦ c k*v j*(crossoverWickTriple (u k) x*x j)) μ :=
    (integrable_and_integral_crossoverWickTriple_mul_coord (u k) j).1.const_mul _
  rw [integral_finsetSum _ (fun k _ ↦ integrable_finsetSum _ (fun j _ ↦ hI k j))]
  apply Finset.sum_eq_zero
  intro k _
  rw [integral_finsetSum _ (fun j _ ↦ hI k j)]
  apply Finset.sum_eq_zero
  intro j _
  rw [integral_const_mul,(integrable_and_integral_crossoverWickTriple_mul_coord (u k) j).2,mul_zero]

theorem covariance_crossoverWickBlockPolynomial_linear {K : Type*}
    (B : Finset K) (u : K → Fin 3 → I) (c : K → ℝ) (v : I → ℝ) :
    covariance (crossoverWickBlockPolynomial B u c) (crossoverGaussianLinearScore v) μ=0 := by
  rw [covariance_eq_sub (memLp_crossoverWickBlockPolynomial_two B u c)
    (memLp_crossoverGaussianLinearScore_two v),integral_crossoverWickBlockPolynomial,zero_mul,sub_zero]
  exact integral_crossoverWickBlockPolynomial_mul_linear B u c v

end NHBandPoisson
