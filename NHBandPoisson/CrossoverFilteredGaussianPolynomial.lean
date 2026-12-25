module

public import NHBandPoisson.CrossoverCyclicGaussianMonomialVariance
public import NHBandPoisson.CrossoverScalarWickFilter

/-! Fixed-degree polynomials of the scalar Gaussian reference
inherit the cyclic variance bound from the innovation monomials. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {d : ℕ}
local notation "μ" => Measure.pi (fun _ : I ↦ gaussianReal 0 1)

def crossoverFilteredMonomialMean (e : Equiv.Perm I) (T : Finset ℕ) (w : ℕ → ℝ)
    (a : Fin d → ℕ) (i : I) : ℝ :=
  ∑ j : Fin d → T, (∏ k, w (j k).val) *
    crossoverInnovationMonomialMean (fun k ↦ (e^((j k).val+a k)) i)

def crossoverCenteredFilteredMonomial (e : Equiv.Perm I) (T : Finset ℕ) (w : ℕ → ℝ)
    (a : Fin d → ℕ) (i : I) (x : I → ℝ) : ℝ :=
  ∑ j : Fin d → T, (∏ k, w (j k).val) *
    crossoverShiftedCenteredInnovationMonomial e (fun k ↦ (j k).val+a k) i x

theorem crossoverCenteredFilteredMonomial_eq_product_sub_mean (e : Equiv.Perm I)
    (T : Finset ℕ) (w : ℕ → ℝ) (a : Fin d → ℕ) (i : I) (x : I → ℝ) :
    crossoverCenteredFilteredMonomial e T w a i x =
      (∏ k, crossoverFilteredInnovation e T w x ((e^(a k)) i))-
        crossoverFilteredMonomialMean e T w a i := by
  have h (k : Fin d) : crossoverFilteredInnovation e T w x ((e^(a k)) i) =
      ∑ j : T, w j.val*x ((e^(j.val+a k)) i) := by
    unfold crossoverFilteredInnovation
    rw [← Finset.sum_coe_sort (s := T) (f := fun j ↦ w j*x ((e^j) ((e^(a k)) i)))]
    simp only [pow_add,Equiv.Perm.mul_apply]
  simp_rw [h]
  rw [Fintype.prod_sum]
  unfold crossoverCenteredFilteredMonomial crossoverFilteredMonomialMean
  simp only [crossoverShiftedCenteredInnovationMonomial,crossoverCenteredInnovationMonomial,
    mul_sub,Finset.sum_sub_distrib,Finset.prod_mul_distrib,crossoverInnovationMonomial_eq_prod]

theorem crossoverFilteredMonomial_eq_sum (e : Equiv.Perm I) (T : Finset ℕ)
    (w : ℕ → ℝ) (a : Fin d → ℕ) (i : I) (x : I → ℝ) :
    (∏ k, crossoverFilteredInnovation e T w x ((e^(a k)) i)) =
        ∑ j : Fin d → T, (∏ k, w (j k).val) *
          crossoverInnovationMonomial (fun k ↦ (e^((j k).val+a k)) i) x := by
  have h₁ := crossoverCenteredFilteredMonomial_eq_product_sub_mean e T w a i x
  unfold crossoverCenteredFilteredMonomial crossoverFilteredMonomialMean at h₁
  simp only [crossoverShiftedCenteredInnovationMonomial,crossoverCenteredInnovationMonomial,
    mul_sub,Finset.sum_sub_distrib] at h₁
  linarith only [h₁]

theorem integrable_crossoverFilteredMonomial (e : Equiv.Perm I) (T : Finset ℕ)
    (w : ℕ → ℝ) (a : Fin d → ℕ) (i : I) :
    Integrable (fun x : I → ℝ ↦ ∏ k, crossoverFilteredInnovation e T w x ((e^(a k)) i)) μ := by
  simp_rw [crossoverFilteredMonomial_eq_sum]
  exact integrable_finsetSum _ fun j _ ↦ (integrable_crossoverInnovationMonomial _).const_mul _

theorem integral_crossoverFilteredMonomial_eq_mean (e : Equiv.Perm I) (T : Finset ℕ)
    (w : ℕ → ℝ) (a : Fin d → ℕ) (i : I) :
    (∫ x : I → ℝ, ∏ k, crossoverFilteredInnovation e T w x ((e^(a k)) i) ∂μ) =
      crossoverFilteredMonomialMean e T w a i := by
  simp_rw [crossoverFilteredMonomial_eq_sum]
  rw [integral_finsetSum _ (fun j _ ↦ (integrable_crossoverInnovationMonomial _).const_mul _)]
  simp only [integral_const_mul,integral_crossoverInnovationMonomial,crossoverFilteredMonomialMean]

theorem integrable_crossoverCenteredFilteredMonomial_mul (e : Equiv.Perm I) (T : Finset ℕ)
    (w : ℕ → ℝ) (a b : Fin d → ℕ) (i j : I) :
    Integrable (fun x : I → ℝ ↦ crossoverCenteredFilteredMonomial e T w a i x*
      crossoverCenteredFilteredMonomial e T w b j x) μ := by
  unfold crossoverCenteredFilteredMonomial
  simp_rw [Finset.sum_mul,Finset.mul_sum,mul_mul_mul_comm (∏ _, _) _ (∏ _, _) _]
  exact integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
    (integrable_crossoverCenteredInnovationMonomial_mul _ _).const_mul _

theorem integrable_sq_crossoverCenteredFilteredPolynomialSum {K : Type*} (B : Finset K)
    (e : Equiv.Perm I) (T : Finset ℕ) (w : ℕ → ℝ)
    (a : K → Fin d → ℕ) (c : K → ℝ) (S : Finset I) :
    Integrable (fun x : I → ℝ ↦
      (∑ k ∈ B, c k*(∑ i ∈ S, crossoverCenteredFilteredMonomial e T w (a k) i x))^2) μ := by
  let f (j : K) (x : I → ℝ) := ∑ i ∈ S, crossoverCenteredFilteredMonomial e T w (a j) i x
  change Integrable (fun x : I → ℝ ↦ (∑ j ∈ B, c j*f j x)^2) μ
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  refine integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ ?_
  have h : Integrable (fun x : I → ℝ ↦ f j x*f k x) μ := by
    unfold f
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun m _ ↦
      integrable_crossoverCenteredFilteredMonomial_mul e T w (a j) (a k) i m
  exact (h.const_mul (c j*c k)).congr (Filter.Eventually.of_forall fun x ↦
    (mul_mul_mul_comm (c j) (f j x) (c k) (f k x)).symm)

theorem integral_sq_crossoverCenteredFilteredPolynomialSum_le {K : Type*}
    (B : Finset K) (e : Equiv.Perm I) (T : Finset ℕ) (w : ℕ → ℝ)
    (a : K → Fin d → ℕ) (c : K → ℝ) (S : Finset I) :
    (∫ x : I → ℝ, (∑ k ∈ B, c k*(∑ i ∈ S, crossoverCenteredFilteredMonomial e T w (a k) i x))^2
      ∂μ) ≤ (S.card:ℝ)*crossoverCyclicMonomialVarianceBound d*
        ((∑ k ∈ B, |c k|)*(∑ j ∈ T, |w j|)^d)^2 := by
  let a' (k : K × (Fin d → T)) (j : Fin d) := (k.2 j).val+a k.1 j
  let c' (k : K × (Fin d → T)) := c k.1 * ∏ j, w (k.2 j).val
  let U : Finset (K × (Fin d → T)) := B ×ˢ Finset.univ
  have hSum (x : I → ℝ) :
      (∑ k ∈ B, c k*(∑ i ∈ S, crossoverCenteredFilteredMonomial e T w (a k) i x)) =
        ∑ k ∈ U, c' k*(∑ i ∈ S, crossoverShiftedCenteredInnovationMonomial e (a' k) i x) := by
    unfold U crossoverCenteredFilteredMonomial
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    simp only [c',a',Finset.mul_sum,mul_assoc]
  have hC : (∑ k ∈ U, |c' k|) = (∑ k ∈ B, |c k|)*(∑ j ∈ T, |w j|)^d := by
    unfold U c'
    simp only [Finset.sum_product,abs_mul,Finset.abs_prod,← Finset.mul_sum]
    have hW : (∑ j : Fin d → T, ∏ k, |w (j k).val|) = (∑ j ∈ T, |w j|)^d := by
      rw [← Fintype.prod_sum (fun (_ : Fin d) (j : T) ↦ |w j.val|),Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        Finset.sum_coe_sort (s := T) (f := fun j ↦ |w j|)]
    rw [hW,Finset.sum_mul]
  simp_rw [hSum]
  have h := integral_sq_crossoverCyclicGaussianMonomialSum_le U e a' c' S
  rwa [hC] at h

end NHBandPoisson
