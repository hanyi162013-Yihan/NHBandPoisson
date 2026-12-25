module

public import NHBandPoisson.CrossoverGaussianIndependentBlocks
public import NHBandPoisson.CrossoverGaussianWickTriples

/-! A fixed block of truncated cubic Wick interactions has an
exact pairing variance and obeys the independent-block CLT. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "μ" => Measure.pi (fun _ : I ↦ gaussianReal 0 1)

theorem measurable_crossoverWickHermite (i : Fin 4) : Measurable (crossoverWickHermite i) := by
  unfold crossoverWickHermite
  split_ifs <;> fun_prop

theorem measurable_crossoverWickTriple (u : Fin 3 → I) : Measurable (crossoverWickTriple u) :=
  Finset.measurable_fun_prod _ fun i _ ↦
    (measurable_crossoverWickHermite _).comp (measurable_pi_apply i)

theorem integral_crossoverWickTriple (u : Fin 3 → I) :
    (∫ x : I → ℝ, crossoverWickTriple u x ∂μ) = 0 := by
  unfold crossoverWickTriple
  rw [integral_fintype_prod_eq_prod]
  have h (j : Fin 4) (hj : j≠0) : (∫ x, crossoverWickHermite j x ∂gaussianReal 0 1)=0 := by
    have h₀ (x : ℝ) : crossoverWickHermite 0 x=1 := by simp [crossoverWickHermite]
    simpa only [h₀,mul_one,ite_eq_right hj] using integral_crossoverWickHermite_mul j 0
  have hu : (crossoverTripleMultiplicity u (u 0)).val ≠ 0 := by
    change (Finset.univ.filter fun k : Fin 3 ↦ u k=u 0).card ≠ 0
    apply (Finset.card_pos.mpr _).ne'
    exact ⟨(0 : Fin 3),Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  refine Finset.prod_eq_zero (Finset.mem_univ (u 0)) ?_
  exact h _ (fun he ↦ hu (congrArg Fin.val he))

def crossoverGaussianWickPairing (u v : Fin 3 → I) : ℝ :=
  if crossoverTripleMultiplicity u = crossoverTripleMultiplicity v then
    ∏ i, ((crossoverTripleMultiplicity u i).val.factorial:ℝ)
  else 0

theorem integral_crossoverGaussianWickPairing (u v : Fin 3 → I) :
    (∫ x : I → ℝ, crossoverWickTriple u x*crossoverWickTriple v x ∂μ) =
      crossoverGaussianWickPairing u v :=
  integral_crossoverWickHermite_prod_mul _ _

def crossoverWickBlockPolynomial {K : Type*} (B : Finset K)
    (u : K → Fin 3 → I) (c : K → ℝ) (x : I → ℝ) : ℝ :=
  ∑ j ∈ B, c j*crossoverWickTriple (u j) x

theorem measurable_crossoverWickBlockPolynomial {K : Type*}
    (B : Finset K) (u : K → Fin 3 → I) (c : K → ℝ) :
    Measurable (crossoverWickBlockPolynomial B u c) :=
  Finset.measurable_fun_sum _ fun j _ ↦ (measurable_crossoverWickTriple _).const_mul _

theorem integrable_crossoverWickTriple (u : Fin 3 → I) :
    Integrable (crossoverWickTriple u) (μ : Measure (I → ℝ)) := by
  unfold crossoverWickTriple
  apply Integrable.fintype_prod
  intro i
  have h := integrable_crossoverWickHermite_mul (crossoverTripleMultiplicity u i) 0
  have h₀ (x : ℝ) : crossoverWickHermite 0 x=1 := by simp [crossoverWickHermite]
  simpa only [h₀,mul_one] using h

theorem integral_crossoverWickBlockPolynomial {K : Type*}
    (B : Finset K) (u : K → Fin 3 → I) (c : K → ℝ) :
    (∫ x : I → ℝ, crossoverWickBlockPolynomial B u c x ∂μ)=0 := by
  unfold crossoverWickBlockPolynomial
  rw [integral_finsetSum _ (fun _ _ ↦ (integrable_crossoverWickTriple _).const_mul _)]
  simp only [integral_const_mul,integral_crossoverWickTriple,mul_zero,Finset.sum_const_zero]

theorem memLp_crossoverWickBlockPolynomial_two {K : Type*}
    (B : Finset K) (u : K → Fin 3 → I) (c : K → ℝ) :
    MemLp (crossoverWickBlockPolynomial B u c) 2 (μ : Measure (I → ℝ)) := by
  have hM := measurable_crossoverWickBlockPolynomial B u c
  apply (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mpr
  unfold crossoverWickBlockPolynomial
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum,mul_mul_mul_comm (c _) _ (c _) _]
  exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    (integrable_crossoverWickTriple_mul (u j) (u k)).const_mul _

theorem variance_crossoverWickBlockPolynomial {K : Type*}
    (B : Finset K) (u : K → Fin 3 → I) (c : K → ℝ) :
    variance (crossoverWickBlockPolynomial B u c) (μ : Measure (I → ℝ)) =
      ∑ j ∈ B, ∑ k ∈ B, c j*c k*crossoverGaussianWickPairing (u j) (u k) := by
  rw [variance_eq_sub (memLp_crossoverWickBlockPolynomial_two B u c),
    integral_crossoverWickBlockPolynomial,zero_pow (by decide : (2:ℕ)≠0),sub_zero]
  unfold crossoverWickBlockPolynomial
  change (∫ x, (∑ j ∈ B, c j*crossoverWickTriple (u j) x)^2 ∂μ) = _
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum,mul_mul_mul_comm (c _) _ (c _) _]
  rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun k _ ↦
    (integrable_crossoverWickTriple_mul (u j) (u k)).const_mul _))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ ↦ (integrable_crossoverWickTriple_mul (u j) (u k)).const_mul _)]
  simp only [integral_const_mul,integral_crossoverGaussianWickPairing]

theorem tendstoInDistribution_crossoverWickBlockSum {K : Type*} {d : ℕ} (hd : 0<d)
    (B : Finset K) (u : K → Fin 3 → Fin d) (c : K → ℝ) :
    TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℝ) ↦ (Real.sqrt n)⁻¹*
      ∑ j ∈ Finset.range n, crossoverWickBlockPolynomial B u c (crossoverGaussianBlock d x j))
        atTop (id : ℝ → ℝ) (fun _ ↦ crossoverInfiniteInnovationLaw)
        (gaussianReal 0 (∑ j ∈ B, ∑ k ∈ B, c j*c k*crossoverGaussianWickPairing (u j) (u k)).toNNReal) := by
  have h := tendstoInDistribution_crossoverGaussianBlockSum hd (crossoverWickBlockPolynomial B u c)
    (measurable_crossoverWickBlockPolynomial B u c) (memLp_crossoverWickBlockPolynomial_two B u c)
    (integral_crossoverWickBlockPolynomial B u c)
  unfold crossoverGaussianBlockLaw at h
  rwa [variance_crossoverWickBlockPolynomial] at h

end NHBandPoisson
