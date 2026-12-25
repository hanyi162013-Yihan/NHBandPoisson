module

public import NHBandPoisson.CrossoverGaussianHermite

/-! Centered Gaussian innovation monomials have zero covariance
when their sets of sites are disjoint. Their other covariances
are bounded independently of the number of sites. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

def crossoverGaussianMoment (k : ℕ) : ℝ :=
  ∫ x : ℝ, x^k ∂gaussianReal 0 1

@[simp] theorem crossoverGaussianMoment_zero : crossoverGaussianMoment 0 = 1 := by
  simp [crossoverGaussianMoment]

def crossoverGaussianMomentBound (d : ℕ) : ℝ :=
  1+∑ j ∈ Finset.range (d+1), |crossoverGaussianMoment j|

theorem one_le_crossoverGaussianMomentBound (d : ℕ) : 1 ≤ crossoverGaussianMomentBound d :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem abs_crossoverGaussianMoment_le_pow {d k : ℕ} (hk : k ≤ d) :
    |crossoverGaussianMoment k| ≤ (crossoverGaussianMomentBound d)^k := by
  by_cases h : k=0
  · simp [h]
  have h₁ := Finset.single_le_sum (f := fun j ↦ |crossoverGaussianMoment j|)
    (fun i (_ : i ∈ Finset.range (d+1)) ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  exact h₁.trans ((le_add_of_nonneg_left zero_le_one).trans
    ((pow_one (crossoverGaussianMomentBound d)).symm.le.trans
      (pow_le_pow_right₀ (one_le_crossoverGaussianMomentBound d) (Nat.pos_of_ne_zero h))))

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {d : ℕ}
local notation "μ" => Measure.pi (fun _ : I ↦ gaussianReal 0 1)

def crossoverInnovationMultiplicity (u : Fin d → I) (i : I) : ℕ :=
  (Finset.univ.filter fun j ↦ u j=i).card

theorem sum_crossoverInnovationMultiplicity (u : Fin d → I) :
    (∑ i, crossoverInnovationMultiplicity u i)=d := by
  simp only [crossoverInnovationMultiplicity]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

def crossoverInnovationMonomial (u : Fin d → I) (x : I → ℝ) : ℝ :=
  ∏ i, (x i)^(crossoverInnovationMultiplicity u i)

theorem crossoverInnovationMonomial_eq_prod (u : Fin d → I) (x : I → ℝ) :
    crossoverInnovationMonomial u x = ∏ j, x (u j) := by
  unfold crossoverInnovationMonomial
  simp only [crossoverInnovationMultiplicity,← Finset.prod_const]
  exact Finset.prod_fiberwise' Finset.univ u x

def crossoverInnovationMonomialMean (u : Fin d → I) : ℝ :=
  ∏ i, crossoverGaussianMoment (crossoverInnovationMultiplicity u i)

def crossoverCenteredInnovationMonomial (u : Fin d → I) (x : I → ℝ) : ℝ :=
  crossoverInnovationMonomial u x-crossoverInnovationMonomialMean u

theorem integral_crossoverInnovationMonomial (u : Fin d → I) :
    (∫ x : I → ℝ, crossoverInnovationMonomial u x ∂μ) = crossoverInnovationMonomialMean u := by
  unfold crossoverInnovationMonomial crossoverInnovationMonomialMean crossoverGaussianMoment
  exact integral_fintype_prod_eq_prod _

theorem integrable_crossoverInnovationMonomial (u : Fin d → I) :
    Integrable (crossoverInnovationMonomial u) (μ : Measure (I → ℝ)) :=
  Integrable.fintype_prod fun _ ↦ integrable_pow_crossoverStdGaussian _

theorem integrable_crossoverInnovationMonomial_mul (u v : Fin d → I) :
    Integrable (fun x : I → ℝ ↦ crossoverInnovationMonomial u x*crossoverInnovationMonomial v x) μ := by
  simp only [crossoverInnovationMonomial,← Finset.prod_mul_distrib,← pow_add]
  exact Integrable.fintype_prod fun _ ↦ integrable_pow_crossoverStdGaussian _

theorem integral_crossoverInnovationMonomial_mul (u v : Fin d → I) :
    (∫ x : I → ℝ, crossoverInnovationMonomial u x*crossoverInnovationMonomial v x ∂μ) =
      ∏ i, crossoverGaussianMoment
        (crossoverInnovationMultiplicity u i+crossoverInnovationMultiplicity v i) := by
  simp only [crossoverInnovationMonomial,← Finset.prod_mul_distrib,← pow_add,crossoverGaussianMoment]
  exact integral_fintype_prod_eq_prod _

theorem integrable_crossoverCenteredInnovationMonomial_mul (u v : Fin d → I) :
    Integrable (fun x : I → ℝ ↦ crossoverCenteredInnovationMonomial u x*crossoverCenteredInnovationMonomial v x) μ := by
  let f := crossoverInnovationMonomial u
  let g := crossoverInnovationMonomial v
  let a := crossoverInnovationMonomialMean u
  let b := crossoverInnovationMonomialMean v
  have hf := integrable_crossoverInnovationMonomial u
  have hg := integrable_crossoverInnovationMonomial v
  have hfg := integrable_crossoverInnovationMonomial_mul u v
  change Integrable (fun x ↦ (f x-a)*(g x-b)) _
  simp only [sub_mul,mul_sub]
  exact (hfg.sub (hg.const_mul a)).sub ((hf.mul_const b).sub (integrable_const (a*b)))

theorem integral_crossoverCenteredInnovationMonomial_mul (u v : Fin d → I) :
    (∫ x : I → ℝ, crossoverCenteredInnovationMonomial u x*crossoverCenteredInnovationMonomial v x ∂μ) =
      (∏ i, crossoverGaussianMoment (crossoverInnovationMultiplicity u i+crossoverInnovationMultiplicity v i)) -
        crossoverInnovationMonomialMean u*crossoverInnovationMonomialMean v := by
  let f := crossoverInnovationMonomial u
  let g := crossoverInnovationMonomial v
  let a := crossoverInnovationMonomialMean u
  let b := crossoverInnovationMonomialMean v
  have hf := integrable_crossoverInnovationMonomial u
  have hg := integrable_crossoverInnovationMonomial v
  have hfg := integrable_crossoverInnovationMonomial_mul u v
  change (∫ x, (f x-a)*(g x-b) ∂μ) = _
  simp only [sub_mul,mul_sub]
  have h₁ : (∫ x, f x*g x-a*g x ∂μ) = (∫ x, f x*g x ∂μ)-(∫ x, a*g x ∂μ) :=
    integral_sub hfg (hg.const_mul a)
  have h₂ : (∫ x, f x*b-a*b ∂μ) = (∫ x, f x*b ∂μ)-(∫ _ : I → ℝ, a*b ∂μ) :=
    integral_sub (hf.mul_const b) (integrable_const (a*b))
  have h₃ : (∫ x, (f x*g x-a*g x)-(f x*b-a*b) ∂μ) =
      (∫ x, f x*g x-a*g x ∂μ)-(∫ x, f x*b-a*b ∂μ) :=
    integral_sub (hfg.sub (hg.const_mul a)) ((hf.mul_const b).sub (integrable_const (a*b)))
  rw [h₃,h₁,h₂,integral_mul_const,integral_const_mul]
  change ((∫ x : I → ℝ, crossoverInnovationMonomial u x*crossoverInnovationMonomial v x ∂μ) -
    a*(∫ x : I → ℝ, crossoverInnovationMonomial v x ∂μ)) -
    ((∫ x : I → ℝ, crossoverInnovationMonomial u x ∂μ)*b-(∫ _ : I → ℝ, a*b ∂μ)) = _
  rw [integral_crossoverInnovationMonomial_mul,integral_crossoverInnovationMonomial,
    integral_crossoverInnovationMonomial,integral_const]
  simp only [probReal_univ,one_smul,a,b,sub_self,sub_zero]

theorem integral_crossoverCenteredInnovationMonomial_mul_eq_zero (u v : Fin d → I)
    (h : ∀ j k, u j ≠ v k) :
    (∫ x : I → ℝ, crossoverCenteredInnovationMonomial u x*crossoverCenteredInnovationMonomial v x ∂μ) = 0 := by
  have h₀ (i : I) : crossoverInnovationMultiplicity u i=0 ∨ crossoverInnovationMultiplicity v i=0 := by
    by_cases hu : ∃ j, u j=i
    · obtain ⟨j,hj⟩ := hu
      exact Or.inr (Finset.card_filter_eq_zero_iff.mpr fun k _ hk ↦ h j k (hj.trans hk.symm))
    · exact Or.inl (Finset.card_filter_eq_zero_iff.mpr fun j _ hj ↦ hu ⟨j,hj⟩)
  have hM (i : I) :
      crossoverGaussianMoment (crossoverInnovationMultiplicity u i+crossoverInnovationMultiplicity v i) =
        crossoverGaussianMoment (crossoverInnovationMultiplicity u i)*
          crossoverGaussianMoment (crossoverInnovationMultiplicity v i) := by
    cases h₀ i with
    | inl h => rw [h,zero_add,crossoverGaussianMoment_zero,one_mul]
    | inr h => rw [h,add_zero,crossoverGaussianMoment_zero,mul_one]
  rw [integral_crossoverCenteredInnovationMonomial_mul,crossoverInnovationMonomialMean,
    crossoverInnovationMonomialMean,← Finset.prod_mul_distrib]
  simp_rw [hM,sub_self]

private theorem abs_prod_crossoverGaussianMoment_le {D : ℕ} (r : I → ℕ) (hr : (∑ i, r i)≤D) :
    |∏ i, crossoverGaussianMoment (r i)| ≤ (crossoverGaussianMomentBound D)^(∑ i, r i) := by
  rw [Finset.abs_prod,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦
    abs_crossoverGaussianMoment_le_pow ((Finset.single_le_sum
      (fun j (_ : j ∈ Finset.univ) ↦ Nat.zero_le (r j)) (Finset.mem_univ i)).trans hr))

theorem abs_integral_crossoverCenteredInnovationMonomial_mul_le (u v : Fin d → I) :
    |∫ x : I → ℝ, crossoverCenteredInnovationMonomial u x*crossoverCenteredInnovationMonomial v x ∂μ| ≤
      2*(crossoverGaussianMomentBound (2*d))^(2*d) := by
  let C := crossoverGaussianMomentBound (2*d)
  have hC : 0 ≤ C := zero_le_one.trans (one_le_crossoverGaussianMomentBound _)
  have hSum : (∑ i, (crossoverInnovationMultiplicity u i+crossoverInnovationMultiplicity v i))=2*d := by
    rw [Finset.sum_add_distrib,sum_crossoverInnovationMultiplicity,sum_crossoverInnovationMultiplicity,two_mul]
  have hM₀ := abs_prod_crossoverGaussianMoment_le (fun i ↦ crossoverInnovationMultiplicity u i+crossoverInnovationMultiplicity v i)
    hSum.le
  rw [hSum] at hM₀
  have hM (w : Fin d → I) : |crossoverInnovationMonomialMean w| ≤ C^d := by
    unfold crossoverInnovationMonomialMean
    have h := abs_prod_crossoverGaussianMoment_le (D := 2*d) (crossoverInnovationMultiplicity w)
      ((sum_crossoverInnovationMultiplicity w).trans_le (by omega))
    rwa [sum_crossoverInnovationMultiplicity] at h
  rw [integral_crossoverCenteredInnovationMonomial_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add hM₀ (mul_le_mul (hM u) (hM v) (abs_nonneg _) (pow_nonneg hC _))).trans_eq ?_
  change C^(2*d)+C^d*C^d = 2*C^(2*d)
  rw [← pow_add,← two_mul d,← two_mul]

end NHBandPoisson
