module

public import NHBandPoisson.CrossoverScalarMixedLagQuadratic
public import NHBandPoisson.SquareMomentComparison

/-! Uniform mean-square estimates for cyclic products of either
component of the independent scalar Gaussian reference. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace NHBandPoisson

variable {L : ℕ} [NeZero L]
local notation "J" => Fin L
local notation "μ" => Measure.pi (fun _ : J ↦ gaussianReal 0 1)

def crossoverScalarPairLagAverage {n : ℕ} (w : ℕ → ℝ) (W : ℝ) (d : Fin n) (s t : Bool)
    (x : (Fin n → ℝ)×(Fin n → ℝ)) : ℝ :=
  let e := (finRotate n).symm
  let X (b : Bool) := crossoverFilteredInnovation e (Finset.range n) w (if b then x.1 else x.2)
  (∑ i, X s i*X t (i+d))/W

def crossoverScalarPairLagAverageMean {n : ℕ} (w : ℕ → ℝ) (W : ℝ) (d : Fin n) (s t : Bool) : ℝ :=
  if s=t then ((n:ℝ)/W)*crossoverScalarFilterLagCovariance n w d.val else 0

private theorem crossoverScalarLagQuadraticAverage_eq_add (w : ℕ → ℝ) (W : ℝ) (d : J) (x : J → ℝ) :
    let X := crossoverFilteredInnovation (finRotate L).symm (Finset.range L) w x
    crossoverScalarLagQuadraticAverage w W d.val x=(∑ i, X i*X (i+d))/W := by
  intro X
  unfold crossoverScalarLagQuadraticAverage
  apply congrArg (fun x : ℝ ↦ x/W)
  rw [← Equiv.sum_comp (Equiv.addRight d) (fun i : J ↦ X (((finRotate L).symm^d.val) i)*X i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change X (((finRotate L).symm^d.val) (i+d))*X (i+d)=_
  rw [finRotate_symm_pow_apply_sub_cast,show Fin.ofNat L d.val=d from Fin.ext (Nat.mod_eq_of_lt d.isLt),
    add_sub_cancel_right]

private theorem crossoverScalarPairLagAverage_mixed (w : ℕ → ℝ) (W : ℝ) (d : J)
    (x : (J → ℝ)×(J → ℝ)) :
    crossoverScalarPairLagAverage w W d true false x=
      crossoverScalarMixedLagAverage w w W (Equiv.addRight (-d)) x := by
  let X := crossoverFilteredInnovation (finRotate L).symm (Finset.range L) w x.1
  let Y := crossoverFilteredInnovation (finRotate L).symm (Finset.range L) w x.2
  change (∑ i, X i*Y (i+d))/W=(∑ i, X (i+ -d)*Y i)/W
  apply congrArg (fun x : ℝ ↦ x/W)
  rw [← Equiv.sum_comp (Equiv.addRight d) (fun i : J ↦ X (i+ -d)*Y i)]
  simp only [Equiv.coe_addRight,add_assoc,add_neg_cancel,add_zero]

theorem integral_sq_crossoverScalarPairLagAverage_sub_le (w : ℕ → ℝ) (W : ℝ)
    (d : J) (s t : Bool) :
    let f (x) := crossoverScalarPairLagAverage w W d s t x-crossoverScalarPairLagAverageMean w W d s t
    let K := max 1 (crossoverCyclicMonomialVarianceBound 2)
    Integrable (fun x ↦ (f x)^2) (Measure.prod μ μ) ∧
      (∫ x, (f x)^2 ∂(Measure.prod μ μ))≤
        ((L:ℝ)/W^2)*K*(∑ j ∈ Finset.range L, |w j|)^4 := by
  intro f K
  let A := ∑ j ∈ Finset.range L, |w j|
  let M := ((L:ℝ)/W)*crossoverScalarFilterLagCovariance L w d.val
  let Y := crossoverScalarLagQuadraticAverage (L:=L) w W d.val
  obtain ⟨hI,hE⟩ := integral_sq_crossoverScalarLagQuadraticAverage_le (L:=L) w W d.val
  have hES : (∫ x, (Y x-M)^2 ∂μ)≤((L:ℝ)/W^2)*K*A^4 := hE.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity))
  have hEM (e : Equiv.Perm J) :
      (∫ x, (crossoverScalarMixedLagAverage w w W e x)^2 ∂(Measure.prod μ μ))≤((L:ℝ)/W^2)*K*A^4 := by
    refine (integral_sq_crossoverScalarMixedLagAverage_le w w W e).trans ?_
    change ((L:ℝ)/W^2)*A^2*A^2≤_
    rw [show ((L:ℝ)/W^2)*A^2*A^2=((L:ℝ)/W^2)*1*A^4 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (by positivity)
  cases s <;> cases t
  · have h (x : (J → ℝ)×(J → ℝ)) : f x=Y x.2-M := by
      unfold f crossoverScalarPairLagAverageMean Y M
      rw [crossoverScalarLagQuadraticAverage_eq_add]
      rfl
    simp_rw [h]
    refine ⟨hI.comp_snd μ,?_⟩
    rw [integral_fun_snd ( «μ»:=μ) (ν:=μ) (fun x ↦ (Y x-M)^2),probReal_univ,one_smul]
    exact hES
  · have h (x : (J → ℝ)×(J → ℝ)) : f x=crossoverScalarMixedLagAverage w w W (Equiv.addRight d) x := by
      unfold f crossoverScalarPairLagAverageMean
      simp only [Bool.false_eq_true,ite_false,sub_zero,crossoverScalarPairLagAverage,
        crossoverScalarMixedLagAverage,ite_true,Equiv.coe_addRight]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp_rw [h]
    exact ⟨integrable_sq_crossoverScalarMixedLagAverage w w W _,hEM _⟩
  · have h (x : (J → ℝ)×(J → ℝ)) : f x=crossoverScalarMixedLagAverage w w W (Equiv.addRight (-d)) x := by
      unfold f crossoverScalarPairLagAverageMean
      simp only [Bool.true_eq_false,ite_false,sub_zero,crossoverScalarPairLagAverage_mixed]
    simp_rw [h]
    exact ⟨integrable_sq_crossoverScalarMixedLagAverage w w W _,hEM _⟩
  · have h (x : (J → ℝ)×(J → ℝ)) : f x=Y x.1-M := by
      unfold f crossoverScalarPairLagAverageMean Y M
      rw [crossoverScalarLagQuadraticAverage_eq_add]
      rfl
    simp_rw [h]
    refine ⟨hI.comp_fst μ,?_⟩
    rw [integral_fun_fst ( «μ»:=μ) (ν:=μ) (fun x ↦ (Y x-M)^2),probReal_univ,one_smul]
    exact hES

theorem integral_abs_crossoverScalarPairLagAverage_sub_le (w : ℕ → ℝ) (W : ℝ)
    (d : J) (s t : Bool) :
    let f (x) := crossoverScalarPairLagAverage w W d s t x-crossoverScalarPairLagAverageMean w W d s t
    let K := max 1 (crossoverCyclicMonomialVarianceBound 2)
    (∫ x, |f x| ∂(Measure.prod μ μ))≤
      Real.sqrt (((L:ℝ)/W^2)*K*(∑ j ∈ Finset.range L, |w j|)^4) := by
  intro f K
  obtain ⟨hI,hE⟩ := integral_sq_crossoverScalarPairLagAverage_sub_le w W d s t
  have hf : Measurable f := by
    unfold f crossoverScalarPairLagAverage crossoverFilteredInnovation
    cases s <;> cases t <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> fun_prop
  have hLp := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hI
  exact (integral_abs_le_sqrt_integral_sq hLp).trans (Real.sqrt_le_sqrt hE)

end NHBandPoisson
