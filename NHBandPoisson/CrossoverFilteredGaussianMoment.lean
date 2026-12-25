module

public import NHBandPoisson.CrossoverScalarWickFilter
public import Mathlib.Analysis.Convex.Jensen

/-! Absolute moments of the filter outputs are bounded by the
one-dimensional moments and the absolute sum of the coefficients. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

private theorem abs_sum_pow_le_weighted {A : Type*} (S : Finset A) (w f : A → ℝ)
    {k : ℕ} (hk : 1≤k) :
    |∑ i ∈ S, w i*f i|^k ≤ (∑ i ∈ S, |w i|)^(k-1)*(∑ i ∈ S, |w i| * |f i|^k) := by
  let B := ∑ i ∈ S, |w i|
  have hB₀ : 0≤B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hB : 0<B
  · let w₀ i := |w i|/B
    have hU : (∑ i ∈ S, w₀ i)=1 := by
      unfold w₀
      rw [← Finset.sum_div,show (∑ i ∈ S, |w i|)=B from rfl,div_self hB.ne']
    have hJ := (convexOn_pow (𝕜 := ℝ) k).map_sum_le (t := S) (p := fun i ↦ |f i|)
      (fun i _ ↦ div_nonneg (abs_nonneg _) hB₀) hU (fun i _ ↦ abs_nonneg _)
    simp only [smul_eq_mul,div_mul_eq_mul_div,← Finset.sum_div,div_pow] at hJ
    have hK : B^k=B^(k-1)*B := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hK,← div_div] at hJ
    have hI := (div_le_div_iff_of_pos_right hB).mp hJ
    have hJ' := (div_le_iff₀ (pow_pos hB _)).mp hI
    have hNorm := Finset.abs_sum_le_sum_abs (fun i ↦ w i*f i) S
    simp only [abs_mul] at hNorm
    exact (pow_le_pow_left₀ (abs_nonneg _) hNorm _).trans (hJ'.trans_eq (mul_comm _ _))
  · have hB' : B=0 := hB₀.antisymm' (le_of_not_gt hB)
    have hw (i : A) (hi : i∈S) : w i=0 := by
      have h := Finset.single_le_sum (f := fun i ↦ |w i|) (fun j _ ↦ abs_nonneg _) hi
      change |w i|≤B at h
      rw [hB'] at h
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hw i hi,zero_mul],abs_zero,zero_pow (by omega)]
    positivity

def crossoverStdGaussianAbsMoment (k : ℕ) : ℝ :=
  ∫ x : ℝ, |x|^k ∂gaussianReal 0 1

theorem integrable_crossoverStdGaussianAbsMoment (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x|^k) (gaussianReal 0 1) := by
  simpa only [Real.norm_eq_abs,abs_pow] using (integrable_pow_crossoverStdGaussian k).norm

theorem integral_abs_pow_crossoverFilteredInnovation_le {I : Type*} [Fintype I]
    (e : Equiv.Perm I) (S : Finset ℕ) (w : ℕ → ℝ) (i : I) {k : ℕ} (hk : 1≤k) :
    let f (x : I → ℝ) := |crossoverFilteredInnovation e S w x i|^k
    let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    Integrable f μ ∧ (∫ x, f x ∂μ)≤(∑ j ∈ S, |w j|)^k*crossoverStdGaussianAbsMoment k := by
  intro f μ
  let B := ∑ j ∈ S, |w j|
  let g (x : I → ℝ) := B^(k-1)*(∑ j ∈ S, |w j| * |x ((e^j) i)|^k)
  have hMeas : Measurable (fun x : ℝ ↦ |x|^k) := (continuous_abs.pow k).measurable
  have hU (j : ℕ) : MeasurePreserving (fun x : I → ℝ ↦ x ((e^j) i)) μ (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : I ↦ gaussianReal 0 1) ((e^j) i)
  have hI (j : ℕ) : Integrable (fun x : I → ℝ ↦ |x ((e^j) i)|^k) μ := by
    have h := integrable_crossoverStdGaussianAbsMoment k
    rw [← (hU j).map_eq] at h
    exact h.comp_measurable (hU j).measurable
  have hEach (j : ℕ) :
      (∫ x : I → ℝ, |x ((e^j) i)|^k ∂μ)=crossoverStdGaussianAbsMoment k := by
    have h := integral_map (μ := μ) (hU j).measurable.aemeasurable (f := fun x : ℝ ↦ |x|^k)
      hMeas.aestronglyMeasurable
    rw [(hU j).map_eq] at h
    exact h.symm
  have hg : Integrable g μ := (integrable_finsetSum _ (fun j _ ↦ (hI j).const_mul _)).const_mul _
  have hF : Measurable f := by
    unfold f crossoverFilteredInnovation
    exact hMeas.comp (Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply _).const_mul _)
  have hBound (x : I → ℝ) : f x≤g x := abs_sum_pow_le_weighted S w (fun j ↦ x ((e^j) i)) hk
  have hF' : Integrable f μ := hg.mono' hF.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact hBound x)
  refine ⟨hF', (integral_mono hF' hg hBound).trans_eq ?_⟩
  unfold g
  rw [integral_const_mul,integral_finsetSum _ (fun j _ ↦ (hI j).const_mul _)]
  simp_rw [integral_const_mul,hEach,← Finset.sum_mul]
  change B^(k-1)*(B*crossoverStdGaussianAbsMoment k)=B^k*crossoverStdGaussianAbsMoment k
  rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hk]

end NHBandPoisson
