module

public import NHBandPoisson.CrossoverSourcePositiveDefectQuartic
public import NHBandPoisson.CrossoverPositiveRetainedLikelihood
public import NHBandPoisson.SquareMomentComparison

/-! Retained cubic likelihoods admit the additional clipped quartic
source loss under every defect-sector Gaussian. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "V[" k "," n "]" => EuclideanSpace ℝ (Fin n × K[k])

set_option maxHeartbeats 7200000 in
theorem exists_integral_exp_crossoverSourcePositiveDefectCubicQuartic_le (k : ℕ) {δ c B : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hc : 0<c) (hc' : c≤1) (hB : 0≤B) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n : ℕ} (e : Equiv.Perm (Fin n)), (∀ i,e.symm i≠i) →
      ∀ {q W ε s t : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ → |s|≤B → 0≤t → t≤B →
      ∀ (D I : Finset (Fin n)),
      let A := crossoverPositiveDefectPrecision k q c D
      let μ := multivariateGaussian (0:V[k,n]) ((2*W)⁻¹ • A⁻¹)
      let F := ginibreAdjacentSumOn I e (crossoverPositivePairCoordinateRemainder (k := k) q ∘ ginibreEuclideanClip ε)
      let Q := crossoverSourcePositiveDefectClippedQuartic ε
      Integrable (fun x ↦ Real.exp (s*W*F x+t*W*Q x)) μ ∧
        (∫ x,Real.exp (s*W*F x+t*W*Q x) ∂μ) ≤ Real.exp (C*(n:ℝ)/W) := by
  obtain ⟨r,C,hr,hC,hCubic⟩ := exists_crossoverPositiveDefectTilt_bound k hδ hδ' hc hc'
    (P := 2*B+1) (by positivity)
  obtain ⟨r',D,hr',hD,hQuartic⟩ := exists_integral_exp_crossoverSourcePositiveDefectQuartic_le k hδ hδ' hc hc'
    (B := 2*B) (by positivity)
  refine ⟨min r r',C+D*(B+1),lt_min hr hr',by positivity,?_⟩
  intro n e he q W ε s t hq hBulk hW hε hCut hs ht htB E I A μ F Q
  have hs₂ : |(2*s)*W|≤(2*B+1)*W := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_of_pos hW]
    exact mul_le_mul_of_nonneg_right (by linarith only [hs]) hW.le
  have ht₂ : 0≤2*t := by positivity
  have hC₄ := hCubic e he hq hBulk hW hε (hCut.trans (min_le_left _ _)) E I ((2*s)*W) hs₂
  have hQ₄ := hQuartic hq hBulk hW hε (hCut.trans (min_le_right _ _)) ht₂
    (mul_le_mul_of_nonneg_left htB (by norm_num : 0≤(2:ℝ))) E
  let f (x : V[k,n]) := Real.exp (s*W*F x)
  let g (x : V[k,n]) := Real.exp (t*W*Q x)
  have hf (x : V[k,n]) : f x^2=Real.exp ((2*s)*W*F x) := by unfold f; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hg (x : V[k,n]) : g x^2=Real.exp ((2*t)*W*Q x) := by unfold g; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hFM : Measurable F := Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_crossoverPositivePairCoordinateRemainder q).comp
      ((contDiff_ginibreEuclideanClip ε).continuous.measurable.comp
        (ginibreAdjacentCoordinateMap e i).continuous.measurable)
  have hfM : Measurable f := (hFM.const_mul _).exp
  have hgM : Measurable g := (((continuous_crossoverSourcePositiveDefectClippedQuartic ε).measurable).const_mul _).exp
  have hf₂ : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfM.aestronglyMeasurable).mpr
    (by simp_rw [hf]; exact hC₄.1)
  have hg₂ : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgM.aestronglyMeasurable).mpr
    (by simp_rw [hg]; exact hQ₄.1)
  have hEq (x : V[k,n]) : Real.exp (s*W*F x+t*W*Q x) = f x*g x := Real.exp_add _ _
  simp_rw [hEq]
  refine ⟨hf₂.integrable_mul hg₂,?_⟩
  have h := integral_mul_norm_le_sqrt_integral_sq hf₂ hg₂
  simp_rw [show ∀ x, ‖f x‖=f x from fun x ↦ Real.norm_of_nonneg (Real.exp_nonneg _),
    show ∀ x, ‖g x‖=g x from fun x ↦ Real.norm_of_nonneg (Real.exp_nonneg _),hf,hg] at h
  refine h.trans ((mul_le_mul (Real.sqrt_le_sqrt hC₄.2) (Real.sqrt_le_sqrt hQ₄.2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_)
  simp only [Real.sqrt_eq_rpow,← Real.exp_mul,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hN : 0≤(n:ℝ)/W := by positivity
  have hi : C/2+D*t≤C+D*(B+1) := by
    linarith only [hC,mul_le_mul_of_nonneg_left htB hD.le,hD]
  have hBound := mul_le_mul_of_nonneg_right hi hN
  convert hBound using 1 <;> ring

end NHBandPoisson
