module

public import NHBandPoisson.CrossoverCubicRegressionFilterBound

/-! Conditioning on the lower rows lets the regression coefficients
vary randomly while preserving the second-moment bound for the two
independent coordinates in the higher row. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem crossoverCubicSingleRegression_random_weight_secondMoment
    {Ω : Type*} [MeasurableSpace Ω] (θ : Measure Ω) [IsProbabilityMeasure θ]
    {q δ B : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hn : 0<n)
    (e f : Equiv.Perm (Fin n)) (u : Ω→Fin n→ℝ)
    (hu : ∀ j,Measurable (fun a ↦ u a j)) (hB : ∀ a,(∑ j,(u a j)^2)≤B) :
    let μ := stdGaussian E
    let ν := θ.prod (μ.prod μ)
    let w := crossoverScalarARWeight q n
    let F (p : Ω×(E×E)) := ∑ j,u p.1 j*(crossoverScalarFilterDual w (e j) p.2.1*
      crossoverScalarFilterDual w (f j) p.2.2)
    MemLp F 2 ν ∧ (∫ p,(F p)^2 ∂ν)≤(12/δ^2)^4*B := by
  classical
  intro μ ν w F
  let Z (j : Fin n) (p : E×E) :=
    crossoverScalarFilterDual w (e j) p.1*crossoverScalarFilterDual w (f j) p.2
  have hL (A : E→L[ℝ]ℝ) : MemLp (A:E→ℝ) 2 μ :=
    (IsGaussian.memLp_two_id (μ:=μ)).continuousLinearMap_comp A
  have hZ (j : Fin n) : MemLp (Z j) 2 (μ.prod μ) :=
    memLp_two_crossover_prod_mul (hL _) (hL _)
  have hU (j : Fin n) : MemLp (fun a ↦ u a j) 2 θ := by
    apply MemLp.of_bound (hu j).aestronglyMeasurable (Real.sqrt B)
    filter_upwards with a
    have h : (u a j)^2≤B :=
      (Finset.single_le_sum (f:=fun i : Fin n ↦ (u a i)^2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ j)).trans (hB a)
    exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans h)).mpr
      (by simpa only [Real.norm_eq_abs,sq_abs] using h)
  have hF : MemLp F 2 ν := by
    change MemLp (fun p : Ω×(E×E) ↦ ∑ j,u p.1 j*Z j p.2) 2 ν
    apply memLp_finsetSum
    exact fun j _ ↦ memLp_two_crossover_prod_mul (hU j) (hZ j)
  refine ⟨hF,?_⟩
  have hI := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  change (∫ p : Ω×(E×E),(F p)^2 ∂θ.prod (μ.prod μ))≤_
  rw [integral_prod (fun p ↦ (F p)^2) hI]
  calc
    _ ≤ ∫ _ : Ω,(12/δ^2)^4*B ∂θ := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
        (integrable_const _)
      apply ae_of_all
      intro a
      refine (integral_sq_crossoverCubicSingleRegression_AR_le hq hδ hδ' hBulk hn
        e f (u a)).trans ?_
      exact mul_le_mul_of_nonneg_left (hB a) (by positivity)
    _ = _ := by simp

theorem integral_abs_crossoverRegression_scaled_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {Z F : Ω→ℝ} (hZ : MemLp Z 2 μ) (hF : MemLp F 2 μ)
    {W : ℝ} (hW : 0<W) :
    (∫ p,|Z p*F p/Real.sqrt W| ∂μ)≤
      ((∫ p,(Z p)^2 ∂μ)+(∫ p,(F p)^2 ∂μ))/(2*Real.sqrt W) := by
  have hZi := (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).mp hZ
  have hFi := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have hS := Real.sqrt_pos.2 hW
  have hBound (p : Ω) : |Z p*F p/Real.sqrt W|≤((Z p)^2+(F p)^2)/(2*Real.sqrt W) := by
    rw [abs_div,abs_of_pos hS,abs_mul]
    have h := sq_nonneg (|Z p| - |F p|)
    rw [← div_div,div_le_div_iff_of_pos_right hS]
    nlinarith only [h,sq_abs (Z p),sq_abs (F p)]
  calc
    _ ≤ ∫ p,((Z p)^2+(F p)^2)/(2*Real.sqrt W) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) ((hZi.add hFi).div_const _)
        (ae_of_all _ hBound)
    _ = _ := by rw [integral_div,integral_add hZi hFi]

end NHBandPoisson
