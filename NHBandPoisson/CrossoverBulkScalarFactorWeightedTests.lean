module

public import NHBandPoisson.CrossoverBulkScalarFactorDecoupling

/-! The scalar determinant can be replaced in bounded winding and
path tests under the three independent reference likelihoods. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 3600000 in
theorem tendsto_integral_sub_crossoverBulkScalarFactor_weighted_tests
    {X Y Z : ℕ→Type*} [∀ n,MeasurableSpace (X n)] [∀ n,MeasurableSpace (Y n)]
    [∀ n,MeasurableSpace (Z n)]
    (μ : ∀ n,Measure (X n)) (ν : ∀ n,Measure (Y n)) (κ : ∀ n,Measure (Z n))
    [∀ n,IsProbabilityMeasure (μ n)] [∀ n,IsProbabilityMeasure (ν n)]
    [∀ n,IsProbabilityMeasure (κ n)]
    (g : ∀ n,X n→ℂ) (w : ∀ n,Y n→ℂ) (v : ∀ n,Z n→ℂ)
    (ψ : ∀ n,Y n×Z n→ℂ) (F : ∀ n,X n×(Y n×Z n)→ℂ) (c : ℂ)
    (hg : ∀ n,Measurable (g n)) (hw : ∀ n,Measurable (w n)) (hv : ∀ n,Measurable (v n))
    (hψ : ∀ n,Measurable (ψ n)) (hF : ∀ n,Measurable (F n))
    {G W V P B : ℝ} (hG : 0≤G) (hW : 0≤W) (hV : 0≤V) (hB : 0≤B)
    (hBound : ∀ n y,‖ψ n y‖≤P)
    (hG₂ : ∀ᶠ n in atTop,Integrable (fun x ↦ ‖g n x‖^2) (μ n) ∧ (∫ x,‖g n x‖^2 ∂μ n)≤G)
    (hW₂ : ∀ᶠ n in atTop,Integrable (fun y ↦ ‖w n y‖^2) (ν n) ∧ (∫ y,‖w n y‖^2 ∂ν n)≤W)
    (hV₂ : ∀ᶠ n in atTop,Integrable (fun z ↦ ‖v n z‖^2) (κ n) ∧ (∫ z,‖v n z‖^2 ∂κ n)≤V) :
    let σ n := (ν n).prod (κ n)
    let ρ n := (μ n).prod (σ n)
    let A (n : ℕ) (z : Y n×Z n) := w n z.1*v n z.2*ψ n z
    (∀ᶠ n in atTop,Integrable (fun z ↦ ‖F n z-c‖^4) (ρ n) ∧
      (∫ z,‖F n z-c‖^4 ∂ρ n)≤B) →
    (∀ ε>0,Tendsto (fun n ↦ (ρ n).real {z | ε<‖F n z-c‖}) atTop (𝓝 0)) →
    Tendsto (fun n ↦ (∫ z,g n z.1*A n z.2*F n z ∂ρ n)-
      c*(∫ x,g n x ∂μ n)*(∫ z,A n z ∂σ n)) atTop (𝓝 0) := by
  intro σ ρ A hF₄ hProb
  let : ∀ n,IsProbabilityMeasure (σ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure ((ν n).prod (κ n)))
  have hA n : Measurable (A n) :=
    (((hw n).comp measurable_fst).mul ((hv n).comp measurable_snd)).mul (hψ n)
  have hP : 0≤P^2 := sq_nonneg _
  have hA₂ : ∀ᶠ n in atTop,Integrable (fun y ↦ ‖A n y‖^2) (σ n) ∧
      (∫ y,‖A n y‖^2 ∂σ n)≤P^2*(W*V) := by
    filter_upwards [hW₂,hV₂] with n hw₂ hv₂
    let U (z : Y n×Z n) := ‖w n z.1‖^2*‖v n z.2‖^2
    have hU : Integrable U (σ n) := hw₂.1.mul_prod hv₂.1
    have hPt (z : Y n×Z n) : ‖A n z‖^2≤P^2*U z := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hBound n z) 2
      have hm := mul_le_mul_of_nonneg_left h
        (mul_nonneg (sq_nonneg ‖w n z.1‖) (sq_nonneg ‖v n z.2‖))
      simpa only [A,U,norm_mul,mul_pow,mul_comm (P^2)] using hm
    have hInt : Integrable (fun z ↦ ‖A n z‖^2) (σ n) :=
      (hU.const_mul (P^2)).mono' ((hA n).norm.pow_const 2).aestronglyMeasurable (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hPt z)
    refine ⟨hInt,(integral_mono hInt (hU.const_mul (P^2)) hPt).trans ?_⟩
    rw [integral_const_mul]
    unfold U σ
    rw [integral_prod_mul (fun y ↦ ‖w n y‖^2) (fun z ↦ ‖v n z‖^2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hw₂.2 hv₂.2 (integral_nonneg fun _ ↦ sq_nonneg _) hW) hP
  exact tendsto_integral_sub_crossoverBulkScalarFactor_product μ σ g A F c hg hA hF
    hG (mul_nonneg hP (mul_nonneg hW hV)) hB hG₂ hA₂ hF₄ hProb

end NHBandPoisson
