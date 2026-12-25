module

public import NHBandPoisson.CrossoverBulkPhysicalTraceSplit
public import NHBandPoisson.CrossoverBulkTraceProbability

/-! The exact five-way trace split assembles the quadratic log
coefficient from the pure limits and the vanishing mixed traces. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped BigOperators Topology Kronecker

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "U" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)

set_option maxHeartbeats 6500000 in
theorem tendsto_measureReal_crossoverBulkShiftedScalarQuadratic_of_split
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
    [∀ n,IsFiniteMeasure (μ n)]
    (a : ℕ→ℂ) (l : ℕ→ℕ)
    (hA : ∀ᶠ n in atTop,IsUnit (ginibreFlatAugmentedSiteEdge (l n+1) (a n)).det)
    (x : ∀ n,Ω n→J[l n]→X) (S Y : ∀ n,Ω n→J[l n]→M) (u : ∀ n,Ω n→J[l n]→U)
    (cP cC cR : ℂ) :
    let R n (z : Ω n) (i : J[l n]) := S n z i-ginibreRingRadialShift (fun _ ↦ a n) (u n z) i
    let R₁ n (z : Ω n) (i : J[l n]) :=
      ((‖a n‖^2:ℝ):ℂ) • crossoverBulkScalarAngularLinear (Y n z) i
    let V n (z : Ω n) := crossoverCenterPhysicalAngular (Y n z)
    let V₁ n (z : Ω n) (i : J[l n]) := (-Complex.I) • Y n z i
    let A n (z : Ω n) (i : J[l n]) := ginibreSpecialActualBlocks
      (crossoverCenterPhysicalBackward (x n z) i) (crossoverCenterPhysicalForward (x n z) i)
    let B n (z : Ω n) (i : J[l n]) := crossoverBulkPhysicalSpecialLinear
      (x n z ((finRotate (l n+1)).symm i)) (x n z i)
    let T n (z : Ω n) := ginibreRingScalarDeterminantTerms (a n) (R n z) (R₁ n z) (V n z) (V₁ n z) (A n z) (B n z)
    let G n := ginibreFlatAugmentedSiteEdge (l n+1) (a n) ⊗ₖ (1:P)
    let Z n (z : Ω n) := crossoverBulkRadialLinearPatch (fun i ↦ S n z i-1)
    let H₁ n (z : Ω n) := crossoverBulkPhysicalPositiveTrace (a n) (x n z)
    let H₂ n (z : Ω n) := crossoverBulkPhysicalCompactTrace (a n) (R n z) (V n z) (Y n z) (A n z) (B n z)
    let H₃ n (z : Ω n) := ((G n)⁻¹*Z n z)^2 |>.trace
    let H₄ n (z : Ω n) := crossoverBulkPhysicalMixedTrace (a n) (R n z) (V n z) (Y n z) (A n z) (x n z)
    let H₅ n (z : Ω n) := (((G n)⁻¹*Z n z)*((G n)⁻¹*(∑ j,(T n z j).linear))).trace
    (∀ e>0,Tendsto (fun n ↦ (μ n).real {z | e<‖H₁ n z-cP‖}) atTop (𝓝 0)) →
    (∀ e>0,Tendsto (fun n ↦ (μ n).real {z | e<‖H₂ n z-cC‖}) atTop (𝓝 0)) →
    (∀ e>0,Tendsto (fun n ↦ (μ n).real {z | e<‖H₃ n z-cR‖}) atTop (𝓝 0)) →
    (∀ e>0,Tendsto (fun n ↦ (μ n).real {z | e<‖H₄ n z‖}) atTop (𝓝 0)) →
    (∀ e>0,Tendsto (fun n ↦ (μ n).real {z | e<‖H₅ n z‖}) atTop (𝓝 0)) →
    ∀ e>0,Tendsto (fun n ↦ (μ n).real {z | e<‖crossoverBulkShiftedScalarQuadratic
      (a n) (x n z) (S n z) (Y n z) (u n z)-(cP+cC-cR/2)‖}) atTop (𝓝 0) := by
  intro R R₁ V V₁ A B T G Z H₁ H₂ H₃ H₄ H₅ h₁ h₂ h₃ h₄ h₅
  have hRatio : ∀ e>0,Tendsto (fun n ↦ (μ n).real {z | e<‖H₃ n z/2-cR/2‖}) atTop (𝓝 0) := by
    intro e he
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_ (measure_ne_top _ _))
      (h₃ (2*e) (by positivity))
    intro z hz
    change e<‖H₃ n z/2-cR/2‖ at hz
    rw [← sub_div,norm_div,Complex.norm_ofNat] at hz
    exact (lt_div_iff₀ (by norm_num : 0<(2:ℝ))).mp hz |>.trans_eq' (mul_comm _ _)
  have h₁₂ := tendsto_measureReal_norm_add_sub_of_components μ H₁ H₂ cP cC h₁ h₂
  have h₄' : ∀ e>0,Tendsto (fun n ↦ (μ n).real {z | e<‖H₄ n z-(0:ℂ)‖}) atTop (𝓝 0) := by
    simpa only [sub_zero] using h₄
  have h₅' : ∀ e>0,Tendsto (fun n ↦ (μ n).real {z | e<‖H₅ n z-(0:ℂ)‖}) atTop (𝓝 0) := by
    simpa only [sub_zero] using h₅
  have h₁₂₄ := tendsto_measureReal_norm_add_sub_of_components μ (fun n z ↦ H₁ n z+H₂ n z) H₄
    (cP+cC) 0 h₁₂ h₄'
  have h₁₂₄₃ := tendsto_measureReal_norm_sub_of_components μ (fun n z ↦ H₁ n z+H₂ n z+H₄ n z)
    (fun n z ↦ H₃ n z/2) (cP+cC+0) (cR/2) h₁₂₄ hRatio
  intro e he
  have h := tendsto_measureReal_norm_sub_of_components μ (fun n z ↦ H₁ n z+H₂ n z+H₄ n z-H₃ n z/2)
    H₅ (cP+cC+0-cR/2) 0 h₁₂₄₃ h₅' e he
  simp only [add_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hA] with n hn
  have hEq (z : Ω n) : crossoverBulkShiftedScalarQuadratic (a n) (x n z) (S n z) (Y n z) (u n z)=
      H₁ n z+H₂ n z+H₄ n z-H₃ n z/2-H₅ n z :=
    crossoverBulkShiftedScalarQuadratic_eq_physicalTraceSplit (a n) hn (x n z) (S n z) (Y n z) (u n z)
  simp only [hEq]

end NHBandPoisson
