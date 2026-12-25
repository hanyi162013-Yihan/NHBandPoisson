module

public import NHBandPoisson.CrossoverBulkPositiveTraceMeanStability
public import NHBandPoisson.CrossoverBulkPositiveCouplingCoordinateEnergy

/-! The positive trace-log on the closed hierarchical frame
has the same mean limit as its unrestricted Gaussian marginal. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Pair[" l "]" => (Fin l→X)×(J[l]→X)

set_option maxHeartbeats 4500000 in
theorem exists_integrable_and_integral_norm_crossoverBulkPhysicalPositiveTrace_frameCoupling_le
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ C : ℝ,0≤C ∧ ∀ (l : ℕ),3≤l+1 → ∀ (a : ℂ),δ≤1-‖a‖^2 → ∀ {W : ℝ},0<W →
      let μ := crossoverHierarchicalFrameCoupling l (‖a‖^2) W (k+1)
      let f (z : Pair[l]) := crossoverBulkPhysicalPositiveTrace a (ginibreFrameCloseCoordinates z.1)-
        crossoverBulkPhysicalPositiveTrace a z.2
      Integrable f μ ∧
        (∫ z,‖f z‖ ∂μ)≤C*Real.sqrt (W⁻¹)*Real.sqrt (((l+1:ℕ):ℝ)/W) := by
  obtain ⟨A,B,hA,hB,hMom⟩ := exists_crossoverBulkPositiveCoupling_coordinateEnergy (k:=k) hδ hδ₁
  obtain ⟨D,hD,hStab⟩ := exists_integrable_and_integral_norm_sub_crossoverBulkPhysicalPositiveTrace_le (k:=k) hδ
  refine ⟨2*D*Real.sqrt A*Real.sqrt B,by positivity,?_⟩
  intro l hl a ha W hW μ f
  let X₁ (z : Pair[l]) := ginibreFrameCloseCoordinates z.1
  let X₂ (z : Pair[l]) := z.2
  have h₁ : Measurable X₁ := measurable_ginibreFrameCloseCoordinates.comp measurable_fst
  have h₂ : Measurable X₂ := measurable_snd
  obtain ⟨⟨hI,hErr⟩,hE₁,hE₂,hTot⟩ := hMom l (by omega : 1≤l)
    (sq_nonneg ‖a‖) (by linarith only [ha] : ‖a‖^2≤1-δ) hW
  have h := hStab l hl a ha μ X₁ X₂ h₁ h₂ hI hE₁ hE₂
  refine ⟨h.1,h.2.trans ?_⟩
  have hNX : 0≤∫ z,∑ i,‖X₁ z i‖^2 ∂μ := integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hNY : 0≤∫ z,∑ i,‖X₂ z i‖^2 ∂μ := integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hEX : (∫ z,∑ i,‖X₁ z i‖^2 ∂μ)≤B*((l+1:ℕ):ℝ)/W :=
    (le_add_of_nonneg_right hNY).trans hTot
  have hEY : (∫ z,∑ i,‖X₂ z i‖^2 ∂μ)≤B*((l+1:ℕ):ℝ)/W :=
    (le_add_of_nonneg_left hNX).trans hTot
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hErr)
    (add_le_add (Real.sqrt_le_sqrt hEX) (Real.sqrt_le_sqrt hEY))
    (by positivity) (Real.sqrt_nonneg _)) hD).trans_eq ?_
  rw [div_eq_mul_inv A,Real.sqrt_mul hA,
    mul_div_assoc,Real.sqrt_mul hB]
  ring

theorem tendsto_integral_norm_sub_crossoverBulkPhysicalPositiveTrace_frameCoupling
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let μ (n : ℕ) := crossoverHierarchicalFrameCoupling (l n) (‖a n‖^2) (W n) (k+1)
    let f (n : ℕ) (z : Pair[l n]) := crossoverBulkPhysicalPositiveTrace (a n) (ginibreFrameCloseCoordinates z.1)-
      crossoverBulkPhysicalPositiveTrace (a n) z.2
    (∀ᶠ n in atTop,Integrable (f n) (μ n)) ∧
      Tendsto (fun n ↦ ∫ z,‖f n z‖ ∂μ n) atTop (𝓝 0) := by
  intro μ f
  obtain ⟨C,hC,h⟩ := exists_integrable_and_integral_norm_crossoverBulkPhysicalPositiveTrace_frameCoupling_le
    (k:=k) hδ hδ₁
  have hBound : ∀ᶠ n in atTop,Integrable (f n) (μ n) ∧
      (∫ z,‖f n z‖ ∂μ n)≤C*Real.sqrt ((W n)⁻¹)*Real.sqrt (((l n+1:ℕ):ℝ)/W n) := by
    filter_upwards [hBulk,hl.eventually_ge_atTop 2,hW.eventually_gt_atTop 0] with n hn hln hWn
    exact h (l n) (by omega) (a n) hn hWn
  refine ⟨hBound.mono (fun _ hn ↦ hn.1),?_⟩
  have hInv := Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hW)
  have hRight := Real.continuous_sqrt.continuousAt.tendsto.comp hτ
  exact squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (hBound.mono fun _ hn ↦ hn.2)
    (by simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero,zero_mul] using (hInv.const_mul C).mul hRight)

end NHBandPoisson
