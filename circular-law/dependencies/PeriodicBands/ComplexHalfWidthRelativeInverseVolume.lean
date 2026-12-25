module

public import PeriodicBands.ComplexRelativeInverseVolumeUniformOutside
public import PeriodicBands.PivotExposureScale

/-! # Uniform fresh inverse-volume bounds measured in the original ambient width -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Matrix EllipticLaw.Section4
open scoped Matrix.Norms.L2Operator
universe u
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem finite_family_complex_half_width_relative_inverse_volume
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ C₀ C₁ K : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s : ℕ, s ≤ N → N ≤ 2 * s → ∀ (Ω : Type u) [MeasurableSpace Ω],
      ∀ tags : Fin s → Fin s → F, ∀ θ : Fin s → Fin s → ℂ,
      (∀ i j, ‖θ i j‖ ∈ Set.Icc ell L) → ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ D : Ω → Matrix (Fin s) (Fin s) ℂ, Measurable D → ∀ V : ℝ, 0 ≤ V →
      ∀ Good : Set Ω, MeasurableSet Good →
      (∀ ω ∈ Good, Real.log (1 + ‖D ω‖) ≤ 15 * Real.log N + 2 * V / N) →
      (μ.prod (Measure.pi (fun i : Fin s => Measure.pi (fun j => (laws (tags i j)).law)))).real
        {z | z.1 ∈ Good ∧ (¬IsUnit (complexRectangularNoise θ z.2 + D z.1) ∨
          C₀ * N + C₁ * (1 + Real.log N) / N * V <
            graphLogVolume (complexRectangularNoise θ z.2 + D z.1)⁻¹)} ≤
        min 1 (K / Real.sqrt N) := by
  have hH : 0 ≤ (15 : ℝ) * (1 + Real.log 2) := by
    have h := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    positivity
  obtain ⟨C₀, C₁, K, hC₀, hC₁, hK, hTail⟩ :=
    finite_family_complex_relative_inverse_volume_uniform_outside laws hell hL hH
  refine ⟨C₀, 4 * C₁, 2 * K, hC₀, by positivity, by positivity, ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hTail
  filter_upwards [eventually_ge_atTop (2 * (n₀ + 2))] with N hN
  intro s hsN hHalf Ω _ tags θ hθ μ hμ D hD V hV Good hGood hBound
  have hNPos : 0 < N := by omega
  have hsPos : 0 < s := by omega
  have hNReal : (0 : ℝ) < N := Nat.cast_pos.mpr hNPos
  have hsReal : (0 : ℝ) < s := Nat.cast_pos.mpr hsPos
  have hsNReal : (s : ℝ) ≤ N := by exact_mod_cast hsN
  have hHalfReal : (N : ℝ) ≤ 2 * s := by exact_mod_cast hHalf
  have hWidth : s - 1 + 1 = s := by omega
  have hFresh := hn₀ (s - 1) (by omega)
  rw [hWidth] at hFresh
  have hNorm : ∀ ω ∈ Good, Real.log (1 + ‖D ω‖) ≤
      (15 * (1 + Real.log 2)) * (1 + Real.log s) + (2 * V) / s := by
    intro ω hω
    exact half_width_residual_norm_budget hNPos hsPos hsN hHalf hV (hBound ω hω)
  have hRaw := hFresh Ω tags θ hθ μ hμ D hD (2 * V) (by positivity) Good hGood hNorm
  have hLog : Real.log (s : ℝ) ≤ Real.log N := Real.log_le_log hsReal hsNReal
  have hU : 0 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_natCast_nonneg N]
  have hRatio : (1 + Real.log (s : ℝ)) / s ≤ 2 * (1 + Real.log (N : ℝ)) / N := by
    apply (div_le_div_iff₀ hsReal hNReal).mpr
    have h := mul_le_mul_of_nonneg_left hHalfReal hU
    nlinarith
  have hVolumeScale : C₀ * s + C₁ * (1 + Real.log (s : ℝ)) / s * (2 * V) ≤
      C₀ * N + (4 * C₁) * (1 + Real.log (N : ℝ)) / N * V := by
    have hOne := mul_le_mul_of_nonneg_left hsNReal hC₀.le
    have hTwo := mul_le_mul_of_nonneg_left hRatio (show 0 ≤ 2 * C₁ * V by positivity)
    have hTwo' : C₁ * (1 + Real.log (s : ℝ)) / s * (2 * V) ≤
        (4 * C₁) * (1 + Real.log (N : ℝ)) / N * V := by convert hTwo using 1 <;> ring
    exact add_le_add hOne hTwo'
  let ν := μ.prod (Measure.pi (fun i : Fin s => Measure.pi (fun j => (laws (tags i j)).law)))
  have hSub : {z : Ω × (Fin s → Fin s → ℂ) | z.1 ∈ Good ∧
      (¬IsUnit (complexRectangularNoise θ z.2 + D z.1) ∨
        C₀ * N + (4 * C₁) * (1 + Real.log N) / N * V <
          graphLogVolume (complexRectangularNoise θ z.2 + D z.1)⁻¹)} ⊆
      {z | z.1 ∈ Good ∧ (¬IsUnit (complexRectangularNoise θ z.2 + D z.1) ∨
        C₀ * s + C₁ * (1 + Real.log s) / s * (2 * V) <
          graphLogVolume (complexRectangularNoise θ z.2 + D z.1)⁻¹)} := by
    intro z hz
    exact ⟨hz.1, hz.2.imp id (fun h => lt_of_le_of_lt hVolumeScale h)⟩
  apply (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
  apply hRaw.trans
  apply min_le_min le_rfl
  have hNRoot : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNReal
  have hsRoot : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hsReal
  have hRoot : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt s := by
    nlinarith [Real.sq_sqrt hNReal.le, Real.sq_sqrt hsReal.le]
  apply (div_le_div_iff₀ hsRoot hNRoot).mpr
  nlinarith [mul_le_mul_of_nonneg_left hRoot hK.le]

end PeriodicBands
