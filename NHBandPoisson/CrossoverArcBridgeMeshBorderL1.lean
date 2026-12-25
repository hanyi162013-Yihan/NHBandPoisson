module

public import NHBandPoisson.CrossoverArcBridgeMeshBorderL2
public import NHBandPoisson.CrossoverArcBridgeMeshBorderZeroL2
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! The uniform second moment allows the ideal causal border limit
to pass through the Brownian bridge expectation. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

private theorem crossoverArc_uniformIntegrable_one_of_two {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {F : ι → α → ℂ}
    (hF : ∀ i, MemLp (F i) 2 μ) {C : ℝ} (hC : ∀ i, lpNorm (F i) 2 μ≤C) :
    UniformIntegrable F 1 μ := by
  let A := ENNReal.ofReal C
  have hp : (1:ℝ≥0∞)≤2 := by norm_num
  have hBound (i : ι) : eLpNorm (F i) 2 μ≤A := by
    rw [← ofReal_lpNorm (hF i)]
    exact ENNReal.ofReal_le_ofReal (hC i)
  refine ⟨?_,A.toNNReal,?_⟩
  · rw [unifIntegrable_iff]
    intro ε hε
    have ht : Tendsto (fun x : ℝ≥0∞ ↦ A*x^(1/2:ℝ)) (𝓝 0) (𝓝 0) :=
      ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos (by simp [A]) (by norm_num)
    have he : ∀ᶠ x in 𝓝 (0:ℝ≥0∞), A*x^(1/2:ℝ)≤ε := ht (Iic_mem_nhds hε)
    rcases (ENNReal.nhds_zero_basis_Iic.eventually_iff.mp he) with ⟨δ,hδ,hδε⟩
    refine ⟨δ,hδ,fun i S hS ↦ ?_⟩
    have hRestrict := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ:=μ.restrict S)
      hp (hF i).aestronglyMeasurable.restrict
    rw [Measure.restrict_apply_univ] at hRestrict
    have hExp : (1/(1:ℝ≥0∞).toReal-1/(2:ℝ≥0∞).toReal)=(1/2:ℝ) := by norm_num
    rw [hExp] at hRestrict
    calc
      eLpNorm (F i) 1 (μ.restrict S) ≤ _ := hRestrict
      _ ≤ A*(μ S)^(1/2:ℝ) :=
        mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hBound i)) le_rfl
      _ ≤ ε := hδε hS
  · intro i
    rw [ENNReal.coe_toNNReal (by simp [A])]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (f:=F i) (μ:=μ) hp).trans (hBound i)

theorem tendsto_crossoverArcBridgeMeshBorder_L1 {T : ℝ} (hT : 0≤T)
    (r s : ℂ) (hrs : r*s≠0) (d : ℝ) (m : ℤ) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    let F (n : ℕ) (f : P×P) := (crossoverArcBridgeMeshBorder r s d m f n).det
    MemLp (crossoverArcBridgeResponse r s d m) 1 μ ∧
      Tendsto (fun n ↦ eLpNorm (F n-crossoverArcBridgeResponse r s d m) 1 μ) atTop (𝓝 0) := by
  intro μ F
  have hProb : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hBound (n : ℕ) : MemLp (F n) 2 μ ∧ lpNorm (F n) 2 μ≤
      ‖(r*s)⁻¹‖*(2*Real.exp (T/4)*Real.exp (1+‖r*s‖)+Real.exp ‖r*s‖+1) :=
    memLp_and_lpNorm_crossoverArcBridgeMeshBorder_le hT r s hrs d n m
  have hUI := crossoverArc_uniformIntegrable_one_of_two (fun n ↦ (hBound n).1)
    (fun n ↦ (hBound n).2)
  have hPt : ∀ᵐ f ∂μ, Tendsto (F · f) atTop (𝓝 (crossoverArcBridgeResponse r s d m f)) :=
    Eventually.of_forall (tendsto_det_crossoverArcBridgeMeshBorder r s hrs d m)
  have hLimit := hUI.memLp_of_ae_tendsto hPt
  exact ⟨hLimit,tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by simp)
    (fun n ↦ (hBound n).1.aestronglyMeasurable) hLimit hUI.1 hPt⟩

theorem tendsto_integral_crossoverArcBridgeMeshBorder {T : ℝ} (hT : 0≤T)
    (r s : ℂ) (hrs : r*s≠0) (d : ℝ) (m : ℤ) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    Tendsto (fun n ↦ ∫ f, (crossoverArcBridgeMeshBorder r s d m f n).det ∂μ) atTop
      (𝓝 (∫ f, crossoverArcBridgeResponse r s d m f ∂μ)) := by
  intro μ
  apply tendsto_integral_of_L1'
  · exact Eventually.of_forall (fun n ↦ memLp_one_iff_integrable.mp
      ((memLp_and_lpNorm_crossoverArcBridgeMeshBorder_le hT r s hrs d n m).1.mono_exponent
        (by norm_num)))
  · exact (tendsto_crossoverArcBridgeMeshBorder_L1 hT r s hrs d m).2

theorem tendsto_crossoverArcBridgeMeshBorder_zero_L1 {T : ℝ} (hT : 0≤T)
    (d : ℝ) (m : ℤ) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    let F (n : ℕ) (f : P×P) := (crossoverArcBridgeMeshBorder 0 0 d m f n).det
    MemLp (crossoverArcBridgeResponse 0 0 d m) 1 μ ∧
      Tendsto (fun n ↦ eLpNorm (F n-crossoverArcBridgeResponse 0 0 d m) 1 μ) atTop (𝓝 0) := by
  intro μ F
  have hProb : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hBound (n : ℕ) : MemLp (F n) 2 μ ∧ lpNorm (F n) 2 μ≤Real.exp (T/4) :=
    memLp_and_lpNorm_crossoverArcBridgeMeshBorder_zero_le hT d n m
  have hUI := crossoverArc_uniformIntegrable_one_of_two (fun n ↦ (hBound n).1)
    (fun n ↦ (hBound n).2)
  have hPt : ∀ᵐ f ∂μ, Tendsto (F · f) atTop (𝓝 (crossoverArcBridgeResponse 0 0 d m f)) :=
    Eventually.of_forall (tendsto_det_crossoverArcBridgeMeshBorder_zero d m)
  have hLimit := hUI.memLp_of_ae_tendsto hPt
  exact ⟨hLimit,tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by simp)
    (fun n ↦ (hBound n).1.aestronglyMeasurable) hLimit hUI.1 hPt⟩

theorem tendsto_integral_crossoverArcBridgeMeshBorder_zero {T : ℝ} (hT : 0≤T)
    (d : ℝ) (m : ℤ) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    Tendsto (fun n ↦ ∫ f, (crossoverArcBridgeMeshBorder 0 0 d m f n).det ∂μ) atTop
      (𝓝 (∫ f, crossoverArcBridgeResponse 0 0 d m f ∂μ)) := by
  intro μ
  apply tendsto_integral_of_L1'
  · exact Eventually.of_forall (fun n ↦ memLp_one_iff_integrable.mp
      ((memLp_and_lpNorm_crossoverArcBridgeMeshBorder_zero_le hT d n m).1.mono_exponent
        (by norm_num)))
  · exact (tendsto_crossoverArcBridgeMeshBorder_zero_L1 hT d m).2

end NHBandPoisson
