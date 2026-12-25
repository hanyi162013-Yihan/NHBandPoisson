module

public import NHBandPoisson.CrossoverCholeskyEndpointDensity
public import NHBandPoisson.CrossoverRankTwoQuadraticMass

/-! The sequential return matches the cone heat return in ranks
one and two at every positive time. The weighted measure is finite
and nonzero at every fixed rank. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

theorem exists_finiteMeasure_crossoverWeightedCholeskyState {T : ℝ} (hT : 0<T) (k : ℕ) :
    ∃ A : FiniteMeasure X[k+1], A≠0 ∧ (A:Measure X[k+1])=crossoverWeightedCholeskyState hT k := by
  let τ := 2*T/3
  let W (n : ℕ) := (n+1:ℝ)/τ
  have hτ : 0<τ := by unfold τ; positivity
  have hW (n : ℕ) : 0<W n := div_pos (by positivity) hτ
  have hR : Tendsto (fun n : ℕ ↦ (n+1:ℝ)/W n) atTop (𝓝 τ) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    unfold W
    field_simp
  have hTime : 3*τ/(2*(1-(0:ℝ)))=T := by unfold τ; ring
  have hFin (j n : ℕ) : ginibreFrameQuadraticTangentMeasure j n 0 (W n) univ<⊤ := by
    obtain ⟨C,hC,H⟩ := exists_ginibreFrameQuadraticTangentMeasure_univ_le (H:=(n+1:ℝ)/W n)
      (by norm_num : (0:ℝ)<1) le_rfl j
    exact (H (by norm_num) (by norm_num) (hW n) le_rfl).trans_lt (lt_top_iff_ne_top.mpr hC)
  obtain ⟨A,hA,hEq,_⟩ := exists_limit_crossoverWeightedCholeskyState
    (fun _ ↦ (0:ℝ)) (q₀:=0) (δ:=1) le_rfl zero_lt_one zero_lt_one le_rfl (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num) tendsto_const_nhds id tendsto_id W hW hτ hR hFin hT hTime k
  exact ⟨A,hA,hEq⟩

theorem crossoverWeightedCholeskyState_rankOne_mass_one {T : ℝ} (hT : 0<T) :
    crossoverWeightedCholeskyState hT 0 univ=1 := by
  unfold crossoverWeightedCholeskyState
  rw [Measure.map_apply (continuous_crossoverRankOneLogVector.prodMk
    continuous_crossoverRankOnePositivePath).measurable MeasurableSet.univ]
  simp

theorem crossoverWeightedCholeskyState_rankTwo_mass_one {T : ℝ} (hT : 0<T) :
    crossoverWeightedCholeskyState hT 1 univ=1 := by
  let τ := 2*T/3
  let W (n : ℕ) := (n+1:ℝ)/τ
  have hτ : 0<τ := by unfold τ; positivity
  have hW (n : ℕ) : 0<W n := div_pos (by positivity) hτ
  have hR : Tendsto (fun n : ℕ ↦ (n+1:ℝ)/W n) atTop (𝓝 τ) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    unfold W
    field_simp
  have hTime : 3*τ/(2*(1-(0:ℝ)))=T := by unfold τ; ring
  have hFin (j n : ℕ) : ginibreFrameQuadraticTangentMeasure j n 0 (W n) univ<⊤ := by
    obtain ⟨C,hC,H⟩ := exists_ginibreFrameQuadraticTangentMeasure_univ_le (H:=(n+1:ℝ)/W n)
      (by norm_num : (0:ℝ)<1) le_rfl j
    exact (H (by norm_num) (by norm_num) (hW n) le_rfl).trans_lt (lt_top_iff_ne_top.mpr hC)
  obtain ⟨A,_,hEq,hA⟩ := exists_limit_crossoverWeightedCholeskyState
    (fun _ ↦ (0:ℝ)) (q₀:=0) (δ:=1) le_rfl zero_lt_one zero_lt_one le_rfl (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num) tendsto_const_nhds id tendsto_id W hW hτ hR hFin hT hTime 1
  obtain ⟨B,hB,hLim⟩ := exists_crossoverRankTwoQuadraticLimit_mass_one
    (fun _ ↦ (0:ℝ)) (q₀:=0) (δ:=1) le_rfl zero_lt_one zero_lt_one le_rfl (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num) tendsto_const_nhds id tendsto_id W hW hτ hR
  have hAB : A=B := tendsto_nhds_unique hA (hLim (hFin 1))
  rw [← hEq,hAB,← FiniteMeasure.ennreal_mass,hB,ENNReal.coe_one]

theorem crossoverCholeskySequentialReturn_rankTwo {T : ℝ} (hT : 0<T) :
    crossoverCholeskySequentialReturn hT 1=
      crossoverConeContinuousRadialHeatKernel T (0 : Fin 2 → ℝ) 0/crossoverConeRadialVolumeScale 2 :=
  (crossoverCholeskySequentialReturn_eq_heatReturn_iff_mass_one hT 1).mpr
    (crossoverWeightedCholeskyState_rankTwo_mass_one hT)

end NHBandPoisson
