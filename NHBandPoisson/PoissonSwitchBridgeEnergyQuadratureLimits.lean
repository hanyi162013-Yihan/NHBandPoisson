module

public import NHBandPoisson.PoissonSwitchBridgeEnergyQuadratureDefects
public import NHBandPoisson.IntegratedBridgeEnergyProfileApproximation

/-! The two quadrature coefficients scale as the second and fourth
inverse powers. The sixth-power defect has a nonzero eleventh-power limit. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

local notation "S" => poissonSwitchBridgeSineVariancePowerTail
local notation "A" => poissonSwitchBridgeEnergyQuadratureSlope
local notation "B" => poissonSwitchBridgeEnergyQuadratureConstant

set_option maxHeartbeats 2500000 in
theorem tendsto_scaled_poissonSwitchBridgeEnergyQuadratureCoefficients :
    let a := poissonSwitchVarianceRate/Real.pi^2
    Tendsto (fun N : ℕ ↦ (N:ℝ)^2*A N) atTop (𝓝 (10*a/9)) ∧
      Tendsto (fun N : ℕ ↦ (N:ℝ)^4*B N) atTop (𝓝 (5*a^2/21)) := by
  intro a
  let D := poissonSwitchBridgeEnergyQuadratureDet
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  have h₂ : Tendsto (fun N : ℕ ↦ (N:ℝ)^3*S 2 N) atTop (𝓝 (a^2/3)) :=
    tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=2) (by decide)
  have h₃ : Tendsto (fun N : ℕ ↦ (N:ℝ)^5*S 3 N) atTop (𝓝 (a^3/5)) :=
    tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=3) (by decide)
  have h₄ : Tendsto (fun N : ℕ ↦ (N:ℝ)^7*S 4 N) atTop (𝓝 (a^4/7)) :=
    tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=4) (by decide)
  have h₅ : Tendsto (fun N : ℕ ↦ (N:ℝ)^9*S 5 N) atTop (𝓝 (a^5/9)) :=
    tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=5) (by decide)
  have hD : Tendsto (fun N : ℕ ↦ (N:ℝ)^10*D N) atTop (𝓝 (4*a^6/525)) := by
    convert (h₂.mul h₄).sub (h₃.pow 2) using 1
    · funext N
      unfold D poissonSwitchBridgeEnergyQuadratureDet
      ring
    · congr 1
      ring
  have hnz : 4*a^6/525 ≠ 0 := (by positivity : 0 < 4*a^6/525).ne'
  constructor
  · have h := ((h₂.mul h₅).sub (h₃.mul h₄)).div hD hnz
    have hE : (a^2/3*(a^5/9)-a^3/5*(a^4/7))/(4*a^6/525) = 10*a/9 := by
      field_simp [ha.ne']
      ring
    rw [hE] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    have hn₀ : (N:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hd : D N ≠ 0 := (poissonSwitchBridgeEnergyQuadratureDet_pos N).ne'
    change (((N:ℝ)^3*S 2 N)*((N:ℝ)^9*S 5 N)-((N:ℝ)^5*S 3 N)*((N:ℝ)^7*S 4 N))/
      ((N:ℝ)^10*D N) = (N:ℝ)^2*((S 2 N*S 5 N-S 3 N*S 4 N)/D N)
    field_simp [hn₀,hd]
  · have h := ((h₃.mul h₅).sub (h₄.pow 2)).div hD hnz
    have hE : (a^3/5*(a^5/9)-(a^4/7)^2)/(4*a^6/525) = 5*a^2/21 := by
      field_simp [ha.ne']
      ring
    rw [hE] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    have hn₀ : (N:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hd : D N ≠ 0 := (poissonSwitchBridgeEnergyQuadratureDet_pos N).ne'
    change (((N:ℝ)^5*S 3 N)*((N:ℝ)^9*S 5 N)-((N:ℝ)^7*S 4 N)^2)/
      ((N:ℝ)^10*D N) = (N:ℝ)^4*((S 3 N*S 5 N-(S 4 N)^2)/D N)
    field_simp [hn₀,hd]

theorem poissonSwitchBridgeEnergyQuadratureNode_pos (N : ℕ) (b : Bool) :
    0 < poissonSwitchBridgeEnergyQuadratureNode N b := by
  obtain ⟨h₀,h₁,h₂,_⟩ := poissonSwitchBridgeEnergyQuadrature_nodes N
  cases b
  · exact h₀
  · exact h₀.trans (h₁.trans h₂)

theorem tendsto_poissonSwitchBridgeEnergyQuadratureNode (b : Bool) :
    Tendsto (fun N ↦ poissonSwitchBridgeEnergyQuadratureNode N b) atTop (𝓝 0) := by
  have hA : Tendsto A atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using tendsto_lower_power_mul_of_scaled_tendsto (p:=0)
      (by decide : 0<2) tendsto_scaled_poissonSwitchBridgeEnergyQuadratureCoefficients.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA
    (fun N ↦ (poissonSwitchBridgeEnergyQuadratureNode_pos N b).le) ?_
  intro N
  let x := poissonSwitchBridgeEnergyQuadratureNode N false
  let y := poissonSwitchBridgeEnergyQuadratureNode N true
  have h : x+y = A N := by
    change (A N-Real.sqrt ((A N)^2-4*B N))/2+(A N+Real.sqrt ((A N)^2-4*B N))/2 = _
    ring
  rw [← h]
  cases b
  · exact le_add_of_nonneg_right (poissonSwitchBridgeEnergyQuadratureNode_pos N true).le
  · exact le_add_of_nonneg_left (poissonSwitchBridgeEnergyQuadratureNode_pos N false).le

set_option maxHeartbeats 2800000 in
theorem tendsto_eleventh_power_mul_poissonSwitchBridgeEnergyQuadratureSixthDefect :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^11*poissonSwitchBridgeEnergyQuadratureSixthDefect N) atTop
      (𝓝 (64*(poissonSwitchVarianceRate/Real.pi^2)^6/43659)) := by
  let a := poissonSwitchVarianceRate/Real.pi^2
  have h₂ : Tendsto (fun N : ℕ ↦ (N:ℝ)^3*S 2 N) atTop (𝓝 (a^2/3)) :=
    tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=2) (by decide)
  have h₃ : Tendsto (fun N : ℕ ↦ (N:ℝ)^5*S 3 N) atTop (𝓝 (a^3/5)) :=
    tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=3) (by decide)
  have h₄ : Tendsto (fun N : ℕ ↦ (N:ℝ)^7*S 4 N) atTop (𝓝 (a^4/7)) :=
    tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=4) (by decide)
  have h₅ : Tendsto (fun N : ℕ ↦ (N:ℝ)^9*S 5 N) atTop (𝓝 (a^5/9)) :=
    tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=5) (by decide)
  have h₆ : Tendsto (fun N : ℕ ↦ (N:ℝ)^11*S 6 N) atTop (𝓝 (a^6/11)) :=
    tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=6) (by decide)
  obtain ⟨hA,hB⟩ := tendsto_scaled_poissonSwitchBridgeEnergyQuadratureCoefficients
  have h := h₆.sub (((hA.const_mul 2).mul h₅).sub (((hA.pow 2).add (hB.const_mul 2)).mul h₄)
    |>.add ((((hA.const_mul 2).mul hB)).mul h₃) |>.sub ((hB.pow 2).mul h₂))
  convert h using 1
  · funext N
    unfold poissonSwitchBridgeEnergyQuadratureSixthDefect
    rw [poissonSwitchBridgeEnergyQuadratureMoment_four_eq]
    ring
  · congr 1
    unfold a
    ring

end NHBandPoisson.PlanarPoissonSample
