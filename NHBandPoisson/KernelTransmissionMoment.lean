module

public import NHBandPoisson.KernelTransmissionStep
public import NHBandPoisson.PathUniformShift
public import NHBandPoisson.TransmissionShiftGain

/-! The tilted endpoint moment decays exponentially in path length over
width, uniformly in the terminal angle. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

/-- Pointwise density gain under the common translation, on the seed
of the actual open-kernel Gibbs law. -/
theorem kernelTransmissionWeight_shift_onSeed (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C≥0, ∃ W₀ : ℕ, ∀ k ≥ W₀, ∀ (hk : 0<k) (z : ℂ) (_hz : ‖z‖^2≤1-δ)
      (m : ℕ) (θ : ℝ), 0≤θ → θ≤1 → ∀ y ∈ kernelScoreSeed k (m+1) z θ,
      kernelTransmissionWeight k hk z θ (3/4) y ≤
        ENNReal.ofReal (Real.exp (C-((m+1 : ℕ) : ℝ)/(16*((k+1 : ℕ) : ℝ)))) *
          kernelTransmissionWeight k hk z θ 0 (fun e ↦ y e+kernelTransmissionStep (k+1) (‖z‖^2)) := by
  let K := Real.log 20
  let τ := kernelTransmissionDecay δ
  let D := 1+K
  let E := pathEnergyBoundaryCost D K τ
  let B := 32*pathTaylorConstant D
  have hK : 0≤K := Real.log_nonneg (by norm_num)
  have hτ := kernelTransmissionDecay_mem hδ
  have hD : 0≤D := by unfold D; positivity
  have hE : 0≤E := pathEnergyBoundaryCost_nonneg hD hK hτ.2
  have hB : 0<B := by unfold B pathTaylorConstant; positivity
  obtain ⟨g₀,hg₀,C,hC,W₀,hDrift⟩ := kernelReferencePrefactor_seedDrift δ K τ hδ hδ' hK hτ.1 hτ.2
  let C₀ := (E+C)*(9/(8*δ))
  have hSmall := kernelTransmissionBulkFloor_eventually_le hδ
    (show 0<min (1/4 : ℝ) g₀ by positivity)
  have hCube := (tendsto_width_mul_kernelTransmissionBulkFloor_cube hδ).eventually
    (Iio_mem_nhds (show 0<1/(32*B) by positivity))
  obtain ⟨W₁,hWidth⟩ := eventually_atTop.mp (hSmall.and hCube)
  refine ⟨C₀,by unfold C₀; positivity,max W₀ W₁,?_⟩
  intro k hk₀ hk z hz m θ hθ hθ' y hy
  let W := k+1
  let q := ‖z‖^2
  let Q := kernelTransmissionCoefficient k (m+1) z θ
  let g := kernelTransmissionBulkFloor δ W
  let h := kernelTransmissionStep W q
  let N := ((m+1 : ℕ) : ℝ)
  let S := ∑ e, y e
  let Y (t : ℝ) (e : Fin (m+1)) := y e+t
  have hW : 0<W := by unfold W; omega
  have hW' : (1 : ℝ)≤W := by exact_mod_cast (show 1≤W by omega)
  have hN : 0≤N := by unfold N; positivity
  have hq : 0≤q := sq_nonneg _
  have hq' : q≤1 := by unfold q; linarith only [hz,hδ]
  have hw₁ : W₁≤W := ((le_max_right _ _).trans hk₀).trans (Nat.le_succ k)
  have hWidth' := hWidth W hw₁
  have hg : 0≤g := kernelTransmissionBulkFloor_nonneg hδ W
  have hg' : g≤1/4 := hWidth'.1.trans (min_le_left ..)
  have hg'' : g≤g₀ := hWidth'.1.trans (min_le_right ..)
  have hBsmall : (W : ℝ)*(B*g^3)≤1/32 := by
    have H : (W : ℝ)*g^3<1/(32*B) := hWidth'.2
    have h := (lt_div_iff₀ (show 0<32*B by positivity)).mp H
    linarith only [h]
  have ⟨hh,hMain,hLow,hHigh,_⟩ := kernelTransmissionStep_bounds hW hq hδ hz
  have hEnv (t : ℝ) (ht : t∈Icc 0 h) (i : Fin (m+1)) : |Y t i|≤g+K*τ^pathBondDepth i :=
    kernelScoreSeed_uniformShift_envelope z δ θ hδ hδ' hz hθ hθ' hg' y hy t ht i
  have hQ := kernelTransmissionCoefficient_mem (k := k) (n := m+1) z hq' θ hθ hθ'
  have hShift : g+K≤D := by
    unfold D
    linarith only [hg']
  have hEnergy := abs_openPathPotential_uniformShift_error Q q (fun b ↦ (hQ b).1) (fun b ↦ (hQ b).2)
    hq hq' (kernelTransmissionCoefficient_interior k z θ) y h g K τ D hh.le hg hK hτ.1 hτ.2 hShift hEnv
  have hEnergy' : |openPathPotential Q (Y h)-openPathPotential Q y-(2*(1-q)/3)*(S*h+N*h^2/2)|≤
      (E+N*(B*g^3))*h := by
    refine hEnergy.trans_eq ?_
    unfold E B N
    ring
  have hEnergyUp := kernelTransmission_energy_scaledUpper (zero_lt_one.trans_le hW') hN hh.le hMain hBsmall hEnergy'
  have hDrift' (t : ℝ) (ht : t∈Icc 0 h) : ∃ a,
      HasDerivAt (fun u : ℝ ↦ Real.log (kernelReferencePrefactor k hk z (fun e ↦ (y e+t)+u) θ)) a 0 ∧
        |a-N/2|≤N/32+C := by
    exact hDrift k ((le_max_left _ _).trans hk₀) hk z hz m (Y t)
      (fun i ↦ (hEnv t ht i).trans (add_le_add_left hg'' _)) θ hθ hθ'
  have hPref := abs_log_kernelReferencePrefactor_uniformShift_error hk z θ y h C hh.le hDrift'
  let P₀ := Real.log (kernelReferencePrefactor k hk z y θ)
  let P₁ := Real.log (kernelReferencePrefactor k hk z (Y h) θ)
  have hPref' : (N/2)*h-(N/32+C)*h≤P₁-P₀ := by
    have hLogLo := (abs_le.mp hPref).1
    change -((N/32+C)*h)≤P₁-P₀-(N/2)*h at hLogLo
    linarith only [hLogLo]
  have hGain := kernelTransmission_shiftGain hW' hN hh.le hE hC hLow hHigh hEnergyUp hPref'
  unfold kernelTransmissionWeight openPathGibbsWeight kernelTransmissionLogPrefactor
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  change -(W : ℝ)*openPathPotential Q y+(P₀-(3/4)*S)≤
    C₀-N/(16*(W : ℝ))+(-(W : ℝ)*openPathPotential Q (Y h)+(P₁-0*(∑ e, Y h e)))
  unfold C₀ at *
  linarith only [hGain]

/-- The unnormalized angle-specific moment, ready to average over the
actual terminal-angle mixture. -/
theorem kernelTransmissionWeight_lintegral_tilt_le (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C≥0, ∃ W₀ : ℕ, ∀ k ≥ W₀, ∀ (hk : 0<k) (z : ℂ) (_hz : ‖z‖^2≤1-δ)
      (m : ℕ), m+1≤(k+1)^2 → ∀ θ : ℝ, 0≤θ → θ≤1 →
      (∫⁻ y : Fin (m+1) → ℝ, kernelTransmissionWeight k hk z θ (3/4) y) ≤
      (2*ENNReal.ofReal (Real.exp (C-((m+1 : ℕ) : ℝ)/(16*((k+1 : ℕ) : ℝ))))) *
        ∫⁻ y : Fin (m+1) → ℝ, kernelTransmissionWeight k hk z θ 0 y := by
  obtain ⟨C,hC,W₀,h⟩ := kernelTransmissionWeight_shift_onSeed δ hδ hδ'
  refine ⟨C,hC,max W₀ 34,?_⟩
  intro k hk₀ hk z hz m hm θ hθ hθ'
  have hkL : 34≤k := (le_max_right _ _).trans hk₀
  have hk' : W₀≤k := (le_max_left _ _).trans hk₀
  have hz' : ‖z‖^2≤1 := by linarith only [hz,hδ]
  exact lintegral_tilt_le_of_translation
    (measurable_kernelTransmissionWeight hk z θ 0 hθ hθ') (measurableSet_kernelScoreSeed k (m+1) z θ)
    (fun _ ↦ kernelTransmissionStep (k+1) (‖z‖^2)) _
    (kernelTransmissionWeight_halfOnSeed hk hkL hm z hz' θ (3/4) hθ hθ' (by norm_num))
    (h k hk' hk z hz m θ hθ hθ')

end NHBandPoisson
