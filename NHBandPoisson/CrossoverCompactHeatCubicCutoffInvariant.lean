module

public import NHBandPoisson.CrossoverCompactFreeHeatCubicLimit
public import NHBandPoisson.CrossoverCompactCoupledStepEnergy

/-! Any two fixed clipped logarithms agree on the entire free heat
array with probability tending to one at bounded total time. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ

set_option maxHeartbeats 10000000 in
theorem tendsto_measure_crossoverCompactHeatLog_diff_zero_of_step_domination (k : ℕ) (hk : 0<k)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (L : ℕ→ℕ) (A : ℝ)
    (hTotal : ∀ᶠ n in atTop,(L n:ℝ)*t n≤A)
    (ν : ∀ n,Measure (Fin (L n)→G[k])) (D : ℝ) (hD₀ : 0≤D)
    (hDom : ∀ᶠ n in atTop,∀ i : Fin (L n),
      (ν n).map (Function.eval i) ≤ ENNReal.ofReal D •
        (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k (t n)))
    (ζ₁ ζ₂ : G[k]→M[k]) {ε₁ ε₂ : ℝ} (hε₁ : 0<ε₁) (hε₂ : 0<ε₂)
    (hζ₁ : ∀ u,ginibreAngularStepEnergy u<ε₁ → ζ₁ u=ginibreHermitianLogNear u.val)
    (hζ₂ : ∀ u,ginibreAngularStepEnergy u<ε₂ → ζ₂ u=ginibreHermitianLogNear u.val) :
    let η n := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k (t n))
    Tendsto (fun n ↦ ν n {x | (ζ₁ ∘ x)≠(ζ₂ ∘ x)}) atTop (𝓝 0) := by
  intro η
  let ε := min ε₁ ε₂
  have hε : 0<ε := lt_min hε₁ hε₂
  let E := ginibreAngularStepEnergy (k:=k)
  let B := {u : G[k] | E u<ε}
  have hB : MeasurableSet B := measurableSet_lt measurable_ginibreAngularStepEnergy measurable_const
  obtain ⟨T,C,hT,hC,hMom⟩ := exists_lintegral_crossoverCompactHeatStep_energy_sq_le k hk
  let K := C/ε^2
  have hK : 0<K := div_pos hC (sq_pos_of_pos hε)
  have hUpper : Tendsto (fun n ↦ ENNReal.ofReal ((D*K*A)*t n)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht₀.const_mul (D*K*A))
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hTotal,ht₀.eventually_le_const hT,hDom] with n htA htT hDom₁
  let : IsProbabilityMeasure (η n) := isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
  let F (u : G[k]) := ENNReal.ofReal ((E u)^2)
  have hF : Measurable F := (measurable_ginibreAngularStepEnergy.pow_const 2).ennreal_ofReal
  have hSub : Bᶜ⊆{u : G[k] | ENNReal.ofReal (ε^2)≤F u} := by
    intro u hu
    change ¬E u<ε at hu
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le (le_of_not_gt hu) 2)
  have hStep : η n Bᶜ≤ENNReal.ofReal (K*(t n)^2) := by
    refine (measure_mono hSub).trans ((meas_ge_le_lintegral_div (μ:=η n) hF.aemeasurable
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne' ENNReal.ofReal_ne_top).trans ?_)
    have h := hMom (t n) (ht n) htT
    change (∫⁻ u,F u ∂η n)≤ENNReal.ofReal (C*(t n)^2) at h
    refine (ENNReal.div_le_div_right h _).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε)]
    congr 1
    unfold K
    ring
  have hDiff : {x : Fin (L n)→G[k] | ζ₁ ∘ x≠ζ₂ ∘ x}⊆{x | ∃ i,x i∉B} := by
    intro x hx
    change ∃ i,x i∉B
    by_contra! hn
    apply hx
    funext i
    have h₀ := hn i
    change E (x i)<ε at h₀
    exact (hζ₁ _ (h₀.trans_le (min_le_left _ _))).trans
      (hζ₂ _ (h₀.trans_le (min_le_right _ _))).symm
  refine (measure_mono hDiff).trans ?_
  have hb := measure_ginibreBridge_any_exit_le (ν n) (η n) hDom₁ hB
  rw [Fintype.card_fin] at hb
  refine hb.trans ((mul_le_mul' le_rfl hStep).trans ?_)
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hD₀)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = D*K*((L n:ℝ)*t n)*t n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htA (mul_nonneg hD₀ hK.le)) (ht n).le

set_option maxHeartbeats 10000000 in
theorem tendsto_measure_crossoverCompactFreeHeatLog_diff_zero (k : ℕ) (hk : 0<k)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (L : ℕ→ℕ) (A : ℝ)
    (hTotal : ∀ᶠ n in atTop,(L n:ℝ)*t n≤A)
    (ζ₁ ζ₂ : G[k]→M[k]) {ε₁ ε₂ : ℝ} (hε₁ : 0<ε₁) (hε₂ : 0<ε₂)
    (hζ₁ : ∀ u,ginibreAngularStepEnergy u<ε₁ → ζ₁ u=ginibreHermitianLogNear u.val)
    (hζ₂ : ∀ u,ginibreAngularStepEnergy u<ε₂ → ζ₂ u=ginibreHermitianLogNear u.val) :
    let η n := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k (t n))
    let ν n := Measure.pi (fun _ : Fin (L n) ↦ η n)
    Tendsto (fun n ↦ ν n {x | (ζ₁ ∘ x)≠(ζ₂ ∘ x)}) atTop (𝓝 0) := by
  intro η ν
  refine tendsto_measure_crossoverCompactHeatLog_diff_zero_of_step_domination
    k hk t ht ht₀ L A hTotal ν 1 zero_le_one ?_ ζ₁ ζ₂ hε₁ hε₂ hζ₁ hζ₂
  apply Eventually.of_forall
  intro n i
  let : IsProbabilityMeasure (η n) := isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
  rw [(measurePreserving_eval (fun _ : Fin (L n) ↦ η n) i).map_eq,ENNReal.ofReal_one,one_smul]

end NHBandPoisson
