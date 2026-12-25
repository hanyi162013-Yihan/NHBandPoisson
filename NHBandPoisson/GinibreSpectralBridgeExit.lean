module

public import NHBandPoisson.GinibreHeatStepEstimates
public import NHBandPoisson.GinibreBridgeOneStep

/-! One-step marginal domination turns the exponential heat exit
estimate into a uniform bound for all increments of the bridge. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "U[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

theorem ginibreSpectralHeatKernel_one_toReal (k : ℕ) (t : ℝ) (ht : 0<t) :
    (ginibreSpectralHeatKernel k t (1:U[k])).toReal=ginibreUnitarySpectralHeatPeak k t := by
  rw [ginibreSpectralHeatKernel_one t ht,
    ENNReal.toReal_ofReal (ginibreUnitarySpectralHeatPeak_pos k t ht).le]

theorem exists_ginibreSpectralHeatBridge_step_bound (k : ℕ) :
    ∃ T D : ℝ, 0<T ∧ 0<D ∧ ∀ (τ : ℝ), 0<τ → ∀ n : ℕ, 1≤n →
      (n+1:ℝ)*τ≤T → ∀ i : Fin (n+1),
      (ginibreSpectralHeatBridge k τ n).map (Function.eval i) ≤
        ENNReal.ofReal D • (H[k]).withDensity (ginibreSpectralHeatKernel k τ) := by
  obtain ⟨T,c,C,hT,hc,hC,hPeak⟩ := exists_ginibreUnitarySpectralHeatPeak_short_time k
  let q := (k:ℝ)^2/2
  refine ⟨T,(C/c)*3^q,hT,by positivity,fun τ hτ n hn hSmall i ↦ ?_⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
  subst n
  let r := (m+1:ℝ)*τ
  let t := ((1+m:ℕ)+1:ℝ)*τ
  have hr : 0<r := by unfold r; positivity
  have ht : 0<t := by unfold t; positivity
  have hrt : r≤t := by
    unfold r t
    push_cast
    gcongr
    linarith
  unfold ginibreSpectralHeatBridge
  apply map_ginibreNormalizedUnitaryBridge_step_le_of_peak k (ginibreSpectralHeatKernel k)
    (measurable_ginibreSpectralHeatKernel k) (ginibreKernelConvolutionSemigroup_spectralHeat k)
    ginibreSpectralHeatKernel_inv (fun s _ g ↦ ginibreSpectralHeatKernel_ne_top k s g)
    hτ (show 0≤q by positivity) hc hC.le m _ _ (isProbabilityMeasure_ginibreSpectralHeatStep k τ hτ) i
  · rw [ginibreSpectralHeatKernel_one_toReal k r hr]
    exact (hPeak r hr (hrt.trans hSmall)).2
  · rw [ginibreSpectralHeatKernel_one_toReal k t ht]
    exact (hPeak t ht hSmall).1

theorem exists_ginibreSpectralHeatBridge_exit_bound (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ T C b : ℝ, 0<T ∧ 0<C ∧ 0<b ∧ ∀ (τ : ℝ), 0<τ → ∀ n : ℕ, 1≤n →
      (n+1:ℝ)*τ≤T →
      ginibreSpectralHeatBridge k τ n {x | ∃ i : Fin (n+1), ε≤ginibreAngularStepEnergy (x i)} ≤
        ENNReal.ofReal (C*(n+1:ℝ)*Real.exp (-b/τ)) := by
  obtain ⟨T,D,hT,hD,hDom⟩ := exists_ginibreSpectralHeatBridge_step_bound k
  obtain ⟨S,C,b,hS,hC,hb,hExit⟩ := exists_ginibreSpectralHeatStep_exit_bound k ε hε
  refine ⟨min T S,D*C,b,lt_min hT hS,by positivity,hb,fun τ hτ n hn hSmall ↦ ?_⟩
  let ν := ginibreSpectralHeatBridge k τ n
  let η := (H[k]).withDensity (ginibreSpectralHeatKernel k τ)
  let A : Set U[k] := {u | ginibreAngularStepEnergy u<ε}
  have hA : MeasurableSet A := measurableSet_lt measurable_ginibreAngularStepEnergy measurable_const
  have hSτ : τ≤S := by
    have hN : (1:ℝ)≤(n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hN hτ.le).trans (hSmall.trans (min_le_right T S))
  have h := measure_ginibreBridge_any_exit_le ν η
    (hDom τ hτ n hn (hSmall.trans (min_le_left T S))) hA
  have hExit' : η Aᶜ≤ENNReal.ofReal (C*Real.exp (-b/τ)) := by
    have h : Aᶜ={u : U[k] | ε≤ginibreAngularStepEnergy u} := by
      ext u
      change (¬ginibreAngularStepEnergy u<ε) ↔ ε≤ginibreAngularStepEnergy u
      exact not_lt
    rw [h]
    exact hExit τ hτ hSτ
  have hS' : {x : Fin (n+1) → U[k] | ∃ i, ε≤ginibreAngularStepEnergy (x i)} =
      {x | ∃ i, x i∉A} := by ext x; simp [A,not_lt]
  rw [hS']
  calc
    _ ≤ (Fintype.card (Fin (n+1)):ℝ≥0∞)*ENNReal.ofReal D*η Aᶜ := h
    _ ≤ (Fintype.card (Fin (n+1)):ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (C*Real.exp (-b/τ)) :=
      mul_le_mul' le_rfl hExit'
    _ = _ := by
      rw [Fintype.card_fin,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity : 0≤((n+1:ℕ):ℝ)),
        ← ENNReal.ofReal_mul (by positivity : 0≤((n+1:ℕ):ℝ)*D)]
      congr 1
      push_cast
      ring

end NHBandPoisson
