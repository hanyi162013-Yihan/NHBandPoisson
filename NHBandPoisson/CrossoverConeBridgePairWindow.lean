module

public import NHBandPoisson.CrossoverConeFreePathThreeTimeHeat
public import NHBandPoisson.CrossoverConeBridgeTimeSlice

/-! The two-point free path readout conditioned on a terminal window
is a heat-density mixture over the free pair law. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Q[" k "]" => C(unitInterval,M[k])

@[expose] def crossoverConeFreePairMeasure (k : ℕ) (S R : ℝ) : Measure (P[k+1] × P[k+1]) :=
  crossoverFreeWeylConeKernel S k (crossoverConeDiagonalState (0:V[k+1])) ⊗ₘ
    crossoverFreeWeylConeKernel R k

instance (k : ℕ) (S R : ℝ) : IsProbabilityMeasure (crossoverConeFreePairMeasure k S R) :=
  ⟨by unfold crossoverConeFreePairMeasure; rw [Measure.compProd_apply_univ,measure_univ]⟩

private theorem ae_crossoverFreeWeylConePathLaw_posDef {T : ℝ} (hT : 0<T) (k : ℕ) (t : unitInterval) :
    ∀ᵐ p ∂(crossoverFreeWeylConePathLaw hT k : Measure Q[k+1]), (p t).PosDef := by
  unfold crossoverFreeWeylConePathLaw
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (continuous_crossoverCholeskyConeReadout (k+1)).measurable.aemeasurable
    ((measurableSet_crossoverPositiveCone (k+1)).preimage (continuous_eval_const t).measurable)).mpr
  exact Eventually.of_forall fun x ↦ posDef_crossoverCholeskyConeReadout (k+1) x t

@[expose] def crossoverConeBridgePairObservable (k : ℕ) (S R U T : ℝ)
    (f : M[k+1] × M[k+1] → ℝ≥0∞) (A : M[k+1]) : ℝ≥0∞ :=
  (∫⁻ p, crossoverConeHeatTransitionDensity k U p.2 A * f (p.1.val,p.2.val)
    ∂crossoverConeFreePairMeasure k S R) / crossoverConeIdentityHeatDensity k T A

theorem measurable_crossoverConeBridgePairIntegrand (k : ℕ) (U : ℝ)
    (f : M[k+1] × M[k+1] → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun p : (P[k+1] × P[k+1]) × M[k+1] ↦
      crossoverConeHeatTransitionDensity k U p.1.2 p.2 * f (p.1.1.val,p.1.2.val)) := by
  let e (p : (P[k+1] × P[k+1]) × M[k+1]) := (p.1.2,p.2)
  have he : Measurable e := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  let H (p : P[k+1] × M[k+1]) := crossoverConeHeatTransitionDensity k U p.1 p.2
  have hH : Measurable H := measurable_crossoverConeHeatTransitionDensity_joint k U
  let g (p : (P[k+1] × P[k+1]) × M[k+1]) := f (p.1.1.val,p.1.2.val)
  have hg : Measurable g := (hf.comp (measurable_subtype_coe.prodMap measurable_subtype_coe)).comp measurable_fst
  change Measurable (fun p ↦ (H ∘ e) p * g p)
  exact (hH.comp he).mul hg

theorem measurable_crossoverConeBridgePairObservable (k : ℕ) (S R U T : ℝ)
    (f : M[k+1] × M[k+1] → ℝ≥0∞) (hf : Measurable f) :
    Measurable (crossoverConeBridgePairObservable k S R U T f) :=
  ((measurable_crossoverConeBridgePairIntegrand k U f hf).lintegral_prod_left'
    (μ := crossoverConeFreePairMeasure k S R)).div (measurable_crossoverConeIdentityHeatDensity k T)

set_option maxHeartbeats 3800000 in
theorem lintegral_crossoverFreeWeylConePathLaw_pair_terminalWindow_heat {T : ℝ} (hT : 0<T)
    (k : ℕ) (u w : unitInterval) (hu₀ : 0<u) (huw : u<w) (hw : w<1)
    (f : M[k+1] × M[k+1] → ℝ≥0∞) (hf : Measurable f) (W : Set M[k+1]) (hW : MeasurableSet W) :
    let S := T*((u:ℝ)-0)
    let R := T*((w:ℝ)-(u:ℝ))
    let U := T*(1-(w:ℝ))
    let E := (fun p : Q[k+1] ↦ p 1) ⁻¹' W
    (∫⁻ p in E, f (p u,p w) ∂(crossoverFreeWeylConePathLaw hT k : Measure Q[k+1])) =
      ∫⁻ Q in W, crossoverConeBridgePairObservable k S R U T f Q
        ∂(crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]) := by
  intro S R U E
  let μ₀ := (crossoverFreeWeylConePathLaw hT k : Measure Q[k+1])
  let μ := crossoverConeFreePairMeasure k S R
  let ρ := (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])
  let ν := crossoverConeInvariantVolume k
  let D := crossoverConeIdentityHeatDensity k T
  let hU : 0<U := mul_pos hT (sub_pos.mpr hw)
  let J (p : M[k+1] × M[k+1]) (A : M[k+1]) := W.indicator (fun _ ↦ f p) A
  let g (p : P[k+1] × P[k+1] × P[k+1]) := J (p.1.val,p.2.1.val) p.2.2.val
  let K (p : (P[k+1] × P[k+1]) × M[k+1]) :=
    crossoverConeHeatTransitionDensity k U p.1.2 p.2 * J (p.1.1.val,p.1.2.val) p.2
  have hE : MeasurableSet E := hW.preimage (continuous_eval_const (1:unitInterval)).measurable
  have hJ : Measurable (uncurry J) := (hf.comp measurable_fst).indicator (hW.preimage measurable_snd)
  have hg : Measurable g := hJ.comp
    (((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))).prodMk
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)))
  have hK : Measurable K := by
    have h := (measurable_crossoverConeBridgePairIntegrand k U f hf).indicator (hW.preimage measurable_snd)
    convert h using 1
    funext p
    unfold K J
    by_cases h : p.2∈W <;> simp [h]
  have hD : Measurable D := measurable_crossoverConeIdentityHeatDensity k T
  have hρ : ρ = ν.withDensity D := by
    unfold ρ ν D
    rw [crossoverFreeWeylConeTerminalLaw_eq_identityHeatOrbitalLaw hT k]
    exact crossoverConeIdentityHeatOrbitalLaw_eq_withDensity hT k
  have hSwap : Measurable (fun p : (P[k+1] × P[k+1]) × M[k+1] ↦ K p / D p.2) :=
    hK.div (hD.comp measurable_snd)
  have h0 : (∫⁻ p in E, f (p u,p w) ∂μ₀) =
      ∫⁻ p : Q[k+1], g (crossoverPositiveConeLift (p u),crossoverPositiveConeLift (p w),
        crossoverPositiveConeLift (p 1)) ∂μ₀ := by
    rw [← lintegral_indicator hE]
    apply lintegral_congr_ae
    filter_upwards [ae_crossoverFreeWeylConePathLaw_posDef hT k u,
      ae_crossoverFreeWeylConePathLaw_posDef hT k w,
      ae_crossoverFreeWeylConePathLaw_posDef hT k 1] with p h₁ h₂ h₃
    unfold g J
    rw [crossoverPositiveConeLift_val h₁,crossoverPositiveConeLift_val h₂,
      crossoverPositiveConeLift_val h₃]
    rfl
  rw [h0,lintegral_crossoverFreeWeylConePathLaw_threeTimes_terminal hT k u w hu₀ huw hw g hg]
  have hHeat (p : P[k+1] × P[k+1]) :
      (∫⁻ Z, g (p.1,p.2,Z) ∂crossoverFreeWeylConeKernel U k p.2) =
      ∫⁻ A, K (p,A) ∂ν := by
    let G (A : M[k+1]) := J (p.1.val,p.2.val) A
    have hG : Measurable G := hJ.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ Z, G Z.val ∂crossoverFreeWeylConeKernel U k p.2) = _
    rw [← lintegral_map hG measurable_subtype_coe,
      map_val_crossoverFreeWeylConeKernel_eq_heatTransitionDensity hU k p.2,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_crossoverConeHeatTransitionDensity k U p.2) hG]
    rfl
  have hReweight (p : P[k+1] × P[k+1]) :
      (∫⁻ A, K (p,A) ∂ν) = ∫⁻ A, K (p,A)/D A ∂ρ := by
    have hMeas : Measurable (fun A ↦ K (p,A)/D A) := hSwap.comp (measurable_const.prodMk measurable_id)
    rw [hρ,lintegral_withDensity_eq_lintegral_mul _ hD hMeas]
    apply lintegral_congr
    intro A
    change K (p,A) = D A * (K (p,A)/D A)
    symm
    rw [ENNReal.div_eq_inv_mul,← mul_assoc,
      ENNReal.mul_inv_cancel (crossoverConeIdentityHeatDensity_pos hT k A).ne'
        (crossoverConeIdentityHeatDensity_ne_top hT k A),one_mul]
  have hTransition (P Q : P[k+1]) :
      (∫⁻ Z, g (P,Q,Z) ∂crossoverFreeWeylConeKernel U k Q) =
        ∫⁻ A, K ((P,Q),A)/D A ∂ρ := (hHeat (P,Q)).trans (hReweight (P,Q))
  change (∫⁻ P, ∫⁻ Q, ∫⁻ Z, g (P,Q,Z) ∂crossoverFreeWeylConeKernel U k Q
    ∂crossoverFreeWeylConeKernel R k P
    ∂crossoverFreeWeylConeKernel S k (crossoverConeDiagonalState (0:V[k+1]))) = _
  simp_rw [hTransition]
  rw [← Measure.lintegral_compProd (hSwap.lintegral_prod_right' (ν := ρ))]
  change (∫⁻ p, ∫⁻ A, K (p,A)/D A ∂ρ ∂μ) = _
  calc
    _ = ∫⁻ A, ∫⁻ p, K (p,A)/D A ∂μ ∂ρ :=
      lintegral_lintegral_swap (f := fun p A ↦ K (p,A)/D A) hSwap.aemeasurable
    _ = _ := by
      rw [← lintegral_indicator hW]
      apply lintegral_congr
      intro A
      by_cases hA : A∈W
      · rw [Set.indicator_of_mem hA]
        simp only [K,J,Set.indicator_of_mem hA,crossoverConeBridgePairObservable,ENNReal.div_eq_inv_mul]
        let Z (p : P[k+1] × P[k+1]) := crossoverConeHeatTransitionDensity k U p.2 A * f (p.1.val,p.2.val)
        let e (p : P[k+1] × P[k+1]) := (p,A)
        have he : Measurable e := measurable_id.prodMk measurable_const
        let F (p : (P[k+1] × P[k+1]) × M[k+1]) :=
          crossoverConeHeatTransitionDensity k U p.1.2 p.2 * f (p.1.1.val,p.1.2.val)
        have hF : Measurable F := measurable_crossoverConeBridgePairIntegrand k U f hf
        have hZ : Measurable Z := by
          change Measurable (F ∘ e)
          exact hF.comp he
        exact lintegral_const_mul _ hZ
      · simp only [K,J,Set.indicator_of_notMem hA,mul_zero,ENNReal.zero_div,lintegral_zero]

end NHBandPoisson
