module

public import NHBandPoisson.CrossoverConeRadialTransitionIdentification
public import NHBandPoisson.CrossoverConeBridgeTimeReflection
public import NHBandPoisson.CrossoverConeHeatBridgeKernel

/-! The analytic strict Weyl chamber bridge is the radial projection of
the actual positive-cone heat bridge with final state equal to the identity. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Unitary
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => CrossoverWeylChamber k

@[expose] def crossoverConeRadialReturnHeatDensity {k : ℕ} (T : ℝ) (y : V[k]) : ℝ≥0∞ :=
  (ENNReal.ofReal (crossoverConeRadialVolumeScale k))⁻¹ *
    ENNReal.ofReal (crossoverConeContinuousRadialHeatKernel T 0 y)

theorem measurable_crossoverConeRadialReturnHeatDensity (k : ℕ) (T : ℝ) :
    Measurable (crossoverConeRadialReturnHeatDensity (k := k) T) := by
  let K (p : V[k] × V[k]) := crossoverConeContinuousRadialHeatKernel T p.1 p.2
  let e (y : V[k]) : V[k] × V[k] := (0,y)
  have hK : Continuous K := continuous_crossoverConeContinuousRadialHeatKernel (k := k) T
  have he : Measurable e := measurable_const.prodMk measurable_id
  change Measurable (fun y : V[k] ↦ (ENNReal.ofReal (crossoverConeRadialVolumeScale k))⁻¹ *
    ENNReal.ofReal ((K ∘ e) y))
  exact measurable_const.mul ((hK.measurable.comp he).ennreal_ofReal)

theorem crossoverConeRadialReturnHeatDensity_zero (k : ℕ) (T : ℝ) :
    crossoverConeRadialReturnHeatDensity T (0:V[k+1]) = crossoverConeIdentityHeatDensity k T 1 := by
  unfold crossoverConeRadialReturnHeatDensity crossoverConeIdentityHeatDensity
  rw [crossoverConeSortedLogSpectrum_one]

theorem crossoverConeHeatTransitionDensity_to_identity_eq_radial {T : ℝ} (hT : 0<T)
    (k : ℕ) (P : P[k+1]) (hP : StrictMono (crossoverConeSortedLogSpectrum P.val)) :
    crossoverConeHeatTransitionDensity k T P 1 =
      crossoverConeRadialReturnHeatDensity T (crossoverConeChamberReadout (k+1) P.val).val := by
  obtain ⟨u,hu⟩ := exists_crossoverConeOrbitalReadout_chamber P.val P.property hP
  rw [crossoverConeHeatTransitionDensity_to_identity hT k P]
  exact (congrArg (crossoverConeIdentityHeatDensity k T) hu).symm.trans
    (crossoverConeIdentityHeatDensity_orbital hT k _ u)

private theorem measurable_crossoverConeWeylChamberBridgeWeight (k : ℕ) (S R : ℝ) :
    Measurable (uncurry (fun y z : Y[k+1] ↦ crossoverConeRadialReturnHeatDensity R z.val /
      crossoverConeRadialReturnHeatDensity (S+R) y.val)) :=
  ((measurable_crossoverConeRadialReturnHeatDensity (k+1) R).comp
    (measurable_subtype_coe.comp measurable_snd)).div
    ((measurable_crossoverConeRadialReturnHeatDensity (k+1) (S+R)).comp
      (measurable_subtype_coe.comp measurable_fst))

def crossoverConeWeylChamberBridgeKernel (k : ℕ) {S : ℝ} (hS : 0<S) (R : ℝ) :
    Kernel Y[k+1] Y[k+1] :=
  letI := isMarkovKernel_crossoverConeWeylChamberKernel (k+1) hS
  (crossoverConeWeylChamberKernel (k+1) S).withDensity (fun y z ↦
    crossoverConeRadialReturnHeatDensity R z.val / crossoverConeRadialReturnHeatDensity (S+R) y.val)

theorem crossoverConeWeylChamberBridgeKernel_apply (k : ℕ) {S : ℝ} (hS : 0<S) (R : ℝ)
    (y : Y[k+1]) :
    crossoverConeWeylChamberBridgeKernel k hS R y =
      (crossoverConeWeylChamberKernel (k+1) S y).withDensity (fun z ↦
        crossoverConeRadialReturnHeatDensity R z.val / crossoverConeRadialReturnHeatDensity (S+R) y.val) := by
  have hMarkov := isMarkovKernel_crossoverConeWeylChamberKernel (k+1) hS
  exact Kernel.withDensity_apply _ (measurable_crossoverConeWeylChamberBridgeWeight k S R) y

@[expose] def crossoverConePositiveChamberReadout (k : ℕ) (P : P[k+1]) : Y[k+1] :=
  crossoverConeChamberReadout (k+1) P.val

theorem measurable_crossoverConePositiveChamberReadout (k : ℕ) :
    Measurable (crossoverConePositiveChamberReadout k) :=
  (measurable_crossoverConeChamberReadout (k+1)).comp measurable_subtype_coe

theorem map_crossoverFreeWeylConeKernel_positiveChamberReadout (k : ℕ) (T : ℝ) (P : P[k+1]) :
    (crossoverFreeWeylConeKernel T k P).map (crossoverConePositiveChamberReadout k) =
      crossoverFreeWeylConeChamberKernel k T P := by
  rw [crossoverFreeWeylConeChamberKernel_apply,
    Measure.map_map (measurable_crossoverConeChamberReadout (k+1)) measurable_subtype_coe]
  rfl

set_option maxHeartbeats 1700000 in
theorem map_crossoverConeHeatBridgeKernel_positiveChamberReadout {S R : ℝ}
    (hS : 0<S) (hR : 0<R) (k : ℕ) (P : P[k+1])
    (hP : StrictMono (crossoverConeSortedLogSpectrum P.val)) :
    let I := crossoverConeDiagonalState (0:V[k+1])
    (crossoverConeHeatBridgeKernel k S R I P).map (crossoverConePositiveChamberReadout k) =
      crossoverConeWeylChamberBridgeKernel k hS R (crossoverConePositiveChamberReadout k P) := by
  intro I
  let A := crossoverConePositiveChamberReadout k
  let μ := crossoverFreeWeylConeKernel S k P
  let w (Q : P[k+1]) := crossoverConeHeatTransitionDensity k R Q I.val /
    crossoverConeHeatTransitionDensity k (S+R) P I.val
  let f (z : Y[k+1]) := crossoverConeRadialReturnHeatDensity R z.val /
    crossoverConeRadialReturnHeatDensity (S+R) (A P).val
  have hA : Measurable A := measurable_crossoverConePositiveChamberReadout k
  have hf : Measurable f := ((measurable_crossoverConeRadialReturnHeatDensity (k+1) R).comp
    measurable_subtype_coe).div measurable_const
  have hI : I.val = 1 := by
    unfold I crossoverConeDiagonalState
    simp only [Pi.zero_apply,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one]
  have hW : w =ᵐ[μ] fun Q ↦ f (A Q) := by
    filter_upwards [ae_crossoverFreeWeylConeKernel_strictLogSpectrum hS k P] with Q hQ
    unfold w f
    rw [hI,crossoverConeHeatTransitionDensity_to_identity_eq_radial hR k Q hQ,
      crossoverConeHeatTransitionDensity_to_identity_eq_radial (add_pos hS hR) k P hP]
    rfl
  rw [crossoverConeHeatBridgeKernel_apply,crossoverConeWeylChamberBridgeKernel_apply]
  change (μ.withDensity w).map A = _
  rw [withDensity_congr_ae hW,map_withDensity_comp_measurable μ hA hf,
    map_crossoverFreeWeylConeKernel_positiveChamberReadout,
    crossoverFreeWeylConeChamberKernel_eq_heat_of_strictLogSpectrum hS k P hP]
  rfl

theorem isMarkovKernel_crossoverConeWeylChamberBridgeKernel {S R : ℝ}
    (hS : 0<S) (hR : 0<R) (k : ℕ) : IsMarkovKernel (crossoverConeWeylChamberBridgeKernel k hS R) := by
  refine ⟨fun y ↦ ?_⟩
  let P := crossoverConeDiagonalState y.val
  let I := crossoverConeDiagonalState (0:V[k+1])
  have hP : crossoverConeSortedLogSpectrum P.val = y.val :=
    crossoverConeSortedLogSpectrum_diagonal y.property
  have hStrict : StrictMono (crossoverConeSortedLogSpectrum P.val) := hP ▸ y.property
  have hY : crossoverConePositiveChamberReadout k P = y := by
    apply Subtype.ext
    unfold crossoverConePositiveChamberReadout
    rw [crossoverConeChamberReadout_val hStrict,hP]
  have hMap := map_crossoverConeHeatBridgeKernel_positiveChamberReadout hS hR k P hStrict
  change (crossoverConeHeatBridgeKernel k S R I P).map (crossoverConePositiveChamberReadout k) =
    crossoverConeWeylChamberBridgeKernel k hS R (crossoverConePositiveChamberReadout k P) at hMap
  rw [hY] at hMap
  have hM := isMarkovKernel_crossoverConeHeatBridgeKernel hS hR k I
  rw [← hMap]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_crossoverConePositiveChamberReadout k).aemeasurable).mpr inferInstance

end NHBandPoisson
