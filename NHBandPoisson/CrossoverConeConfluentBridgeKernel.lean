module

public import NHBandPoisson.CrossoverConeAllStartRadialIdentification
public import NHBandPoisson.CrossoverConeRadialBridgeSemigroup

/-! The bridge toward the identity has an exact radial transition
even from starting matrices with repeated log eigenvalues. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => CrossoverWeylChamber k

theorem crossoverConeHeatTransitionDensity_to_identity_eq_sortedRadial {T : ℝ} (hT : 0<T)
    (k : ℕ) (P : P[k+1]) :
    crossoverConeHeatTransitionDensity k T P 1 =
      crossoverConeRadialReturnHeatDensity T (crossoverConeSortedLogSpectrum P.val) := by
  rw [crossoverConeHeatTransitionDensity_to_identity hT k P]
  rfl

def crossoverConeWeylChamberConfluentBridgeKernel (k : ℕ) (S R : ℝ) : Kernel V[k+1] Y[k+1] :=
  (crossoverConeWeylChamberConfluentKernel k S).withDensity (fun x z ↦
    crossoverConeRadialReturnHeatDensity R z.val / crossoverConeRadialReturnHeatDensity (S+R) x)

theorem crossoverConeWeylChamberConfluentBridgeKernel_apply (k : ℕ) (S R : ℝ) (x : V[k+1]) :
    crossoverConeWeylChamberConfluentBridgeKernel k S R x =
      (crossoverConeWeylChamberConfluentKernel k S x).withDensity (fun y ↦
        crossoverConeRadialReturnHeatDensity R y.val / crossoverConeRadialReturnHeatDensity (S+R) x) := by
  have hW : Measurable (uncurry (fun (x : V[k+1]) (z : Y[k+1]) ↦
      crossoverConeRadialReturnHeatDensity R z.val / crossoverConeRadialReturnHeatDensity (S+R) x)) :=
    ((measurable_crossoverConeRadialReturnHeatDensity (k+1) R).comp
      (measurable_subtype_coe.comp measurable_snd)).div
      ((measurable_crossoverConeRadialReturnHeatDensity (k+1) (S+R)).comp measurable_fst)
  exact Kernel.withDensity_apply _ hW x

theorem crossoverConeWeylChamberConfluentBridgeKernel_of_strict {S R : ℝ} (hS : 0<S)
    (k : ℕ) (x : Y[k+1]) :
    crossoverConeWeylChamberConfluentBridgeKernel k S R x.val =
      crossoverConeWeylChamberBridgeKernel k hS R x := by
  rw [crossoverConeWeylChamberConfluentBridgeKernel_apply,crossoverConeWeylChamberBridgeKernel_apply,
    crossoverConeWeylChamberConfluentKernel_of_strict hS k x]

theorem crossoverConeWeylChamberConfluentBridgeKernel_zero {S R : ℝ} (hS : 0<S)
    (k : ℕ) :
    crossoverConeWeylChamberConfluentBridgeKernel k S R 0 =
      (crossoverConeIdentityWeylChamberLaw (k := k+1) hS : Measure Y[k+1]).withDensity
        (fun y ↦ crossoverConeRadialReturnHeatDensity R y.val / crossoverConeRadialReturnHeatDensity (S+R) (0:V[k+1])) := by
  rw [crossoverConeWeylChamberConfluentBridgeKernel_apply,crossoverConeWeylChamberConfluentKernel_zero hS k]

set_option maxHeartbeats 1800000 in
theorem map_crossoverConeHeatBridgeKernel_positiveChamberReadout_confluent {S R : ℝ}
    (hS : 0<S) (hR : 0<R) (k : ℕ) (P : P[k+1]) :
    let I := crossoverConeDiagonalState (0:V[k+1])
    (crossoverConeHeatBridgeKernel k S R I P).map (crossoverConePositiveChamberReadout k) =
      crossoverConeWeylChamberConfluentBridgeKernel k S R (crossoverConeSortedLogSpectrum P.val) := by
  intro I
  let A := crossoverConePositiveChamberReadout k
  let μ := crossoverFreeWeylConeKernel S k P
  let w (Q : P[k+1]) := crossoverConeHeatTransitionDensity k R Q I.val /
    crossoverConeHeatTransitionDensity k (S+R) P I.val
  let f (z : Y[k+1]) := crossoverConeRadialReturnHeatDensity R z.val /
    crossoverConeRadialReturnHeatDensity (S+R) (crossoverConeSortedLogSpectrum P.val)
  have hA : Measurable A := measurable_crossoverConePositiveChamberReadout k
  have hf : Measurable f := ((measurable_crossoverConeRadialReturnHeatDensity (k+1) R).comp
    measurable_subtype_coe).div measurable_const
  have hI : I.val = 1 := by
    unfold I crossoverConeDiagonalState
    simp only [Pi.zero_apply,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one]
  have hW : w =ᵐ[μ] fun Q ↦ f (A Q) := by
    filter_upwards [ae_crossoverFreeWeylConeKernel_strictLogSpectrum hS k P] with Q hQ
    unfold w f A crossoverConePositiveChamberReadout
    rw [hI,crossoverConeHeatTransitionDensity_to_identity_eq_sortedRadial hR k Q,
      crossoverConeHeatTransitionDensity_to_identity_eq_sortedRadial (add_pos hS hR) k P,
      crossoverConeChamberReadout_val hQ]
  rw [crossoverConeHeatBridgeKernel_apply,crossoverConeWeylChamberConfluentBridgeKernel_apply]
  change (μ.withDensity w).map A = _
  rw [withDensity_congr_ae hW,map_withDensity_comp_measurable μ hA hf,
    map_crossoverFreeWeylConeKernel_positiveChamberReadout,crossoverFreeWeylConeChamberKernel_eq_confluent hS k]

theorem isProbabilityMeasure_crossoverConeWeylChamberConfluentBridgeKernel_sortedLogSpectrum
    {S R : ℝ} (hS : 0<S) (hR : 0<R) (k : ℕ) (P : P[k+1]) :
    IsProbabilityMeasure
      (crossoverConeWeylChamberConfluentBridgeKernel k S R (crossoverConeSortedLogSpectrum P.val)) := by
  let I := crossoverConeDiagonalState (0:V[k+1])
  have hI := isMarkovKernel_crossoverConeHeatBridgeKernel hS hR k I
  rw [← map_crossoverConeHeatBridgeKernel_positiveChamberReadout_confluent hS hR k P]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_crossoverConePositiveChamberReadout k).aemeasurable).mpr inferInstance

theorem crossoverConeSortedLogSpectrum_diagonal_of_monotone_continuity {k : ℕ} {x : V[k]}
    (hx : Monotone x) :
    crossoverConeSortedLogSpectrum (crossoverConeDiagonalState x).val = x := by
  let e (n : ℕ) : ℝ := 1/(n+1)
  let y (n : ℕ) (i : Fin k) := x i + e n*(i.val:ℝ)
  have hy (n : ℕ) : StrictMono (y n) := by
    intro i j hij
    have he : 0<e n := by unfold e; positivity
    have hc : (i.val:ℝ)<(j.val:ℝ) := by exact_mod_cast Fin.lt_def.mp hij
    exact add_lt_add_of_le_of_lt (hx hij.le) (mul_lt_mul_of_pos_left hc he)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hyLim : Tendsto y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [zero_mul,add_zero] using (tendsto_const_nhds (x := x i)).add (he.mul_const (i.val:ℝ))
  have h := (((continuous_crossoverConeSortedLogSpectrum k).comp
    (continuous_crossoverConeDiagonalState k)).tendsto x).comp hyLim
  change Tendsto (fun n ↦ crossoverConeSortedLogSpectrum (crossoverConeDiagonalState (y n)).val)
    atTop (𝓝 (crossoverConeSortedLogSpectrum (crossoverConeDiagonalState x).val)) at h
  have hSeq : (fun n ↦ crossoverConeSortedLogSpectrum (crossoverConeDiagonalState (y n)).val) = y :=
    funext (fun n ↦ crossoverConeSortedLogSpectrum_diagonal (hy n))
  rw [hSeq] at h
  exact tendsto_nhds_unique h hyLim

theorem isProbabilityMeasure_crossoverConeWeylChamberConfluentBridgeKernel_of_monotone
    {S R : ℝ} (hS : 0<S) (hR : 0<R) (k : ℕ) (x : V[k+1]) (hx : Monotone x) :
    IsProbabilityMeasure (crossoverConeWeylChamberConfluentBridgeKernel k S R x) := by
  have h := isProbabilityMeasure_crossoverConeWeylChamberConfluentBridgeKernel_sortedLogSpectrum
    hS hR k (crossoverConeDiagonalState x)
  rwa [crossoverConeSortedLogSpectrum_diagonal_of_monotone_continuity hx] at h

set_option maxHeartbeats 1400000 in
theorem bind_crossoverConeWeylChamberConfluentBridgeKernel_of_monotone {S R U : ℝ}
    (hS : 0<S) (hR : 0<R) (hU : 0<U) (k : ℕ) (x : V[k+1]) (hx : Monotone x) :
    (crossoverConeWeylChamberConfluentBridgeKernel k S (R+U) x).bind
        (crossoverConeWeylChamberBridgeKernel k hR U) =
      crossoverConeWeylChamberConfluentBridgeKernel k (S+R) U x := by
  let P := crossoverConeDiagonalState x
  let I := crossoverConeDiagonalState (0:V[k+1])
  let C := crossoverConePositiveChamberReadout k
  have hX : crossoverConeSortedLogSpectrum P.val = x :=
    crossoverConeSortedLogSpectrum_diagonal_of_monotone_continuity hx
  have h := map_crossoverConeHeatBridgeKernel_comp_positiveChamberReadout hS hR hU k P
  change ((crossoverConeHeatBridgeKernel k R U I ∘ₖ crossoverConeHeatBridgeKernel k S (R+U) I) P).map C =
    ((crossoverConeHeatBridgeKernel k S (R+U) I P).map C).bind
      (crossoverConeWeylChamberBridgeKernel k hR U) at h
  rw [crossoverConeHeatBridgeKernel_semigroup hS hR hU k I,
    map_crossoverConeHeatBridgeKernel_positiveChamberReadout_confluent (add_pos hS hR) hU k P,
    map_crossoverConeHeatBridgeKernel_positiveChamberReadout_confluent hS (add_pos hR hU) k P,hX] at h
  exact h.symm

end NHBandPoisson
