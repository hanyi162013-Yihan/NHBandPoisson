module

public import NHBandPoisson.CrossoverConeWeylOrbitReconstruction
public import NHBandPoisson.CrossoverConeWeylGeneratorComparison
public import NHBandPoisson.CrossoverConeHeatBridgeReduction

/-! Angular invariance and the chamber law give a finite-time
identification criterion for the free cone law at the identity. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Unitary
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => Fin k → ℝ
local notation "U[" k "]" => ComplexUnitary (Fin k)

theorem ae_crossoverConeIdentityRadialHeatLaw_injective (k : ℕ) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ x ∂(crossoverConeIdentityRadialHeatLaw (k := k) hT : Measure X[k]), Injective x := by
  let A := {x : X[k] | ¬Injective x}
  have hA : MeasurableSet A := (measurableSet_crossoverWeylInjectiveSpectra k).compl
  rw [ae_iff]
  change ((Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))).withDensity
    (fun x ↦ ENNReal.ofReal (crossoverConeIdentityRadialHeatDensity T x))) A = 0
  rw [withDensity_apply _ hA]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem hA] with x hx
  simp only [crossoverConeIdentityRadialHeatDensity,
    crossoverConeWeylDenominator_eq_zero_of_not_injective (show ¬Injective x from hx),
    zero_pow (by decide : 2 ≠ 0),mul_zero,ENNReal.ofReal_zero,Pi.zero_apply]

theorem ae_crossoverConeIdentityHeatOrbitalLaw_strictLogSpectrum (k : ℕ) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ Q ∂(crossoverConeIdentityHeatOrbitalLaw k hT : Measure M[k]), StrictMono (crossoverConeSortedLogSpectrum Q) := by
  let μ := (crossoverConeIdentityRadialHeatLaw (k := k) hT : Measure X[k])
  let ν := complexUnitaryHaar (Fin k)
  let R := crossoverConeOrbitalReadout k
  have hR : Measurable R := (continuous_crossoverConeOrbitalReadout k).measurable
  have hP : MeasurableSet {Q : M[k] | StrictMono (crossoverConeSortedLogSpectrum Q)} :=
    (measurable_crossoverConeSortedLogSpectrum k) (measurableSet_crossoverWeylChamber k)
  change ∀ᵐ Q ∂(μ.prod ν).map R, StrictMono (crossoverConeSortedLogSpectrum Q)
  rw [ae_map_iff hR.aemeasurable hP]
  have hS : MeasurableSet {p : X[k] × U[k] | StrictMono (crossoverConeSortedLogSpectrum (R p))} :=
    ((measurable_crossoverConeSortedLogSpectrum k).comp hR) (measurableSet_crossoverWeylChamber k)
  rw [Measure.ae_prod_iff_ae_ae hS]
  filter_upwards [ae_crossoverConeIdentityRadialHeatLaw_injective k hT] with x hx
  exact ae_of_all _ fun u ↦ by
    change StrictMono (crossoverConeSortedLogSpectrum
      (ginibreHermitianOrbitalMatrix (fun i ↦ Real.exp (x i)) u))
    rw [crossoverConeSortedLogSpectrum_orbital,crossoverWeylChamberSpectrum_eq_tupleSort hx]
    exact (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)

theorem map_crossoverConeIdentityHeatOrbitalLaw_unitary (k : ℕ) {T : ℝ} (hT : 0 < T) (u : U[k]) :
    (crossoverConeIdentityHeatOrbitalLaw k hT : Measure M[k]).map (fun Q ↦ (u.val*Q)*u.valᴴ) =
      (crossoverConeIdentityHeatOrbitalLaw k hT : Measure M[k]) := by
  let μ := (crossoverConeIdentityRadialHeatLaw (k := k) hT : Measure X[k])
  let ν := complexUnitaryHaar (Fin k)
  let R := crossoverConeOrbitalReadout k
  let A (Q : M[k]) := (u.val*Q)*u.valᴴ
  let L (v : U[k]) := u*v
  let F := Prod.map (id : X[k] → X[k]) L
  have hR : Measurable R := (continuous_crossoverConeOrbitalReadout k).measurable
  have hA : Measurable A := ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hL : MeasurePreserving L ν ν := measurePreserving_mul_left ν u
  have hF : Measurable F := measurable_id.prodMap hL.measurable
  have hEq : A ∘ R = R ∘ F := funext fun p ↦ crossoverConeUnitary_congruence_orbitalReadout p.1 u p.2
  change ((μ.prod ν).map R).map A = (μ.prod ν).map R
  rw [Measure.map_map hA hR,hEq,← Measure.map_map hR hF,
    ← Measure.map_prod_map μ ν measurable_id hL.measurable,Measure.map_id,hL.map_eq]

theorem map_crossoverConeIdentityHeatOrbitalLaw_chamber (k : ℕ) {T : ℝ} (hT : 0 < T) :
    (crossoverConeIdentityHeatOrbitalLaw k hT : Measure M[k]).map (crossoverConeChamberReadout k) =
      (crossoverConeIdentityWeylChamberLaw (k := k) hT : Measure (CrossoverWeylChamber k)) := by
  let μ := (crossoverConeIdentityRadialHeatLaw (k := k) hT : Measure X[k])
  let ν := complexUnitaryHaar (Fin k)
  let R := crossoverConeOrbitalReadout k
  let A := crossoverConeChamberReadout k
  let S := crossoverWeylChamberSort k
  have hR : Measurable R := (continuous_crossoverConeOrbitalReadout k).measurable
  have hA : Measurable A := measurable_crossoverConeChamberReadout k
  have hS : Measurable S := measurable_crossoverWeylChamberSort k
  change ((μ.prod ν).map R).map A = μ.map S
  apply Measure.ext_of_lintegral
  intro f hf
  let F (p : X[k] × U[k]) := f (A (R p))
  have hF : Measurable F := hf.comp (hA.comp hR)
  have hFA : Measurable (fun Q : M[k] ↦ f (A Q)) := hf.comp hA
  rw [lintegral_map hf hA,lintegral_map hFA hR]
  change (∫⁻ p, F p ∂μ.prod ν) = ∫⁻ y, f y ∂μ.map S
  rw [lintegral_prod _ hF.aemeasurable,lintegral_map hf hS]
  apply lintegral_congr_ae
  filter_upwards [ae_crossoverConeIdentityRadialHeatLaw_injective k hT] with x hx
  have h (u : U[k]) : F (x,u) = f (S x) :=
    congrArg f (crossoverConeChamberReadout_orbital hx u)
  simp_rw [h,lintegral_const,measure_univ,mul_one]

set_option maxHeartbeats 2200000 in
theorem crossoverFreeWeylConeTerminalLaw_eq_identityHeatOrbitalLaw_of_chamber_and_unitary
    {T : ℝ} (hT : 0 < T) (k : ℕ)
    (hChamber : crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState (0 : X[k+1])) =
      (crossoverConeIdentityWeylChamberLaw (k := k+1) hT : Measure (CrossoverWeylChamber (k+1))))
    (hInv : ∀ u : U[k+1], (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]).map
      (fun Q ↦ (u.val*Q)*u.valᴴ) = (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])) :
    crossoverFreeWeylConeTerminalLaw hT k = crossoverConeIdentityHeatOrbitalLaw (k+1) hT := by
  let P := crossoverConeDiagonalState (0 : X[k+1])
  let K := crossoverFreeWeylConeKernel T k P
  let μ := (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])
  let ν := (crossoverConeIdentityHeatOrbitalLaw (k+1) hT : Measure M[k+1])
  have hA : crossoverPositiveConeCholeskyFactor k P = 1 := by
    unfold P
    rw [crossoverPositiveConeCholeskyFactor_diagonalState]
    simp only [Pi.zero_apply,zero_div,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one]
  have hK : K.map Subtype.val = μ := by
    unfold K
    rw [map_val_crossoverFreeWeylConeKernel hT k P,hA]
    change μ.map (fun Q ↦ ((1 : M[k+1])*Q)*(1 : M[k+1])ᴴ) = μ
    simp only [one_mul,Matrix.conjTranspose_one,mul_one,Measure.map_id']
  have hPos : MeasurableSet {Q : M[k+1] | Q.PosDef} := by
    have h : {Q : M[k+1] | Q.PosDef} = {Q : M[k+1] | Q.PosSemidef} ∩ {Q : M[k+1] | Q.det ≠ 0} := by
      ext Q
      exact ⟨fun h ↦ ⟨h.posSemidef,h.posSemidef.posDef_iff_det_ne_zero.mp h⟩,
        fun h ↦ h.1.posDef_iff_det_ne_zero.mpr h.2⟩
    rw [h]
    exact (Matrix.posSemidef_is_closed (n := Fin (k+1)) (𝕜 := ℂ)).measurableSet.inter
      (isClosed_eq continuous_id.matrix_det continuous_const).measurableSet.compl
  have hμ : ∀ᵐ Q ∂μ, Q.PosDef ∧ StrictMono (crossoverConeSortedLogSpectrum Q) := by
    have hS : MeasurableSet {Q : M[k+1] | Q.PosDef ∧ StrictMono (crossoverConeSortedLogSpectrum Q)} :=
      hPos.inter ((measurable_crossoverConeSortedLogSpectrum (k+1)) (measurableSet_crossoverWeylChamber (k+1)))
    rw [← hK,ae_map_iff measurable_subtype_coe.aemeasurable hS]
    exact (ae_crossoverFreeWeylConeKernel_strictLogSpectrum hT k P).mono fun Q hQ ↦ ⟨Q.property,hQ⟩
  have hν : ∀ᵐ Q ∂ν, Q.PosDef ∧ StrictMono (crossoverConeSortedLogSpectrum Q) :=
    (ae_crossoverConeIdentityHeatOrbitalLaw_posDef (k+1) hT).and
      (ae_crossoverConeIdentityHeatOrbitalLaw_strictLogSpectrum (k+1) hT)
  have hC : μ.map (crossoverConeChamberReadout (k+1)) = ν.map (crossoverConeChamberReadout (k+1)) := by
    rw [← hK,← crossoverFreeWeylConeChamberKernel_apply,map_crossoverConeIdentityHeatOrbitalLaw_chamber]
    exact hChamber
  apply ProbabilityMeasure.toMeasure_injective
  change μ = ν
  rw [crossoverConeMeasure_eq_orbital_of_unitary_invariant μ hμ hInv,
    crossoverConeMeasure_eq_orbital_of_unitary_invariant ν hν (map_crossoverConeIdentityHeatOrbitalLaw_unitary (k+1) hT),
    hC]

theorem crossoverWeightedCholeskyState_mass_one_of_identity_chamber_and_unitary {T : ℝ} (hT : 0 < T)
    (k : ℕ)
    (hChamber : crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState (0 : X[k+1])) =
      (crossoverConeIdentityWeylChamberLaw (k := k+1) hT : Measure (CrossoverWeylChamber (k+1))))
    (hInv : ∀ u : U[k+1], (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]).map
      (fun Q ↦ (u.val*Q)*u.valᴴ) = (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])) :
    crossoverWeightedCholeskyState hT k Set.univ = 1 := by
  apply crossoverWeightedCholeskyState_mass_one_of_terminal_eq_identityHeatOrbitalLaw hT k
  exact congrArg (fun μ : ProbabilityMeasure M[k+1] ↦ (μ : Measure M[k+1]))
    (crossoverFreeWeylConeTerminalLaw_eq_identityHeatOrbitalLaw_of_chamber_and_unitary hT k hChamber hInv)

end NHBandPoisson
