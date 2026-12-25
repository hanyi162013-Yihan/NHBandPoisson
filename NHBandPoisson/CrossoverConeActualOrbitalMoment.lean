module

public import NHBandPoisson.CrossoverConeActualUnitaryInvariance
public import NHBandPoisson.CrossoverConeActualPrincipalPower
public import NHBandPoisson.CrossoverConeSphericalHCIZ

/-! Unitary invariance identifies the free cone principal-power moments
with averages of the spherical transform against its chamber marginal. -/

public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Set Unitary
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => CrossoverWeylChamber k

theorem map_val_crossoverFreeWeylConeKernel_identity {T : ℝ} (hT : 0<T) (k : ℕ) :
    (crossoverFreeWeylConeKernel T k (crossoverConeDiagonalState (0 : V[k+1]))).map Subtype.val =
      (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]) := by
  rw [map_val_crossoverFreeWeylConeKernel hT k,crossoverPositiveConeCholeskyFactor_diagonalState]
  have hI : Matrix.diagonal (fun i : Fin (k+1) ↦ (Real.exp ((0 : V[k+1]) i/2):ℂ)) = 1 := by
    simp only [Pi.zero_apply,zero_div,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one]
  rw [hI]
  change (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]).map
    (fun Q : M[k+1] ↦ ((1: M[k+1])*Q)*(1: M[k+1])ᴴ) = _
  simp only [one_mul,Matrix.conjTranspose_one,mul_one,Measure.map_id']

theorem ae_crossoverFreeWeylConeTerminalLaw_posDef_strictLogSpectrum {T : ℝ}
    (hT : 0<T) (k : ℕ) :
    ∀ᵐ Q ∂(crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]),
      Q.PosDef ∧ StrictMono (crossoverConeSortedLogSpectrum Q) := by
  let P := crossoverConeDiagonalState (0 : V[k+1])
  have hPos : MeasurableSet {Q : M[k+1] | Q.PosDef} := by
    have h : {Q : M[k+1] | Q.PosDef} = {Q : M[k+1] | Q.PosSemidef} ∩ {Q : M[k+1] | Q.det ≠ 0} := by
      ext Q
      exact ⟨fun h ↦ ⟨h.posSemidef,h.posSemidef.posDef_iff_det_ne_zero.mp h⟩,
        fun h ↦ h.1.posDef_iff_det_ne_zero.mpr h.2⟩
    rw [h]
    exact (Matrix.posSemidef_is_closed (n := Fin (k+1)) (𝕜 := ℂ)).measurableSet.inter
      (isClosed_eq continuous_id.matrix_det continuous_const).measurableSet.compl
  have hS : MeasurableSet {Q : M[k+1] | Q.PosDef ∧ StrictMono (crossoverConeSortedLogSpectrum Q)} :=
    hPos.inter ((measurable_crossoverConeSortedLogSpectrum (k+1)) (measurableSet_crossoverWeylChamber (k+1)))
  rw [← map_val_crossoverFreeWeylConeKernel_identity hT k,ae_map_iff measurable_subtype_coe.aemeasurable hS]
  exact (ae_crossoverFreeWeylConeKernel_strictLogSpectrum hT k P).mono fun Q hQ ↦ ⟨Q.property,hQ⟩

theorem map_crossoverFreeWeylConeTerminalLaw_chamber {T : ℝ} (hT : 0<T) (k : ℕ) :
    (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]).map
      (crossoverConeChamberReadout (k+1)) =
      crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState (0 : V[k+1])) := by
  rw [crossoverFreeWeylConeChamberKernel_apply,map_val_crossoverFreeWeylConeKernel_identity hT k]

set_option maxHeartbeats 2300000 in
theorem integral_crossoverFreeWeylConeChamberKernel_identity_principalOrbital {T : ℝ}
    (hT : 0<T) (k : ℕ) (s : V[k+1]) :
    (∫ x : Y[k+1], crossoverConePrincipalOrbitalIntegral (Real.exp ∘ x.val) s
      ∂crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState (0 : V[k+1]))) =
      Real.exp (T/2*∑ i, ((s i+((k:ℝ)/2-i.val))^2-((k:ℝ)/2-i.val)^2)) := by
  let μ := (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])
  let ν := crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState (0 : V[k+1]))
  have : IsProbabilityMeasure ν := by
    unfold ν
    rw [← map_crossoverFreeWeylConeTerminalLaw_chamber hT k]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_crossoverConeChamberReadout (k+1)).aemeasurable).mpr inferInstance
  let H := complexUnitaryHaar (Fin (k+1))
  let O (p : Y[k+1] × U[k+1]) := crossoverConeOrbitalReadout (k+1) (p.1.val,p.2)
  let f := crossoverConePrincipalPower s
  have hO : Measurable O := (continuous_crossoverConeOrbitalReadout (k+1)).measurable.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hf : Measurable f := measurable_crossoverConePrincipalPower s
  have hμ : μ = (ν.prod H).map O := by
    have h := crossoverConeMeasure_eq_orbital_of_unitary_invariant μ
      (ae_crossoverFreeWeylConeTerminalLaw_posDef_strictLogSpectrum hT k)
      (map_crossoverFreeWeylConeTerminalLaw_unitary hT k)
    change μ = ((μ.map (crossoverConeChamberReadout (k+1))).prod H).map O at h
    rw [map_crossoverFreeWeylConeTerminalLaw_chamber hT k] at h
    exact h
  have hI := integral_crossoverFreeWeylConeTerminalLaw_principalPower hT k s
  change (∫ Q, f Q ∂μ) = _ at hI
  have hi : Integrable f μ := Integrable.of_integral_ne_zero (by rw [hI]; exact Real.exp_ne_zero _)
  rw [hμ] at hi hI
  have hIF : Integrable (f ∘ O) (ν.prod H) :=
    (integrable_map_measure hf.aestronglyMeasurable hO.aemeasurable).mp hi
  rw [integral_map hO.aemeasurable hf.aestronglyMeasurable] at hI
  change (∫ p, (f ∘ O) p ∂ν.prod H) = _ at hI
  rw [integral_prod _ hIF] at hI
  change (∫ x : Y[k+1], _ ∂ν) = _
  convert hI using 1
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  change crossoverConePrincipalOrbitalIntegral (Real.exp ∘ x.val) s = ∫ u, f (O (x,u)) ∂H
  rw [crossoverConePrincipalOrbitalIntegral_eq_hermitianOrbitalIntegral]
  rfl

end NHBandPoisson
