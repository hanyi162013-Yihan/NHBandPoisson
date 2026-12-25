module

public import NHBandPoisson.CriticalRingExpectedMassProfileLimit
public import NHBandPoisson.RingWindowMassRotation
public import NHBandPoisson.RingPeriodicPathEvaluation

/-! Values of the interpolated profiles at grid sites are the
physical block masses under the entire restricted expected intensity. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem markedRingScaledBlockMassReadout_one_eq_zero {W k : ℕ} (P : BandMatrix W (k+1)) :
    markedRingScaledBlockMassReadout k P 1 = markedRingScaledBlockMassReadout k P 0 := by
  unfold markedRingScaledBlockMassReadout ringScaledBlockMassReadout
  simp only [Function.comp_apply,ringScaledBlockMassPath,ContinuousMap.smul_apply,
    exponentialPath_apply,ringIncrementPathReadout_zero,ringIncrementPathReadout_one]

set_option maxHeartbeats 3000000 in
theorem ae_rightKernel_scaledMassReadout_at_site (m k : ℕ) (hk : 4 ≤ k+1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∀ᵐ P ∂rightPointwiseEigenlineKernel (m+1) k z,
      ∀ j : Fin (k+1), markedRingScaledBlockMassReadout k P (quadraticRingSiteTime j) =
        scaledPhysicalBlockMass P j := by
  have hW : 0 < ((m+2:ℕ):ℝ) := by positivity
  filter_upwards [ae_normalizedProfileBlockMass_markedLogMassProfile_eq (m+1) k hk z hz] with P hP j
  have he := ringScaledBlockMassReadout_at_site k hW (pinnedIncrementEquiv k (markedLogMassProfile P)) j
  simpa only [markedRingScaledBlockMassReadout,ContinuousLinearEquiv.symm_apply_apply,
    hP j,scaledPhysicalBlockMass] using he

set_option maxHeartbeats 5000000 in
theorem ae_ringWindowScaledMassReadout_at_site (m k : ℕ) (hk : 4 ≤ k+1)
    (left : Bool) {U : Set ℂ} (hU : MeasurableSet U) (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1) :
    ∀ᵐ p ∂(orientedRingEigenpairCountingMeasure (m+2) (k+1) left).restrict
      (U ×ˢ (univ : Set (BandMatrix (m+2) (k+1)))),
      ∀ j : Fin (k+1), markedRingScaledBlockMassReadout k p.2 (quadraticRingSiteTime j) =
        scaledPhysicalBlockMass p.2 j := by
  let V : Set (BandMatrix (m+2) (k+1)) := {P | ∀ j : Fin (k+1),
    markedRingScaledBlockMassReadout k P (quadraticRingSiteTime j) = scaledPhysicalBlockMass P j}
  have hV : MeasurableSet V := by
    unfold V
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun j ↦ measurableSet_eq_fun ?_ ?_
    · exact (ContinuousMap.measurable_eval (quadraticRingSiteTime j)).comp
        (measurable_markedRingScaledBlockMassReadout (m+2) k)
    · exact (measurable_pi_apply j).comp (measurable_scaledPhysicalBlockMass (m+2) (k+1))
  cases left
  · have h := ae_snd_restrict_eigenpairMeasure_of_kernel (g := id)
      (κ := rightPointwiseEigenlineKernel (m+1) k) measurable_id
      (lintegral_countingMeasure_rightPointwiseEigenlineKernel (m+1) k hk) hU hV
      (fun z hz ↦ ae_rightKernel_scaledMassReadout_at_site m k hk z (hBulk z hz))
    simpa only [V,mem_ofPred_eq,orientedRingEigenpairCountingMeasure,Bool.false_eq_true,ite_false] using h
  · have h := ae_snd_restrict_eigenpairMeasure_of_kernel (g := Complex.conjCLE)
      (κ := leftPointwiseEigenlineKernel (m+1) k)
      Complex.conjCLE.continuous.measurable (lintegral_countingMeasure_leftPointwiseEigenlineKernel (m+1) k hk)
      hU hV (fun z hz ↦ by
        rw [leftPointwiseEigenlineKernel,Kernel.comap_apply]
        exact ae_rightKernel_scaledMassReadout_at_site m k hk (Complex.conjCLE z)
          (by simpa only [Complex.conjCLE_apply,Complex.norm_conj] using hBulk z hz))
    simpa only [V,mem_ofPred_eq,orientedRingEigenpairCountingMeasure,ite_true] using h

def ringPeriodicPathEvalFamily {I : Type*} (u : I → UnitAddCircle)
    (f : C(unitInterval, ℝ)) : I → ℝ :=
  fun i ↦ ringPeriodicPathEval f (u i)

theorem continuous_ringPeriodicPathEvalFamily {I : Type*} (u : I → UnitAddCircle) :
    Continuous (ringPeriodicPathEvalFamily u) :=
  continuous_pi fun i ↦ continuous_ringPeriodicPathEval_at (u i)

theorem ringWindowScaledMassProbability_map_gridEval {I : Type*} [Fintype I]
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hMass : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U) (j : I → Fin (k+1)) :
    (ringWindowScaledMassProbability (W := m+2) k left U).map
      (ringPeriodicPathEvalFamily (fun i ↦ (blockCoordinate (j i) : UnitAddCircle))) =
    (ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U).map (fun x i ↦ x (j i)) := by
  let F := markedRingScaledBlockMassReadout (W := m+2) k
  let G := scaledPhysicalBlockMass (W := m+2) (L := k+1)
  let E := ringPeriodicPathEvalFamily (fun i ↦ (blockCoordinate (j i) : UnitAddCircle))
  let J (x : Fin (k+1) → ℝ) : I → ℝ := fun i ↦ x (j i)
  let f₀ := ringScaledBlockMassPath (k+1) (Real.sqrt (((k+1:ℕ):ℝ)/((m+2:ℕ):ℝ))) 0
  have hF : Measurable F := measurable_markedRingScaledBlockMassReadout _ _
  have hG : Measurable G := measurable_scaledPhysicalBlockMass _ _
  have hE : Measurable E := (continuous_ringPeriodicPathEvalFamily _).measurable
  have hJ : Measurable J := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (j i)
  change (ringWindowMarkProbability f₀ left U F).map E =
    (ringWindowMarkProbability 0 left U G).map J
  rw [ringWindowMarkProbability_map _ _ _ hF hE,ringWindowMarkProbability_map _ _ _ hG hJ]
  have hEq : ringWindowMarkIntensity left U (E ∘ F) = ringWindowMarkIntensity left U (J ∘ G) := by
    unfold ringWindowMarkIntensity
    apply Measure.map_congr
    filter_upwards [ae_ringWindowScaledMassReadout_at_site m k hk left hU hBulk] with p hp
    funext i
    change ringPeriodicPathEval (F p.2) (blockCoordinate (j i) : UnitAddCircle) = G p.2 (j i)
    rw [ringPeriodicPathEval_at_site (markedRingScaledBlockMassReadout_one_eq_zero p.2)]
    exact hp (j i)
  apply ProbabilityMeasure.toMeasure_injective
  let ρ := ringWindowMarkIntensity left U (J ∘ G)
  change normalizeMeasureOr (Measure.dirac (E f₀)) (ringWindowMarkIntensity left U (E ∘ F)) =
    normalizeMeasureOr (Measure.dirac (J 0)) ρ
  have hρ : ρ univ ≠ 0 := by
    rw [show ρ univ = _ from ringWindowMarkIntensity_univ left hU (hJ.comp hG)]
    intro hZero
    rw [measureReal_def,hZero,ENNReal.toReal_zero] at hMass
    exact lt_irrefl 0 hMass
  rw [hEq,normalizeMeasureOr,normalizeMeasureOr,ite_eq_right hρ,ite_eq_right hρ]

theorem ringWindowScaledMassProbability_map_gridEval_shift_eq {I : Type*} [Fintype I]
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hMass : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    (j : I → Fin (k+1)) (a : Fin (k+1)) :
    let P := ringWindowScaledMassProbability (W := m+2) k left U
    P.map (ringPeriodicPathEvalFamily (fun i ↦ (blockCoordinate (j i+a) : UnitAddCircle))) =
      P.map (ringPeriodicPathEvalFamily (fun i ↦ (blockCoordinate (j i) : UnitAddCircle))) := by
  intro P
  unfold P
  rw [ringWindowScaledMassProbability_map_gridEval m k hk left hU hBulk hMass,
    ringWindowScaledMassProbability_map_gridEval m k hk left hU hBulk hMass]
  let R := ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U
  let J (x : Fin (k+1) → ℝ) : I → ℝ := fun i ↦ x (j i)
  have hJ : Measurable J := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (j i)
  change R.map (J ∘ cyclicBlockMassShift a) = R.map J
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [← Measure.map_map hJ (measurable_cyclicBlockMassShift a)]
  have he := congrArg ProbabilityMeasure.toMeasure
    (ringWindowPhysicalBlockMassProbability_map_shift (W := m+2) a left hU)
  rw [ProbabilityMeasure.toMeasure_map] at he
  rw [he]

end NHBandPoisson
