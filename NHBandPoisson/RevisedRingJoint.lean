module

public import NHBandPoisson.RevisedRingDensity
public import NHBandPoisson.RevisedRingMeasurable

/-! The common positive measure of (C.5) on the mass profile and the
forced counts. It simultaneously represents the two uncut densities. -/

@[expose] public noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ} (i : Site W (n+1)) (z : ℂ)

def positionAt (s : Finset (Site W (n+1))) (y : PinnedFreeCoordinates i) : Position (n+1) :=
  (normalizedMass (ringFiberVector i y),forcedCount s)

def jointMeasure : Measure (Position (n+1)) :=
  ∑ s ∈ transverseDiagonalSubsets (ℓ := n+1) i.2,
    ((volume.restrict (pinnedFreeDomain i)).withDensity fun y ↦
      densityWeight z (ringFiberVector i y) * ENNReal.ofReal (forcedWeight z s)).map (positionAt i s)

theorem measurable_normalizedMass :
    Measurable (normalizedMass (W:=W) (n:=n)) :=
  continuous_pinnedProfileMass.measurable.comp measurable_logMassProfile

theorem measurable_weight :
    Measurable (fun y ↦ densityWeight z (ringFiberVector i y)) := by
  have hv := measurable_ringFiberVector i
  have hr := measurable_rowActionDensity_joint.comp (hv.prodMk (hv.const_smul z))
  have hp := measurable_normalizedMass.comp hv
  exact (hr.const_mul _).div (ENNReal.measurable_ofReal.comp
    (Finset.measurable_fun_prod _ fun k _ ↦ (measurable_pi_apply k).comp hp))

theorem measurable_positionAt (s : Finset (Site W (n+1))) :
    Measurable (positionAt i s) :=
  (measurable_normalizedMass.comp (measurable_ringFiberVector i)).prodMk measurable_const

theorem joint_positive :
    ∀ᵐ ω ∂jointMeasure i z, ∀ k, 0 < ω.1 k := by
  have hm : MeasurableSet {ω : Position (n+1) | ∀ k, 0 < ω.1 k} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_fst)
  rw [jointMeasure,ae_finsetSum_measure_iff]
  intro s _
  rw [ae_map_iff (measurable_positionAt i s).aemeasurable hm]
  exact Filter.Eventually.of_forall fun _ _ ↦ normalizedMass_pos _ _

theorem joint_lintegral {G : Position (n+1) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ ω, G ω ∂jointMeasure i z) =
    ∫⁻ y in pinnedFreeDomain i, densityWeight z (ringFiberVector i y) *
      ∑ s ∈ transverseDiagonalSubsets (ℓ := n+1) i.2,
        ENNReal.ofReal (forcedWeight z s) * G (positionAt i s y) := by
  rw [jointMeasure,lintegral_finsetSum_measure]
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [lintegral_finsetSum _ ?_]
  rotate_left
  · intro s _
    exact ((measurable_weight i z).mul_const _).mul (hG.comp (measurable_positionAt i s))
  refine sum_congr rfl fun s _ ↦ ?_
  rw [lintegral_map hG (measurable_positionAt i s)]
  exact lintegral_withDensity_eq_lintegral_mul _ ((measurable_weight i z).mul_const _)
    (hG.comp (measurable_positionAt i s))

theorem joint_density (F : Profile W (n+1) → ℝ)
    (hF : Measurable (fun ω : Position (n+1) ↦ F (sample W z (fun _ ↦ 1) ω)))
    (hp : ∀ (μ : Fin (n+1) → ℝ), (∀ k, 0 < μ k) →
      ∀ s : Finset (Site W (n+1)), 0 ≤ F (alignedProfile μ s z)) :
    densityIntegral i z F =
      ∫⁻ ω, ENNReal.ofReal (F (sample W z (fun _ ↦ 1) ω)) ∂jointMeasure i z := by
  rw [joint_lintegral i z (G := fun ω ↦ ENNReal.ofReal (F (sample W z (fun _ ↦ 1) ω))) (ENNReal.measurable_ofReal.comp hF)]
  apply lintegral_congr
  intro y
  unfold profileSum
  rw [ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ mul_nonneg (forcedWeight_nonneg z s)
    (hp _ (normalizedMass_pos _) s))]
  congr 1
  refine sum_congr rfl fun s _ ↦ ?_
  rw [ENNReal.ofReal_mul (forcedWeight_nonneg _ _)]
  rfl

theorem joint_intensity (hW : 0<W) (hn : 4≤n+1) :
    finiteRingDensity W (n+1) z =
      ∫⁻ ω, ENNReal.ofReal (fullIntensity W z ω) ∂jointMeasure i z := by
  rw [jacobian_density hW hn i]
  refine joint_density i z Profile.intensity (meas_intensity W z _) ?_
  intro μ hm s
  apply RevisedOpen.functional_nonneg (fun _ ↦ zero_le_one)
  exact Profile.spectralPoly_nonneg (f:=alignedProfile μ s z) (by omega) hm (sq_nonneg _)

theorem joint_mark (hW : 0<W) (hn : 4≤n+1) :
    let b := firstBandSite hW (Nat.succ_pos n)
    ∀ᵐ z : ℂ, columnRingMarked W (n+1) z =
      ∫⁻ ω, ENNReal.ofReal (fullMark W z ω) ∂jointMeasure b z := by
  intro b
  filter_upwards [marked_density hW hn] with z hz
  rw [hz]
  refine joint_density b z Profile.mark (meas_mark W z _) ?_
  intro μ hm s
  apply RevisedOpen.functional_nonneg (fun _ ↦ zero_le_one)
  exact Profile.markPoly_nonneg (f:=alignedProfile μ s z) (by omega) hm (sq_nonneg _)

end NHBandPoisson.RevisedRing
