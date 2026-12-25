module

public import NHBandPoisson.SubcriticalRingMassSecondOrderCDF
public import NHBandPoisson.CriticalRingEquidistributionCounts

/-! The scaled participation and entropy deficits read from physical
eigenline projectors agree with the pinned log-profile observations. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson

def markedBlockMassSecondOrderObservation {W ℓ : ℕ} (P : BandMatrix W ℓ) : ℝ × ℝ :=
  let p := markedBlockMass P
  let M : ℝ := ℓ
  ((W / M) * (M * (∑ j, p j ^ 2) - 1), (W / M) * ∑ j, p j * Real.log (M * p j))

def blockMassSecondOrderLineMarks (W ℓ : ℕ) (t : ℝ × ℝ) : Set (BandMatrix W ℓ) :=
  markedBlockMassSecondOrderObservation ⁻¹' (Iic t.1 ×ˢ Iic t.2)

private theorem measurable_blockMassDeficits
    {α : Type*} [MeasurableSpace α] {ℓ : ℕ} (W : ℝ)
    {p : α → Fin ℓ → ℝ} (hp : ∀ j, Measurable (fun x ↦ p x j)) :
    let M : ℝ := ℓ
    Measurable (fun x ↦
      ((W / M) * (M * (∑ j, p x j ^ 2) - 1), (W / M) * ∑ j, p x j * Real.log (M * p x j))) := by
  intro M
  have hSq : Measurable (fun x ↦ ∑ j, p x j ^ 2) := Finset.measurable_fun_sum _ fun j _ ↦
    (hp j).pow_const 2
  have hLog : Measurable (fun x ↦ ∑ j, p x j * Real.log (M * p x j)) :=
    Finset.measurable_fun_sum _ fun j _ ↦ (hp j).mul (Real.measurable_log.comp ((hp j).const_mul M))
  exact ((hSq.const_mul M).sub_const 1 |>.const_mul (W/M)).prodMk (hLog.const_mul (W/M))

theorem measurable_markedBlockMassSecondOrderObservation (W ℓ : ℕ) :
    Measurable (markedBlockMassSecondOrderObservation (W := W) (ℓ := ℓ)) :=
  measurable_blockMassDeficits (W : ℝ) (fun j ↦ (continuous_markedBlockMass j).measurable)

theorem measurableSet_blockMassSecondOrderLineMarks (W ℓ : ℕ) (t : ℝ × ℝ) :
    MeasurableSet (blockMassSecondOrderLineMarks W ℓ t) :=
  measurable_markedBlockMassSecondOrderObservation W ℓ (measurableSet_Iic.prod measurableSet_Iic)

theorem measurable_ringBlockMassSecondOrderObservation (k : ℕ) (W : ℝ) :
    Measurable (ringBlockMassSecondOrderObservation k W) :=
  measurable_blockMassDeficits W (fun j ↦
    ((continuous_normalizedProfileBlockMass j).comp (pinnedIncrementEquiv k).symm.continuous).measurable)

theorem rightEigenlineIncrementLaw_blockMassSecondOrder_eq (m k : ℕ) (hk : 4 ≤ k + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (t : ℝ × ℝ) :
    (((rightEigenlineIncrementLaw m k hk z).map
      (ringBlockMassSecondOrderObservation k ((m+2:ℕ):ℝ))) : Measure (ℝ × ℝ)).real
      {p | p.1 ≤ t.1 ∧ p.2 ≤ t.2} =
      (rightPointwiseEigenlineKernel (m+1) k z).real
        (blockMassSecondOrderLineMarks (m+2) (k+1) t) := by
  let V := Iic t.1 ×ˢ Iic t.2
  let O := ringBlockMassSecondOrderObservation k ((m+2:ℕ):ℝ)
  let F (P : BandMatrix (m+2) (k+1)) := pinnedIncrementEquiv k (markedLogMassProfile P)
  let μ := rightPointwiseEigenlineKernel (m+1) k z
  have hV : MeasurableSet V := measurableSet_Iic.prod measurableSet_Iic
  have hO : Measurable O := measurable_ringBlockMassSecondOrderObservation k _
  have hF : Measurable F := (pinnedIncrementEquiv k).continuous.measurable.comp measurable_markedLogMassProfile
  change ((μ.map F).map O).real V = _
  rw [Measure.map_map hO hF,map_measureReal_apply (hO.comp hF) hV]
  apply measureReal_congr
  filter_upwards [ae_normalizedProfileBlockMass_markedLogMassProfile_eq (m+1) k hk z hz] with P hP
  suffices he : O (F P) = markedBlockMassSecondOrderObservation P by
    change (O (F P) ∈ V) = (markedBlockMassSecondOrderObservation P ∈ V)
    rw [he]
  simp only [O,F,ringBlockMassSecondOrderObservation,markedBlockMassSecondOrderObservation,
    ContinuousLinearEquiv.symm_apply_apply,hP]

end NHBandPoisson
