module

public import NHBandPoisson.RingGeometricDeficitMicroscopicExpansion
public import NHBandPoisson.RingWindowCellDeficit
public import NHBandPoisson.RingWindowPhysicalGridSiteMean

/-! The finite expected interpolation deficit is exactly the average
of the symmetric geometric deficit over one physical pair of blocks. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)

theorem measurable_weightedGeometricMass_pair (θ : unitInterval) :
    Measurable (fun x : ℝ × ℝ ↦ weightedGeometricMass x.1 x.2 θ) :=
  Real.continuous_exp.measurable.comp
    (((Real.measurable_log.comp measurable_fst).const_mul (1-(θ:ℝ))).add
      ((Real.measurable_log.comp measurable_snd).const_mul (θ:ℝ)))

theorem measurable_symmetricGeometricMassDeficit_pair (θ : unitInterval) :
    Measurable (fun x : ℝ × ℝ ↦ symmetricGeometricMassDeficit x.1 x.2 θ) :=
  ((measurable_fst.add measurable_snd).sub
    ((measurable_weightedGeometricMass_pair θ).add
      (measurable_weightedGeometricMass_pair (unitIntervalRingCellComplement θ)))).div_const _

theorem integral_ringWindow_symmetricGeometricMassDeficit_eq_cell
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    (j : Fin (k+1)) (θ : unitInterval) :
    let μ := ((ringWindowScaledMassProbability (W := m+2) k left U).map ringPeriodicPath : Measure Profile)
    let ν := (ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U : Measure (Fin (k+1) → ℝ))
    (∫ x, symmetricGeometricMassDeficit (x 0) (x 1) θ ∂ν) =
      1-(∫ f, f ((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle) ∂μ) := by
  intro μ ν
  let L := k+1
  let X (x : Fin L → ℝ) := x 0
  let Y (x : Fin L → ℝ) := x 1
  let H (η : unitInterval) (x : Fin L → ℝ) := weightedGeometricMass (X x) (Y x) η
  let θ' := unitIntervalRingCellComplement θ
  let F (η : unitInterval) (f : Profile) := f ((unitIntervalRingCellTime j η:ℝ):UnitAddCircle)
  have hB : ∀ᵐ x ∂ν, ∀ i, 0 < x i ∧ x i ≤ (L:ℝ) :=
    ae_ringWindowPhysicalBlockMass_site_pos_le_length m k hk left hU hBulk hCount
  have hI (i : Fin L) : Integrable (fun x : Fin L → ℝ ↦ x i) ν := by
    apply Integrable.of_bound (measurable_pi_apply _).aestronglyMeasurable (L:ℝ)
    filter_upwards [hB] with x hx
    rw [Real.norm_of_nonneg (hx i).1.le]
    exact (hx i).2
  have hXe : (∫ x, X x ∂ν) = 1 := integral_ringWindowPhysicalBlockMass_site_eq_one
    m k hk left hU hBulk hCount 0
  have hYe : (∫ x, Y x ∂ν) = 1 := integral_ringWindowPhysicalBlockMass_site_eq_one
    m k hk left hU hBulk hCount 1
  have hHI (η : unitInterval) : Integrable (H η) ν := by
    have hXM : Measurable X := measurable_pi_apply _
    have hYM : Measurable Y := measurable_pi_apply _
    have hm : Measurable (H η) := by
      exact (measurable_weightedGeometricMass_pair η).comp (hXM.prodMk hYM)
    apply Integrable.of_bound hm.aestronglyMeasurable (L:ℝ)
    filter_upwards [hB] with x hx
    have h₁ := exp_weighted_log_le_arithmetic (hx 0).1 (hx 1).1 η
    rw [Real.norm_of_nonneg (show 0 ≤ H η x from Real.exp_nonneg _)]
    refine h₁.trans ?_
    have h₂ := mul_le_mul_of_nonneg_left (hx 0).2 (sub_nonneg.mpr η.2.2)
    have h₃ := mul_le_mul_of_nonneg_left (hx 1).2 η.2.1
    exact (add_le_add h₂ h₃).trans_eq (by ring)
  have hEval (η : unitInterval) : (∫ x, H η x ∂ν) = ∫ f, F η f ∂μ := by
    let G (x : ℝ × ℝ) := weightedGeometricMass x.1 x.2 η
    have hp := integral_ringWindowFiniteCircleMass_adjacentPair_eq_physical
      m k hk left hU hBulk hCount j (G := G) (measurable_weightedGeometricMass_pair η)
    refine hp.symm.trans ?_
    apply integral_congr_ae
    filter_upwards [ae_ringWindowCircleMass_geometricCell (W := m+2) k ((by decide : 2 ≤ 4).trans hk)
      left U j η] with f hf
    exact hf.symm
  have hSym : (∫ f, F θ f ∂μ) = ∫ f, F θ' f ∂μ :=
    integral_ringWindowFiniteCircleMass_cell_eq_complement m k hk left hU hBulk hCount j θ
  have hX : Integrable X ν := hI 0
  have hY : Integrable Y ν := hI 1
  have hSub : (∫ x, X x+Y x-(H θ x+H θ' x) ∂ν) =
      ((∫ x, X x ∂ν)+(∫ x, Y x ∂ν))-((∫ x, H θ x ∂ν)+(∫ x, H θ' x ∂ν)) := by
    have h := integral_sub (hX.add hY) ((hHI θ).add (hHI θ'))
    change (∫ x, X x+Y x-(H θ x+H θ' x) ∂ν) =
      (∫ x, X x+Y x ∂ν)-(∫ x, H θ x+H θ' x ∂ν) at h
    rw [h,integral_add hX hY,integral_add (hHI θ) (hHI θ')]
  change (∫ x, (X x+Y x-(H θ x+H θ' x))/2 ∂ν) = 1-(∫ f, F θ f ∂μ)
  rw [integral_div,hSub,hXe,hYe,hEval θ,hEval θ',← hSym]
  ring

end NHBandPoisson
