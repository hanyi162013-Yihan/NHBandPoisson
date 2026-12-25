module

public import NHBandPoisson.LogProfileJacobian
public import NHBandPoisson.ProfileIntensity

/-! The density of the actual marked intensity in pinned log-mass coordinates. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem ae_mem_pinnedDomain_volume {W ℓ : ℕ} (i : Site W ℓ) :
    ∀ᵐ x ∂(volume : Measure (BandVector W ℓ)), x ∈ pinnedDomain i := by
  change ∀ᵐ x ∂(volume : Measure (BandVector W ℓ)), ∀ j, pinnedVector i x j ≠ 0
  rw [ae_all_iff]
  intro j
  by_cases h : j = i
  · subst j
    exact ae_of_all _ fun _ ↦ by simp
  · simp only [pinnedVector, ite_eq_right h]
    rw [volume_pi]
    have hz : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by rw [ae_iff]; simp
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Site W ℓ ↦ (volume : Measure ℂ)) j).ae hz

noncomputable def profileSpectralWeightWidth (n k : ℕ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) / Real.pi * Real.exp (-‖z‖ ^ 2)) ^ ((n + 1) * (k + 1)))

noncomputable def profileGibbsEnergyWidth (n k : ℕ) (p : ℂ × (Fin k → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) : ℝ) * periodicEnergy (‖p.1‖ ^ 2)
    (logMassIncrements (Fin.cons (0 : ℝ) p.2))))

noncomputable def profileJacobianWidth (n k : ℕ) (p : ℂ × (Fin k → ℝ)) : ℝ≥0∞ :=
  expectedInvariantJacobian p.1 (alignedVector (0 : Fin (n + 1)) (pinnedProfileMass p.2))

/-- The spectral factor and Gibbs weight of the actual log-profile density. -/
noncomputable def logProfileWeightWidth (n k : ℕ) (p : ℂ × (Fin k → ℝ)) : ℝ≥0∞ :=
  profileSpectralWeightWidth n k p.1 * profileGibbsEnergyWidth n k p * profileJacobianWidth n k p

theorem measurable_profileSpectralWeightWidth (n k : ℕ) : Measurable (profileSpectralWeightWidth n k) := by
  unfold profileSpectralWeightWidth
  fun_prop

theorem measurable_profileGibbsEnergyWidth (n k : ℕ) : Measurable (profileGibbsEnergyWidth n k) := by
  have hp : Continuous (fun p : ℂ × (Fin k → ℝ) ↦
      (Fin.cons (0 : ℝ) p.2 : Fin (k + 1) → ℝ)) := continuous_const.finCons continuous_snd
  have hv (b : Fin (k + 1)) : Continuous (fun p : ℂ × (Fin k → ℝ) ↦
      logMassIncrements (Fin.cons (0 : ℝ) p.2) b) := by
    unfold logMassIncrements
    exact ((continuous_apply _).comp hp).sub ((continuous_apply _).comp hp)
  have hq : Continuous (fun p : ℂ × (Fin k → ℝ) ↦ ‖p.1‖ ^ 2) := continuous_fst.norm.pow 2
  have hE : Measurable (fun p : ℂ × (Fin k → ℝ) ↦
      periodicEnergy (‖p.1‖ ^ 2) (logMassIncrements (Fin.cons (0 : ℝ) p.2))) := by
    unfold periodicEnergy
    apply Finset.measurable_fun_sum
    intro b _
    let d (p : ℂ × (Fin k → ℝ)) := neighborhoodRatio
      (logMassIncrements (Fin.cons (0 : ℝ) p.2) ((finRotate (k + 1)).symm b))
      (logMassIncrements (Fin.cons (0 : ℝ) p.2) b)
    have hd : Continuous d := (continuous_const.add (hv _).neg.rexp).add (hv _).rexp
    change Measurable (fun p : ℂ × (Fin k → ℝ) ↦ Real.log (d p / 3) + ‖p.1‖ ^ 2 * (3 / d p - 1))
    exact (Real.measurable_log.comp (hd.measurable.div_const 3)).add
      (hq.measurable.mul ((measurable_const.div hd.measurable).sub_const 1))
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hE))

theorem measurable_profileJacobianWidth (n k : ℕ) : Measurable (profileJacobianWidth n k) := by
  let g (p : ℂ × (Fin k → ℝ)) : ℂ × BandVector (n + 1) (k + 1) :=
    (p.1, alignedVector 0 (pinnedProfileMass p.2))
  have ha : Continuous (fun y : Fin k → ℝ ↦ alignedVector (0 : Fin (n + 1)) (pinnedProfileMass y)) :=
    (continuous_alignedVector (ℓ := k + 1) (0 : Fin (n + 1))).comp (continuous_pinnedProfileMass (k := k))
  have hau : Measurable (fun p : ℂ × (Fin k → ℝ) ↦ alignedVector (0 : Fin (n + 1)) (pinnedProfileMass p.2)) :=
    ha.measurable.comp measurable_snd
  have hg : Measurable g := measurable_fst.prodMk hau
  change Measurable ((fun p : ℂ × BandVector (n + 1) (k + 1) ↦
    expectedInvariantJacobian p.1 p.2) ∘ g)
  exact (measurable_expectedInvariantJacobian (W := n + 1) (k := k)).comp hg

theorem measurable_logProfileWeightWidth (n k : ℕ) : Measurable (logProfileWeightWidth n k) :=
  (((measurable_profileSpectralWeightWidth n k).comp measurable_fst).mul
    (measurable_profileGibbsEnergyWidth n k)).mul (measurable_profileJacobianWidth n k)

noncomputable def profileSpectralWeight (n k : ℕ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((((n + 2 : ℕ) : ℝ) / Real.pi * Real.exp (-‖z‖ ^ 2)) ^ ((n + 2) * (k + 1)))

noncomputable def profileGibbsEnergy (n k : ℕ) (p : ℂ × (Fin k → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-((n + 2 : ℕ) : ℝ) * periodicEnergy (‖p.1‖ ^ 2)
    (logMassIncrements (Fin.cons (0 : ℝ) p.2))))

noncomputable def profileJacobian (n k : ℕ) (p : ℂ × (Fin k → ℝ)) : ℝ≥0∞ :=
  expectedInvariantJacobian p.1 (alignedVector (0 : Fin (n + 2)) (pinnedProfileMass p.2))

/-- The spectral factor and Gibbs weight of the actual log-profile density. -/
noncomputable def logProfileWeight (n k : ℕ) (p : ℂ × (Fin k → ℝ)) : ℝ≥0∞ :=
  profileSpectralWeight n k p.1 * profileGibbsEnergy n k p * profileJacobian n k p

theorem measurable_profileSpectralWeight (n k : ℕ) : Measurable (profileSpectralWeight n k) :=
  measurable_profileSpectralWeightWidth (n + 1) k

theorem measurable_profileGibbsEnergy (n k : ℕ) : Measurable (profileGibbsEnergy n k) :=
  measurable_profileGibbsEnergyWidth (n + 1) k

theorem measurable_profileJacobian (n k : ℕ) : Measurable (profileJacobian n k) :=
  measurable_profileJacobianWidth (n + 1) k

theorem measurable_logProfileWeight (n k : ℕ) : Measurable (logProfileWeight n k) :=
  measurable_logProfileWeightWidth (n + 1) k

private theorem logMassProfile_smul_of_pos {W k : ℕ} (v : BandVector W (k + 1))
    (hv : ∀ b, 0 < blockMass v b) {a : ℂ} (ha : a ≠ 0) :
    logMassProfile (a • v) = logMassProfile v := by
  funext b
  have hn : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  simp only [logMassProfile, blockMass_smul, Real.log_mul hn.ne' (hv _).ne']
  ring

/-- The relative log-masses read directly from the unit projector. -/
noncomputable def markedLogMassProfile {W k : ℕ} (P : BandMatrix W (k + 1)) : Fin k → ℝ :=
  fun j ↦ Real.log (markedBlockMass P j.succ) - Real.log (markedBlockMass P 0)

theorem measurable_markedLogMassProfile {W k : ℕ} :
    Measurable (markedLogMassProfile (W := W) (k := k)) :=
  .of_eval fun j ↦ (Real.measurable_log.comp (continuous_markedBlockMass j.succ).measurable).sub
    (Real.measurable_log.comp (continuous_markedBlockMass 0).measurable)

theorem ae_counting_markedLogMassProfile_eq_pinned {W k : ℕ} (hW : 0 < W)
    (hℓ : 4 ≤ k + 1) (i : Site W (k + 1)) :
    ∀ᵐ p ∂rightEigenpairCountingMeasure W (k + 1),
      markedLogMassProfile p.2 = logMassProfile (pinnedVector i (pinnedCoordinates i p)) := by
  unfold rightEigenpairCountingMeasure
  rw [ae_finsetSum_measure_iff]
  intro j _
  have hr : Measurable (fun p : EigenpairMark W (k + 1) ↦
      logMassProfile (pinnedVector i (pinnedCoordinates i p))) :=
    measurable_logMassProfile.comp ((continuous_pinnedVector i).measurable.comp (measurable_pinnedCoordinates i))
  have hp := measurableSet_eq_fun (measurable_markedLogMassProfile.comp
    (measurable_snd : Measurable (Prod.snd : EigenpairMark W (k + 1) → _))) hr
  apply (ae_map_iff (measurable_indexedRightEigenpair j).aemeasurable hp).2
  filter_upwards [ae_charpoly_separable (ℓ := k + 1) hW, ae_unit_rightEigenpair_coords_ne_zero hW hℓ] with A hA hg
  obtain ⟨v, hv, he, hP⟩ := orderedRightLine_spec hA j
  have hcoords : ∀ j, v j ≠ 0 := hg _ _ hv he
  change markedLogMassProfile (orderedRightLine A j) =
    logMassProfile (pinnedVector i (pinnedCoordinates i (orderedEigenvalues A j, orderedRightLine A j)))
  rw [hP, pinnedVector_of_coordinates i _ (hcoords i),
    logMassProfile_smul_of_pos v (blockMass_pos_of_coords_ne_zero hW v hcoords) (inv_ne_zero (hcoords i))]
  funext b
  simp only [markedLogMassProfile, logMassProfile, markedBlockMass_lineProjector]

/-- The Kac--Rice density in the free chart after factoring out the
inverse block-mass powers. -/
theorem lintegral_countingMeasure_pinnedCoordinates_logProfileWeight (n k : ℕ)
    (hℓ : 4 ≤ k + 1) {F : BandVector (n + 1) (k + 1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (pinnedCoordinates (0,0) p) ∂rightEigenpairCountingMeasure (n + 1) (k + 1)) =
      ∫⁻ x, (∏ b, (ENNReal.ofReal (blockMass (pinnedVector (0,0) x) b ^ (n + 1)))⁻¹) *
        (logProfileWeightWidth n k (x (0,0), logMassProfile (pinnedVector (0,0) x)) * F x) := by
  let i : Site (n + 1) (k + 1) := (0,0)
  have hW : 0 < n + 1 := by omega
  rw [lintegral_countingMeasure_pinnedCoordinates_kacRice_energy hW hℓ i hF]
  let μ := (volume : Measure (BandVector (n + 1) (k + 1)))
  let J (x : BandVector (n + 1) (k + 1)) : ℝ≥0∞ :=
    (∏ b, (ENNReal.ofReal (blockMass (pinnedVector i x) b ^ (n + 1)))⁻¹) *
      (logProfileWeightWidth n k (x i, logMassProfile (pinnedVector i x)) * F x)
  calc
    _ = ∫⁻ x in pinnedDomain i, J x ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_pinnedDomain i)] with x hx
      let v := pinnedVector i x
      let z := x i
      let m (b : Fin (k + 1)) := blockMass v b ^ (n + 1)
      have hv : ∀ b, 0 < blockMass v b := blockMass_pos_of_coords_ne_zero hW v hx
      have hm (b : Fin (k + 1)) : 0 < m b := pow_pos (hv b) _
      have hmp : 0 < ∏ b, m b := Finset.prod_pos fun b _ ↦ hm b
      have hInv : (ENNReal.ofReal (∏ b, m b))⁻¹ = ∏ b, (ENNReal.ofReal (m b))⁻¹ := by
        rw [← ENNReal.ofReal_inv_of_pos hmp, ← Finset.prod_inv_distrib,
          ENNReal.ofReal_prod_of_nonneg (fun b _ ↦ inv_nonneg.mpr (hm b).le)]
        exact Finset.prod_congr rfl fun b _ ↦ ENNReal.ofReal_inv_of_pos (hm b)
      rw [expectedPinnedSquaredJacobian_eq_invariant i hx,
        expectedInvariantJacobian_eq_logProfile z 0 v hv,
        logMassIncrements_eq_pinnedProfile v]
      unfold J logProfileWeightWidth profileSpectralWeightWidth profileGibbsEnergyWidth profileJacobianWidth
      change _ = (∏ b, (ENNReal.ofReal (m b))⁻¹) * _
      rw [ENNReal.ofReal_div_of_pos hmp, ENNReal.ofReal_mul (by positivity), div_eq_mul_inv, hInv]
      dsimp only [z, v]
      ac_rfl
    _ = ∫⁻ x, J x ∂μ := by
      rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_pinnedDomain_volume i)]

/-- The joint eigenvalue and pinned log-mass law has a density proportional to the
ring Gibbs weight with the expected squared conditional Jacobian. -/
theorem lintegral_countingMeasure_logMassDensity_width (n k : ℕ) (hℓ : 4 ≤ k + 1)
    {F : ℂ × (Fin k → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (p.1, markedLogMassProfile p.2) ∂rightEigenpairCountingMeasure (n + 1) (k + 1)) =
      pinnedChartMassConstantWidth n k * ∫⁻ z : ℂ, ∫⁻ y : Fin k → ℝ, logProfileWeightWidth n k (z, y) * F (z, y) := by
  let i : Site (n + 1) (k + 1) := (0, 0)
  let G (x : BandVector (n + 1) (k + 1)) : ℝ≥0∞ :=
    F (x i, logMassProfile (pinnedVector i x))
  let H (p : ℂ × (Fin k → ℝ)) := logProfileWeightWidth n k p * F p
  have hW : 0 < n + 1 := by omega
  have hG : Measurable G := hF.comp ((measurable_pi_apply i).prodMk
    (measurable_logMassProfile.comp (continuous_pinnedVector i).measurable))
  have hH : Measurable H := (measurable_logProfileWeightWidth n k).mul hF
  have he : ∀ᵐ p ∂rightEigenpairCountingMeasure (n + 1) (k + 1),
      F (p.1, markedLogMassProfile p.2) = G (pinnedCoordinates i p) := by
    filter_upwards [ae_counting_markedLogMassProfile_eq_pinned hW hℓ i] with p hp
    simp only [G, pinnedCoordinates_at_pin, hp]
  rw [lintegral_congr_ae he, lintegral_countingMeasure_pinnedCoordinates_logProfileWeight n k hℓ hG]
  exact lintegral_pinnedProfile_weighted_volume_width n k hH

/-- The log-profile intensity formula for widths at least two. -/
theorem lintegral_countingMeasure_logMassDensity (n k : ℕ) (hℓ : 4 ≤ k + 1)
    {F : ℂ × (Fin k → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (p.1, markedLogMassProfile p.2) ∂rightEigenpairCountingMeasure (n + 2) (k + 1)) =
      pinnedChartMassConstant n k * ∫⁻ z : ℂ, ∫⁻ y : Fin k → ℝ, logProfileWeight n k (z, y) * F (z, y) :=
  lintegral_countingMeasure_logMassDensity_width (n + 1) k hℓ hF

end NHBandPoisson
