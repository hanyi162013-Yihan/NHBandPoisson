module

public import NHBandPoisson.PartitionWindowPoissonIntensity
public import NHBandPoisson.FinitePlanarPoissonRestriction

/-! An error bound for the law of the full cut-path configuration in a
window, with explicit Gaussian moment and density contributions. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal BigOperators

namespace NHBandPoisson.OpenPathPartition

open FinitePlanarPoisson

set_option maxHeartbeats 1250000 in
theorem abs_unfoldedRingLeafWindowConfigurationLaw_sub_windowPoisson_le
    {δ c C D : ℝ} (hc : 0<c) (hC : 0≤C) (hD : 0≤D)
    {M : ℕ} (hOpen : OpenBulkDensityUpper δ C M) (hHits : OpenDiskMultipleHitBound δ D M)
    {W L : ℕ} (hW : 0<W) (hL : 0<L) (P : OpenPathPartition L)
    {k : ℕ} (hM : M≤k) (hk : 0<k) (hP : P.minimumLength k)
    (hSize : ∀ l : P.Leaf,P.leafLength l≤2*k)
    {z : ℂ} (hν : c≤bulkMeanDensityLimit W z) {R : ℝ} (hR : 0<R)
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hBR : B⊆ball 0 R)
    {η : ℝ} (hη : 0≤η) (hη₁ : η≤1) :
    let N : ℝ := ((W*L:ℕ):ℝ)
    let s := Real.sqrt (N*bulkMeanDensityLimit W z)
    let q := (W:ℝ)*(k:ℝ)/N
    let χ := Real.sqrt ((R/Real.sqrt c)*(Real.sqrt (2*q)*Real.log (2*N)))
    let area := Real.pi*R^2/c
    ball z (R/s)⊆bulk (δ/2) →
    (∀ l : P.Leaf,∀ u∈B,
      |(finiteOpenDensity W (P.leafLength l) (z+u/(s:ℂ))).toReal/bulkMeanDensityLimit W z-1|≤η) →
    ∀ S : Set PlanarVagueMeasure,MeasurableSet S →
      |((matrixLaw W L).map (P.unfoldedRingLeafWindowConfiguration s z B)).real S-
        (windowLaw B hBb:Measure PlanarVagueMeasure).real S|≤
          2*(C*area)^2*q+2*D*area*χ+3*η*volume.real B := by
  intro N s q χ area hBall hDensity S hS
  have hN : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL
  have hν₀ := hc.trans_le hν
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN hν₀)
  have hsN : c*N≤s^2 := by
    have he : s^2=N*bulkMeanDensityLimit W z := Real.sq_sqrt (mul_nonneg hN.le hν₀.le)
    rw [he,mul_comm c]
    exact mul_le_mul_of_nonneg_left hν hN.le
  obtain ⟨hMean,hMulti⟩ := poisson_pathDiskMoments_le hc hC hD hOpen hHits hW hL P
    hM hk hP hSize hs hsN hR hBall
  let μ (l : P.Leaf) := openMatrixLaw W (P.leafLength l)
  have hMeanB : (∑ l,(∫ A,(scaledBandWindowCount s z B A:ℝ) ∂μ l)^2)≤2*(C*area)^2*q := by
    refine le_trans ?_ hMean
    apply Finset.sum_le_sum
    intro l _
    exact pow_le_pow_left₀ (integral_nonneg (fun _ ↦ Nat.cast_nonneg _))
      (integral_scaledBandWindowCount_le_expectedOpenUnfoldedDiskCount s z hB hBR) 2
  have hMultiB : (∑ l,∫ A,multipleHitCount (scaledBandWindowCount s z B A:ℝ) ∂μ l)≤D*area*χ :=
    (Finset.sum_le_sum fun _ _ ↦ integral_scaledBandWindowMultipleHit_le_expectedOpenDiskMultipleHit
      hs z hB hBR).trans hMulti
  let σ := P.unfoldedLeafMeanWindowIntensity W s z B
  let ρ := (volume : Measure ℂ).restrict B
  let : IsFiniteMeasure ρ := ⟨by
    unfold ρ
    rw [Measure.restrict_apply_univ]
    exact boundedWindow_volume_lt_top hBb⟩
  have hRel (U : Set ℂ) (hU : MeasurableSet U) : |σ.real U-ρ.real U|≤η*ρ.real U := by
    have hRho : ρ.real U=volume.real (U∩B) := by
      change ((volume : Measure ℂ).restrict B U).toReal=_
      rw [Measure.restrict_apply hU]
      rfl
    rw [hRho]
    exact P.abs_unfoldedLeafMeanWindowIntensity_real_sub_area_le
      (P.minimumLength_mono (Nat.succ_le_iff.mpr hk) hP) hW hL z hν₀ hB
      (hBR.trans ball_subset_closedBall) hDensity U hU
  have hρV : ρ.real univ=volume.real B := by
    unfold ρ
    rw [measureReal_def,Measure.restrict_apply_univ]
    rfl
  have hIntensity := abs_law_measureReal_sub_le_of_relativeIntensity hη hη₁ hRel hS
  rw [hρV] at hIntensity
  have hRare := P.abs_unfoldedRingLeafWindowConfigurationLaw_sub_Poisson_le_of_moments W s z hB hS
  have hComp : |((matrixLaw W L).map (P.unfoldedRingLeafWindowConfiguration s z B)).real S-
      (law σ:Measure PlanarVagueMeasure).real S|≤2*(C*area)^2*q+2*D*area*χ := by
    have hBoth := add_le_add hMeanB (mul_le_mul_of_nonneg_left hMultiB (by norm_num : (0:ℝ)≤2))
    exact (hRare.trans hBoth).trans_eq (by ring)
  change |((matrixLaw W L).map (P.unfoldedRingLeafWindowConfiguration s z B)).real S-
      (law ρ:Measure PlanarVagueMeasure).real S|≤_
  exact (abs_sub_le _ ((law σ:Measure PlanarVagueMeasure).real S) _).trans (add_le_add hComp hIntensity)

end NHBandPoisson.OpenPathPartition
