module

public import NHBandPoisson.CrossoverSpatialPhysicalRegularComparison
public import NHBandPoisson.CrossoverPhysicalClippedReferenceEnvelope
public import NHBandPoisson.CrossoverCompactSpatialSectorSupport

/-! The reference for the spatial comparison has the source-free ordinary
weight and an extensive determinant controlled by the three field energies. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 5500000 in
theorem exists_crossoverSpatialPhysicalPinReference_le (k : ℕ) :
    ∃ d C A : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ A ∧
    ∀ {l W : ℕ}, 3 ≤ l+1 → ∀ (x : X[k,l]) (R : J[l] → M[k]) (Y : J[l] → U[k]) {r ρ q : ℝ},
      0 ≤ r → r ≤ d → 0 ≤ ρ → ρ + Real.pi/(l+1:ℝ) ≤ d →
      q ≤ min (ρ^2) ((3/4:ℝ)^2) →
      (∀ i, (R i).IsHermitian) → (∀ i, ‖R i-1‖ ≤ r) →
      (∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q) →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d) →
      crossoverSpatialPhysicalPinReference W x R Y ≤
      ‖∏ i, ginibreRingOrdinaryRedistributedFactor (0 : F[k] → ℂ) R Y i ^ (W-(k+1))‖ *
        Real.exp (C*(1+ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)) +
          A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)| +
          C*ginibreWishartFieldClippedOperatorEnergy R + C*∑ i, ginibreRingAngularGap Y i) := by
  obtain ⟨d,C,A,hd,hC,hA,H⟩ := exists_norm_crossoverClippedReference_det_ratio_le_energy k
  refine ⟨d,C,A,hd,hC,hA,?_⟩
  intro l W hL x R Y r ρ q hr hrd hρ hρd hq hHerm hRad hAng hPos
  have hEmptyRad : crossoverWishartRadiusDefectSites r R = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hBad : r < ‖R i-1‖ := by simpa [crossoverWishartRadiusDefectSites,crossoverWishartRadiusDefect] using hi
    exact (not_lt_of_ge (hRad i)) hBad
  have hSmall : crossoverCompactAngularDefectSet (ρ^2) (ginibreRingAngularIncrement Y) ⊆ ∅ := by
    intro i hi
    have hBad : ρ^2 ≤ ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) := by
      simpa [crossoverCompactAngularDefectSet] using hi
    exact (not_lt_of_ge ((hq.trans (min_le_left _ _)).trans hBad) (hAng i)).elim
  have hEmptyAng : crossoverAngularRadiusDefectSites ρ Y = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      have h := crossoverAngularRadiusDefectSites_subset_crossoverCompactDamagedPairSet Y hρ hSmall hi
      simp [mem_crossoverCompactDamagedPairSet] at h
  have hNext (i : J[l]) : ‖(Y (finRotate (l+1) i)).val-(Y i).val‖ ≤ 3/4 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    exact (norm_sq_unitary_sub_le_angularStepEnergy _ _).trans ((hAng i).le.trans (hq.trans (min_le_right _ _)))
  have hPrev (i : J[l]) : ‖(Y ((finRotate (l+1)).symm i)).val-(Y i).val‖ ≤ 3/4 := by
    rw [norm_sub_rev]
    simpa only [Equiv.apply_symm_apply] using hNext ((finRotate (l+1)).symm i)
  have hOrd (i : J[l]) : ginibreRingOrdinaryRedistributedFactor (0 : F[k] → ℂ) R Y i =
      (ginibreRingRadialAngularFactor Y i).det*(R i).det := by
    have hi := (isUnit_det_and_norm_ginibreRingAngularLower_inv_sub_le hL Y i le_rfl (hPrev i) (hNext i)).1
    rw [ginibreRingOrdinaryRedistributedFactor_eq_radialShift _ _ _ _ hi]
    simp [ginibreRingRadialShift]
  let G := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R Y 0
  let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) 0
  have h := H hL x R Y hr hrd hρ hρd hHerm hPos
  dsimp only at h
  rw [hEmptyRad,hEmptyAng,Finset.empty_union,Finset.card_empty,Nat.cast_zero,add_zero] at h
  have hDet : ‖G.det/G₀.det‖ ≤
      Real.exp (C*(1+ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)) +
        A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)| +
        C*ginibreWishartFieldClippedOperatorEnergy R + C*∑ i, ginibreRingAngularGap Y i) := by
    have hEq : crossoverAugmentedReplaceRows G G₀ ∅ = G := by
      ext i j
      simp [crossoverAugmentedReplaceRows]
    rw [hEq] at h
    refine h.trans_eq ?_
    congr 1
    ring
  have hPref : ‖(2/3:ℂ)^Fintype.card (F[k] × F[k])‖ ≤ 1 := by
    rw [norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    norm_num [norm_div,Complex.norm_natCast]
  unfold crossoverSpatialPhysicalPinReference
  simp_rw [hOrd]
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (mul_le_of_le_one_left (norm_nonneg _) hPref).trans hDet

end NHBandPoisson
