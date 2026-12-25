module

public import NHBandPoisson.GrowingDensityPinnedFrozenAnalyticProfile
public import NHBandPoisson.GrowingDensityReferenceLocalWindow

/-! On the reference path, the non-table score terms have the precise
width rate used for the disk expansion. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 900000 in
theorem eventually_growingDensityReferenceMarginalScore_sub_transverse {δ κ K M : ℝ}
    (hδ : 0<δ) (hκ : 0<κ) (hK : 0≤K) (hM : 0≤M) :
    ∃ C≥(0:ℝ), ∀ᶠ k : ℕ in atTop, ∀ q∈Icc (0:ℝ) (1-δ/2),
      let W := k+2
      let R := ⌈κ*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊
      let r : Fin (2*R+1) := (growingDensityReferencePin κ (0:Fin W)).1
      ∀ y∈growingDensityPinnedGoodEvent (δ/2) (growingDensityDiskGoodRadius K W),
        |growingDensityPinnedBranchRatio k r q y|≤M →
        ∀ i : Fin (2*R),
          |deriv (fun t ↦ Real.log (growingDensityPinnedMarginalPrefactor k r q
            (openPathCoordinateShift y i t))) 0-
              (growingDensityFrozenPinScoreCoefficient (growingDensityPathOffset r.val i) q+
                growingDensityPinnedBranchLogScore W r true q y i)|≤
                  C*growingDensityDiskMomentRate W := by
  have hδ₂ : 0<δ/2 := by positivity
  obtain ⟨A,hA,hAnalytic⟩ := exists_growingDensityPinnedMarginalScore_sub_frozen_le hδ₂ hM
  let K' := K+Real.log 20
  have hK' : 0≤K' := by unfold K'; positivity
  refine ⟨A*(K'+1),by positivity,?_⟩
  have hScale : Tendsto (fun k : ℕ ↦ k+2) atTop atTop := tendsto_add_atTop_nat 2
  have hCast : Tendsto (fun k : ℕ ↦ ((k+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hScale
  filter_upwards [
    hScale.eventually (eventually_growingDensityReferenceGoodEvent_logWindow hδ₂ hκ hK (A:=0) le_rfl),
    hScale.eventually (eventually_growingDensityReferenceMomentPadding_fits hδ₂ hκ),
    hScale.eventually (eventually_growingDensityDiskGoodRadius_lt hK' (show 0<δ/2/8 by positivity)),
    hScale.eventually (eventually_growingDensityDiskGoodRadius_le_transferRate hK'),
    hCast.eventually_ge_atTop (24/δ)] with k hBox hPad hSmall hScale' hWide
  intro q hq W R r y hy hRatio i
  let η := growingDensityDiskGoodRadius K' W
  have hWidth : (W:ℝ)=(k:ℝ)+2 := by unfold W; push_cast; rfl
  have hw : 1≤(W:ℝ) := by rw [hWidth]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hWδ : 12≤(δ/2)*((k:ℝ)+2) := by
    have h := (div_le_iff₀ hδ).mp hWide
    change (24:ℝ)≤(W:ℝ)*δ at h
    rw [hWidth] at h
    linarith
  have hR : r.val=R := rfl
  have hn : 2*R=2*r.val := by rw [hR]
  have hR₀ : 0<r.val := by
    change 2*growingDensityMomentPadding (δ/2) W+3≤R at hPad
    omega
  have hη : 0≤η := mul_nonneg hK' (Real.sqrt_nonneg _)
  have hRate : η ≤ K'*growingDensityDiskMomentRate W :=
    hScale'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw
      (by norm_num : -(1:ℝ)/20≤ -(1/40:ℝ))) hK')
  have hInv : 1/(W:ℝ)≤growingDensityDiskMomentRate W := by
    rw [growingDensityDiskMomentRate,one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hw (by norm_num)
  have hLocal (j : Fin (2*R)) (hj : (growingDensityPathOffset r.val j).natAbs≤1) : |y j|≤η := by
    rw [hR] at hj
    exact hBox y hy j (by simpa [R,W,Nat.cast_add] using hj)
  have hPack : ∀ {m : ℕ} (r₀ : Fin (m+1)), m=2*r₀.val → 0<r₀.val →
      ∀ y₀ : Fin m→ℝ, |growingDensityPinnedBranchRatio k r₀ q y₀|≤M →
        (∀ j : Fin m, (growingDensityPathOffset r₀.val j).natAbs≤1 → |y₀ j|≤η) →
      ∀ i₀ : Fin m,
        |deriv (fun t ↦ Real.log (growingDensityPinnedMarginalPrefactor k r₀ q
          (openPathCoordinateShift y₀ i₀ t))) 0-
            (growingDensityFrozenPinScoreCoefficient (growingDensityPathOffset r₀.val i₀) q+
              growingDensityPinnedBranchLogScore W r₀ true q y₀ i₀)|≤
                A*(K'+1)*growingDensityDiskMomentRate W := by
    intro m r₀ hCentered hRpos y₀ hRatio' hLocal' i₀
    cases m with
    | zero => omega
    | succ n =>
      obtain ⟨l,s,hl,hs,hLeft,hRight⟩ := exists_growingDensityCenteredIncidentBonds r₀ hCentered hRpos
      have h := hAnalytic k r₀ q hq hWδ l s hl hs i₀ y₀ η hη hSmall.le
        (hLocal' l (by rw [hLeft]; simp)) (hLocal' s (by rw [hRight]; simp)) hRatio'
      rw [growingDensityPinnedFrozenAnalyticScore_eq_frozenPinScore] at h
      unfold growingDensityPinnedMarginalScore at h
      rw [growingDensityPartialDeriv_eq_coordinate_deriv i₀ _ y₀
        (differentiableAt_log_growingDensityPinnedMarginalPrefactor_coordinate k r₀ hδ₂ hq hWδ y₀ i₀ 0),
        ← hWidth] at h
      refine h.trans ?_
      have hT := mul_le_mul_of_nonneg_left hRate hA.le
      have hI := mul_le_mul_of_nonneg_left hInv hA.le
      rw [mul_one_div] at hI
      linarith only [hT,hI]
  exact hPack r hn hR₀ y hRatio hLocal i

end NHBandPoisson
