module

public import NHBandPoisson.GrowingDensityReferenceDiskAssembly
public import NHBandPoisson.GrowingDensityFrozenPinRatio
public import NHBandPoisson.GrowingDensityFrozenPinScore

/-! The explicit frozen ratio and score profiles obey the uniform
boundedness and Lipschitz conditions of the reference-ring expansion. -/

@[expose] public noncomputable section

open Filter Set

namespace NHBandPoisson

theorem exists_growingDensityFrozenDiskProfiles_bounds {Q : ℝ} (hQ : Q<1) :
    ∃ C≥(0:ℝ),
      (∀ q∈Icc (0:ℝ) Q, |growingDensityFrozenPinRatioLimit q|≤C) ∧
      (∀ q∈Icc (0:ℝ) Q, ∀ j, |growingDensityFrozenPinScoreCoefficient j q|≤C) ∧
      (∀ q∈Icc (0:ℝ) Q, ∀ t∈Icc (0:ℝ) Q,
        |growingDensityFrozenPinRatioLimit t-growingDensityFrozenPinRatioLimit q|≤C*|t-q|) ∧
      (∀ q∈Icc (0:ℝ) Q, ∀ t∈Icc (0:ℝ) Q, ∀ j,
        |growingDensityFrozenPinScoreCoefficient j t-growingDensityFrozenPinScoreCoefficient j q|≤C*|t-q|) := by
  obtain ⟨D,hD⟩ := exists_bound_growingDensityFrozenPinRatioLimit_deriv hQ
  let E := 1/2+1/(3*(1-Q))+1/(3*(1-Q)^2)
  let C := max D E
  have hE : 0≤E := by unfold E; positivity [sub_pos.mpr hQ]
  have hDC : D≤C := le_max_left _ _
  have hEC : E≤C := le_max_right _ _
  refine ⟨C,hE.trans hEC,?_,?_,?_,?_⟩
  · intro q hq
    linarith [hD q hq,abs_nonneg (deriv growingDensityFrozenPinRatioLimit q)]
  · intro q hq j
    have h := abs_growingDensityFrozenPinScoreCoefficient_add_deriv_le hQ q hq j
    change _ ≤ E at h
    linarith [abs_nonneg (deriv (growingDensityFrozenPinScoreCoefficient j) q)]
  · intro q hq t ht
    have hDiff (x : ℝ) (hx : x∈Icc (0:ℝ) Q) :
        DifferentiableAt ℝ growingDensityFrozenPinRatioLimit x := by
      have hy : x∈Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero.trans_le hx.1,hx.2.trans_lt hQ⟩
      exact (((contDiffOn_growingDensityFrozenPinRatioLimit 1).contDiffAt
        (isOpen_Ioo.mem_nhds hy)).differentiableAt (by norm_num))
    have hDeriv (x : ℝ) (hx : x∈Icc (0:ℝ) Q) : ‖deriv growingDensityFrozenPinRatioLimit x‖≤C := by
      rw [Real.norm_eq_abs]
      linarith [hD x hx,abs_nonneg (growingDensityFrozenPinRatioLimit x)]
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0:ℝ) Q).norm_image_sub_le_of_norm_deriv_le hDiff hDeriv hq ht
  · intro q hq t ht j
    have hDiff (x : ℝ) (hx : x∈Icc (0:ℝ) Q) :
        DifferentiableAt ℝ (growingDensityFrozenPinScoreCoefficient j) x :=
      (hasDerivAt_growingDensityFrozenPinScoreCoefficient j (hx.2.trans_lt hQ).ne).differentiableAt
    have hDeriv (x : ℝ) (hx : x∈Icc (0:ℝ) Q) :
        ‖deriv (growingDensityFrozenPinScoreCoefficient j) x‖≤C := by
      rw [Real.norm_eq_abs]
      have h := abs_growingDensityFrozenPinScoreCoefficient_add_deriv_le hQ x hx j
      change _ ≤ E at h
      linarith [abs_nonneg (growingDensityFrozenPinScoreCoefficient j x)]
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0:ℝ) Q).norm_image_sub_le_of_norm_deriv_le hDiff hDeriv hq ht

theorem growingWidthRingDiskLocalProfiles_of_frozen
    (h : ∀ δ : ℝ, 0<δ → δ<1 → ∀ κ>0, ∀ K≥0,
      ∃ L≥0, ∀ᶠ k : ℕ in atTop, ∀ q∈Icc (0:ℝ) (1-δ/2),
        GrowingDensityReferenceDiskLocalEstimates δ κ K L growingDensityFrozenPinRatioLimit
          (fun q j ↦ growingDensityFrozenPinScoreCoefficient j q) k q) :
    GrowingWidthRingDiskLocalProfiles := by
  intro δ hδ hδ₁ κ hκ K hK
  obtain ⟨C,hC,hv,hb,hvLip,hbLip⟩ :=
    exists_growingDensityFrozenDiskProfiles_bounds (show 1-δ/2<1 by linarith)
  obtain ⟨L,hL,hLocal⟩ := h δ hδ hδ₁ κ hκ K hK
  exact ⟨κ,le_rfl,C,hC,L,hL,C,hC,growingDensityFrozenPinRatioLimit,
    (fun q j ↦ growingDensityFrozenPinScoreCoefficient j q),hv,hb,hvLip,hbLip,hLocal⟩

end NHBandPoisson
