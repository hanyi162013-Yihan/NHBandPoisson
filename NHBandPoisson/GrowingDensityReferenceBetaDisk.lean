module

public import NHBandPoisson.GrowingDensityPinnedConditionalResponse

/-! The reference-ring disk count is compared to the exact conditional
beta readout of the normalized increment law. -/

@[expose] public noncomputable section

open Set MeasureTheory

namespace NHBandPoisson

theorem exists_growingDensityReferenceRing_diskFraction_betaMarginal_error {δ : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ K>0, ∃ C>0, ∀ κ≥K, ∀ (k : ℕ), 12≤δ*((k:ℝ)+2) →
      ∀ q∈Icc (0:ℝ) (1-δ),
      let W := k+2
      let r := (growingDensityReferencePin κ (0:Fin W)).1
      |ringSpectralDiskFraction W (growingDensityReferenceRingBlocks κ W) q-
        (∫ y,growingDensityPinnedConditionalDiskResponse k r q y
          ∂growingDensityPinnedMarginalMeasure k r q)|≤C*(W:ℝ)⁻¹^5 := by
  obtain ⟨K,hK,C,hC,h⟩ := exists_growingDensityReferenceRing_diskFraction_fullRow_error hδ hδ₁
  refine ⟨K,hK,C,hC,?_⟩
  intro κ hκ k hWide q hq W r
  let z : ℂ := Real.sqrt q
  have hz : ‖z‖^2=q := by
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hq.1]
  have hzbulk : z∈bulk δ := by rw [show z∈bulk δ ↔ ‖z‖^2≤1-δ from Iff.rfl,hz]; exact hq.2
  have hzq : ‖z‖^2∈Icc 0 (1-δ) := hz ▸ hq
  have hCompare := h κ hκ W (by unfold W; omega) (0:Fin W) z hzbulk
  have hResponse := one_sub_integral_growingDensityOpenPinRadialReadout_eq_betaMarginal k z r hδ hzq hWide
  dsimp only at hCompare hResponse
  have hWcast : (W:ℝ)=(k:ℝ)+2 := by unfold W; push_cast; rfl
  have hExact : (1-∫ A : BandMatrix W (growingDensityReferencePathBlocks κ W),
        Real.exp (-(W:ℝ)*growingDensityPinTilt z (pinnedRowCandidate A z (r,0)) (r,0)*
          growingDensityPinShare (pinnedRowCandidate A z (r,0)) (r,0))
          ∂openMatrixLaw W (growingDensityReferencePathBlocks κ W)) =
      ∫ y,growingDensityPinnedConditionalDiskResponse k r (‖z‖^2) y
        ∂growingDensityPinnedMarginalMeasure k r (‖z‖^2) := by
    refine (congrArg (fun v : ℝ ↦ 1-v) (integral_congr_ae (ae_of_all _ ?_))).trans hResponse
    intro A
    exact congrArg (fun w : ℝ ↦ Real.exp (-w*growingDensityPinTilt z (pinnedRowCandidate A z (r,0)) (r,0)*
      growingDensityPinShare (pinnedRowCandidate A z (r,0)) (r,0))) hWcast
  change |ringSpectralDiskFraction W (growingDensityReferenceRingBlocks κ W) (‖z‖^2)-
      (1-∫ A,Real.exp (-(W:ℝ)*growingDensityPinTilt z (pinnedRowCandidate A z (r,0)) (r,0)*
        growingDensityPinShare (pinnedRowCandidate A z (r,0)) (r,0))
          ∂openMatrixLaw W (growingDensityReferencePathBlocks κ W))|≤_ at hCompare
  rw [hExact,hz] at hCompare
  exact hCompare

theorem integrable_growingDensityPinnedMarginalGibbsWeight (k : ℕ) {n : ℕ} (z : ℂ)
    (r : Fin (n+1)) {δ : ℝ} (hδ : 0<δ) (hq : ‖z‖^2∈Icc 0 (1-δ))
    (hWide : 12≤δ*((k:ℝ)+2)) :
    Integrable (fun y ↦ Real.exp (Real.log (growingDensityPinnedMarginalPrefactor k r (‖z‖^2) y)-
      ((k:ℝ)+2)*openPathPotential (fun _ ↦ ‖z‖^2) y)) := by
  apply (integrable_growingDensityPinnedMarginalWeight k z r hδ hq hWide).congr (ae_of_all _ ?_)
  intro y
  unfold growingDensityPinnedMarginalWeight
  rw [Real.exp_sub,neg_mul,Real.exp_neg,div_eq_mul_inv,Real.exp_log
    (growingDensityPinnedMarginalPrefactor_pos k r hδ hq hWide y),mul_comm]

end NHBandPoisson
