module

public import NHBandPoisson.SiteMinorMomentAssembly

/-! Open and periodic single-site Green function decay in Proposition 3.3. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

theorem lintegral_openSiteMinorGreen_le {W ℓ : ℕ} (hW : 0 < W)
    {K : Set ℂ} {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0<c)
    (hDecay : GaussianBoxBlockDecay W K q C c) (z : ℂ) (hz : z∈K)
    (a : Site W ℓ) (x y : DeletedSite a) :
    (∫⁻ A, scalarSquarePower (q/2) ((principalMinor (shiftedBandMatrix A z) a)⁻¹ x y) ∂openMatrixLaw W ℓ) ≤
      ENNReal.ofReal ((max 1 C+15*(max 1 (4*C*Real.exp c))^2)*(W:ℝ)^38 *
        Real.exp (-(c/2)*openBlockDistance x.val.1 y.val.1/W)) := by
  apply lintegral_siteMinorGreen_le OpenAdjacent (fun {_ _} h ↦ openAdjacent_comm.mp h) hW z a x y (Or.inl rfl)
    openBlockDistance (openBlockDistance_self a.1) openBlockDistance_comm openBlockDistance_triangle
    (fun u hu ↦ openBlockDistance_le_one_of_adjacent (Finset.mem_filter.mp hu).2)
    (card_open_minorBlockNeighbors_le_two a.1) hq hq' hC hc (ae_openMatrixLaw_supported W ℓ) ?_ ?_
  · filter_upwards [ae_openShiftedPrincipalMinor_ne_zero hW z a,ae_open_deletedBlock_det_ne_zero hW z a.1]
      with A h₁ h₂
    exact ⟨h₁,h₂.2⟩
  · exact lintegral_openDeletedBlockGreen_le hW hq hDecay z hz a.1

theorem lintegral_ringSiteMinorGreen_le {W m : ℕ} (hW : 0 < W)
    {K : Set ℂ} {q C c : ℝ} (hq : 0<q) (hq' : q≤3/8) (hC : 0<C) (hc : 0<c)
    (hDecay : GaussianBoxBlockDecay W K q C c) (z : ℂ) (hz : z∈K)
    (a : Site W (m+3)) (x y : DeletedSite a) :
    (∫⁻ A, scalarSquarePower (q/2) ((principalMinor (shiftedBandMatrix A z) a)⁻¹ x y) ∂matrixLaw W (m+3)) ≤
      ENNReal.ofReal ((max 1 C+15*(max 1 (4*C*Real.exp c))^2)*(W:ℝ)^38 *
        Real.exp (-(c/2)*cyclicBlockDistance x.val.1 y.val.1/W)) := by
  apply lintegral_siteMinorGreen_le Adjacent (@adjacent_symm (m+3)) hW z a x y (Or.inl rfl)
    cyclicBlockDistance (cyclicBlockDistance_self a.1) cyclicBlockDistance_comm cyclicBlockDistance_triangle
    (fun u hu ↦ cyclicBlockDistance_le_one_of_adjacent (Finset.mem_filter.mp hu).2)
    (card_ring_minorBlockNeighbors_le_two a.1) hq hq' hC hc (ae_ringMatrixLaw_supported W (m+3)) ?_ ?_
  · filter_upwards [ae_ringShiftedPrincipalMinor_ne_zero hW z a,ae_ring_deletedBlock_det_ne_zero hW z a.1]
      with A h₁ h₂
    exact ⟨h₁,h₂.2⟩
  · exact lintegral_ringDeletedBlockGreen_le hC.le hc.le hDecay z hz a.1

/-- A single positive exponent and decay rate work for the Green entries
of every single-site minor of either geometry. -/
theorem exists_siteMinor_spatialDecay_allWidths {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ p : ℝ, 0<p ∧ p≤3/16 ∧ ∃ C>0, ∃ c>0, ∀ W : ℕ, 0<W → ∀ z : ℂ, ‖z‖^2≤1-δ →
      (∀ ℓ : ℕ, ∀ a : Site W ℓ, ∀ x y : DeletedSite a,
        (∫⁻ A, scalarSquarePower p ((principalMinor (shiftedBandMatrix A z) a)⁻¹ x y) ∂openMatrixLaw W ℓ) ≤
          ENNReal.ofReal (C*(W:ℝ)^38 * Real.exp (-c*openBlockDistance x.val.1 y.val.1/W))) ∧
      (∀ m : ℕ, ∀ a : Site W (m+3), ∀ x y : DeletedSite a,
        (∫⁻ A, scalarSquarePower p ((principalMinor (shiftedBandMatrix A z) a)⁻¹ x y) ∂matrixLaw W (m+3)) ≤
          ENNReal.ofReal (C*(W:ℝ)^38 * Real.exp (-c*cyclicBlockDistance x.val.1 y.val.1/W))) := by
  obtain ⟨q,hq,hq',C,hC,c,hc,hDecay⟩ := exists_gaussianBoxBlockDecay_allWidths hδ hδ'
  let D := max 1 C+15*(max 1 (4*C*Real.exp c))^2
  have hD : 0<D := by unfold D; positivity
  refine ⟨q/2,by positivity,by linarith,D,hD,c/2,by positivity,?_⟩
  intro W hW z hz
  exact ⟨fun _ ↦ lintegral_openSiteMinorGreen_le hW hq hq' hC hc (hDecay W hW) z hz,
    fun _ ↦ lintegral_ringSiteMinorGreen_le hW hq hq' hC hc (hDecay W hW) z hz⟩

end NHBandPoisson
