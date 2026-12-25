module

public import NHBandPoisson.TheoremThreeEight
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Operator-norm Green function moments on the ordinary path. The all-width
moment parameter and the residue exponent are chosen together. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {W L : ℕ}

theorem expandedPath_norm_sq_le {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) : ‖B‖^2 ≤ matrixSquareMass B := by
  have h : ‖B‖ ≤ Real.sqrt (matrixSquareMass B) := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow,Real.sq_sqrt (matrixSquareMass_nonneg _),
      EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    exact coordinateSquareMass_mulVec_le B x.ofLp
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (matrixSquareMass_nonneg _))

def expandedPathBlockMoment (W : ℕ) (a b : Fin L) (z : ℂ) (s : ℝ) :=
  ∫⁻ X, ENNReal.ofReal (‖extractBlock (shiftedBandMatrix X z)⁻¹ a b‖ ^ s) ∂openMatrixLaw W L

theorem expandedPath_operator_moment (W : ℕ) (a b : Fin L) (z : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    expandedPathBlockMoment W a b z s ≤
      boxResolventBlockMoment (openMatrixLaw W L) a b z (s/2) := by
  apply lintegral_mono
  intro X
  let B := extractBlock (shiftedBandMatrix X z)⁻¹ a b
  apply ENNReal.ofReal_le_ofReal
  have h : ‖B‖ ^ s = (‖B‖^2) ^ (s/2) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg B),show ((2:ℕ):ℝ) * (s/2) = s by push_cast; ring]
  exact h.trans_le (Real.rpow_le_rpow (sq_nonneg _) (expandedPath_norm_sq_le B) (by positivity))

theorem expandedPath_largeWidth {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∃ W₀ : ℕ, ∀ W ≥ W₀, ∀ z ∈ bulk δ, ∀ L : ℕ, ∀ a b : Fin L,
      expandedPathBlockMoment W a b z (3/2) ≤
        ENNReal.ofReal (C*(W:ℝ)^14 * Real.exp (-(openBlockDistance a b:ℝ)/(64*W))) := by
  obtain ⟨C,hC,W₀,H⟩ := (theorem3_8 hδ hδ').largeWidthResolvent
  refine ⟨C,hC,max W₀ 2,?_⟩
  intro W hW z hz L a b
  refine (expandedPath_operator_moment W a b z (by norm_num : (0:ℝ)≤3/2)).trans ?_
  rw [show (3:ℝ)/2/2=3/4 by norm_num]
  exact H W (by omega) (by omega) z hz L a b

set_option maxHeartbeats 2000000 in
theorem expandedPath_common_decay {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ s > 0, s ≤ 1 ∧
      (∃ C > 0, ∃ c > 0, ∀ W : ℕ, 0 < W → ∀ z ∈ bulk δ, ∀ L : ℕ, ∀ a b : Fin L,
        expandedPathBlockMoment W a b z s ≤ blockMomentEnvelope W C c (openBlockDistance a b)) ∧
      (∃ C > 0, ∃ c > 0, ∀ W L : ℕ, ∀ hW : 0 < W, ∀ hL : 0 < L,
        BoxSpatialCorrelationBound (openMatrixLaw W L) (firstBandSite hW hL)
          openSiteDistance δ (s/3) C c) := by
  obtain ⟨q,hq,hq',C,hC,c,hc,hDecay⟩ := exists_gaussianBoxBlockDecay_allWidths hδ hδ'.le
  let s := q/16
  have hs : 0 < s := by unfold s; positivity
  refine ⟨s,hs,by unfold s; linarith,?_,?_⟩
  · refine ⟨max 1 C,by positivity,((s/2)/q)*c,by positivity,?_⟩
    intro W hW z hz L a b
    have h := (hDecay W hW).smallerPower hW hC (show 0<s/2 by positivity)
      (by unfold s; linarith)
    exact (expandedPath_operator_moment W a b z hs.le).trans (h.1 z hz L a b)
  · obtain ⟨A,hA,hInverse⟩ := exists_pinnedSecondMoment_le_polynomial hδ hδ'.le
    let B := max 1 C+15*(max 1 (4*C*Real.exp c))^2
    have hB : 0<B := by unfold B; positivity
    have hq₁ : 0 < q/2 := by positivity
    have hq₂ : q/2 ≤ 1/2 := by linarith
    have hc₁ : 0 < c/2 := by positivity
    refine ⟨eigenvectorCorrelationConstant A B (c/2),?_,c/2/96,by positivity,?_⟩
    · unfold eigenvectorCorrelationConstant
      positivity
    intro W L hW hL
    rw [show s/3=q/2/24 by unfold s; ring]
    apply boxSpatialCorrelationBound_of_moments OpenAdjacent hW hL (fun _ ↦ Or.inl rfl)
      (openMatrixLaw W L) (ae_openCharpoly_separable hW) (ae_openCharpoly_coprime_principalMinors hW)
      (openMatrixLaw_eq_map_splitBoxRow W L) (firstBandSite hW hL) openBlockDistance openSiteDistance
      openBlockDistance_comm openBlockDistance_triangle openSiteDistance_le_blockDistance
      (fun b _ ht ↦ (sum_openBlockDecay_le b ht).trans (min_le_right ..))
      hq₁ hq₂ hA.le hc₁
    · exact fun z hz ↦ (hInverse W hW z hz).1 L
    · intro z hz a x side
      have hz₁ : ‖z‖ ≤ 1 := by
        change ‖z‖^2≤1-δ at hz
        nlinarith only [hδ,hz,norm_nonneg z]
      have h := lintegral_openGaussianPinnedVectors_spatial_le hW z hz₁ a x hq₁ hq₂ hc₁
        (C:=B) (lintegral_openSiteMinorGreen_le hW hq hq' hC hc (hDecay W hW) z hz a)
      cases side
      · exact h.2
      · exact h.1

end NHBandPoisson
