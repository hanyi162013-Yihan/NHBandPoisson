module

public import NHBandPoisson.PinnedWeightMeanComparison
public import NHBandPoisson.PinnedWeightPolynomialBound
public import NHBandPoisson.SiteMinorSpatialDecay

/-! Uniform comparison of a pinned second weight with a nearby
ordinary subpath at a specified distance from the two cuts. -/

@[expose] public section

namespace NHBandPoisson

noncomputable def paddedPinnedWeightError (A c : ℝ) (W M : ℕ) : ℝ :=
  A*(W:ℝ)^636*Real.exp (-c*((M-1:ℕ):ℝ)/W)

theorem paddedPinnedWeightError_nonneg {A c : ℝ} (hA : 0≤A) (W M : ℕ) :
    0≤paddedPinnedWeightError A c W M := by unfold paddedPinnedWeightError; positivity

theorem exists_paddedPinnedWeightComparison {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ A>0, ∃ c>0, ∀ W>0, ∀ z∈bulk δ, ∀ M>0,
      (∀ L r s, ∀ hr : s+r≤L, ∀ a : Site W r, M≤blockDistanceToIntervalEnds a.1 →
        pinnedWeightMean OpenAdjacent (openMatrixLaw W L) (boxIntervalSiteEmbedding W s hr a) 2 z≤
          pinnedWeightMean OpenAdjacent (openMatrixLaw W r) a 2 z+paddedPinnedWeightError A c W M) ∧
      (∀ m r s, ∀ hr : s+r≤m+3, r<m+3 → ∀ a : Site W r, M≤blockDistanceToIntervalEnds a.1 →
        pinnedWeightMean Adjacent (matrixLaw W (m+3)) (boxIntervalSiteEmbedding W s hr a) 2 z≤
          pinnedWeightMean OpenAdjacent (openMatrixLaw W r) a 2 z+paddedPinnedWeightError A c W M) := by
  obtain ⟨q,hq,hq',P,hP,c,hc,hDecay⟩ := exists_siteMinor_spatialDecay_allWidths hδ hδ'
  let A := pinnedWeightDecayConstant P c/Real.pi
  let c' := c/192
  have hA : 0<A := div_pos (pinnedWeightDecayConstant_pos P hc) Real.pi_pos
  have hc' : 0<c' := by dsimp [c']; positivity
  refine ⟨A,hA,c',hc',?_⟩
  intro W hW z hz M hM
  have hz₁ : ‖z‖≤1 := by
    change ‖z‖^2≤1-δ at hz
    nlinarith [norm_nonneg z]
  have hq₂ : q≤1/2 := by linarith
  obtain ⟨hOpen,hRing⟩ := hDecay W hW z hz
  have hError (d : ℕ) (hd : M≤d) :
      pinnedWeightLocalityPrefactor W 2 P c*Real.exp (-(((c/12)/W)*(d-1:ℕ))/16)/Real.pi≤
        paddedPinnedWeightError A c' W M := by
    have hCast : ((M-1:ℕ):ℝ)≤((d-1:ℕ):ℝ) := by exact_mod_cast Nat.sub_le_sub_right hd 1
    have hExp : Real.exp (-(((c/12)/W)*(d-1:ℕ))/16)≤Real.exp (-c'*((M-1:ℕ):ℝ)/W) := by
      apply Real.exp_le_exp.mpr
      calc
        _≤ -(((c/12)/W)*(M-1:ℕ))/16 := by gcongr
        _=_ := by dsimp [c']; ring
    unfold paddedPinnedWeightError A
    calc
      _≤pinnedWeightDecayConstant P c*(W:ℝ)^636*Real.exp (-c'*((M-1:ℕ):ℝ)/W)/Real.pi :=
        div_le_div_of_nonneg_right (mul_le_mul
          (pinnedWeightLocalityPrefactor_le_polynomial hW (by decide) P hc) hExp (Real.exp_nonneg _)
          (mul_nonneg (pinnedWeightDecayConstant_pos P hc).le (by positivity))) Real.pi_pos.le
      _=_ := by ring
  constructor
  · intro L r s hr a ha
    have h := (abs_pinnedWeightMean_open_interval_sub_le hW z hz₁ s hr a (hM.trans_le ha) 2
      (by decide) (by decide) hq hq₂ hP hc (hOpen r a) (hOpen L _)).trans (hError _ ha)
    linarith [(le_abs_self _).trans h]
  · intro m r s hr hr' a ha
    have h := (abs_pinnedWeightMean_ring_interval_sub_le hW z hz₁ s hr hr' a (hM.trans_le ha) 2
      (by decide) (by decide) hq hq₂ hP hc (hOpen r a) (hRing m _)).trans (hError _ ha)
    linarith [(le_abs_self _).trans h]

end NHBandPoisson
