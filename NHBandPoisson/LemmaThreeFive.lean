module

public import NHBandPoisson.PinnedRowSharedInterval
public import NHBandPoisson.IntervalCutSiteScale

/-! Lemma 3.5 at the scalar-site scale. The same conditioned Gaussian
coordinates are used on either side of the restriction. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

private theorem ofReal_blockEnvelope_le_siteEnvelope {W D h p : ℕ}
    (hW : 0<W) {A c : ℝ} (hA : 0≤A) (hc : 0≤c) (hD : h≤(D+1)*W) :
    ENNReal.ofReal (A*(W:ℝ)^p*Real.exp (-c*(D:ℝ)/W)) ≤
      ENNReal.ofReal ((A*Real.exp c)*(W:ℝ)^p*Real.exp (-c*(h:ℝ)/(W:ℝ)^2)) := by
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left (exp_blockRate_le_siteRate hW hc hD) (by positivity)).trans_eq (by ring)

/-- The two pinned weights differ in expectation by a polynomial in the
width times an exponential in the scalar distance divided by the squared width. -/
theorem exists_pinnedRowWeight_locality_siteScale {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ A>0, ∃ c>0, ∀ W : ℕ, 0<W → ∀ z∈bulk δ,
      (∀ ℓ r s : ℕ, ∀ hr : s+r≤ℓ, ∀ a : Site W r, ∀ h≤openIntervalSiteCutMargin ℓ s a,
        ∀ k : ℕ, 1≤k → k≤2 →
        let e := boxIntervalSiteEmbedding W s hr
        let T := gaussianPinnedSampleRestrictNoise OpenAdjacent e a
          (fun y ↦ (openAdjacent_boxInterval_iff s hr a.1 y.1).mpr)
        (∫⁻ p,ENNReal.ofReal |gaussianPinnedSampleWeight OpenAdjacent z (e a) k p-
            gaussianPinnedSampleWeight OpenAdjacent z a k (T p)|
          ∂gaussianPinnedSampleLaw OpenAdjacent (e a) (openMatrixLaw W ℓ))≤
          ENNReal.ofReal (A*(W:ℝ)^636*Real.exp (-c*(h:ℝ)/(W:ℝ)^2))) ∧
      (∀ m r s : ℕ, ∀ hr : s+r≤m+3, ∀ hr' : r<m+3, ∀ a : Site W r, ∀ h≤siteDistanceToIntervalEnds a,
        ∀ k : ℕ, 1≤k → k≤2 →
        let e := boxIntervalSiteEmbedding W s hr
        let T := gaussianPinnedSampleRestrictNoise Adjacent e a
          (fun y ↦ (adjacent_boxInterval_iff s hr hr' a.1 y.1).mpr)
        (∫⁻ p,ENNReal.ofReal |gaussianPinnedSampleWeight Adjacent z (e a) k p-
            gaussianPinnedSampleWeight OpenAdjacent z a k (T p)|
          ∂gaussianPinnedSampleLaw Adjacent (e a) (matrixLaw W (m+3)))≤
          ENNReal.ofReal (A*(W:ℝ)^636*Real.exp (-c*(h:ℝ)/(W:ℝ)^2))) := by
  obtain ⟨A,hA,c,hc,hAll⟩ := exists_pinnedRowWeight_locality_allWidths hδ hδ'
  refine ⟨A*Real.exp c,by positivity,c,hc,?_⟩
  intro W hW z hz
  obtain ⟨hOpen,hRing⟩ := hAll W hW z hz
  constructor
  · intro ℓ r s hr a h hh k hk hk'
    exact (hOpen ℓ r s hr a k hk hk').trans
      (ofReal_blockEnvelope_le_siteEnvelope hW hA.le hc.le (hh.trans (openIntervalSiteCutMargin_le ℓ s a)))
  · intro m r s hr hr' a h hh k hk hk'
    exact (hRing m r s hr hr' a k hk hk').trans
      (ofReal_blockEnvelope_le_siteEnvelope hW hA.le hc.le (hh.trans (siteDistanceToIntervalEnds_le a)))

/-- The diagonal Green function changes by an exponentially small
amount at the same scalar-site scale. -/
theorem exists_cutGreenDiagonal_locality_siteScale {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ A>0, ∃ c>0, ∀ W : ℕ, 0<W → ∀ z∈bulk δ,
      (∀ ℓ r s : ℕ, ∀ hr : s+r≤ℓ, ∀ a : Site W r, ∀ h≤openIntervalSiteCutMargin ℓ s a,
        (∫⁻ X, ENNReal.ofReal ‖boxIntervalGreenDifference (boxIntervalSiteEmbedding W s hr) z a a X‖
          ∂openMatrixLaw W ℓ) ≤ ENNReal.ofReal (A*(W:ℝ)^39*Real.exp (-c*(h:ℝ)/(W:ℝ)^2))) ∧
      (∀ m r s : ℕ, ∀ hr : s+r≤m+3, r<m+3 → ∀ a : Site W r, ∀ h≤siteDistanceToIntervalEnds a,
        (∫⁻ X, ENNReal.ofReal ‖boxIntervalGreenDifference (boxIntervalSiteEmbedding W s hr) z a a X‖
          ∂matrixLaw W (m+3)) ≤ ENNReal.ofReal (A*(W:ℝ)^39*Real.exp (-c*(h:ℝ)/(W:ℝ)^2))) := by
  obtain ⟨q,hq,hq',C,hC,c,hc,hDecay⟩ := exists_gaussianBoxBlockDecay_allWidths hδ hδ'
  let A := 1440*(max 1 C)^2
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨A*Real.exp (c/9),by positivity,c/9,by positivity,?_⟩
  intro W hW z hz
  constructor
  · intro ℓ r s hr a h hh
    have hG := lintegral_openIntervalGreenDiagonal_norm_le hW z s hr a (openIntervalCutMargin ℓ s a.1)
      hq hq' hC hc.le hz (hDecay W hW) (openIntervalCutMargin_le_crossing s hr a)
    exact hG.trans (ofReal_blockEnvelope_le_siteEnvelope hW hA.le (by positivity)
      (hh.trans (openIntervalSiteCutMargin_le ℓ s a)))
  · intro m r s hr hr' a h hh
    have hG := lintegral_ringIntervalGreenDiagonal_norm_le hW z s hr hr' a (blockDistanceToIntervalEnds a.1)
      hq hq' hC hc.le hz (hDecay W hW)
      (fun u v hu ↦ blockDistanceToIntervalEnds_le a u (adjacent_intervalExterior_boundary s hr u v hu))
    exact hG.trans (ofReal_blockEnvelope_le_siteEnvelope hW hA.le (by positivity)
      (hh.trans (siteDistanceToIntervalEnds_le a)))

end NHBandPoisson
