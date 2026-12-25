module

public import NHBandPoisson.PinnedWeightCoreAggregation
public import NHBandPoisson.BoxSecondInverseMarkFromSum
public import NHBandPoisson.PinnedWeightLogarithmicPadding

/-! Reduce the two width-uniform bounds in Proposition 5.1 to a
polynomial range of ordinary path lengths. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

def OpenShortPathPinnedSecondBound (δ C : ℝ) (R : ℕ) : Prop :=
  ∀ W L : ℕ, 0<W → R≤L → L≤W^144 →
    ∀ᵐ z : ℂ ∂volume, z∈bulk δ →
      (∑ a : Site W L, pinnedWeightMean OpenAdjacent (openMatrixLaw W L) a 2 z)≤C*W*L

theorem exists_inverseMarkBounds_of_shortPathPinnedBound {δ C : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hC : 0≤C) {R : ℕ} (hR : 0<R)
    (hShort : OpenShortPathPinnedSecondBound δ C R) :
    ∃ C'≥0, ∃ B≥0, OpenSecondInverseMarkBound δ C' R ∧
      ReferenceRingSecondInverseMarkBound δ C' B := by
  obtain ⟨A,hA,c,hc,hCompare⟩ := exists_paddedPinnedWeightComparison hδ hδ'
  obtain ⟨P,hP,hPoly⟩ := exists_pinnedSecondMoment_le_polynomial hδ hδ'
  let D : ℝ := max 2 (636/c)
  have hD : 2≤D := le_max_left _ _
  have hD' : 636≤c*D := by
    have h := (div_le_iff₀ hc).mp (le_max_right 2 (636/c))
    simpa [D,mul_comm] using h
  obtain ⟨N,hN⟩ := exists_nat_gt (3*(2*D+2))
  let W₀ : ℕ := max R N
  obtain ⟨S,hS,hSmall⟩ := exists_boxSecondInverseMark_le_boundedWidths hδ hδ' W₀
  let B := 3*(D+4)+1
  let C' := S+6*C+A+2*P*(2*D+2)
  have hB : 0≤B := by dsimp [B]; linarith
  have hRem : 0≤2*P*(2*D+2) := mul_nonneg (by positivity) (by linarith)
  have hC' : 0≤C' := by dsimp [C']; linarith
  have hShortC : C≤C' := by dsimp [C']; linarith
  have hSmallC : S≤C' := by dsimp [C']; linarith
  have hRingC : 3*C+A≤C' := by dsimp [C']; linarith
  have hPadding (W : ℕ) (hW : 0<W) (hLarge : W₀<W) :
      R≤pinnedWeightPadding D W ∧ 3*pinnedWeightPadding D W≤W^144 := by
    have hRN : R≤W := (le_max_left _ _).trans hLarge.le
    have hNW : N≤W := (le_max_right _ _).trans hLarge.le
    have hW' : (1:ℝ)≤W := by exact_mod_cast hW
    have hReal : 3*(2*D+2)≤(W:ℝ) := hN.le.trans (by exact_mod_cast hNW)
    refine ⟨hRN.trans (le_pinnedWeightPadding hD hW),?_⟩
    have hMul := mul_le_mul_of_nonneg_left (pinnedWeightPadding_le_quadratic (D := D) (by linarith) hW)
      (by norm_num : (0:ℝ)≤3)
    have hMul' := mul_le_mul_of_nonneg_right hReal (sq_nonneg (W:ℝ))
    have hBound : 3*(pinnedWeightPadding D W:ℝ)≤(W:ℝ)^3 := by linarith only [hMul,hMul']
    exact_mod_cast hBound.trans (pow_le_pow_right₀ hW' (by decide : 3≤144))
  have hShortAE (W : ℕ) (hW : 0<W) :
      ∀ᵐ z : ℂ ∂volume, ∀ L : ℕ, R≤L → L≤W^144 → z∈bulk δ →
        (∑ a : Site W L, pinnedWeightMean OpenAdjacent (openMatrixLaw W L) a 2 z)≤C*W*L := by
    refine ae_all_iff.mpr (fun L ↦ ?_)
    by_cases hL : R≤L ∧ L≤W^144
    · filter_upwards [hShort W L hW hL.1 hL.2] with z hz
      exact fun _ _ ↦ hz
    · exact Filter.Eventually.of_forall fun z hh hh' _ ↦ (hL ⟨hh,hh'⟩).elim
  refine ⟨C',hC',B,hB,?_,?_⟩
  · intro W L hW hL
    have hL' := hR.trans_le hL
    by_cases hSmallW : W≤W₀
    · filter_upwards [(hSmall W hW hSmallW).1 L hL'] with z hz
      exact fun hzδ ↦ (hz hzδ).trans (ENNReal.ofReal_le_ofReal hSmallC)
    have hLarge : W₀<W := lt_of_not_ge hSmallW
    apply ae_boxSecondInverseMark_le_of_sum_pinnedWeightMean OpenAdjacent (openMatrixLaw W L) hW hL'
      (fun _ ↦ Or.inl rfl) (ae_openCharpoly_separable hW) (ae_openCharpoly_coprime_principalMinors hW)
      (openMatrixLaw_eq_map_splitBoxRow W L) hC'
    filter_upwards [hShortAE W hW] with z hz
    intro hzδ
    by_cases hShortL : L≤W^144
    · exact (hz L hL hShortL hzδ).trans (by gcongr)
    have hLong : W^144≤L := (lt_of_not_ge hShortL).le
    let M := pinnedWeightPadding D W
    have hM : 0<M := pinnedWeightPadding_pos D W
    obtain ⟨hMR,hPM⟩ := hPadding W hW hLarge
    have hML : M≤L := by omega
    have hError : paddedPinnedWeightError A c W M≤A := paddedPinnedWeightError_logarithmic_le hA.le hc hD' hW
    have hSum := sum_pinnedWeightMean_open_padded_le hM hML z hC hA.le
      (show 0≤P*(W:ℝ)^140 by positivity)
      (fun r hr₁ hr₂ ↦ hz r (hMR.trans hr₁) (hr₂.trans hPM) hzδ)
      (fun a _ ↦ (hPoly W hW z hzδ).1 L a)
      (fun j a ha hr ↦ ((hCompare W hW z hzδ M hM).1 L _ _ hr a ha).trans
        (add_le_add_right hError _))
    have hW' : (1:ℝ)≤W := by exact_mod_cast hW
    have hScale : (W:ℝ)^142≤L := by
      exact (pow_le_pow_right₀ hW' (by decide : 142≤144)).trans (by exact_mod_cast hLong)
    have hTail : 2*(P*(W:ℝ)^140*W)*(M:ℝ)≤2*P*(2*D+2)*W*L := by
      calc
        _≤2*(P*(W:ℝ)^140*W)*((2*D+2)*(W:ℝ)^2) :=
          mul_le_mul_of_nonneg_left (pinnedWeightPadding_le_quadratic (D := D) (by linarith) hW) (by positivity)
        _=2*P*(2*D+2)*W*((W:ℝ)^142) := by ring
        _≤_ := mul_le_mul_of_nonneg_left hScale (by positivity)
    refine hSum.trans ((add_le_add_right hTail _).trans ?_)
    have hGap : 0≤S*(W:ℝ)*L := by positivity
    dsimp [C']
    linarith only [hGap]
  · intro W L hW hL hScale
    by_cases hSmallW : W≤W₀
    · filter_upwards [(hSmall W hW hSmallW).2 L (by omega)] with z hz
      exact fun hzδ ↦ (hz hzδ).trans (ENNReal.ofReal_le_ofReal hSmallC)
    have hLarge : W₀<W := lt_of_not_ge hSmallW
    obtain ⟨m,rfl⟩ : ∃ m, L=m+3 := ⟨L-3,by omega⟩
    let M := pinnedWeightPadding D W
    have hM : 0<M := pinnedWeightPadding_pos D W
    obtain ⟨hMR,hPM⟩ := hPadding W hW hLarge
    have hMR' : R≤3*M := by omega
    have hL' : 3*M<m+3 := by
      have hMP := pinnedWeightPadding_le_scale (show 0≤D by linarith) hW
      have hLog : 0<Real.log (2*(W:ℝ)) := lt_of_lt_of_le (by norm_num) (half_le_pinnedWeightLog hW)
      have hTerm : 0<(W:ℝ)*Real.log (2*(W:ℝ)) := mul_pos (by exact_mod_cast hW) hLog
      have hLt : 3*(M:ℝ)<((m+3:ℕ):ℝ) := by dsimp [B] at hScale; linarith only [hMP,hScale,hTerm]
      exact_mod_cast hLt
    have hRng : 0+3*M≤m+3 := by omega
    have hError : paddedPinnedWeightError A c W M≤A := paddedPinnedWeightError_logarithmic_le hA.le hc hD' hW
    apply ae_boxSecondInverseMark_le_of_sum_pinnedWeightMean Adjacent (matrixLaw W (m+3)) hW
      (by omega) (fun _ ↦ Or.inl rfl) (ae_charpoly_separable hW)
      (ae_charpoly_coprime_principalMinors hW (by omega)) (matrixLaw_eq_map_splitBoxRow W (m+3)) hC'
    have hComp : ∀ᵐ z : ℂ ∂volume, z∈bulk δ → ∀ a : Site W (3*M), M≤blockDistanceToIntervalEnds a.1 →
        pinnedWeightMean Adjacent (matrixLaw W (m+3)) (boxIntervalSiteEmbedding W 0 hRng a) 2 z≤
          pinnedWeightMean OpenAdjacent (openMatrixLaw W (3*M)) a 2 z+A :=
      Filter.Eventually.of_forall fun z hz a ha ↦
        ((hCompare W hW z hz M hM).2 m (3*M) 0 hRng hL' a ha).trans (add_le_add_right hError _)
    filter_upwards [ae_sum_pinnedWeightMean_ring_middle_le hW (by omega) hM hRng
      (hShort W (3*M) hW hMR' hPM) hComp] with z hz
    exact fun hzδ ↦ (hz hzδ).trans (by gcongr)


/-- The Poisson conclusion only needs the bulk density lower bound and
the ordinary short-path second moment. -/
theorem theorem1_4_of_shortPathPinnedBound
    (hLower : ∀ δ : ℝ, 0<δ → δ<1 →
      ∃ c>0, ∀ W : ℕ, 1≤W → ∀ z∈bulk δ, c≤bulkMeanDensityLimit W z)
    (hShort : ∀ δ : ℝ, 0<δ → δ<1 →
      ∃ C≥0, ∃ R : ℕ, 0<R ∧ OpenShortPathPinnedSecondBound δ C R) :
    Theorem1_4 := by
  apply theorem1_4_of_inverseMoments hLower
  intro δ hδ hδ'
  obtain ⟨C,hC,R,hR,h⟩ := hShort δ hδ hδ'
  obtain ⟨C',hC',B,hB,hOpen,hRing⟩ := exists_inverseMarkBounds_of_shortPathPinnedBound hδ hδ'.le hC hR h
  exact ⟨C',hC',B,hB,R,hR,hOpen,hRing⟩

end NHBandPoisson
