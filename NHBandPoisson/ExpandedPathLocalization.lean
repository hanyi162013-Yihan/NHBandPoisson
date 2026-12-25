module

public import NHBandPoisson.ExpandedPathLocalizationMarks
public import NHBandPoisson.ExpandedPathLocalizationDecay
public import NHBandPoisson.ExpandedPathLocalizationTrace

/-! Theorem 3.7 of the expanded paper. This is the ordinary, nonperiodic
path statement for all block counts, including the single block case. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem expandedPath_envelopes {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∃ c > 0, ∀ D : ℝ, 0 < D → ∃ K > (0:ℝ), ∀ W L : ℕ, 0 < W → 0 < L →
      ∀ M ≥ W*L, ∃ E : Set (BandMatrix W L), MeasurableSet E ∧
        openMatrixLaw W L Eᶜ ≤ ENNReal.ofReal (C * (M:ℝ)^(-D)) ∧
        ∀ X ∈ E, HasBulkEigenvectorEnvelopes openSiteDistance δ ((M:ℝ)^K) c X := by
  obtain ⟨C,hC,c,hc,H⟩ := (theorem3_8 hδ hδ').simultaneousEnvelopes
  refine ⟨C,hC,c,hc,?_⟩
  intro D hD
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c/Real.log 2 + (D+389),by positivity,?_⟩
  intro W L hW hL M hM
  obtain ⟨E,hE,hProb,hVec⟩ := H D hD W L hW hL M hM
  refine ⟨E,hE,hProb,?_⟩
  intro X hX z hz r s hr hs he hf x y hx
  by_cases h2 : 2 ≤ M
  · have hm : (2:ℝ) ≤ M := by exact_mod_cast h2
    have hpos : 0 < (M:ℝ) := by linarith
    refine (hVec X hX z hz r s hr hs he hf x y hx).trans ?_
    rw [Real.rpow_add hpos (c/Real.log 2) (D+389)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    rw [Real.rpow_def_of_pos hpos,Real.exp_le_exp]
    exact le_trans (le_of_eq (by field_simp : c = Real.log 2 * (c / Real.log 2)))
      (mul_le_mul_of_nonneg_right (Real.log_le_log (by norm_num) hm) (by positivity))
  · have hsize : L * W = 1 := by
      have : 0 < W * L := Nat.mul_pos hW hL
      rw [Nat.mul_comm]; omega
    have hm : M = 1 := by rw [Nat.mul_comm,hsize] at hM; omega
    have heq : linearSiteIndex W L x = linearSiteIndex W L y := by
      apply Fin.ext
      have hx' := (linearSiteIndex W L x).isLt
      have hy' := (linearSiteIndex W L y).isLt
      omega
    rw [openSiteDistance,heq,openBlockDistance_self,hm]
    simpa using (pi_norm_le_iff_of_nonneg zero_le_one).mp (norm_le_one_of_totalMass_eq_one hs) y

/-- The same mass bound in the scalar-shift prescription of Definition 2.1.
The weighting is by the density of the independent Gaussian trace. -/
theorem expandedPath_trace_localization {W L : ℕ} (hW : 0 < W) (hL : 0 < L) (left : Bool)
    (z : ℂ) (hz : ‖z‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    let i : Site W L := (⟨0,hL⟩,⟨0,hW⟩)
    let S := openThresholdLocalizedLineMarks W L 51200000009 ε
    ((W*L:ℕ):ℝ≥0∞) * (finiteOpenDensity W L z * ENNReal.ofReal (1-ε)) ≤
      ∫⁻ X, ∑ j, S.indicator (fun _ ↦ (1:ℝ≥0∞))
        (expandedPathProjector i left (X-orderedEigenvalues X j • 1)) *
        circularGaussianDensity (traceShiftVariance W L) (z-orderedEigenvalues X j)
          ∂centeredOpenLaw W L := by
  intro i S
  have hS : MeasurableSet S := measurableSet_openThresholdLocalizedLineMarks _ _ _ _
  let F := S.indicator (fun _ ↦ (1:ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hS
  have hB (P) : F P ≤ 1 := by by_cases hp : P ∈ S <;> simp [F,hp]
  refine le_trans ?_ (expandedPath_trace_formula hW hL left z hF hB).le
  dsimp only [F]
  rw [lintegral_indicator_const hS,one_mul]
  refine mul_le_mul_right (mul_le_mul_right ?_ _) _
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ W from hW)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ L from hL)
  cases left
  · exact openRightPointwiseEigenlineKernel_threshold_localized m l z hz hε hε'
  · exact openLeftPointwiseEigenlineKernel_threshold_localized m l z hz hε hε'

structure ExpandedPathLocalizationBounds (δ : ℝ) : Prop where
  massLocalization :
    ∃ C > 0, ∀ m n : ℕ, ∀ z ∈ bulk δ, ∀ ε : ℝ, 0 < ε → ε < 1/2 →
      ENNReal.ofReal (1-ε) ≤ openRightPointwiseEigenlineKernel m n z
        (openThresholdLocalizedLineMarks (m+1) (n+1) C ε) ∧
      ENNReal.ofReal (1-ε) ≤ openLeftPointwiseEigenlineKernel m n z
        (openThresholdLocalizedLineMarks (m+1) (n+1) C ε)
  largeWidthResolvent :
    ∃ C > 0, ∃ W₀ : ℕ, ∀ W ≥ W₀, ∀ z ∈ bulk δ, ∀ L : ℕ, ∀ a b : Fin L,
      expandedPathBlockMoment W a b z (3/2) ≤
        ENNReal.ofReal (C*(W:ℝ)^14 * Real.exp (-(openBlockDistance a b:ℝ)/(64*W)))
  leastSingularValue :
    ∃ C > 0, ∃ W₀ : ℕ, ∀ W ≥ W₀, ∀ z ∈ bulk δ, ∀ L : ℕ, ∀ t ≥ 0,
      openMatrixLaw W L (leastSingularSublevel W L z t) ≤
        ENNReal.ofReal (C*(W:ℝ)^14*(L:ℝ)*min (L:ℝ) (1+(W:ℝ))*t^(3/2:ℝ))
  resolventAndCorrelations :
    ∃ s > 0, s ≤ 1 ∧
      (∃ C > 0, ∃ c > 0, ∀ W : ℕ, 0 < W → ∀ z ∈ bulk δ, ∀ L : ℕ, ∀ a b : Fin L,
        expandedPathBlockMoment W a b z s ≤ blockMomentEnvelope W C c (openBlockDistance a b)) ∧
      (∃ C > 0, ∃ c > 0, ∀ W L : ℕ, ∀ hW : 0 < W, ∀ hL : 0 < L,
        BoxSpatialCorrelationBound (openMatrixLaw W L) (firstBandSite hW hL)
          openSiteDistance δ (s/3) C c)
  simultaneousEnvelopes :
    ∃ C > 0, ∃ c > 0, ∀ D : ℝ, 0 < D → ∃ K > (0:ℝ), ∀ W L : ℕ, 0 < W → 0 < L →
      ∀ M ≥ W*L, ∃ E : Set (BandMatrix W L), MeasurableSet E ∧
        openMatrixLaw W L Eᶜ ≤ ENNReal.ofReal (C * (M:ℝ)^(-D)) ∧
        ∀ X ∈ E, HasBulkEigenvectorEnvelopes openSiteDistance δ ((M:ℝ)^K) c X

/-- The localization length is C ε⁻² log²(2/ε) W(W+1) sites on an
ordinary interval. The bounds use the path distances throughout. -/
theorem expanded_theorem3_7 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ExpandedPathLocalizationBounds δ := by
  refine ⟨?_,expandedPath_largeWidth hδ hδ',?_,expandedPath_common_decay hδ hδ',
    expandedPath_envelopes hδ hδ'⟩
  · refine ⟨51200000009, by norm_num,?_⟩
    intro m n z hz ε hε hε'
    have hZ : ‖z‖ ≤ 1 := by
      change ‖z‖^2 ≤ 1-δ at hz
      nlinarith only [hz,hδ,norm_nonneg z]
    exact ⟨openRightPointwiseEigenlineKernel_threshold_localized m n z hZ hε hε',
      openLeftPointwiseEigenlineKernel_threshold_localized m n z hZ hε hε'⟩
  · obtain ⟨C,hC,W₀,H⟩ := (theorem3_8 hδ hδ').leastSingularValue
    exact ⟨C,hC,max W₀ 2,fun W hW ↦ H W (by omega) (by omega)⟩

end NHBandPoisson
