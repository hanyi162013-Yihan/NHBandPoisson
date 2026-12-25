module

public import NHBandPoisson.CrossoverBulkRetainedHaarLimit
public import NHBandPoisson.CrossoverBulkDividedCutoffError
public import NHBandPoisson.CrossoverCompactPrefactorEndpoints

/-! The arbitrary-rank divided density along a moving bulk center
converges for every fixed traceless microscopic offset. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "Y[" l "]" => J[l]→G
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "S" => FlagLowerEntry (k+1)→ℂ
local notation "CompactPath" => C(unitInterval,EuclideanSpace ℂ (F×F))
local notation "PositivePath" => (C(unitInterval,F→ℝ)×C(unitInterval,F→F→ℂ))
local notation "P[" l "]" => G×((J[l]→M)×(Y[l]×(Fin l→HermitianMatrixCoordinates (k+1))))

set_option maxHeartbeats 18000000 in
theorem exists_tendsto_crossoverBulkDivided_microScale_common_factor
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n) (hRank : ∀ n,k+1<r n+1)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let l n := 1+L n
    let W n := r n+1
    let p n := W n-(k+1)
    let q n := ‖a n‖^2
    let τ₀ := crossoverEffectiveRatio τ a₀
    let hτ₀ : 0<τ₀ := div_pos hτ (by linarith only [hδ,hA])
    let hT₀ : 0<τ₀/(2/3) := div_pos hτ₀ (by norm_num)
    let B := crossoverCenterCompactBridge k hT₀
    let A := crossoverCholeskyEndpointBridge hT₀ (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)
    let H := complexUnitaryHaar F
    let η := crossoverMicroscopicStrictSchurMeasure k
    let μ₀ := (H.prod η).prod ((B:Measure CompactPath).prod (A:Measure PositivePath))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    ∃ v : ℂ,v≠0 ∧ ∀ (d : F→ℂ) (_ : (diagonal d).trace=0) (m : ℕ→ℕ)
      (e : ∀ n,(F⊕Fin (m n))≃Site (k+1+p n) (l n+1))
      (i₀ : ∀ n,SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport (e n))),
      let z n (i : F) := crossoverMicroscopicTestPoint (l n+1) (W n:ℝ) (a n) (d i)
      Tendsto (fun n ↦ ((schurFlagFiniteDividedDensity (e n) (i₀ n) (z n)).toReal:ℂ)/
        (ginibreMicroscopicDividedScale (k+1) (W n*(l n+1)):ℂ)) atTop
        (𝓝 (v*(∫ x,crossoverCenterContinuumWindingSource d x*crossoverCenterContinuumBorderAt τ₀ d x ∂μ₀))) := by
  intro l W p q τ₀ hτ₀ hT₀ B A H η μ₀ hK
  obtain ⟨v,hv,HRet⟩ := exists_tendsto_crossoverBulkRetainedHaarDivided_microScale_with_radius_common_factor hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRank hRatio hK
  refine ⟨v,hv,?_⟩
  intro d hd
  let V := ‖d‖+1
  have hV : 0≤V := by unfold V; positivity
  obtain ⟨RMax,hRMax,HCut⟩ := exists_tendsto_crossoverBulkDivided_cutoffError
    hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRank hRatio hV
  obtain ⟨rGram,R,b,hrGram,hR,hRM,hb,hAR,HRet⟩ := HRet d hd RMax hRMax
  intro m e i₀ z
  have hD : ‖d‖≤V := le_add_of_nonneg_right zero_le_one
  have hErr := HCut rGram R b hrGram hR hRM hb hAR m e i₀ (fun _ ↦ d) (.of_forall fun _ ↦ ⟨hD,hd⟩)
  have hRet := HRet m e i₀
  have hLim := hRet.add hErr
  rw [add_zero] at hLim
  refine hLim.congr fun n ↦ ?_
  dsimp only
  rw [sub_div]
  abel

set_option maxHeartbeats 18000000 in
theorem exists_tendsto_crossoverBulkDivided_microScale
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n) (hRank : ∀ n,k+1<r n+1)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (d : F→ℂ) (hd : (diagonal d).trace=0) :
    let l n := 1+L n
    let W n := r n+1
    let p n := W n-(k+1)
    let q n := ‖a n‖^2
    let τ₀ := crossoverEffectiveRatio τ a₀
    let hτ₀ : 0<τ₀ := div_pos hτ (by linarith only [hδ,hA])
    let hT₀ : 0<τ₀/(2/3) := div_pos hτ₀ (by norm_num)
    let B := crossoverCenterCompactBridge k hT₀
    let A := crossoverCholeskyEndpointBridge hT₀ (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k)
    let H := complexUnitaryHaar F
    let η := crossoverMicroscopicStrictSchurMeasure k
    let μ₀ := (H.prod η).prod ((B:Measure CompactPath).prod (A:Measure PositivePath))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    ∃ v : ℂ,v≠0 ∧ ∀ (m : ℕ→ℕ)
      (e : ∀ n,(F⊕Fin (m n))≃Site (k+1+p n) (l n+1))
      (i₀ : ∀ n,SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport (e n))),
      let z n (i : F) := crossoverMicroscopicTestPoint (l n+1) (W n:ℝ) (a n) (d i)
      Tendsto (fun n ↦ ((schurFlagFiniteDividedDensity (e n) (i₀ n) (z n)).toReal:ℂ)/
        (ginibreMicroscopicDividedScale (k+1) (W n*(l n+1)):ℂ)) atTop
        (𝓝 (v*(∫ x,crossoverCenterContinuumWindingSource d x*crossoverCenterContinuumBorderAt τ₀ d x ∂μ₀))) := by
  intro l W p q τ₀ hτ₀ hT₀ B A H η μ₀ hK
  obtain ⟨v,hv,H⟩ := exists_tendsto_crossoverBulkDivided_microScale_common_factor hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRank hRatio hK
  exact ⟨v,hv,H d hd⟩

set_option maxHeartbeats 6000000 in
theorem exists_tendsto_crossoverBulkDivided_canonical_pointwise_common_factor
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n) (hRank : ∀ n,k+1<r n+1)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let l n := 1+L n
    let W n := r n+1
    let p n := W n-(k+1)
    let q n := ‖a n‖^2
    let τ₀ := crossoverEffectiveRatio τ a₀
    let hτ₀ : 0<τ₀ := div_pos hτ (by linarith only [hδ,hA])
    ∃ v : ℂ,v≠0 ∧ ∀ (d : F→ℂ) (_ : (diagonal d).trace=0) (m : ℕ→ℕ)
      (e : ∀ n,(F⊕Fin (m n))≃Site (k+1+p n) (l n+1))
      (i₀ : ∀ n,SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport (e n))),
      let z n (i : F) := crossoverMicroscopicTestPoint (l n+1) (W n:ℝ) (a n) (d i)
      Tendsto (fun n ↦ ((schurFlagFiniteDividedDensity (e n) (i₀ n) (z n)).toReal:ℂ)/
        (ginibreMicroscopicDividedScale (k+1) (W n*(l n+1)):ℂ)) atTop
        (𝓝 (v*crossoverCenterCanonicalLimit k hτ₀ d)) := by
  intro l W p q τ₀ hτ₀
  have hK (n : ℕ) : (ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef :=
    (ginibreCyclicComplexRowCovariance_bounds (sq_nonneg _) hδ
      (by linarith only [hBulk n]) (by unfold W; positivity) (l n)).1
  obtain ⟨v,hv,H⟩ := exists_tendsto_crossoverBulkDivided_microScale_common_factor hδ hδ₁ hτ a a₀ ha hA hBulk
    r L hr hL hSize hRank hRatio hK
  let c := crossoverCompactPrefactor (k+1) τ₀ (ginibreFlatCompactVolumeConstant (k+1))
  have hc : c≠0 := by
    unfold c
    rw [crossoverCompactPrefactor_eq_heatPeak_ratio _ hτ₀]
    have hT : 0<crossoverBrownianTime τ₀ := by unfold crossoverBrownianTime; positivity
    exact Complex.ofReal_ne_zero.mpr
      (div_pos (ginibreUnitarySpectralHeatPeak_pos _ _ hT) (ginibreHeatAnglePrefactor_pos _ _ hT)).ne'
  refine ⟨v/c,div_ne_zero hv hc,fun d hd m e i₀ ↦ ?_⟩
  simpa only [crossoverCenterCanonicalLimit,crossoverCenterCriticalPin,crossoverMicroscopicStrictSchurMeasure,
    ← mul_assoc,div_mul_cancel₀ _ hc,c] using H d hd m e i₀

set_option maxHeartbeats 6000000 in
theorem exists_tendsto_crossoverBulkDivided_canonical_pointwise
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n) (hRank : ∀ n,k+1<r n+1)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (d : F→ℂ) (hd : (diagonal d).trace=0) :
    let l n := 1+L n
    let W n := r n+1
    let p n := W n-(k+1)
    let q n := ‖a n‖^2
    let τ₀ := crossoverEffectiveRatio τ a₀
    let hτ₀ : 0<τ₀ := div_pos hτ (by linarith only [hδ,hA])
    ∃ v : ℂ,v≠0 ∧ ∀ (m : ℕ→ℕ)
      (e : ∀ n,(F⊕Fin (m n))≃Site (k+1+p n) (l n+1))
      (i₀ : ∀ n,SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport (e n))),
      let z n (i : F) := crossoverMicroscopicTestPoint (l n+1) (W n:ℝ) (a n) (d i)
      Tendsto (fun n ↦ ((schurFlagFiniteDividedDensity (e n) (i₀ n) (z n)).toReal:ℂ)/
        (ginibreMicroscopicDividedScale (k+1) (W n*(l n+1)):ℂ)) atTop
        (𝓝 (v*crossoverCenterCanonicalLimit k hτ₀ d)) := by
  intro l W p q τ₀ hτ₀
  obtain ⟨v,hv,H⟩ := exists_tendsto_crossoverBulkDivided_canonical_pointwise_common_factor hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRank hRatio
  exact ⟨v,hv,H d hd⟩

end NHBandPoisson
