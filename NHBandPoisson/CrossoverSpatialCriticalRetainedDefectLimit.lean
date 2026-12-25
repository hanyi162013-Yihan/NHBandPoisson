module

public import NHBandPoisson.CrossoverSpatialRetainedDefectLimit
public import NHBandPoisson.CrossoverSpatialCriticalDefectFrameMoments
public import NHBandPoisson.CrossoverPositiveFrameContiguity

/-! At positive finite aspect ratio, the true normalizer has a positive
limit. This extends the retained-chart defect bound to the critical
spatial scale. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Matrix
open scoped ENNReal Topology BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

theorem exists_tendsto_crossoverSpatialCriticalRetainedDefectMass_below_cutoffs (k : ℕ)
    {D₀ A₀ γ : ℝ} (hD₀ : 0 ≤ D₀) (hγ : 0 < γ)
    {βMax rMax qMax : ℝ} (hβMax : 0 < βMax) (hrMax : 0 < rMax) (hqMax : 0 < qMax)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n => (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ)) :
    ∃ β r q : ℝ, 0 < β ∧ 0 < r ∧ 0 < q ∧ β ≤ βMax ∧ r ≤ rMax ∧ q ≤ qMax ∧
    ∀ (z : (n : ℕ) → F[k] → ℂ) (D : ℕ → M[k]) (a : (n : ℕ) → J[l n] → ℂ) (ε : ℕ → ℝ),
    (∀ᶠ n in atTop, Matrix.diagonal (z n) = (ε n:ℂ) • D n ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 ∧
      (∀ i, ‖a n i‖ ≤ A₀) ∧ (∀ i, ginibreHilbertSchmidtSq (D n-a n i • (1:M[k])) ≤ D₀)) →
    ∀ (U : (n : ℕ) → X[k,l n] → N[k,l n]),
    (∀ᶠ n in atTop, ∀ x ∈ ginibreFrameClippingBox β,
      let V := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      (U n x)ᴴ*(U n x) = 1 ∧ (U n x)*(U n x)ᴴ+V*Vᴴ = 1) →
    ∀ (g : (n : ℕ) → X[k,l n] → ℝ≥0∞), (∀ n, Measurable (g n)) →
    ∀ {M : ℝ≥0∞}, M ≠ ⊤ →
    (∀ᶠ n in atTop, (∫⁻ x in ginibreFrameClippingBox β, g n x^2
      ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) ≤ M) →
    ∀ s : ℝ, Tendsto (fun n =>
      ∫⁻ x in ginibreFrameClippingBox β, g n x *
        crossoverSpatialPhysicalDefectStrictMass k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s
          ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) atTop (𝓝 0) := by
  have hWide : Tendsto (fun n => (W n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  obtain ⟨c,hc,hMass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k
    (fun _ => 0) (q₀ := 0) (δ := 1) le_rfl (by norm_num) le_rfl
    (fun _ => le_rfl) (fun _ => by norm_num) tendsto_const_nhds l W hl hWpos hWide hγ hRatio
  let H := γ+1
  have hH : 0 < H := by unfold H; linarith
  let m := ENNReal.ofReal (c/2)
  have hm : m ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hc)).ne'
  obtain ⟨τ,hτ,HFrame⟩ :=
    exists_lintegral_crossoverSpatialDefectSchurFrameEnvelope_pow_le_of_ratio_le k hH.le hm
  obtain ⟨β,η,r,q,hβ,hη,hr,hq,hηH,hβCap,hrCap,hqCap,hLim⟩ :=
    exists_tendsto_crossoverSpatialRetainedDefectMass_below_cutoffs k
      (A₀ := A₀) (ηmin := H) hD₀ hH hτ.le hβMax hrMax hqMax
      (fun l W => m ≤ ginibreFrameTrueTangentMeasure k l W 0 Set.univ) (by
        intro K C hK hC
        obtain ⟨β₀,F,hβ₀,hF,hMom⟩ := HFrame 2 hK hC
        refine ⟨0,β₀,H,F,hβ₀,hH,le_rfl,hF,?_⟩
        intro l W hL _ hWide hRatio hLow β hβ hCut
        exact hMom hL hWide hRatio hLow hβ hCut)
  refine ⟨β,r,q,hβ,hr,hq,hβCap,hrCap,hqCap,hLim l W hl hW ?_ ?_⟩
  · have hγH : γ < H := by unfold H; linarith
    filter_upwards [hRatio.eventually_le_const hγH] with n hn
    exact (div_le_iff₀ (Nat.cast_pos.mpr (hWpos n))).mp
      (hn.trans (by simpa only [min_self] using hηH))
  · exact hMass.eventually_const_le ((ENNReal.ofReal_lt_ofReal_iff hc).mpr (half_lt_self hc))

theorem exists_tendsto_crossoverSpatialRetainedDefectMass_of_ratio_tendsto (k : ℕ)
    {D₀ A₀ γ : ℝ} (hD₀ : 0 ≤ D₀) (hγ : 0 < γ)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n => (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ)) :
    ∃ β r q : ℝ, 0 < β ∧ 0 < r ∧ 0 < q ∧
    ∀ (z : (n : ℕ) → F[k] → ℂ) (D : ℕ → M[k]) (a : (n : ℕ) → J[l n] → ℂ) (ε : ℕ → ℝ),
    (∀ᶠ n in atTop, Matrix.diagonal (z n) = (ε n:ℂ) • D n ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 ∧
      (∀ i, ‖a n i‖ ≤ A₀) ∧ (∀ i, ginibreHilbertSchmidtSq (D n-a n i • (1:M[k])) ≤ D₀)) →
    ∀ (U : (n : ℕ) → X[k,l n] → N[k,l n]),
    (∀ᶠ n in atTop, ∀ x ∈ ginibreFrameClippingBox β,
      let V := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      (U n x)ᴴ*(U n x) = 1 ∧ (U n x)*(U n x)ᴴ+V*Vᴴ = 1) →
    ∀ (g : (n : ℕ) → X[k,l n] → ℝ≥0∞), (∀ n, Measurable (g n)) →
    ∀ {M : ℝ≥0∞}, M ≠ ⊤ →
    (∀ᶠ n in atTop, (∫⁻ x in ginibreFrameClippingBox β, g n x^2
      ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) ≤ M) →
    ∀ s : ℝ, Tendsto (fun n =>
      ∫⁻ x in ginibreFrameClippingBox β, g n x *
        crossoverSpatialPhysicalDefectStrictMass k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s
          ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) atTop (𝓝 0) := by
  obtain ⟨β,r,q,hβ,hr,hq,_,_,_,hTail⟩ :=
    exists_tendsto_crossoverSpatialCriticalRetainedDefectMass_below_cutoffs k (A₀:=A₀)
      hD₀ hγ (βMax:=1) (rMax:=1) (qMax:=1) zero_lt_one zero_lt_one zero_lt_one
      l W hl hW hWpos hRatio
  exact ⟨β,r,q,hβ,hr,hq,hTail⟩

end NHBandPoisson
