module

public import NHBandPoisson.CrossoverSpatialCriticalPinReferenceMass
public import NHBandPoisson.CrossoverSpatialPhysicalPinDifferenceMass

/-! The integrated regular comparison tends to zero on bounded frame
tubes with vanishing local radii, uniformly over bounded scalar arrays. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

theorem crossoverSpatialPhysicalPinReferenceMass_mono {k l W : ℕ} (x : X[k,l])
    {r₁ r₂ q₁ q₂ : ℝ} (hr : r₁ ≤ r₂) (hq : q₁ ≤ q₂) :
    crossoverSpatialPhysicalPinReferenceMass k l W x r₁ q₁ ≤
      crossoverSpatialPhysicalPinReferenceMass k l W x r₂ q₂ := by
  let R (y : J[l] → H[k]) := fun i ↦ hermitianMatrixOfCoordinates (y i)
  let S (r : ℝ) := crossoverSpatialRadialProductCone (k+1) (l+1) ∩ {y | ∀ i, ‖R y i-1‖ ≤ r}
  let A (q : ℝ) := {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
  have hS : S r₁ ⊆ S r₂ := fun y hy ↦ ⟨hy.1,fun i ↦ (hy.2 i).trans hr⟩
  have hA : A q₁ ⊆ A q₂ := fun Y hY i ↦ (hY i).trans_le hq
  unfold crossoverSpatialPhysicalPinReferenceMass
  apply mul_le_mul' le_rfl
  refine (lintegral_mono fun y ↦ ?_).trans (lintegral_mono_set hS)
  exact mul_le_mul' le_rfl (ENNReal.div_le_div_right (lintegral_mono_set hA) _)

set_option maxHeartbeats 6800000 in
theorem exists_eventually_crossoverSpatialCriticalRegularPinDifferenceMass_le (k : ℕ)
    {γ H K B : ℝ} (hγ : 0 < γ) (hH : 0 < H) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ)) :
    ∃ β : ℝ, 0 < β ∧
    ∀ (s r q : ℕ → ℝ), Tendsto s atTop (𝓝 0) →
      (∀ᶠ n in atTop, 0 ≤ s n ∧ r n ≤ s n ∧ q n ≤ (s n)^2) →
    ∀ (E : (n : ℕ) → Set X[k,l n]), (∀ n, MeasurableSet (E n)) →
      (∀ᶠ n in atTop, E n ⊆ ginibreFrameClippingBox β) →
      (∀ᶠ n in atTop, ∀ x ∈ E n,
        (∀ i, ‖ginibreFrameAnchoredPrefix x i‖ ≤ H ∧ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖ ≤ H) ∧
        (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ s n)) →
    ∀ (ξ : (n : ℕ) → F[k] → ℂ)
      (a : (n : ℕ) → J[l n] → ℂ) (V : (n : ℕ) → X[k,l n] → N[k,l n]),
      (∀ᶠ n in atTop, (∀ i, ‖a n i‖ ≤ K) ∧ ‖Matrix.diagonal (ξ n)‖ ≤ B ∧
        ∀ x ∈ E n, (V n x)ᴴ*(V n x) = 1 ∧
        let U := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
        (V n x)*(V n x)ᴴ+U*Uᴴ = 1) →
      ∃ c : ℕ → ℝ≥0∞, Tendsto c atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ (T : X[k,l n] → M[k]),
          (∀ x ∈ E n, ‖T x‖ ≤ B ∧ (T x).trace = (Matrix.diagonal (ξ n)).trace) →
          (∫⁻ x in E n, crossoverSpatialPhysicalPinDifferenceMass k (l n) (W n)
            x (V n x) (ξ n) (T x) (a n) (r n) (q n) ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) ≤ c n := by
  obtain ⟨β,r₀,q₀,hβ,hr₀,hq₀,M,hM,HRef⟩ := exists_eventually_crossoverSpatialCriticalPinReferenceMass_le
    k hγ l W hl hW hWpos hRatio
  let A := γ+1
  have hA : 0 < A := by unfold A; linarith
  obtain ⟨b,C,W₀,hb,hC,hW₀,HCompare⟩ := exists_crossoverSpatialPhysicalPinDifferenceMass_le
    k hH hK hB hA.le
  refine ⟨β,hβ,?_⟩
  intro s r q hs hRadii E hE hClip hFrame ξ a V hSource
  let w n := (W n:ℝ)
  let c n := C*((Real.sqrt (w n))⁻¹+s n+(w n)⁻¹)
  have hw : Tendsto w atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  have hcl : Tendsto c atTop (𝓝 0) := by
    have hInv := tendsto_inv_atTop_zero.comp hw
    have hHalf := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hw)
    simpa only [zero_add,mul_zero,Function.comp_def] using ((hHalf.add hs).add hInv).const_mul C
  have hSub : ∀ᶠ n in atTop, r n ≤ r₀ ∧ q n ≤ q₀ := by
    filter_upwards [hRadii,hs.eventually_le_const hr₀,hs.eventually_le_const (Real.sqrt_pos_of_pos hq₀)]
      with n hn hr hq
    exact ⟨hn.2.1.trans hr, hn.2.2.trans ((pow_le_pow_left₀ hn.1 hq 2).trans_eq (Real.sq_sqrt hq₀.le))⟩
  have hc : Tendsto (fun n ↦ ENNReal.ofReal (c n)*M) atTop (𝓝 0) := by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hcl
    simpa only [ENNReal.ofReal_zero,zero_mul,Function.comp_def] using ENNReal.Tendsto.mul_const ht (Or.inr hM)
  refine ⟨_,hc,?_⟩
  filter_upwards [HRef le_rfl le_rfl,hSub,hClip,hFrame,hSource,hRadii,hs.eventually_le_const hb,
    hw.eventually_ge_atTop W₀,hW.eventually_ge_atTop (k+1),hl.eventually_ge_atTop 2,
    hRatio.eventually_le_const (show γ<A by unfold A; linarith)] with n hRef hsub hC₀ hF hSrc hRad hsn hWn hRank hLn hRat
  intro T hT
  let μ := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
  have hPt (x : X[k,l n]) (hx : x∈E n) := HCompare (show 3 ≤ l n+1 by omega) hRank hWn hRat
    x (ξ n) (T x) (a n) (V n x) hRad.1 hsn hRad.2.1 hRad.2.2 (hF x hx).1 (hF x hx).2
    hSrc.1 hSrc.2.1 (hT x hx).1 (hT x hx).2 (hSrc.2.2 x hx).1 (hSrc.2.2 x hx).2
  have hUpper := setLIntegral_mono' (μ := μ) (hE n) hPt
  change _ ≤ ∫⁻ x in E n, ENNReal.ofReal (c n)*crossoverSpatialPhysicalPinReferenceMass k (l n) (W n) x (r n) (q n) ∂μ at hUpper
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hUpper
  exact hUpper.trans (mul_le_mul' le_rfl ((lintegral_mono fun x ↦
    crossoverSpatialPhysicalPinReferenceMass_mono x hsub.1 hsub.2).trans
      ((lintegral_mono_set hC₀).trans hRef)))

set_option maxHeartbeats 6800000 in
theorem exists_tendsto_crossoverSpatialCriticalRegularPinDifferenceMass (k : ℕ)
    {γ H K B : ℝ} (hγ : 0 < γ) (hH : 0 < H) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ)) :
    ∃ β : ℝ, 0 < β ∧
    ∀ (s r q : ℕ → ℝ), Tendsto s atTop (𝓝 0) →
      (∀ᶠ n in atTop, 0 ≤ s n ∧ r n ≤ s n ∧ q n ≤ (s n)^2) →
    ∀ (E : (n : ℕ) → Set X[k,l n]), (∀ n, MeasurableSet (E n)) →
      (∀ᶠ n in atTop, E n ⊆ ginibreFrameClippingBox β) →
      (∀ᶠ n in atTop, ∀ x ∈ E n,
        (∀ i, ‖ginibreFrameAnchoredPrefix x i‖ ≤ H ∧ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖ ≤ H) ∧
        (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ s n)) →
    ∀ (ξ : (n : ℕ) → F[k] → ℂ) (T : (n : ℕ) → X[k,l n] → M[k])
      (a : (n : ℕ) → J[l n] → ℂ) (V : (n : ℕ) → X[k,l n] → N[k,l n]),
      (∀ᶠ n in atTop, (∀ i, ‖a n i‖ ≤ K) ∧ ‖Matrix.diagonal (ξ n)‖ ≤ B ∧
        ∀ x ∈ E n, ‖T n x‖ ≤ B ∧ (T n x).trace = (Matrix.diagonal (ξ n)).trace ∧
        (V n x)ᴴ*(V n x) = 1 ∧
        let U := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
        (V n x)*(V n x)ᴴ+U*Uᴴ = 1) →
      Tendsto (fun n ↦ ∫⁻ x in E n, crossoverSpatialPhysicalPinDifferenceMass k (l n) (W n)
        x (V n x) (ξ n) (T n x) (a n) (r n) (q n) ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0)
        atTop (𝓝 0) := by
  obtain ⟨β,hβ,H⟩ := exists_eventually_crossoverSpatialCriticalRegularPinDifferenceMass_le
    k hγ hH hK hB l W hl hW hWpos hRatio
  refine ⟨β,hβ,?_⟩
  intro s r q hs hRadii E hE hClip hFrame ξ T a V hSource
  obtain ⟨c,hc,hBound⟩ := H s r q hs hRadii E hE hClip hFrame ξ a V
    (hSource.mono fun _ hn ↦ ⟨hn.1,hn.2.1,fun x hx ↦ (hn.2.2 x hx).2.2⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hBound,hSource] with n hn hs
  exact hn (T n) fun x hx ↦ ⟨(hs.2.2 x hx).1,(hs.2.2 x hx).2.1⟩

end NHBandPoisson
