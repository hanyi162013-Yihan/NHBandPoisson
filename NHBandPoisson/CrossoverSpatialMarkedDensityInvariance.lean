module

public import NHBandPoisson.CrossoverSpatialNormalizedMarkedCoarea

/-! Source invariance for the actual finite marked Schur density after
division by the Vandermonde and microscopic reference scale. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "R[" k "," m "]" => F[k] ⊕ Fin m
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "P[" k "]" => FlagLowerEntry (k+1) → ℂ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "G[" k "," l "]" => (J[l] → M[k]) × P[k]
local notation "U[" k "," m "]" => ComplexUnitary R[k,m]

def crossoverSpatialFiniteDividedHaarTest (k l m p : ℕ)
    (d : R[k,m] ≃ Site ((k+1)+p) (l+1))
    (ξ : F[k] → ℂ) (a : J[l] → ℂ) (f : G[k,l] → ℝ≥0∞) : ℝ :=
  let W := (k+1)+p
  let N := W*(l+1)
  let c := crossoverSpatialMicroscopicScale l W
  let q := schurFlagRingPivots d (Nat.le_add_right (k+1) p)
  let σ := (6*(W:ℝ≥0))⁻¹
  let K := ENNReal.ofReal (((N:ℝ)/Real.pi)^Fintype.card (FlagLowerEntry (k+1)))
  let μ := (complexUnitaryHaar R[k,m]).prod (crossoverSpatialStrictMeasure k)
  let B (u : U[k,m]) (i : J[l]) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
  (ENNReal.ofReal (schurFlagReferenceVolumeFactor N (k+1)) * K⁻¹ *
    ∫⁻ v : U[k,m] × P[k], crossoverSpatialFiniteHaarResponse d q σ (fun i ↦ c*a i) v.1
      (fun i ↦ c*ξ i) (c • v.2) * f (B v.1,v.2) ∂μ).toReal / ginibreMicroscopicDividedScale (k+1) N

set_option maxHeartbeats 7500000 in
theorem crossoverSpatialFiniteDividedHaarTest_eq_calibrated (k l m p : ℕ) (hp : 0 < p)
    (d : R[k,m] ≃ Site ((k+1)+p) (l+1)) (hL : 3 ≤ l+1)
    (hMass₀ : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ ≠ 0)
    (hMassF : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ ≠ ⊤)
    (ξ : F[k] → ℂ) (a : J[l] → ℂ) (f : G[k,l] → ℝ≥0∞) (hf : Measurable f)
    (hInt : Integrable (crossoverSpatialPinCoordinateWeight k l ((k+1)+p) ξ a)
      (crossoverSpatialPinProductMeasure k l ((k+1)+p))) :
    crossoverSpatialFiniteDividedHaarTest k l m p d ξ a f =
      crossoverSpatialCalibratedDividedResponseTest k l p ξ a
        (fun v ↦ f (crossoverSpatialFrameGram k l v.1,v.2)) := by
  have h := lintegral_crossoverSpatialMicroscopicHaarResponse k l m p hp d hL hMass₀ hMassF ξ a f hf hInt
  dsimp only at h
  have hPref := ofReal_crossoverSpatialCenteredDividedPrefactor k l p hp hMassF
  dsimp only at hPref
  unfold crossoverSpatialFiniteDividedHaarTest crossoverSpatialCalibratedDividedResponseTest
  dsimp only
  rw [h,← mul_assoc,← hPref,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (crossoverSpatialCenteredDividedPrefactor_nonneg k l p)]
  ring

set_option maxHeartbeats 12000000 in
theorem eventually_crossoverSpatialFiniteDividedHaarTest_abs_sub_le (k : ℕ)
    {γ K B : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (l p m : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(((k+1)+p n:ℕ):ℝ)) atTop (𝓝 γ))
    {A : ℝ≥0∞} (hA : A ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (d : R[k,m n] ≃ Site ((k+1)+p n) (l n+1))
      (ξ : F[k] → ℂ) (a : J[l n] → ℂ) (f : G[k,l n] → ℝ≥0∞),
      ‖Matrix.diagonal ξ‖ ≤ B → (∀ i, ‖a i‖ ≤ K) → Measurable f → (∀ v, f v ≤ A) →
      |crossoverSpatialFiniteDividedHaarTest k (l n) (m n) (p n) d ξ a f -
        crossoverSpatialFiniteDividedHaarTest k (l n) (m n) (p n) d ξ 0 f| ≤ ε := by
  let W n := (k+1)+p n
  have hW₀ : ∀ n, 0 < W n := by intro n; unfold W; omega
  have hW : Tendsto W atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left (p n) (k+1)) hp
  have hMass := eventually_crossoverSpatialTrueTangentMass_ne_zero_ne_top k l W hγ hl hW hW₀ hRatio
  have hInt := eventually_integrable_crossoverSpatialPinCoordinateWeight_uniform k hγ hK hB l W hl hW hW₀ hRatio
  have hApprox := eventually_crossoverSpatialCalibratedDividedResponseTest_abs_sub_le k hγ hK hB l p hl hp
    hRatio hA hε
  have hp₀ := hp.eventually_ge_atTop 1
  have hl₀ := hl.eventually_ge_atTop 2
  filter_upwards [hMass,hInt,hApprox,hp₀,hl₀] with n hn hnI hnA hnp hnl d ξ a f hξ ha hf hBnd
  have h₀ : ∀ i : J[l n], ‖(0 : J[l n] → ℂ) i‖ ≤ K := by intro i; simpa only [Pi.zero_apply,norm_zero] using hK
  rw [crossoverSpatialFiniteDividedHaarTest_eq_calibrated k (l n) (m n) (p n) hnp d (by omega) hn.1 hn.2
    ξ a f hf (hnI ξ a hξ ha),
    crossoverSpatialFiniteDividedHaarTest_eq_calibrated k (l n) (m n) (p n) hnp d (by omega) hn.1 hn.2
      ξ 0 f hf (hnI ξ 0 hξ h₀)]
  exact hnA ξ a _ hξ ha (hf.comp (((measurable_crossoverSpatialFrameGram k (l n)).comp measurable_fst).prodMk
    measurable_snd)) (fun _ ↦ hBnd _)

end NHBandPoisson
