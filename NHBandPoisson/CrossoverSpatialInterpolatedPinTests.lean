module

public import NHBandPoisson.CrossoverSpatialPinIntegrability
public import NHBandPoisson.RingSiteLinearInterpolation

/-! The full pin comparison applies to the signed integrals of bounded
tests of the linearly interpolated right profiles. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "C[" k "," l "]" => (J[l] → H[k]) × (J[l] → U[k])
local notation "Ω[" k "," l "]" => X[k,l] × ((P[k] → ℂ) × C[k,l])

def crossoverSpatialInterpolateSiteMasses (l : ℕ) (s : J[l] → ℝ) : C(unitInterval,ℝ) :=
  ContinuousMap.const unitInterval (s 0) +
    ringIncrementPathReadout (l+1) 1 ⟨logMassIncrements s,sum_logMassIncrements s⟩

theorem continuous_crossoverSpatialInterpolateSiteMasses (l : ℕ) :
    Continuous (crossoverSpatialInterpolateSiteMasses l) := by
  let r (s : J[l] → ℝ) : RingIncrements (l+1) := ⟨logMassIncrements s,sum_logMassIncrements s⟩
  have hr : Continuous r := by
    apply Continuous.subtype_mk
    unfold logMassIncrements
    exact continuous_pi fun i ↦ (continuous_apply (finRotate (l+1) i)).sub (continuous_apply i)
  let c (s : J[l] → ℝ) := ContinuousMap.const unitInterval (s 0)
  have hc : Continuous c := ContinuousMap.continuous_of_continuous_uncurry c
    ((continuous_apply 0).comp continuous_fst)
  exact hc.add ((continuous_ringIncrementPathReadout (l+1) 1).comp hr)

theorem crossoverSpatialInterpolateSiteMasses_at_site (l : ℕ) (s : J[l] → ℝ) (i : J[l]) :
    crossoverSpatialInterpolateSiteMasses l s (quadraticRingSiteTime i) = s i := by
  have h0 : (⟨0,i.pos⟩ : J[l]) = 0 := Fin.ext rfl
  simp only [crossoverSpatialInterpolateSiteMasses,ContinuousMap.add_apply,ContinuousMap.const_apply,
    ringIncrementPathReadout_at_site,one_mul,sum_prefixBonds_logMassIncrements,h0,add_sub_cancel]

def crossoverSpatialInterpolatedRightProfiles (k l : ℕ) (ξ : F[k] → ℂ)
    (p : Ω[k,l]) (j : F[k]) : C(unitInterval,ℝ) :=
  crossoverSpatialInterpolateSiteMasses l (crossoverSpatialMicroscopicRightProfile k l p.1 ξ p.2.1 j)

set_option maxHeartbeats 4000000 in
theorem measurable_crossoverSpatialInterpolatedRightProfiles (k l : ℕ) (ξ : F[k] → ℂ) :
    Measurable (crossoverSpatialInterpolatedRightProfiles k l ξ) := by
  apply Measurable.of_eval
  intro j
  let read (p : Ω[k,l]) : X[k,l] × (P[k] → ℂ) := (p.1,p.2.1)
  have hRead : Measurable read := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let f (p : X[k,l] × (P[k] → ℂ)) := crossoverSpatialMicroscopicRightProfile k l p.1 ξ p.2 j
  have hf : Measurable f := measurable_crossoverSpatialMicroscopicRightProfile k l ξ j
  change Measurable (crossoverSpatialInterpolateSiteMasses l ∘ f ∘ read)
  exact (continuous_crossoverSpatialInterpolateSiteMasses l).measurable.comp (hf.comp hRead)

set_option maxHeartbeats 10000000 in
theorem tendsto_crossoverSpatialPinCoordinateWeight_test_sub (k : ℕ)
    {γ K B M : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ))
    (ξ : (n : ℕ) → F[k] → ℂ) (a : (n : ℕ) → J[l n] → ℂ)
    (hSource : ∀ᶠ n in atTop, ‖Matrix.diagonal (ξ n)‖ ≤ B ∧ (∀ i, ‖a n i‖ ≤ K))
    (g : (n : ℕ) → Ω[k,l n] → ℂ) (hgM : ∀ n, Measurable (g n)) (hg : ∀ n p, ‖g n p‖ ≤ M) :
    Tendsto (fun n ↦
      (∫ p, g n p*crossoverSpatialPinCoordinateWeight k (l n) (W n) (ξ n) (a n) p
        ∂crossoverSpatialPinProductMeasure k (l n) (W n)) -
      (∫ p, g n p*crossoverSpatialPinCoordinateWeight k (l n) (W n) (ξ n) 0 p
        ∂crossoverSpatialPinProductMeasure k (l n) (W n))) atTop (𝓝 0) := by
  have h := tendsto_crossoverSpatialPinCoordinateDifference_test k hγ hK hB hM
    l W hl hW hWpos hRatio ξ a hSource g hg
  have hSource₀ : ∀ᶠ n in atTop, ‖Matrix.diagonal (ξ n)‖ ≤ B ∧
      (∀ i : J[l n], ‖(0:ℂ)‖ ≤ K) := hSource.mono fun _ hs ↦ ⟨hs.1,fun _ ↦ by simpa using hK⟩
  have hInt₁ := eventually_integrable_crossoverSpatialPinCoordinateWeight k hγ hK hB
    l W hl hW hWpos hRatio ξ a hSource
  have hInt₀ := eventually_integrable_crossoverSpatialPinCoordinateWeight k hγ hK hB
    l W hl hW hWpos hRatio ξ (fun _ ↦ 0) hSource₀
  refine h.congr' ?_
  filter_upwards [hInt₁,hInt₀] with n h₁ h₀
  let μ := crossoverSpatialPinProductMeasure k (l n) (W n)
  let w (b : J[l n] → ℂ) := crossoverSpatialPinCoordinateWeight k (l n) (W n) (ξ n) b
  have hInt (b : J[l n] → ℂ) (hb : Integrable (w b) μ) :
      Integrable (fun p ↦ g n p*w b p) μ := by
    have hWgt : Measurable (w b) := measurable_crossoverSpatialPinCoordinateWeight k (l n) (W n) (ξ n) b
    exact (hb.norm.const_mul M).mono' ((hgM n).mul hWgt).aestronglyMeasurable
      (.of_forall fun p ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hg n p) (norm_nonneg _))
  change (∫ p, g n p*(w (a n) p-w 0 p) ∂μ) =
    (∫ p, g n p*w (a n) p ∂μ) - ∫ p, g n p*w 0 p ∂μ
  simp only [mul_sub]
  exact integral_sub (hInt (a n) h₁) (hInt 0 h₀)

theorem tendsto_crossoverSpatialPinCoordinateWeight_interpolated_profile_sub (k : ℕ)
    {γ K B M : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ))
    (ξ : (n : ℕ) → F[k] → ℂ) (a : (n : ℕ) → J[l n] → ℂ)
    (hSource : ∀ᶠ n in atTop, ‖Matrix.diagonal (ξ n)‖ ≤ B ∧ (∀ i, ‖a n i‖ ≤ K))
    (g : ℕ → (F[k] → C(unitInterval,ℝ)) → ℂ) (hgM : ∀ n, Measurable (g n)) (hg : ∀ n p, ‖g n p‖ ≤ M) :
    let read n := crossoverSpatialInterpolatedRightProfiles k (l n) (ξ n)
    Tendsto (fun n ↦
      (∫ p, g n (read n p)*crossoverSpatialPinCoordinateWeight k (l n) (W n) (ξ n) (a n) p
        ∂crossoverSpatialPinProductMeasure k (l n) (W n)) -
      (∫ p, g n (read n p)*crossoverSpatialPinCoordinateWeight k (l n) (W n) (ξ n) 0 p
        ∂crossoverSpatialPinProductMeasure k (l n) (W n))) atTop (𝓝 0) := by
  intro read
  exact tendsto_crossoverSpatialPinCoordinateWeight_test_sub k hγ hK hB hM
    l W hl hW hWpos hRatio ξ a hSource (fun n ↦ g n ∘ read n)
    (fun n ↦ (hgM n).comp (measurable_crossoverSpatialInterpolatedRightProfiles k (l n) (ξ n)))
    (fun n p ↦ hg n (read n p))

end NHBandPoisson
