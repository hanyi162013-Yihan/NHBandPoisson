module

public import NHBandPoisson.CrossoverSpatialPhysicalPinMeasurability
public import NHBandPoisson.CrossoverSpatialCriticalRegularPinComparison

/-! On a fixed microscopic Schur ball, the integrated error tends to
zero with the same local comparison rate. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

theorem trace_schurFlagUpperOfSpectral (k : ℕ) (ξ : F[k] → ℂ) (u : P[k] → ℂ) :
    (schurFlagUpperOfSpectral ξ u).trace = (Matrix.diagonal ξ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, schurFlagUpperOfSpectral_diag, Matrix.diagonal_apply_eq]

theorem norm_schurFlagUpperOfSpectral_le (k : ℕ) (ξ : F[k] → ℂ) (u : P[k] → ℂ) :
    ‖schurFlagUpperOfSpectral ξ u‖ ≤ (k+1:ℝ)*max ‖Matrix.diagonal ξ‖ ‖u‖ := by
  rw [← Nat.cast_succ]
  apply norm_ginibreL2Operator_le_card_mul_entry (schurFlagUpperOfSpectral ξ u)
    ((norm_nonneg (Matrix.diagonal ξ)).trans (le_max_left _ _))
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [schurFlagUpperOfSpectral_strict ξ u ⟨i,j,h⟩]
    exact (norm_le_pi_norm u ⟨i,j,h⟩).trans (le_max_right _ _)
  · rw [schurFlagUpperOfSpectral_diag]
    simpa only [Matrix.diagonal_apply_eq] using
      ((norm_entry_le_ginibreL2OperatorNorm (Matrix.diagonal ξ) i i).trans (le_max_left _ ‖u‖))
  · rw [schurFlagUpperOfSpectral_isUpperTriangular ξ u h, norm_zero]
    exact (norm_nonneg (Matrix.diagonal ξ)).trans (le_max_left _ _)

def crossoverSpatialPhysicalCompactPinDifferenceMass (k l W : ℕ) (b : ℝ)
    (x : X[k,l]) (V : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (r q : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k] *
    ∫⁻ u in Metric.closedBall (0 : P[k] → ℂ) b,
      crossoverSpatialPhysicalPinDifferenceMass k l W x V ξ (schurFlagUpperOfSpectral ξ u) a r q

set_option maxHeartbeats 6400000 in
theorem crossoverSpatialPhysicalCompactPinDifferenceMass_lintegral_le (k l W : ℕ) (b : ℝ)
    (E : Set X[k,l]) (V : X[k,l] → N[k,l]) (hV : Measurable V) (ξ : F[k] → ℂ) (a : J[l] → ℂ)
    (r q : ℝ) (c : ℝ≥0∞)
    (hMass : ∀ u ∈ Metric.closedBall (0 : P[k] → ℂ) b,
      (∫⁻ x in E, crossoverSpatialPhysicalPinDifferenceMass k l W x (V x) ξ
        (schurFlagUpperOfSpectral ξ u) a r q ∂ginibreFrameNormalizedTrueTangentMeasure k l W 0) ≤ c) :
    (∫⁻ x in E, crossoverSpatialPhysicalCompactPinDifferenceMass k l W b x (V x) ξ a r q
      ∂ginibreFrameNormalizedTrueTangentMeasure k l W 0) ≤
      (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k] *
        (volume (Metric.closedBall (0 : P[k] → ℂ) b) * c) := by
  let μ := ginibreFrameNormalizedTrueTangentMeasure k l W 0
  let K := Metric.closedBall (0 : P[k] → ℂ) b
  let A := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k]
  let f (x : X[k,l]) (u : P[k] → ℂ) :=
    crossoverSpatialPhysicalPinDifferenceMass k l W x (V x) ξ (schurFlagUpperOfSpectral ξ u) a r q
  let _ : IsFiniteMeasure μ := ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one k l W 0).trans_lt
    ENNReal.one_lt_top⟩
  let read (p : X[k,l] × (P[k] → ℂ)) := (p.1,schurFlagUpperOfSpectral ξ p.2)
  have hSchur : Continuous (fun u : P[k] → ℂ ↦ schurFlagUpperOfSpectral ξ u) :=
    continuous_schurFlagUpperOfSpectral.comp (continuous_const.prodMk continuous_id)
  have hRead : Measurable read := measurable_fst.prodMk (hSchur.measurable.comp measurable_snd)
  let G (p : X[k,l] × M[k]) := crossoverSpatialPhysicalPinDifferenceMass k l W p.1 (V p.1) ξ p.2 a r q
  have hG : Measurable G := measurable_crossoverSpatialPhysicalPinDifferenceMass (k:=k) (l:=l) W V hV ξ a r q
  have hf : Measurable (uncurry f) := by
    change Measurable (G ∘ read)
    exact hG.comp hRead
  have hA : A ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  change (∫⁻ x in E, A*(∫⁻ u in K, f x u) ∂μ) ≤ A*(volume K*c)
  have hSwap : (∫⁻ x in E, ∫⁻ u in K, f x u ∂(volume : Measure (P[k] → ℂ)) ∂μ) =
      ∫⁻ u in K, ∫⁻ x in E, f x u ∂μ :=
    lintegral_lintegral_swap (μ:=μ.restrict E) (ν:=(volume : Measure (P[k] → ℂ)).restrict K)
      (f:=f) hf.aemeasurable
  rw [lintegral_const_mul' _ _ hA,hSwap]
  apply mul_le_mul' le_rfl
  have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  refine (setLIntegral_mono' (μ:=volume) hK hMass).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]

set_option maxHeartbeats 8500000 in
theorem tendsto_crossoverSpatialPhysicalCompactPinDifferenceMass (k : ℕ) {b : ℝ}
    (l W : ℕ → ℕ) (E : (n : ℕ) → Set X[k,l n])
    (V : (n : ℕ) → X[k,l n] → N[k,l n]) (hV : ∀ᶠ n in atTop, Measurable (V n))
    (ξ : (n : ℕ) → F[k] → ℂ) (a : (n : ℕ) → J[l n] → ℂ) (r q : ℕ → ℝ)
    (c : ℕ → ℝ≥0∞) (hc : Tendsto c atTop (𝓝 0))
    (hMass : ∀ᶠ n in atTop, ∀ u ∈ Metric.closedBall (0 : P[k] → ℂ) b,
      (∫⁻ x in E n, crossoverSpatialPhysicalPinDifferenceMass k (l n) (W n) x (V n x) (ξ n)
        (schurFlagUpperOfSpectral (ξ n) u) (a n) (r n) (q n)
        ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) ≤ c n) :
    Tendsto (fun n ↦ ∫⁻ x in E n, crossoverSpatialPhysicalCompactPinDifferenceMass k (l n) (W n) b x
      (V n x) (ξ n) (a n) (r n) (q n) ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0)
      atTop (𝓝 0) := by
  let K := Metric.closedBall (0 : P[k] → ℂ) b
  let A := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k]
  have hA : A ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hK : (volume K : ℝ≥0∞) ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  have hUpper : Tendsto (fun n ↦ A*(volume K * c n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.const_mul hc (Or.inr hK)) (Or.inr hA)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hV,hMass] with n hVn hn
  exact crossoverSpatialPhysicalCompactPinDifferenceMass_lintegral_le k (l n) (W n) b
    (E n) (V n) hVn (ξ n) (a n) (r n) (q n) (c n) hn

end NHBandPoisson
