module

public import NHBandPoisson.CrossoverQuadraticReadoutProbabilityTransfer

/-! The return-density comparison also transfers joint events with an
independent probability factor. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

local notation "X[" k "," l "]" => Fin l→HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 7500000 in
theorem tendsto_crossoverNormalizedQuadraticReadoutLaw_prod_event_zero
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)]
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1)
    (hδ : 0<δ) (hδ' : δ≤1) (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤)
    (s : ∀ n,Set (Ω n×X[k,l n])) (hs : ∀ n,MeasurableSet (s n))
    (hS : Tendsto (fun n ↦ ((ν n).prod (ginibreFrameHierarchicalLaw (l n) (q n) (W n)
      (ginibreCyclicComplexRowCovariance_bounds (hq n) hδ (hBulk n) (hW n) (l n)).1 (k+1))) (s n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((ν n).prod (crossoverNormalizedQuadraticReadoutLaw k (l n) (q n) (W n)
      (hFin n) : Measure X[k,l n])) (s n)) atTop (𝓝 0) := by
  let K n := (ginibreCyclicComplexRowCovariance_bounds (hq n) hδ (hBulk n) (hW n) (l n)).1
  let ρ n := ginibreFrameHierarchicalLaw (l n) (q n) (W n) (K n) (k+1)
  let μ n := (ν n).prod (ρ n)
  let d n := ginibreFrameHierarchicalDensity (l n) (q n) (W n) (k+1)
  let D n (z : Ω n×X[k,l n]) := d n z.2
  let A n := crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)
  let c n : ℝ≥0∞ := ↑((A n).mass⁻¹)
  let : ∀ n,IsProbabilityMeasure (ρ n) := fun n ↦ isProbabilityMeasure_ginibreFrameHierarchicalLaw (q n) (W n) (K n) (k+1)
  have hd (n : ℕ) : Measurable (d n) := measurable_ginibreFrameHierarchicalDensity _ _ _
  have hD (n : ℕ) : Measurable (D n) := (hd n).comp measurable_snd
  obtain ⟨P,hP,hLim⟩ := exists_limit_crossoverQuadraticFramePathMeasure q hq₀ hq₀'
    hδ hδ' hq hBulk hQL l hl W hW hτ hRatio k
  have hMass : Tendsto (fun n ↦ (A n).mass) atTop (𝓝 P.mass) := by
    simpa only [A,Function.comp_def,crossoverQuadraticFramePathMeasure_mass] using
      FiniteMeasure.continuous_mass.continuousAt.tendsto.comp (hLim hFin).1
  have hPos : 0<P.mass := pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff P).mpr hP)
  obtain ⟨m,hm,hmP⟩ := exists_between hPos
  have hC : ∀ᶠ n in atTop, c n≤(↑(m⁻¹):ℝ≥0∞) := by
    filter_upwards [hMass.eventually_const_le hmP] with n hn
    exact ENNReal.coe_le_coe.mpr (inv_anti₀ hm hn)
  obtain ⟨B,hB,hSq⟩ := exists_lintegral_pow_ginibreFrameHierarchicalDensity_le_of_ratio_le
    (H:=τ+1) hδ hδ' (k+1) 2
  have hMoment : ∀ᶠ n in atTop,(∫⁻ z,(D n z)^2 ∂μ n)≤B := by
    filter_upwards [hRatio.eventually_le_const (show τ<τ+1 by linarith)] with n hn
    have hMP : MeasurePreserving (Prod.snd : Ω n×X[k,l n]→X[k,l n]) (μ n) (ρ n) := measurePreserving_snd
    calc
      _ = ∫⁻ x,(d n x)^2 ∂ρ n := hMP.lintegral_comp ((hd n).pow_const (2:ℕ))
      _ ≤ _ := hSq (hq n) (hBulk n) (hW n) hn
  have h := tendsto_scaled_withDensity_apply_zero μ D hD s hs c hB ENNReal.coe_ne_top hMoment hC hS
  refine h.congr fun n ↦ ?_
  rw [crossoverNormalizedQuadraticReadoutLaw_toMeasure (hq n) hδ hδ' (hBulk n) (hW n),
    Measure.prod_smul_right,Measure.coe_nnreal_smul_apply,prod_withDensity_right (hd n)]

end NHBandPoisson
