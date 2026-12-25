module

public import NHBandPoisson.MovingTraceCoupledWindowCounts

/-! Uniform bulk count approximation for the two spectra, with the
Poisson comparison evaluated at each matrix's own unfolded trace scale. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def BulkPoissonTraceCoupledWindowCountVariationLimit
    (M : ∀ W L : ℕ, Measure (BandMatrix W L)) (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (i j : ℕ) (B : Fin i → Set ℂ) (D : Fin j → Set ℂ),
      (∀ a, IsCompact (B a)) → (∀ b, IsCompact (D b)) →
      (∀ a, volume (frontier (B a)) = 0) → (∀ b, volume (frontier (D b)) = 0) →
      TendstoUniformlyOn (fun n (p : ℂ × Set ((Fin i → ℕ) × (Fin j → ℕ))) ↦
        (traceCoupledBandWindowCountVectorLaw (M (W n) (L n))
          (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) p.1)) p.1 B D).real p.2 -
        ((poissonTraceCoupledLimitLaw (unfoldedTraceScale ν (W n) (L n) p.1)).map
          (traceCoupledWindowCountReadout B D) : Measure ((Fin i → ℕ) × (Fin j → ℕ))).real p.2)
        (fun _ ↦ 0) atTop (bulk δ ×ˢ univ)

set_option maxHeartbeats 6300000 in
theorem bulkPoissonTraceCoupledWindowCountVariation_of_pointProcess
    (M : ∀ W L : ℕ, Measure (BandMatrix W L)) [∀ W L, IsProbabilityMeasure (M W L)]
    {ν : ℕ → ℂ → ℝ} (hν : IsBulkMeanDensity ν)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (W L : ℕ → ℕ) (z : ℕ → ℂ),
      (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → (∀ n, z n ∈ bulk δ) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ r : ℝ, Tendsto (fun n ↦ unfoldedTraceScale ν (W n) (L n) (z n)) atTop (𝓝 r) →
      Tendsto (fun n ↦ traceCoupledSpectralPointProcessLaw (M (W n) (L n))
        (Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) (z n))) (z n)) atTop (𝓝 (poissonTraceCoupledLimitLaw r))) :
    BulkPoissonTraceCoupledWindowCountVariationLimit M ν := by
  intro δ hδ hδ' W L hW hL hN hScale i j B D hB hD hBN hDN
  have hK : (bulk δ).Nonempty := ⟨0, by
    change ‖(0:ℂ)‖^2 ≤ 1-δ
    simpa using sub_nonneg.mpr hδ'.le⟩
  let s (n : ℕ) (w : ℂ) := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) w)
  let r (n : ℕ) (w : ℂ) := unfoldedTraceScale ν (W n) (L n) w
  let V := traceCoupledWindowCountReadout B D
  let A (n : ℕ) (w : ℂ) (S : Set ((Fin i → ℕ) × (Fin j → ℕ))) :=
    (traceCoupledBandWindowCountVectorLaw (M (W n) (L n)) (s n w) w B D).real S -
      ((poissonTraceCoupledLimitLaw (r n w)).map V : Measure ((Fin i → ℕ) × (Fin j → ℕ))).real S
  refine tendstoUniformlyOn_events_of_all_centers (A := A) (u := fun _ ↦ 0) hK fun z hz ↦ ?_
  let P (n : ℕ) := traceCoupledSpectralPointProcessLaw (M (W n) (L n)) (s n (z n)) (z n)
  have hP (t : ℕ → ℕ) (ht : Tendsto t atTop atTop) (r₀ : ℝ)
      (hR : Tendsto ((fun n ↦ r n (z n)) ∘ t) atTop (𝓝 r₀)) :
      Tendsto (P ∘ t) atTop (𝓝 (poissonTraceCoupledLimitLaw r₀)) :=
    h δ hδ hδ' (W ∘ t) (L ∘ t) (z ∘ t) (fun n ↦ hW (t n)) (fun n ↦ hL (t n))
      (fun n ↦ hz (t n)) (hN.comp ht) (hScale.comp ht) r₀ hR
  obtain ⟨C,hC⟩ := eventually_unfoldedTraceShiftVariance_le_const hν hδ hδ' W L z hW hL hz hN hScale
  have hr (n : ℕ) : 0 ≤ r n (z n) := by dsimp [r,unfoldedTraceScale]; positivity
  have hR : ∀ᶠ n in atTop, r n (z n) ≤ Real.sqrt (max C 0) := by
    filter_upwards [hC] with n hn
    have hSq : (r n (z n))^2 ≤ max C 0 := by
      change (s n (z n)*Real.sqrt (traceShiftVariance (W n) (L n):ℝ))^2 ≤ _
      rw [mul_pow,Real.sq_sqrt (traceShiftVariance (W n) (L n)).coe_nonneg]
      exact hn.trans (le_max_left _ _)
    simpa only [Real.sqrt_sq (hr n)] using Real.sqrt_le_sqrt hSq
  have hL' (n : ℕ) : 0 < L n := by have := hL n; omega
  have hCount (n : ℕ) := traceCoupledBandWindowCountVectorLaw_eq_map_and_ae_integer
    (hW n) (hL' n) (M (W n) (L n)) (s n (z n)) (z n) hB hD
  have hEnd := tendstoUniformly_moving_traceCoupledWindowCountLaw P (fun n ↦ r n (z n)) hr
    (Real.sqrt_nonneg _) hR hP hB hD hBN hDN (fun n ↦ (hCount n).2)
  change TendstoUniformly (fun n S ↦
    (traceCoupledBandWindowCountVectorLaw (M (W n) (L n)) (s n (z n)) (z n) B D).real S -
      ((poissonTraceCoupledLimitLaw (r n (z n))).map V : Measure ((Fin i → ℕ) × (Fin j → ℕ))).real S)
      (fun _ ↦ 0) atTop
  simp_rw [fun n ↦ (hCount n).1]
  exact hEnd

theorem bulkPoissonTraceCoupledWindowCountVariation_of_theorem1_4 (h : Theorem1_4) :
    ∃ ν, IsBulkMeanDensity ν ∧ BulkPoissonTraceCoupledWindowCountVariationLimit matrixLaw ν ∧
      BulkPoissonTraceCoupledWindowCountVariationLimit openMatrixLaw ν := by
  obtain ⟨ν,hν,hP⟩ := bulkPoissonTraceCoupledSpectrumLimit_of_theorem1_4 h
  refine ⟨ν,hν,bulkPoissonTraceCoupledWindowCountVariation_of_pointProcess matrixLaw hν ?_,
    bulkPoissonTraceCoupledWindowCountVariation_of_pointProcess openMatrixLaw hν ?_⟩
  · intro δ hδ hδ' W L z hW hL hz hN hScale r hR
    exact (hP δ hδ hδ' W L z hW hL hz hN hScale r hR).1
  · intro δ hδ hδ' W L z hW hL hz hN hScale r hR
    exact (hP δ hδ hδ' W L z hW hL hz hN hScale r hR).2

end NHBandPoisson

