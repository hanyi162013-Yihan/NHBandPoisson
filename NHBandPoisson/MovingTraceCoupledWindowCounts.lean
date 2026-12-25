module

public import NHBandPoisson.PoissonTraceCoupledWindowMembershipMixture

/-! The coupled count laws can be compared to the Poisson mixture at
the actual finite unfolding scale, even when that scale does not converge. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

theorem continuous_poissonTraceCoupledLimitLaw : Continuous poissonTraceCoupledLimitLaw :=
  (continuous_probabilityMeasure_map_family continuous_traceCenteredSpectrumReadout).comp
    (continuous_id.prodMk continuous_const)

set_option maxHeartbeats 5400000 in
theorem tendstoUniformly_moving_traceCoupledWindowCountLaw
    (P : ℕ → ProbabilityMeasure (ℂ × PlanarVagueMeasure × PlanarVagueMeasure)) (r : ℕ → ℝ)
    (hr : ∀ n, 0 ≤ r n) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ᶠ n in atTop, r n ≤ C)
    (h : ∀ t : ℕ → ℕ, Tendsto t atTop atTop → ∀ r₀ : ℝ,
      Tendsto (r ∘ t) atTop (𝓝 r₀) → Tendsto (P ∘ t) atTop (𝓝 (poissonTraceCoupledLimitLaw r₀)))
    {I J : Type*} [Fintype I] [Fintype J] {B : I → Set ℂ} {D : J → Set ℂ}
    (hB : ∀ i, IsCompact (B i)) (hD : ∀ j, IsCompact (D j))
    (hBN : ∀ i, volume (frontier (B i)) = 0) (hDN : ∀ j, volume (frontier (D j)) = 0)
    (hInt : ∀ n, ∀ᵐ p ∂(P n : Measure (ℂ × PlanarVagueMeasure × PlanarVagueMeasure)),
      (∀ i, ∃ k : ℕ, p.2.1.measure.real (B i) = (k:ℝ)) ∧
      (∀ j, ∃ k : ℕ, p.2.2.measure.real (D j) = (k:ℝ))) :
    let V := traceCoupledWindowCountReadout B D
    TendstoUniformly
      (fun n S ↦ ((P n).map V : Measure ((I → ℕ) × (J → ℕ))).real S -
        ((poissonTraceCoupledLimitLaw (r n)).map V : Measure ((I → ℕ) × (J → ℕ))).real S)
      (fun _ ↦ 0) atTop := by
  intro V
  let A (n : ℕ) := ((P n).map V : Measure ((I → ℕ) × (J → ℕ)))
  let Q (u : ℝ) := ((poissonTraceCoupledLimitLaw u).map V : Measure ((I → ℕ) × (J → ℕ)))
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  by_contra hFail
  have hFreq : ∃ᶠ n in atTop, ∃ S, ε ≤ dist 0 ((A n).real S - (Q (r n)).real S) := by
    rw [not_eventually] at hFail
    exact hFail.mono (fun n hn ↦ by push Not at hn; exact hn)
  obtain ⟨φ,hφ,hBad⟩ := exists_seq_forall_of_frequently hFreq
  let u (n : ℕ) := min (r n) C
  obtain ⟨r₀,_,ψ,hψ,hU⟩ := (isCompact_Icc (a := (0:ℝ)) (b := C)).isSeqCompact (x := u ∘ φ)
    (fun n ↦ ⟨le_min (hr (φ n)) hC,min_le_right _ _⟩)
  let t := φ ∘ ψ
  have ht : Tendsto t atTop atTop := hφ.comp hψ.tendsto_atTop
  have hR : Tendsto (r ∘ t) atTop (𝓝 r₀) :=
    hU.congr' ((ht.eventually hBound).mono fun n hn ↦ min_eq_left hn)
  have hA := tendstoUniformly_traceCoupledWindowCountLaw (P ∘ t) r₀ (h t ht r₀ hR)
    hB hD hBN hDN (fun n ↦ hInt (t n))
  have hL := (continuous_poissonTraceCoupledLimitLaw.tendsto r₀).comp hR
  have hQ := tendstoUniformly_traceCoupledWindowCountLaw
    (fun n ↦ poissonTraceCoupledLimitLaw (r (t n))) r₀ hL hB hD hBN hDN
    (fun n ↦ ae_integer_traceCoupledLimitLaw_compactCounts (r (t n)) hB hD)
  have hNear : ∀ᶠ n in atTop, ∀ S, dist ((Q (r (t n))).real S) ((A (t n)).real S) < ε := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hA (ε/2) (half_pos hε),
      Metric.tendstoUniformly_iff.mp hQ (ε/2) (half_pos hε)] with n hAN hQN S
    have h₁ : dist ((Q r₀).real S) ((A (t n)).real S) < ε/2 := hAN S
    have h₂ : dist ((Q (r (t n))).real S) ((Q r₀).real S) < ε/2 := by
      simpa only [dist_comm] using hQN S
    exact (dist_triangle _ _ _).trans_lt (by linarith only [h₁,h₂])
  obtain ⟨n,hn⟩ := hNear.exists
  obtain ⟨S,hS⟩ := hBad (ψ n)
  apply (not_le_of_gt (hn S))
  change ε ≤ dist 0 ((A (t n)).real S - (Q (r (t n))).real S) at hS
  exact hS.trans_eq (by simp [Real.dist_eq,abs_sub_comm])

end NHBandPoisson

