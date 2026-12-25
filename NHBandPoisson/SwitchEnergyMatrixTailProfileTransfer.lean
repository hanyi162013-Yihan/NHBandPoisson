module

public import NHBandPoisson.SwitchEnergyClippedMatrixWasserstein

/-! A common slow mode count transfers any fixed power of the
uniform threshold and clipped transport errors to the conditional matrix laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def BandSwitchEnergyGivenEndpointSignedTailProfile
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) (N : ℕ → ℕ) (p : ℕ)
    (Q : ℕ → ProbabilityMeasure ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B → ∀ x : ℝ,
    let P := bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a
    |(N n:ℝ)^p*((P : Measure ℝ).real (Ioi x)-(Q (N n) : Measure ℝ).real (Ioi x))-G x| < ε

set_option maxHeartbeats 4200000 in
theorem exists_bandSwitchEnergyGivenEndpoint_signedTailProfile_and_clippedWasserstein_on_diagonal
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) :
    let P' := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ (p : ℕ) (Q : ℕ → ProbabilityMeasure ℝ) (G : ℝ → ℝ) (K : ℝ),
        let F (j : ℕ) (x : ℝ) := (P' : Measure ℝ).real (Ioi x)-(Q j : Measure ℝ).real (Ioi x)
        (∀ j, Integrable (F j)) → Integrable G →
        TendstoUniformly (fun (j : ℕ) x ↦ (j:ℝ)^p*F j x) G atTop →
        Tendsto (fun j : ℕ ↦ ∫ x, |(j:ℝ)^p*F j x-G x|) atTop (𝓝 0) →
        Tendsto (fun j : ℕ ↦ (j:ℝ)^p*(∫ x, |F j x|)) atTop (𝓝 K) →
        BandSwitchEnergyGivenEndpointSignedTailProfile W L r s z N p Q G ∧
          BandSwitchEnergyGivenEndpointClippedWassersteinLimit W L r s z N p Q K := by
  intro P'
  let S (k : ℕ) : Set (ℝ × Bool × Bool) := {i | i.1 ≤ (k:ℝ)}
  let P (n : ℕ) (i : ℝ × Bool × Bool) :=
    bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) i.2.1 i.2.2 i.1
  let T (U : ProbabilityMeasure ℝ) (x : ℝ) := (U : Measure ℝ).real (Ioi x)
  have hS : Monotone S := by
    intro k l hkl i hi
    exact (show i.1 ≤ (k:ℝ) from hi).trans (by exact_mod_cast hkl)
  have hTail (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x : ℝ, |T (P n i) x-T P' x| < ε := by
    have h := Filter.eventually_all.mpr fun v : Bool ↦ Filter.eventually_all.mpr fun w : Bool ↦
      eventually_uniform_bandSwitchEnergyGivenEndpoint_gt_of_upper_level W L r s z hLaw v w (k:ℝ) hε
    filter_upwards [h] with n hn i hi x
    exact hn i.2.1 i.2.2 i.1 hi x
  obtain ⟨N,hMono,hN,hScale⟩ := exists_monotone_atTop_diagonal_all_scaled_uniform_errors hS hTail
  refine ⟨N,hMono,hN,?_⟩
  intro p Q G K F hF hG hU hI hNorm
  have hW := tendsto_scaled_clipped_realWassersteinOne_of_integrated_tail_profile
    p P' Q (Eventually.of_forall hF) hG hI hNorm
  constructor
  · intro B ε hε
    obtain ⟨k,hk⟩ := exists_nat_ge B
    have hRef := hN.eventually (Metric.tendstoUniformly_iff.mp hU (ε/2) (half_pos hε))
    filter_upwards [hScale p k (ε/2) (half_pos hε),hRef] with n hP hQ v w a ha x
    let i := (a,v,w)
    have h₁ := hP i (show i ∈ S k from ha.trans hk) x
    have h₂ := hQ x
    change dist (G x) ((N n:ℝ)^p*F (N n) x) < ε/2 at h₂
    rw [Real.dist_eq,abs_sub_comm] at h₂
    change |(N n:ℝ)^p*(T (P n i) x-T (Q (N n)) x)-G x| < ε
    rw [show (N n:ℝ)^p*(T (P n i) x-T (Q (N n)) x)-G x =
        (N n:ℝ)^p*(T (P n i) x-T P' x)+((N n:ℝ)^p*F (N n) x-G x) by unfold F T; ring]
    exact (abs_add_le _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (by ring))
  · intro B ε hε
    obtain ⟨k,hk⟩ := exists_nat_ge B
    have hCost := eventually_scaled_clipped_cost_of_uniform_scaled_tail N hN p (S k) P P'
      (hScale (p+1) k) (ε/2) (half_pos hε)
    have hDist := (Metric.tendsto_nhds.mp (hW.comp hN)) (ε/2) (half_pos hε)
    filter_upwards [hCost,hDist] with n hP hQ v w a ha
    let R : ℝ := N n
    let V (U : ProbabilityMeasure ℝ) :=
      (realWassersteinOne (clippedRealProbabilityLaw R U) (clippedRealProbabilityLaw R (Q (N n)))).toReal
    let i := (a,v,w)
    have h₁ : |(N n:ℝ)^p*(V (P n i)-V P')| < ε/2 :=
      hP i (show i ∈ S k from ha.trans hk) (Q (N n))
    have h₂ : |(N n:ℝ)^p*V P'-K| < ε/2 := by simpa only [Real.dist_eq,V,R,Function.comp_apply] using hQ
    change |(N n:ℝ)^p*V (P n i)-K| < ε
    rw [show (N n:ℝ)^p*V (P n i)-K =
      (N n:ℝ)^p*(V (P n i)-V P')+((N n:ℝ)^p*V P'-K) by ring]
    exact (abs_add_le _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (by ring))

end NHBandPoisson
