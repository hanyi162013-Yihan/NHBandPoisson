module

public import NHBandPoisson.SwitchEnergyShiftedGammaCalibration
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaTailProfile
public import NHBandPoisson.ScaledUniformErrorDiagonal
public import NHBandPoisson.SwitchEnergyMomentMatchedCalibration
public import NHBandPoisson.SwitchEnergyUniformConditioningLevel

/-! A slowly growing common mode count makes the matrix limit error
vanish at the scale of the signed shifted-gamma correction. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 2000000 in
theorem exists_matrix_compensated_tail_profiles_on_exhaustion
    {ι : Type*} (F : ℕ → ι → ℝ → ℝ) {S : ℕ → Set ι} (hS : Monotone S)
    (hF : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x : ℝ,
      |F n i x-poissonSwitchEnergyTailProbability x| < ε) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∃ g D H J : ℝ → ℝ,
        (∀ t, HasDerivAt g (D t) t) ∧
        (∀ t, HasDerivAt D (H t) t) ∧
        (∀ t, HasDerivAt H (J t) t) ∧
        (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi s) -
          ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
        ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x : ℝ,
          |(N n:ℝ)^3*(F n i x-poissonSwitchEnergyMeanCorrectedTailProbability (N n) x) +
            ((poissonSwitchVarianceRate/Real.pi^2)^2/3)*D (x/(4/Real.pi)⁻¹)| < ε ∧
          |(N n:ℝ)^5*(F n i x-poissonSwitchEnergyMomentMatchedTailProbability (N n) x) -
            (4*(poissonSwitchVarianceRate/Real.pi^2)^3/15)*H (x/(4/Real.pi)⁻¹)| < ε ∧
          |(N n:ℝ)^7*(F n i x-poissonSwitchEnergyShiftedGammaTailProbability (N n) x) +
            (8*(poissonSwitchVarianceRate/Real.pi^2)^4/175)*J (x/(4/Real.pi)⁻¹)| < ε := by
  let P := poissonSwitchEnergyTailProbability
  obtain ⟨N,hMono,hN,hScaled⟩ := exists_monotone_atTop_diagonal_scaled_uniform_error 7 hS hF
  obtain ⟨g,D,H,J,hD,hH,hJ,hTail,_,h₃,h₅,h₇⟩ :=
    exists_tendstoUniformly_compensated_energy_tail_profiles
  refine ⟨N,hMono,hN,g,D,H,J,hD,hH,hJ,hTail,?_⟩
  have hTransfer {q : ℕ} (hq : q ≤ 7) {Q : ℕ → ℝ → ℝ} {L : ℝ → ℝ}
      (hRef : TendstoUniformly (fun (N : ℕ) x ↦ (N:ℝ)^q*(P x-Q N x)) L atTop)
      (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x, |(N n:ℝ)^q*(F n i x-Q (N n) x)-L x| < ε := by
    filter_upwards [hScaled q hq k (ε/2) (half_pos hε),
      hN.eventually (Metric.tendstoUniformly_iff.mp hRef (ε/2) (half_pos hε))] with n hE hR i hi x
    have hR' : |(N n:ℝ)^q*(P x-Q (N n) x)-L x| < ε/2 := by
      simpa only [Real.dist_eq,abs_sub_comm] using hR x
    have he : (N n:ℝ)^q*(F n i x-Q (N n) x)-L x =
        (N n:ℝ)^q*(F n i x-P x)+((N n:ℝ)^q*(P x-Q (N n) x)-L x) := by ring
    rw [he]
    exact (abs_add_le _ _).trans_lt ((add_lt_add (hE i hi x) hR').trans_eq (by ring))
  intro k ε hε
  filter_upwards [hTransfer (by decide : 3 ≤ 7) (Q := poissonSwitchEnergyMeanCorrectedTailProbability) h₃ k hε,
    hTransfer (by decide : 5 ≤ 7) (Q := poissonSwitchEnergyMomentMatchedTailProbability) h₅ k hε,
    hTransfer (by decide : 7 ≤ 7) (Q := poissonSwitchEnergyShiftedGammaTailProbability) h₇ k hε]
    with n h3 h5 h7 i hi x
  exact ⟨by simpa only [neg_mul,sub_neg_eq_add] using h3 i hi x,h5 i hi x,
    by simpa only [neg_mul,sub_neg_eq_add] using h7 i hi x⟩

theorem exists_matrix_shiftedGamma_tail_profile_on_exhaustion
    {ι : Type*} (F : ℕ → ι → ℝ → ℝ) {S : ℕ → Set ι} (hS : Monotone S)
    (hF : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x : ℝ,
      |F n i x-poissonSwitchEnergyTailProbability x| < ε) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∃ g D H J : ℝ → ℝ,
        (∀ t, HasDerivAt g (D t) t) ∧
        (∀ t, HasDerivAt D (H t) t) ∧
        (∀ t, HasDerivAt H (J t) t) ∧
        (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi s) -
          ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
        ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x : ℝ,
          |(N n:ℝ)^7*(F n i x-poissonSwitchEnergyShiftedGammaTailProbability (N n) x) +
            (8*(poissonSwitchVarianceRate/Real.pi^2)^4/175)*J (x/(4/Real.pi)⁻¹)| < ε := by
  obtain ⟨N,hMono,hN,g,D,H,J,hD,hH,hJ,hTail,hP⟩ :=
    exists_matrix_compensated_tail_profiles_on_exhaustion F hS hF
  refine ⟨N,hMono,hN,g,D,H,J,hD,hH,hJ,hTail,fun k ε hε ↦ ?_⟩
  filter_upwards [hP k ε hε] with n hn i hi x
  exact (hn i hi x).2.2

theorem exists_tendstoUniformly_matrix_shiftedGamma_tail_profile
    {ι : Type*} [Finite ι] (F : ℕ → ι → ℝ → ℝ)
    (hF : ∀ i, TendstoUniformly (fun n ↦ F n i) poissonSwitchEnergyTailProbability atTop) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∃ g D H J : ℝ → ℝ,
        (∀ t, HasDerivAt g (D t) t) ∧
        (∀ t, HasDerivAt D (H t) t) ∧
        (∀ t, HasDerivAt H (J t) t) ∧
        (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi s) -
          ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
        ∀ i, TendstoUniformly (fun n x ↦ (N n:ℝ)^7*
          (F n i x-poissonSwitchEnergyShiftedGammaTailProbability (N n) x))
          (fun x ↦ -(8*(poissonSwitchVarianceRate/Real.pi^2)^4/175)*J (x/(4/Real.pi)⁻¹)) atTop := by
  let S : ℕ → Set ι := fun _ ↦ univ
  have hE (k : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x,
      |F n i x-poissonSwitchEnergyTailProbability x| < ε := by
    refine (Filter.eventually_all.mpr fun i ↦ Metric.tendstoUniformly_iff.mp (hF i) ε hε).mono ?_
    intro n hn i _ x
    simpa only [Real.dist_eq,abs_sub_comm] using hn i x
  obtain ⟨N,hMono,hN,g,D,H,J,hD,hH,hJ,hTail,hP⟩ :=
    exists_matrix_shiftedGamma_tail_profile_on_exhaustion F (by intro _ _ _; rfl) hE
  refine ⟨N,hMono,hN,g,D,H,J,hD,hH,hJ,hTail,fun i ↦ Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hP 0 ε hε] with n hn x
  rw [Real.dist_eq,abs_sub_comm,neg_mul,sub_neg_eq_add]
  exact hn i (mem_univ i) x

end NHBandPoisson.PlanarPoissonSample

namespace NHBandPoisson

open PlanarPoissonSample

theorem exists_bandSwitchEnergyGivenEndpoint_compensatedTailProfiles
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∃ g D H J : ℝ → ℝ,
        (∀ t, HasDerivAt g (D t) t) ∧
        (∀ t, HasDerivAt D (H t) t) ∧
        (∀ t, HasDerivAt H (J t) t) ∧
        (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi s) -
          ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
        ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B → ∀ t : ℝ,
          let p := bandSwitchEnergyGivenEndpointTail (W:=W n) (L:=L n) (s n) (z n) (r n) v w a t
          |(N n:ℝ)^3*(p-poissonSwitchEnergyMeanCorrectedTailProbability (N n) t) +
            ((poissonSwitchVarianceRate/Real.pi^2)^2/3)*D (t/(4/Real.pi)⁻¹)| < ε ∧
          |(N n:ℝ)^5*(p-poissonSwitchEnergyMomentMatchedTailProbability (N n) t) -
            (4*(poissonSwitchVarianceRate/Real.pi^2)^3/15)*H (t/(4/Real.pi)⁻¹)| < ε ∧
          |(N n:ℝ)^7*(p -
            poissonSwitchEnergyShiftedGammaTailProbability (N n) t)+
            (8*(poissonSwitchVarianceRate/Real.pi^2)^4/175)*J (t/(4/Real.pi)⁻¹)| < ε := by
  let S (k : ℕ) : Set (ℝ × Bool × Bool) := {j | j.1 ≤ (k:ℝ)}
  let F (n : ℕ) (j : ℝ × Bool × Bool) (t : ℝ) :=
    bandSwitchEnergyGivenEndpointTail (W:=W n) (L:=L n) (s n) (z n) (r n) j.2.1 j.2.2 j.1 t
  have hS : Monotone S := by
    intro k l hkl j hj
    exact (show j.1 ≤ (k:ℝ) from hj).trans (by exact_mod_cast hkl)
  have hF (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ j ∈ S k, ∀ t, |F n j t-poissonSwitchEnergyTailProbability t| < ε := by
    have h := Filter.eventually_all.mpr fun v : Bool ↦ Filter.eventually_all.mpr fun w : Bool ↦
      eventually_uniform_bandSwitchEnergyGivenEndpoint_gt_of_upper_level W L r s z hLaw v w (k:ℝ) hε
    filter_upwards [h] with n hn j hj t
    exact hn j.2.1 j.2.2 j.1 hj t
  obtain ⟨N,hMono,hN,g,D,H,J,hD,hH,hJ,hTail,hProfile⟩ :=
    exists_matrix_compensated_tail_profiles_on_exhaustion F hS hF
  refine ⟨N,hMono,hN,g,D,H,J,hD,hH,hJ,hTail,?_⟩
  intro B ε hε
  obtain ⟨k,hk⟩ := exists_nat_ge B
  filter_upwards [hProfile k ε hε] with n hn v w a ha t
  exact hn (a,v,w) (ha.trans hk) t

theorem exists_bandSwitchEnergyGivenEndpoint_shiftedGammaTailProfile
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∃ g D H J : ℝ → ℝ,
        (∀ t, HasDerivAt g (D t) t) ∧
        (∀ t, HasDerivAt D (H t) t) ∧
        (∀ t, HasDerivAt H (J t) t) ∧
        (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi s) -
          ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
        ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B → ∀ t : ℝ,
          |(N n:ℝ)^7*(bandSwitchEnergyGivenEndpointTail (W:=W n) (L:=L n) (s n) (z n) (r n) v w a t -
            poissonSwitchEnergyShiftedGammaTailProbability (N n) t)+
            (8*(poissonSwitchVarianceRate/Real.pi^2)^4/175)*J (t/(4/Real.pi)⁻¹)| < ε := by
  obtain ⟨N,hMono,hN,g,D,H,J,hD,hH,hJ,hTail,hP⟩ :=
    exists_bandSwitchEnergyGivenEndpoint_compensatedTailProfiles W L r s z hLaw
  refine ⟨N,hMono,hN,g,D,H,J,hD,hH,hJ,hTail,fun B ε hε ↦ ?_⟩
  filter_upwards [hP B ε hε] with n hn v w a ha t
  exact (hn v w a ha t).2.2

end NHBandPoisson
