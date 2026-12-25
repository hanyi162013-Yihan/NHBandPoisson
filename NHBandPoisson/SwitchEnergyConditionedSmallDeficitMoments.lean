module

public import NHBandPoisson.DiagonalLowerTailDeficitMoments
public import NHBandPoisson.SwitchEnergyConditionedSmallDeficit

/-! A common slow cutoff preserves every deficit moment correction
and the transport rate for finite conditioned observations. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem ae_nonneg_bandSwitchEnergyGivenEndpointLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (v w : Bool) (a : ℝ) :
    ∀ᵐ x ∂(bandSwitchEnergyGivenEndpointLaw (W:=W) (L:=L) s z r v w a : Measure ℝ), 0 ≤ x := by
  let μ := matrixLaw W L
  let E := {A : BandMatrix W L | a < bandJointSwitchEndpointFluctuation s z r A v}
  let F (A : BandMatrix W L) := bandJointCountNormalizedSwitchProfileEnergy s z r A w
  have hF : Measurable F :=
    (measurable_pi_apply w).comp (measurable_bandJointCountNormalizedSwitchProfileEnergy s z r)
  have h₀ (A : BandMatrix W L) : 0 ≤ F A := by
    unfold F bandJointCountNormalizedSwitchProfileEnergy unitIntervalProfileEnergy
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hP (ν : Measure (BandMatrix W L)) : ∀ᵐ x ∂ν.map F, 0 ≤ x :=
    (ae_map_iff hF.aemeasurable measurableSet_Ici).mpr (ae_of_all _ h₀)
  by_cases hz : μ E = 0
  · have he : (bandSwitchEnergyGivenEndpointLaw (W:=W) (L:=L) s z r v w a : Measure ℝ) = μ.map F := by
      change (conditionedObservationLaw μ hF E : Measure ℝ) = _
      simp [conditionedObservationLaw,hz,observationLaw]
    rw [he]
    exact hP μ
  · have he : (bandSwitchEnergyGivenEndpointLaw (W:=W) (L:=L) s z r v w a : Measure ℝ) = (cond μ E).map F :=
      conditionedObservationLaw_toMeasure_of_ne_zero μ hF hz
    rw [he]
    exact hP (cond μ E)

def CountNormalizedSwitchEnergySmallDeficitMomentCorrection
    (P : ProbabilityMeasure ℝ) (m : ℕ) (x ε : ℝ) : Prop :=
  let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
  let M := ∫ y : ℝ, y^(m+1) ∂(lowerTailDeficitLaw P x : Measure ℝ)
  |(M-Real.Gamma ((m:ℝ)+2)/β^(m+1))/x+
    ((m:ℝ)+1)*Real.Gamma ((m:ℝ)+3)/β^(m+2)| < ε

def CountNormalizedSwitchEnergySmallDeficitWassersteinApproximation
    (P : ProbabilityMeasure ℝ) (x ε : ℝ) : Prop :=
  let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
  let hβ : 0 < β := by positivity [poissonSwitchVarianceRate_pos]
  let R := exponentialLowerTailDeficitLimitLaw β hβ
  |(realWassersteinOne (lowerTailDeficitLaw P x) R).toReal/x-2/β^2| < ε

set_option maxHeartbeats 4800000 in
private theorem exists_diagonal_countNormalizedSwitchEnergySmallDeficitMoments
    {ι : Type*} {S : ℕ → Set ι} (hS : Monotone S) {P : ℕ → ι → ProbabilityMeasure ℝ}
    (hP : ∀ n i, ∀ᵐ x ∂(P n i : Measure ℝ), 0 ≤ x)
    (hModel : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x : ℝ,
      |(P n i : Measure ℝ).real (Iic x)-
        (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x)| < ε) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      (∀ m k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
        CountNormalizedSwitchEnergySmallDeficitMomentCorrection (P n i) m (((N n:ℝ)+1)⁻¹) ε) ∧
      (∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
        CountNormalizedSwitchEnergySmallDeficitWassersteinApproximation (P n i) (((N n:ℝ)+1)⁻¹) ε) := by
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
  let C := 2*Real.sqrt 2/Real.sqrt Real.pi
  have hβ : 0 < β := by unfold β; positivity [poissonSwitchVarianceRate_pos]
  have hC : 0 < C := by unfold C; positivity
  have hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*(Q : Measure ℝ).real (Iic x))
      (𝓝[>] (0:ℝ)) (𝓝 C) := by
    simpa only [β,C,Q,div_div] using tendsto_exp_mul_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic
  exact exists_diagonal_lowerTailDeficitLaw_moment_and_wassersteinCorrections (Q:=Q)
    hS hP ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg
    measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton
    (fun _ hx ↦ measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_pos hx)
    hβ hC hTail tendsto_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_firstCorrection hModel

def BandSwitchEnergyGivenEndpointSmallDeficitMomentLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    (∀ m : ℕ, ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B →
      let P := bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a
      CountNormalizedSwitchEnergySmallDeficitMomentCorrection P m (((N n:ℝ)+1)⁻¹) ε) ∧
    (∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B →
      let P := bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a
      CountNormalizedSwitchEnergySmallDeficitWassersteinApproximation P (((N n:ℝ)+1)⁻¹) ε)

theorem exists_bandSwitchEnergyGivenEndpoint_smallDeficitMomentLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) :
    BandSwitchEnergyGivenEndpointSmallDeficitMomentLimit W L r s z := by
  let S (k : ℕ) : Set (ℝ × Bool × Bool) := {i | i.1 ≤ (k:ℝ)}
  let P (n : ℕ) (i : ℝ × Bool × Bool) :=
    bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) i.2.1 i.2.2 i.1
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  have hS : Monotone S := by
    intro k l hkl i hi
    exact (show i.1 ≤ (k:ℝ) from hi).trans (by exact_mod_cast hkl)
  have hP (n : ℕ) (i : ℝ × Bool × Bool) : ∀ᵐ x ∂(P n i : Measure ℝ), 0 ≤ x :=
    ae_nonneg_bandSwitchEnergyGivenEndpointLaw _ _ _ _ _ _
  have hF (k : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x : ℝ,
      |(P n i : Measure ℝ).real (Iic x)-(Q : Measure ℝ).real (Iic x)| < ε := by
    filter_upwards [eventually_uniform_bandSwitchEnergyGivenEndpoint_Iic_of_upper_level W L r s z hLaw (k:ℝ) hε]
      with n hn i hi x
    exact hn i.2.1 i.2.2 i.1 hi x
  obtain ⟨N,hMono,hN,hM,hW⟩ := exists_diagonal_countNormalizedSwitchEnergySmallDeficitMoments hS hP hF
  refine ⟨N,hMono,hN,?_,?_⟩
  · intro m B ε hε
    obtain ⟨k,hk⟩ := exists_nat_ge B
    filter_upwards [hM m k ε hε] with n hn v w a ha
    exact hn (a,v,w) (ha.trans hk)
  · intro B ε hε
    obtain ⟨k,hk⟩ := exists_nat_ge B
    filter_upwards [hW k ε hε] with n hn v w a ha
    exact hn (a,v,w) (ha.trans hk)

namespace PlanarPoissonSample

def PoissonSwitchEnergyGivenEndpointSmallDeficitMomentLimit : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    (∀ m : ℕ, ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a ≤ B,
      CountNormalizedSwitchEnergySmallDeficitMomentCorrection
        (poissonSwitchEnergyGivenEndpointLaw n a) m (((N n:ℝ)+1)⁻¹) ε) ∧
    (∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a ≤ B,
      CountNormalizedSwitchEnergySmallDeficitWassersteinApproximation
        (poissonSwitchEnergyGivenEndpointLaw n a) (((N n:ℝ)+1)⁻¹) ε)

theorem exists_poissonSwitchEnergyGivenEndpoint_smallDeficitMomentLimit :
    PoissonSwitchEnergyGivenEndpointSmallDeficitMomentLimit := by
  let S (k : ℕ) := Iic (k:ℝ)
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  have hS : Monotone S := fun _ _ h ↦ Iic_subset_Iic.mpr (by exact_mod_cast h)
  have hF (k : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ a ∈ S k, ∀ x : ℝ,
      |(poissonSwitchEnergyGivenEndpointLaw n a : Measure ℝ).real (Iic x)-
        (Q : Measure ℝ).real (Iic x)| < ε := by
    filter_upwards [eventually_uniform_poissonSwitchEnergyGivenEndpoint_Iic_of_upper_level (k:ℝ) hε]
      with n hn a ha x
    exact hn a ha x
  obtain ⟨N,hMono,hN,hM,hW⟩ := exists_diagonal_countNormalizedSwitchEnergySmallDeficitMoments
    hS ae_nonneg_poissonSwitchEnergyGivenEndpointLaw hF
  refine ⟨N,hMono,hN,?_,?_⟩
  · intro m B ε hε
    obtain ⟨k,hk⟩ := exists_nat_ge B
    filter_upwards [hM m k ε hε] with n hn a ha
    exact hn a (ha.trans hk)
  · intro B ε hε
    obtain ⟨k,hk⟩ := exists_nat_ge B
    filter_upwards [hW k ε hε] with n hn a ha
    exact hn a (ha.trans hk)

end PlanarPoissonSample

end NHBandPoisson
