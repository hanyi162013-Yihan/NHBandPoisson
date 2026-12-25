module

public import NHBandPoisson.DiagonalReciprocalEnergyExtremeProcess
public import NHBandPoisson.PoissonSwitchBridgeEnergyExtremeProcess
public import NHBandPoisson.SwitchEnergyConditionedSmallTail

/-! For each finite law, a common slow replicate schedule retains the
Poisson process of the extreme centered reciprocal energies. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def countNormalizedSwitchEnergyExtremeProcessLaw (P : ProbabilityMeasure ℝ) (W : ℕ) :
    ProbabilityMeasure ExtremeCoordinateProcess :=
  centeredReciprocalEnergyCoordinateProcessLaw P (poissonSwitchVarianceRate/(8*(4/Real.pi)))
    (2*Real.sqrt 2/Real.sqrt Real.pi) W

private theorem exists_diagonal_countNormalizedSwitchEnergyExtremeProcessLaw
    {ι : Type*} {S : ℕ → Set ι} (hS : Monotone S) {P : ℕ → ι → ProbabilityMeasure ℝ}
    (hModel : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x : ℝ,
      |(P n i : Measure ℝ).real (Iic x)-
        (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x)| < ε) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ k : ℕ, ∀ U ∈ 𝓝 extremeCoordinatePoissonLaw, ∀ᶠ n in atTop, ∀ i ∈ S k,
        countNormalizedSwitchEnergyExtremeProcessLaw (P n i) (N n) ∈ U :=
  exists_diagonal_centeredReciprocalEnergyCoordinateProcessLaw hS
    (measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton 0)
    hModel _ _ tendsto_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_extremeProcess

def BandSwitchEnergyGivenEndpointExtremeProcessLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    ∀ B : ℝ, ∀ U ∈ 𝓝 extremeCoordinatePoissonLaw, ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B →
      countNormalizedSwitchEnergyExtremeProcessLaw
        (bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a) (N n) ∈ U

theorem exists_bandSwitchEnergyGivenEndpoint_extremeProcessLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) :
    BandSwitchEnergyGivenEndpointExtremeProcessLimit W L r s z := by
  let S (k : ℕ) : Set (ℝ × Bool × Bool) := {i | i.1 ≤ (k:ℝ)}
  let P (n : ℕ) (i : ℝ × Bool × Bool) :=
    bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) i.2.1 i.2.2 i.1
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  have hS : Monotone S := by
    intro k l hkl i hi
    exact (show i.1 ≤ (k:ℝ) from hi).trans (by exact_mod_cast hkl)
  have hF (k : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x : ℝ,
      |(P n i : Measure ℝ).real (Iic x)-(Q : Measure ℝ).real (Iic x)| < ε := by
    filter_upwards [eventually_uniform_bandSwitchEnergyGivenEndpoint_Iic_of_upper_level W L r s z hLaw (k:ℝ) hε]
      with n hn i hi x
    exact hn i.2.1 i.2.2 i.1 hi x
  obtain ⟨N,hMono,hN,h⟩ := exists_diagonal_countNormalizedSwitchEnergyExtremeProcessLaw hS hF
  refine ⟨N,hMono,hN,?_⟩
  intro B U hU
  obtain ⟨k,hk⟩ := exists_nat_ge B
  filter_upwards [h k U hU] with n hn v w a ha
  exact hn (a,v,w) (ha.trans hk)

namespace PlanarPoissonSample

def PoissonSwitchEnergyGivenEndpointExtremeProcessLimit : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    ∀ B : ℝ, ∀ U ∈ 𝓝 extremeCoordinatePoissonLaw, ∀ᶠ n in atTop, ∀ a ≤ B,
      countNormalizedSwitchEnergyExtremeProcessLaw (poissonSwitchEnergyGivenEndpointLaw n a) (N n) ∈ U

theorem exists_poissonSwitchEnergyGivenEndpoint_extremeProcessLimit :
    PoissonSwitchEnergyGivenEndpointExtremeProcessLimit := by
  let S (k : ℕ) := Iic (k:ℝ)
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  have hS : Monotone S := fun _ _ h ↦ Iic_subset_Iic.mpr (by exact_mod_cast h)
  have hF (k : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ a ∈ S k, ∀ x : ℝ,
      |(poissonSwitchEnergyGivenEndpointLaw n a : Measure ℝ).real (Iic x)-
        (Q : Measure ℝ).real (Iic x)| < ε := by
    filter_upwards [eventually_uniform_poissonSwitchEnergyGivenEndpoint_Iic_of_upper_level (k:ℝ) hε]
      with n hn a ha x
    exact hn a ha x
  obtain ⟨N,hMono,hN,h⟩ := exists_diagonal_countNormalizedSwitchEnergyExtremeProcessLaw hS hF
  refine ⟨N,hMono,hN,?_⟩
  intro B U hU
  obtain ⟨k,hk⟩ := exists_nat_ge B
  filter_upwards [h k U hU] with n hn a ha
  exact hn a (ha.trans hk)

end PlanarPoissonSample

end NHBandPoisson
