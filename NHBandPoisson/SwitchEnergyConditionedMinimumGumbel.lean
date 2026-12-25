module

public import NHBandPoisson.DiagonalMinimumSurvivalLimit
public import NHBandPoisson.SwitchEnergyConditionedSmallTailPrefactor
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailFirstCorrection

/-! Independent repetitions of finite conditioned energies have the
same reciprocal-minimum survival limit and first correction. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def CountNormalizedSwitchEnergyMinimumGumbelApproximation
    (P : ProbabilityMeasure ℝ) (W : ℕ) (t ε : ℝ) : Prop :=
  let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
  let C := 2*Real.sqrt 2/Real.sqrt Real.pi
  let θ := reciprocalMinimumThreshold β C t W
  let r := t+Real.log (C*(W:ℝ))
  let a := Real.exp (-t)
  let G := Real.exp (-a)
  let V := independentSampleMinimumSurvival P W θ
  |V-G| < ε ∧ |r*(V-G)-((3/16)*a*G)| < ε

set_option maxHeartbeats 3800000 in
private theorem exists_diagonal_countNormalizedSwitchEnergyMinimumGumbelApproximation
    {ι : Type*} {S : ℕ → Set ι} (hS : Monotone S) {P : ℕ → ι → ProbabilityMeasure ℝ}
    (hModel : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x : ℝ,
      |(P n i : Measure ℝ).real (Iic x)-
        (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x)| < ε) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ t : ℝ, ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
        CountNormalizedSwitchEnergyMinimumGumbelApproximation (P n i) (N n) t ε := by
  let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
  let C := 2*Real.sqrt 2/Real.sqrt Real.pi
  let κ := -(3/(16*β))*C
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  have hβ : 0 < β := by unfold β; positivity [poissonSwitchVarianceRate_pos]
  have hC : 0 < C := by unfold C; positivity
  have hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*(Q : Measure ℝ).real (Iic x))
      (𝓝[>] (0:ℝ)) (𝓝 C) := by
    simpa only [β,C,Q,div_div] using tendsto_exp_mul_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic
  have hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*(Q : Measure ℝ).real (Iic x)-C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 κ) :=
    tendsto_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_firstCorrection
  obtain ⟨N,hMono,hN,hE⟩ := exists_diagonal_independentSampleMinimumSurvivalLimit (Q:=Q)
    hS hModel hβ hC hTail hSlope
  refine ⟨N,hMono,hN,?_⟩
  intro t k ε hε
  have hConst : -(β*Real.exp (-t)/C*κ) = (3/16)*Real.exp (-t) := by
    unfold κ
    field_simp [hβ.ne',hC.ne']
  filter_upwards [hE t k ε hε] with n hn i hi
  have h := hn i hi
  dsimp only at h
  rw [hConst] at h
  exact h

def BandSwitchEnergyGivenEndpointMinimumGumbelLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    ∀ t B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B →
      CountNormalizedSwitchEnergyMinimumGumbelApproximation
        (bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a) (N n) t ε

theorem exists_bandSwitchEnergyGivenEndpoint_minimumGumbelLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) :
    BandSwitchEnergyGivenEndpointMinimumGumbelLimit W L r s z := by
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
  obtain ⟨N,hMono,hN,h⟩ := exists_diagonal_countNormalizedSwitchEnergyMinimumGumbelApproximation hS hF
  refine ⟨N,hMono,hN,?_⟩
  intro t B ε hε
  obtain ⟨k,hk⟩ := exists_nat_ge B
  filter_upwards [h t k ε hε] with n hn v w a ha
  exact hn (a,v,w) (ha.trans hk)

namespace PlanarPoissonSample

def PoissonSwitchEnergyGivenEndpointMinimumGumbelLimit : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    ∀ t B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a ≤ B,
      CountNormalizedSwitchEnergyMinimumGumbelApproximation
        (poissonSwitchEnergyGivenEndpointLaw n a) (N n) t ε

theorem exists_poissonSwitchEnergyGivenEndpoint_minimumGumbelLimit :
    PoissonSwitchEnergyGivenEndpointMinimumGumbelLimit := by
  let S (k : ℕ) := Iic (k:ℝ)
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  have hS : Monotone S := fun _ _ h ↦ Iic_subset_Iic.mpr (by exact_mod_cast h)
  have hF (k : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ a ∈ S k, ∀ x : ℝ,
      |(poissonSwitchEnergyGivenEndpointLaw n a : Measure ℝ).real (Iic x)-
        (Q : Measure ℝ).real (Iic x)| < ε := by
    filter_upwards [eventually_uniform_poissonSwitchEnergyGivenEndpoint_Iic_of_upper_level (k:ℝ) hε]
      with n hn a ha x
    exact hn a ha x
  obtain ⟨N,hMono,hN,h⟩ := exists_diagonal_countNormalizedSwitchEnergyMinimumGumbelApproximation hS hF
  refine ⟨N,hMono,hN,?_⟩
  intro t B ε hε
  obtain ⟨k,hk⟩ := exists_nat_ge B
  filter_upwards [h t k ε hε] with n hn a ha
  exact hn a (ha.trans hk)

end PlanarPoissonSample

end NHBandPoisson
