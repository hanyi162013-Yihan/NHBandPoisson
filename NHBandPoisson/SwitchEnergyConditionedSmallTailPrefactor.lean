module

public import NHBandPoisson.SwitchEnergyConditionedSmallTail
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailPrefactor
public import NHBandPoisson.DiagonalScaledSmallProbability

/-! Uniform fixed-threshold convergence preserves the small-energy
prefactor along a sufficiently slow sequence of shrinking thresholds. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def countNormalizedSwitchBridgeEnergySmallTailWeight (x : ℝ) : ℝ :=
  Real.exp (poissonSwitchVarianceRate/(8*(4/Real.pi)*x))

def BandSwitchEnergyGivenEndpointSmallTailPrefactorLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B →
      let t := ((N n:ℝ)+1)⁻¹
      let P := bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a
      let p := (P : Measure ℝ).real (Iic t)
      0 < p ∧ |countNormalizedSwitchBridgeEnergySmallTailWeight t*p-2*Real.sqrt 2/Real.sqrt Real.pi| < ε

theorem exists_bandSwitchEnergyGivenEndpoint_smallTailPrefactorLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) :
    BandSwitchEnergyGivenEndpointSmallTailPrefactorLimit W L r s z := by
  let S (k : ℕ) : Set (ℝ × Bool × Bool) := {i | i.1 ≤ (k:ℝ)}
  let P (n : ℕ) (i : ℝ × Bool × Bool) :=
    bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) i.2.1 i.2.2 i.1
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  let F (n : ℕ) (i : ℝ × Bool × Bool) (x : ℝ) := (P n i : Measure ℝ).real (Iic x)
  let G (x : ℝ) := (Q : Measure ℝ).real (Iic x)
  have hS : Monotone S := by
    intro k l hkl i hi
    exact (show i.1 ≤ (k:ℝ) from hi).trans (by exact_mod_cast hkl)
  have hF (k : ℕ) (x : ℝ) (_ : 0 < x) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ i ∈ S k, |F n i x-G x| < ε := by
    filter_upwards [eventually_uniform_bandSwitchEnergyGivenEndpoint_Iic_of_upper_level W L r s z hLaw (k:ℝ) hε]
      with n hn i hi
    exact hn i.2.1 i.2.2 i.1 hi x
  obtain ⟨N,hMono,hN,hApprox⟩ := exists_diagonal_scaled_small_probability hS
    (by positivity : 0 < 2*Real.sqrt 2/Real.sqrt Real.pi)
    (A:=countNormalizedSwitchBridgeEnergySmallTailWeight) (fun _ _ ↦ Real.exp_pos _)
    tendsto_exp_mul_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic hF
  refine ⟨N,hMono,hN,?_⟩
  intro B ε hε
  obtain ⟨k,hk⟩ := exists_nat_ge B
  filter_upwards [hApprox k ε hε] with n hn v w a ha
  exact hn (a,v,w) (ha.trans hk)

namespace PlanarPoissonSample

def PoissonSwitchEnergyGivenEndpointSmallTailPrefactorLimit : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a ≤ B,
      let t := ((N n:ℝ)+1)⁻¹
      let p := (poissonSwitchEnergyGivenEndpointLaw n a : Measure ℝ).real (Iic t)
      0 < p ∧ |countNormalizedSwitchBridgeEnergySmallTailWeight t*p-2*Real.sqrt 2/Real.sqrt Real.pi| < ε

theorem exists_poissonSwitchEnergyGivenEndpoint_smallTailPrefactorLimit :
    PoissonSwitchEnergyGivenEndpointSmallTailPrefactorLimit := by
  let S (k : ℕ) := Iic (k:ℝ)
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  let F (n : ℕ) (a x : ℝ) := (poissonSwitchEnergyGivenEndpointLaw n a : Measure ℝ).real (Iic x)
  let G (x : ℝ) := (Q : Measure ℝ).real (Iic x)
  have hS : Monotone S := fun _ _ h ↦ Iic_subset_Iic.mpr (by exact_mod_cast h)
  have hF (k : ℕ) (x : ℝ) (_ : 0 < x) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ a ∈ S k, |F n a x-G x| < ε := by
    filter_upwards [eventually_uniform_poissonSwitchEnergyGivenEndpoint_Iic_of_upper_level (k:ℝ) hε]
      with n hn a ha
    exact hn a ha x
  obtain ⟨N,hMono,hN,hApprox⟩ := exists_diagonal_scaled_small_probability hS
    (by positivity : 0 < 2*Real.sqrt 2/Real.sqrt Real.pi)
    (A:=countNormalizedSwitchBridgeEnergySmallTailWeight) (fun _ _ ↦ Real.exp_pos _)
    tendsto_exp_mul_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic hF
  refine ⟨N,hMono,hN,?_⟩
  intro B ε hε
  obtain ⟨k,hk⟩ := exists_nat_ge B
  filter_upwards [hApprox k ε hε] with n hn a ha
  exact hn a (ha.trans hk)

end PlanarPoissonSample

end NHBandPoisson
