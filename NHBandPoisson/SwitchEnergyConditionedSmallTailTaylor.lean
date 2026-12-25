module

public import NHBandPoisson.DiagonalSmallTailExpansion
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailTaylor
public import NHBandPoisson.SwitchEnergyConditionedSmallTailPrefactor

/-! One threshold schedule retains every coefficient of the limiting
small-energy expansion under endpoint conditioning. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def countNormalizedSwitchBridgeEnergySmallTailTaylorCoefficient (m : ℕ) : ℝ :=
  (2*Real.sqrt 2/Real.sqrt Real.pi)*
    reciprocalGaussianGammaTaylorCoefficient (poissonSwitchVarianceRate/(8*(4/Real.pi))) m

def countNormalizedSwitchBridgeEnergySmallTailTaylorRemainder (m : ℕ) (t p : ℝ) : ℝ :=
  (countNormalizedSwitchBridgeEnergySmallTailWeight t*p-
    (2*Real.sqrt 2/Real.sqrt Real.pi)*
      (∑ j ∈ Finset.range m,
        reciprocalGaussianGammaTaylorCoefficient (poissonSwitchVarianceRate/(8*(4/Real.pi))) j*t^j))/t^m

set_option maxHeartbeats 3400000 in
private theorem exists_diagonal_countNormalizedSwitchBridgeEnergySmallTailTaylor {ι : Type*}
    {S : ℕ → Set ι} (hS : Monotone S) {F : ℕ → ι → ℝ → ℝ}
    (hF : ∀ k : ℕ, ∀ x > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
      |F n i x-(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x)| < ε) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ m k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
        let t := ((N n:ℝ)+1)⁻¹
        |countNormalizedSwitchBridgeEnergySmallTailTaylorRemainder m t (F n i t)-
          countNormalizedSwitchBridgeEnergySmallTailTaylorCoefficient m| < ε := by
  let A := countNormalizedSwitchBridgeEnergySmallTailWeight
  let P (m : ℕ) (t : ℝ) := (2*Real.sqrt 2/Real.sqrt Real.pi)*
    (∑ j ∈ Finset.range m,
      reciprocalGaussianGammaTaylorCoefficient (poissonSwitchVarianceRate/(8*(4/Real.pi))) j*t^j)
  have hK (m : ℕ) : Tendsto (fun x : ℝ ↦
      (A x*(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x)-P m x)/x^m)
      (𝓝[>] (0:ℝ)) (𝓝 (countNormalizedSwitchBridgeEnergySmallTailTaylorCoefficient m)) := by
    simpa only [A,P,countNormalizedSwitchBridgeEnergySmallTailWeight,
      countNormalizedSwitchBridgeEnergySmallTailTaylorCoefficient,div_div] using
      tendsto_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_taylor_remainder m
  exact exists_diagonal_smallTailExpansion hS (F:=F)
    (G:=fun x ↦ (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x))
    (A:=A) (P:=P) (fun _ _ ↦ Real.exp_pos _) hK hF

def BandSwitchEnergyGivenEndpointSmallTailTaylorLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    ∀ m : ℕ, ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B →
      let t := ((N n:ℝ)+1)⁻¹
      let P := bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a
      let p := (P : Measure ℝ).real (Iic t)
      |countNormalizedSwitchBridgeEnergySmallTailTaylorRemainder m t p-
        countNormalizedSwitchBridgeEnergySmallTailTaylorCoefficient m| < ε

theorem exists_bandSwitchEnergyGivenEndpoint_smallTailTaylorLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) :
    BandSwitchEnergyGivenEndpointSmallTailTaylorLimit W L r s z := by
  let S (k : ℕ) : Set (ℝ × Bool × Bool) := {i | i.1 ≤ (k:ℝ)}
  let P (n : ℕ) (i : ℝ × Bool × Bool) :=
    bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) i.2.1 i.2.2 i.1
  let F (n : ℕ) (i : ℝ × Bool × Bool) (x : ℝ) := (P n i : Measure ℝ).real (Iic x)
  let G (x : ℝ) := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x)
  have hS : Monotone S := by
    intro k l hkl i hi
    exact (show i.1 ≤ (k:ℝ) from hi).trans (by exact_mod_cast hkl)
  have hF (k : ℕ) (x : ℝ) (_ : 0 < x) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ i ∈ S k, |F n i x-G x| < ε := by
    filter_upwards [eventually_uniform_bandSwitchEnergyGivenEndpoint_Iic_of_upper_level W L r s z hLaw (k:ℝ) hε]
      with n hn i hi
    exact hn i.2.1 i.2.2 i.1 hi x
  obtain ⟨N,hMono,hN,hApprox⟩ := exists_diagonal_countNormalizedSwitchBridgeEnergySmallTailTaylor hS hF
  refine ⟨N,hMono,hN,?_⟩
  intro m B ε hε
  obtain ⟨k,hk⟩ := exists_nat_ge B
  filter_upwards [hApprox m k ε hε] with n hn v w a ha
  exact hn (a,v,w) (ha.trans hk)

namespace PlanarPoissonSample

def PoissonSwitchEnergyGivenEndpointSmallTailTaylorLimit : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    ∀ m : ℕ, ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a ≤ B,
      let t := ((N n:ℝ)+1)⁻¹
      let p := (poissonSwitchEnergyGivenEndpointLaw n a : Measure ℝ).real (Iic t)
      |countNormalizedSwitchBridgeEnergySmallTailTaylorRemainder m t p-
        countNormalizedSwitchBridgeEnergySmallTailTaylorCoefficient m| < ε

theorem exists_poissonSwitchEnergyGivenEndpoint_smallTailTaylorLimit :
    PoissonSwitchEnergyGivenEndpointSmallTailTaylorLimit := by
  let S (k : ℕ) := Iic (k:ℝ)
  let F (n : ℕ) (a x : ℝ) := (poissonSwitchEnergyGivenEndpointLaw n a : Measure ℝ).real (Iic x)
  let G (x : ℝ) := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x)
  have hS : Monotone S := fun _ _ h ↦ Iic_subset_Iic.mpr (by exact_mod_cast h)
  have hF (k : ℕ) (x : ℝ) (_ : 0 < x) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ a ∈ S k, |F n a x-G x| < ε := by
    filter_upwards [eventually_uniform_poissonSwitchEnergyGivenEndpoint_Iic_of_upper_level (k:ℝ) hε]
      with n hn a ha
    exact hn a ha x
  obtain ⟨N,hMono,hN,hApprox⟩ := exists_diagonal_countNormalizedSwitchBridgeEnergySmallTailTaylor hS hF
  refine ⟨N,hMono,hN,?_⟩
  intro m B ε hε
  obtain ⟨k,hk⟩ := exists_nat_ge B
  filter_upwards [hApprox m k ε hε] with n hn a ha
  exact hn a (ha.trans hk)

end PlanarPoissonSample

end NHBandPoisson
