module

public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTail
public import NHBandPoisson.DiagonalLogSmallProbability
public import NHBandPoisson.PoissonConditionedEnergyIntegratedTail

/-! A slow shrinking threshold transfers the exact lower-tail logarithm
to finite Poisson observations and both band matrix laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

private theorem abs_measureReal_Iic_sub_eq_abs_measureReal_Ioi_sub
    (P Q : ProbabilityMeasure ℝ) (x : ℝ) :
    |(P : Measure ℝ).real (Iic x)-(Q : Measure ℝ).real (Iic x)| =
      |(P : Measure ℝ).real (Ioi x)-(Q : Measure ℝ).real (Ioi x)| := by
  have hP := measureReal_add_measureReal_compl (μ:=(P : Measure ℝ)) (measurableSet_Iic (a:=x))
  have hQ := measureReal_add_measureReal_compl (μ:=(Q : Measure ℝ)) (measurableSet_Iic (a:=x))
  rw [compl_Iic,probReal_univ] at hP hQ
  rw [abs_sub_comm ((P : Measure ℝ).real (Ioi x))]
  congr 1
  linarith

theorem eventually_uniform_bandSwitchEnergyGivenEndpoint_Iic_of_upper_level
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B → ∀ x : ℝ,
      |(bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a : Measure ℝ).real (Iic x)-
        (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x)| < ε := by
  have h := Filter.eventually_all.mpr fun v : Bool ↦ Filter.eventually_all.mpr fun w : Bool ↦
    eventually_uniform_bandSwitchEnergyGivenEndpoint_gt_of_upper_level W L r s z hLaw v w B hε
  filter_upwards [h] with n hn v w a ha x
  rw [abs_measureReal_Iic_sub_eq_abs_measureReal_Ioi_sub]
  exact hn v w a ha x

def BandSwitchEnergyGivenEndpointSmallTailLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B →
      let t := ((N n:ℝ)+1)⁻¹
      let P := bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a
      let p := (P : Measure ℝ).real (Iic t)
      0 < p ∧ |t*Real.log p-(-poissonSwitchVarianceRate/(8*(4/Real.pi)))| < ε

set_option maxHeartbeats 3650000 in
theorem exists_bandSwitchEnergyGivenEndpoint_smallTailLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) :
    BandSwitchEnergyGivenEndpointSmallTailLimit W L r s z := by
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
    filter_upwards [eventually_uniform_bandSwitchEnergyGivenEndpoint_Iic_of_upper_level
      W L r s z hLaw (k:ℝ) hε] with n hn i hi
    exact hn i.2.1 i.2.2 i.1 hi x
  obtain ⟨N,hMono,hN,hApprox⟩ := exists_diagonal_log_small_probability hS
    (fun x hx ↦ measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_pos hx)
    tendsto_mul_log_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic hF
  refine ⟨N,hMono,hN,?_⟩
  intro B ε hε
  obtain ⟨k,hk⟩ := exists_nat_ge B
  filter_upwards [hApprox k ε hε] with n hn v w a ha
  have h := hn (a,v,w) (ha.trans hk)
  exact h

namespace PlanarPoissonSample

theorem eventually_uniform_poissonSwitchEnergyGivenEndpoint_Iic_of_upper_level (B : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ≤ B, ∀ x : ℝ,
      |(poissonSwitchEnergyGivenEndpointLaw n a : Measure ℝ).real (Iic x)-
        (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x)| < ε := by
  filter_upwards [eventually_uniform_poissonSwitchEnergyGivenEndpoint_gt_of_upper_level B hε] with n hn a ha x
  rw [abs_measureReal_Iic_sub_eq_abs_measureReal_Ioi_sub]
  exact hn a ha x

def PoissonSwitchEnergyGivenEndpointSmallTailLimit : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a ≤ B,
      let t := ((N n:ℝ)+1)⁻¹
      let p := (poissonSwitchEnergyGivenEndpointLaw n a : Measure ℝ).real (Iic t)
      0 < p ∧ |t*Real.log p-(-poissonSwitchVarianceRate/(8*(4/Real.pi)))| < ε

theorem exists_poissonSwitchEnergyGivenEndpoint_smallTailLimit :
    PoissonSwitchEnergyGivenEndpointSmallTailLimit := by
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
  obtain ⟨N,hMono,hN,hApprox⟩ := exists_diagonal_log_small_probability hS
    (fun x hx ↦ measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_pos hx)
    tendsto_mul_log_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic hF
  refine ⟨N,hMono,hN,?_⟩
  intro B ε hε
  obtain ⟨k,hk⟩ := exists_nat_ge B
  filter_upwards [hApprox k ε hε] with n hn a ha
  exact hn a (ha.trans hk)

end PlanarPoissonSample

end NHBandPoisson
