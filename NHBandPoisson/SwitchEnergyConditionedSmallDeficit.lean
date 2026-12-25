module

public import NHBandPoisson.DiagonalLowerTailDeficitLimit
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallDeficit
public import NHBandPoisson.SwitchEnergyConditionedSmallTail

/-! The exponential conditional deficit and its first correction
transfer along one slow cutoff for each finite endpoint-conditioned model. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def CountNormalizedSwitchEnergySmallDeficitApproximation
    (P : ProbabilityMeasure ℝ) (x ε : ℝ) : Prop :=
  0 < (P : Measure ℝ).real (Iic x) ∧
    ∀ t : ℝ, |(lowerTailDeficitLaw P x : Measure ℝ).real (Ioi t)-
      (lowerTailDeficitLaw poissonCountNormalizedSwitchBridgeEnergyLimitLaw x : Measure ℝ).real (Ioi t)|/x < ε

def CountNormalizedSwitchEnergySmallDeficitFirstCorrection
    (P : ProbabilityMeasure ℝ) (x t ε : ℝ) : Prop :=
  let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
  |((lowerTailDeficitLaw P x : Measure ℝ).real (Ioi t)-Real.exp (-β*t))/x-
    (-(β*t^2)*Real.exp (-β*t))| < ε

set_option maxHeartbeats 4800000 in
private theorem exists_diagonal_countNormalizedSwitchEnergySmallDeficit
    {ι : Type*} {S : ℕ → Set ι} (hS : Monotone S) {P : ℕ → ι → ProbabilityMeasure ℝ}
    (hModel : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x : ℝ,
      |(P n i : Measure ℝ).real (Iic x)-
        (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x)| < ε) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      (∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
        CountNormalizedSwitchEnergySmallDeficitApproximation (P n i) (((N n:ℝ)+1)⁻¹) ε) ∧
      (∀ t ≥ (0:ℝ), ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
        CountNormalizedSwitchEnergySmallDeficitFirstCorrection (P n i) (((N n:ℝ)+1)⁻¹) t ε) := by
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
  let C := 2*Real.sqrt 2/Real.sqrt Real.pi
  have hC : 0 < C := by unfold C; positivity
  have hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*(Q : Measure ℝ).real (Iic x))
      (𝓝[>] (0:ℝ)) (𝓝 C) := by
    simpa only [β,C,Q,div_div] using tendsto_exp_mul_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic
  obtain ⟨N,hMono,hN,hApp⟩ := exists_diagonal_lowerTailDeficitLaw_approximation (Q:=Q) hS
    measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton
    (fun _ hx ↦ measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_pos hx)
    hC hTail hModel
  refine ⟨N,hMono,hN,hApp,?_⟩
  intro t ht k ε hε
  let x (n : ℕ) := ((N n:ℝ)+1)⁻¹
  let c := Real.exp (-β*t)
  let K := -(β*t^2)*c
  let G (y : ℝ) := (lowerTailDeficitLaw Q y : Measure ℝ).real (Ioi t)
  have hX : Tendsto x atTop (𝓝[>] (0:ℝ)) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).comp hN
  have hRef : Tendsto (fun y : ℝ ↦ (G y-c)/y) (𝓝[>] (0:ℝ)) (𝓝 K) :=
    poissonCountNormalizedSwitchBridgeEnergyLimitLaw_smallDeficit_limit.2 t ht
  have hEv := Metric.tendsto_nhds.mp (hRef.comp hX) (ε/2) (half_pos hε)
  filter_upwards [hApp k (ε/2) (half_pos hε),hEv] with n hApp hEv i hi
  let F := (lowerTailDeficitLaw (P n i) (x n) : Measure ℝ).real (Ioi t)
  have hx : 0 < x n := by unfold x; positivity
  have h₁ : |(F-G (x n))/x n| < ε/2 := by
    rw [abs_div,abs_of_pos hx]
    exact (hApp i hi).2 t
  have h₂ : |(G (x n)-c)/x n-K| < ε/2 := by simpa only [Real.dist_eq,Function.comp_def] using hEv
  change |(F-c)/x n-K| < ε
  rw [show (F-c)/x n-K = (F-G (x n))/x n+((G (x n)-c)/x n-K) by ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (by ring))

def BandSwitchEnergyGivenEndpointSmallDeficitLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    (∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B →
      let P := bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a
      CountNormalizedSwitchEnergySmallDeficitApproximation P (((N n:ℝ)+1)⁻¹) ε) ∧
    (∀ t ≥ (0:ℝ), ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B →
      let P := bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a
      CountNormalizedSwitchEnergySmallDeficitFirstCorrection P (((N n:ℝ)+1)⁻¹) t ε)

theorem exists_bandSwitchEnergyGivenEndpoint_smallDeficitLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) :
    BandSwitchEnergyGivenEndpointSmallDeficitLimit W L r s z := by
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
  obtain ⟨N,hMono,hN,hA,hC⟩ := exists_diagonal_countNormalizedSwitchEnergySmallDeficit hS hF
  refine ⟨N,hMono,hN,?_,?_⟩
  · intro B ε hε
    obtain ⟨k,hk⟩ := exists_nat_ge B
    filter_upwards [hA k ε hε] with n hn v w a ha
    exact hn (a,v,w) (ha.trans hk)
  · intro t ht B ε hε
    obtain ⟨k,hk⟩ := exists_nat_ge B
    filter_upwards [hC t ht k ε hε] with n hn v w a ha
    exact hn (a,v,w) (ha.trans hk)

namespace PlanarPoissonSample

def PoissonSwitchEnergyGivenEndpointSmallDeficitLimit : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    (∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a ≤ B,
      CountNormalizedSwitchEnergySmallDeficitApproximation
        (poissonSwitchEnergyGivenEndpointLaw n a) (((N n:ℝ)+1)⁻¹) ε) ∧
    (∀ t ≥ (0:ℝ), ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a ≤ B,
      CountNormalizedSwitchEnergySmallDeficitFirstCorrection
        (poissonSwitchEnergyGivenEndpointLaw n a) (((N n:ℝ)+1)⁻¹) t ε)

theorem exists_poissonSwitchEnergyGivenEndpoint_smallDeficitLimit :
    PoissonSwitchEnergyGivenEndpointSmallDeficitLimit := by
  let S (k : ℕ) := Iic (k:ℝ)
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  have hS : Monotone S := fun _ _ h ↦ Iic_subset_Iic.mpr (by exact_mod_cast h)
  have hF (k : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ a ∈ S k, ∀ x : ℝ,
      |(poissonSwitchEnergyGivenEndpointLaw n a : Measure ℝ).real (Iic x)-
        (Q : Measure ℝ).real (Iic x)| < ε := by
    filter_upwards [eventually_uniform_poissonSwitchEnergyGivenEndpoint_Iic_of_upper_level (k:ℝ) hε]
      with n hn a ha x
    exact hn a ha x
  obtain ⟨N,hMono,hN,hA,hC⟩ := exists_diagonal_countNormalizedSwitchEnergySmallDeficit hS hF
  refine ⟨N,hMono,hN,?_,?_⟩
  · intro B ε hε
    obtain ⟨k,hk⟩ := exists_nat_ge B
    filter_upwards [hA k ε hε] with n hn a ha
    exact hn a (ha.trans hk)
  · intro t ht B ε hε
    obtain ⟨k,hk⟩ := exists_nat_ge B
    filter_upwards [hC t ht k ε hε] with n hn a ha
    exact hn a (ha.trans hk)

end PlanarPoissonSample

end NHBandPoisson
