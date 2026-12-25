module

public import NHBandPoisson.SwitchEnergyConditionedSmallDeficit
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallDeficitKolmogorov

/-! A cutoff schedule that gives a uniform deficit-tail comparison
also preserves the sharp Kolmogorov distance to the exponential law. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def CountNormalizedSwitchEnergySmallDeficitKolmogorovApproximation
    (P : ProbabilityMeasure ℝ) (x ε : ℝ) : Prop :=
  let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
  let hβ : 0 < β := by positivity [poissonSwitchVarianceRate_pos]
  |kolmogorovDistance (lowerTailDeficitLaw P x) (exponentialLowerTailDeficitLimitLaw β hβ)/x-
    (4/β)*Real.exp (-2)| < ε

theorem eventually_countNormalizedSwitchEnergySmallDeficit_kolmogorovApproximation
    {ι : Type*} {S : Set ι} {P : ℕ → ι → ProbabilityMeasure ℝ}
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hApp : ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S,
      CountNormalizedSwitchEnergySmallDeficitApproximation (P n i) (((N n:ℝ)+1)⁻¹) δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i ∈ S,
      CountNormalizedSwitchEnergySmallDeficitKolmogorovApproximation (P n i) (((N n:ℝ)+1)⁻¹) ε := by
  let x (n : ℕ) := ((N n:ℝ)+1)⁻¹
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
  have hβ : 0 < β := by unfold β; positivity [poissonSwitchVarianceRate_pos]
  let R := exponentialLowerTailDeficitLimitLaw β hβ
  let K := (4/β)*Real.exp (-2)
  have hX : Tendsto x atTop (𝓝[>] (0:ℝ)) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).comp hN
  have hRef : Tendsto (fun y : ℝ ↦ kolmogorovDistance (lowerTailDeficitLaw Q y) R/y)
      (𝓝[>] 0) (𝓝 K) :=
    poissonCountNormalizedSwitchBridgeEnergyLimitLaw_smallDeficit_kolmogorovLimit
  have hClose := Metric.tendsto_nhds.mp (hRef.comp hX) (ε/2) (half_pos hε)
  filter_upwards [hApp (ε/2) (half_pos hε),hClose] with n hA hR i hi
  let A := lowerTailDeficitLaw (P n i) (x n)
  let B := lowerTailDeficitLaw Q (x n)
  have hx : 0 < x n := by unfold x; positivity
  have hBound (t : ℝ) : |(A : Measure ℝ).real (Ioi t)-(B : Measure ℝ).real (Ioi t)| ≤ (ε/2)*x n :=
    (div_lt_iff₀ hx).mp ((hA i hi).2 t) |>.le
  have hK := abs_kolmogorovDistance_sub_le_of_uniform_tails A B R hBound
  have hAB : |(kolmogorovDistance A R-kolmogorovDistance B R)/x n| ≤ ε/2 := by
    rw [abs_div,abs_of_pos hx]
    exact (div_le_iff₀ hx).mpr hK
  have hBK : |kolmogorovDistance B R/x n-K| < ε/2 := by
    simpa only [Real.dist_eq,Function.comp_def] using hR
  change |kolmogorovDistance A R/x n-K| < ε
  rw [show kolmogorovDistance A R/x n-K =
    (kolmogorovDistance A R-kolmogorovDistance B R)/x n+(kolmogorovDistance B R/x n-K) by ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hAB hBK).trans_eq (by ring))

def BandSwitchEnergyGivenEndpointSmallDeficitKolmogorovLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B →
      let P := bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a
      CountNormalizedSwitchEnergySmallDeficitKolmogorovApproximation P (((N n:ℝ)+1)⁻¹) ε

theorem exists_bandSwitchEnergyGivenEndpoint_smallDeficitKolmogorovLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) :
    BandSwitchEnergyGivenEndpointSmallDeficitKolmogorovLimit W L r s z := by
  obtain ⟨N,hMono,hN,hA,_⟩ := exists_bandSwitchEnergyGivenEndpoint_smallDeficitLimit W L r s z hLaw
  refine ⟨N,hMono,hN,?_⟩
  intro B ε hε
  let S : Set (ℝ × Bool × Bool) := {i | i.1 ≤ B}
  let P (n : ℕ) (i : ℝ × Bool × Bool) :=
    bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) i.2.1 i.2.2 i.1
  have hApp (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ i ∈ S,
      CountNormalizedSwitchEnergySmallDeficitApproximation (P n i) (((N n:ℝ)+1)⁻¹) δ := by
    filter_upwards [hA B δ hδ] with n hn i hi
    exact hn i.2.1 i.2.2 i.1 hi
  have h := eventually_countNormalizedSwitchEnergySmallDeficit_kolmogorovApproximation hN hApp hε
  filter_upwards [h] with n hn v w a ha
  exact hn (a,v,w) ha

namespace PlanarPoissonSample

def PoissonSwitchEnergyGivenEndpointSmallDeficitKolmogorovLimit : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a ≤ B,
      CountNormalizedSwitchEnergySmallDeficitKolmogorovApproximation
        (poissonSwitchEnergyGivenEndpointLaw n a) (((N n:ℝ)+1)⁻¹) ε

theorem exists_poissonSwitchEnergyGivenEndpoint_smallDeficitKolmogorovLimit :
    PoissonSwitchEnergyGivenEndpointSmallDeficitKolmogorovLimit := by
  obtain ⟨N,hMono,hN,hA,_⟩ := exists_poissonSwitchEnergyGivenEndpoint_smallDeficitLimit
  exact ⟨N,hMono,hN,fun B _ hε ↦
    eventually_countNormalizedSwitchEnergySmallDeficit_kolmogorovApproximation
      (S:=Iic B) (P:=poissonSwitchEnergyGivenEndpointLaw) hN (hA B) hε⟩

end PlanarPoissonSample

end NHBandPoisson
