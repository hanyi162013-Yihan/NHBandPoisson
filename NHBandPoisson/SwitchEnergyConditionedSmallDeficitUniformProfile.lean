module

public import NHBandPoisson.ConditionalLowerTailDeficitWorstThreshold
public import NHBandPoisson.SwitchEnergyConditionedSmallDeficit

/-! Uniform deficit-tail profiles and worst-threshold localization
for finite conditioned Poisson and matrix energy laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def CountNormalizedSwitchEnergySmallDeficitTailProfileApproximation
    (P : ProbabilityMeasure ℝ) (x ε : ℝ) : Prop :=
  let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
  let hβ : 0 < β := by positivity [poissonSwitchVarianceRate_pos]
  let Q := exponentialLowerTailDeficitLimitLaw β hβ
  ∀ t : ℝ, |((lowerTailDeficitLaw P x : Measure ℝ).real (Ioi t)-
      (Q : Measure ℝ).real (Ioi t))/x-lowerTailDeficitTailCorrection β t| < ε

def CountNormalizedSwitchEnergySmallDeficitWorstThresholdApproximation
    (P : ProbabilityMeasure ℝ) (x ε η : ℝ) : Prop :=
  let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
  let hβ : 0 < β := by positivity [poissonSwitchVarianceRate_pos]
  let A := lowerTailDeficitLaw P x
  let Q := exponentialLowerTailDeficitLimitLaw β hβ
  ∀ t : ℝ, kolmogorovDistance A Q ≤ |(A : Measure ℝ).real (Ioi t)-
      (Q : Measure ℝ).real (Ioi t)|+η*x → |t-2/β| < ε

theorem exists_countNormalizedSwitchEnergySmallDeficit_worstThresholdApproximation
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ (P : ProbabilityMeasure ℝ) {x : ℝ}, 0 < x →
      CountNormalizedSwitchEnergySmallDeficitTailProfileApproximation P x η →
      CountNormalizedSwitchEnergySmallDeficitWorstThresholdApproximation P x ε η := by
  let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
  have hβ : 0 < β := by unfold β; positivity [poissonSwitchVarianceRate_pos]
  let Q := exponentialLowerTailDeficitLimitLaw β hβ
  obtain ⟨η,hη,hL⟩ := exists_lowerTailDeficitTailCorrection_nearMaximum_localization hβ hε
  refine ⟨η,hη,?_⟩
  intro P x hx hU t hT
  let A := lowerTailDeficitLaw P x
  let T (u : ℝ) := (A : Measure ℝ).real (Ioi u)-(Q : Measure ℝ).real (Ioi u)
  have hK := (abs_probability_tail_difference_le_kolmogorovDistance A Q (2/β)).trans hT
  apply hL (fun u ↦ T u/x) hU t
  simp only [abs_div,abs_of_pos hx]
  change |T (2/β)| ≤ |T t|+η*x at hK
  refine (div_le_div_of_nonneg_right hK hx.le).trans_eq ?_
  rw [add_div,mul_div_cancel_right₀ _ hx.ne']

set_option maxHeartbeats 5000000 in
theorem eventually_countNormalizedSwitchEnergySmallDeficit_tailProfileApproximation
    {ι : Type*} {S : Set ι} {P : ℕ → ι → ProbabilityMeasure ℝ}
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hApp : ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S,
      CountNormalizedSwitchEnergySmallDeficitApproximation (P n i) (((N n:ℝ)+1)⁻¹) δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i ∈ S,
      CountNormalizedSwitchEnergySmallDeficitTailProfileApproximation (P n i) (((N n:ℝ)+1)⁻¹) ε := by
  let x (n : ℕ) := ((N n:ℝ)+1)⁻¹
  let B := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
  have hβ : 0 < β := by unfold β; positivity [poissonSwitchVarianceRate_pos]
  let Q := exponentialLowerTailDeficitLimitLaw β hβ
  let J := lowerTailDeficitTailCorrection β
  have hX : Tendsto x atTop (𝓝[>] (0:ℝ)) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).comp hN
  have hRef : TendstoUniformly (fun x t : ℝ ↦
      ((lowerTailDeficitLaw B x : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t))/x)
      J (𝓝[>] (0:ℝ)) := poissonCountNormalizedSwitchBridgeEnergyLimitLaw_smallDeficit_uniformTailProfile
  have hClose := hX.eventually (Metric.tendstoUniformly_iff.mp hRef (ε/2) (half_pos hε))
  filter_upwards [hApp (ε/2) (half_pos hε),hClose] with n hn hC i hi t
  let P₁ := (lowerTailDeficitLaw (P n i) (x n) : Measure ℝ).real (Ioi t)
  let P₂ := (lowerTailDeficitLaw B (x n) : Measure ℝ).real (Ioi t)
  let P₃ := (Q : Measure ℝ).real (Ioi t)
  have hx : 0 < x n := by unfold x; positivity
  have hA : |(P₁-P₂)/x n| < ε/2 := by
    rw [abs_div,abs_of_pos hx]
    exact (hn i hi).2 t
  have hB : |(P₂-P₃)/x n-J t| < ε/2 := by
    simpa only [Real.dist_eq,abs_sub_comm] using hC t
  change |(P₁-P₃)/x n-J t| < ε
  rw [show (P₁-P₃)/x n-J t = (P₁-P₂)/x n+((P₂-P₃)/x n-J t) by ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add hA hB).trans_eq (by ring))

def BandSwitchEnergyGivenEndpointSmallDeficitTailProfileLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    (∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B →
      let P := bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a
      CountNormalizedSwitchEnergySmallDeficitTailProfileApproximation P (((N n:ℝ)+1)⁻¹) ε) ∧
    (∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ B : ℝ, ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B →
      let P := bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a
      CountNormalizedSwitchEnergySmallDeficitWorstThresholdApproximation P (((N n:ℝ)+1)⁻¹) ε η)

theorem exists_bandSwitchEnergyGivenEndpoint_smallDeficitTailProfileLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) :
    BandSwitchEnergyGivenEndpointSmallDeficitTailProfileLimit W L r s z := by
  obtain ⟨N,hMono,hN,hA,_⟩ := exists_bandSwitchEnergyGivenEndpoint_smallDeficitLimit W L r s z hLaw
  have hU (B ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B →
      let P := bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a
      CountNormalizedSwitchEnergySmallDeficitTailProfileApproximation P (((N n:ℝ)+1)⁻¹) ε := by
    let S : Set (ℝ × Bool × Bool) := {i | i.1 ≤ B}
    let P (n : ℕ) (i : ℝ × Bool × Bool) :=
      bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) i.2.1 i.2.2 i.1
    have hApp (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ i ∈ S,
        CountNormalizedSwitchEnergySmallDeficitApproximation (P n i) (((N n:ℝ)+1)⁻¹) δ := by
      filter_upwards [hA B δ hδ] with n hn i hi
      exact hn i.2.1 i.2.2 i.1 hi
    have h := eventually_countNormalizedSwitchEnergySmallDeficit_tailProfileApproximation hN hApp hε
    filter_upwards [h] with n hn v w a ha
    exact hn (a,v,w) ha
  refine ⟨N,hMono,hN,hU,?_⟩
  intro ε hε
  obtain ⟨η,hη,hL⟩ := exists_countNormalizedSwitchEnergySmallDeficit_worstThresholdApproximation hε
  refine ⟨η,hη,fun B ↦ ?_⟩
  filter_upwards [hU B η hη] with n hn v w a ha
  exact hL _ (by positivity) (hn v w a ha)

namespace PlanarPoissonSample

def PoissonSwitchEnergyGivenEndpointSmallDeficitTailProfileLimit : Prop :=
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    (∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a ≤ B,
      CountNormalizedSwitchEnergySmallDeficitTailProfileApproximation
        (poissonSwitchEnergyGivenEndpointLaw n a) (((N n:ℝ)+1)⁻¹) ε) ∧
    (∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ B : ℝ, ∀ᶠ n in atTop, ∀ a ≤ B,
      CountNormalizedSwitchEnergySmallDeficitWorstThresholdApproximation
        (poissonSwitchEnergyGivenEndpointLaw n a) (((N n:ℝ)+1)⁻¹) ε η)

theorem exists_poissonSwitchEnergyGivenEndpoint_smallDeficitTailProfileLimit :
    PoissonSwitchEnergyGivenEndpointSmallDeficitTailProfileLimit := by
  obtain ⟨N,hMono,hN,hA,_⟩ := exists_poissonSwitchEnergyGivenEndpoint_smallDeficitLimit
  have hU (B ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ a ≤ B,
      CountNormalizedSwitchEnergySmallDeficitTailProfileApproximation
        (poissonSwitchEnergyGivenEndpointLaw n a) (((N n:ℝ)+1)⁻¹) ε :=
    eventually_countNormalizedSwitchEnergySmallDeficit_tailProfileApproximation
      (S:=Iic B) (P:=poissonSwitchEnergyGivenEndpointLaw) hN (hA B) hε
  refine ⟨N,hMono,hN,hU,?_⟩
  intro ε hε
  obtain ⟨η,hη,hL⟩ := exists_countNormalizedSwitchEnergySmallDeficit_worstThresholdApproximation hε
  refine ⟨η,hη,fun B ↦ ?_⟩
  filter_upwards [hU B η hη] with n hn a ha
  exact hL _ (by positivity) (hn a ha)

end PlanarPoissonSample

end NHBandPoisson
