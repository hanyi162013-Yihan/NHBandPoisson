module

public import NHBandPoisson.QuantileObservationLimit
public import NHBandPoisson.JointDyadicProfileLawApproximation

/-! The scaled empirical and inverse discrepancies converge jointly
to a continuous path and its negative. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def empiricalInverseProfilePair {J : Type*}
    (r : J → ℝ) (F : J → unitInterval → unitInterval) (i : Bool × J) (t : unitInterval) : ℝ :=
  r i.2*((if i.1 then (unitIntervalGeneralizedInverse (F i.2) t:ℝ) else (F i.2 t:ℝ))-(t:ℝ))

def empiricalInverseProxyPair {J : Type*}
    (f : J → C(unitInterval, ℝ)) (i : Bool × J) : C(unitInterval, ℝ) :=
  if i.1 then -f i.2 else f i.2

theorem continuous_empiricalInverseProxyPair {J : Type*} :
    Continuous (empiricalInverseProxyPair (J:=J)) := by
  apply continuous_pi
  rintro ⟨b,j⟩
  cases b
  · exact continuous_apply j
  · exact (continuous_apply j).neg

theorem measurable_empiricalInverseProfilePair {Ω J : Type*} [MeasurableSpace Ω]
    {r : Ω → J → ℝ} {F : Ω → J → unitInterval → unitInterval}
    (hR : ∀ j, Measurable (fun p ↦ r p j)) (hF : ∀ j t, Measurable (fun p ↦ F p j t))
    (hM : ∀ p j, Monotone (F p j)) (i : Bool × J) (t : unitInterval) :
    Measurable (fun p ↦ empiricalInverseProfilePair (r p) (F p) i t) := by
  rcases i with ⟨b,j⟩
  cases b
  · exact (hR j).mul ((measurable_subtype_coe.comp (hF j t)).sub_const _)
  · have hQ := measurable_unitIntervalGeneralizedInverse_of_dyadic_eval (fun p ↦ hM p j)
      (fun m i ↦ hF j (unitDyadicGrid m i)) t
    exact (hR j).mul ((measurable_subtype_coe.comp hQ).sub_const _)

def dyadicEmpiricalInversePathPair {J : Type*} (m : ℕ)
    (r : J → ℝ) (F : J → unitInterval → unitInterval) (i : Bool × J) : C(unitInterval, ℝ) :=
  unitDyadicLinearInterpolant m (empiricalInverseProfilePair r F i)

theorem measurable_dyadicEmpiricalInversePathPair {Ω J : Type*} [MeasurableSpace Ω]
    (m : ℕ) {r : Ω → J → ℝ} {F : Ω → J → unitInterval → unitInterval}
    (hR : ∀ j, Measurable (fun p ↦ r p j)) (hF : ∀ j t, Measurable (fun p ↦ F p j t))
    (hM : ∀ p j, Monotone (F p j)) :
    Measurable (fun p ↦ dyadicEmpiricalInversePathPair m (r p) (F p)) :=
  Measurable.of_eval fun i ↦ measurable_unitDyadicLinearInterpolant m
    (measurable_empiricalInverseProfilePair hR hF hM i)

theorem ae_eventually_empiricalInverseProfilePair_sub_proxy_on_compact
    {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → Ω → J → unitInterval → unitInterval) (hF : ∀ n p j, Monotone (F n p j))
    (r : ℕ → Ω → J → ℝ) (G : ℕ → Ω → J → C(unitInterval, ℝ))
    (hEnd : ∀ n p j, G n p j 0 = 0 ∧ G n p j 1 = 0)
    (hRate : ∀ᵐ p ∂μ, ∀ j, Tendsto (fun n ↦ r n p j) atTop atTop)
    (hApprox : ∀ᵐ p ∂μ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ j u,
      |r n p j*((F n p j u:ℝ)-(u:ℝ))-G n p j u| < ε)
    (K : Set (J → C(unitInterval, ℝ))) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ p ∂μ, ∀ᶠ n in atTop, G n p ∈ K → ∀ i t,
      |empiricalInverseProfilePair (r n p) (F n p) i t-empiricalInverseProxyPair (G n p) i t| ≤ ε := by
  filter_upwards [hApprox,ae_eventually_uniform_quantileDiscrepancy_add_le_on_compact μ
    id F hF r G hEnd hRate hApprox hK hε] with p hp hInv
  filter_upwards [hp ε hε,hInv] with n hn hI hk
  rintro ⟨b,j⟩ t
  cases b
  · exact (hn j t).le
  · change |r n p j*((unitIntervalGeneralizedInverse (F n p j) t:ℝ)-(t:ℝ))-(-G n p j t)| ≤ ε
    rw [sub_neg_eq_add]
    exact hI hk j t

set_option maxHeartbeats 8500000 in
theorem tendsto_empiricalInversePairPathLaw_of_tight_path_approximation
    {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (F : ℕ → Ω → J → unitInterval → unitInterval) (hF : ∀ n p j, Monotone (F n p j))
    (r : ℕ → Ω → J → ℝ) (G : ℕ → Ω → J → C(unitInterval, ℝ)) (hG : ∀ n, Measurable (G n))
    (hEnd : ∀ n p j, G n p j 0 = 0 ∧ G n p j 1 = 0)
    (hRate : ∀ᵐ p ∂μ, ∀ j, Tendsto (fun n ↦ r n p j) atTop atTop)
    (hApprox : ∀ᵐ p ∂μ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ j u,
      |r n p j*((F n p j u:ℝ)-(u:ℝ))-G n p j u| < ε)
    (hRm : ∀ n j, Measurable (fun p ↦ r n p j))
    (hFm : ∀ n j t, Measurable (fun p ↦ F n p j t))
    {Q : ProbabilityMeasure (J → C(unitInterval, ℝ))}
    (hLaw : Tendsto (fun n ↦ observationLaw μ (hG n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw μ
      (measurable_dyadicEmpiricalInversePathPair (m n) (hRm n) (hFm n) (hF n)))
      atTop (𝓝 (Q.map empiricalInverseProxyPair)) := by
  apply tendsto_dyadicProfilePathLaw_of_tight_path_approximation μ m hm G hG hLaw
    empiricalInverseProxyPair continuous_empiricalInverseProxyPair
    (fun n p ↦ empiricalInverseProfilePair (r n p) (F n p))
    (fun n ↦ measurable_empiricalInverseProfilePair (hRm n) (hFm n) (hF n))
  exact ae_eventually_empiricalInverseProfilePair_sub_proxy_on_compact μ F hF r G hEnd hRate hApprox

set_option maxHeartbeats 8500000 in
theorem tendsto_jointEmpiricalInversePairPathLaw_of_tight_path_approximation
    {Ω J A : Type*} [MeasurableSpace Ω] [Fintype J]
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (Z : ℕ → Ω → A) (hZ : ∀ n, Measurable (Z n))
    (F : ℕ → Ω → J → unitInterval → unitInterval) (hF : ∀ n p j, Monotone (F n p j))
    (r : ℕ → Ω → J → ℝ) (G : ℕ → Ω → J → C(unitInterval, ℝ)) (hG : ∀ n, Measurable (G n))
    (hEnd : ∀ n p j, G n p j 0 = 0 ∧ G n p j 1 = 0)
    (hRate : ∀ᵐ p ∂μ, ∀ j, Tendsto (fun n ↦ r n p j) atTop atTop)
    (hApprox : ∀ᵐ p ∂μ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ j u,
      |r n p j*((F n p j u:ℝ)-(u:ℝ))-G n p j u| < ε)
    (hRm : ∀ n j, Measurable (fun p ↦ r n p j))
    (hFm : ∀ n j t, Measurable (fun p ↦ F n p j t))
    {Q : ProbabilityMeasure (A × (J → C(unitInterval, ℝ)))}
    (hLaw : Tendsto (fun n ↦ observationLaw μ ((hZ n).prodMk (hG n))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw μ ((hZ n).prodMk
      (measurable_dyadicEmpiricalInversePathPair (m n) (hRm n) (hFm n) (hF n))))
      atTop (𝓝 (Q.map (fun x ↦ (x.1,empiricalInverseProxyPair x.2)))) :=
  tendsto_jointDyadicProfilePathLaw_of_tight_path_approximation μ m hm Z hZ G hG hLaw
    empiricalInverseProxyPair continuous_empiricalInverseProxyPair
    (fun n p ↦ empiricalInverseProfilePair (r n p) (F n p))
    (fun n ↦ measurable_empiricalInverseProfilePair (hRm n) (hFm n) (hF n))
    (ae_eventually_empiricalInverseProfilePair_sub_proxy_on_compact μ F hF r G hEnd hRate hApprox)

end NHBandPoisson
