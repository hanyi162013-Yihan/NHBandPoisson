module

public import NHBandPoisson.CompensatedBridgeEnergyTailCrossings
public import NHBandPoisson.SwitchEnergyShiftedGammaMatrixTailProfile

/-! Both signs of each tail discrepancy persist under count conditioning
on every upper-bounded range of levels, on one common mode schedule. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def BandSwitchEnergyGivenEndpointTailErrorBothSigns
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) (N : ℕ → ℕ)
    (Q : ℕ → ℝ → ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ∀ B : ℝ, ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B →
    Q (N n) x < bandSwitchEnergyGivenEndpointTail (W:=W n) (L:=L n) (s n) (z n) (r n) v w a x ∧
    bandSwitchEnergyGivenEndpointTail (W:=W n) (L:=L n) (s n) (z n) (r n) v w a y < Q (N n) y

theorem bandSwitchEnergyGivenEndpointTailErrorBothSigns_of_profile
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) (N : ℕ → ℕ)
    (Q : ℕ → ℝ → ℝ) (p : ℕ) {b c : ℝ} {J : ℝ → ℝ} (hb : b ≠ 0) (hc : 0 < c)
    (hPos : ∃ u > (0:ℝ), 0 < J u) (hNeg : ∃ v > (0:ℝ), J v < 0)
    (h : ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B → ∀ t : ℝ,
      |(N n:ℝ)^p*(bandSwitchEnergyGivenEndpointTail (W:=W n) (L:=L n) (s n) (z n) (r n) v w a t-Q (N n) t)-
        b*J (t/c)| < ε) :
    BandSwitchEnergyGivenEndpointTailErrorBothSigns W L r s z N Q := by
  obtain ⟨x,y,hx,hy,hX,hY⟩ := exists_positive_tail_profile_both_signs hb hc hPos hNeg
  refine ⟨x,y,hx,hy,fun B ↦ ?_⟩
  let ε := min (b*J (x/c)/2) (-(b*J (y/c))/2)
  have hε : 0 < ε := lt_min (half_pos hX) (half_pos (neg_pos.mpr hY))
  have he₁ : ε ≤ b*J (x/c)/2 := min_le_left _ _
  have he₂ : ε ≤ -(b*J (y/c))/2 := min_le_right _ _
  filter_upwards [h B ε hε] with n hn v w a ha
  let F := bandSwitchEnergyGivenEndpointTail (W:=W n) (L:=L n) (s n) (z n) (r n) v w a
  have h1 := (abs_lt.mp (hn v w a ha x)).1
  have h2 := (abs_lt.mp (hn v w a ha y)).2
  change -ε < (N n:ℝ)^p*(F x-Q (N n) x)-b*J (x/c) at h1
  change (N n:ℝ)^p*(F y-Q (N n) y)-b*J (y/c) < ε at h2
  have hp : 0 ≤ (N n:ℝ)^p := by positivity
  change Q (N n) x < F x ∧ F y < Q (N n) y
  constructor
  · by_contra! hbad
    linarith [mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hbad)]
  · by_contra! hbad
    linarith [mul_nonneg hp (sub_nonneg.mpr hbad)]

theorem exists_bandSwitchEnergyGivenEndpoint_compensatedTailSigns
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      BandSwitchEnergyGivenEndpointTailErrorBothSigns W L r s z N poissonSwitchEnergyMeanCorrectedTailProbability ∧
      BandSwitchEnergyGivenEndpointTailErrorBothSigns W L r s z N poissonSwitchEnergyMomentMatchedTailProbability ∧
      BandSwitchEnergyGivenEndpointTailErrorBothSigns W L r s z N poissonSwitchEnergyShiftedGammaTailProbability := by
  obtain ⟨N,hMono,hN,g,D,H,J,hD,hH,hJ,hTail,hProfile⟩ :=
    exists_bandSwitchEnergyGivenEndpoint_compensatedTailProfiles W L r s z hLaw
  obtain ⟨g',D',H',J',hD',hH',hJ',hTail',⟨hDpos,hDneg⟩,⟨hHpos,hHneg⟩,⟨hJpos,hJneg⟩⟩ :=
    exists_bridge_energy_density_derivatives_both_signs
  obtain ⟨he,heD,heH,heJ⟩ := eq_of_tail_density_derivatives hD hH hJ hD' hH' hJ' hTail hTail'
  subst g'
  subst D'
  subst H'
  subst J'
  let a := poissonSwitchVarianceRate/Real.pi^2
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  have hc : 0 < (4/Real.pi)⁻¹ := by positivity
  refine ⟨N,hMono,hN,
    bandSwitchEnergyGivenEndpointTailErrorBothSigns_of_profile W L r s z N _ 3
      (neg_ne_zero.mpr (by positivity : 0 < a^2/3).ne') hc hDpos hDneg ?_,
    bandSwitchEnergyGivenEndpointTailErrorBothSigns_of_profile W L r s z N _ 5
      (show 4*a^3/15 ≠ 0 by positivity) hc hHpos hHneg ?_,
    bandSwitchEnergyGivenEndpointTailErrorBothSigns_of_profile W L r s z N _ 7
      (neg_ne_zero.mpr (by positivity : 0 < 8*a^4/175).ne') hc hJpos hJneg ?_⟩
  · intro B ε hε
    filter_upwards [hProfile B ε hε] with n hn v w a ha t
    simpa only [neg_mul,sub_neg_eq_add] using (hn v w a ha t).1
  · intro B ε hε
    filter_upwards [hProfile B ε hε] with n hn v w a ha t
    exact (hn v w a ha t).2.1
  · intro B ε hε
    filter_upwards [hProfile B ε hε] with n hn v w a ha t
    simpa only [neg_mul,sub_neg_eq_add] using (hn v w a ha t).2.2

end NHBandPoisson
