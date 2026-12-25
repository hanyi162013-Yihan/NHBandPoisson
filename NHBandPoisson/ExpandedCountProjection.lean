module

public import NHBandPoisson.ExpandedCountProjectionTransport
public import NHBandPoisson.PoissonBorelWindowDirectLimit

/-! Transfer of first Wasserstein convergence from disjoint membership
regions to all finite families of Borel windows. The incidence matrix is
fixed by the index type, even for windows that move with the size. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace NHBandPoisson

open PlanarPoissonSample

variable {I : Type*} [Fintype I]

def windowMembershipIncidence (i : I) (J : WindowMembershipPatterns I) : ℕ := by
  classical
  exact if i ∈ J.val then 1 else 0

theorem windowCountsOfMembershipCounts_eq_projection :
    windowCountsOfMembershipCounts (I:=I) = countIncidenceProjection windowMembershipIncidence := by
  classical
  funext x i
  simp [windowCountsOfMembershipCounts, countIncidenceProjection, windowMembershipIncidence,
    Finset.sum_filter]

/-- The multiplicity of a membership pattern is its number of windows. -/
theorem sum_windowMembershipIncidence (J : WindowMembershipPatterns I) :
    ∑ i, windowMembershipIncidence i J = J.val.card := by
  classical
  simp [windowMembershipIncidence]

theorem countWassersteinOne_membership_le (μ ν : Measure (WindowMembershipPatterns I → ℕ)) :
    countWassersteinOne (μ.map windowCountsOfMembershipCounts)
      (ν.map windowCountsOfMembershipCounts) ≤
        ((max 1 (Fintype.card I) : ℕ):ℝ≥0∞) * countWassersteinOne μ ν := by
  rw [windowCountsOfMembershipCounts_eq_projection]
  apply countWassersteinOne_projection_le μ ν _ (Nat.zero_lt_one.trans_le (le_max_left _ _))
  intro J
  rw [sum_windowMembershipIncidence]
  exact (Finset.card_le_univ _).trans (le_max_right _ _)

theorem tendsto_countWassersteinOne_membership {α : Type*} {l : Filter α}
    {μ ν : α → Measure (WindowMembershipPatterns I → ℕ)}
    (h : Tendsto (fun n ↦ countWassersteinOne (μ n) (ν n)) l (𝓝 0)) :
    Tendsto (fun n ↦ countWassersteinOne ((μ n).map windowCountsOfMembershipCounts)
      ((ν n).map windowCountsOfMembershipCounts)) l (𝓝 0) := by
  simpa only [windowCountsOfMembershipCounts_eq_projection] using
    tendsto_countWassersteinOne_projection windowMembershipIncidence h

/-- For every matrix law the comparison on overlapping windows is bounded
by the comparison on disjoint atoms, uniformly over all scales and centers. -/
theorem countWassersteinOne_scaled_membership_le {W L : ℕ} (μ : Measure (BandMatrix W L))
    (s : ℝ) (z : ℂ) {B : I → Set ℂ} (hB : ∀ i, MeasurableSet (B i))
    (ν : Measure (WindowMembershipPatterns I → ℕ)) :
    countWassersteinOne (scaledBandWindowCountVectorLaw μ s z B)
      (ν.map windowCountsOfMembershipCounts) ≤
        ((max 1 (Fintype.card I) : ℕ):ℝ≥0∞) *
        countWassersteinOne (scaledBandWindowCountVectorLaw μ s z
          (fun J : WindowMembershipPatterns I ↦ windowMembershipRegion B J.val)) ν := by
  rw [scaledBandWindowCountVectorLaw_eq_membership_map μ s z hB]
  exact countWassersteinOne_membership_le _ _

theorem tendsto_countWassersteinOne_scaled_membership {α : Type*} {l : Filter α}
    {W L : α → ℕ} (μ : ∀ n, Measure (BandMatrix (W n) (L n)))
    (s : α → ℝ) (z : α → ℂ) {B : I → Set ℂ} (hB : ∀ i, MeasurableSet (B i))
    {ν : α → Measure (WindowMembershipPatterns I → ℕ)}
    (h : Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (μ n) (s n) (z n)
        (fun J : WindowMembershipPatterns I ↦ windowMembershipRegion B J.val)) (ν n)) l (𝓝 0)) :
    Tendsto (fun n ↦ countWassersteinOne (scaledBandWindowCountVectorLaw (μ n) (s n) (z n) B)
      ((ν n).map windowCountsOfMembershipCounts)) l (𝓝 0) := by
  simp_rw [scaledBandWindowCountVectorLaw_eq_membership_map _ _ _ hB]
  exact tendsto_countWassersteinOne_membership h

end NHBandPoisson
