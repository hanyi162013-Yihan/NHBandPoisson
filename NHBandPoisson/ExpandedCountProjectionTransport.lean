module

public import NHBandPoisson.PoissonCountWasserstein

/-! Transport of vectors of counts under a finite matrix of multiplicities.
A unit discrepancy in a single input coordinate costs at most the sum of
the corresponding column after projection. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J]

def countIncidenceProjection (A : I → J → ℕ) (x : J → ℕ) (i : I) : ℕ :=
  ∑ j, A i j * x j

theorem countIncidenceProjection_cost_le (A : I → J → ℕ) {k : ℕ}
    (hA : ∀ j, ∑ i, A i j ≤ k) (x y : J → ℕ) :
    crossoverCountVectorCost (countIncidenceProjection A x) (countIncidenceProjection A y)
      ≤ (k:ℝ) * crossoverCountVectorCost x y := by
  unfold crossoverCountVectorCost countIncidenceProjection
  simp only [Nat.cast_sum, Nat.cast_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ i, ∑ j, |(A i j:ℝ) * ((x j:ℝ) - y j)| :=
      Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, (∑ i, (A i j:ℝ)) * |(x j:ℝ) - y j| := by
      rw [Finset.sum_comm]
      simp only [abs_mul, Nat.abs_cast, Finset.sum_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact_mod_cast hA j

/-- Push each coupling forward under the same map on both factors.
The positive bound also covers input laws with no coupling, for which
the infimum of costs is infinite. -/
theorem countWassersteinOne_map_le (μ ν : Measure (J → ℕ)) (T : (J → ℕ) → I → ℕ)
    {k : ℕ} (hk : 0 < k)
    (hT : ∀ x y, crossoverCountVectorCost (T x) (T y) ≤ (k:ℝ) * crossoverCountVectorCost x y) :
    countWassersteinOne (μ.map T) (ν.map T) ≤ (k:ℝ≥0∞) * countWassersteinOne μ ν := by
  have hk₀ : (k:ℝ≥0∞) ≠ 0 := by positivity
  have hk' : (k:ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hk₀) (Or.inl hk')]
  apply le_sInf
  rintro _ ⟨Γ,h₁,h₂,rfl⟩
  rw [ENNReal.div_le_iff_le_mul (Or.inl hk₀) (Or.inl hk'), mul_comm]
  let F (p : (J → ℕ) × (J → ℕ)) := (T p.1,T p.2)
  have hF : Measurable F := Measurable.of_discrete
  have hm : Measurable T := Measurable.of_discrete
  refine (countWassersteinOne_le (Γ.map F) ?_ ?_).trans ?_
  · rw [Measure.map_map measurable_fst hF, ← h₁, Measure.map_map hm measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd hF, ← h₂, Measure.map_map hm measurable_snd]
    rfl
  rw [lintegral_map measurable_crossoverCountTransportCost hF,
    ← lintegral_const_mul _ measurable_crossoverCountTransportCost]
  refine lintegral_mono fun p ↦ ?_
  have h := ENNReal.ofReal_le_ofReal (hT p.1 p.2)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast] at h
  exact h

theorem countWassersteinOne_projection_le (μ ν : Measure (J → ℕ)) (A : I → J → ℕ)
    {k : ℕ} (hk : 0 < k) (hA : ∀ j, ∑ i, A i j ≤ k) :
    countWassersteinOne (μ.map (countIncidenceProjection A)) (ν.map (countIncidenceProjection A))
      ≤ (k:ℝ≥0∞) * countWassersteinOne μ ν :=
  countWassersteinOne_map_le μ ν _ hk (countIncidenceProjection_cost_le A hA)

theorem tendsto_countWassersteinOne_projection {α : Type*} {l : Filter α}
    {μ ν : α → Measure (J → ℕ)} (A : I → J → ℕ)
    (h : Tendsto (fun n ↦ countWassersteinOne (μ n) (ν n)) l (𝓝 0)) :
    Tendsto (fun n ↦ countWassersteinOne ((μ n).map (countIncidenceProjection A))
      ((ν n).map (countIncidenceProjection A))) l (𝓝 0) := by
  let k := max 1 (Finset.univ.sup fun j ↦ ∑ i, A i j)
  have hk : 0<k := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hA (j : J) : ∑ i, A i j ≤ k :=
    (Finset.le_sup (f:=fun j ↦ ∑ i, A i j) (Finset.mem_univ j)).trans (le_max_right _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le)
    (fun n ↦ countWassersteinOne_projection_le (μ n) (ν n) A hk hA)
  simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.natCast_ne_top k))

end NHBandPoisson
