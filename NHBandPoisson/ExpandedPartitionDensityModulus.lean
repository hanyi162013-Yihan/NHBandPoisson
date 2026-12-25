module

public import NHBandPoisson.RevisedRingProposition
public import NHBandPoisson.UnfoldedDiskGeometry

/-! Section 7.3, Step 3. The limiting densities are equicontinuous on
each compact bulk disk, uniformly over all positive widths. Together with
the two finite-volume limits this controls simultaneous translations of
the observation point on the ring and on every path. -/

@[expose] public noncomputable section

open Filter Metric Set
open scoped Topology

namespace NHBandPoisson

variable {δ ε : ℝ}

/-- No width-dependent restriction is needed on the translation. The tail
of the family converges uniformly to the constant 1/π. -/
theorem expandedBulkDensity_uniform_modulus (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) :
    ∃ θ > 0, ∀ W : ℕ, 1 ≤ W → ∀ w ∈ bulk δ, ∀ z ∈ bulk δ,
      dist w z < θ → |bulkMeanDensityLimit W w - bulkMeanDensityLimit W z| < ε := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp (expandedBulkDensity_tendstoUniformlyOn hδ hδ'))
      (ε/2) (half_pos hε))
  have hfinite (k : ℕ) : ∃ θ > 0, ∀ W : ℕ, 1 ≤ W → W < k →
      ∀ w ∈ bulk δ, ∀ z ∈ bulk δ, dist w z < θ →
        dist (bulkMeanDensityLimit W w) (bulkMeanDensityLimit W z) < ε := by
    induction k with
    | zero => exact ⟨1,zero_lt_one,fun _ _ h ↦ by omega⟩
    | succ k ih =>
      obtain ⟨θ,hθ,h⟩ := ih
      by_cases hk : 0<k
      · obtain ⟨r,hr,hs⟩ := Metric.uniformContinuousOn_iff.mp
          ((isCompact_bulk δ).uniformContinuousOn_of_continuous
            (continuousOn_bulkMeanDensityLimit hk hδ hδ')) ε hε
        refine ⟨min θ r,lt_min hθ hr,?_⟩
        intro W hW hw w h₁ z h₂ h₃
        rcases (Nat.le_of_lt_succ hw).eq_or_lt with rfl|hlt
        · exact hs _ h₁ _ h₂ (lt_min_iff.mp h₃).2
        · exact h _ hW hlt _ h₁ _ h₂ (lt_min_iff.mp h₃).1
      · exact ⟨1,zero_lt_one,fun _ _ _ ↦ by omega⟩
  obtain ⟨θ,hθ,h⟩ := hfinite K
  refine ⟨θ,hθ,?_⟩
  intro W hW w hw z hz hdist
  rw [← Real.dist_eq]
  rcases lt_or_ge W K with hlt|hle
  · exact h W hW hlt w hw z hz hdist
  · refine (dist_triangle_left _ _ Real.pi⁻¹).trans_lt ?_
    exact (add_lt_add (hK W hle w hw) (hK W hle z hz)).trans_eq (add_halves ε)

/-- Finite-volume control for a common neighborhood of the center.
All thresholds are independent of the width. -/
theorem expanded_partition_density_near (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∃ θ > 0,
      ∀ W L n : ℕ, 1 ≤ W → M ≤ L → W ≤ L → M*W ≤ n →
      ∀ z ∈ bulk δ, ∀ w : ℂ, dist w z < θ →
        |(finiteRingDensity W L w).toReal - bulkMeanDensityLimit W z| < ε ∧
        |(finiteOpenDensity W n w).toReal - bulkMeanDensityLimit W z| < ε := by
  have hd := half_pos hδ
  have hd' : δ/2<1 := by linarith
  obtain ⟨θ,hθ,h⟩ := expandedBulkDensity_uniform_modulus hd hd' (half_pos hε)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (expandedRing_uniform_approximation hd hd' (half_pos hε))
  obtain ⟨M,hM,hp,hO⟩ := ((eventually_ge_atTop K).and ((eventually_gt_atTop 0).and
    (expandedOpen_uniform_approximation hd hd' (half_pos hε)))).exists
  refine ⟨M,hp,min θ (δ/8),lt_min hθ (by positivity),?_⟩
  intro W L n hW hL hw hn z hz w hdist
  have hw' : w ∈ bulk (δ/2) := by
    have hs := unfolded_closedBall_subset_bulk (s:=1) (u:=0) (r:=δ/8)
      hδ hδ'.le zero_lt_one hz (by simp)
    simp only [Complex.ofReal_one,add_zero,div_one] at hs
    exact hs (mem_closedBall.mpr (lt_min_iff.mp hdist).2.le)
  have hz' : z ∈ bulk (δ/2) := by
    change ‖z‖^2 ≤ 1 - δ/2
    linarith [show ‖z‖^2 ≤ 1-δ from hz]
  have hdw := h W hW w hw' z hz' (lt_min_iff.mp hdist).1
  have bridge (d : ℝ) (hd : |d-bulkMeanDensityLimit W w| < ε/2) :
      |d-bulkMeanDensityLimit W z| < ε :=
    (abs_sub_le _ _ _).trans_lt ((add_lt_add hd hdw).trans_eq (add_halves ε))
  exact ⟨bridge _ (hK L (hM.trans hL) W hW hw w hw'),bridge _ (hO W n hW hn w hw')⟩

end NHBandPoisson
