module

public import PoissonFullRange
public import NHBandPoisson.PoissonDirectionRectangles

/-! Rectangle counts in Theorems 1.3 and 1.8(c). The limiting Poisson
parameters are the areas for density unfolding and the areas divided
by π for the square-root normalization and the crossover endpoint.
Only the open interiors have to be disjoint, so tiled rectangles may
share edges. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

variable {I : Type} {a b c d : I → ℝ} {B : I → Set ℂ}

private theorem poisson_rectangle_geometry (hab : ∀ i, a i ≤ b i) (hcd : ∀ i, c i ≤ d i)
    (hs : ∀ i, planarRectangle (a i) (b i) (c i) (d i) ⊆ B i)
    (ht : ∀ i, B i ⊆ planarClosedRectangle (a i) (b i) (c i) (d i))
    (hDis : Pairwise (Disjoint on fun i ↦ planarRectangle (a i) (b i) (c i) (d i))) :
    (∀ i, Bornology.IsBounded (B i)) ∧ (∀ i, volume (frontier (B i)) = 0) ∧
    (∀ i j, i ≠ j → volume (B i ∩ B j) = 0) ∧
    (∀ i, (volume (B i)).toNNReal = ((b i-a i)*(d i-c i)).toNNReal) ∧
    (∀ i, (Real.pi⁻¹).toNNReal*(volume (B i)).toNNReal =
      ((b i-a i)*(d i-c i)/Real.pi).toNNReal) := by
  have ha (i : I) : (volume (B i)).toNNReal = ((b i-a i)*(d i-c i)).toNNReal := by
    have he : volume (B i) = ENNReal.ofReal ((b i-a i)*(d i-c i)) :=
      ((measure_mono (ht i)).trans_eq (volume_planarClosedRectangle (hab i) (hcd i))).antisymm
        ((volume_planarRectangle (hab i) (hcd i)).symm.trans_le (measure_mono (hs i)))
    rw [he]
    rfl
  refine ⟨fun i ↦ (isBounded_planarClosedRectangle _ _ _ _).subset (ht i),
    fun i ↦ volume_frontier_of_planarRectangle (hab i) (hcd i) (hs i) (ht i),
    fun _ _ hij ↦ pairwise_null_overlap_of_disjoint_rectangles hab hcd hs ht hDis hij,
    ha,fun i ↦ ?_⟩
  rw [ha i,div_eq_inv_mul,Real.toNNReal_mul (inv_nonneg.mpr Real.pi_pos.le)]

variable [Fintype I]

/-- Theorem 1.3 for any measurable assignment of rectangle edges.
The unfolded conclusion allows bounded and oscillatory widths. -/
theorem poisson_rectangle_count_wasserstein
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) {W L : ℕ → ℕ}
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {z : ℕ → ℂ} (hz : ∀ n, z n ∈ bulk δ)
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ i, c i ≤ d i) (hB : ∀ i, MeasurableSet (B i))
    (hs : ∀ i, planarRectangle (a i) (b i) (c i) (d i) ⊆ B i)
    (ht : ∀ i, B i ⊆ planarClosedRectangle (a i) (b i) (c i) (d i))
    (hDis : Pairwise (Disjoint on fun i ↦ planarRectangle (a i) (b i) (c i) (d i))) :
    Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (poissonCutScale W L z n) (z n) B)
      (Measure.pi (fun i ↦ poissonMeasure ((b i-a i)*(d i-c i)).toNNReal))) atTop (𝓝 0) ∧
    (Tendsto W atTop atTop → Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n) B)
      (Measure.pi (fun i ↦ poissonMeasure ((b i-a i)*(d i-c i)/Real.pi).toNNReal)))
        atTop (𝓝 0)) := by
  obtain ⟨hb,hNull,hOverlap,hArea,hRate⟩ := poisson_rectangle_geometry hab hcd hs ht hDis
  have hh := poisson_count_wasserstein hδ hδ' hW hL h hz hB hb hNull hOverlap
  simp_rw [hRate,hArea] at hh
  exact hh

/-- Theorem 1.3 for the intervals [a,b) × [c,d), with a
rectangle at each coordinate of the count vector. -/
theorem poisson_halfOpenRectangle_count_wasserstein
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) {W L : ℕ → ℕ}
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {z : ℕ → ℂ} (hz : ∀ n, z n ∈ bulk δ)
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ i, c i ≤ d i)
    (hDis : Pairwise (Disjoint on fun i ↦ planarRectangle (a i) (b i) (c i) (d i))) :
    let B := fun i ↦ planarHalfOpenRectangle (a i) (b i) (c i) (d i)
    Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (poissonCutScale W L z n) (z n) B)
      (Measure.pi (fun i ↦ poissonMeasure ((b i-a i)*(d i-c i)).toNNReal))) atTop (𝓝 0) ∧
    (Tendsto W atTop atTop → Tendsto (fun n ↦ countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n))
        (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n) B)
      (Measure.pi (fun i ↦ poissonMeasure ((b i-a i)*(d i-c i)/Real.pi).toNNReal)))
        atTop (𝓝 0)) := by
  intro B
  exact poisson_rectangle_count_wasserstein hδ hδ' hW hL h hz hab hcd (B:=B)
    (fun _ ↦ measurableSet_planarHalfOpenRectangle _ _ _ _)
    (fun _ ↦ planarRectangle_subset_halfOpen _ _ _ _)
    (fun _ ↦ planarHalfOpenRectangle_subset_closed _ _ _ _) hDis

/-- The infinite-time limit in Theorem 1.8(c) for any measurable
assignment of the rectangle edges. -/
theorem crossover_rectangle_count_wasserstein (τ : ℕ → ℝ)
    (hτ : ∀ n, 0 < τ n) (hTime : Tendsto τ atTop atTop)
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ i, c i ≤ d i) (hB : ∀ i, MeasurableSet (B i))
    (hs : ∀ i, planarRectangle (a i) (b i) (c i) (d i) ⊆ B i)
    (ht : ∀ i, B i ⊆ planarClosedRectangle (a i) (b i) (c i) (d i))
    (hDis : Pairwise (Disjoint on fun i ↦ planarRectangle (a i) (b i) (c i) (d i))) :
    Tendsto (fun n ↦ countWassersteinOne
      (crossoverCountReadoutLaw (crossoverCenterPointProcessLaw (hτ n)) B hB : Measure (I → ℕ))
      (Measure.pi (fun i ↦ poissonMeasure ((b i-a i)*(d i-c i)/Real.pi).toNNReal)))
        atTop (𝓝 0) := by
  obtain ⟨hb,hNull,hOverlap,_,hRate⟩ := poisson_rectangle_geometry hab hcd hs ht hDis
  have hh := (expanded_theorem1_8c τ hτ hTime).2 B hB hb hNull hOverlap
  simp_rw [hRate] at hh
  exact hh

/-- Half-open rectangle counts at the Poisson endpoint of the crossover. -/
theorem crossover_halfOpenRectangle_count_wasserstein (τ : ℕ → ℝ)
    (hτ : ∀ n, 0 < τ n) (hTime : Tendsto τ atTop atTop)
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ i, c i ≤ d i)
    (hDis : Pairwise (Disjoint on fun i ↦ planarRectangle (a i) (b i) (c i) (d i))) :
    let B := fun i ↦ planarHalfOpenRectangle (a i) (b i) (c i) (d i)
    let hB : ∀ i, MeasurableSet (B i) := fun _ ↦ measurableSet_planarHalfOpenRectangle _ _ _ _
    Tendsto (fun n ↦ countWassersteinOne
      (crossoverCountReadoutLaw (crossoverCenterPointProcessLaw (hτ n)) B hB : Measure (I → ℕ))
      (Measure.pi (fun i ↦ poissonMeasure ((b i-a i)*(d i-c i)/Real.pi).toNNReal)))
        atTop (𝓝 0) := by
  intro B hB
  exact crossover_rectangle_count_wasserstein τ hτ hTime hab hcd (B:=B) hB
    (fun _ ↦ planarRectangle_subset_halfOpen _ _ _ _)
    (fun _ ↦ planarHalfOpenRectangle_subset_closed _ _ _ _) hDis

end NHBandPoisson
