import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import ExpandedPartitionSite
import NHBandPoisson.PoissonDirectionRectangles
/-!
Run with `lake env lean CheckTheorem13.lean` after building CircularLawProof.
The statement below spells out the three parts of Theorem 1.3 together.
The site counts may run through an arbitrary admissible sequence. The
rectangle convention is [a,b) × [c,d), with disjoint interiors. Zero-area
rectangles are allowed. Both count bounds are uniform over bulk centers.
-/

open Filter MeasureTheory ProbabilityTheory Set Asymptotics Function
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

private theorem rectangle_transport_of_sup {δ p : ℝ}
    {I : Type} [Fintype I] {B : I → Set ℂ} {t : I → ℝ≥0}
    {N W : ℕ → ℕ} {r : ℕ → ℂ → ℝ}
    (ht : ∀ j, p.toNNReal * (volume (B j)).toNNReal = t j)
    (h : Tendsto (fun n ↦ poissonSiteCountError δ (N n) (W n) B (r n) p) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⨆ z : bulk δ, countWassersteinOne
      (scaledBandWindowCountVectorLaw (matrixLaw (W n) (N n / W n)) (r n z) z B)
      (Measure.pi (fun j ↦ poissonMeasure (t j)))) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.mp h ε hε] with n hn
  refine le_trans ?_ hn
  unfold poissonSiteCountError
  apply iSup_mono
  intro z
  dsimp only
  simp_rw [ht]
  exact le_max_left _ _

set_option maxHeartbeats 1500000 in
/-- Theorem 1.3 in site coordinates, using the direct proof from §7.3.
Only the conclusions with intensity 1/π require a growing bandwidth. -/
theorem paper_theorem_1_3
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) {N W : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hW : ∀ᶠ n in atTop, 1 ≤ W n ∧ W n ∣ N n)
    (h : (fun n ↦ (W n : ℝ)) =o[atTop] (fun n ↦ Real.sqrt (N n : ℝ))) :
    (∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      Tendsto (fun n ↦ ⨆ z : bulk δ,
        |(∫ X, Real.exp (-(∑ j, f ((Real.sqrt ((N n:ℝ)*bulkMeanDensityLimit (W n) z) : ℂ)
           * (orderedEigenvalues X j - (z:ℂ))))) ∂matrixLaw (W n) (N n / W n)) -
         Real.exp (-(∫ x : ℂ, (1 - Real.exp (-f x))))|) atTop (𝓝 0)) ∧
    (∀ z : ℕ → ℂ, (∀ᶠ n in atTop, z n ∈ bulk δ) →
      Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W n) (N n / W n))
        (Real.sqrt ((N n:ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n))
        atTop (𝓝 unitPlanarPoissonLaw) ∧
      (Tendsto W atTop atTop → Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw
        (matrixLaw (W n) (N n / W n)) (Real.sqrt (N n:ℝ)) (z n))
        atTop (𝓝 piInversePlanarPoissonLaw))) ∧
    (∀ {I : Type} [Fintype I] (a b c d : I → ℝ), (∀ j, a j ≤ b j) → (∀ j, c j ≤ d j) →
      Pairwise (Disjoint on fun j ↦ planarRectangle (a j) (b j) (c j) (d j)) →
      let B := fun j ↦ planarHalfOpenRectangle (a j) (b j) (c j) (d j)
      Tendsto (fun n ↦ ⨆ z : bulk δ, countWassersteinOne
        (scaledBandWindowCountVectorLaw (matrixLaw (W n) (N n / W n))
          (Real.sqrt ((N n:ℝ)*bulkMeanDensityLimit (W n) z)) z B)
        (Measure.pi (fun j ↦ poissonMeasure ((b j-a j)*(d j-c j)).toNNReal)))
          atTop (𝓝 0) ∧
      (Tendsto W atTop atTop → Tendsto (fun n ↦ ⨆ z : bulk δ, countWassersteinOne
        (scaledBandWindowCountVectorLaw (matrixLaw (W n) (N n / W n)) (Real.sqrt (N n:ℝ)) z B)
        (Measure.pi (fun j ↦ poissonMeasure ((b j-a j)*(d j-c j)/Real.pi).toNNReal)))
          atTop (𝓝 0))) := by
  have T := expanded_partition_poisson_theorem.{0}
  refine ⟨T.laplace hδ hδ' hN hW h, T.processes hδ hδ' hN hW h, ?_⟩
  intro I _ a b c d hab hcd hDis B
  have hov : ∀ j k, j ≠ k → volume (B j ∩ B k) = 0 :=
    fun _ _ hne ↦ pairwise_null_overlap_of_disjoint_rectangles (B := B) hab hcd
      (fun _ ↦ planarRectangle_subset_halfOpen _ _ _ _)
      (fun _ ↦ planarHalfOpenRectangle_subset_closed _ _ _ _) hDis hne
  obtain ⟨hu,hp⟩ := T.counts hδ hδ' hN hW h B
    (fun _ ↦ measurableSet_planarHalfOpenRectangle _ _ _ _)
    (fun _ ↦ isBounded_planarHalfOpenRectangle _ _ _ _)
    (fun j ↦ volume_frontier_planarHalfOpenRectangle (hab j) (hcd j)) hov
  have area (j : I) : (volume (B j)).toNNReal = ((b j-a j)*(d j-c j)).toNNReal := by
    rw [show volume (B j) = _ from volume_planarHalfOpenRectangle (hab j) (hcd j)]
    rfl
  constructor
  · refine rectangle_transport_of_sup (N := N) (W := W) (δ := δ) (B := B) (p := 1)
      (r := fun n z ↦ Real.sqrt ((N n:ℝ)*bulkMeanDensityLimit (W n) z))
      (t := fun j ↦ ((b j-a j)*(d j-c j)).toNNReal) (fun j ↦ ?_) hu
    rw [Real.toNNReal_one,one_mul,area]
  · intro hg
    refine rectangle_transport_of_sup (N := N) (W := W) (δ := δ) (B := B) (p := Real.pi⁻¹)
      (r := fun n _ ↦ Real.sqrt (N n:ℝ))
      (t := fun j ↦ ((b j-a j)*(d j-c j)/Real.pi).toNNReal) (fun j ↦ ?_) (hp hg)
    rw [area, div_eq_inv_mul, Real.toNNReal_mul (inv_nonneg.mpr Real.pi_pos.le)]

end NHBandPoisson

#check NHBandPoisson.paper_theorem_1_3

open Lean in
run_cmd do
  let name := ``NHBandPoisson.paper_theorem_1_3
  let some (.thmInfo t) := (← getEnv).checked.get.find? name
    | throwError "Missing theorem {name}"
  unless t.value.getUsedConstantsAsSet.contains ``NHBandPoisson.expanded_partition_poisson_theorem do
    throwError "The statement must use the single-partition proof"
  let axs ← collectAxioms name
  for a in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo m!"Axioms of paper_theorem_1_3 are {axs.toList}."
