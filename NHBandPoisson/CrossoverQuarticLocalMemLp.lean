module

public import NHBandPoisson.CrossoverFrameQuarticMultilinear
public import NHBandPoisson.CrossoverFrameCubicQuarticReduction

/-! Eighth moments of the adjacent increments make the actual
quartic sums square integrable. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k L : ℕ}
local notation "X" => HermitianMatrixCoordinates (k + 1)

theorem norm_crossoverFrameQuarticMultilinear_apply_le (q : ℝ) (z : X × X) :
    ‖crossoverFrameQuarticMultilinear k q (fun _ ↦ z)‖ ≤
      ‖crossoverFrameQuarticMultilinear k q‖ * ‖z‖ ^ 4 := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (crossoverFrameQuarticMultilinear k q).le_opNorm (fun _ ↦ z)

theorem continuous_crossoverCyclicFrameTaylorQuartic (q : ℝ) :
    Continuous (fun x : Fin L → X ↦ crossoverCyclicFrameTaylorCoefficient q 4 x) := by
  let F := crossoverFrameQuarticMultilinear k q
  have hF : Continuous (fun p : X × X ↦ F (fun _ ↦ p)) :=
    F.cont.comp (continuous_pi fun _ ↦ continuous_id)
  have h (x : Fin L → X) : crossoverCyclicFrameTaylorCoefficient q 4 x =
      ∑ i, F (fun _ ↦ (x i, x ((finRotate L).symm i))) := by
    unfold crossoverCyclicFrameTaylorCoefficient
    simp only [F, crossoverFrameQuarticMultilinear_eq_coefficient]
  simp_rw [h]
  exact continuous_finsetSum _ (fun i _ ↦ hF.comp
    ((continuous_apply i).prodMk (continuous_apply ((finRotate L).symm i))))

theorem memLp_crossoverCyclicFrameQuartic_of_pair_eighth
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (q : ℝ) (x : Ω → Fin L → X) (hx : Measurable x)
    (h8 : ∀ i : Fin L, Integrable (fun z ↦ ‖(x z i, x z ((finRotate L).symm i))‖ ^ 8) μ) :
    MemLp (fun z ↦ crossoverCyclicFrameTaylorCoefficient q 4 (x z)) 2 μ := by
  let F := crossoverFrameQuarticMultilinear k q
  let p (i : Fin L) (z : Ω) := (x z i, x z ((finRotate L).symm i))
  let f (i : Fin L) (z : Ω) := F (fun _ ↦ p i z)
  have h (i : Fin L) : MemLp (f i) 2 μ := by
    have hp : Measurable (p i) := ((measurable_pi_apply i).comp hx).prodMk
      ((measurable_pi_apply ((finRotate L).symm i)).comp hx)
    have hF : Continuous (fun v : X × X ↦ F (fun _ ↦ v)) :=
      F.cont.comp (continuous_pi fun _ ↦ continuous_id)
    have hf : Measurable (f i) := hF.measurable.comp hp
    refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr ?_
    have hDom : Integrable (fun z ↦ ‖F‖ ^ 2 * ‖p i z‖ ^ 8) μ := (h8 i).const_mul _
    refine hDom.mono' (hf.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_crossoverFrameQuarticMultilinear_apply_le q (p i z)) 2).trans_eq
      (by rw [mul_pow, ← pow_mul])
  have hSum : MemLp (fun z ↦ ∑ i, f i z) 2 μ := memLp_finsetSum (s := Finset.univ) fun i _ ↦ h i
  have he : (fun z ↦ crossoverCyclicFrameTaylorCoefficient q 4 (x z)) = (fun z ↦ ∑ i, f i z) := by
    funext z
    unfold crossoverCyclicFrameTaylorCoefficient
    simp only [f, p, F, crossoverFrameQuarticMultilinear_eq_coefficient]
  rwa [he]

end NHBandPoisson
