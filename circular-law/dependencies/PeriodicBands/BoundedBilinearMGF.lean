module

public import PeriodicBands.BoundedMatrixEnergyMGF

/-! # Exponential bound for an independent bounded bilinear form

The two vectors have their actual, possibly different, coordinate product laws.
The Gram contraction assumption is deterministic; no concentration estimate is
postulated. Fubini is used only after establishing joint integrability.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem bounded_independent_bilinear_exponential_bound {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (μ ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {M : ℝ} (hM : 0 ≤ M)
    (hμBound : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ M) (hνBound : ∀ i, ∀ᵐ x ∂ν i, |x| ≤ M)
    (hμMean : ∀ i, (∫ x, x ∂μ i) = 0) (hνMean : ∀ i, (∫ x, x ∂ν i) = 0)
    (A : Matrix ι ι ℝ) (hCap : (1 - A * A.transpose).PosSemidef)
    (s : ℝ) (hs : M ^ 4 * s ^ 2 / 2 ≤ 1 / 4) :
    Integrable (fun z : (ι → ℝ) × (ι → ℝ) => Real.exp (s * matrixBilinear A z.1 z.2))
      ((Measure.pi μ).prod (Measure.pi ν)) ∧
    (∫ z : (ι → ℝ) × (ι → ℝ), Real.exp (s * matrixBilinear A z.1 z.2)
      ∂((Measure.pi μ).prod (Measure.pi ν))) ≤
      Real.exp (2 * M ^ 4 * s ^ 2 * ∑ i, ∑ j, A i j ^ 2) := by
  let F : (ι → ℝ) × (ι → ℝ) → ℝ := fun z => Real.exp (s * matrixBilinear A z.1 z.2)
  let G : (ι → ℝ) → ℝ := fun y => Real.exp ((M ^ 2 * s ^ 2 / 2) * ∑ i, (A *ᵥ y) i ^ 2)
  have hEnergy := bounded_matrix_energy_exponential_bound ν hM hνBound hνMean A hCap
    (a := M ^ 2 * s ^ 2 / 2) (by positivity) (by nlinarith [hs])
  have hGInt : Integrable G (Measure.pi ν) := hEnergy.1
  have hLinear (y : ι → ℝ) := bounded_centered_linear_form_mgf μ hM hμBound hμMean (A *ᵥ y) s
  have hFInt (y : ι → ℝ) : Integrable (fun x => F (x, y)) (Measure.pi μ) := by
    simpa only [F, matrixBilinear, dotProduct, mul_comm] using (hLinear y).1
  have hFBound (y : ι → ℝ) : (∫ x, F (x, y) ∂Measure.pi μ) ≤ G y := by
    simpa only [F, G, matrixBilinear, dotProduct, mul_comm] using (hLinear y).2
  have hFMeas : StronglyMeasurable F := by
    apply Continuous.stronglyMeasurable
    dsimp only [F, matrixBilinear, dotProduct, Matrix.mulVec]
    fun_prop
  have hFNon (x y : ι → ℝ) : 0 ≤ F (x, y) := (Real.exp_pos _).le
  have hOutInt : Integrable (fun y : ι → ℝ => ∫ x, ‖F (x, y)‖ ∂Measure.pi μ) (Measure.pi ν) := by
    apply hGInt.mono' hFMeas.norm.integral_prod_left'.aestronglyMeasurable
    apply ae_of_all
    intro y
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hFNon _ y)]
    rw [abs_of_nonneg (integral_nonneg (fun x => hFNon x y))]
    exact hFBound y
  have hJoint : Integrable F ((Measure.pi μ).prod (Measure.pi ν)) :=
    (integrable_prod_iff' hFMeas.aestronglyMeasurable).mpr ⟨ae_of_all _ hFInt, hOutInt⟩
  refine ⟨hJoint, ?_⟩
  calc
    _ = ∫ y, ∫ x, F (x, y) ∂Measure.pi μ ∂Measure.pi ν := integral_prod_symm F hJoint
    _ ≤ ∫ y, G y ∂Measure.pi ν := integral_mono hJoint.integral_prod_right hGInt hFBound
    _ ≤ _ := by
      convert hEnergy.2 using 1
      congr 1
      ring

end PeriodicBands
