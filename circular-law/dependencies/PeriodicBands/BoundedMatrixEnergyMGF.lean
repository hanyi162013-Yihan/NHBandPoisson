module

public import PeriodicBands.BoundedLinearForms
public import PeriodicBands.GaussianLinearAuxiliary
public import PeriodicBands.GaussianMatrixEnergy

/-! # Exponential matrix energy for independent centered bounded coordinates

The auxiliary Gaussian identity and two applications of the linear-form
bound prove an exponential estimate on the actual original product law.
Integrability of the joint auxiliary integral is established before Fubini.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def matrixBilinear {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (g x : ι → ℝ) : ℝ := g ⬝ᵥ (A *ᵥ x)

theorem matrixBilinear_transpose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (g x : ι → ℝ) :
    matrixBilinear A g x = (A.transpose *ᵥ g) ⬝ᵥ x := by
  rw [matrixBilinear, ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

theorem bounded_matrix_energy_exponential_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ M)
    (hMean : ∀ i, (∫ x, x ∂μ i) = 0) (A : Matrix ι ι ℝ)
    (hCap : (1 - A * A.transpose).PosSemidef) {a : ℝ} (ha0 : 0 ≤ a) (ha : M ^ 2 * a ≤ 1 / 4) :
    Integrable (fun x : ι → ℝ => Real.exp (a * ∑ i, (A *ᵥ x) i ^ 2)) (Measure.pi μ) ∧
      (∫ x : ι → ℝ, Real.exp (a * ∑ i, (A *ᵥ x) i ^ 2) ∂Measure.pi μ) ≤
        Real.exp (4 * M ^ 2 * a * ∑ i, ∑ j, A i j ^ 2) := by
  let ν := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let τ := Measure.pi μ
  let s := Real.sqrt (2 * a)
  let F : (ι → ℝ) × (ι → ℝ) → ℝ := fun z => Real.exp (s * matrixBilinear A z.1 z.2)
  let G : (ι → ℝ) → ℝ := fun g => Real.exp ((M ^ 2 * a) * ∑ i, (A.transpose *ᵥ g) i ^ 2)
  have hGaussian := gaussian_matrix_energy_exponential_bound A.transpose
    (by simpa only [Matrix.transpose_transpose] using hCap) (mul_nonneg (sq_nonneg M) ha0) ha
  have hGInt : Integrable G ν := hGaussian.1
  have hS : s ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hLinear (g : ι → ℝ) := bounded_centered_linear_form_mgf μ hM hBound hMean (A.transpose *ᵥ g) s
  have hFInt (g : ι → ℝ) : Integrable (fun x => F (g, x)) τ := by
    simpa only [F, matrixBilinear_transpose, dotProduct] using (hLinear g).1
  have hFBound (g : ι → ℝ) : (∫ x, F (g, x) ∂τ) ≤ G g := by
    have hCoeff : M ^ 2 * s ^ 2 / 2 = M ^ 2 * a := by rw [hS]; ring
    simpa only [F, G, matrixBilinear_transpose, dotProduct, hCoeff] using (hLinear g).2
  have hFMeas : StronglyMeasurable F := by
    apply Continuous.stronglyMeasurable
    dsimp only [F, matrixBilinear, dotProduct, Matrix.mulVec]
    fun_prop
  have hFNon (g x : ι → ℝ) : 0 ≤ F (g, x) := (Real.exp_pos _).le
  have hOutInt : Integrable (fun g : ι → ℝ => ∫ x, ‖F (g, x)‖ ∂τ) ν := by
    apply hGInt.mono' hFMeas.norm.integral_prod_right'.aestronglyMeasurable
    apply ae_of_all
    intro g
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hFNon g _)]
    rw [abs_of_nonneg (integral_nonneg (hFNon g))]
    exact hFBound g
  have hJoint : Integrable F (ν.prod τ) :=
    (integrable_prod_iff hFMeas.aestronglyMeasurable).mpr ⟨ae_of_all _ hFInt, hOutInt⟩
  have hAux (x : ι → ℝ) : Real.exp (a * ∑ i, (A *ᵥ x) i ^ 2) = ∫ g, F (g, x) ∂ν := by
    simpa only [F, ν, s, matrixBilinear, dotProduct, mul_comm] using
      gaussian_quadratic_auxiliary_identity (A *ᵥ x) ha0
  have hInt := hJoint.integral_prod_right
  have hOriginalInt : Integrable (fun x : ι → ℝ => Real.exp (a * ∑ i, (A *ᵥ x) i ^ 2)) τ := by
    simpa only [← hAux] using hInt
  refine ⟨hOriginalInt, ?_⟩
  calc
    _ = ∫ x, ∫ g, F (g, x) ∂ν ∂τ := by change (∫ x, Real.exp (a * ∑ i, (A *ᵥ x) i ^ 2) ∂τ) = _; simp only [hAux]
    _ = ∫ g, ∫ x, F (g, x) ∂τ ∂ν := (integral_integral_swap hJoint).symm
    _ ≤ ∫ g, G g ∂ν := integral_mono hJoint.integral_prod_left hGInt hFBound
    _ ≤ _ := by
      have h := hGaussian.2
      dsimp only [G, ν]
      convert h using 1
      congr 1
      rw [Finset.sum_comm]
      simp only [Matrix.transpose_apply]
      ring

end PeriodicBands
