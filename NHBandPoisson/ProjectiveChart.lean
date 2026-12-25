module

public import NHBandPoisson.NonzeroCoordinates
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Function.Jacobian

/-! A diagonal change of variables for the projective Kac–Rice computation.
The eigenvalue occupies the pinned coordinate of the chart parameter. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

def pinnedVector (i : Site W ℓ) (x : BandVector W ℓ) : BandVector W ℓ :=
  fun j ↦ if j = i then 1 else x j

@[simp] theorem pinnedVector_at_pin (i : Site W ℓ) (x : BandVector W ℓ) :
    pinnedVector i x i = 1 := by simp [pinnedVector]

def pinnedDomain (i : Site W ℓ) : Set (BandVector W ℓ) :=
  {x | ∀ j, pinnedVector i x j ≠ 0}

private theorem continuous_pinnedVector_eval (i j : Site W ℓ) :
    Continuous (fun x : BandVector W ℓ ↦ pinnedVector i x j) := by
  by_cases h : j = i
  · simpa only [pinnedVector, ite_eq_left h] using
      (continuous_const : Continuous (fun _ : BandVector W ℓ ↦ (1 : ℂ)))
  · simpa only [pinnedVector, ite_eq_right h] using
      (continuous_apply j : Continuous (fun x : BandVector W ℓ ↦ x j))

theorem continuous_pinnedVector (i : Site W ℓ) : Continuous (pinnedVector i) :=
  continuous_pi (continuous_pinnedVector_eval i)

theorem measurableSet_pinnedDomain (i : Site W ℓ) : MeasurableSet (pinnedDomain i) := by
  have heq : pinnedDomain i = ⋂ j : Site W ℓ, {x | pinnedVector i x j ≠ 0} := by
    ext x
    simp [pinnedDomain]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    (measurableSet_eq_fun (continuous_pinnedVector_eval i j).measurable measurable_const).compl

/-- Solve the eigenvalue equations for the independent diagonal coordinates. -/
noncomputable def pinnedDiagonal (O : BandMatrix W ℓ) (i : Site W ℓ)
    (x : BandVector W ℓ) : BandVector W ℓ :=
  fun j ↦ x i - (O *ᵥ pinnedVector i x) j / pinnedVector i x j

noncomputable def pinnedMatrix (O : BandMatrix W ℓ) (i : Site W ℓ)
    (x : BandVector W ℓ) : BandMatrix W ℓ :=
  O + Matrix.diagonal (pinnedDiagonal O i x)

theorem measurable_pinnedDiagonal (O : BandMatrix W ℓ) (i : Site W ℓ) :
    Measurable (pinnedDiagonal O i) := by
  have hm : Continuous (fun x : BandVector W ℓ ↦ O *ᵥ pinnedVector i x) :=
    continuous_const.matrix_mulVec (continuous_pinnedVector i)
  refine Measurable.of_eval fun j ↦ ?_
  exact (measurable_pi_apply i).sub
    ((hm.measurable.eval (a := j)).div (continuous_pinnedVector_eval i j).measurable)

theorem measurable_pinnedMatrix (O : BandMatrix W ℓ) (i : Site W ℓ) :
    Measurable (pinnedMatrix O i) := by
  refine Measurable.of_eval_matrix _ fun j k ↦ ?_
  by_cases h : j = k
  · subst k
    simp only [pinnedMatrix, Matrix.add_apply, Matrix.diagonal_apply_eq]
    exact measurable_const.add ((measurable_pinnedDiagonal O i).eval (a := j))
  · simp only [pinnedMatrix, Matrix.add_apply, Matrix.diagonal_apply_ne _ h, add_zero]
    exact measurable_const

theorem differentiableAt_pinnedDiagonal (O : BandMatrix W ℓ) (i : Site W ℓ)
    {x : BandVector W ℓ} (hx : x ∈ pinnedDomain i) :
    DifferentiableAt ℝ (pinnedDiagonal O i) x := by
  have hcoord (j : Site W ℓ) :
      DifferentiableAt ℝ (fun y : BandVector W ℓ ↦ pinnedVector i y j) x := by
    by_cases h : j = i
    · simp only [pinnedVector, ite_eq_left h]
      exact differentiableAt_const _
    · simp only [pinnedVector, ite_eq_right h]
      fun_prop
  have hmul (j : Site W ℓ) :
      DifferentiableAt ℝ (fun y : BandVector W ℓ ↦ (O *ᵥ pinnedVector i y) j) x := by
    change DifferentiableAt ℝ (fun y : BandVector W ℓ ↦ ∑ k, O j k * pinnedVector i y k) x
    fun_prop (disch := exact hcoord _)
  apply differentiableAt_pi.2
  intro j
  change DifferentiableAt ℝ (fun y : BandVector W ℓ ↦
    y i - (O *ᵥ pinnedVector i y) j / pinnedVector i y j) x
  have hpin : DifferentiableAt ℝ (fun y : BandVector W ℓ ↦ y i) x := by fun_prop
  rw [show (fun y : BandVector W ℓ ↦ y i - (O *ᵥ pinnedVector i y) j / pinnedVector i y j) =
      ((fun y ↦ y i) - (fun y ↦ (O *ᵥ pinnedVector i y) j) * (fun y ↦ pinnedVector i y j)⁻¹) from by
    funext y
    exact congrArg (fun z : ℂ ↦ y i - z) (div_eq_mul_inv _ _)]
  exact hpin.sub ((hmul j).mul ((hcoord j).inv (show pinnedVector i x j ≠ 0 from hx j)))

theorem pinnedMatrix_rightEigenpair (O : BandMatrix W ℓ) (i : Site W ℓ)
    {x : BandVector W ℓ} (hx : x ∈ pinnedDomain i) :
    RightEigenpair (pinnedMatrix O i x) (x i) (pinnedVector i x) := by
  unfold RightEigenpair pinnedMatrix
  rw [Matrix.add_mulVec]
  funext j
  rw [Pi.add_apply, Matrix.mulVec_diagonal]
  change (O *ᵥ pinnedVector i x) j +
    (x i - (O *ᵥ pinnedVector i x) j / pinnedVector i x j) * pinnedVector i x j =
      x i * pinnedVector i x j
  rw [sub_mul, div_mul_cancel₀ _ (hx j)]
  ring

theorem pinnedDiagonal_eq_of_rightEigenpair (O : BandMatrix W ℓ) (i : Site W ℓ)
    {x d : BandVector W ℓ} (hx : x ∈ pinnedDomain i)
    (he : RightEigenpair (O + Matrix.diagonal d) (x i) (pinnedVector i x)) :
    pinnedDiagonal O i x = d := by
  funext j
  have h := congrFun he j
  rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal] at h
  change (O *ᵥ pinnedVector i x) j + d j * pinnedVector i x j =
    x i * pinnedVector i x j at h
  change x i - (O *ᵥ pinnedVector i x) j / pinnedVector i x j = d j
  field_simp [hx j]
  linear_combination -h

/-- Restrict the diagonal parameterization to the eigenpair with spectral index j. -/
def pinnedBranch (O : BandMatrix W ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) : Set (BandVector W ℓ) :=
  {x | x ∈ pinnedDomain i ∧ (pinnedMatrix O i x).charpoly.Separable ∧
    orderedEigenvalues (pinnedMatrix O i x) j = x i}

theorem measurableSet_pinnedBranch (O : BandMatrix W ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) : MeasurableSet (pinnedBranch O i j) :=
  (measurableSet_pinnedDomain i).inter
    ((measurableSet_charpoly_separable.preimage (measurable_pinnedMatrix O i)).inter
      (measurableSet_eq_fun ((measurable_orderedEigenvalues.eval (a := j)).comp
        (measurable_pinnedMatrix O i)) (measurable_pi_apply i)))

theorem pinnedDiagonal_injOn_branch (O : BandMatrix W ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) :
    Set.InjOn (pinnedDiagonal O i) (pinnedBranch O i j) := by
  intro x hx y hy heq
  have hA : pinnedMatrix O i x = pinnedMatrix O i y :=
    congrArg (fun d ↦ O + Matrix.diagonal d) heq
  have hz : x i = y i := hx.2.2.symm.trans (hA ▸ hy.2.2)
  have hv : pinnedVector i x ≠ 0 := by
    intro hzero
    have h := congrFun hzero i
    simp at h
  have hey : RightEigenpair (pinnedMatrix O i x) (x i) (pinnedVector i y) := by
    rw [hA, hz]
    exact pinnedMatrix_rightEigenpair O i hy.1
  obtain ⟨c, hc⟩ := rightEigenpair_eq_smul_of_separable hx.2.1 hv
    (pinnedMatrix_rightEigenpair O i hx.1) hey
  have hc' : c = 1 := by
    have h := congrFun hc i
    simpa only [Pi.smul_apply, smul_eq_mul, pinnedVector_at_pin, mul_one] using h
  rw [hc', one_smul] at hc
  funext k
  by_cases hk : k = i
  · subst k; exact hz
  · simpa only [pinnedVector, ite_eq_right hk] using congrFun hc k

/-- Area formula for a measurable spectral branch of the pinned chart. -/
theorem pinnedBranch_changeOfVariables (O : BandMatrix W ℓ) (i : Site W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) (μ : Measure (BandVector W ℓ)) [IsAddHaarMeasure μ]
    (g : BandVector W ℓ → ℝ≥0∞) :
    ∫⁻ d in pinnedDiagonal O i '' pinnedBranch O i j, g d ∂μ =
      ∫⁻ x in pinnedBranch O i j,
        ENNReal.ofReal |(fderiv ℝ (pinnedDiagonal O i) x).det| * g (pinnedDiagonal O i x) ∂μ :=
  lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (measurableSet_pinnedBranch O i j)
    (fun _ hx ↦ (differentiableAt_pinnedDiagonal O i hx.1).hasFDerivAt.hasFDerivWithinAt)
    (pinnedDiagonal_injOn_branch O i j) g

end NHBandPoisson
