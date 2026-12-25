module

public import NHBandPoisson.PoissonDirectionCofactor
public import NHBandPoisson.GaussianRowGramNonsingular

/-! Gaussian regression for the shifted null equation in the pin chart.
The projected array is a rank-one correction of the original array. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open scoped ComplexConjugate NNReal

variable {J : Type*} [Fintype J] [DecidableEq J] {p : J} {W : ℕ}


def directionConstraint (M : DirectionArray p) (x : RowOffPin p → ℂ) :=
  -(M *ᵥ directionPoint p x)

def directionRegress (M : DirectionArray p) (x : RowOffPin p → ℂ) (Z : DirectionArray p) :
    DirectionArray p :=
  fun i ↦ gaussianRowAtAction (directionPoint p x) (directionConstraint M x i) (Z i)

theorem directionMinor_regress (M : DirectionArray p) (x : RowOffPin p → ℂ) (Z : DirectionArray p) :
    directionMinor (directionRegress M x Z + M) = directionTangent (Z+M) x := by
  ext i j
  have h (T : DirectionArray p) : (T *ᵥ directionPoint p x) i =
      gaussianRowAction (directionPoint p x) (T i) := dotProduct_comm _ _
  simp only [directionTangent,Matrix.add_mulVec,directionMinor,Matrix.submatrix_apply,id_eq,
    Matrix.add_apply,directionRegress,gaussianRowAtAction,gaussianRowResidual,
    gaussianRowLift,directionConstraint,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,
    Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,h,directionPoint_free,
    Complex.star_def,directionTotal]
  ring

omit [Fintype J] [DecidableEq J] in
theorem continuous_directionMinor (p : J) :
    Continuous (directionMinor (p := p)) := by
  exact continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply_apply i j.val

theorem continuous_directionCofactor (p : J) :
    Continuous (directionCofactor (p:=p)) := by
  have hm := continuous_directionMinor p
  have hv : Continuous (fun T : DirectionArray p ↦ T.col p) :=
    continuous_pi fun i ↦ continuous_apply_apply i p
  have ha := hm.matrix_adjugate.matrix_mulVec hv
  exact (continuous_insertPinnedRow p).comp
    ((continuous_pi fun j ↦ ((continuous_apply j).comp ha).star.neg).prodMk hm.matrix_det.star)

theorem directionTotal_pos_point (x : RowOffPin p → ℂ) :
    0 < directionTotal (directionPoint p x) := by
  rw [directionTotal_point]
  unfold directionTotal
  positivity

omit [DecidableEq J] in
theorem directionVariance (a : J → ℂ) :
    (gaussianRowActionVariance (1/2) a : ℝ) = directionTotal a / 2 := by
  unfold gaussianRowActionVariance directionTotal
  simp only [NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_pow,coe_nnnorm,NNReal.coe_div,
    NNReal.coe_one,NNReal.coe_ofNat,← Finset.mul_sum]
  ring

def DirectionSpectrum (W : ℕ) (M : DirectionArray p) (b : J → ℝ) : Prop :=
  ∀ v : J → ℂ, directionTotal (M *ᵥ v) = W * ∑ j,b j * ‖v j‖^2

theorem DirectionSpectrum.density {M : DirectionArray p} {b : J → ℝ}
    (hs : DirectionSpectrum W M b) (x : RowOffPin p → ℂ) :
    (∏ i, circularGaussianDensity (gaussianRowActionVariance (1/2) (directionPoint p x))
      (directionConstraint M x i)) =
      ENNReal.ofReal ((Real.pi⁻¹ * directionChartMass x)^Fintype.card (RowOffPin p) *
        directionTilt W b (directionPoint p x)) := by
  let a := directionPoint p x
  have hv : 0 < gaussianRowActionVariance (1/2) a :=
    gaussianRowActionVariance_pos (by norm_num) ⟨p,by simp [a]⟩
  change (∏ i, circularGaussianDensity (gaussianRowActionVariance (1/2) a)
    (-(M *ᵥ a) i)) = _
  simp_rw [circularGaussianDensity_eq_ofReal hv,circularGaussianDensityReal,norm_neg,
    directionVariance]
  have hd : 0 < directionTotal a := directionTotal_pos_point x
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,← Real.exp_sum,← Finset.sum_div,Finset.sum_neg_distrib]
  have he : (∑ i, ‖(M *ᵥ a) i‖^2) = _ := hs a
  have hm : directionChartMass x = (directionTotal a)⁻¹ := by
    rw [show directionTotal a = _ from directionTotal_point x]
    rfl
  rw [he,hm,show 2 * Real.pi * (directionTotal a / 2) = Real.pi * directionTotal a by ring,
    mul_inv,show 2 * (directionTotal a / 2) = directionTotal a by ring]
  unfold directionTilt directionAverage
  simp only [neg_mul, mul_div_assoc,neg_div,a]

end NHBandPoisson

