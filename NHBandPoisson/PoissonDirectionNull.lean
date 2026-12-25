module

public import NHBandPoisson.PoissonDirectionRegression
public import NHBandPoisson.ComplexKernelGaussian

/-! The affine chart for a shifted Gaussian null line is valid almost surely.
An invertible deleted minor determines the unique null vector with the pin
coordinate equal to one. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open scoped ComplexConjugate NNReal

variable {J : Type*} [Fintype J] [DecidableEq J] {p : J} {W : ℕ}


abbrev DirectionSquare (p : J) := Matrix (RowOffPin p) (RowOffPin p) ℂ

def directionOffset (T : DirectionArray p) := (directionMinor T)⁻¹ *ᵥ (-T.col p)

def directionNull (T : DirectionArray p) := directionPoint p (directionOffset T)

theorem measurable_directionOffset (p : J) : Measurable (directionOffset (p:=p)) := by
  have h : Measurable (fun T : DirectionArray p ↦ (directionMinor T)⁻¹) := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv]
    exact (continuous_directionMinor p).matrix_det.measurable.inv.smul
      (continuous_directionMinor p).matrix_adjugate.measurable
  have hc : Continuous (fun T : DirectionArray p ↦ T.col p) :=
    continuous_pi fun i ↦ continuous_apply_apply i p
  have hm : Continuous (fun t : DirectionSquare p × (RowOffPin p → ℂ) ↦ t.1 *ᵥ t.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact hm.measurable.comp (h.prodMk hc.measurable.neg)

theorem measurable_directionNull (p : J) : Measurable (directionNull (p:=p)) :=
  (continuous_directionPoint p).measurable.comp (measurable_directionOffset p)

theorem directionNull_eq (T : DirectionArray p) (ht : (directionMinor T).det ≠ 0) :
    T *ᵥ directionNull T = 0 := by
  rw [directionNull,direction_mul_point,directionOffset,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),Matrix.one_mulVec,add_neg_cancel]

theorem directionNull_unique (T : DirectionArray p) (ht : (directionMinor T).det ≠ 0)
    (v : J → ℂ) (hv : T *ᵥ v = 0) : v = v p • directionNull T := by
  let u := v - v p • directionNull T
  have hu : T *ᵥ u = 0 := by
    unfold u
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,hv,directionNull_eq T ht,
      smul_zero,sub_zero]
  have hp : u p = 0 := by simp [u,directionNull]
  have h : directionMinor T *ᵥ (fun j ↦ u j.val) = 0 := by
    funext i
    have hi := congrFun hu i
    simp only [Matrix.mulVec,dotProduct] at hi
    rw [direction_split_sum p,hp,mul_zero,zero_add] at hi
    exact hi
  have he := Matrix.mulVec_injective_of_det_ne_zero ht
    (h.trans (Matrix.mulVec_zero _).symm)
  apply sub_eq_zero.mp
  change u = 0
  funext j
  by_cases hj : j=p
  · exact hj.symm ▸ hp
  · exact congrFun he ⟨j,hj⟩

theorem ae_directionSquare_shift {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) :
    ∀ᵐ Y ∂circularGaussianRowArrayLaw I I (1/2), (Y+M).det ≠ 0 := by
  let : NullSingletonClass (circularGaussian (1/2)) :=
    nullSingletonClass_circularGaussian (by norm_num)
  let R : Matrix I I (MvPolynomial (I × I) ℂ) :=
    fun i j ↦ MvPolynomial.X (i,j) + MvPolynomial.C (M i j)
  have he (x : I × I → ℂ) : MvPolynomial.eval x R.det =
      (Matrix.of (fun i j ↦ x (i,j)) + M).det := by
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    change MvPolynomial.eval x (MvPolynomial.X (i,j) + MvPolynomial.C (M i j)) = x (i,j)+M i j
    rw [map_add,MvPolynomial.eval_X,MvPolynomial.eval_C]
  have hn : R.det ≠ 0 := by
    intro h
    have hh := he (fun t ↦ ((1 : Matrix I I ℂ) - M) t.1 t.2)
    change MvPolynomial.eval _ R.det = ((1-M)+M).det at hh
    rw [h,map_zero,sub_add_cancel,Matrix.det_one] at hh
    exact zero_ne_one hh
  let E := entryGroupsMeasurableEquiv (X := ℂ) (Equiv.sigmaEquivProd I I).symm
  have hE := measurePreserving_entryGroups (Equiv.sigmaEquivProd I I).symm (circularGaussian (1/2))
  have ha := (hE.symm E).quasiMeasurePreserving.ae (ae_eval_ne_zero_pi _ R.det hn)
  filter_upwards [ha] with Z hz
  change MvPolynomial.eval (E.symm Z) R.det ≠ 0 at hz
  rw [he] at hz
  exact hz

end NHBandPoisson

