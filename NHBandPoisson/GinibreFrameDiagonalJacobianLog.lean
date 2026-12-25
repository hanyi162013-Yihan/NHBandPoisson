module

public import NHBandPoisson.GinibreFrameDiagonalJacobian
public import NHBandPoisson.GinibreFrameJacobianPointwiseMoments

/-! The complete Jacobian has a linear first variation and a global quadratic logarithmic error. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "P" => FlagLowerEntry k
local notation "X" => (Fin n → HermitianMatrixCoordinates k)

def ginibreFrameJacobianFirstVariation (k n : ℕ) : (Fin n → HermitianMatrixCoordinates k) →ₗ[ℝ] ℝ :=
  (-2/(n+1:ℝ)) • ∑ p : FlagLowerEntry k, ∑ i : Fin (n+1),
    (ginibreFrameFreeDiagonalPrefixLinear p.2.val i-ginibreFrameFreeDiagonalPrefixLinear p.1 i)

theorem ginibreFrameJacobianFirstVariation_apply (x : X) :
    ginibreFrameJacobianFirstVariation k n x =
      -2*∑ p : P, ginibreFrameSiteMean (fun i ↦ ginibreFrameDiagonalDifference x i p) := by
  unfold ginibreFrameJacobianFirstVariation ginibreFrameSiteMean ginibreFrameDiagonalDifference
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.sub_apply,smul_eq_mul]
  have h (b : I) (i : J) : ginibreFrameFreeDiagonalPrefixLinear b i x =
      ginibreFrameFreeDiagonalPrefix x b i := rfl
  simp only [h,← Finset.sum_div]
  ring

theorem measurable_log_ginibreFrameDiagonalJacobian :
    Measurable (fun x : X ↦ Real.log (ginibreFrameDiagonalJacobian x)) := by
  apply Real.measurable_log.comp
  unfold ginibreFrameDiagonalJacobian
  apply Finset.measurable_fun_prod
  intro p _
  let d (i : J) := ((ginibreFrameFreeDiagonalPrefixLinear p.2.val i -
    ginibreFrameFreeDiagonalPrefixLinear p.1 i).toContinuousLinearMap)
  have hd (i : J) : Measurable (fun x : X ↦ ginibreFrameDiagonalDifference x i p) :=
    (d i).continuous.measurable
  have hE (i : J) : Measurable (fun x : X ↦ Real.exp (ginibreFrameDiagonalDifference x i p)) :=
    Real.continuous_exp.measurable.comp (hd i)
  unfold ginibreFrameSiteMean
  exact (((Finset.measurable_fun_sum _ (fun i _ ↦ hE i)).div_const _).pow_const 2).inv

theorem ginibreFrameDiagonalJacobian_log_bounds (x : X) {a : ℝ} (ha : 0≤a)
    (hBound : ∀ i p, |ginibreFrameDiagonalDifference x i p|≤a) :
    |Real.log (ginibreFrameDiagonalJacobian x)|≤2*(Fintype.card P:ℝ)*a ∧
      |Real.log (ginibreFrameDiagonalJacobian x)-ginibreFrameJacobianFirstVariation k n x|≤
        16*(Fintype.card P:ℝ)*a^2 := by
  let e := Fintype.equivFin P
  let u (i : J) (j : Fin (Fintype.card P)) := ginibreFrameDiagonalDifference x i (e.symm j)
  have hU (i : J) (j : Fin (Fintype.card P)) : |u i j|≤a := hBound i (e.symm j)
  have hJ : ginibreFrameDiagonalJacobian x=ginibreFrameRowJacobian u := by
    unfold ginibreFrameDiagonalJacobian ginibreFrameRowJacobian
    rw [Finset.prod_inv_distrib]
    congr 1
    exact (e.symm.prod_comp (fun p : P ↦
      (ginibreFrameSiteMean (fun i ↦ Real.exp (ginibreFrameDiagonalDifference x i p)))^2)).symm
  have hL : ginibreFrameJacobianFirstVariation k n x=ginibreFrameRowJacobianLinear u := by
    rw [ginibreFrameJacobianFirstVariation_apply]
    unfold ginibreFrameRowJacobianLinear
    congr 1
    exact (e.symm.sum_comp (fun p : P ↦ ginibreFrameSiteMean
      (fun i ↦ ginibreFrameDiagonalDifference x i p))).symm
  rw [hJ,hL]
  exact ⟨abs_log_ginibreFrameRowJacobian_le u hU,abs_log_ginibreFrameRowJacobian_sub_linear_le_global u ha hU⟩

theorem abs_ginibreFrameJacobianFirstVariation_le (x : X) {a : ℝ}
    (hBound : ∀ i p, |ginibreFrameDiagonalDifference x i p|≤a) :
    |ginibreFrameJacobianFirstVariation k n x|≤2*(Fintype.card P:ℝ)*a := by
  let e := Fintype.equivFin P
  let u (i : J) (j : Fin (Fintype.card P)) := ginibreFrameDiagonalDifference x i (e.symm j)
  have he : ginibreFrameJacobianFirstVariation k n x=ginibreFrameRowJacobianLinear u := by
    rw [ginibreFrameJacobianFirstVariation_apply]
    unfold ginibreFrameRowJacobianLinear
    congr 1
    exact (e.symm.sum_comp (fun p : P ↦ ginibreFrameSiteMean
      (fun i ↦ ginibreFrameDiagonalDifference x i p))).symm
  rw [he]
  exact abs_ginibreFrameRowJacobianLinear_le u (fun i j ↦ hBound i (e.symm j))

end NHBandPoisson
