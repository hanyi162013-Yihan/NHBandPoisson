module

public import NHBandPoisson.GinibreOrbitalInterlacingDifferential
public import NHBandPoisson.GinibreOrbitalVandermondeProducts
public import Mathlib.LinearAlgebra.Determinant

/-! The interlacing residue map has the ratio of the two Vandermondes as its absolute Jacobian. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {n : ℕ}
local notation "V" => (Fin n → ℝ)
local notation "I" => Fin (n+1)

theorem GinibreStrictInterlace.node_ne {a : I → ℝ} {b : V}
    (hb : GinibreStrictInterlace a b) (ha : Monotone a) (i : I) (j : Fin n) :
    a i ≠ b j := by
  rcases le_or_gt i j.castSucc with h|h
  · exact ne_of_lt ((ha h).trans_lt (hb j).1)
  · exact ne_of_gt ((hb j).2.trans_le (ha (Fin.castSucc_lt_iff_succ_le.mp h)))

theorem abs_det_fderiv_ginibreInterlaceChart (a : I → ℝ) (b : V)
    (ha : StrictMono a) (hb : GinibreStrictInterlace a b) :
    |(fderiv ℝ (ginibreInterlaceChart a) b).det| =
      (Matrix.vandermonde b).det/(Matrix.vandermonde a).det := by
  classical
  let x (i : Fin n) := a i.castSucc
  let P (i : Fin n) := ginibreInterlaceChart a b i
  let C := ginibreCauchyMatrix x b
  let A := ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i.castSucc, |a i.castSucc-a j|
  let B := ∏ i : Fin n, ∏ j : Fin n, |x i-b j|
  have hxM : StrictMono x := fun _ _ h ↦ ha (Fin.castSucc_lt_castSucc_iff.mpr h)
  have hbM := hb.strictMono ha.monotone
  have hx := ginibreVandermonde_det_pos x hxM
  have hy := ginibreVandermonde_det_pos b hbM
  have haV := ginibreVandermonde_det_pos a ha
  have hJ : LinearMap.toMatrix' (ginibreInterlaceChartDifferential a b).toLinearMap =
      Matrix.diagonal (fun i ↦ -P i)*C := by
    ext i j
    rw [toMatrix_ginibreInterlaceChartDifferential_apply _ _ _ _ (hb.node_ne ha.monotone _ _),
      Matrix.diagonal_mul]
    rfl
  have hA : A = (Matrix.vandermonde a).det*(Matrix.vandermonde x).det :=
    ginibreProd_abs_erase_castSucc a ha
  have hC : |C.det| * B = (Matrix.vandermonde x).det*(Matrix.vandermonde b).det := by
    have h := congrArg abs (det_ginibreCauchyMatrix_mul_products x b
      (fun i j ↦ hb.node_ne ha.monotone i.castSucc j))
    simp only [abs_mul,Finset.abs_prod] at h
    rw [abs_of_pos hx,abs_of_pos hy,ginibreProd_abs_erase_eq_vandermonde_sq b hbM] at h
    apply mul_right_cancel₀ hy.ne'
    rw [h,pow_two,mul_assoc]
  have hP : (∏ i, |P i|)*A=B := by
    unfold A B
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change |ginibreInterlaceWeight a b i.castSucc| *
      (∏ j ∈ Finset.univ.erase i.castSucc, |a i.castSucc-a j|) =
        ∏ j, |a i.castSucc-b j|
    simp only [ginibreInterlaceWeight,abs_div,← Finset.abs_prod]
    apply div_mul_cancel₀
    rw [abs_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (fun h ↦ (Finset.mem_erase.mp hj).1 (ha.injective h.symm))
  rw [(hasFDerivAt_ginibreInterlaceChart a b).fderiv]
  change |(ginibreInterlaceChartDifferential a b).toLinearMap.det| = _
  rw [← LinearMap.det_toMatrix',hJ,Matrix.det_mul,Matrix.det_diagonal,abs_mul,Finset.abs_prod]
  simp only [abs_neg]
  apply (eq_div_iff haV.ne').mpr
  apply mul_right_cancel₀ hx.ne'
  calc
    _ = (∏ i, |P i|)*A*|C.det| := by rw [hA]; ring
    _ = |C.det| * B := by rw [hP,mul_comm]
    _ = _ := hC.trans (mul_comm _ _)

end NHBandPoisson
