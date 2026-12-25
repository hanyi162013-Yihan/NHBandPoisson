module

public import NHBandPoisson.HermitianMatrixCongruence
public import NHBandPoisson.HermitianMatrixCoordinateSplit
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The real Jacobian of congruence by a positive definite complex matrix. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Unitary
open scoped BigOperators ENNReal ComplexOrder

namespace NHBandPoisson

private theorem prod_hermitianCongruence_diagonalFactors (k : ℕ) (d : Fin k → ℝ) :
    (∏ i, (d i)^2) * (∏ a : FlagLowerEntry k, (d a.1*d a.2.val)^2) =
      (∏ i, d i)^(2*k) := by
  induction k with
  | zero =>
    have : IsEmpty (FlagLowerEntry 0) := ⟨fun a ↦ Fin.elim0 a.1⟩
    simp
  | succ k ih =>
    let t (i : Fin k) := d i.succ
    let p := ∏ i : Fin k, t i
    have hU := (hermitianUpperEntrySplit k).prod_comp
      (fun a : FlagLowerEntry (k+1) ↦ (d a.1*d a.2.val)^2)
    rw [Fintype.prod_sum_type] at hU
    change (∏ j : Fin k, (d 0*t j)^2) *
      (∏ a : FlagLowerEntry k, (t a.1*t a.2.val)^2) =
        ∏ a : FlagLowerEntry (k+1), (d a.1*d a.2.val)^2 at hU
    have hRow : (∏ j : Fin k, (d 0*t j)^2) = ((d 0)^2)^k*p^2 := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow]
    rw [← hU,hRow,Fin.prod_univ_succ (fun j ↦ (d j)^2),Fin.prod_univ_succ d]
    change ((d 0)^2 * ∏ i, (t i)^2) * (((d 0)^2)^k*p^2 *
      ∏ a : FlagLowerEntry k, (t a.1*t a.2.val)^2) =
        (d 0*p)^(2*(k+1))
    rw [mul_pow,show 2*(k+1) = 2*k+2 by omega,pow_add,pow_add,pow_mul (d 0)]
    calc
      _ = ((∏ i, (t i)^2) * (∏ a : FlagLowerEntry k, (t a.1*t a.2.val)^2)) *
          (((d 0)^2)^k*(d 0)^2*p^2) := by ring
      _ = _ := by rw [ih t]; change p^(2*k)*_=_; ring

theorem det_hermitianMatrixCongruence_diagonal {k : ℕ} (d : Fin k → ℝ) :
    (hermitianMatrixCongruence (Matrix.diagonal (fun i ↦ (d i : ℂ)))).det =
      (∏ i, d i)^(2*k) := by
  let P (i : Fin k) : ℝ →ₗ[ℝ] ℝ := (d i)^2 • LinearMap.id
  let Q (a : FlagLowerEntry k) : ℂ →ₗ[ℝ] ℂ := (d a.1*d a.2.val) • LinearMap.id
  let A := LinearMap.pi (fun i ↦ (P i).comp (LinearMap.proj i))
  let B := LinearMap.pi (fun a ↦ (Q a).comp (LinearMap.proj a))
  have h : hermitianMatrixCongruence (Matrix.diagonal (fun i ↦ (d i : ℂ))) = A.prodMap B := by
    apply LinearMap.ext
    intro x
    rw [hermitianMatrixCongruence_diagonal_apply]
    rfl
  have hP (i : Fin k) : (P i).det = (d i)^2 := by
    simp [P]
  have hQ (a : FlagLowerEntry k) : (Q a).det = (d a.1*d a.2.val)^2 := by
    simp [Q,LinearMap.det_smul,Complex.finrank_real_complex]
  rw [h,LinearMap.det_prodMap]
  unfold A B
  rw [LinearMap.det_pi,LinearMap.det_pi]
  simp_rw [hP,hQ]
  exact prod_hermitianCongruence_diagonalFactors k d

theorem det_hermitianMatrixCongruence_posDef {k : ℕ} {T : Matrix (Fin k) (Fin k) ℂ}
    (hT : T.PosDef) : (hermitianMatrixCongruence T).det = T.det.re^(2*k) := by
  let U := hT.isHermitian.eigenvectorUnitary
  let d := hT.isHermitian.eigenvalues
  let A : Matrix (Fin k) (Fin k) ℂ := (↑U : Matrix _ _ ℂ)
  let D := Matrix.diagonal (fun i ↦ (d i : ℂ))
  have hT' : T = A*D*Aᴴ := by
    rw [hT.isHermitian.spectral_theorem,Unitary.conjStarAlgAut_apply]
    rfl
  have hu : A*Aᴴ = 1 := by
    exact Unitary.coe_mul_star_self U
  have hdet : (hermitianMatrixCongruence A).det * (hermitianMatrixCongruence Aᴴ).det = 1 := by
    rw [← LinearMap.det_comp,← hermitianMatrixCongruence_mul,hu,hermitianMatrixCongruence_one,LinearMap.det_id]
  have hTdet : T.det.re = ∏ i, d i := by
    rw [hT.isHermitian.det_eq_prod_eigenvalues]
    change (∏ i, (d i : ℂ)).re = _
    rw [← Complex.ofReal_prod,Complex.ofReal_re]
  rw [hTdet,hT',hermitianMatrixCongruence_mul,hermitianMatrixCongruence_mul,LinearMap.det_comp,
    LinearMap.det_comp,mul_right_comm,hdet,one_mul]
  exact det_hermitianMatrixCongruence_diagonal d

theorem volume_map_hermitianMatrixCongruence_posDef {k : ℕ} {T : Matrix (Fin k) (Fin k) ℂ}
    (hT : T.PosDef) :
    (volume : Measure (HermitianMatrixCoordinates k)).map (hermitianMatrixCongruence T) =
      ENNReal.ofReal ((T.det.re^(2*k))⁻¹) • volume := by
  have hPos : 0 < T.det.re := (Complex.pos_iff.mp hT.det_pos).1
  have hSign : 0 ≤ (T.det.re^(2*k))⁻¹ := by positivity
  have hDet : (hermitianMatrixCongruence T).det ≠ 0 := by
    rw [det_hermitianMatrixCongruence_posDef hT]
    exact pow_ne_zero _ hPos.ne'
  let μ : Measure (Fin k → ℝ) := volume
  let ν : Measure (FlagLowerEntry k → ℂ) := volume
  let _ : μ.IsAddHaarMeasure := inferInstanceAs ((volume : Measure (Fin k → ℝ)).IsAddHaarMeasure)
  let _ : ν.IsAddHaarMeasure := inferInstanceAs ((volume : Measure (FlagLowerEntry k → ℂ)).IsAddHaarMeasure)
  let _ : (volume : Measure (HermitianMatrixCoordinates k)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure μ ν
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hDet,
    det_hermitianMatrixCongruence_posDef hT,abs_of_nonneg hSign]

end NHBandPoisson
