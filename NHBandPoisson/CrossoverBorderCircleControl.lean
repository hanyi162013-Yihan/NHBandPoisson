module

public import NHBandPoisson.CrossoverBorderInverse
public import NHBandPoisson.GinibreL2InversePerturbation
public import NHBandPoisson.GinibreBandedInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A small circle in the normal-border parameter gives a uniform
fixed-rank determinant and inverse correction bound. -/

@[expose] public noncomputable section

open Matrix Metric
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

private theorem norm_det_le_factorial_entry_bound_for_border {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {b : ℝ}
    (hA : ∀ i j, ‖A i j‖≤b) : ‖A.det‖≤(n.factorial:ℝ)*b^n := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have hTerm (σ : Equiv.Perm (Fin n)) :
      ‖((Equiv.Perm.sign σ:ℤ):ℂ)*(∏ i,A (σ i) i)‖≤b^n := by
    have hSign : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖=1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [norm_mul,hSign,one_mul,norm_prod]
    simpa only [Finset.prod_const,Fintype.card_fin,Finset.card_univ] using
      Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ ↦ norm_nonneg (A (σ i) i)) (fun i _ ↦ hA (σ i) i)
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), b^n := Finset.sum_le_sum fun σ _ ↦ hTerm σ
    _ = _ := by simp [nsmul_eq_mul,Fintype.card_perm]

set_option maxHeartbeats 1600000 in
/-- For unit-bounded border frames, the circle of radius `1/(2*K)`
controls the determinant and the entries of the Woodbury correction. -/
theorem crossover_border_circle_control {I : Type*} [Fintype I] [DecidableEq I]
    {r : ℕ} [Nonempty (Fin r)] (D : Matrix I I ℂ) (V : Matrix I (Fin r) ℂ) (J : Matrix (Fin r) I ℂ)
    (hD : IsUnit D.det) {K R C u v : ℝ}
    (hK : 0<K) (hC : 0≤C) (hu : 0≤u) (hv : 0≤v)
    (hInv : ‖D⁻¹‖≤K) (hV : ‖V‖≤1) (hJ : ‖J‖≤1)
    (hRow : ∀ i, (∑ j,‖D⁻¹ i j‖)≤R) (hCol : ∀ j, (∑ i,‖D⁻¹ i j‖)≤C)
    (hVE : ∀ i j, ‖V i j‖≤u) (hJE : ∀ i j, ‖J i j‖≤v) :
    let t := (2*K)⁻¹
    ∀ z∈sphere (0:ℂ) t, let D₀ := D+z • (V*J)
      IsUnit D₀.det ∧ ‖D₀.det‖≤((r.factorial:ℝ)*(3/2)^r)*‖D.det‖ ∧
      ∃ L : Matrix I (Fin r) ℂ, ∃ U : Matrix (Fin r) I ℂ,
        D₀⁻¹=D⁻¹+L*U ∧ ∀ i j,‖(L*U) i j‖≤2*(r:ℝ)^2*R*C*(t*u)*v := by
  intro t z hz D₀
  have ht : 0<t := by unfold t; positivity
  have hZ : ‖z‖=t := by simpa only [mem_sphere,dist_zero_right] using hz
  let V₀ := z • V
  let M := 1+J*D⁻¹*V₀
  have hScale : ‖V₀‖≤t := by
    unfold V₀
    rw [norm_smul,hZ]
    exact (mul_le_mul_of_nonneg_left hV ht.le).trans_eq (mul_one _)
  have hNorm : ‖J*D⁻¹*V₀‖≤1/2 := by
    calc
      _ ≤ (‖J‖*‖D⁻¹‖)*‖V₀‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (1*K)*t := by
        exact mul_le_mul (mul_le_mul hJ hInv (norm_nonneg _) zero_le_one) hScale
          (norm_nonneg _) (by positivity)
      _ = _ := by unfold t; field_simp
  have hDiff : ‖M-(1:Matrix (Fin r) (Fin r) ℂ)‖≤1/2 := by
    unfold M
    rwa [add_sub_cancel_left]
  obtain ⟨hMU,hMInv⟩ := isUnit_det_ginibrePerturbed_and_inverse_le
    (1:Matrix (Fin r) (Fin r) ℂ) M (by simp)
    (by norm_num) (by simpa using hDiff : ‖(1:Matrix (Fin r) (Fin r) ℂ)⁻¹‖*‖M-1‖≤1/2)
  have hMNorm : ‖M‖≤3/2 := by
    refine (norm_add_le _ _).trans ?_
    have hOne : ‖(1:Matrix (Fin r) (Fin r) ℂ)‖=1 := norm_one
    linarith only [hOne,hNorm]
  have hDet : D₀.det=D.det*M.det := by
    change (D+z • (V*J)).det=_
    rw [← Matrix.smul_mul]
    exact Matrix.det_add_mul (z • V) J hD
  have hV₀ (i j) : ‖V₀ i j‖≤t*u := by
    unfold V₀
    rw [Matrix.smul_apply,smul_eq_mul,norm_mul,hZ]
    exact mul_le_mul_of_nonneg_left (hVE i j) ht.le
  have hMEntry (i j) : ‖M⁻¹ i j‖≤2 := by
    apply (norm_entry_le_ginibreL2OperatorNorm M⁻¹ i j).trans
    norm_num at hMInv
    exact hMInv
  have hMU' : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hMU
  obtain ⟨L,U,hLR,hEntry⟩ := exists_crossover_border_inverse_correction D V₀ J
    ((Matrix.isUnit_iff_isUnit_det D).mpr hD) hMU' hC (mul_nonneg ht.le hu) hv
    (by norm_num) hRow hCol hV₀ hJE hMEntry
  refine ⟨hDet.symm ▸ hD.mul hMU,?_ ,L,U,?_,?_⟩
  · rw [hDet,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_det_le_factorial_entry_bound_for_border M fun i j ↦
        (norm_entry_le_ginibreL2OperatorNorm M i j).trans hMNorm) (norm_nonneg _)
  · change (D+z • (V*J))⁻¹=_
    rw [← Matrix.smul_mul]
    exact hLR
  · intro i j
    exact (hEntry i j).trans_eq (by ring)

end NHBandPoisson
