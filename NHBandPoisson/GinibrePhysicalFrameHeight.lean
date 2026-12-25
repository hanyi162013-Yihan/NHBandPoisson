module

public import NHBandPoisson.GinibrePhysicalSchurMixedCost
public import NHBandPoisson.GinibreMatrixNormComparison

/-! The normalized height is polynomially bounded by the measured prefix
deviation. The normalization also fixes the sums of the site masses
and their cyclic averages. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

theorem sum_ginibreFramePhysicalSiteMass (x : X) :
    (∑ i, ginibreFrameSiteMass (ginibreFramePhysicalPrefix x) i)=((l+1:ℝ):ℂ) • (1:M) := by
  let A := ∑ i, ginibreFrameSiteMass (ginibreFramePhysicalPrefix x) i
  have h := ginibreFramePhysicalPrefix_mean_mass x
  change (((l+1:ℕ):ℝ)⁻¹:ℝ) • A=1 at h
  have ht := congrArg (fun B : M ↦ ((l+1:ℕ):ℝ) • B) h
  change ((l+1:ℕ):ℝ) • (((l+1:ℕ):ℝ)⁻¹:ℝ) • A=((l+1:ℕ):ℝ) • (1:M) at ht
  rw [smul_smul,mul_inv_cancel₀ (by positivity : (((l+1:ℕ):ℝ))≠0),one_smul] at ht
  refine ht.trans ?_
  ext i j
  simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  push_cast
  rfl

theorem sum_ginibreFramePhysicalSmoothedMass (x : X) :
    (∑ i, ginibreFrameSmoothedMass (finRotate (l+1)) (ginibreFramePhysicalPrefix x) i)=
      ((l+1:ℝ):ℂ) • (1:M) := by
  let F₀ := ginibreFrameSiteMass (ginibreFramePhysicalPrefix x)
  let e := finRotate (l+1)
  change (∑ i, (1/3:ℂ) • (F₀ (e.symm i)+F₀ i+F₀ (e i)))=_
  rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp e.symm F₀,Equiv.sum_comp e F₀,sum_ginibreFramePhysicalSiteMass]
  rw [← add_smul, ← add_smul, smul_smul]
  congr 1
  ring

private theorem norm_ginibrePhysicalHeight_of_entries (A : M) {q : ℝ} (hq : 0≤q)
    (h : ∀ i j, ‖A i j‖≤q) : ‖A‖≤(k+1:ℝ)*q := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (sq_norm_ginibreL2Operator_le_frobenius A).trans ?_
  unfold ginibreComplexFrobeniusSq
  calc
    _ ≤ ∑ _ : Fin (k+1), ∑ _ : Fin (k+1), q^2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h j i) 2
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring

theorem norm_ginibreFramePhysicalPrefix_le_polynomial (x : X) (i : J) :
    ‖ginibreFramePhysicalPrefix x i‖≤
      Real.sqrt (k+1)*(1+(k+1:ℝ)*ginibreFrameActualPrefixDeviation x)^2 := by
  let H := ginibreFramePhysicalPrefix x
  let G := ginibreFrameAnchoredPrefix x
  let d := ginibreFrameActualPrefixDeviation x
  let m := 1+(k+1:ℝ)*d
  have hd : 0≤d := ginibreFrameActualPrefixDeviation_nonneg x
  have hm : 0≤m := by unfold m; positivity
  have hNorm (A : M) (hA : ∀ i j, ‖(A-1) i j‖≤d) : ‖A‖≤m := by
    have h := (norm_add_le (1:M) (A-1)).trans (add_le_add le_rfl (norm_ginibrePhysicalHeight_of_entries _ hd hA))
    simpa only [add_comm (1:M),sub_add_cancel,norm_one] using h
  have hG (i : J) : ‖G i‖≤m := hNorm _ (norm_ginibreFrameActualPrefix_sub_one_le x i)
  have hGi (i : J) : ‖(G i)⁻¹‖≤m := by
    have he : (G i)⁻¹=((ginibreFrameActualTangentPrefix x i)⁻¹ : Mˣ).val := by
      apply Matrix.inv_eq_right_inv
      exact Units.mul_inv _
    rw [he]
    exact hNorm _ (norm_ginibreFrameActualPrefix_inv_sub_one_le x i)
  let f (j : J) := ginibreComplexFrobeniusSq (H j)
  have ht : (∑ j, f j)=(l+1:ℝ)*(k+1:ℝ) := by
    have h := congrArg (fun A : M ↦ A.trace.re) (sum_ginibreFramePhysicalSiteMass x)
    change (∑ j, H j*(H j)ᴴ).trace.re=(((l+1:ℝ):ℂ) • (1:M)).trace.re at h
    simp only [Matrix.trace_sum,Complex.re_sum,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,
      smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Nat.cast_add,
      Nat.cast_one,Complex.add_re,Complex.natCast_re,Complex.one_re] at h
    simpa only [f,← ginibreComplexFrobeniusSq_adj (H _),ginibreComplexFrobeniusSq_eq_trace_re,
      Matrix.conjTranspose_conjTranspose] using h
  have hj : ∃ j : J, f j≤(k+1:ℝ) := by
    by_contra! h
    have hh : (∑ _ : J, (k+1:ℝ))<∑ j, f j :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ h j
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,ht] at hh
    exact (lt_irrefl _ hh)
  obtain ⟨j,hj⟩ := hj
  have hHj : ‖H j‖≤Real.sqrt (k+1:ℝ) :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr ((sq_norm_ginibreL2Operator_le_frobenius _).trans hj)
  have he : H i=H j*((G j)⁻¹*G i) := by
    change (ginibreFrameMassRoot l G)⁻¹*G i=
      ((ginibreFrameMassRoot l G)⁻¹*G j)*((G j)⁻¹*G i)
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (G j),Matrix.mul_nonsing_inv _,
      Matrix.one_mul]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (ginibreFrameActualTangentPrefix x j).isUnit
  change ‖H i‖≤Real.sqrt (k+1:ℝ)*m^2
  rw [he]
  exact (norm_mul_le _ _).trans (mul_le_mul hHj
    ((norm_mul_le _ _).trans (by rw [sq]; exact mul_le_mul (hGi j) (hG i) (norm_nonneg _) hm))
    (norm_nonneg _) (Real.sqrt_nonneg _))

end NHBandPoisson
