module

public import NHBandPoisson.InvariantJacobian
public import NHBandPoisson.OpenPathAmplitudeBasis
public import NHBandPoisson.AlignedJacobian

/-! Put the ordinary right-line Jacobian into an outward-edge basis with
one spectral column containing the aligned right line. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {W n ℓ : ℕ}

theorem norm_det_updateCol_kernel_eq (Y : BandMatrix W ℓ) (i : Site W ℓ)
    (v : BandVector W ℓ) (hv : v i≠0) (hY : Y *ᵥ v=0) :
    ‖(Y.updateCol i v).det‖=‖v i‖*‖Y.charpoly.coeff 1‖ := by
  let x (j : Site W ℓ) : ℂ := if j=i then 0 else v j / v i
  have hxi : x i=0 := by simp [x]
  have hp : pinnedVector i x=(v i)⁻¹ • v := by
    funext j
    by_cases hj : j=i
    · subst j
      simpa only [pinnedVector_at_pin,Pi.smul_apply,smul_eq_mul] using (inv_mul_cancel₀ hv).symm
    · simp only [pinnedVector,x,ite_eq_right hj,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
      exact mul_comm _ _
  have he : Y *ᵥ pinnedVector i x=x i • pinnedVector i x := by
    rw [hp, hxi, Matrix.mulVec_smul,hY,smul_zero,zero_smul]
  have hJac : pinnedResidualJacobianMatrix Y i x=Y.updateCol i (-(v i)⁻¹ • v) := by
    ext r c
    unfold pinnedResidualJacobianMatrix
    rw [hxi,zero_smul,sub_zero,Matrix.sub_apply,pinnedTangentMatrix,Matrix.mul_diagonal,Matrix.vecMulVec_apply,hp]
    by_cases hc : c=i
    · subst c
      rw [Matrix.updateCol_self]
      simp [pinnedTangentMatrix,Pi.smul_apply,smul_eq_mul]
    · rw [Matrix.updateCol_ne hc]
      simp [pinnedTangentMatrix,hc,Pi.single_eq_of_ne hc]
  have hD := norm_det_pinnedResidualJacobian_eq_charpoly_coeff Y i x he
  rw [hJac,hxi,zero_smul,sub_zero,Matrix.det_updateCol_smul,norm_mul,norm_neg,norm_inv] at hD
  rw [← hD,← mul_assoc,mul_inv_cancel₀ (norm_pos_iff.mpr hv).ne',one_mul]

theorem openPathAmplitudeBasis_anchor_row (a : Fin W) (μ : Fin (n+1) → ℝ) (c : Site W (n+1))
    (hc : c≠(Fin.last n,a)) :
    openPathAmplitudeBasis a μ (Fin.last n,a) c=0 := by
  unfold openPathAmplitudeBasis
  simp only [Matrix.of_apply]
  by_cases h : c.2=a ∧ c.1≠Fin.last n
  · have hb : ¬Fin.last n≤c.1 := fun h' ↦ h.2 (le_antisymm (Fin.le_last _) h')
    simp [h,hb]
  · simp [h,Ne.symm hc]

theorem updateCol_mul_openPathAmplitudeBasis (Y : BandMatrix W (n+1)) (a : Fin W)
    (μ : Fin (n+1) → ℝ) (v : BandVector W (n+1)) :
    let i : Site W (n+1) := (Fin.last n,a)
    Y.updateCol i v * openPathAmplitudeBasis a μ=(Y * openPathAmplitudeBasis a μ).updateCol i v := by
  let i : Site W (n+1) := (Fin.last n,a)
  ext r c
  by_cases hc : c=i
  · subst c
    rw [mul_openPathAmplitudeBasis_unchanged _ a μ r i (by simp [i])]
    exact Matrix.updateCol_self.trans Matrix.updateCol_self.symm
  · rw [Matrix.updateCol_ne hc,Matrix.mul_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j=i
    · subst j
      rw [openPathAmplitudeBasis_anchor_row a μ c hc]
      simp
    · rw [Matrix.updateCol_ne hj]

theorem norm_det_openRightSpectralColumn_sq (Y : BandMatrix W (n+1)) (a : Fin W)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0<μ b) (hY : Y *ᵥ alignedVector a μ=0) :
    let i : Site W (n+1) := (Fin.last n,a)
    ‖((Y * openPathAmplitudeBasis a μ).updateCol i (alignedVector a μ)).det‖^2=
      ‖Y.charpoly.coeff 1‖^2*(∏ b, μ b) := by
  let i : Site W (n+1) := (Fin.last n,a)
  let v := alignedVector a μ
  have hp : ‖v i‖^2=μ (Fin.last n) := by
    simp [v,i,alignedVector,Complex.norm_real,Real.norm_eq_abs,Real.sq_sqrt (hμ _).le]
  have hv : v i≠0 := by
    intro he
    rw [he,norm_zero,zero_pow (by decide)] at hp
    exact (hμ _).ne' hp.symm
  change ‖((Y * openPathAmplitudeBasis a μ).updateCol i v).det‖^2=_
  rw [← updateCol_mul_openPathAmplitudeBasis, norm_det_mul_openPathAmplitudeBasis_sq _ a μ
    (fun b ↦ (hμ b).le), norm_det_updateCol_kernel_eq Y i v hv hY, mul_pow, hp, Fin.prod_univ_castSucc]
  ring

end NHBandPoisson
