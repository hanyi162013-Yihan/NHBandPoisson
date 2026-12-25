module

public import NHBandPoisson.OpenKernelD2Prefactor

/-! The actual kernel prefactor has bounded log slopes because every
reference table term satisfies the same multiplicative bound. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W k n : ℕ}

noncomputable def kernelReferenceBranchPrefactor (a d : Fin W) (z : ℂ) (y : Fin n → ℝ) : ℝ :=
  openPathPrefactorMass y * kernelReferenceBranchSum a d z y

theorem kernelReferenceBranchPrefactor_eq_sum (a d : Fin W) (z : ℂ) (x : Fin n → ℝ) :
    kernelReferenceBranchPrefactor a d z x = ∑ l ∈ kernelAllForcedProfiles W n,
      ∑ κ : OpenPathEdgeAssignment n, ∑ B ∈ kernelMarkedFullTables W l κ,
        (kernelForcedEndpointFactor a d l *
          kernelReferenceTableProduct ((W : ℝ)*‖z‖^2) l (kernelFullRowCapacity W l) B *
          kernelNormalizedMarkProduct W κ B) *
        openPathReferenceTerm x (‖z‖^2) (kernelOrientationSlots κ) (kernelReferenceBeta a d (kernelFullRowCapacity W l)) := by
  unfold kernelReferenceBranchPrefactor kernelReferenceBranchSum kernelReferenceProfileSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [← mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro κ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  unfold openPathReferenceTerm kernelReferenceLocalProduct
  ring

theorem kernelReferenceBranchPrefactor_le (a d : Fin W) (z : ℂ) (x y : Fin n → ℝ) :
    kernelReferenceBranchPrefactor a d z x ≤
      Real.exp (16 * ∑ i, |x i-y i|) * kernelReferenceBranchPrefactor a d z y := by
  rw [kernelReferenceBranchPrefactor_eq_sum a d z x,kernelReferenceBranchPrefactor_eq_sum a d z y]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  apply Finset.sum_le_sum
  intro κ _
  apply Finset.sum_le_sum
  intro B _
  rw [mul_left_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left
  · simpa only [Finset.mul_sum] using openPathReferenceTerm_le x y (sq_nonneg ‖z‖)
      (center_notMem_kernelOrientationSlots κ) (kernelReferenceBeta_nonneg a d (kernelFullRowCapacity W l))
  · exact mul_nonneg (mul_nonneg (kernelForcedEndpointFactor_nonneg a d l)
      (kernelReferenceTableProduct_nonneg (by positivity) _ _ _)) (kernelNormalizedMarkProduct_nonneg W κ B)

theorem kernelReferencePrefactor_eq_branches (hk : 0 < k) (z : ℂ) (x : Fin n → ℝ) (θ : ℝ) :
    kernelReferencePrefactor k hk z x θ = θ * kernelReferenceBranchPrefactor (0 : Fin (k+1)) 0 z x +
      (1-θ) * kernelReferenceBranchPrefactor 0 (kernelReferenceTransverseIndex k hk) z x := by
  unfold kernelReferencePrefactor kernelReferenceTerminalMixture kernelReferenceBranchPrefactor
  ring

theorem kernelReferencePrefactor_pos (hk : 0 < k) (z : ℂ) (x : Fin n → ℝ) (θ : ℝ)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) : 0 < kernelReferencePrefactor k hk z x θ := by
  have hD : 0 < kernelReferenceBranchSum (0 : Fin (k+1)) 0 z x := kernelReferenceBranchSum_pos (by omega) _ _ _ _
  have hT : 0 < kernelReferenceBranchSum 0 (kernelReferenceTransverseIndex k hk) z x :=
    kernelReferenceBranchSum_pos (by omega) _ _ _ _
  unfold kernelReferencePrefactor kernelReferenceTerminalMixture
  apply mul_pos (openPathPrefactorMass_pos x)
  rcases hθ.eq_or_lt with h | h
  · rw [← h]
    simpa using hT
  · exact add_pos_of_pos_of_nonneg (mul_pos h hD) (mul_nonneg (sub_nonneg.mpr hθ') hT.le)

theorem kernelReferencePrefactor_le (hk : 0 < k) (z : ℂ) (x y : Fin n → ℝ) (θ : ℝ)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    kernelReferencePrefactor k hk z x θ ≤
      Real.exp (16 * ∑ i, |x i-y i|) * kernelReferencePrefactor k hk z y θ := by
  rw [kernelReferencePrefactor_eq_branches hk z x θ,kernelReferencePrefactor_eq_branches hk z y θ,mul_add]
  apply add_le_add
  · rw [mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (kernelReferenceBranchPrefactor_le _ _ z x y) hθ
  · rw [mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (kernelReferenceBranchPrefactor_le _ _ z x y) (sub_nonneg.mpr hθ')

/-- At every terminal angle the true log prefactor has width-independent
Lipschitz constant sixteen in the sum of absolute increments. -/
theorem log_kernelReferencePrefactor_sub_le (hk : 0 < k) (z : ℂ) (x y : Fin n → ℝ) (θ : ℝ)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    |Real.log (kernelReferencePrefactor k hk z x θ) - Real.log (kernelReferencePrefactor k hk z y θ)| ≤
      16 * ∑ i, |x i-y i| := by
  have hx := kernelReferencePrefactor_pos hk z x θ hθ hθ'
  have hy := kernelReferencePrefactor_pos hk z y θ hθ hθ'
  have hxy := Real.log_le_log hx (kernelReferencePrefactor_le hk z x y θ hθ hθ')
  have hyx := Real.log_le_log hy (kernelReferencePrefactor_le hk z y x θ hθ hθ')
  rw [Real.log_mul (Real.exp_ne_zero _) hy.ne',Real.log_exp] at hxy
  rw [Real.log_mul (Real.exp_ne_zero _) hx.ne',Real.log_exp] at hyx
  simp_rw [abs_sub_comm (y _)] at hyx
  rw [abs_le]
  constructor <;> linarith only [hxy,hyx]

end NHBandPoisson
