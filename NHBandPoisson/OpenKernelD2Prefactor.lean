module

public import NHBandPoisson.OpenKernelReferencePositivity

/-! The actual angle-dependent tangent prefactor equals the positive table
sum (D.2), with the distinguished and transverse endpoint branches. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

variable {k n : ℕ}

def kernelReferenceTransverseIndex (k : ℕ) (hk : 0 < k) : Fin (k+1) := ⟨1,by omega⟩

theorem zero_ne_kernelReferenceTransverseIndex (k : ℕ) (hk : 0 < k) :
    (0 : Fin (k+1)) ≠ kernelReferenceTransverseIndex k hk := by
  intro h
  have h' := congrArg Fin.val h
  simp [kernelReferenceTransverseIndex] at h'

noncomputable def kernelReferenceTerminalMixture (k : ℕ) (hk : 0 < k) (z : ℂ)
    (y : Fin n → ℝ) (θ : ℝ) : ℝ :=
  θ * kernelReferenceBranchSum (0 : Fin (k+1)) 0 z y +
    (1-θ) * kernelReferenceBranchSum 0 (kernelReferenceTransverseIndex k hk) z y

noncomputable def kernelReferencePrefactor (k : ℕ) (hk : 0 < k) (z : ℂ)
    (y : Fin n → ℝ) (θ : ℝ) : ℝ :=
  openPathPrefactorMass y * kernelReferenceTerminalMixture k hk z y θ

theorem lintegral_alignedPathNormalizedCofactor_eq_branch (hk : 0 < k) (z : ℂ)
    (y : Fin n → ℝ) (d : Fin (k+1)) :
    (∫⁻ A, ENNReal.ofReal (‖alignedPathNormalizedCofactors k z y A d‖^2) ∂openMatrixLaw (k+1) (n+1)) =
      ENNReal.ofReal ((kernelPathBondMassProduct (pinnedProfileMass (openPathCumulativeLog y)) *
        kernelReferenceConstant (k+1) n (‖z‖^2)) * kernelReferenceBranchSum 0 d z y) := by
  let μ := pinnedProfileMass (openPathCumulativeLog y)
  have hμ (b : Fin (n+1)) : 0 < μ b := pinnedProfileMass_pos_of_log _ _
  refine (lintegral_openKernel_normalizedCofactor_eq_determinantMoment 0 d z μ hμ).trans ?_
  rw [determinantMoment_kernelNormalizedRetained_reference (by omega : 2 ≤ k+1) 0 d z μ hμ]
  exact congrArg ENNReal.ofReal (by rw [show pathLogMassIncrements μ=y from pathLogMassIncrements_pinnedProfileMass y])

set_option maxHeartbeats 1000000 in
theorem alignedPathNormalizedCofactorMixture_eq_reference (hk : 0 < k) (z : ℂ)
    (y : Fin n → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    alignedPathNormalizedCofactorMixture k z y θ =
      ENNReal.ofReal ((kernelPathBondMassProduct (pinnedProfileMass (openPathCumulativeLog y)) *
        kernelReferenceConstant (k+1) n (‖z‖^2)) * kernelReferenceTerminalMixture k hk z y θ) := by
  let μ := pinnedProfileMass (openPathCumulativeLog y)
  let C := kernelPathBondMassProduct μ * kernelReferenceConstant (k+1) n (‖z‖^2)
  let D := kernelReferenceBranchSum (0 : Fin (k+1)) 0 z y
  let E := kernelReferenceBranchSum 0 (kernelReferenceTransverseIndex k hk) z y
  let f := alignedPathNormalizedCofactors k z y
  have hf (j : Fin k) : Measurable (fun A ↦ ENNReal.ofReal (‖f A j.succ‖^2)) :=
    ENNReal.measurable_ofReal.comp (((continuous_apply j.succ).comp
      (continuous_alignedPathNormalizedCofactors k z y)).measurable.norm.pow_const 2)
  have htrans (j : Fin k) : kernelReferenceBranchSum (0 : Fin (k+1)) j.succ z y = E :=
    kernelReferenceBranchSum_eq_of_transverse _ _ _ z y (Fin.succ_ne_zero j).symm
      (zero_ne_kernelReferenceTransverseIndex k hk)
  have hEach (d : Fin (k+1)) :
      (∫⁻ A, ENNReal.ofReal (‖f A d‖^2) ∂openMatrixLaw (k+1) (n+1)) =
        ENNReal.ofReal (C * kernelReferenceBranchSum 0 d z y) :=
    lintegral_alignedPathNormalizedCofactor_eq_branch hk z y d
  have hSum : (∫⁻ A, ENNReal.ofReal (∑ j : Fin k, ‖f A j.succ‖^2) ∂openMatrixLaw (k+1) (n+1)) =
      (k : ℝ≥0∞) * ENNReal.ofReal (C*E) := by
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun (j : Fin k) _ ↦ sq_nonneg ‖f _ j.succ‖)]
    rw [lintegral_finsetSum _ (fun j _ ↦ hf j)]
    simp_rw [hEach,htrans,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hInv : ((k : ℝ≥0∞)⁻¹) * (k : ℝ≥0∞)=1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast hk.ne') (by simp)
  have hC : 0 ≤ C := mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    (kernelReferenceConstant_pos (by omega) n _).le
  have hE : 0 ≤ E := kernelReferenceBranchSum_nonneg _ _ _ _
  have hD : 0 ≤ D := kernelReferenceBranchSum_nonneg _ _ _ _
  have hθ1 : 0 ≤ 1-θ := sub_nonneg.mpr hθ'
  unfold alignedPathNormalizedCofactorMixture
  change ENNReal.ofReal θ * (∫⁻ A, ENNReal.ofReal (‖f A 0‖^2) ∂openMatrixLaw (k+1) (n+1)) +
    ((k : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1-θ)) *
      (∫⁻ A, ENNReal.ofReal (∑ j : Fin k, ‖f A j.succ‖^2) ∂openMatrixLaw (k+1) (n+1)) = _
  rw [hEach 0,hSum]
  change ENNReal.ofReal θ * ENNReal.ofReal (C*D) +
    ((k : ℝ≥0∞)⁻¹*ENNReal.ofReal (1-θ))*((k : ℝ≥0∞)*ENNReal.ofReal (C*E)) =
    ENNReal.ofReal (C*(θ*D+(1-θ)*E))
  rw [show ((k : ℝ≥0∞)⁻¹*ENNReal.ofReal (1-θ))*((k : ℝ≥0∞)*ENNReal.ofReal (C*E)) =
      (((k : ℝ≥0∞)⁻¹)*(k : ℝ≥0∞))*(ENNReal.ofReal (1-θ)*ENNReal.ofReal (C*E)) by ac_rfl,
    hInv,one_mul]
  calc
    _ = ENNReal.ofReal C * (ENNReal.ofReal θ * ENNReal.ofReal D + ENNReal.ofReal (1-θ) * ENNReal.ofReal E) := by
      rw [show ENNReal.ofReal (C*D) = ENNReal.ofReal C * ENNReal.ofReal D from ENNReal.ofReal_mul hC,
        show ENNReal.ofReal (C*E) = ENNReal.ofReal C * ENNReal.ofReal E from ENNReal.ofReal_mul hC,mul_add]
      ac_rfl
    _ = _ := by
      rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_add (mul_nonneg hθ hD) (mul_nonneg hθ1 hE),
        ENNReal.ofReal_mul hθ,ENNReal.ofReal_mul hθ1]

/-- The symmetric masses in the cofactors combine with the terminal
constraint factor to give the endpoint tilt from (D.2). -/
theorem normalizedPathMassFactor_mul_bondProduct (y : Fin n → ℝ) :
    normalizedPathMassFactor y * kernelPathBondMassProduct (pinnedProfileMass (openPathCumulativeLog y)) =
      openPathPrefactorMass y := by
  let μ := pinnedProfileMass (openPathCumulativeLog y)
  let v := alignedVector (0 : Fin 1) μ
  have hμ (b : Fin (n+1)) : 0 < μ b := pinnedProfileMass_pos_of_log _ _
  have hB : blockMass v = μ := funext fun b ↦ blockMass_alignedVector _ _ _ (hμ b).le
  have hN : openKernelNeighborMass v (Fin.last n) =
      ∑ b : Fin (n+1), if OpenAdjacent (Fin.last n) b then μ b else 0 := by
    unfold openKernelNeighborMass
    rw [hB,← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter (OpenAdjacent (Fin.last n))) (fun b ↦ by simp) μ).symm
  have h := openKernelMassFactor_eq_openPathPrefactorMass v (fun b ↦ by rw [hB]; exact hμ b)
  rw [hB,hN,pathLogMassIncrements_pinnedProfileMass] at h
  exact h

/-- Pointwise equality of the actual tangent prefactor and (D.2). -/
theorem alignedPathNormalizedPrefactor_eq_D2 (hk : 0 < k) (z : ℂ)
    (y : Fin n → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    ENNReal.ofReal (normalizedPathMassFactor y) * alignedPathNormalizedCofactorMixture k z y θ =
      ENNReal.ofReal (kernelReferenceConstant (k+1) n (‖z‖^2) * kernelReferencePrefactor k hk z y θ) := by
  have hm : 0 ≤ normalizedPathMassFactor y := by
    rw [normalizedPathMassFactor_eq]
    exact div_nonneg (openPathVertexRatio_pos y _).le (pathKernelFreeMassProduct_pos y).le
  rw [alignedPathNormalizedCofactorMixture_eq_reference hk z y θ hθ hθ',← ENNReal.ofReal_mul hm]
  apply congrArg ENNReal.ofReal
  unfold kernelReferencePrefactor
  rw [← normalizedPathMassFactor_mul_bondProduct y]
  ring

end NHBandPoisson
