module

public import NHBandPoisson.RevisedOpenLoss
public import NHBandPoisson.GrowingDensityPinnedCofactorUnits
public import NHBandPoisson.GrowingDensityRootBranchSum
public import NHBandPoisson.PathGibbsBoundary

/-! The uncut single-mark profile is an explicit positive mixture of
the pinned branches at the original q. The extra factor S at the
mark provides precisely the missing vertex ratio in the prefactor. -/

@[expose] public noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace NHBandPoisson.RevisedOpen

variable {k W n : ℕ} {δ : ℝ} {z : ℂ}

theorem profile_factor (i : Fin (n+1)) (y : Fin n → ℝ) :
    let μ := profileMass y
    openPathMassNeighborhood μ i/(∏ b,μ b)*kernelPathBondMassProduct μ=
      growingDensityPinnedMassFactor i y := by
  intro μ
  have hi : openPathMassLogIncrements μ=y := pathLogMassIncrements_pinnedProfileMass y
  have h := openPathVertexRatio_eq_massNeighborhood μ (profileMass_pos y) i
  rw [hi] at h
  rw [growingDensityPinnedMassFactor,growingDensityPinnedMassExponent_eq_rootMassTilt,h]
  exact growingDensityKernelPathMassFactor_eq_rootTilt μ (profileMass_pos y) _ _

def markScale (W n : ℕ) (z : ℂ) :=
  ((3*W:ℝ)^Fintype.card (Site W (n+1)))⁻¹*kernelReferenceConstant W n (‖z‖^2)

theorem markScale_pos (hW : 0<W) (n : ℕ) (z : ℂ) : 0<markScale W n z :=
  mul_pos (by positivity) (kernelReferenceConstant_pos hW n _)

theorem normalized_mark (hW : 2≤k+1) (hn : 0<n) (i : Fin (n+1)) (z : ℂ) (y : Fin n → ℝ) :
    (normalization (k+1) (profileMass y))⁻¹*markedFunction k i z y=
      markScale (k+1) n z * ∑ j : Fin (k+1),
        growingDensityPinnedBranchPrefactor (k+1) i (decide ((0:Fin (k+1))≠j)) (‖z‖^2) y := by
  rw [markedFunction,marked_moment_sum hn,Complex.re_ofReal_mul,Complex.re_sum,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [determinantMoment_openArbitraryRetained_eq_rootRawBranch (Nat.succ_pos k) _ _ _ _ _
    (profileMass_pos y),show pathLogMassIncrements (profileMass y)=y from
      pathLogMassIncrements_pinnedProfileMass y,growingDensityPinnedRawBranchSum_eq_reference hW]
  rw [growingDensityPinnedBranchPrefactor,← profile_factor,normalization,markScale]
  simp only [mul_inv_rev,div_eq_mul_inv]
  ring

def branchLog (W : ℕ) (i : Fin (n+1)) (b : Bool) (z : ℂ) (y : Fin n → ℝ) :=
  Real.log (growingDensityPinnedBranchPrefactor W i b (‖z‖^2) y)

def branchWeight (W : ℕ) (i : Fin (n+1)) (z : ℂ) (b : Bool) :=
  openPathGibbsWeight (fun _ ↦ ‖z‖^2) W (branchLog W i b z)

theorem mark_branches (hW : 2≤k+1) (hn : 0<n) (hδ : 0<δ) (hz : z∈bulk δ)
    (hw : 12≤δ*((k+1:ℕ):ℝ)) (i : Fin (n+1)) (y : Fin n → ℝ) :
    commonWeight (k+1) z y * ENNReal.ofReal (markedFunction k i z y)=
      ENNReal.ofReal (openFullActionConstant (k+1) (n+1) z*markScale (k+1) n z)*
        ∑ j : Fin (k+1),branchWeight (k+1) i z (decide ((0:Fin (k+1))≠j)) y := by
  have hC := openFullActionConstant_pos (Nat.succ_pos k) (n+1) z
  have hM := markScale_pos (Nat.succ_pos k) n z
  have hN := normalization_pos (Nat.succ_pos k) (profileMass_pos y)
  have hp := fun b ↦ growingDensityPinnedBranchPrefactor_pos hW i b (sq_nonneg ‖z‖) hδ hz hw y
  rw [commonWeight,mul_assoc,← ENNReal.ofReal_inv_of_pos hN,
    ← ENNReal.ofReal_mul (by positivity),normalized_mark hW hn,ENNReal.ofReal_mul hM.le,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ (hp _).le),ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_mul hC.le,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [branchWeight,openPathGibbsWeight,Real.exp_add,branchLog,Real.exp_log (hp _),
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  ac_rfl

end NHBandPoisson.RevisedOpen
