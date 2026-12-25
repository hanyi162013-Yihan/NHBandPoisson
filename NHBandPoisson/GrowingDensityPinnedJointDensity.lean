module

public import NHBandPoisson.GrowingDensityPinnedCofactorUnits

/-! The joint pin law in the explicit allocation and Beta variables. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

def growingDensityPinnedJointWeight (k : ℕ) {n : ℕ} (r : Fin (n+1)) (q : ℝ)
    (y : Fin n → ℝ) (u : ℝ) : ℝ≥0∞ :=
  let w : ℝ := ((k+2:ℕ):ℝ)
  ENNReal.ofReal (growingDensityPinBeta k u)*
    ENNReal.ofReal (Real.exp (-w*openPathPotential (fun _ ↦ q) y+w*u*growingDensityIncrementTilt r q y))*
    (ENNReal.ofReal u*ENNReal.ofReal (growingDensityPinnedBranchPrefactor (k+2) r false q y)+
      ENNReal.ofReal (1-u)*ENNReal.ofReal (growingDensityPinnedBranchPrefactor (k+2) r true q y))

def growingDensityPinnedJointConstant (k : ℕ) {n : ℕ} (r : Fin (n+1)) (z : ℂ) : ℝ≥0∞ :=
  kernelGammaNormalization (k+1) n*ENNReal.ofReal (openKernelThetaConstant z ((r,0):Site (k+2) (n+1)) 0)*
    ENNReal.ofReal (growingDensityPinCofactorConstant (k+2) n (‖z‖^2))

/-- The measured Gaussian law is the explicit two-branch Gibbs weight
once the normalized determinant expansion is stated in allocation units. -/
theorem lintegral_growingDensityOpenPinnedKernel_jointWeight_of_rawBranch (k : ℕ) {n : ℕ}
    (z : ℂ) (r : Fin (n+1)) {F : (Fin n → ℝ) × ℝ → ℝ≥0∞} (hF : Measurable F)
    (hRaw : ∀ (y : Fin n → ℝ) (d : Fin (k+2)),
      let μ := pinnedProfileMass (openPathCumulativeLog y)
      let R (A : BandMatrix (k+2) (n+1)) := openKernelFullResidual (alignedPathVector (k+1) y)
        (shiftedBandMatrix A z)
      (∫⁻ A, ENNReal.ofReal (‖kernelAnchoredRowCofactor (R A*growingDensityRootNormalizedBasis r 0 μ)
          (r,0) d‖^2) ∂openMatrixLaw (k+2) (n+1)) =
        ENNReal.ofReal (kernelPathBondMassProduct μ*growingDensityPinnedRawBranchSum (k+2) r
          (decide (d≠0)) (‖z‖^2) y)) :
    let i : Site (k+2) (n+1) := (r,0)
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i))*
      (∫⁻ A, F (openKernelLogMassIncrements (pinnedRowCandidate A z i),
        growingDensityPinShare (pinnedRowCandidate A z i) i) ∂openMatrixLaw (k+2) (n+1)) =
      ∫⁻ y, growingDensityPinnedJointConstant k r z*
        ∫⁻ u in Ioo (0:ℝ) 1, growingDensityPinnedJointWeight k r (‖z‖^2) y u*F (y,u) := by
  intro i
  refine (lintegral_growingDensityOpenPinnedKernel_beta_share k z r hF).trans ?_
  apply lintegral_congr
  intro y
  let q := ‖z‖^2
  let w : ℝ := ((k+2:ℕ):ℝ)
  let D := openPathVertexRatio y r
  let A := openKernelThetaConstant z i 0
  let E := Real.exp (-w*openPathPotential (fun _ ↦ q) y)
  let C := growingDensityPinCofactorConstant (k+2) n q
  let M := growingDensityPinAlignedCofactorMix (k+1) z r y
  let J (u : ℝ) := ENNReal.ofReal (Real.exp (w*u*growingDensityIncrementTilt r q y))
  let B (u : ℝ) := ENNReal.ofReal (growingDensityPinBeta k u)
  have hA : 0 ≤ A := by unfold A openKernelThetaConstant; positivity
  have hD : 0 ≤ D := (openPathVertexRatio_pos _ _).le
  have hC : 0 ≤ C := by unfold C growingDensityPinCofactorConstant kernelReferenceConstant; positivity
  have hLeft : Measurable (fun u : ℝ ↦ B u*((J u*F (y,u))*M u)) := by
    have hB : Measurable B := by unfold B growingDensityPinBeta; fun_prop
    have hJ : Measurable J := by unfold J; fun_prop
    have hM : Measurable M := by unfold M growingDensityPinAlignedCofactorMix; dsimp only; fun_prop
    exact hB.mul ((hJ.mul (hF.comp (measurable_const.prodMk measurable_id))).mul hM)
  have hRight : Measurable (fun u ↦ growingDensityPinnedJointWeight k r q y u*F (y,u)) := by
    have hG : Measurable (growingDensityPinnedJointWeight k r q y) := by
      unfold growingDensityPinnedJointWeight growingDensityPinBeta
      dsimp only
      fun_prop
    exact hG.mul (hF.comp (measurable_const.prodMk measurable_id))
  change (kernelGammaNormalization (k+1) n*ENNReal.ofReal (A*D*E))*
    (∫⁻ u in Ioo (0:ℝ) 1, B u*((J u*F (y,u))*M u)) = _
  rw [← lintegral_const_mul _ hLeft, ← lintegral_const_mul _ hRight]
  apply lintegral_congr
  intro u
  let b (v : Bool) := growingDensityPinnedBranchPrefactor (k+2) r v q y
  let P := ENNReal.ofReal u*ENNReal.ofReal (b false)+ENNReal.ofReal (1-u)*ENNReal.ofReal (b true)
  have hBranch : ENNReal.ofReal D*M u = ENNReal.ofReal C*P := by
    have h := growingDensityPinAlignedCofactorMix_eq_branches_of_rawBranch k z r y u (hRaw y)
    change ENNReal.ofReal D*M u = ENNReal.ofReal u*ENNReal.ofReal (C*b false)+
      ENNReal.ofReal (1-u)*ENNReal.ofReal (C*b true) at h
    simp only [ENNReal.ofReal_mul hC] at h
    unfold P
    simpa only [mul_add,mul_left_comm] using h
  have hE : ENNReal.ofReal E*J u = ENNReal.ofReal
      (Real.exp (-w*openPathPotential (fun _ ↦ q) y+w*u*growingDensityIncrementTilt r q y)) := by
    unfold E J
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  rw [ENNReal.ofReal_mul (mul_nonneg hA hD), ENNReal.ofReal_mul hA]
  calc
    _ = (kernelGammaNormalization (k+1) n*ENNReal.ofReal A)*
        (B u*((ENNReal.ofReal E*J u)*(ENNReal.ofReal D*M u)*F (y,u))) := by ac_rfl
    _ = _ := by
      rw [hE,hBranch]
      change _ = (kernelGammaNormalization (k+1) n*ENNReal.ofReal A*ENNReal.ofReal C)*
        ((B u*ENNReal.ofReal (Real.exp (-w*openPathPotential (fun _ ↦ q) y+
          w*u*growingDensityIncrementTilt r q y))*P)*F (y,u))
      ac_rfl

end NHBandPoisson
