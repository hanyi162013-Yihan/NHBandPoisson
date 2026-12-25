module

public import NHBandPoisson.GrowingDensityKernelGammaShare
public import NHBandPoisson.GrowingDensityPinScoreMargin
public import NHBandPoisson.GrowingDensityBetaResponse
public import NHBandPoisson.KernelThetaDensity

/-! The two actual determinant branches with their exact missing-direction
tilt, before expanding the branch moments into allocation tables. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

theorem growingDensity_openKernelEnergyCoefficient_eq {W n : ℕ} (q θ : ℝ)
    (i : Site W (n+1)) :
    openKernelEnergyCoefficient q θ i = growingDensityPinEnergyCoefficient i.1 q θ := by
  funext j
  simp only [openKernelEnergyCoefficient, growingDensityPinEnergyCoefficient, mul_comm (1-θ) q]

theorem growingDensity_openKernelThetaConstant_eq {W n : ℕ} (z : ℂ)
    (i : Site W (n+1)) (θ : ℝ) :
    openKernelThetaConstant z i θ = openKernelThetaConstant z i 0*Real.exp ((W:ℝ)*θ*‖z‖^2) := by
  let q := ‖z‖^2
  have hSum (u : ℝ) : (∑ b, openKernelEnergyCoefficient q u i b) = (∑ b : Fin (n+1), q)-u*q := by
    have h : (∑ b, (openKernelEnergyCoefficient q u i b-q)) = -u*q := by
      rw [Finset.sum_eq_single i.1]
      · simp only [openKernelEnergyCoefficient, ite_true]
        ring
      · intro b _ hb
        simp [openKernelEnergyCoefficient, hb]
      · simp
    rw [Finset.sum_sub_distrib] at h
    linarith only [h]
  unfold openKernelThetaConstant
  dsimp only
  change _ * Real.exp (-(W:ℝ)*(∑ b, openKernelEnergyCoefficient q θ i b)) =
    _ * Real.exp (-(W:ℝ)*(∑ b, openKernelEnergyCoefficient q 0 i b))*Real.exp ((W:ℝ)*θ*q)
  rw [hSum θ, hSum 0, zero_mul, sub_zero]
  have hExp : Real.exp (-(W:ℝ)*((∑ b : Fin (n+1), q)-θ*q)) =
      Real.exp (-(W:ℝ)*(∑ b : Fin (n+1), q))*Real.exp ((W:ℝ)*θ*q) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hExp, ← mul_assoc]

def growingDensityPinAlignedCofactor (k : ℕ) {n : ℕ} (z : ℂ) (r : Fin (n+1))
    (y : Fin n → ℝ) (A : BandMatrix (k+1) (n+1)) (d : Fin (k+1)) : ℂ :=
  kernelAnchoredRowCofactor (openKernelFullResidual (alignedPathVector k y) (shiftedBandMatrix A z)) (r,0) d

theorem continuous_growingDensityPinAlignedCofactor (k : ℕ) {n : ℕ} (z : ℂ)
    (r : Fin (n+1)) (y : Fin n → ℝ) : Continuous (growingDensityPinAlignedCofactor k z r y) := by
  apply continuous_pi
  intro d
  exact (continuous_adjugate_apply ((r,0) : Site (k+1) (n+1)) (r,d)).comp
    ((continuous_openKernelFullResidual _).comp (continuous_shiftedBandMatrix z))

def growingDensityPinAlignedCofactorMix (k : ℕ) {n : ℕ} (z : ℂ) (r : Fin (n+1))
    (y : Fin n → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  let a := growingDensityPinAlignedCofactor k z r y
  ENNReal.ofReal θ*(∫⁻ A, ENNReal.ofReal (‖a A 0‖^2) ∂openMatrixLaw (k+1) (n+1))+
    ((k:ℝ≥0∞)⁻¹*ENNReal.ofReal (1-θ))*
      ∫⁻ A, ENNReal.ofReal (∑ d : Fin k, ‖a A d.succ‖^2) ∂openMatrixLaw (k+1) (n+1)

set_option maxHeartbeats 1600000 in
theorem lintegral_growingDensityPin_theta_integrand (k : ℕ) {n : ℕ} (z : ℂ) (r : Fin (n+1))
    (y : Fin n → ℝ) {F : (Fin n → ℝ) × ℝ → ℝ≥0∞} (hF : Measurable F) :
    let i : Site (k+1) (n+1) := (r,0)
    let q := ‖z‖^2
    let w : ℝ := ((k+1:ℕ):ℝ)
    let t := growingDensityIncrementTilt r q y
    pinnedGammaProfileDensity k n (openPathCumulativeLog y)*
      (∫⁻ o, openKernelProjectedWeight z i o (alignedPathVector k y)*F (y,‖o 0‖^2)
        ∂kernelSphereLaw (Fin (k+1))) =
    (kernelGammaNormalization k n*ENNReal.ofReal (openKernelThetaConstant z i 0 *
        openPathVertexRatio y r * Real.exp (-w*openPathPotential (fun _ ↦ q) y)))*
      ∫⁻ θ, (ENNReal.ofReal (Real.exp (w*θ*t))*F (y,θ))*
        growingDensityPinAlignedCofactorMix k z r y θ ∂kernelThetaLaw k := by
  intro i q w t
  let ρ := kernelSphereLaw (Fin (k+1))
  let μ := pinnedProfileMass (openPathCumulativeLog y)
  let v := alignedPathVector k y
  let P (o : Fin (k+1) → ℂ) := openKernelProjectedWeight z i o v
  let g (θ : ℝ) := ENNReal.ofReal (Real.exp (w*θ*t))*F (y,θ)
  let a := growingDensityPinAlignedCofactor k z r y
  let C := kernelGammaNormalization k n*ENNReal.ofReal (openKernelThetaConstant z i 0 *
    openPathVertexRatio y r * Real.exp (-w*openPathPotential (fun _ ↦ q) y))
  have hP : Measurable P := by
    change Measurable ((fun p : (Fin (k+1) → ℂ) × BandVector (k+1) (n+1) ↦
      openKernelProjectedWeight z i p.1 p.2) ∘ (fun o ↦ (o,v)))
    exact (measurable_openKernelProjectedWeight_joint z i).comp (measurable_id.prodMk measurable_const)
  have hMark : Measurable (fun o : Fin (k+1) → ℂ ↦ F (y,‖o 0‖^2)) :=
    hF.comp (measurable_const.prodMk (by fun_prop))
  have hg : Measurable g := by
    have hExp : Measurable (fun θ ↦ ENNReal.ofReal (Real.exp (w*θ*t))) := by fun_prop
    exact hExp.mul (hF.comp (measurable_const.prodMk measurable_id))
  have hμ (b : Fin (n+1)) : 0 < μ b := pinnedProfileMass_pos_of_log _ b
  have hMass : blockMass v = μ := funext fun b ↦ blockMass_alignedVector _ _ _ (hμ b).le
  have hRatio : openKernelNeighborMass v r/μ r = openPathVertexRatio y r := by
    rw [← hMass,openKernelNeighborMass_div_eq_openPathVertexRatio v (fun b ↦ by rw [hMass]; exact hμ b),
      hMass,pathLogMassIncrements_pinnedProfileMass]
  have hEnergy (θ : ℝ) : openKernelEnergyWithOmission q θ i v =
      openPathPotential (fun _ ↦ q) y-θ*t+θ*q := by
    rw [openKernelEnergyWithOmission_eq_openPathPotential _ _ i v (fun b ↦ by rw [hMass]; exact hμ b),
      hMass, pathLogMassIncrements_pinnedProfileMass, growingDensity_openKernelEnergyCoefficient_eq,
      growingDensityPinPotential_eq]
  have hPoint : ∀ᵐ o ∂ρ, pinnedGammaProfileDensity k n (openPathCumulativeLog y)*
      (P o*F (y,‖o 0‖^2)) = C*(g (‖o 0‖^2)*
        ∫⁻ A, ENNReal.ofReal (‖∑ j, a A j*o j‖^2) ∂openMatrixLaw (k+1) (n+1)) := by
    filter_upwards [ae_kernelSphereLaw_length_eq_one (I:=Fin (k+1))] with o ho
    rw [← mul_assoc]
    change pinnedGammaProfileDensity k n (openPathCumulativeLog y)*
      openKernelProjectedWeight z i o (alignedVector i.2 μ)*F (y,‖o 0‖^2) = _
    rw [growingDensity_pinnedGammaProfileDensity_mul_projectedWeight z i _ o ho]
    change (kernelGammaNormalization k n*ENNReal.ofReal (openKernelThetaConstant z i (‖o 0‖^2)*
      (openKernelNeighborMass v r/μ r)*Real.exp (-w*openKernelEnergyWithOmission q (‖o 0‖^2) i v)))*
      (∫⁻ A, ENNReal.ofReal (‖∑ j, a A j*o j‖^2) ∂openMatrixLaw (k+1) (n+1))*F (y,‖o 0‖^2) = _
    rw [hRatio, hEnergy, growingDensity_openKernelThetaConstant_eq]
    have hExp (θ : ℝ) : Real.exp (w*θ*q)*Real.exp (-w*(openPathPotential (fun _ ↦ q) y-θ*t+θ*q)) =
        Real.exp (-w*openPathPotential (fun _ ↦ q) y)*Real.exp (w*θ*t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    change _ = _
    rw [show openKernelThetaConstant z i 0*Real.exp (w*‖o 0‖^2*q)*openPathVertexRatio y r*
          Real.exp (-w*(openPathPotential (fun _ ↦ q) y-‖o 0‖^2*t+‖o 0‖^2*q)) =
        (openKernelThetaConstant z i 0*openPathVertexRatio y r)*
          (Real.exp (w*‖o 0‖^2*q)*Real.exp (-w*(openPathPotential (fun _ ↦ q) y-‖o 0‖^2*t+‖o 0‖^2*q))) by ring,
      hExp, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg
        (mul_nonneg (by unfold openKernelThetaConstant; positivity) (openPathVertexRatio_pos _ _).le)
        (Real.exp_nonneg _))]
    unfold C g
    ac_rfl
  have hA := (continuous_growingDensityPinAlignedCofactor k z r y).measurable
  have hJ : Measurable (fun p : (Fin (k+1) → ℂ) × BandMatrix (k+1) (n+1) ↦
      ENNReal.ofReal (‖∑ j, a p.2 j*p.1 j‖^2)) := by
    apply ENNReal.measurable_ofReal.comp
    refine (Finset.measurable_sum _ fun j _ ↦ ?_).norm.pow_const 2
    exact (((measurable_pi_apply j).comp hA).comp measurable_snd).mul
      ((measurable_pi_apply j).comp measurable_fst)
  change pinnedGammaProfileDensity k n (openPathCumulativeLog y)*
    (∫⁻ o, P o*F (y,‖o 0‖^2) ∂ρ) = _
  have hL : Measurable (fun o : Fin (k+1) → ℂ ↦ P o*F (y,‖o 0‖^2)) := hP.mul hMark
  have hR : Measurable (fun o : Fin (k+1) → ℂ ↦ g (‖o 0‖^2)*
      ∫⁻ A, ENNReal.ofReal (‖∑ j, a A j*o j‖^2) ∂openMatrixLaw (k+1) (n+1)) :=
    (hg.comp (by fun_prop)).mul hJ.lintegral_prod_right'
  rw [← lintegral_const_mul _ hL, lintegral_congr_ae hPoint, lintegral_const_mul _ hR]
  exact congrArg (C * ·) (lintegral_kernelTheta_cofactor_expectation (openMatrixLaw (k+1) (n+1)) g hg hA)

/-- The actual joint increment and share law at a central row has the
tilted Beta density times the two pinned determinant moments. -/
theorem lintegral_growingDensityOpenPinnedKernel_beta_share (k : ℕ) {n : ℕ}
    (z : ℂ) (r : Fin (n+1)) {F : (Fin n → ℝ) × ℝ → ℝ≥0∞} (hF : Measurable F) :
    let i : Site (k+2) (n+1) := (r,0)
    let q := ‖z‖^2
    let w : ℝ := ((k+2:ℕ):ℝ)
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
      (∫⁻ A, F (openKernelLogMassIncrements (pinnedRowCandidate A z i),
        growingDensityPinShare (pinnedRowCandidate A z i) i) ∂openMatrixLaw (k+2) (n+1)) =
      ∫⁻ y, (kernelGammaNormalization (k+1) n*ENNReal.ofReal (openKernelThetaConstant z i 0*
        openPathVertexRatio y r*Real.exp (-w*openPathPotential (fun _ ↦ q) y)))*
        ∫⁻ θ in Ioo (0:ℝ) 1, ENNReal.ofReal (growingDensityPinBeta k θ)*
          ((ENNReal.ofReal (Real.exp (w*θ*growingDensityIncrementTilt r q y))*F (y,θ))*
            growingDensityPinAlignedCofactorMix (k+1) z r y θ) := by
  intro i q w
  refine (lintegral_growingDensityOpenPinnedKernel_gamma_share z i 0 hF).trans ?_
  apply lintegral_congr
  intro y
  have h := lintegral_growingDensityPin_theta_integrand (k+1) z r y hF
  let g (θ : ℝ) := (ENNReal.ofReal (Real.exp (w*θ*growingDensityIncrementTilt r q y))*F (y,θ))*
    growingDensityPinAlignedCofactorMix (k+1) z r y θ
  have hExp : Measurable (fun θ ↦ ENNReal.ofReal (Real.exp (w*θ*growingDensityIncrementTilt r q y))) := by
    fun_prop
  have hMix : Measurable (growingDensityPinAlignedCofactorMix (k+1) z r y) := by
    unfold growingDensityPinAlignedCofactorMix
    dsimp only
    fun_prop
  have hg : Measurable g := (hExp.mul (hF.comp (measurable_const.prodMk measurable_id))).mul hMix
  refine h.trans ?_
  change _ * (∫⁻ θ, g θ ∂kernelThetaLaw (k+1)) = _
  rw [lintegral_kernelTheta_density k hg]
  congr 1
  apply lintegral_congr
  intro θ
  dsimp only [growingDensityPinBeta]
  rw [Nat.cast_add, Nat.cast_one]

theorem growingDensityPinTilt_eq_incrementTilt {W n : ℕ} (z : ℂ) (v : BandVector W (n+1))
    (i : Site W (n+1)) (hMass : ∀ b, 0 < blockMass v b) :
    growingDensityPinTilt z v i = growingDensityIncrementTilt i.1 (‖z‖^2) (openKernelLogMassIncrements v) := by
  have hLogs : openKernelLogMassIncrements v = pathLogMassIncrements (blockMass v) := by
    funext j
    unfold openKernelLogMassIncrements pathLogMassIncrements
    exact Real.log_div (hMass _).ne' (hMass _).ne'
  unfold growingDensityPinTilt growingDensityIncrementTilt
  rw [openKernelNeighborMass_div_eq_openPathVertexRatio v hMass i.1, hLogs]

end NHBandPoisson
