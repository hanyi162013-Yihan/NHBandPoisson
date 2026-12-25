module

public import NHBandPoisson.OpenRightInvariantJacobian
public import NHBandPoisson.OpenRightActionEnergy
public import NHBandPoisson.LogMassIntensity
public import NHBandPoisson.OpenPathIncrementMeasure

/-! The ordinary open path's right-profile intensity, before weighting
the eigenpairs by the spectral mark. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem expectedOpenInvariantJacobian_eq_logProfile (z : ℂ) (a : Fin W)
    (v : BandVector W (n+1)) (hv : ∀ b, 0<blockMass v b) :
    expectedOpenInvariantJacobian z v=
      expectedOpenInvariantJacobian z (alignedVector a (pinnedProfileMass (logMassProfile v))) := by
  let m := blockMass v 0
  let c : ℂ := ((Real.sqrt m:ℂ))⁻¹
  have hm : 0<m := hv 0
  have hs : 0<Real.sqrt m := Real.sqrt_pos.mpr hm
  have hc : c≠0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne')
  have hmass : blockMass (c • v)=pinnedProfileMass (logMassProfile v) := by
    have hcoeff : ‖c‖^2=m⁻¹ := by
      unfold c
      rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,inv_pow,Real.sq_sqrt hm.le]
    funext b
    rw [blockMass_smul,hcoeff]
    refine Fin.cases ?_ (fun j ↦ ?_) b
    · exact inv_mul_cancel₀ hm.ne'
    · simp only [pinnedProfileMass,Fin.cons_succ,logMassProfile,Real.exp_sub,Real.exp_log (hv _),div_eq_mul_inv]
      exact mul_comm _ _
  rw [← expectedOpenInvariantJacobian_smul z hc v,expectedOpenInvariantJacobian_eq_aligned z a (c • v),hmass]

theorem pathLogMassIncrements_eq_chart {v : BandVector W (n+1)} :
    pathLogMassIncrements (blockMass v)=pathLogMassIncrements (pinnedProfileMass (logMassProfile v)) := by
  have hLog (b : Fin (n+1)) : Real.log (blockMass v b)=
      Real.log (pinnedProfileMass (logMassProfile v) b)+Real.log (blockMass v 0) := by
    refine Fin.cases ?_ (fun j ↦ ?_) b
    · simp [pinnedProfileMass]
    · simp only [pinnedProfileMass,Fin.cons_succ,logMassProfile,Real.log_exp]
      ring
  funext j
  simp only [pathLogMassIncrements]
  rw [hLog j.succ,hLog j.castSucc]
  ring

noncomputable def openRightUnmarkedLogWeight (k n : ℕ) (z : ℂ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  let μ := pinnedProfileMass x
  ENNReal.ofReal (openFullActionConstant (k+1) (n+1) z*
      Real.exp (-((k+1:ℕ):ℝ)*openPathPotential (fun _ ↦ ‖z‖^2) (pathLogMassIncrements μ)))*
    expectedOpenInvariantJacobian z (alignedVector (0:Fin (k+1)) μ)

theorem measurable_openRightUnmarkedLogWeight (k n : ℕ) :
    Measurable (fun p : ℂ × (Fin n → ℝ) ↦ openRightUnmarkedLogWeight k n p.1 p.2) := by
  apply Measurable.mul _ (measurable_expectedOpenInvariantJacobian.comp
    (measurable_fst.prodMk (((continuous_alignedVector (0:Fin (k+1))).measurable.comp
      continuous_pinnedProfileMass.measurable).comp measurable_snd)))
  apply ENNReal.measurable_ofReal.comp
  have hM : Measurable (fun x : Fin n → ℝ ↦ pathLogMassIncrements (pinnedProfileMass x)) :=
    measurable_pi_iff.mpr fun j ↦ (Real.measurable_log.comp
      ((continuous_apply j.succ).comp continuous_pinnedProfileMass).measurable).sub
      (Real.measurable_log.comp ((continuous_apply j.castSucc).comp continuous_pinnedProfileMass).measurable)
  apply Measurable.mul
  · unfold openFullActionConstant
    fun_prop
  · have hQ : Measurable (fun p : ℂ × (Fin n → ℝ) ↦
        openPathPotential (fun _ ↦ ‖p.1‖^2) (pathLogMassIncrements (pinnedProfileMass p.2))) := by
      unfold openPathPotential ratioEnergy openPathVertexRatio openPathVertexLeft openPathVertexRight
      apply Finset.measurable_sum
      intro j _
      have hTerm (e : Fin n) := ((measurable_pi_apply e).comp hM).comp
        (measurable_snd : Measurable (Prod.snd : ℂ × (Fin n → ℝ) → Fin n → ℝ))
      have hL : Measurable (fun p : ℂ × (Fin n → ℝ) ↦
          ∑ e : Fin n, if e.succ=j then Real.exp (-pathLogMassIncrements (pinnedProfileMass p.2) e) else 0) := by
        refine Finset.measurable_sum _ fun e _ ↦ ?_
        split
        · exact (hTerm e).neg.exp
        · exact measurable_const
      have hR : Measurable (fun p : ℂ × (Fin n → ℝ) ↦
          ∑ e : Fin n, if e.castSucc=j then Real.exp (pathLogMassIncrements (pinnedProfileMass p.2) e) else 0) := by
        refine Finset.measurable_sum _ fun e _ ↦ ?_
        split
        · exact (hTerm e).exp
        · exact measurable_const
      have hV := ((measurable_const (a := (1:ℝ))).add hL).add hR
      exact (Real.measurable_log.comp (hV.div_const 3)).add
        ((measurable_fst.norm.pow_const 2).mul ((measurable_const.div hV).sub measurable_const))
    exact (hQ.const_mul _).exp

set_option maxHeartbeats 1000000 in
theorem openProjectiveWeight_expectedJacobian_eq_logWeight (k n : ℕ)
    (i : Site (k+1) (n+1)) (x : BandVector (k+1) (n+1)) (hx : x∈pinnedDomain i) :
    openProjectiveActionWeight (pinnedVector i x) (x i) * expectedOpenPinnedSquaredJacobian i x=
      (∏ a, (ENNReal.ofReal (blockMass (pinnedVector i x) a^(k+1)))⁻¹)*
        openRightUnmarkedLogWeight k n (x i) (logMassProfile (pinnedVector i x)) := by
  let v := pinnedVector i x
  let z := x i
  have hW : 0<k+1 := by omega
  have hμ := blockMass_pos_of_coords_ne_zero hW v hx
  change openProjectiveActionWeight v z*expectedOpenPinnedSquaredJacobian i x=
    (∏ a, (ENNReal.ofReal (blockMass v a^(k+1)))⁻¹)*openRightUnmarkedLogWeight k n z (logMassProfile v)
  rw [openProjectiveActionWeight_eq_fullRaw hW z v hx,
    expectedOpenPinnedSquaredJacobian_eq_invariant i hx,
    expectedOpenInvariantJacobian_eq_logProfile z 0 v hμ,
    openFullRawActionDensity_eq_gibbs hW z v hμ,pathLogMassIncrements_eq_chart]
  have hC : 0≤openFullActionConstant (k+1) (n+1) z := (openFullActionConstant_pos hW _ _).le
  have hProd : (∏ a, (blockMass v a)⁻¹^(k+1)) =
      ∏ a, (blockMass v a^(k+1))⁻¹ :=
    Finset.prod_congr rfl fun a _ ↦ inv_pow _ _
  rw [hProd,ENNReal.ofReal_mul (mul_nonneg hC (Finset.prod_nonneg fun a _ ↦
      inv_nonneg.mpr (pow_nonneg (hμ a).le _))),
    ENNReal.ofReal_mul hC,ENNReal.ofReal_prod_of_nonneg (fun a _ ↦ inv_nonneg.mpr (pow_nonneg (hμ a).le _))]
  simp_rw [ENNReal.ofReal_inv_of_pos (pow_pos (hμ _) _)]
  dsimp only [openRightUnmarkedLogWeight]
  rw [ENNReal.ofReal_mul hC]
  ac_rfl

set_option maxHeartbeats 1200000 in

theorem lintegral_open_pinnedRight_logProfile (k n : ℕ)
    {F : ℂ × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let i : Site (k+1) (n+1) := (0,0)
    (∫⁻ A, ∑ j : Fin (Fintype.card (Site (k+1) (n+1))),
      F (orderedEigenvalues A j,logMassProfile (pinnedVector i
        (pinnedCoordinates i (indexedRightEigenpair j A)))) ∂openMatrixLaw (k+1) (n+1)) =
      pinnedChartMassConstantWidth k n * ∫⁻ z, ∫⁻ x, openRightUnmarkedLogWeight k n z x*F (z,x) := by
  let i : Site (k+1) (n+1) := (0,0)
  let G (x : BandVector (k+1) (n+1)) := F (x i,logMassProfile (pinnedVector i x))
  let H (p : ℂ × (Fin n → ℝ)) := openRightUnmarkedLogWeight k n p.1 p.2*F p
  have hG : Measurable G := hF.comp ((measurable_pi_apply i).prodMk
    (measurable_logMassProfile.comp (continuous_pinnedVector i).measurable))
  have hH : Measurable H := (measurable_openRightUnmarkedLogWeight k n).mul hF
  have hW : 0<k+1 := by omega
  have hChart := lintegral_open_matrixMarkedPinnedDensity hW i (H := fun p ↦ G p.2)
    (hG.comp measurable_snd)
  simp only [G,pinnedCoordinates_at_pin,indexedRightEigenpair] at hChart
  have hPoint (x : BandVector (k+1) (n+1)) (hx : x∈pinnedDomain i) :
      (∫⁻ b, pinnedIntensityWeight (assembleOpenOffDiagonal b) i x*G x
        ∂offDiagonalLaw (k+1) (n+1))=
      (∏ a, (ENNReal.ofReal (blockMass (pinnedVector i x) a^(k+1)))⁻¹)*
        H (x i,logMassProfile (pinnedVector i x)) := by
    let F₀ (b : OffDiagonalEntry (k+1) (n+1) → ℂ) := pinnedIntensityWeight (assembleOpenOffDiagonal b) i x
    let T (b : OffDiagonalEntry (k+1) (n+1) → ℂ) := (assembleOpenOffDiagonal b,x)
    have hT : Measurable T := (continuous_assembleOpenOffDiagonal (k+1) (n+1)).measurable.prodMk measurable_const
    have hF₀ : Measurable F₀ := by
      change Measurable ((fun p : BandMatrix (k+1) (n+1) × BandVector (k+1) (n+1) ↦
        pinnedIntensityWeight p.1 i p.2) ∘ T)
      exact (measurable_pinnedIntensityWeight i).comp hT
    change (∫⁻ b, F₀ b*G x ∂offDiagonalLaw (k+1) (n+1))=_
    rw [lintegral_mul_const _ hF₀]
    have hEq : (∫⁻ b, F₀ b ∂offDiagonalLaw (k+1) (n+1)) =
        openProjectiveActionWeight (pinnedVector i x) (x i)*expectedOpenPinnedSquaredJacobian i x :=
      openPinnedIntensityWeight_eq_gaussianRegression hW i hx
    rw [hEq,openProjectiveWeight_expectedJacobian_eq_logWeight k n i x hx]
    exact mul_assoc _ _ _
  have hCompare' :
      (∫⁻ x in pinnedDomain i, ∫⁻ b, pinnedIntensityWeight (assembleOpenOffDiagonal b) i x*G x
        ∂offDiagonalLaw (k+1) (n+1))=
        ∫⁻ x, (∏ a, (ENNReal.ofReal (blockMass (pinnedVector i x) a^(k+1)))⁻¹)*
          H (x i,logMassProfile (pinnedVector i x)) := by
    rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_pinnedDomain_volume i)]
    exact lintegral_congr_ae ((ae_mem_pinnedDomain_volume i).mono hPoint)
  exact hChart.trans (hCompare'.trans (lintegral_pinnedProfile_weighted_volume_width k n hH))

end NHBandPoisson
