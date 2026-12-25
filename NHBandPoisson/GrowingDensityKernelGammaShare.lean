module

public import NHBandPoisson.GrowingDensityKernelJointShare
public import NHBandPoisson.OpenKernelIncrementDensity

/-! Change from the isotropic sphere and Gaussian block masses to the
independent log increments while retaining the pinned share. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

theorem growingDensity_pinnedGammaProfileDensity_mul_projectedWeight {k n : ℕ}
    (z : ℂ) (i : Site (k+1) (n+1)) (x : Fin n → ℝ)
    (o : Fin (k+1) → ℂ) (ho : directionLengthSq o = 1) :
    let μ := pinnedProfileMass x
    let v := alignedVector i.2 μ
    let θ := ‖o i.2‖^2
    pinnedGammaProfileDensity k n x * openKernelProjectedWeight z i o v =
      kernelGammaNormalization k n *
        ENNReal.ofReal (openKernelThetaConstant z i θ * (openKernelNeighborMass v i.1 / μ i.1) *
          Real.exp (-((k+1 : ℕ) : ℝ) * openKernelEnergyWithOmission (‖z‖^2) θ i v)) *
        ∫⁻ A, ENNReal.ofReal (‖∑ d, kernelAnchoredRowCofactor
          (openKernelFullResidual v (shiftedBandMatrix A z)) i d * o d‖^2) ∂openMatrixLaw (k+1) (n+1) := by
  let W := k+1
  let m := W*(n+1)
  let μ := pinnedProfileMass x
  let v := alignedVector i.2 μ
  let θ := ‖o i.2‖^2
  let D := ∑ b, μ b
  let P := ∏ b, (μ b)^W
  let Q := ∏ b, (μ b)⁻¹^W
  let C := openKernelThetaConstant z i θ
  let S := openKernelNeighborMass v i.1
  let E := Real.exp (-(W : ℝ)*openKernelEnergyWithOmission (‖z‖^2) θ i v)
  let J := ∫⁻ A, ENNReal.ofReal (‖∑ d, kernelAnchoredRowCofactor
    (openKernelFullResidual v (shiftedBandMatrix A z)) i d * o d‖^2) ∂openMatrixLaw W (n+1)
  let G := kernelGammaNormalization k n
  have hW : 0 < W := Nat.succ_pos k
  have hμ (b : Fin (n+1)) : 0 < μ b := pinnedProfileMass_pos_of_log x b
  have hD : 0 < D := Finset.sum_pos (fun b _ ↦ hμ b) Finset.univ_nonempty
  have hP : 0 < P := Finset.prod_pos fun b _ ↦ pow_pos (hμ b) W
  have hQ : 0 ≤ Q := Finset.prod_nonneg fun b _ ↦ pow_nonneg (inv_nonneg.mpr (hμ b).le) W
  have hC : 0 ≤ C := by unfold C openKernelThetaConstant; positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hcard : Fintype.card (DeletedSite i) = m-1 := by
    simp [DeletedSite,Fintype.card_subtype_compl,m,W,Nat.mul_comm]
  have hm : 0 < m := Nat.mul_pos hW (Nat.succ_pos n)
  have hDcancel : D⁻¹^m * D^(m-1) * D = 1 := by
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hm,← mul_pow,inv_mul_cancel₀ hD.ne',one_pow]
  have hPQ : P * Q = 1 := by
    unfold P Q
    simp_rw [inv_pow,Finset.prod_inv_distrib]
    exact mul_inv_cancel₀ hP.ne'
  have hg : pinnedGammaProfileDensity k n x = G * ENNReal.ofReal (P*D⁻¹^m) := by
    unfold pinnedGammaProfileDensity
    rw [exp_sum_logProfile_eq_prod_mass_pow x W]
    rfl
  have hp : openKernelProjectedWeight z i o v =
      ENNReal.ofReal (D^(m-1)) * ENNReal.ofReal (C*(S*Q)*E) *
        (ENNReal.ofReal (D / μ i.1)*J) := by
    unfold openKernelProjectedWeight
    rw [directionLengthSq_alignedVector _ _ (fun b ↦ (hμ b).le), hcard,
      openKernelProjectedActionDensity_eq_alignedEnergy hW z i o μ hμ,
      openKernelProjectedGramWeight_eq_alignedCofactors z i o ho μ hμ]
  change pinnedGammaProfileDensity k n x * openKernelProjectedWeight z i o v =
    G * ENNReal.ofReal (C*(S/μ i.1)*E) * J
  rw [hg,hp]
  calc
    _ = G * (ENNReal.ofReal (P*D⁻¹^m) * ENNReal.ofReal (D^(m-1)) *
        ENNReal.ofReal (C*(S*Q)*E) * ENNReal.ofReal (D/μ i.1)) * J := by ac_rfl
    _ = G * ENNReal.ofReal ((P*D⁻¹^m) * D^(m-1) * (C*(S*Q)*E) * (D/μ i.1)) * J := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hP.le (pow_nonneg (inv_nonneg.mpr hD.le) _)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (P*D⁻¹^m)*D^(m-1)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (P*D⁻¹^m)*D^(m-1)*(C*(S*Q)*E))]
    _ = _ := by
      have he : (P*D⁻¹^m) * D^(m-1) * (C*(S*Q)*E) * (D/μ i.1) = C*(S/μ i.1)*E := by
        calc
          _ = (P*Q) * (D⁻¹^m * D^(m-1)*D) * (C*(S/μ i.1)*E) := by ring
          _ = _ := by rw [hPQ,hDcancel,one_mul,one_mul]
      rw [he]

theorem lintegral_growingDensityOpenPinnedKernel_gamma_share {k n : ℕ}
    (z : ℂ) (i : Site (k+1) (n+1)) (e : Fin (k+1))
    {F : (Fin n → ℝ) × ℝ → ℝ≥0∞} (hF : Measurable F) :
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
      (∫⁻ A, F (openKernelLogMassIncrements (pinnedRowCandidate A z i),
        growingDensityPinShare (pinnedRowCandidate A z i) i) ∂openMatrixLaw (k+1) (n+1)) =
      ∫⁻ y, pinnedGammaProfileDensity k n (openPathCumulativeLog y)*
        (∫⁻ o, openKernelProjectedWeight z i o (alignedVector e (pinnedProfileMass (openPathCumulativeLog y)))*
          F (y,‖o e‖^2) ∂kernelSphereLaw (Fin (k+1))) := by
  let P := (Fin (n+1) → ℝ) × (Fin (k+1) → ℂ)
  let A (p : P) := alignedVector e p.1
  let G₀ (p : P) := openKernelProjectedWeight z i p.2 (A p)*F (openKernelLogMassIncrements (A p),‖p.2 e‖^2)
  let G (μ : Fin (n+1) → ℝ) := ∫⁻ o, G₀ (μ,o) ∂kernelSphereLaw (Fin (k+1))
  have hA : Measurable A := (continuous_alignedVector e).measurable.comp measurable_fst
  have ho : Measurable (fun p : P ↦ ‖p.2 e‖^2) := ((measurable_pi_apply e).comp measurable_snd).norm.pow_const 2
  have hG₀ : Measurable G₀ :=
    ((measurable_openKernelProjectedWeight_joint z i).comp (measurable_snd.prodMk hA)).mul
      (hF.comp (((measurable_openKernelLogMassIncrements _ _).comp hA).prodMk ho))
  have hG : Measurable G := hG₀.lintegral_prod_right'
  have hb : Measurable (blockMass (W := k+1) (ℓ := n+1)) :=
    measurable_pi_iff.mpr fun b ↦ (continuous_blockMass b).measurable
  have hMassScale (s : ℝ) (hs : 0 < s) (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) :
      G (s • μ) = G μ := by
    unfold G
    apply lintegral_congr_ae
    let : Nonempty (Fin (k+1)) := ⟨e⟩
    filter_upwards [ae_kernelSphereLaw_length_eq_one (I := Fin (k+1))] with o hO
    have hc : (↑(Real.sqrt s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
    have hV (b : Fin (n+1)) : 0 < blockMass (alignedVector e μ) b := by
      rw [blockMass_alignedVector e μ b (hμ b).le]
      exact hμ b
    dsimp only [G₀,A]
    rw [alignedVector_smul_mass e hs.le μ, openKernelLogMassIncrements_smul _ hc,
      openKernelProjectedWeight_smul_of_unit (by omega) z i o hO _ hV hc]
  have hDensity : Measurable (fun x : Fin n → ℝ ↦ pinnedGammaProfileDensity k n x * G (pinnedProfileMass x)) :=
    (measurable_pinnedGammaProfileDensity k n).mul (hG.comp continuous_pinnedProfileMass.measurable)
  refine (lintegral_growingDensityOpenPinnedKernel_increments_share (by omega) z i e hF).trans ?_
  change (∫⁻ v, G (blockMass v) ∂Measure.pi (fun _ : Site (k+1) (n+1) ↦ circularGaussian (1/2))) = _
  rw [← lintegral_map hG hb, standardGaussianBlockMasses_map]
  refine (lintegral_pinnedGammaProfile k n hG hMassScale).trans
    (((measurePreserving_openPathCumulativeLog n).lintegral_comp hDensity).symm.trans ?_)
  apply lintegral_congr
  intro y
  have hm : openKernelLogMassIncrements (alignedVector e (pinnedProfileMass (openPathCumulativeLog y))) = y := by
    funext j
    unfold openKernelLogMassIncrements
    let μ := pinnedProfileMass (openPathCumulativeLog y)
    have hμ (b : Fin (n+1)) := pinnedProfileMass_pos_of_log (openPathCumulativeLog y) b
    change Real.log (blockMass (alignedVector e μ) j.succ / blockMass (alignedVector e μ) j.castSucc) = y j
    rw [blockMass_alignedVector _ _ _ (hμ _).le, blockMass_alignedVector _ _ _ (hμ _).le,
      Real.log_div (hμ _).ne' (hμ _).ne']
    exact congrFun (pathLogMassIncrements_pinnedProfileMass y) j
  dsimp only [G,G₀,A]
  simp only [hm]

end NHBandPoisson
