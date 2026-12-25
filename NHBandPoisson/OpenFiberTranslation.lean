module

public import NHBandPoisson.OpenProjectiveKacRice
public import NHBandPoisson.OpenKernelBlockDensity
public import NHBandPoisson.RingFiberTranslation

/-! On an open path, fixing a right line also gives a quadratic
Gaussian spectral cost and an entire conditional determinant. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def openFiberSpectralCost (v : BandVector W ℓ) : ℝ :=
  3*(W:ℝ)*∑ k, blockMass v k/openKernelNeighborMass v k

theorem openFiberSpectralCost_nonneg (v : BandVector W ℓ) : 0≤openFiberSpectralCost v := by
  unfold openFiberSpectralCost openKernelNeighborMass blockMass
  positivity

theorem openFiberSpectralCost_le (v : BandVector W ℓ) :
    openFiberSpectralCost v≤3*((W*ℓ:ℕ):ℝ) := by
  unfold openFiberSpectralCost
  have h (k : Fin ℓ) : blockMass v k/openKernelNeighborMass v k≤1 := by
    have hm : 0≤blockMass v k := by unfold blockMass; positivity
    have hs := blockMass_le_openKernelNeighborMass v k
    by_cases hk : openKernelNeighborMass v k=0
    · simp [hk]
    · exact (div_le_one (lt_of_le_of_ne (hm.trans hs) (Ne.symm hk))).mpr hs
  have hs : (∑ k, blockMass v k/openKernelNeighborMass v k)≤(ℓ:ℝ) := by
    simpa using (Finset.sum_le_sum (fun k _ ↦ h k) :
      (∑ k : Fin ℓ, blockMass v k/openKernelNeighborMass v k)≤∑ _k : Fin ℓ, (1:ℝ))
  rw [Nat.cast_mul]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs (by positivity : 0≤3*(W:ℝ))

theorem measurable_openProjectiveRowCoefficients (r : Site W ℓ) :
    Measurable (fun v : BandVector W ℓ ↦ openProjectiveRowCoefficients v r) := by
  apply measurable_pi_iff.mpr
  intro j
  exact (measurable_pi_apply j.val).div (measurable_pi_apply r)

set_option maxHeartbeats 900000 in
theorem measurable_openProjectiveActionWeight :
    Measurable (fun p : BandVector W ℓ × ℂ ↦ openProjectiveActionWeight p.1 p.2) := by
  let Y := BandVector W ℓ × ℂ
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  let V (r : Site W ℓ) (p : Y) := gaussianRowActionVariance σ (openProjectiveRowCoefficients p.1 r)
  let C (p : Y) := ENNReal.ofReal ((∏ r, ‖p.1 r‖^2)⁻¹)
  let D (p : Y) := ∏ r, circularGaussianDensity (V r p) p.2
  have hV (r : Site W ℓ) : Measurable (V r) := by
    unfold V gaussianRowActionVariance
    apply Finset.measurable_fun_sum
    intro j _
    have hJ : Measurable (fun p : Y ↦ openProjectiveRowCoefficients p.1 r j) :=
      ((measurable_openProjectiveRowCoefficients r).eval (a:=j)).comp measurable_fst
    exact (hJ.nnnorm.pow_const 2).const_mul _
  have hC : Measurable C := by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.inv
    apply Finset.measurable_fun_prod
    intro r _
    have hR : Measurable (fun p : Y ↦ p.1 r) := (measurable_pi_apply r).comp measurable_fst
    exact hR.norm.pow_const 2
  have hD : Measurable D := by
    unfold D
    apply Finset.measurable_fun_prod
    intro r _
    let T (p : Y) : ℝ≥0 × ℂ := (V r p,p.2)
    have hT : Measurable T := (hV r).prodMk measurable_snd
    change Measurable ((fun p : ℝ≥0 × ℂ ↦ circularGaussianDensity p.1 p.2) ∘ T)
    exact measurable_circularGaussianDensity_joint.comp hT
  exact hD.mul hC

theorem measurable_openFiberSpectralCost :
    Measurable (openFiberSpectralCost (W:=W) (ℓ:=ℓ)) := by
  unfold openFiberSpectralCost
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro b _
  apply (continuous_blockMass b).measurable.div
  exact Finset.measurable_fun_sum _ (fun c _ ↦ (continuous_blockMass c.val).measurable)

set_option maxHeartbeats 1000000 in
theorem openProjectiveActionWeight_eq_gaussian_cost (hW : 0<W)
    (v : BandVector W ℓ) (hv : ∀ r, v r≠0) (z : ℂ) :
    openProjectiveActionWeight v z=openProjectiveActionWeight v 0*
      ENNReal.ofReal (Real.exp (-openFiberSpectralCost v*‖z‖^2)) := by
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  let V (r : Site W ℓ) := gaussianRowActionVariance σ (openProjectiveRowCoefficients v r)
  let t (r : Site W ℓ) := ‖v r‖^2/openKernelNeighborMass v r.1
  have hσ : 0<σ := by unfold σ; positivity
  have hV (r : Site W ℓ) : 0<V r := gaussianRowActionVariance_pos hσ
    ⟨openKernelDiagonalLabel r,by rw [openProjectiveRowCoefficients_diag _ _ (hv r)]; exact one_ne_zero⟩
  have hMass (r : Site W ℓ) : 0<openKernelNeighborMass v r.1 :=
    (blockMass_pos_of_coords_ne_zero hW v hv r.1).trans_le (blockMass_le_openKernelNeighborMass v r.1)
  have hVR (r : Site W ℓ) : (V r:ℝ)=(σ:ℝ)*openKernelNeighborMass v r.1/‖v r‖^2 := by
    have h := coe_openKernelRawVariance_eq_neighborMass σ v r
    unfold V gaussianRowActionVariance at *
    simp only [NNReal.coe_mul,NNReal.coe_sum,NNReal.coe_pow,coe_nnnorm,openProjectiveRowCoefficients,norm_div,div_pow] at *
    calc
      _ = (∑ j : OpenKernelActive r, (σ:ℝ)*‖v j.val‖^2)/‖v r‖^2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun _ _ ↦ (mul_div_assoc _ _ _).symm)
      _ = _ := by rw [h]
  have hσR : (σ:ℝ)=(6*(W:ℝ))⁻¹ := by
    unfold σ
    simp only [NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast]
  have hD (r : Site W ℓ) : circularGaussianDensity (V r) z=
      circularGaussianDensity (V r) 0*ENNReal.ofReal (Real.exp (-(3*(W:ℝ))*t r*‖z‖^2)) := by
    rw [circularGaussianDensity_eq_radial (hV r),circularGaussianDensity_eq_radial (hV r)]
    simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),neg_zero,zero_div,Real.exp_zero,mul_one]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [hVR,hσR]
    unfold t
    have hW' : (W:ℝ)≠0 := by exact_mod_cast hW.ne'
    have hv' : ‖v r‖≠0 := norm_ne_zero_iff.mpr (hv r)
    field_simp [(hMass r).ne']
    <;> ring
  have ht : (∑ r, t r)=∑ k, blockMass v k/openKernelNeighborMass v k := by
    rw [Fintype.sum_prod_type]
    unfold t blockMass
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_div]
  have hExp : (∏ r, ENNReal.ofReal (Real.exp (-(3*(W:ℝ))*t r*‖z‖^2)))=
      ENNReal.ofReal (Real.exp (-openFiberSpectralCost v*‖z‖^2)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),← Real.exp_sum]
    congr 2
    simp_rw [← Finset.sum_mul,← Finset.mul_sum,ht,openFiberSpectralCost]
    ring
  unfold openProjectiveActionWeight
  change (∏ r, circularGaussianDensity (V r) z)*_=(∏ r, circularGaussianDensity (V r) 0)*_*_
  simp_rw [hD]
  rw [Finset.prod_mul_distrib,hExp]
  ac_rfl

theorem openProjectiveConditionedMatrix_spectral_affine (v : BandVector W ℓ) (b : OpenKernelRows W ℓ) (z : ℂ) :
    openProjectiveConditionedMatrix v z b =
      openProjectiveConditionedMatrix v 0 b+z • openProjectiveConditionedMatrix v 1 0 := by
  apply Matrix.ext
  intro r j
  by_cases h : OpenAdjacent r.1 j.1
  · let a := openProjectiveRowCoefficients v r
    have hZero : gaussianRowAction a (0 : OpenKernelActive r → ℂ)=0 := by
      simp [gaussianRowAction]
    simp only [openProjectiveConditionedMatrix,assembleOpenKernelRowsFull,dite_eq_left h,
      gaussianRowAtAction,gaussianRowResidual,gaussianRowLift,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_zero,mul_one,add_zero]
    have hZ : gaussianRowAction (openProjectiveRowCoefficients v r) (0:OpenKernelActive r → ℂ)=0 := hZero
    rw [hZ]
    ring
  · simp [openProjectiveConditionedMatrix,assembleOpenKernelRowsFull,h]

theorem differentiable_openProjectiveJacobian (i : Site W ℓ) (x : BandVector W ℓ) (b : OpenKernelRows W ℓ) :
    Differentiable ℂ (fun z : ℂ ↦ openProjectiveJacobian i (Function.update x i z) b) := by
  have hv (z : ℂ) : pinnedVector i (Function.update x i z)=pinnedVector i x := by
    funext j
    by_cases h : j=i <;> simp [pinnedVector,h,Function.update_of_ne]
  let v := pinnedVector i x
  let A := openProjectiveConditionedMatrix v 0 b
  let B := openProjectiveConditionedMatrix v 1 0
  have h (z : ℂ) : openProjectiveJacobian i (Function.update x i z) b=
      (pinnedResidualJacobianMatrix (A+z • B) i (Function.update x i z)).det := by
    unfold openProjectiveJacobian
    rw [Function.update_self,hv,openProjectiveConditionedMatrix_spectral_affine]
  simp_rw [h]
  exact differentiable_det_pinnedResidualJacobian_of_affine i x A B

end NHBandPoisson
