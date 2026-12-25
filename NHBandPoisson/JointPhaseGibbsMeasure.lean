module

public import NHBandPoisson.JointPhaseAngleEnergy
public import NHBandPoisson.JointPhaseRotatedDensity
public import NHBandPoisson.KernelSphereRelativeAngle
public import NHBandPoisson.JointChartVolume

/-! The relative angle density and the aligned Gaussian energy give
the interleaved Gibbs weight with an explicit profile-dependent constant. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius ENNReal NNReal

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def pathPhaseAngleLaw (W : ℕ) : Measure ℂ :=
  volume.withDensity (kernelSphereFirstDensity W)

instance (W : ℕ) : IsProbabilityMeasure (pathPhaseAngleLaw W) := by
  unfold pathPhaseAngleLaw
  rw [← kernelSphereLaw_map_relativeAngle]
  refine (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
  have hm : Measurable (fun p : (Fin (W+2) → ℂ) × (Fin (W+2) → ℂ) ↦
      ∑ i, (starRingEnd ℂ) (p.1 i)*p.2 i) := by
    apply Finset.measurable_sum
    intro i _
    exact (Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp measurable_fst)).mul
      ((measurable_pi_apply i).comp measurable_snd)
  exact hm.aemeasurable

theorem ae_pathPhaseAngleLaw_norm_lt_one (W : ℕ) :
    ∀ᵐ w ∂pathPhaseAngleLaw W, ‖w‖<1 := by
  rw [ae_iff]
  have hS : MeasurableSet {w : ℂ | ¬‖w‖<1} :=
    (measurableSet_lt continuous_norm.measurable measurable_const).compl
  rw [pathPhaseAngleLaw,withDensity_apply _ hS]
  apply setLIntegral_eq_zero hS
  intro w hw
  change ¬‖w‖<1 at hw
  have h : w ∉ Metric.ball (0:ℂ) 1 := by
    simpa only [Metric.mem_ball,dist_zero_right] using hw
  rw [kernelSphereFirstDensity,Set.indicator_of_notMem h]
  rfl

noncomputable def pathPhaseSeparatedAngles (n : ℕ) :
    (Fin (2*n+1) → ℂ) ≃ᵐ ((Fin (n+1) → ℂ) × (Fin n → ℂ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) ⊕ Fin n ↦ ℂ) (pathPhaseIndexEquiv n).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n+1) ⊕ Fin n ↦ ℂ))

theorem measurePreserving_pathPhaseSeparatedAngles (n : ℕ) :
    MeasurePreserving (pathPhaseSeparatedAngles n) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin (n+1) ⊕ Fin n ↦ ℂ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (n+1) ⊕ Fin n ↦ ℂ) (pathPhaseIndexEquiv n).symm)

theorem pathPhaseSeparatedAngles_apply (g : Fin (2*n+1) → ℂ) :
    pathPhaseSeparatedAngles n g=(g ∘ pathPhaseVertexIndex,g ∘ pathPhaseEdgeIndex) := by
  apply Prod.ext
  · funext j
    exact piCongrLeft_complex_apply (pathPhaseIndexEquiv n) g (.inl j)
  · funext j
    exact piCongrLeft_complex_apply (pathPhaseIndexEquiv n) g (.inr j)

theorem lintegral_pathPhaseAngles_amplitudes (W : ℕ) {H : (Fin (2*n+1) → ℂ) → ℝ≥0∞}
    (hH : Measurable H) :
    (∫⁻ w, (∫⁻ y,H ((pathPhaseSeparatedAngles n).symm (w,y)))
        ∂Measure.pi (fun _ : Fin (n+1) ↦ pathPhaseAngleLaw W))=
      ∫⁻ g,(∏ j,kernelSphereFirstDensity W (g (pathPhaseVertexIndex j)))*H g := by
  let S := Fin (n+1) → ℂ
  let A := Fin n → ℂ
  let e := pathPhaseSeparatedAngles n
  let f (w : S) := ∏ j,kernelSphereFirstDensity W (w j)
  have hf : Measurable f := Finset.measurable_fun_prod _ (fun i _ ↦
    (measurable_kernelSphereFirstDensity W).comp (measurable_pi_apply i))
  let G (p : S × A) := H (e.symm p)
  have hG : Measurable G := hH.comp e.symm.measurable
  let F (p : S × A) := f p.1*G p
  have hF : Measurable F := (hf.comp measurable_fst).mul hG
  have hμ : Measure.pi (fun _ : Fin (n+1) ↦ pathPhaseAngleLaw W)=(volume:Measure S).withDensity f := by
    apply pi_eq_withDensity_prod (fun _ : Fin (n+1) ↦ kernelSphereFirstDensity W)
      (fun _ ↦ measurable_kernelSphereFirstDensity W)
    intro _
    exact (inferInstance : IsFiniteMeasure (pathPhaseAngleLaw W))
  change (∫⁻ w,(∫⁻ y,G (w,y)) ∂Measure.pi (fun _ : Fin (n+1) ↦ pathPhaseAngleLaw W))=_
  rw [hμ,lintegral_withDensity_eq_lintegral_mul _ hf hG.lintegral_prod_right']
  calc
    _=∫⁻ w,∫⁻ y,F (w,y) := by
      apply lintegral_congr
      intro w
      have hg : Measurable (fun y ↦ G (w,y)) := hG.comp (measurable_const.prodMk measurable_id)
      exact (lintegral_const_mul _ hg).symm
    _=∫⁻ p,F p := (lintegral_prod _ hF.aemeasurable).symm
    _=∫⁻ g,F (e g) := ((measurePreserving_pathPhaseSeparatedAngles n).lintegral_comp hF).symm
    _=_ := by
      apply lintegral_congr
      intro g
      unfold F G f
      rw [MeasurableEquiv.symm_apply_apply]
      change (∏ j,kernelSphereFirstDensity W ((e g).1 j))*H g=_
      rw [show e g=(g ∘ pathPhaseVertexIndex,g ∘ pathPhaseEdgeIndex) from pathPhaseSeparatedAngles_apply g]
      rfl

theorem pathPhase_mem_gibbsDomain_iff (g : Fin (2*n+1) → ℂ) :
    g∈phaseGibbsDomain (pathPhaseVertexMask n) ↔ ∀ j, ‖g (pathPhaseVertexIndex j)‖<1 := by
  constructor
  · intro h j
    have h' := h (pathPhaseVertexIndex j) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    nlinarith [norm_nonneg (g (pathPhaseVertexIndex j))]
  · intro h i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    nlinarith [norm_nonneg (g (pathPhaseVertexIndex j)),h j]

theorem prod_kernelSphereFirstDensity_eq (W : ℕ) (w : Fin (n+1) → ℂ) (hw : ∀ j,‖w j‖<1) :
    (∏ j,kernelSphereFirstDensity W (w j)) =
      ENNReal.ofReal ((((W+1:ℕ):ℝ)/Real.pi)^(n+1))*
        ENNReal.ofReal (Real.exp ((W:ℝ)*(∑ j,Real.log (1-‖w j‖^2)))) := by
  have hPos (j : Fin (n+1)) : 0<1-‖w j‖^2 := by nlinarith [norm_nonneg (w j),hw j]
  have h (j : Fin (n+1)) :
      kernelSphereFirstDensity W (w j)=ENNReal.ofReal (((W+1:ℕ):ℝ)/Real.pi)*
        ENNReal.ofReal (Real.exp ((W:ℝ)*Real.log (1-‖w j‖^2))) := by
    rw [kernelSphereFirstDensity,Set.indicator_of_mem (by simpa only [Metric.mem_ball,dist_zero_right] using hw j),
      ENNReal.ofReal_mul (by positivity),Real.exp_nat_mul,Real.exp_log (hPos j)]
  simp_rw [h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity : 0≤(((W+1:ℕ):ℝ)/Real.pi)),← ENNReal.ofReal_prod_of_nonneg
      (fun _ _ ↦ Real.exp_nonneg _),← Real.exp_sum,← Finset.mul_sum]

noncomputable def pathPhaseAngleGibbsConstant (W : ℕ) (u t : Fin (n+1) → ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((((W+1:ℕ):ℝ)/Real.pi)^(n+1))*
    ENNReal.ofReal (Real.exp (-(W+2:ℝ)*(3*‖z‖^2*
      ∑ j,(u j/pathProfileWindow u j+t j/pathProfileWindow t j))))

set_option maxHeartbeats 2000000 in
theorem pathPhaseAngleGaussianDensity_eq_gibbs (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ)
    (hu : ∀ j,0<u j) (z : ℂ) (g : Fin (2*n+1) → ℂ) :
    let w := g ∘ pathPhaseVertexIndex
    let y := g ∘ pathPhaseEdgeIndex
    let κ := 1-2/(W+2:ℝ)
    (∏ j,kernelSphereFirstDensity W (w j))*
      ENNReal.ofReal (Real.exp (-(3*(W+2:ℝ))*
        (‖pathAmplitudeExpansion u t y+z • Matrix.diagonal w‖^2+
          ‖z‖^2*(∑ j,(1-‖w j‖^2)*(u j/pathProfileWindow u j+t j/pathProfileWindow t j)))))*
      ENNReal.ofReal (pathPhaseAlignedDetPrefactor W σ u t z g)=
        pathPhaseAngleGibbsConstant W u t z*pathPhaseAlignedGibbsWeight W σ u t z κ (W+2:ℝ) g := by
  intro w y κ
  by_cases hg : g∈phaseGibbsDomain (pathPhaseVertexMask n)
  · have hw : ∀ j,‖w j‖<1 := (pathPhase_mem_gibbsDomain_iff g).mp hg
    rw [prod_kernelSphereFirstDensity_eq W w hw,pathPhaseAlignedGibbsWeight,phaseGibbsWeight,
      Set.indicator_of_mem hg,pathPhaseAngleGibbsConstant]
    let E := ‖pathAmplitudeExpansion u t y+z • Matrix.diagonal w‖^2+
      ‖z‖^2*(∑ j,(1-‖w j‖^2)*(u j/pathProfileWindow u j+t j/pathProfileWindow t j))
    let K := 3*‖z‖^2*(∑ j,(u j/pathProfileWindow u j+t j/pathProfileWindow t j))
    let logSum := ∑ j,Real.log (1-‖w j‖^2)
    let Eg := phaseGibbsEnergy (pathPhaseGram u t κ z) (pathPhaseVertexMask n) κ g
    have hE : 3*E-κ*logSum=Eg+K := by
      let e := pathPhaseIndexEquiv n
      have hInj : Function.Injective (pathPhaseVertexIndex (n:=n)) :=
        fun i j h ↦ Sum.inl.inj (e.injective h)
      have hS : (∑ i∈pathPhaseVertexMask n,phaseRadialRemainder (‖g i‖^2))=
          ∑ j,phaseRadialRemainder (‖w j‖^2) := by
        unfold pathPhaseVertexMask
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hInj h)]
        rfl
      unfold Eg phaseGibbsEnergy
      rw [phaseQuadraticEnergy_pathPhaseGram,hS]
      exact pathPhasePotential_split_radial u t hu w y z κ (pathAmplitudeExpansion_supported u t y)
        (vecMul_pathAmplitudeExpansion u t hu y)
    have hκ : (W+2:ℝ)*κ=W := by
      unfold κ
      field_simp
      ring
    have hEq : (W:ℝ)*logSum+(-(3*(W+2:ℝ)))*E=-(W+2:ℝ)*K+(-(W+2:ℝ))*Eg := by
      calc
        _=-(W+2:ℝ)*(3*E-κ*logSum) := by
          linear_combination -logSum*hκ
        _=_ := by rw [hE]; ring
    have hExp : ENNReal.ofReal (Real.exp ((W:ℝ)*logSum))*
        ENNReal.ofReal (Real.exp (-(3*(W+2:ℝ))*E))=
        ENNReal.ofReal (Real.exp (-(W+2:ℝ)*K))*ENNReal.ofReal (Real.exp (-(W+2:ℝ)*Eg)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← Real.exp_add,← Real.exp_add,hEq]
    change _*ENNReal.ofReal (Real.exp ((W:ℝ)*logSum))*ENNReal.ofReal (Real.exp (-(3*(W+2:ℝ))*E))*_=
      _*ENNReal.ofReal (Real.exp (-(W+2:ℝ)*K))*(_*ENNReal.ofReal (Real.exp (-(W+2:ℝ)*Eg)))
    rw [mul_assoc (a:=ENNReal.ofReal ((((W+1:ℕ):ℝ)/Real.pi)^(n+1))),hExp]
    ac_rfl
  · obtain ⟨j,hj⟩ : ∃ j, ¬‖w j‖<1 := by
      have h := mt (pathPhase_mem_gibbsDomain_iff g).mpr hg
      exact not_forall.mp h
    have hZ : kernelSphereFirstDensity W (w j)=0 := by
      rw [kernelSphereFirstDensity,Set.indicator_of_notMem]
      simpa only [Metric.mem_ball,dist_zero_right] using hj
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hZ,zero_mul,zero_mul,
      pathPhaseAlignedGibbsWeight,phaseGibbsWeight,Set.indicator_of_notMem hg,mul_zero]

end NHBandPoisson
