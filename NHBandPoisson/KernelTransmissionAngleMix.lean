module

public import NHBandPoisson.KernelTransmissionMoment

/-! Average the uniform transmission estimate over the actual angle law. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {k n m : ℕ}

theorem continuous_kernelReferencePrefactor_profile (hk : 0<k) (z : ℂ) (θ : ℝ)
    (hθ : 0≤θ) (hθ' : θ≤1) :
    Continuous (fun y : Fin n → ℝ ↦ kernelReferencePrefactor k hk z y θ) := by
  have h := continuous_kernelTransmissionLogPrefactor (n := n) hk z θ 0 hθ hθ'
  have hE (y : Fin n → ℝ) : Real.exp (kernelTransmissionLogPrefactor k hk z θ 0 y) =
      kernelReferencePrefactor k hk z y θ := by
    unfold kernelTransmissionLogPrefactor
    rw [zero_mul,sub_zero,Real.exp_log (kernelReferencePrefactor_pos hk z y θ hθ hθ')]
  simpa only [hE] using h.rexp

theorem continuous_kernelReferencePrefactor_joint (hk : 0<k) (z : ℂ) :
    Continuous (fun t : (Fin n → ℝ) × ℝ ↦ kernelReferencePrefactor k hk z t.1 t.2) := by
  have h (y : Fin n → ℝ) (θ : ℝ) :
      kernelReferencePrefactor k hk z y θ =
        θ*kernelReferencePrefactor k hk z y 1+(1-θ)*kernelReferencePrefactor k hk z y 0 := by
    rw [kernelReferencePrefactor_eq_branches,kernelReferencePrefactor_eq_branches hk z y 1,
      kernelReferencePrefactor_eq_branches hk z y 0]
    ring
  rw [show (fun t : (Fin n → ℝ) × ℝ ↦ kernelReferencePrefactor k hk z t.1 t.2) =
    (fun t ↦ t.2*kernelReferencePrefactor k hk z t.1 1+(1-t.2)*kernelReferencePrefactor k hk z t.1 0)
    from funext (fun t ↦ h t.1 t.2)]
  exact (continuous_snd.mul ((continuous_kernelReferencePrefactor_profile hk z 1 (by norm_num) le_rfl).comp
    continuous_fst)).add ((continuous_const.sub continuous_snd).mul
    ((continuous_kernelReferencePrefactor_profile hk z 0 le_rfl (by norm_num)).comp continuous_fst))

theorem measurable_kernelTransmissionCoefficient_angle (k n : ℕ) (z : ℂ) (b : Fin (n+1)) :
    Measurable (fun θ : ℝ ↦ kernelTransmissionCoefficient k n z θ b) := by
  unfold kernelTransmissionCoefficient openKernelEnergyCoefficient
  split <;> fun_prop

theorem measurable_openKernelThetaConstant (k n : ℕ) (z : ℂ) :
    Measurable (openKernelThetaConstant z (pathKernelAnchor k n)) := by
  unfold openKernelThetaConstant
  have h := Finset.measurable_fun_sum Finset.univ (fun b _ ↦ measurable_kernelTransmissionCoefficient_angle k n z b)
  exact measurable_const.mul (Real.continuous_exp.measurable.comp (h.const_mul _))

theorem measurable_alignedPathAngleFactor_joint (k n : ℕ) (z : ℂ) :
    Measurable (fun t : (Fin n → ℝ) × ℝ ↦ alignedPathAngleFactor k z t.1 t.2) := by
  let Q (t : (Fin n → ℝ) × ℝ) := kernelTransmissionCoefficient k n z t.2
  have hQ (b : Fin (n+1)) : Measurable (fun t ↦ Q t b) :=
    (measurable_kernelTransmissionCoefficient_angle k n z b).comp measurable_snd
  have hR (b : Fin (n+1)) : Measurable (fun t : (Fin n → ℝ) × ℝ ↦ openPathVertexRatio t.1 b) := by
    unfold openPathVertexRatio openPathVertexLeft openPathVertexRight
    have hL (i : Fin n) : Measurable (fun t : (Fin n → ℝ) × ℝ ↦ if i.succ=b then Real.exp (-t.1 i) else 0) := by
      split_ifs <;> fun_prop
    have hV (i : Fin n) : Measurable (fun t : (Fin n → ℝ) × ℝ ↦ if i.castSucc=b then Real.exp (t.1 i) else 0) := by
      split_ifs <;> fun_prop
    exact ((Finset.measurable_fun_sum _ fun i _ ↦ hL i).const_add 1).add
      (Finset.measurable_fun_sum _ fun i _ ↦ hV i)
  have hE : Measurable (fun t : (Fin n → ℝ) × ℝ ↦ openPathPotential (Q t) t.1) := by
    unfold openPathPotential ratioEnergy
    apply Finset.measurable_fun_sum
    intro b _
    have hLog := Real.measurable_log.comp ((hR b).div_const 3)
    exact hLog.add ((hQ b).mul ((measurable_const.div (hR b)).sub_const 1))
  unfold alignedPathAngleFactor
  exact ENNReal.measurable_ofReal.comp (((measurable_openKernelThetaConstant k n z).comp measurable_snd).mul
    (Real.continuous_exp.measurable.comp (hE.const_mul _)))

noncomputable def kernelActualAngleDensity (k : ℕ) (hk : 0<k) (z : ℂ) (y : Fin n → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  alignedPathAngleFactor k z y θ * ENNReal.ofReal (kernelReferencePrefactor k hk z y θ)

theorem measurable_kernelActualAngleDensity_joint (hk : 0<k) (z : ℂ) :
    Measurable (fun t : (Fin n → ℝ) × ℝ ↦ kernelActualAngleDensity k hk z t.1 t.2) :=
  (measurable_alignedPathAngleFactor_joint k n z).mul
    (ENNReal.measurable_ofReal.comp (continuous_kernelReferencePrefactor_joint hk z).measurable)

theorem kernelActualAngleDensity_tilt (hk : 0<k) (z : ℂ) (θ p : ℝ) (hθ : 0≤θ) (hθ' : θ≤1)
    (y : Fin n → ℝ) :
    kernelActualAngleDensity k hk z y θ * endpointRatioPower p y =
      ENNReal.ofReal (openKernelThetaConstant z (pathKernelAnchor k n) θ) * kernelTransmissionWeight k hk z θ p y := by
  unfold kernelActualAngleDensity alignedPathAngleFactor kernelTransmissionWeight openPathGibbsWeight
    kernelTransmissionLogPrefactor endpointRatioPower
  rw [Real.exp_add,show Real.log (kernelReferencePrefactor k hk z y θ)-p*(∑ e, y e) =
      Real.log (kernelReferencePrefactor k hk z y θ)+(-p*(∑ e, y e)) by ring,
    Real.exp_add,Real.exp_log (kernelReferencePrefactor_pos hk z y θ hθ hθ')]
  rw [ENNReal.ofReal_mul (by unfold openKernelThetaConstant; positivity),
    ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_mul (kernelReferencePrefactor_pos hk z y θ hθ hθ').le]
  unfold kernelTransmissionCoefficient
  ac_rfl

noncomputable def kernelActualMixtureDensity (k : ℕ) (hk : 0<k) (z : ℂ) (y : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ θ, kernelActualAngleDensity k hk z y θ ∂kernelThetaLaw k

set_option maxHeartbeats 650000 in
theorem lintegral_kernelActualMixtureDensity_tilt (hk : 0<k) (z : ℂ) (p : ℝ) :
    (∫⁻ y : Fin n → ℝ, kernelActualMixtureDensity k hk z y*endpointRatioPower p y) =
      ∫⁻ θ, ENNReal.ofReal (openKernelThetaConstant z (pathKernelAnchor k n) θ) *
        ∫⁻ y : Fin n → ℝ, kernelTransmissionWeight k hk z θ p y ∂volume ∂kernelThetaLaw k := by
  let f (t : (Fin n → ℝ) × ℝ) := kernelActualAngleDensity k hk z t.1 t.2*endpointRatioPower p t.1
  have hf : Measurable f := (measurable_kernelActualAngleDensity_joint hk z).mul
    ((measurable_endpointRatioPower p).comp measurable_fst)
  calc
    _ = ∫⁻ y : Fin n → ℝ, ∫⁻ θ, f (y,θ) ∂kernelThetaLaw k := by
      apply lintegral_congr
      intro y
      unfold kernelActualMixtureDensity f
      have hM : Measurable (kernelActualAngleDensity k hk z y) :=
        (measurable_alignedPathAngleFactor k z y).mul (ENNReal.measurable_ofReal.comp
          (continuous_kernelReferencePrefactor_angle hk z y).measurable)
      exact (lintegral_mul_const _ hM).symm
    _ = ∫⁻ θ, ∫⁻ y : Fin n → ℝ, f (y,θ) ∂volume ∂kernelThetaLaw k :=
      lintegral_lintegral_swap (f := fun y θ ↦ f (y,θ)) hf.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_kernelThetaLaw_bounds k] with θ hh
      simp_rw [f,kernelActualAngleDensity_tilt hk z θ p hh.1 hh.2]
      rw [lintegral_const_mul _ (measurable_kernelTransmissionWeight hk z θ p hh.1 hh.2)]

/-- The endpoint-ratio moment for the angle-averaged kernel Gibbs law. -/
theorem kernelActualMixtureDensity_endpointMoment_le (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C≥0, ∃ W₀ : ℕ, ∀ k ≥ W₀, ∀ (hk : 0<k) (z : ℂ) (_hz : ‖z‖^2≤1-δ)
      (m : ℕ), m+1≤(k+1)^2 →
      (∫⁻ y : Fin (m+1) → ℝ, kernelActualMixtureDensity k hk z y*endpointRatioPower (3/4) y) ≤
        (2*ENNReal.ofReal (Real.exp (C-((m+1 : ℕ) : ℝ)/(16*((k+1 : ℕ) : ℝ))))) *
          ∫⁻ y : Fin (m+1) → ℝ, kernelActualMixtureDensity k hk z y := by
  obtain ⟨C,hC,W₀,h⟩ := kernelTransmissionWeight_lintegral_tilt_le δ hδ hδ'
  refine ⟨C,hC,W₀,?_⟩
  intro k hk₀ hk z hz m hm
  let c := 2*ENNReal.ofReal (Real.exp (C-((m+1 : ℕ) : ℝ)/(16*((k+1 : ℕ) : ℝ))))
  let F (p θ : ℝ) := ENNReal.ofReal (openKernelThetaConstant z (pathKernelAnchor k (m+1)) θ) *
    ∫⁻ y : Fin (m+1) → ℝ, kernelTransmissionWeight k hk z θ p y
  have hBase : (∫⁻ y : Fin (m+1) → ℝ, kernelActualMixtureDensity k hk z y) =
      ∫⁻ θ, F 0 θ ∂kernelThetaLaw k := by
    simpa [endpointRatioPower] using lintegral_kernelActualMixtureDensity_tilt (n := m+1) hk z 0
  rw [lintegral_kernelActualMixtureDensity_tilt,hBase]
  have hMeas : Measurable (fun θ : ℝ ↦ ∫⁻ y : Fin (m+1) → ℝ, kernelActualAngleDensity k hk z y θ) :=
    (measurable_kernelActualAngleDensity_joint hk z).lintegral_prod_left'
  have hAE : AEMeasurable (F 0) (kernelThetaLaw k) := by
    apply hMeas.aemeasurable.congr
    filter_upwards [ae_kernelThetaLaw_bounds k] with θ hh
    simp_rw [show ∀ y : Fin (m+1) → ℝ, kernelActualAngleDensity k hk z y θ =
        ENNReal.ofReal (openKernelThetaConstant z (pathKernelAnchor k (m+1)) θ) *
          kernelTransmissionWeight k hk z θ 0 y from fun y ↦ by
        simpa [endpointRatioPower] using kernelActualAngleDensity_tilt hk z θ 0 hh.1 hh.2 y]
    exact lintegral_const_mul _ (measurable_kernelTransmissionWeight hk z θ 0 hh.1 hh.2)
  rw [← lintegral_const_mul'' c hAE]
  apply lintegral_mono_ae
  filter_upwards [ae_kernelThetaLaw_bounds k] with θ hh
  change F (3/4) θ≤c*F 0 θ
  unfold F
  simpa only [mul_left_comm c] using mul_le_mul_of_nonneg_left (h k hk₀ hk z hz m hm θ hh.1 hh.2) zero_le

end NHBandPoisson
