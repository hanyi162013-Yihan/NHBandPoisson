module

public import NHBandPoisson.CrossoverCholeskyJointEndpointRowMoments

/-! For a fixed positive time the mass of a combined endpoint row
kernel varies continuously with the prefix path and both endpoints. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "R[" k "]" => Matrix (Fin k×Fin 2) (Fin k×Fin 2) ℝ
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "I[" k "]" => ((X[k]×ℝ)×E[k])

def crossoverCholeskyRowShiftedDensity (k : ℕ) {T : ℝ} (hT : 0<T) (p : I[k]) (b : P) : ℝ :=
  crossoverCholeskyRowEndpointDensity k hT ((p.1.1,b+p.1.2 • unitIntervalTime),p.2)

private theorem continuous_crossoverCholeskyRowShiftedDensity (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) :
    Continuous (fun p : I[k]×P ↦ crossoverCholeskyRowShiftedDensity k hT p.1 p.2) := by
  have hj : Continuous (fun p : I[k]×P ↦ ((p.1.1.1,p.2+p.1.1.2 • unitIntervalTime),p.1.2)) :=
    (continuous_fst.fst.fst.prodMk (continuous_snd.add (continuous_fst.fst.snd.smul continuous_const))).prodMk
      continuous_fst.snd
  exact (continuous_crossoverCholeskyRowEndpointDensity k hk hT).comp hj

private theorem crossoverCholeskyRowShiftedDensity_nonneg (k : ℕ) {T : ℝ} (hT : 0<T) (p : I[k]) (b : P) :
    0≤crossoverCholeskyRowShiftedDensity k hT p b := by
  unfold crossoverCholeskyRowShiftedDensity crossoverCholeskyRowEndpointDensity crossoverShearEndpointDensity
  positivity

theorem norm_crossoverCholeskyRowShiftedDensity_le (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T)
    (p : I[k]) (b : P) {C : ℝ} (hC : ‖p.1.1.1‖+|p.1.2|≤C) :
    ‖crossoverCholeskyRowShiftedDensity k hT p b‖≤
      (crossoverShearEndpointDensity ((T/2) • (1:R[k])) 0*Real.exp (2*(k:ℝ)*C))*Real.exp (2*(k:ℝ)*‖b‖) := by
  let d := crossoverShearEndpointDensity ((T/2) • (1:R[k])) 0
  have hd : 0≤d := by unfold d crossoverShearEndpointDensity; positivity
  have hNorm : ‖b+p.1.2 • unitIntervalTime‖≤‖b‖+|p.1.2| := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul,Real.norm_eq_abs,norm_unitIntervalTime,mul_one]
  rw [Real.norm_of_nonneg (crossoverCholeskyRowShiftedDensity_nonneg k hT p b)]
  apply (crossoverCholeskyRowEndpointDensity_le_logPaths hk hT p.1.1
    (b+p.1.2 • unitIntervalTime) p.2).trans
  change d*Real.exp (2*(k:ℝ)*(‖p.1.1.1‖+‖b+p.1.2 • unitIntervalTime‖))≤_
  conv_rhs => rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hd
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left
    (show ‖p.1.1.1‖+‖b+p.1.2 • unitIntervalTime‖≤C+‖b‖ by linarith)
    (by positivity : (0:ℝ)≤2*(k:ℝ))
  linarith only [h]

theorem continuous_crossoverCholeskyRowShiftedDensity_integral
    (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) :
    Continuous (fun p : I[k] ↦ ∫ b, crossoverCholeskyRowShiftedDensity k hT p b
      ∂(crossoverCholeskyDiagonalBridgeLaw T:Measure P)) := by
  let μ := (crossoverCholeskyDiagonalBridgeLaw T:Measure P)
  let F := crossoverCholeskyRowShiftedDensity k hT
  let L (p : I[k]) := ‖p.1.1.1‖+|p.1.2|
  have hF := continuous_crossoverCholeskyRowShiftedDensity k hk hT
  have hL : Continuous L := by unfold L; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  let C := L p+1
  let D := crossoverShearEndpointDensity ((T/2) • (1:R[k])) 0*Real.exp (2*(k:ℝ)*C)
  have hAround : ∀ᶠ q in 𝓝 p,L q≤C :=
    (hL.continuousAt.eventually_lt_const (by unfold C; linarith)).mono fun _ h ↦ h.le
  apply continuousAt_of_dominated (bound:=fun b : P ↦ D*Real.exp (2*(k:ℝ)*‖b‖))
  · exact Eventually.of_forall (fun q ↦
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · exact hAround.mono fun q hq ↦ ae_of_all μ (fun b ↦ norm_crossoverCholeskyRowShiftedDensity_le k hk hT q b hq)
  · exact (integrable_exp_norm_crossoverCholeskyDiagonalBridgeLaw T (2*(k:ℝ))).const_mul _
  · exact ae_of_all μ (fun _ ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)

theorem crossoverCholeskyJointEndpointRowKernel_toReal_mass
    (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) (v : ℝ) (p : I[k]) :
    ((crossoverCholeskyJointEndpointRowKernel k hk hT v p) Set.univ).toReal=
      gaussianPDFReal (T*v) (T/4).toNNReal p.1.2 *
        ∫ b,crossoverCholeskyRowShiftedDensity k hT p b ∂(crossoverCholeskyDiagonalBridgeLaw T:Measure P) := by
  let x := p.1.1
  let y := p.1.2
  let z := p.2
  let μ := (crossoverCholeskyDiagonalBridgeLaw T:Measure P)
  let F := crossoverCholeskyRowShiftedDensity k hT p
  let G (b : P) := crossoverCholeskyRowEndpointDensityKernel k hk hT ((x,b),z)
  let J (b : P) := b+y • unitIntervalTime
  let f (b : P) := ENNReal.ofReal (crossoverCholeskyRowEndpointDensity k hT ((x,b),z))
  have hG : Measurable G := (crossoverCholeskyRowEndpointDensityKernel k hk hT).measurable.comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hJ : Measurable J := measurable_id.add_const _
  have hf : Measurable f := ((continuous_crossoverCholeskyRowEndpointDensity k hk hT).measurable.comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const)).ennreal_ofReal
  have hF : Continuous F := (continuous_crossoverCholeskyRowShiftedDensity k hk hT).comp
    (continuous_const.prodMk continuous_id)
  let C := ‖p.1.1.1‖+|p.1.2|
  let D := crossoverShearEndpointDensity ((T/2) • (1:R[k])) 0*Real.exp (2*(k:ℝ)*C)
  have hDom : Integrable (fun b : P ↦ D*Real.exp (2*(k:ℝ)*‖b‖)) μ :=
    (integrable_exp_norm_crossoverCholeskyDiagonalBridgeLaw T (2*(k:ℝ))).const_mul _
  have hI : Integrable F μ := hDom.mono' hF.aestronglyMeasurable (ae_of_all _ (fun b ↦
    norm_crossoverCholeskyRowShiftedDensity_le k hk hT p b (le_refl C)))
  change ((crossoverCholeskyJointEndpointRowKernel k hk hT v ((x,y),z)) Set.univ).toReal=
    gaussianPDFReal (T*v) (T/4).toNNReal y*∫ b,F b ∂μ
  rw [crossoverCholeskyJointEndpointRowKernel_apply]
  change ((crossoverCholeskyDiagonalEndpointDensityKernel T v y).bind G Set.univ).toReal=_
  rw [Measure.bind_apply MeasurableSet.univ hG.aemeasurable]
  have hMass (b : P) : G b Set.univ=f b := by
    unfold G f
    rw [crossoverCholeskyRowEndpointDensityKernel_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  simp_rw [hMass]
  rw [crossoverCholeskyDiagonalEndpointDensityKernel_apply,lintegral_smul_measure,smul_eq_mul,
    crossoverCholeskyDiagonalPinnedKernel_apply]
  change (gaussianPDF (T*v) (T/4).toNNReal y*(∫⁻ b,f b ∂μ.map J)).toReal=_
  rw [lintegral_map hf hJ,ENNReal.toReal_mul,gaussianPDF,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  change gaussianPDFReal (T*v) (T/4).toNNReal y*(∫⁻ b,ENNReal.ofReal (F b) ∂μ).toReal=_
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (crossoverCholeskyRowShiftedDensity_nonneg k hT p)),
    ENNReal.toReal_ofReal (integral_nonneg (crossoverCholeskyRowShiftedDensity_nonneg k hT p))]

theorem continuous_crossoverCholeskyJointEndpointRowKernel_toReal_mass
    (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) (v : ℝ) :
    Continuous (fun p : I[k] ↦ ((crossoverCholeskyJointEndpointRowKernel k hk hT v p) Set.univ).toReal) := by
  have hG : Continuous (fun p : I[k] ↦ gaussianPDFReal (T*v) (T/4).toNNReal p.1.2) := by
    simp only [gaussianPDFReal]
    fun_prop
  refine (hG.mul (continuous_crossoverCholeskyRowShiftedDensity_integral k hk hT)).congr ?_
  intro p
  exact (crossoverCholeskyJointEndpointRowKernel_toReal_mass k hk hT v p).symm

end NHBandPoisson
