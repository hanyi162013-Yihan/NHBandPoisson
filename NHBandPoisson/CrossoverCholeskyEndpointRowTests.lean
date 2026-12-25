module

public import NHBandPoisson.CrossoverCholeskyRowEndpointContinuity
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The combined endpoint row acts continuously on bounded
continuous path tests. The Gaussian density gives an exponential
bound depending only on the log-diagonal prefix. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory BoundedContinuousFunction Matrix.Norms.Elementwise ENNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "R[" k "]" => Matrix (Fin k×Fin 2) (Fin k×Fin 2) ℝ
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "V[" k "]" => C(unitInterval,E[k])
local notation "Z[" k "]" => (X[k]×P)
local notation "I[" k "]" => ((X[k]×ℝ)×E[k])

def crossoverPinnedCholeskyRowProbabilityFamily (k : ℕ) {T : ℝ} (hT : 0<T) (p : Z[k]×E[k]) :
    ProbabilityMeasure X[k+1] :=
  (crossoverPathTerminalBridgeLaw (crossoverFreeCholeskyShearFiber k hT p.1) p.2).map
    (fun f ↦ crossoverQuadraticStateExtend k (p.1,f))

theorem continuous_crossoverPinnedCholeskyRowProbabilityFamily (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) :
    Continuous (crossoverPinnedCholeskyRowProbabilityFamily k hT) := by
  let F (q : (Z[k]×E[k])×V[k]) := crossoverQuadraticStateExtend k (q.1.1,q.2)
  have hF : Continuous F := (continuous_crossoverQuadraticStateExtend k).comp
    (continuous_fst.fst.prodMk continuous_snd)
  exact (continuous_probabilityMeasure_map_family hF).comp
    (continuous_id.prodMk (continuous_crossoverPinnedCholeskyShearFiber k hk hT))

def crossoverCholeskyShiftedRowTest (k : ℕ) {T : ℝ} (hT : 0<T) (f : X[k+1]→ᵇℝ)
    (p : I[k]) (b : P) : ℝ :=
  crossoverCholeskyRowShiftedDensity k hT p b *
    ∫ x,f x ∂(crossoverPinnedCholeskyRowProbabilityFamily k hT
      ((p.1.1,b+p.1.2 • unitIntervalTime),p.2):Measure X[k+1])

private theorem continuous_crossoverCholeskyShiftedRowTest (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T)
    (f : X[k+1]→ᵇℝ) : Continuous (fun p : I[k]×P ↦ crossoverCholeskyShiftedRowTest k hT f p.1 p.2) := by
  have hj : Continuous (fun p : I[k]×P ↦ ((p.1.1.1,p.2+p.1.1.2 • unitIntervalTime),p.1.2)) :=
    (continuous_fst.fst.fst.prodMk (continuous_snd.add (continuous_fst.fst.snd.smul continuous_const))).prodMk
      continuous_fst.snd
  have hP := (continuous_crossoverPinnedCholeskyRowProbabilityFamily k hk hT).comp hj
  exact ((continuous_crossoverCholeskyRowEndpointDensity k hk hT).comp hj).mul
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hP)

private theorem norm_crossoverCholeskyShiftedRowTest_le (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T)
    (f : X[k+1]→ᵇℝ) (p : I[k]) (b : P) {C : ℝ} (hC : ‖p.1.1.1‖+|p.1.2|≤C) :
    ‖crossoverCholeskyShiftedRowTest k hT f p b‖≤
      (crossoverShearEndpointDensity ((T/2) • (1:R[k])) 0*Real.exp (2*(k:ℝ)*C)*‖f‖)*Real.exp (2*(k:ℝ)*‖b‖) := by
  let Q := crossoverPinnedCholeskyRowProbabilityFamily k hT ((p.1.1,b+p.1.2 • unitIntervalTime),p.2)
  have hF : ‖∫ x,f x ∂(Q:Measure X[k+1])‖≤‖f‖ := by
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=(Q:Measure X[k+1])) (ae_of_all _ f.norm_coe_le_norm)
  unfold crossoverCholeskyShiftedRowTest
  rw [norm_mul]
  refine (mul_le_mul (norm_crossoverCholeskyRowShiftedDensity_le k hk hT p b hC) hF
    (norm_nonneg _) (by unfold crossoverShearEndpointDensity; positivity)).trans_eq ?_
  ring

private theorem continuous_integral_crossoverCholeskyShiftedRowTest (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T)
    (f : X[k+1]→ᵇℝ) :
    Continuous (fun p : I[k] ↦ ∫ b,crossoverCholeskyShiftedRowTest k hT f p b
      ∂(crossoverCholeskyDiagonalBridgeLaw T:Measure P)) := by
  let μ := (crossoverCholeskyDiagonalBridgeLaw T:Measure P)
  let L (p : I[k]) := ‖p.1.1.1‖+|p.1.2|
  have hF := continuous_crossoverCholeskyShiftedRowTest k hk hT f
  have hL : Continuous L := by unfold L; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  let C := L p+1
  let D := crossoverShearEndpointDensity ((T/2) • (1:R[k])) 0*Real.exp (2*(k:ℝ)*C)*‖f‖
  have hAround : ∀ᶠ q in 𝓝 p,L q≤C :=
    (hL.continuousAt.eventually_lt_const (by unfold C; linarith)).mono fun _ h ↦ h.le
  apply continuousAt_of_dominated (bound:=fun b : P ↦ D*Real.exp (2*(k:ℝ)*‖b‖))
  · exact Eventually.of_forall (fun q ↦
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · exact hAround.mono fun q hq ↦ ae_of_all μ (fun b ↦ norm_crossoverCholeskyShiftedRowTest_le k hk hT f q b hq)
  · exact (integrable_exp_norm_crossoverCholeskyDiagonalBridgeLaw T (2*(k:ℝ))).const_mul _
  · exact ae_of_all μ (fun _ ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)

theorem continuous_crossoverCholeskyJointEndpointRowKernel_test (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T)
    (v : ℝ) (f : X[k+1]→ᵇℝ) :
    Continuous (fun p : I[k] ↦
      gaussianPDFReal (T*v) (T/4).toNNReal p.1.2 *
        ∫ b,crossoverCholeskyShiftedRowTest k hT f p b ∂(crossoverCholeskyDiagonalBridgeLaw T:Measure P)) := by
  have hG : Continuous (fun p : I[k] ↦ gaussianPDFReal (T*v) (T/4).toNNReal p.1.2) := by
    simp only [gaussianPDFReal]
    fun_prop
  exact hG.mul (continuous_integral_crossoverCholeskyShiftedRowTest k hk hT f)

theorem isFiniteMeasure_crossoverCholeskyJointEndpointRowKernel (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T)
    (v : ℝ) (p : I[k]) :
    IsFiniteMeasure (crossoverCholeskyJointEndpointRowKernel k hk hT v p) := by
  let a : ℝ := 2*k
  let B := (crossoverCholeskyDiagonalBridgeLaw T:Measure P)
  have hI : (∫⁻ b : P,ENNReal.ofReal (Real.exp (a*‖b‖)) ∂B)≠⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_norm_crossoverCholeskyDiagonalBridgeLaw T a)
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have ha : 0≤a := by unfold a; positivity
  have hL := lintegral_exp_norm_crossoverCholeskyDiagonalEndpointDensityKernel_le T v p.1.2 ha
  have hFin : (∫⁻ b : P,ENNReal.ofReal (Real.exp (a*‖b‖)) ∂
      crossoverCholeskyDiagonalEndpointDensityKernel T v p.1.2)<⊤ := hL.trans_lt
    (lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hI))
  have h := lintegral_exp_norm_crossoverCholeskyJointEndpointRowKernel_le k hk hT
    v p.1.1 p.1.2 p.2 (le_refl (0:ℝ))
  refine ⟨?_⟩
  simp only [zero_mul,Real.exp_zero,ENNReal.ofReal_one,lintegral_const,one_mul,zero_add] at h
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFin)

theorem integral_crossoverCholeskyJointEndpointRowKernel_test (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T)
    (v : ℝ) (f : X[k+1]→ᵇℝ) (p : I[k]) :
    (∫ x,f x ∂crossoverCholeskyJointEndpointRowKernel k hk hT v p)=
      gaussianPDFReal (T*v) (T/4).toNNReal p.1.2 *
        ∫ b,crossoverCholeskyShiftedRowTest k hT f p b ∂(crossoverCholeskyDiagonalBridgeLaw T:Measure P) := by
  let x := p.1.1
  let y := p.1.2
  let z := p.2
  let D := crossoverCholeskyDiagonalEndpointDensityKernel T v
  let K := crossoverCholeskyRowEndpointDensityKernel k hk hT
  let J (b : P) := ((x,b),z)
  let G := K.comap J ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  let W := crossoverCholeskyJointEndpointRowKernel k hk hT v p
  have hW : (G ∘ₖ D) y=W := by
    change (G ∘ₖ D) y=crossoverCholeskyJointEndpointRowKernel k hk hT v ((x,y),z)
    rw [crossoverCholeskyJointEndpointRowKernel_apply,Kernel.comp_apply]
    rfl
  let : IsFiniteMeasure W := isFiniteMeasure_crossoverCholeskyJointEndpointRowKernel k hk hT v p
  have hI : Integrable f ((G ∘ₖ D) y) := by rw [hW]; exact f.integrable _
  have hF : Measurable (fun b : P ↦ b+y • unitIntervalTime) := measurable_id.add_const _
  let H (b : P) := crossoverCholeskyRowEndpointDensity k hT ((x,b),z) *
    ∫ a,f a ∂(crossoverPinnedCholeskyRowProbabilityFamily k hT ((x,b),z):Measure X[k+1])
  have hH : Continuous H := by
    have hJ : Continuous J := (continuous_const.prodMk continuous_id).prodMk continuous_const
    exact ((continuous_crossoverCholeskyRowEndpointDensity k hk hT).comp hJ).mul
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
        ((continuous_crossoverPinnedCholeskyRowProbabilityFamily k hk hT).comp hJ))
  have hInner : (fun b ↦ ∫ a,f a ∂G b)=H := by
    funext b
    have hd : 0≤crossoverCholeskyRowEndpointDensity k hT ((x,b),z) := by
      unfold crossoverCholeskyRowEndpointDensity crossoverShearEndpointDensity
      positivity
    unfold G H
    rw [Kernel.comap_apply,crossoverCholeskyRowEndpointDensityKernel_apply,integral_smul_measure,
      ENNReal.toReal_ofReal hd]
    unfold J crossoverPinnedCholeskyRowProbabilityFamily
    rw [smul_eq_mul,crossoverPinnedCholeskyRowKernel_apply,ProbabilityMeasure.toMeasure_map]
  change (∫ a,f a ∂W)=_
  rw [← hW,Kernel.integral_comp hI,hInner]
  unfold D
  rw [crossoverCholeskyDiagonalEndpointDensityKernel_apply,integral_smul_measure,
    crossoverCholeskyDiagonalPinnedKernel_apply,integral_map hF.aemeasurable hH.aestronglyMeasurable,
    gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  rfl

theorem continuous_integral_crossoverCholeskyJointEndpointRowKernel
    (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) (v : ℝ) (f : X[k+1]→ᵇℝ) :
    Continuous (fun p : I[k] ↦ ∫ x,f x ∂crossoverCholeskyJointEndpointRowKernel k hk hT v p) := by
  simpa only [integral_crossoverCholeskyJointEndpointRowKernel_test k hk hT v f] using
    continuous_crossoverCholeskyJointEndpointRowKernel_test k hk hT v f

theorem exists_norm_integral_crossoverCholeskyJointEndpointRowKernel_bound
    (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T) (v R : ℝ) (f : X[k+1]→ᵇℝ) :
    ∃ A : ℝ, 0≤A ∧ ∀ p : I[k], |p.1.2|≤R →
      ‖∫ x,f x ∂crossoverCholeskyJointEndpointRowKernel k hk hT v p‖≤
        A*Real.exp (2*(k:ℝ)*‖p.1.1.1‖) := by
  let c : ℝ := 2*k
  let μ := (crossoverCholeskyDiagonalBridgeLaw T:Measure P)
  let E := ∫ b,Real.exp (c*‖b‖) ∂μ
  let D := crossoverShearEndpointDensity ((T/2) • (1:R[k])) 0
  let G := gaussianRealDensityUpperBound (T/4).toNNReal
  have hE : 0≤E := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hD : 0≤D := by unfold D crossoverShearEndpointDensity; positivity
  have hG : 0≤G := by unfold G gaussianRealDensityUpperBound; positivity
  have hc : 0≤c := by unfold c; positivity
  refine ⟨G*D*Real.exp (c*R)*‖f‖*E,by positivity,?_⟩
  intro p hp
  let C := ‖p.1.1.1‖+R
  let B := D*Real.exp (c*C)*‖f‖
  have hB : 0≤B := by unfold B; positivity
  rw [integral_crossoverCholeskyJointEndpointRowKernel_test k hk hT v f,norm_mul,
    Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  have hI : ‖∫ b,crossoverCholeskyShiftedRowTest k hT f p b ∂μ‖≤B*E := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le
      ((integrable_exp_norm_crossoverCholeskyDiagonalBridgeLaw T c).const_mul B)
      (ae_of_all μ fun b ↦ norm_crossoverCholeskyShiftedRowTest_le k hk hT f p b
        (add_le_add_right hp _))
  refine (mul_le_mul (gaussianPDFReal_le_densityUpperBound _ _ _) hI (norm_nonneg _) hG).trans_eq ?_
  unfold B C
  rw [mul_add,Real.exp_add]
  ring

end NHBandPoisson
