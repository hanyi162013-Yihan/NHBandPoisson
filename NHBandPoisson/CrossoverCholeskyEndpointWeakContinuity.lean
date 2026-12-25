module

public import NHBandPoisson.CrossoverCholeskyEndpointMoments
public import NHBandPoisson.CrossoverCholeskyEndpointRowTests
public import NHBandPoisson.FiniteMeasureContinuousTestFamily

/-! At every rank the weighted endpoint law depends continuously on
the full endpoint in the weak topology of finite path measures. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "E[" k "]" => EuclideanSpace ℝ (Fin k×Fin 2)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

@[reducible] instance crossoverCholeskyEndpointSpace_metricSpace : (k : ℕ)→MetricSpace Y[k]
  | 0 => inferInstanceAs (MetricSpace ℝ)
  | k+1 => by
    letI := crossoverCholeskyEndpointSpace_metricSpace k
    exact inferInstanceAs (MetricSpace (Y[k]×(ℝ×E[k+1])))

instance (k : ℕ) : SecondCountableTopology Y[k] := by
  induction k with
  | zero => exact inferInstanceAs (SecondCountableTopology ℝ)
  | succ k ih =>
    let := ih
    exact inferInstanceAs (SecondCountableTopology (Y[k]×(ℝ×E[k+1])))

instance (k : ℕ) : BorelSpace Y[k] := by
  induction k with
  | zero => exact inferInstanceAs (BorelSpace ℝ)
  | succ k ih =>
    let := ih
    exact inferInstanceAs (BorelSpace (Y[k]×(ℝ×E[k+1])))

private theorem crossoverCholeskyBoundedDiagonalEndpoints_mono {R S : ℝ} (hRS : R≤S)
    (k : ℕ) (p : Y[k]) (h : crossoverCholeskyBoundedDiagonalEndpoints R k p) :
    crossoverCholeskyBoundedDiagonalEndpoints S k p := by
  induction k with
  | zero => exact (show |p|≤R from h).trans hRS
  | succ k ih => exact ⟨ih p.1 h.1,h.2.trans hRS⟩

theorem eventually_crossoverCholeskyBoundedDiagonalEndpoints (k : ℕ) (p : Y[k]) :
    ∃ R : ℝ, ∀ᶠ q in 𝓝 p,crossoverCholeskyBoundedDiagonalEndpoints R k q := by
  induction k with
  | zero =>
    refine ⟨|p|+1,?_⟩
    exact (continuous_abs.continuousAt.eventually_lt_const (by linarith)).mono fun _ h ↦ h.le
  | succ k ih =>
    obtain ⟨R,hR⟩ := ih p.1
    let S := max R (|p.2.1|+1)
    have h₀ := (continuous_fst.tendsto p).eventually hR
    have h₁ := (continuous_snd.fst.abs.continuousAt.eventually_lt_const
      (show |p.2.1| < |p.2.1|+1 by linarith))
    exact ⟨S,(h₀.and h₁).mono fun q h ↦
      ⟨crossoverCholeskyBoundedDiagonalEndpoints_mono (le_max_left _ _) k q.1 h.1,
        h.2.le.trans (le_max_right _ _)⟩⟩

theorem isFiniteMeasure_crossoverCholeskyEndpointDensityKernel {T : ℝ} (hT : 0<T) (v : ℕ→ℝ)
    (k : ℕ) (p : Y[k]) : IsFiniteMeasure (crossoverCholeskyEndpointDensityKernel hT v k p) := by
  obtain ⟨R,hR⟩ := eventually_crossoverCholeskyBoundedDiagonalEndpoints k p
  obtain ⟨M,hM,hB⟩ :=
    exists_lintegral_exp_norm_crossoverCholeskyEndpointDensityKernel_bound hT v R k (le_refl (0:ℝ))
  have h := hB p hR.self_of_nhds
  simp only [zero_mul,Real.exp_zero,ENNReal.ofReal_one,lintegral_const,one_mul] at h
  exact ⟨h.trans_lt hM.lt_top⟩

def crossoverCholeskyEndpointFiniteMeasure {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) (p : Y[k]) :
    FiniteMeasure X[k+1] :=
  ⟨crossoverCholeskyEndpointDensityKernel hT v k p,
    isFiniteMeasure_crossoverCholeskyEndpointDensityKernel hT v k p⟩

private theorem exists_integral_exp_norm_crossoverCholeskyEndpointDensityKernel_bound
    {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) (R : ℝ) {a : ℝ} (ha : 0≤a) :
    ∃ M : ℝ, 0≤M ∧ ∀ p : Y[k],crossoverCholeskyBoundedDiagonalEndpoints R k p →
      Integrable (fun x : X[k+1] ↦ Real.exp (a*‖x.1‖)) (crossoverCholeskyEndpointDensityKernel hT v k p) ∧
      (∫ x : X[k+1],Real.exp (a*‖x.1‖) ∂crossoverCholeskyEndpointDensityKernel hT v k p)≤M := by
  obtain ⟨M,hM,hB⟩ := exists_lintegral_exp_norm_crossoverCholeskyEndpointDensityKernel_bound hT v R k ha
  refine ⟨M.toReal,ENNReal.toReal_nonneg,?_⟩
  intro p hp
  let g (x : X[k+1]) := Real.exp (a*‖x.1‖)
  let μ := crossoverCholeskyEndpointDensityKernel hT v k p
  have hg : Continuous g := by unfold g; fun_prop
  have hg₀ (x : X[k+1]) : 0≤g x := Real.exp_nonneg _
  have h := hB p hp
  have hI : Integrable g μ := by
    refine ⟨hg.measurable.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (hg₀ _)]
    exact h.trans_lt hM.lt_top
  refine ⟨hI,?_⟩
  calc
    (∫ x,g x ∂μ)=(∫⁻ x,ENNReal.ofReal (g x) ∂μ).toReal :=
      (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg₀) hI.aestronglyMeasurable)
    _≤M.toReal := ENNReal.toReal_mono hM h

private theorem continuous_integral_crossoverCholeskyEndpointDensityKernel_zeroRank
    (T v : ℝ) (f : X[1]→ᵇℝ) :
    Continuous (fun y : ℝ ↦ ∫ x,f x ∂((crossoverCholeskyDiagonalEndpointDensityKernel T v).map
      (fun b ↦ (crossoverRankOneLogVector b,crossoverRankOnePositivePath b))) y) := by
  let F (b : P) := (crossoverRankOneLogVector b,crossoverRankOnePositivePath b)
  let S (q : ℝ×P) := q.2+q.1 • unitIntervalTime
  let B := crossoverCholeskyDiagonalBridgeLaw T
  have hF : Continuous F := continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath
  have hS : Continuous S := continuous_snd.add (continuous_fst.smul continuous_const)
  let Q (y : ℝ) := B.map (fun b ↦ F (S (y,b)))
  have hQ : Continuous Q := (continuous_probabilityMeasure_map_family (hF.comp hS)).comp
    (continuous_id.prodMk continuous_const)
  have hG : Continuous (fun y : ℝ ↦ gaussianPDFReal (T*v) (T/4).toNNReal y) := by
    simp only [gaussianPDFReal]
    fun_prop
  have hEq (y : ℝ) : ((crossoverCholeskyDiagonalEndpointDensityKernel T v).map F) y =
      gaussianPDF (T*v) (T/4).toNNReal y • (Q y:Measure X[1]) := by
    have hShift : Measurable (fun b : P ↦ b+y • unitIntervalTime) := measurable_id.add_const _
    rw [Kernel.map_apply _ hF.measurable,crossoverCholeskyDiagonalEndpointDensityKernel_apply,
      crossoverCholeskyDiagonalPinnedKernel_apply,Measure.map_smul _ hF.measurable.aemeasurable,
      ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hF.measurable hShift]
    rfl
  have hTest (y : ℝ) : (∫ x,f x ∂((crossoverCholeskyDiagonalEndpointDensityKernel T v).map F) y)=
      gaussianPDFReal (T*v) (T/4).toNNReal y*(∫ x,f x ∂(Q y:Measure X[1])) := by
    rw [hEq,integral_smul_measure,gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    rfl
  convert hG.mul ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hQ) using 1
  exact funext hTest

theorem continuous_crossoverCholeskyEndpointFiniteMeasure {T : ℝ} (hT : 0<T) (v : ℕ→ℝ)
    (k : ℕ) : Continuous (crossoverCholeskyEndpointFiniteMeasure hT v k) := by
  induction k with
  | zero =>
    apply FiniteMeasure.continuous_iff_forall_continuous_integral.mpr
    intro f
    exact continuous_integral_crossoverCholeskyEndpointDensityKernel_zeroRank T (v 0) f
  | succ k ih =>
    apply FiniteMeasure.continuous_iff_forall_continuous_integral.mpr
    intro f
    let j := k+1
    let μ (p : Y[k+1]) := crossoverCholeskyEndpointFiniteMeasure hT v k p.1
    let L := crossoverCholeskyJointEndpointRowKernel j (Nat.succ_pos k) hT (v j)
    let F (q : Y[k+1]×X[j]) := ∫ x,f x ∂L ((q.2,q.1.2.1),q.1.2.2)
    have hF : Continuous F :=
      (continuous_integral_crossoverCholeskyJointEndpointRowKernel j (Nat.succ_pos k) hT (v j) f).comp
        ((continuous_snd.prodMk continuous_fst.snd.fst).prodMk continuous_fst.snd.snd)
    have hEq (p : Y[k+1]) : (∫ x,f x ∂(crossoverCholeskyEndpointFiniteMeasure hT v (k+1) p:Measure X[j+1]))=
        ∫ x,F (p,x) ∂(μ p:Measure X[j]) := by
      let G (x : X[j]) := ((x,p.2.1),p.2.2)
      let K := L.comap G ((measurable_id.prodMk measurable_const).prodMk measurable_const)
      let D := Kernel.const Unit (μ p:Measure X[j])
      have hComp : (K ∘ₖ D) ()=crossoverCholeskyEndpointDensityKernel hT v (k+1) p := by
        rw [Kernel.comp_apply,Kernel.const_apply,crossoverCholeskyEndpointDensityKernel_succ_apply]
        rfl
      have hI : Integrable f ((K ∘ₖ D) ()) := by
        rw [hComp]
        let := isFiniteMeasure_crossoverCholeskyEndpointDensityKernel hT v (k+1) p
        exact f.integrable _
      change (∫ x,f x ∂crossoverCholeskyEndpointDensityKernel hT v (k+1) p)=_
      rw [← hComp,Kernel.integral_comp hI,Kernel.const_apply]
      rfl
    simp_rw [hEq]
    apply continuous_integral_finiteMeasure_testFamily_of_locally_bounded_sq μ (ih.comp continuous_fst) F hF
    intro p
    obtain ⟨R,hR⟩ := eventually_crossoverCholeskyBoundedDiagonalEndpoints (k+1) p
    obtain ⟨A,hA,hArow⟩ := exists_norm_integral_crossoverCholeskyJointEndpointRowKernel_bound
      j (Nat.succ_pos k) hT (v j) R f
    obtain ⟨M,hM,hMo⟩ := exists_integral_exp_norm_crossoverCholeskyEndpointDensityKernel_bound hT v k R
      (show 0≤4*(j:ℝ) by positivity)
    refine ⟨A^2*M,by positivity,hR.mono ?_⟩
    intro q hq
    obtain ⟨hI,hMbd⟩ := hMo q.1 hq.1
    have hDom : Integrable (fun x : X[j] ↦ A^2*Real.exp (4*(j:ℝ)*‖x.1‖)) (μ q:Measure X[j]) :=
      hI.const_mul _
    have hLe (x : X[j]) : ‖F (q,x)‖^2≤A^2*Real.exp (4*(j:ℝ)*‖x.1‖) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hArow ((x,q.2.1),q.2.2) hq.2) 2
      convert h using 1
      rw [mul_pow,← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    have hJ : Integrable (fun x ↦ ‖F (q,x)‖^2) (μ q:Measure X[j]) := by
      apply hDom.mono' (((hF.comp (continuous_const.prodMk continuous_id)).norm.pow 2).measurable.aestronglyMeasurable)
      exact ae_of_all _ fun x ↦ by
        change ‖‖F (q,x)‖^2‖≤_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hLe x
    refine ⟨hJ,(integral_mono hJ hDom hLe).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hMbd (sq_nonneg _)

end NHBandPoisson
