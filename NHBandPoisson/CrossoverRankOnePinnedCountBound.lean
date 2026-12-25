module

public import NHBandPoisson.CrossoverRankOneComplementPalm
public import NHBandPoisson.CrossoverRankOneExponentialCount
public import NHBandPoisson.CrossoverCircleProbability

/-! Jensen's inequality and the two-source coarea give the finite
exponential count bound on each pinned fibre. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric
open scoped NNReal ENNReal

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "M" => Matrix (Fin m) (Fin m) ℂ
variable (d : (Fin 1 ⊕ Fin m)≃Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Ω" => U × SchurFlagSplitRows S q

set_option maxHeartbeats 800000 in
private theorem sFinite_crossoverRankOneHaarPinMeasure (a : ℂ) :
    SFinite (crossoverRankOneHaarPinMeasure d q a) := by
  let ν := schurFlagRegressionSampleLaw S q (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let : SFinite ν := by unfold ν schurFlagRegressionSampleLaw; infer_instance
  let K (p : Ω) := crossoverRankOnePinConstraint d q a p.1
  change SFinite (ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) •
    ((complexUnitaryHaar R).prod ν).withDensity K)
  infer_instance

set_option maxHeartbeats 900000 in
private theorem measurable_crossoverRankOnePinnedDet_testSource (a ε : ℂ) :
    Measurable (fun p : (Ω) × ℂ ↦ crossoverRankOnePinnedDet d q a (a+ε*p.2) p.1) := by
  let B := crossoverRankOnePinnedComplement d q a
  have hB : Measurable B := measurable_crossoverRankOnePinnedComplement d q a
  let X (p : (Ω) × ℂ) : M := B p.1-(a+ε*p.2) • (1:M)
  have hX : Measurable X := by
    apply Measurable.of_eval_matrix
    intro i j
    change Measurable (fun p : (Ω) × ℂ ↦ X p i j)
    simp only [X,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    have hE : Measurable (fun p : (Ω) × ℂ ↦ B p.1 i j) := hB.eval_matrix.comp measurable_fst
    have hA : Measurable (fun p : (Ω) × ℂ ↦ (a+ε*p.2)*(1:M) i j) :=
      (measurable_const.add (measurable_snd.const_mul ε)).mul measurable_const
    exact hE.sub hA
  change Measurable (fun p : Ω × ℂ ↦ (X p).det)
  exact (continuous_id.matrix_det.measurable).comp hX

set_option maxHeartbeats 2300000 in
theorem lintegral_crossoverRankOneHaarPinMeasure_exp_count_le_tilted
    (a ε c : ℂ) (hε : ε≠0) {r s : ℝ} (hr : 0<r) (hs : 0≤s)
    (K : Ω→ℝ) (hK : ∀ᵐ p ∂crossoverRankOneHaarPinMeasure d q a,
      K p≤crossoverClosedDiskCount r (ε⁻¹ • (crossoverRankOnePinnedComplement d q a p-a • 1)))
    (C : ℝ≥0∞)
    (hCircle : ∀ z∈sphere (0:ℂ) (r*Real.exp (s/2)),
       ENNReal.ofReal (‖Complex.exp (c*z)‖^2)*crossoverRankOnePinTestIntensity d q a (a+ε*z)≤C) :
    (∫⁻ p,ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a a p‖^2*Real.exp (s*K p))
      ∂crossoverRankOneHaarPinMeasure d q a)≤C := by
  let μ := crossoverRankOneHaarPinMeasure d q a
  let : SFinite μ := sFinite_crossoverRankOneHaarPinMeasure d q a
  let R₀ := r*Real.exp (s/2)
  let F (p : (Ω) × ℂ) : ℝ := ‖Complex.exp (c*p.2)*crossoverRankOnePinnedDet d q a (a+ε*p.2) p.1‖^2
  have hR : 0<R₀ := mul_pos hr (Real.exp_pos _)
  have hMeas : Measurable F :=
    (((Complex.continuous_exp.measurable.comp (measurable_snd.const_mul c)).mul
      (measurable_crossoverRankOnePinnedDet_testSource d q a ε)).norm).pow_const 2
  have hCont (p : Ω) : Continuous (fun z ↦ F (p,z)) := by
    let B : M := crossoverRankOnePinnedComplement d q a p
    let T (z : ℂ) : M := B-(a+ε*z) • (1:M)
    change Continuous (fun z : ℂ ↦ ‖Complex.exp (c*z)*(T z).det‖^2)
    have hA : Continuous (fun z : ℂ ↦ a+ε*z) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have h : Continuous (fun z : ℂ ↦ (a+ε*z) • (1:M)) :=
      hA.smul (continuous_const (y:=(1:M)))
    have hT : Continuous T := (continuous_const (y:=B)).sub h
    exact ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).mul hT.matrix_det).norm.pow 2
  have hNonneg (p : Ω) (z : ℂ) : 0≤F (p,z) := sq_nonneg _
  let f (p : Ω) := ‖crossoverRankOnePinnedDet d q a a p‖^2*Real.exp (s*K p)
  have hPoint : ∀ᵐ p ∂μ, f p≤Real.circleAverage (fun z ↦ F (p,z)) 0 R₀ := by
    filter_upwards [hK] with p hp
    have h := crossover_norm_sq_mul_exp_closedDiskCount_le_tiltedCircleAverage
      (crossoverRankOnePinnedComplement d q a p) a ε c hε hr hs
    calc
      _ ≤ ‖crossoverRankOnePinnedDet d q a a p‖^2*
          Real.exp (s*crossoverClosedDiskCount r (ε⁻¹ • (crossoverRankOnePinnedComplement d q a p-a • 1))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp hs)) (sq_nonneg _)
      _ ≤ _ := h
  change (∫⁻ p,ENNReal.ofReal (f p) ∂μ)≤C
  refine lintegral_le_of_le_circleAverage hR hMeas hCont hNonneg hPoint ?_
  intro z hz
  change (∫⁻ p,ENNReal.ofReal (‖Complex.exp (c*z)*crossoverRankOnePinnedDet d q a (a+ε*z) p‖^2) ∂μ)≤C
  simp_rw [norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg ‖Complex.exp (c*z)‖)]
  rw [lintegral_const_mul'' _ ((measurable_crossoverRankOnePinnedDet d q a (a+ε*z)).norm.pow_const 2).ennreal_ofReal.aemeasurable,
    lintegral_crossoverRankOneHaarPinMeasure_testDet d q a]
  exact hCircle z hz

set_option maxHeartbeats 2300000 in
theorem lintegral_crossoverRankOneHaarPinMeasure_exp_count_le
    (a ε : ℂ) (hε : ε≠0) {r s : ℝ} (hr : 0<r) (hs : 0≤s)
    (K : Ω→ℝ) (hK : ∀ᵐ p ∂crossoverRankOneHaarPinMeasure d q a,
      K p≤crossoverClosedDiskCount r (ε⁻¹ • (crossoverRankOnePinnedComplement d q a p-a • 1)))
    (C : ℝ≥0∞)
    (hCircle : ∀ z∈sphere (0:ℂ) (r*Real.exp (s/2)),
       crossoverRankOnePinTestIntensity d q a (a+ε*z)≤C) :
    (∫⁻ p,ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a a p‖^2*Real.exp (s*K p))
      ∂crossoverRankOneHaarPinMeasure d q a)≤C := by
  apply lintegral_crossoverRankOneHaarPinMeasure_exp_count_le_tilted d q a ε 0 hε hr hs K hK C
  simpa only [zero_mul,Complex.exp_zero,norm_one,one_pow,ENNReal.ofReal_one,one_mul] using hCircle

end NHBandPoisson
