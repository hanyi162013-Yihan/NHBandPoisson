module

public import NHBandPoisson.CrossoverArcShiftPalmIntensity
public import NHBandPoisson.CrossoverCircleProbability

/-! Jensen's bound for the measurable companion count under the actual
finite pencil Palm probability. -/

@[expose] public noncomputable section

open MeasureTheory Metric Polynomial Real
open scoped ENNReal

namespace NHBandPoisson

theorem eval_crossoverArcPinnedCompanionPolynomial_eq_sub_div (p : ℂ[X]) (u w : ℂ)
    (hw : w≠0) : (crossoverArcPinnedCompanionPolynomial p u).eval w=
      (p.eval (u+w)-p.eval u)/(w*p.derivative.eval u) := by
  let q := p.comp (X+Polynomial.C u)
  have h := congrArg (Polynomial.eval w) q.divX_mul_X_add
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.coeff_zero_eq_eval_zero,q,Polynomial.eval_comp,zero_add] at h
  have hQ : q.divX.eval w=(p.eval (u+w)-p.eval u)/w := (eq_div_iff hw).mpr (by
    have h' := h
    change q.divX.eval w*w+p.eval u=p.eval (w+u) at h'
    rw [add_comm w u] at h'
    exact eq_sub_of_add_eq h')
  unfold crossoverArcPinnedCompanionPolynomial
  rw [Polynomial.eval_mul,Polynomial.eval_C]
  change (p.derivative.eval u)⁻¹*q.divX.eval w=_
  rw [hQ,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

theorem eval_zero_crossoverArcPinnedCompanionPolynomial_eq_inv_mul (p : ℂ[X]) (u : ℂ) :
    (crossoverArcPinnedCompanionPolynomial p u).eval 0=(p.derivative.eval u)⁻¹*p.derivative.eval u := by
  by_cases h : p.derivative.eval u=0
  · simp [crossoverArcPinnedCompanionPolynomial,h]
  · rw [eval_zero_crossoverArcPinnedCompanionPolynomial p u h,inv_mul_cancel₀ h]

theorem measurable_crossoverRingArcCompanionEval {W l : ℕ} (arc : Finset (Fin l))
    (a : Fin l→ℂ) (ε u : ℂ) : Measurable (fun z : BandMatrix W l × ℂ ↦
      (crossoverArcPinnedCompanionPolynomial (crossoverRingArcPencilPolynomial arc z.1 a ε) u).eval z.2) := by
  let p (A : BandMatrix W l) := crossoverRingArcPencilPolynomial arc A a ε
  let D (z : BandMatrix W l × ℂ) := (p z.1).derivative.eval u
  have hD : Measurable D := (continuous_eval_derivative_crossoverRingArcPencil arc a ε).measurable.comp
    (measurable_const.prodMk measurable_fst)
  have hEval : Measurable (fun z : BandMatrix W l × ℂ ↦ (p z.1).eval (u+z.2)) :=
    (continuous_eval_crossoverRingArcPencil arc a ε).measurable.comp
      (measurable_fst.prodMk (measurable_const.add measurable_snd))
  have hEval₀ : Measurable (fun z : BandMatrix W l × ℂ ↦ (p z.1).eval u) :=
    (continuous_eval_crossoverRingArcPencil arc a ε).measurable.comp
      (measurable_fst.prodMk measurable_const)
  let Q (z : BandMatrix W l × ℂ) := if z.2=0 then (D z)⁻¹*D z
    else ((p z.1).eval (u+z.2)-(p z.1).eval u)/(z.2*D z)
  have hQ : Measurable Q := (hD.inv.mul hD).ite (measurableSet_eq_fun measurable_snd measurable_const)
    ((hEval.sub hEval₀).div (measurable_snd.mul hD))
  have he (z : BandMatrix W l × ℂ) : (crossoverArcPinnedCompanionPolynomial (p z.1) u).eval z.2=Q z := by
    by_cases h : z.2=0
    · simpa only [Q,h,ite_true,D] using eval_zero_crossoverArcPinnedCompanionPolynomial_eq_inv_mul (p z.1) u
    · simpa only [Q,h,ite_false,D] using eval_crossoverArcPinnedCompanionPolynomial_eq_sub_div (p z.1) u z.2 h
  change Measurable (fun z : BandMatrix W l × ℂ ↦ (crossoverArcPinnedCompanionPolynomial (p z.1) u).eval z.2)
  simp_rw [he]
  exact hQ

set_option maxHeartbeats 1200000 in
theorem lintegral_crossoverRingArcCompanionCount_le_log_circleMoment {W l : ℕ} (hW : 0<W)
    (arc : Finset (Fin l)) (hArc : arc.Nonempty) (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0)
    (u c : ℂ) {δ C : ℝ} (hδ : 0<δ) (hC : 0<C)
    (hCircle : ∀ w∈sphere (0:ℂ) (2*δ),
      (∫⁻ A : BandMatrix W l,ENNReal.ofReal
        (‖crossoverTiltedPolynomial (crossoverArcPinnedCompanionPolynomial
          (crossoverRingArcPencilPolynomial arc A a ε) u) c w‖^2)
        ∂crossoverRingArcShiftPalmProbability arc a ε u)≤ENNReal.ofReal C) :
    (∫⁻ A : BandMatrix W l,(crossoverArcCompanionEquationCount arc A a ε u δ:ℝ≥0∞)
      ∂crossoverRingArcShiftPalmProbability arc a ε u)≤ENNReal.ofReal (Real.log C/(2*Real.log 2)) := by
  let μ := crossoverRingArcShiftPalmProbability (W:=W) arc a ε u
  let : IsProbabilityMeasure μ := isProbabilityMeasure_crossoverRingArcShiftPalmProbability hW arc hArc a hε u
  let p (A : BandMatrix W l) := crossoverRingArcPencilPolynomial arc A a ε
  let q (A : BandMatrix W l) := crossoverArcPinnedCompanionPolynomial (p A) u
  let n (A : BandMatrix W l) : ℝ := crossoverArcCompanionEquationCount arc A a ε u δ
  let f (A : BandMatrix W l) := (2*Real.log 2)*n A
  let F (z : BandMatrix W l × ℂ) := ‖crossoverTiltedPolynomial (q z.1) c z.2‖^2
  have hL : 0<2*Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hM : Measurable n := (Measurable.of_discrete (f:=fun k : ℕ ↦ (k:ℝ))).comp
    ((measurable_crossoverArcCompanionEquationCount arc a ε δ).comp
      (measurable_id.prodMk measurable_const))
  have hMeas : Measurable f := measurable_const.mul hM
  have hF : Measurable F := by
    unfold F crossoverTiltedPolynomial
    apply Measurable.pow_const _ (2:ℕ)
    exact (((Complex.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).div
      ((measurable_crossoverRingArcCompanionEval arc a ε u).comp
        (measurable_fst.prodMk measurable_const))).mul
      (measurable_crossoverRingArcCompanionEval arc a ε u)).norm
  have hCont (A : BandMatrix W l) : Continuous (fun z ↦ F (A,z)) := by
    unfold F crossoverTiltedPolynomial
    exact (((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).div_const
      ((q A).eval 0)).mul (q A).continuous).norm.pow 2
  have hRoot : ∀ᵐ A ∂μ,u∈crossoverArcSimpleRoots (p A) :=
    (ae_crossoverRingArcShiftPalmMeasure_simpleRoot (W:=W) arc a hε u).filter_mono
      (Measure.ae_mono' Measure.smul_absolutelyContinuous)
  have hPoint : ∀ᵐ A ∂μ,Real.exp (f A)≤circleAverage (fun w ↦ F (A,w)) 0 (2*δ) := by
    filter_upwards [hRoot] with A hA
    have hCount := crossoverArcCompanionEquationCount_le_diskRootCount arc A a ε u δ hA.1 hA.2
    have hQ0 : (q A).eval 0=1 := eval_zero_crossoverArcPinnedCompanionPolynomial (p A) u hA.2
    have hQ := crossover_exp_crossoverArcDiskRootCount_le (q A) c (hQ0 ▸ one_ne_zero) hδ
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hL.le)).trans hQ
    dsimp [n,q,p]
    exact_mod_cast hCount
  have hMoment := lintegral_le_of_le_circleAverage (by positivity : 0<2*δ) hF hCont
    (fun _ _ ↦ sq_nonneg _) hPoint hCircle
  have hE : Integrable (fun A ↦ Real.exp (f A)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (Real.continuous_exp.measurable.comp hMeas).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMoment)
  have hNonneg : 0≤ᵐ[μ] f := ae_of_all _ fun A ↦ mul_nonneg hL.le (Nat.cast_nonneg _)
  have hLog := crossover_integral_logCount_le_log_integral hMeas.aestronglyMeasurable hNonneg hE
    (ae_of_all _ fun _ ↦ le_rfl)
  have hC' : (∫ A,Real.exp (f A) ∂μ)≤C := by
    rw [← ofReal_integral_eq_lintegral_ofReal hE (ae_of_all _ fun _ ↦ Real.exp_nonneg _)] at hMoment
    exact (ENNReal.ofReal_le_ofReal_iff hC.le).mp hMoment
  have hP : 0<∫ A,Real.exp (f A) ∂μ := by
    have h := integral_mono_ae (integrable_const (1:ℝ)) hE
      (hNonneg.mono (fun A hA ↦ Real.one_le_exp_iff.mpr hA))
    exact zero_lt_one.trans_le (by simpa using h)
  have hN : Integrable n μ := (hE.div_const (2*Real.log 2)).mono' hM.aestronglyMeasurable (by
    filter_upwards with A
    have h0 : 0≤n A := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg h0]
    apply (le_div_iff₀ hL).mpr
    have he := Real.add_one_le_exp (f A)
    change (2*Real.log 2)*n A+1≤_ at he
    linarith)
  have hBound : (∫ A,n A ∂μ)≤Real.log C/(2*Real.log 2) := by
    apply (le_div_iff₀ hL).mpr
    have h := hLog.trans (Real.log_le_log hP hC')
    change (∫ A,(2*Real.log 2)*n A ∂μ)≤_ at h
    rw [integral_const_mul,mul_comm] at h
    exact h
  have h := ENNReal.ofReal_le_ofReal hBound
  rw [ofReal_integral_eq_lintegral_ofReal hN (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)] at h
  simpa only [n,ENNReal.ofReal_natCast] using h

end NHBandPoisson
