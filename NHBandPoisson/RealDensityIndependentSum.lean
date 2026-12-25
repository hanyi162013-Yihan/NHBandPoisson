module

public import NHBandPoisson.RealDensityDerivativeChain
public import NHBandPoisson.IndependentRealSumWithShift

/-! Independent addition preserves the derivative bounds. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory

namespace NHBandPoisson.RealDensityDerivativeChain

def add_independentProbabilityLaw {P : ProbabilityMeasure ℝ} {m : ℕ}
    (D : RealDensityDerivativeChain (P : Measure ℝ) m) (Q : ProbabilityMeasure ℝ) :
    RealDensityDerivativeChain (independentRealSumWithShiftLaw 0 P Q : Measure ℝ) m :=
  let μ := (P : Measure ℝ).prod (Q : Measure ℝ)
  have h : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) μ :=
    indepFun_prod measurable_id measurable_id
  ((D.congr (measurePreserving_fst (μ:=(P : Measure ℝ)) (ν:=(Q : Measure ℝ))).map_eq.symm)
    |>.add_indepFun measurable_fst measurable_snd h).congr (by
    change μ.map (fun p ↦ p.1+p.2) = μ.map (fun p ↦ 0+p.1+p.2)
    simp only [zero_add])

theorem add_independentProbabilityLaw_value {P : ProbabilityMeasure ℝ} {m : ℕ}
    (D : RealDensityDerivativeChain (P : Measure ℝ) m) (Q : ProbabilityMeasure ℝ)
    {j : ℕ} (hj : j ≤ m) (t : ℝ) :
    (D.add_independentProbabilityLaw Q).value j t = ∫ y, D.value j (t-y) ∂(Q : Measure ℝ) := by
  let μ := (P : Measure ℝ).prod (Q : Measure ℝ)
  let F (y : ℝ) := D.value j (t-y)
  change (∫ p, F p.2 ∂μ) = _
  have hF : Measurable F := (D.bounds j hj).translation.measurable.comp (measurable_const.sub measurable_id)
  have hM : MeasurePreserving Prod.snd μ (Q : Measure ℝ) := measurePreserving_snd
  have he := integral_map (μ:=μ) measurable_snd.aemeasurable hF.aestronglyMeasurable
  rw [hM.map_eq] at he
  exact he.symm

theorem add_independentProbabilityLaw_sub_le_mean {P : ProbabilityMeasure ℝ} {m : ℕ}
    (D : RealDensityDerivativeChain (P : Measure ℝ) m) (Q : ProbabilityMeasure ℝ)
    (hQ : ∀ᵐ y ∂(Q : Measure ℝ), 0 ≤ y) (hI : Integrable id (Q : Measure ℝ))
    {j : ℕ} (hj : j ≤ m) :
    let e := D.bound j*(∫ y, y ∂(Q : Measure ℝ))
    (∀ t, |(D.add_independentProbabilityLaw Q).value j t-D.value j t| ≤ e) ∧
      (∫ t, |(D.add_independentProbabilityLaw Q).value j t-D.value j t|) ≤ e := by
  intro e
  let q := (Q : Measure ℝ)
  let K := D.bound j
  let f := D.value j
  have hB : DensityDerivativeBounds f K := D.bounds j hj
  have hAbs : (∫ y, |(y:ℝ)| ∂q) = ∫ y, y ∂q :=
    integral_congr_ae (hQ.mono fun _ hy ↦ abs_of_nonneg hy)
  have hC (t : ℝ) : (∫ _ : ℝ, f t ∂q) = f t := by rw [integral_const,probReal_univ,one_smul]
  constructor
  · intro t
    rw [D.add_independentProbabilityLaw_value Q hj]
    change |(∫ y, f (t-y) ∂q)-f t| ≤ _
    have hI₁ : Integrable (fun y : ℝ ↦ f (t-y)) q := hB.integrable_shift_value q measurable_id t
    have hI₂ : Integrable (fun _ : ℝ ↦ f t) q := integrable_const (f t)
    rw [← hC t,← integral_sub hI₁ hI₂]
    refine abs_integral_le_integral_abs.trans ?_
    have he : e = K*(∫ y : ℝ, |y| ∂q) := congrArg (K*·) hAbs.symm
    rw [he,← integral_const_mul]
    apply integral_mono (hI₁.sub hI₂).abs (hI.abs.const_mul K)
    intro y
    have h := hB.lipschitz (t-y) t
    simpa only [Pi.sub_apply,sub_sub_cancel_left,abs_neg,id_eq] using h
  · have h := hB.translation.integral_abs_shift_sub_le q (Y:=id) (Z:=fun _ ↦ (0:ℝ)) measurable_id
      measurable_const (by simpa only [id_eq,sub_zero] using hI.abs)
    simp_rw [id_eq,sub_zero,hC,hAbs] at h
    simp_rw [D.add_independentProbabilityLaw_value Q hj]
    exact h

end NHBandPoisson.RealDensityDerivativeChain
