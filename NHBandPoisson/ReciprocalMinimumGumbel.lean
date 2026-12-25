module

public import NHBandPoisson.ExponentialMaximumGumbel
public import NHBandPoisson.RareEventSurvivalLimit

/-! A positive law with lower tail proportional to exp(-β/x)
has a Gumbel limit for the centered reciprocal of its sample minimum. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

def finiteRealMinimum (W : ℕ) (x : Fin W → ℝ) : ℝ :=
  -finiteRealMaximum W (fun i ↦ -x i)

theorem continuous_finiteRealMinimum (W : ℕ) : Continuous (finiteRealMinimum W) :=
  ((continuous_finiteRealMaximum W).comp (continuous_pi fun i ↦ (continuous_apply i).neg)).neg

theorem le_finiteRealMinimum_iff {W : ℕ} (hW : 0 < W) (x : Fin W → ℝ) (t : ℝ) :
    t ≤ finiteRealMinimum W x ↔ ∀ i, t ≤ x i := by
  have hEq : t ≤ -finiteRealMaximum W (fun i ↦ -x i) ↔
      finiteRealMaximum W (fun i ↦ -x i) ≤ -t := by constructor <;> intro h <;> linarith
  rw [finiteRealMinimum,hEq,finiteRealMaximum_le_iff hW]
  simp only [neg_le_neg_iff]

def centeredReciprocalMinimum (β C : ℝ) (W : ℕ) (x : Fin W → ℝ) : ℝ :=
  β/finiteRealMinimum W x-Real.log (C*(W:ℝ))

theorem measurable_centeredReciprocalMinimum (β C : ℝ) (W : ℕ) :
    Measurable (centeredReciprocalMinimum β C W) :=
  (measurable_const.div (continuous_finiteRealMinimum W).measurable).sub measurable_const

def centeredReciprocalMinimumLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (β C : ℝ) (W : ℕ) :
    ProbabilityMeasure ℝ :=
  observationLaw (Measure.pi (fun _ : Fin W ↦ μ)) (measurable_centeredReciprocalMinimum β C W)

theorem real_centeredReciprocalMinimumLaw_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 < x) {β C : ℝ} {W : ℕ} (hW : 0 < W) (t : ℝ)
    (ht : 0 < t+Real.log (C*(W:ℝ))) :
    (centeredReciprocalMinimumLaw μ β C W : Measure ℝ).real (Iic t) =
      (μ.real (Ici (β/(t+Real.log (C*(W:ℝ))))))^W := by
  let P := Measure.pi (fun _ : Fin W ↦ μ)
  let r := t+Real.log (C*(W:ℝ))
  have hPos : ∀ᵐ x : Fin W → ℝ ∂P, ∀ i, 0 < x i :=
    Filter.eventually_all.mpr fun i ↦
      (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin W ↦ μ) (i:=i)).eventually hμ
  have hSet : (centeredReciprocalMinimum β C W ⁻¹' Iic t) =ᵐ[P]
      univ.pi (fun _ : Fin W ↦ Ici (β/r)) := by
    filter_upwards [hPos] with x hx
    apply propext
    have hMin : 0 < finiteRealMinimum W x := by
      have hN : (Finset.univ : Finset (Fin W)).Nonempty := ⟨⟨0,hW⟩,Finset.mem_univ _⟩
      unfold finiteRealMinimum finiteRealMaximum
      rw [dite_eq_left hN,neg_pos,Finset.sup'_lt_iff]
      exact fun i _ ↦ neg_neg_of_pos (hx i)
    change β/finiteRealMinimum W x-Real.log (C*(W:ℝ)) ≤ t ↔
      x ∈ univ.pi (fun _ : Fin W ↦ Ici (β/r))
    rw [sub_le_iff_le_add]
    simp only [mem_univ_pi,mem_Ici]
    rw [← le_finiteRealMinimum_iff hW,div_le_iff₀ hMin,div_le_iff₀ ht,mul_comm r]
  change (P.map (centeredReciprocalMinimum β C W)).real (Iic t) = _
  rw [map_measureReal_apply (measurable_centeredReciprocalMinimum β C W) measurableSet_Iic,
    measureReal_def,measure_congr hSet]
  unfold P
  rw [Measure.pi_pi,ENNReal.toReal_prod,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

theorem real_centeredReciprocalMinimumLaw_Iic_of_no_atom {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 < x) {β C : ℝ} {W : ℕ} (hW : 0 < W) (t : ℝ)
    (ht : 0 < t+Real.log (C*(W:ℝ))) (hAtom : μ {β/(t+Real.log (C*(W:ℝ)))} = 0) :
    (centeredReciprocalMinimumLaw μ β C W : Measure ℝ).real (Iic t) =
      (1-μ.real (Iic (β/(t+Real.log (C*(W:ℝ))))))^W := by
  rw [real_centeredReciprocalMinimumLaw_Iic hμ hW t ht]
  congr 1
  rw [← compl_Iio,probReal_compl_eq_one_sub measurableSet_Iio]
  congr 1
  exact congrArg ENNReal.toReal (measure_congr (Iio_ae_eq_Iic' hAtom))


def reciprocalMinimumThreshold (β C t : ℝ) (W : ℕ) : ℝ :=
  β/(t+Real.log (C*(W:ℝ)))

theorem tendsto_reciprocalMinimumLogScale_atTop {C : ℝ} (hC : 0 < C) (t : ℝ) :
    Tendsto (fun W : ℕ ↦ t+Real.log (C*(W:ℝ))) atTop atTop :=
  tendsto_atTop_add_const_left _ _
    (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hC))

theorem tendsto_reciprocalMinimumThreshold_nhdsGT_zero {β C : ℝ}
    (hβ : 0 < β) (hC : 0 < C) (t : ℝ) :
    Tendsto (reciprocalMinimumThreshold β C t) atTop (𝓝[>] (0:ℝ)) := by
  have hR := tendsto_reciprocalMinimumLogScale_atTop hC t
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h := (tendsto_inv_atTop_zero.comp hR).const_mul β
    change Tendsto (fun W : ℕ ↦ β/(t+Real.log (C*(W:ℝ)))) atTop (𝓝 0)
    simpa only [mul_zero,div_eq_mul_inv,Function.comp_def] using h
  · exact (hR.eventually_gt_atTop 0).mono fun _ hw ↦ div_pos hβ hw

theorem tendsto_mul_measureReal_Iic_reciprocalMinimumThreshold {μ : Measure ℝ}
    {β C : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*μ.real (Iic x)) (𝓝[>] (0:ℝ)) (𝓝 C))
    (t : ℝ) :
    Tendsto (fun W : ℕ ↦ (W:ℝ)*μ.real (Iic (reciprocalMinimumThreshold β C t W)))
      atTop (𝓝 (Real.exp (-t))) := by
  let r (W : ℕ) := t+Real.log (C*(W:ℝ))
  let θ := reciprocalMinimumThreshold β C t
  have hR := tendsto_reciprocalMinimumLogScale_atTop hC t
  have h := (hTail.comp (tendsto_reciprocalMinimumThreshold_nhdsGT_zero hβ hC t)).mul_const
    (Real.exp (-t)/C)
  rw [show C*(Real.exp (-t)/C) = Real.exp (-t) by field_simp [hC.ne']] at h
  refine h.congr' ?_
  filter_upwards [hR.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with W hR hW
  have hW' : 0 < (W:ℝ) := by exact_mod_cast hW
  have hR' : 0 < r W := hR
  change (Real.exp (β/θ W)*μ.real (Iic (θ W)))*(Real.exp (-t)/C) = (W:ℝ)*μ.real (Iic (θ W))
  have he : β/θ W = r W := by
    change β/(β/r W) = r W
    field_simp [hβ.ne',hR'.ne']
  rw [he,show r W = t+Real.log (C*(W:ℝ)) from rfl,
    Real.exp_add,Real.exp_log (mul_pos hC hW'),Real.exp_neg]
  field_simp [hC.ne',(Real.exp_pos t).ne']

theorem tendsto_real_centeredReciprocalMinimumLaw_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hAtom : ∀ x, μ {x} = 0) {β C : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*μ.real (Iic x)) (𝓝[>] (0:ℝ)) (𝓝 C))
    (t : ℝ) :
    Tendsto (fun W : ℕ ↦ (centeredReciprocalMinimumLaw μ β C W : Measure ℝ).real (Iic t)) atTop
      (𝓝 ((standardGumbelLaw : Measure ℝ).real (Iic t))) := by
  rw [real_standardGumbelLaw_Iic]
  let p (W : ℕ) := μ.real (Iic (reciprocalMinimumThreshold β C t W))
  have hp : ∀ᶠ W : ℕ in atTop, p W ∈ Icc (0:ℝ) 1 :=
    Eventually.of_forall fun W ↦ ⟨measureReal_nonneg,
      (measureReal_mono (μ:=μ) (subset_univ (Iic (reciprocalMinimumThreshold β C t W)))).trans_eq probReal_univ⟩
  have h := tendsto_survival_pow_of_tendsto_mul (Real.exp_pos (-t)).le hp
    (tendsto_mul_measureReal_Iic_reciprocalMinimumThreshold hβ hC hTail t)
  refine h.congr' ?_
  filter_upwards [(tendsto_reciprocalMinimumLogScale_atTop hC t).eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with W hR hW
  exact (real_centeredReciprocalMinimumLaw_Iic_of_no_atom hμ hW t hR (hAtom _)).symm

theorem tendsto_centeredReciprocalMinimumLaw {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hAtom : ∀ x, μ {x} = 0) {β C : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*μ.real (Iic x)) (𝓝[>] (0:ℝ)) (𝓝 C)) :
    Tendsto (centeredReciprocalMinimumLaw μ β C) atTop (𝓝 standardGumbelLaw) :=
  tendsto_realProbabilityMeasure_of_Iic _ _
    (tendsto_real_centeredReciprocalMinimumLaw_Iic hμ hAtom hβ hC hTail)

end NHBandPoisson
