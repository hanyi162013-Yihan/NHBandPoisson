module

public import NHBandPoisson.QuadraticRingWeightedPrefix
public import NHBandPoisson.CrossoverFreeGaussianWeightedMoments
public import Mathlib.MeasureTheory.Integral.Prod

/-! Freezing a bounded random weight field changes its Gaussian
weighted path by a uniformly controlled even moment. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped Topology

namespace NHBandPoisson

private theorem gaussianWeightedPrefixPath_sub_weights {L : ℕ} (b c : Fin L→ℝ)
    (x : EuclideanSpace ℝ (Fin L)) :
    gaussianWeightedPrefixPath (b-c) x=gaussianWeightedPrefixPath b x-gaussianWeightedPrefixPath c x := by
  ext t
  simp only [ContinuousMap.sub_apply,gaussianWeightedPrefixPath_apply,Pi.sub_apply,sub_mul,mul_sub,
    Finset.sum_sub_distrib]

theorem integrable_prod_of_nonnegative_slice_bound {Ω T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace T] (μ : Measure Ω) (ν : Measure T)
    [IsProbabilityMeasure μ] [SFinite ν] {F : Ω×T→ℝ} (hF : Measurable F)
    (hF₀ : ∀ s,0≤F s) {M : ℝ}
    (hSlice : ∀ᵐ x ∂μ,Integrable (fun y ↦ F (x,y)) ν ∧ (∫ y,F (x,y) ∂ν)≤M) :
    Integrable F (μ.prod ν) ∧ (∫ s,F s ∂μ.prod ν)≤M := by
  have hInnerMeas : Measurable (fun x ↦ ∫ y,‖F (x,y)‖ ∂ν) :=
    hF.norm.stronglyMeasurable.integral_prod_right'.measurable
  have hInner : Integrable (fun x ↦ ∫ y,‖F (x,y)‖ ∂ν) μ := by
    refine (integrable_const M).mono' hInnerMeas.aestronglyMeasurable ?_
    filter_upwards [hSlice] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hy (y : T) : ‖F (x,y)‖=F (x,y) := Real.norm_of_nonneg (hF₀ (x,y))
    simp_rw [hy]
    exact hx.2
  have hInt : Integrable F (μ.prod ν) :=
    (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨hSlice.mono fun _ hx ↦ hx.1,hInner⟩
  refine ⟨hInt,?_⟩
  rw [integral_prod F hInt]
  exact (integral_mono_ae hInt.integral_prod_left (integrable_const M)
    (hSlice.mono fun _ hx ↦ hx.2)).trans_eq (by simp)

set_option maxHeartbeats 2100000 in
private theorem gaussianWeightedPrefixPath_freezing_evenMoment
    {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {L p : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure T) [SFinite ν]
    (u : T→EuclideanSpace ℝ (Fin L)) (hU : Measurable u)
    (b c : Ω→Fin L→ℝ) (hb : Measurable b) (hc : Measurable c)
    {ε M : ℝ} (hApprox : ∀ᵐ x ∂μ,∀ j,|b x j-c x j|≤ε)
    (hDet : ∀ d : Fin L→ℝ,(∀ j,|d j|≤ε) →
      Integrable (fun y ↦ ‖gaussianWeightedPrefixPath d (u y)‖^(p*2)) ν ∧
      (∫ y,‖gaussianWeightedPrefixPath d (u y)‖^(p*2) ∂ν)≤M) :
    let G (s : Ω×T) := ‖gaussianWeightedPrefixPath (b s.1) (u s.2)-
      gaussianWeightedPrefixPath (c s.1) (u s.2)‖^(p*2)
    Integrable G (μ.prod ν) ∧ (∫ s,G s ∂μ.prod ν)≤M := by
  intro G
  let d (x : Ω) := b x-c x
  let F (s : Ω×T) := ‖gaussianWeightedPrefixPath (d s.1) (u s.2)‖^(p*2)
  have hD : Measurable d := hb.sub hc
  let V := (Fin L→ℝ)×EuclideanSpace ℝ (Fin L)
  let U (s : Ω×T) : V := (d s.1,u s.2)
  let P (s : V) := gaussianWeightedPrefixPath s.1 s.2
  have hU' : Measurable U := (hD.comp measurable_fst).prodMk (hU.comp measurable_snd)
  have hP : Continuous P := continuous_gaussianWeightedPrefixPath_joint (ℓ:=L)
  have hPow : Measurable (fun s : V ↦ ‖P s‖^(p*2)) := hP.norm.measurable.pow_const _
  have hF : Measurable F := by
    change Measurable ((fun s : V ↦ ‖P s‖^(p*2)) ∘ U)
    exact hPow.comp hU'
  have hF₀ (s : Ω×T) : 0≤F s := pow_nonneg (norm_nonneg _) _
  have hSlice : ∀ᵐ x ∂μ,Integrable (fun y ↦ F (x,y)) ν ∧
      (∫ y,F (x,y) ∂ν)≤M := by
    filter_upwards [hApprox] with x hx
    exact hDet (d x) hx
  have hEq : G=F := by
    funext s
    change ‖gaussianWeightedPrefixPath (b s.1) (u s.2)-
      gaussianWeightedPrefixPath (c s.1) (u s.2)‖^(p*2)=
        ‖gaussianWeightedPrefixPath (b s.1-c s.1) (u s.2)‖^(p*2)
    rw [gaussianWeightedPrefixPath_sub_weights]
  rw [hEq]
  have hMoment := integrable_prod_of_nonnegative_slice_bound μ ν hF hF₀ hSlice
  exact hMoment

set_option maxHeartbeats 3200000 in
theorem exists_crossover_weightedGaussianPath_freezing_evenMoment {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (p : ℕ) :
    ∃ C>0,∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ {q W : ℝ},0≤q → q≤1-δ → 0<W → ∀ (l : ℕ)
        (b c : Ω→Fin (l+1)→ℝ),Measurable b → Measurable c →
      ∀ {ε : ℝ},0<ε → (∀ᵐ x ∂μ,∀ j,|b x j-c x j|≤ε) →
      let ν : Measure (RingIncrements (l+1)) := quadraticRingGaussianIncrementLaw q W l
      let G (s : Ω×RingIncrements (l+1)) :=
        ‖gaussianWeightedPrefixPath (b s.1) (WithLp.toLp 2 s.2.val)-
          gaussianWeightedPrefixPath (c s.1) (WithLp.toLp 2 s.2.val)‖^(p*2)
      Integrable G (μ.prod ν) ∧ (∫ s,G s ∂μ.prod ν)≤C*(ε*Real.sqrt ((l+1:ℝ)/W))^(p*2) := by
  obtain ⟨C,hC,H⟩ := exists_quadraticRingWeightedPrefix_evenMoments hδ hδ' p
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ q W hq hBulk hW l b c hb hc ε hε hApprox ν G
  let u (x : RingIncrements (l+1)) : EuclideanSpace ℝ (Fin (l+1)) := WithLp.toLp 2 x.val
  have hU : Measurable u :=
    (MeasurableEquiv.toLp 2 (Fin (l+1)→ℝ)).measurable.comp measurable_subtype_coe
  let : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure ((quadraticRingGaussianIncrementLaw q W l :
      ProbabilityMeasure (RingIncrements (l+1))) : Measure (RingIncrements (l+1))))
  exact gaussianWeightedPrefixPath_freezing_evenMoment (p:=p) μ ν u hU b c hb hc hApprox
    (fun d hd ↦ H hq hBulk hW l d hε hd)


set_option maxHeartbeats 3200000 in
theorem exists_crossover_freeWeightedGaussianPath_freezing_evenMoment {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (p : ℕ) :
    ∃ C>0,∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ {q W : ℝ},0≤q → q≤1-δ → 0<W → ∀ (l : ℕ)
        (b c : Ω→Fin (l+1)→ℝ),Measurable b → Measurable c →
      ∀ {ε : ℝ},0<ε → (∀ᵐ x ∂μ,∀ j,|b x j-c x j|≤ε) →
      let ν := quadraticRingReferenceGaussian q W (l+1)
      let G (s : Ω×EuclideanSpace ℝ (Fin (l+1))) :=
        ‖gaussianWeightedPrefixPath (b s.1) s.2-gaussianWeightedPrefixPath (c s.1) s.2‖^(p*2)
      Integrable G (μ.prod ν) ∧ (∫ s,G s ∂μ.prod ν)≤C*(ε*Real.sqrt ((l+1:ℝ)/W))^(p*2) := by
  obtain ⟨C,hC,H⟩ := exists_crossover_freeGaussianWeightedPrefix_evenMoments hδ hδ' p
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ q W hq hBulk hW l b c hb hc ε hε hApprox ν G
  let : IsProbabilityMeasure ν := by unfold ν quadraticRingReferenceGaussian; infer_instance
  exact gaussianWeightedPrefixPath_freezing_evenMoment (p:=p) μ ν id measurable_id b c hb hc hApprox
    (fun d hd ↦ H hq hBulk hW l d hε hd)

end NHBandPoisson
