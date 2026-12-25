module

public import NHBandPoisson.FiniteObservationLaplaceConvergence
public import NHBandPoisson.PoissonIIDConditioned
public import NHBandPoisson.ConditionedObservationLaw

/-! If the total mass of a finite observation is a fixed multiple of
an integer count, its weak law also controls the fixed-count laws. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

namespace NHBandPoisson.FiniteBorelObservation

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

def laplaceBoundedTest (f : Test X) : BoundedContinuousFunction (FiniteBorelObservation X) ℝ :=
  (BoundedContinuousFunction.mkOfCompact ⟨Subtype.val,continuous_subtype_val⟩).compContinuous
    ⟨fun x ↦ laplace x f,(continuous_apply f).comp continuous_laplace⟩

private def countTilt (f : Test X) (c q : ℝ) : Test X :=
  f+BoundedContinuousFunction.const X (-Real.log q/c).toNNReal

private theorem laplace_countTilt (f : Test X) {c q : ℝ} (hc : 0<c) (hq : q∈Ioo (0:ℝ) 1)
    (p : FiniteBorelObservation X) (n : ℕ) (hMass : (p.finiteMeasure:Measure X).real univ=c*(n:ℝ)) :
    (laplace p (countTilt f c q):ℝ)=q^n*(laplace p f:ℝ) := by
  unfold countTilt
  rw [laplace_add,laplace_coe_eq_exp_integral p (BoundedContinuousFunction.const X _)]
  simp only [BoundedContinuousFunction.const_apply,integral_const,smul_eq_mul]
  rw [hMass,Real.coe_toNNReal _ (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hq.1.le hq.2.le)) hc.le)]
  rw [show -(c*(n:ℝ)*(-Real.log q/c))=(n:ℝ)*Real.log q by field_simp,
    Real.exp_nat_mul,Real.exp_log hq.1,mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {Ωₙ : ℕ→Type*} [∀ n,MeasurableSpace (Ωₙ n)]

theorem tendsto_weightedLaplaceAtom_of_weak
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (μₙ : ∀ n,Measure (Ωₙ n)) [∀ n,IsProbabilityMeasure (μₙ n)]
    {Y : Ω→FiniteBorelObservation X} {Yₙ : ∀ n,Ωₙ n→FiniteBorelObservation X}
    (hY : Measurable Y) (hYₙ : ∀ n,Measurable (Yₙ n))
    (hWeak : Tendsto (fun n ↦ observationLaw (μₙ n) (hYₙ n)) atTop (𝓝 (observationLaw μ hY)))
    {C : Ω→ℕ} {Cₙ : ∀ n,Ωₙ n→ℕ} (hC : Measurable C) (hCₙ : ∀ n,Measurable (Cₙ n))
    {c : ℝ} (hc : 0<c)
    (hRead : ∀ x,((Y x).finiteMeasure:Measure X).real univ=c*(C x:ℝ))
    (hReadₙ : ∀ n x,((Yₙ n x).finiteMeasure:Measure X).real univ=c*(Cₙ n x:ℝ))
    (f : Test X) (m : ℕ) :
    Tendsto (fun n ↦ weightedCountAtom (μₙ n) (Cₙ n) (fun x ↦ (laplace (Yₙ n x) f:ℝ)) m)
      atTop (𝓝 (weightedCountAtom μ C (fun x ↦ (laplace (Y x) f:ℝ)) m)) := by
  let F := laplaceBoundedTest f
  have hF : Measurable (fun p : FiniteBorelObservation X ↦ (laplace p f:ℝ)) := F.continuous.measurable
  refine tendsto_weightedCountAtom_of_generating μₙ μ hCₙ (fun n ↦ hF.comp (hYₙ n))
    (fun n x ↦ (laplace (Yₙ n x) f).property) hC (hF.comp hY) (fun x ↦ (laplace (Y x) f).property) ?_ m
  intro q hq
  let g := countTilt f c q
  let G := laplaceBoundedTest g
  have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak G
  have hL n : (∫ p,G p ∂observationLaw (μₙ n) (hYₙ n))=
      ∫ x,(laplace (Yₙ n x) g:ℝ) ∂μₙ n :=
    integral_map (μ:=μₙ n) (hYₙ n).aemeasurable G.continuous.measurable.aestronglyMeasurable
  have hR : (∫ p,G p ∂observationLaw μ hY)=∫ x,(laplace (Y x) g:ℝ) ∂μ :=
    integral_map (μ:=μ) hY.aemeasurable G.continuous.measurable.aestronglyMeasurable
  have hL' n x : (laplace (Yₙ n x) g:ℝ)=q^(Cₙ n x)*(laplace (Yₙ n x) f:ℝ) :=
    laplace_countTilt f hc hq (Yₙ n x) (Cₙ n x) (hReadₙ n x)
  have hR' x : (laplace (Y x) g:ℝ)=q^(C x)*(laplace (Y x) f:ℝ) :=
    laplace_countTilt f hc hq (Y x) (C x) (hRead x)
  simp_rw [hL,hR,hL',hR'] at hT
  exact hT

private theorem integral_conditionedObservationLaplace_of_pos
    {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    {Y : Z→FiniteBorelObservation X} (hY : Measurable Y) (C : Z→ℕ) (m : ℕ)
    (hPos : 0<ν.real {x | C x=m}) (f : Test X) :
    (∫ p,(laplace p f:ℝ) ∂conditionedObservationLaw ν hY {x | C x=m})=
      weightedCountAtom ν C (fun x ↦ (laplace (Y x) f:ℝ)) m/ν.real {x | C x=m} := by
  have hP : ν {x | C x=m}≠0 := fun hz ↦ hPos.ne' (by simp [measureReal_def,hz])
  rw [conditionedObservationLaw_toMeasure_of_ne_zero ν hY hP]
  have hm : Measurable (fun p : FiniteBorelObservation X ↦ (laplace p f:ℝ)) :=
    (laplaceBoundedTest f).continuous.measurable
  rw [integral_map (μ:=cond ν {x | C x=m}) hY.aemeasurable hm.aestronglyMeasurable,
    integral_cond_eq_weightedCountAtom_div ν C (fun x ↦ (laplace (Y x) f:ℝ)) m]

theorem tendsto_conditionedObservationLaw_of_weak_and_mass [HasOuterApproxClosed X]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (μₙ : ∀ n,Measure (Ωₙ n)) [∀ n,IsProbabilityMeasure (μₙ n)]
    {Y : Ω→FiniteBorelObservation X} {Yₙ : ∀ n,Ωₙ n→FiniteBorelObservation X}
    (hY : Measurable Y) (hYₙ : ∀ n,Measurable (Yₙ n))
    (hWeak : Tendsto (fun n ↦ observationLaw (μₙ n) (hYₙ n)) atTop (𝓝 (observationLaw μ hY)))
    {C : Ω→ℕ} {Cₙ : ∀ n,Ωₙ n→ℕ} (hC : Measurable C) (hCₙ : ∀ n,Measurable (Cₙ n))
    {c : ℝ} (hc : 0<c)
    (hRead : ∀ x,((Y x).finiteMeasure:Measure X).real univ=c*(C x:ℝ))
    (hReadₙ : ∀ n x,((Yₙ n x).finiteMeasure:Measure X).real univ=c*(Cₙ n x:ℝ))
    (m : ℕ) (hPos : 0<μ.real {x | C x=m})
    (hRegular : (conditionedObservationLaw μ hY {x | C x=m}:Measure (FiniteBorelObservation X)).InnerRegularWRT
      IsCompact IsOpen) :
    Tendsto (fun n ↦ conditionedObservationLaw (μₙ n) (hYₙ n) {x | Cₙ n x=m}) atTop
      (𝓝 (conditionedObservationLaw μ hY {x | C x=m})) := by
  have hT (f : Test X) := tendsto_weightedLaplaceAtom_of_weak μ μₙ hY hYₙ hWeak hC hCₙ hc hRead hReadₙ f m
  have hD : Tendsto (fun n ↦ (μₙ n).real {x | Cₙ n x=m}) atTop (𝓝 (μ.real {x | C x=m})) := by
    simpa only [laplace_zero,weightedCountAtom,setIntegral_const,smul_eq_mul,mul_one] using hT 0
  have hPos' : ∀ᶠ n in atTop,0<(μₙ n).real {x | Cₙ n x=m} := (tendsto_order.mp hD).1 0 hPos
  apply tendsto_of_laplace hRegular
  intro f
  have hComp : Tendsto (fun n ↦ ∫ p,(laplace p f:ℝ) ∂conditionedObservationLaw (μₙ n) (hYₙ n) {x | Cₙ n x=m})
      atTop (𝓝 (weightedCountAtom μ C (fun x ↦ (laplace (Y x) f:ℝ)) m/μ.real {x | C x=m})) := by
    apply ((hT f).div hD hPos.ne').congr'
    filter_upwards [hPos'] with n hn
    exact (integral_conditionedObservationLaplace_of_pos (μₙ n) (hYₙ n) (Cₙ n) m hn f).symm
  exact (congrArg nhds (integral_conditionedObservationLaplace_of_pos μ hY C m hPos f).symm) ▸ hComp

end NHBandPoisson.FiniteBorelObservation
