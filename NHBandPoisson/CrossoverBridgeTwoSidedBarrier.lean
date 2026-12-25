module

public import NHBandPoisson.CrossoverBridgeBarrierTail
public import NHBandPoisson.CrossoverBrownianBridgeReanchor

/-! Time reversal of the continuous Brownian bridge and the two
outward linear barriers used at a centered Palm mark. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverBrownianBridgeReverse : P→L[ℝ]P :=
  ContinuousMap.compCLM ℝ ℝ ⟨unitInterval.symm,unitInterval.continuous_symm⟩

theorem map_crossoverBrownianBridgePathLaw_reverse {T : ℝ} (hT : 0≤T) :
    (crossoverBrownianBridgePathLaw T).map crossoverBrownianBridgeReverse =
      crossoverBrownianBridgePathLaw T := by
  let μ := crossoverBrownianBridgePathLaw T
  let L := crossoverBrownianBridgeReverse
  let : IsGaussian (μ:Measure P) := isGaussian_crossoverBrownianBridgePathLaw T
  let : IsGaussian (μ.map L:Measure P) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact ((IsGaussian.hasGaussianLaw_id (μ:=(μ:Measure P))).map L).isGaussian_map
  apply probabilityMeasure_unitInterval_gaussian_eq_of_covariances (μ.map L) μ
  · intro s
    rw [ProbabilityMeasure.toMeasure_map,integral_map L.continuous.measurable.aemeasurable
      (continuous_eval_const s).aestronglyMeasurable]
    exact integral_crossoverBrownianBridge_eval hT (unitInterval.symm s)
  · exact integral_crossoverBrownianBridge_eval hT
  · intro s t
    rw [ProbabilityMeasure.toMeasure_map,covariance_map_fun (continuous_eval_const s).aestronglyMeasurable
      (continuous_eval_const t).aestronglyMeasurable L.continuous.measurable.aemeasurable]
    change covariance (fun f : P ↦ f (unitInterval.symm s)) (fun f ↦ f (unitInterval.symm t))
      (crossoverBrownianBridgePathLaw T:Measure P) = _
    simp only [μ,covariance_crossoverBrownianBridge_eval hT,unitInterval.coe_symm_eq,
      unitIntervalBridgeCovarianceKernel]
    rcases le_total (s:ℝ) (t:ℝ) with h|h
    · rw [min_eq_right (by linarith),min_eq_left h]
      ring
    · rw [min_eq_left (by linarith),min_eq_right h]
      ring

def crossoverBrownianBridgeBarrierEvent (T b : ℝ) : Set P :=
  {f | ∃ u : unitInterval, b≤(u:ℝ) ∧ T*(u:ℝ)/8≤‖f u-f 0‖}

theorem isClosed_crossoverBrownianBridgeBarrierEvent (T b : ℝ) :
    IsClosed (crossoverBrownianBridgeBarrierEvent T b) := by
  let E : Set (P×unitInterval) := {p | b≤(p.2:ℝ) ∧ T*(p.2:ℝ)/8≤‖p.1 p.2-p.1 0‖}
  have hE : IsClosed E := by
    apply IsClosed.inter
    · exact isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
    · exact isClosed_le (((continuous_subtype_val.comp continuous_snd).const_mul T).div_const 8)
        ((continuous_eval.sub ((continuous_eval_const (0:unitInterval)).comp continuous_fst)).norm)
  have hEq : crossoverBrownianBridgeBarrierEvent T b=Prod.fst '' E := by
    ext f
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨(f,t),ht,rfl⟩
    · rintro ⟨⟨g,t⟩,ht,rfl⟩
      exact ⟨t,ht⟩
  rw [hEq]
  exact isClosedMap_fst_of_compactSpace _ hE

def crossoverBrownianBridgeTwoSidedBarrierEvent (T b : ℝ) : Set P :=
  crossoverBrownianBridgeBarrierEvent T b ∪
    crossoverBrownianBridgeReverse ⁻¹' crossoverBrownianBridgeBarrierEvent T b

theorem exists_measureReal_crossoverBrownianBridge_twoSidedBarrier_le :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ {T : ℝ}, 0<T → ∀ {b : ℝ}, 0<b → 1≤T*b →
      (crossoverBrownianBridgePathLaw T : Measure P).real
        (crossoverBrownianBridgeTwoSidedBarrierEvent T b) ≤ C*Real.exp (-c*T*b) := by
  obtain ⟨c,C,hc,hC,hB⟩ := exists_measureReal_crossoverBrownianBridge_barrier_le
  refine ⟨c,2*C,hc,by positivity,?_⟩
  intro T hT b hb hbT
  let μ : Measure P := crossoverBrownianBridgePathLaw T
  let E := crossoverBrownianBridgeBarrierEvent T b
  have hE : MeasurableSet E := (isClosed_crossoverBrownianBridgeBarrierEvent T b).measurableSet
  have hMap := congrArg ProbabilityMeasure.toMeasure (map_crossoverBrownianBridgePathLaw_reverse hT.le)
  rw [ProbabilityMeasure.toMeasure_map] at hMap
  have hRev : μ.real (crossoverBrownianBridgeReverse ⁻¹' E)=μ.real E := by
    rw [measureReal_def,← Measure.map_apply crossoverBrownianBridgeReverse.continuous.measurable hE,
      hMap,← measureReal_def]
  change μ.real (E∪crossoverBrownianBridgeReverse ⁻¹' E)≤_
  refine (measureReal_union_le _ _).trans ?_
  rw [hRev,two_mul,add_mul]
  exact add_le_add (hB hT hb hbT) (hB hT hb hbT)

theorem crossoverBrownianBridge_le_of_notMem_twoSidedBarrier {T b : ℝ} {f : P}
    (hf₀ : f 0=0) (hf₁ : f 1=0)
    (hf : f ∉ crossoverBrownianBridgeTwoSidedBarrierEvent T b)
    (u : unitInterval) (hu : b≤min (u:ℝ) (1-u)) :
    f u≤(T/8)*min (u:ℝ) (1-u) := by
  have hF : f ∉ crossoverBrownianBridgeBarrierEvent T b := fun h ↦ hf (Or.inl h)
  have hR : crossoverBrownianBridgeReverse f ∉ crossoverBrownianBridgeBarrierEvent T b :=
    fun h ↦ hf (Or.inr h)
  rcases le_total (u:ℝ) (1-u) with h|h
  · rw [min_eq_left h] at hu ⊢
    have ha : ¬ T*(u:ℝ)/8≤‖f u-f 0‖ := fun hh ↦ hF ⟨u,hu,hh⟩
    rw [hf₀,sub_zero] at ha
    linarith [le_abs_self (f u),show ‖f u‖=|f u| from Real.norm_eq_abs _]
  · rw [min_eq_right h] at hu ⊢
    let v := unitInterval.symm u
    have ha : ¬ T*(v:ℝ)/8≤‖crossoverBrownianBridgeReverse f v-crossoverBrownianBridgeReverse f 0‖ :=
      fun hh ↦ hR ⟨v,hu,hh⟩
    change ¬ T*(1-(u:ℝ))/8≤‖f (unitInterval.symm (unitInterval.symm u))-f (unitInterval.symm 0)‖ at ha
    rw [unitInterval.symm_involutive,unitInterval.symm_zero,hf₁,sub_zero] at ha
    linarith [le_abs_self (f u),show ‖f u‖=|f u| from Real.norm_eq_abs _]

end NHBandPoisson
