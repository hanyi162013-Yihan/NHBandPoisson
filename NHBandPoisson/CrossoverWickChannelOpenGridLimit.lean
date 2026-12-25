module

public import NHBandPoisson.CrossoverWickChannelPrefixGridReadout
public import NHBandPoisson.CrossoverWickVectorIntervalIndependence
public import NHBandPoisson.CrossoverGaussianOpenGridError
public import NHBandPoisson.WeakProbabilityCouplingTail

/-! A retained finite-range Wick statistic has a Gaussian product
limit with all open innovation paths evaluated on a finite grid. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

theorem measurable_crossoverNormalizedChannelWickSumOn {I K : Type*} [Fintype I] [DecidableEq I] {L : ℕ}
    (B : Finset K) (a : K → Fin 3 → ℕ) (b : K → Fin 3 → I) (c : K → ℝ) (S : Finset (Fin L)) :
    Measurable (crossoverNormalizedChannelWickSumOn B a b c S) := by
  unfold crossoverNormalizedChannelWickSumOn crossoverChannelWickTriple
  exact (Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
    (measurable_crossoverWickTriple _).const_mul _).const_mul _

set_option maxHeartbeats 10300000 in
theorem tendstoInDistribution_crossoverRetainedChannelWick_with_iidOpenGrid
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {r kept gap : ℕ} (hd : 0<kept+gap)
    (t : Fin (r+1) → unitInterval) (ht : StrictMono t) (h₀ : t 0=0) (h₁ : t (Fin.last r)=1)
    {K : Type*} (B : Finset K) (a : K → Fin 3 → ℕ) (b : K → Fin 3 → I) (c : K → ℝ)
    (ha : ∀ g ∈ B, ∀ j, a g j≤gap) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    let d := kept+gap
    let u := crossoverChannelWickBlockLabels (kept := kept) (gap := gap) a b
    let V := multivariateGaussian (0:EuclideanSpace ℝ (Option I))
      (crossoverWickBlockJointVectorCovariance (Finset.univ ×ˢ B) u (fun p ↦ c p.2) (crossoverGaussianChannelBlockWeight d))
    let w (i : Fin r) := Real.sqrt (((t i.succ:ℝ)-(t i.castSucc:ℝ))/(d:ℝ))
    TendstoInDistribution (fun n x ↦
      (crossoverNormalizedChannelWickSumOn B a b c (crossoverRetainedWickSites (l n+1) kept gap) x,
        fun j g ↦ crossoverIidGaussianOpenGridEval (l n) (t j) (fun i ↦ x (i,g)))) atTop
      (crossoverWickVectorIntervalProjection w crossoverWickPrefixGridProjection)
      (fun n ↦ Measure.pi (fun _ : Fin (l n+1) × I ↦ gaussianReal 0 1)) (Measure.pi fun _ : Fin r ↦ V) := by
  intro d u V w
  let L n := l n+1
  let A := @crossoverWickPrefixGridProjection r
  let b₀ n := crossoverBlockGridIntervalStart (L n) d t
  let m n := crossoverBlockGridIntervalLength (L n) d t
  let W n := crossoverWickBridgeGridWeight (L n) d t
  let R (n : ℕ) := crossoverNormalizedChannelWickSumOn B a b c (crossoverRetainedWickSites (L n) kept gap)
  let X (n : ℕ) (x : Fin (L n) × I → ℝ) :=
    (R n x, fun j g ↦ crossoverCompleteBlockPrefixEval (L n) d (t j) (fun i ↦ x (i,g)))
  let Y (n : ℕ) (x : Fin (L n) × I → ℝ) :=
    (R n x, fun j g ↦ crossoverIidGaussianOpenGridEval (l n) (t j) (fun i ↦ x (i,g)))
  let Z := crossoverWickVectorIntervalProjection (J := I) w A
  let μ n : ProbabilityMeasure (Fin (L n) × I → ℝ) :=
    ⟨Measure.pi (fun _ : Fin (L n) × I ↦ gaussianReal 0 1),inferInstance⟩
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
  have hW : Tendsto W atTop (𝓝 w) := tendsto_pi_nhds.mpr fun i ↦
    (Real.continuous_sqrt.tendsto _).comp (tendsto_crossoverBlockGridIntervalLength_div_length hd t ht.monotone L hL i)
  have hD (n : ℕ) : Function.Injective (fun p : (i : Fin r) × Fin (m n i) ↦ b₀ n p.1+p.2.val) :=
    injective_crossoverBlockGridIntervals (L n) d t ht.monotone
  have hm (i : Fin r) : Tendsto (fun n ↦ m n i) atTop atTop :=
    tendsto_crossoverBlockGridIntervalLength hd t ht L hL i
  have h := tendstoInDistribution_crossoverWickBlockVectorIntervalProjection
    (Nat.mul_pos hd (Fintype.card_pos : 0<Fintype.card I)) (Finset.univ ×ˢ B) u
    (fun p ↦ c p.2) (crossoverGaussianChannelBlockWeight d)
    (fun j k h ↦ sum_mul_crossoverGaussianChannelBlockWeight_eq_zero d h) b₀ m hD hm W w hW A
  have hR (n : ℕ) : Measurable (R n) := measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _
  have hX (n : ℕ) : Measurable (X n) := (hR n).prodMk (measurable_pi_iff.mpr fun j ↦
    measurable_pi_iff.mpr fun g ↦ by unfold crossoverCompleteBlockPrefixEval; fun_prop)
  have hY (n : ℕ) : Measurable (Y n) := (hR n).prodMk (measurable_pi_iff.mpr fun j ↦
    measurable_pi_iff.mpr fun g ↦ by
      have hZ : Measurable (fun x : Fin (L n) × I → ℝ ↦ WithLp.toLp 2 (fun i : Fin (L n) ↦ x (i,g))) :=
        (PiLp.continuous_toLp 2 _).measurable.comp
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i,g))
      exact (continuous_eval_const (t j)).measurable.comp
        ((quadraticOpenInterpolatedPath _ _).continuous.measurable.comp hZ))
  have hZ : Measurable Z := ((continuous_crossoverWickVectorIntervalProjection A).comp
    (continuous_const.prodMk continuous_id)).measurable
  let Q : ProbabilityMeasure (ℝ × (Fin (r+1) → I → ℝ)) :=
    ⟨(Measure.pi fun _ : Fin r ↦ V).map Z,
      (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance⟩
  have hLaw : Tendsto (fun n ↦ (μ n).map (X n)) atTop (𝓝 Q) := by
    refine h.tendsto.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.coe_mk, ProbabilityMeasure.toMeasure_map]
    calc
      _ = crossoverInfiniteInnovationLaw.map (X n ∘ crossoverFiniteChannelInnovations I (L n)) := by
        congr 1
        funext x
        exact crossoverWickVectorIntervalProjection_eq_retainedWickPrefix hd (L n) t ht.monotone h₀ h₁ B a b c ha x
      _ = _ := by
        rw [← Measure.map_map (hX n) (measurePreserving_crossoverFiniteChannelInnovations I (L n)).measurable,
          (measurePreserving_crossoverFiniteChannelInnovations I (L n)).map_eq]
        rfl
  have hTail (ε : ℝ) (hε : 0<ε) :
      Tendsto (fun n ↦ (μ n : Measure (Fin (L n) × I → ℝ)).real {x | ε<dist (Y n x) (X n x)}) atTop (𝓝 0) := by
    have he (n : ℕ) (x : Fin (L n) × I → ℝ) : dist (Y n x) (X n x)=dist (Y n x).2 (X n x).2 := by
      rw [Prod.dist_eq,show (Y n x).1=(X n x).1 from rfl,dist_self,max_eq_right dist_nonneg]
    simp only [he,Y,X,μ,ProbabilityMeasure.coe_mk]
    exact tendsto_measureReal_crossoverCompleteBlockPrefixEval_grid_error (I := I) hd t l hl hε
  refine ⟨fun n ↦ (hY n).aemeasurable,hZ.aemeasurable,?_⟩
  refine (tendsto_probabilityMeasure_map_of_coupling_tail μ hX hY hLaw hTail).congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  rfl

end NHBandPoisson
