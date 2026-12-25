module

public import NHBandPoisson.CrossoverWickBridgeBlockReadout
public import NHBandPoisson.WeakProbabilityCouplingTail

/-! The retained fixed-block cubic statistic converges jointly
with any ordered finite Gaussian bridge readout. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

theorem measurable_crossoverNormalizedWickSum {L : ℕ} {K : Type*}
    (B : Finset K) (a : K → Fin 3 → ℕ) (c : K → ℝ) (S : Finset (Fin L)) :
    Measurable (crossoverNormalizedWickSumOn B a c S) := by
  unfold crossoverNormalizedWickSumOn
  exact (Finset.measurable_fun_sum _ fun i _ ↦
    Finset.measurable_fun_sum _ fun j _ ↦
      (measurable_crossoverWickTriple (fun k ↦ ((finRotate L).symm^(a j k)) i)).const_mul _).const_mul _

theorem tendsto_measureReal_crossoverCompleteBlockBridgeEval_grid_error
    {r d : ℕ} (hd : 0<d) (t : Fin (r+1) → unitInterval)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n ↦ (crossoverGaussianBlockLaw (l n+1)).real
      {x | ε<dist (fun j ↦ ringIidGaussianPathSample (l n) x (t j))
        (fun j ↦ crossoverCompleteBlockBridgeEval (l n+1) d (t j) x)}) atTop (𝓝 0) := by
  let L n := l n+1
  let ν n := crossoverGaussianBlockLaw (L n)
  let F (n : ℕ) (x : Fin (L n) → ℝ) (j : Fin (r+1)) :=
    ringIidGaussianPathSample (l n) x (t j)-crossoverCompleteBlockBridgeEval (L n) d (t j) x
  let S (n : ℕ) (j : Fin (r+1)) := {x : Fin (L n) → ℝ | ε < |F n x j|}
  have hT : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl)
  have hU := (tendsto_inv_atTop_zero.comp hT).const_mul
    ((((r+1:ℕ):ℝ)*2*(d:ℝ))/ε^2)
  rw [mul_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards with n
  have hS (j : Fin (r+1)) : (ν n).real (S n j)≤(2*(d:ℝ)/(L n:ℝ))/ε^2 := by
    have hSub : S n j⊆{x | ε^2≤(F n x j)^2} := by
      intro x hx
      exact (le_of_lt ((sq_lt_sq₀ hε.le (abs_nonneg _)).mpr (show ε < |F n x j| from hx))).trans_eq (sq_abs _)
    obtain ⟨hI,hE⟩ := integrable_and_integral_sq_ringIidGaussianPathSample_sub_completeBlockBridgeEval_le
      (l n) hd (t j)
    have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all (ν n) fun x ↦ sq_nonneg (F n x j)) hI (ε^2)
    refine (measureReal_mono hSub).trans ((le_div_iff₀ (sq_pos_of_pos hε)).mpr ?_)
    rw [mul_comm]
    exact hM.trans hE
  have hSub : {x : Fin (L n) → ℝ |
      ε<dist (fun j : Fin (r+1) ↦ ringIidGaussianPathSample (l n) x (t j))
        (fun j ↦ crossoverCompleteBlockBridgeEval (L n) d (t j) x)}⊆⋃ j, S n j := by
    intro x hx
    by_contra h
    change ε<dist (fun j : Fin (r+1) ↦ ringIidGaussianPathSample (l n) x (t j))
      (fun j ↦ crossoverCompleteBlockBridgeEval (L n) d (t j) x) at hx
    apply (not_le_of_gt hx)
    apply (dist_pi_le_iff hε.le).mpr
    intro j
    have hj : x∉S n j := fun h' ↦ h (mem_iUnion.mpr ⟨j,h'⟩)
    rw [Real.dist_eq]
    exact le_of_not_gt hj
  calc
    _ ≤ (ν n).real (⋃ j, S n j) := measureReal_mono hSub
    _ ≤ ∑ j, (ν n).real (S n j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin (r+1), (2*(d:ℝ)/(L n:ℝ))/ε^2 := Finset.sum_le_sum fun j _ ↦ hS j
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
                 Function.comp_apply,div_eq_mul_inv]; ring

set_option maxHeartbeats 1900000 in
theorem tendstoInDistribution_crossoverRetainedWick_with_iidBridgeGrid
    {r kept gap : ℕ} (hd : 0<kept+gap)
    (t : Fin (r+1) → unitInterval) (ht : StrictMono t) (h₀ : t 0=0) (h₁ : t (Fin.last r)=1)
    {K : Type*} (B : Finset K) (a : K → Fin 3 → ℕ) (c : K → ℝ)
    (ha : ∀ b∈B, ∀ j, a b j≤gap) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    let d := kept+gap
    let u (p : Fin kept × K) (j : Fin 3) := crossoverWickBlockOffset (gap:=gap) p.1 (a p.2 j)
    let V := multivariateGaussian (0:EuclideanSpace ℝ (Fin 2))
      (crossoverWickBlockJointCovariance (Finset.univ ×ˢ B) u (fun p ↦ c p.2) (fun _ : Fin d ↦ 1))
    let w (i : Fin r) := Real.sqrt (((t i.succ:ℝ)-(t i.castSucc:ℝ))/(d:ℝ))
    TendstoInDistribution (fun n x ↦
      (crossoverNormalizedWickSumOn B a c (crossoverRetainedWickSites (l n+1) kept gap) x,
        fun j ↦ ringIidGaussianPathSample (l n) x (t j))) atTop
      (crossoverWickIntervalProjection w (crossoverWickBridgeGridProjection t))
      (fun n ↦ crossoverGaussianBlockLaw (l n+1)) (Measure.pi fun _ : Fin r ↦ V) := by
  intro d u V w
  let L n := l n+1
  let A := crossoverWickBridgeGridProjection t
  let b n := crossoverBlockGridIntervalStart (L n) d t
  let m n := crossoverBlockGridIntervalLength (L n) d t
  let W n := crossoverWickBridgeGridWeight (L n) d t
  let R (n : ℕ) := crossoverNormalizedWickSumOn B a c (crossoverRetainedWickSites (L n) kept gap)
  let X (n : ℕ) (x : Fin (L n) → ℝ) := (R n x,fun j ↦ crossoverCompleteBlockBridgeEval (L n) d (t j) x)
  let Y (n : ℕ) (x : Fin (L n) → ℝ) := (R n x,fun j ↦ ringIidGaussianPathSample (l n) x (t j))
  let Z := crossoverWickIntervalProjection w A
  let μ n : ProbabilityMeasure (Fin (L n) → ℝ) := ⟨crossoverGaussianBlockLaw (L n),inferInstance⟩
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
  have hW : Tendsto W atTop (𝓝 w) := tendsto_pi_nhds.mpr fun i ↦
    (Real.continuous_sqrt.tendsto _).comp (tendsto_crossoverBlockGridIntervalLength_div_length hd t ht.monotone L hL i)
  have hD (n : ℕ) : Function.Injective (fun p : (i : Fin r) × Fin (m n i) ↦ b n p.1+p.2.val) :=
    injective_crossoverBlockGridIntervals (L n) d t ht.monotone
  have hm (i : Fin r) : Tendsto (fun n ↦ m n i) atTop atTop :=
    tendsto_crossoverBlockGridIntervalLength hd t ht L hL i
  have h := tendstoInDistribution_crossoverWickBlockIntervalProjection hd (Finset.univ ×ˢ B) u
    (fun p ↦ c p.2) (fun _ : Fin d ↦ 1) b m hD hm W w hW A
  have hR (n : ℕ) : Measurable (R n) := measurable_crossoverNormalizedWickSum _ _ _ _
  have hX (n : ℕ) : Measurable (X n) := (hR n).prodMk (measurable_pi_iff.mpr fun j ↦ by
    unfold crossoverCompleteBlockBridgeEval
    fun_prop)
  have hY (n : ℕ) : Measurable (Y n) := (hR n).prodMk (measurable_pi_iff.mpr fun j ↦
    ((continuous_eval_const (t j)).comp (continuous_ringIidGaussianPathSample (l n))).measurable)
  have hZ : Measurable Z := ((continuous_crossoverWickIntervalProjection A).comp
    (continuous_const.prodMk continuous_id)).measurable
  let Q : ProbabilityMeasure (ℝ × (Fin (r+1) → ℝ)) :=
    ⟨(Measure.pi fun _ : Fin r ↦ V).map Z,(Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance⟩
  have hLaw : Tendsto (fun n ↦ (μ n).map (X n)) atTop (𝓝 Q) := by
    refine h.tendsto.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.coe_mk,ProbabilityMeasure.toMeasure_map]
    calc
      _ = crossoverInfiniteInnovationLaw.map (X n ∘ crossoverFiniteInnovations (L n)) := by
        congr 1
        funext x
        exact crossoverWickIntervalProjection_eq_retainedWickBridge hd (L n) t ht.monotone h₀ h₁ B a c ha x
      _ = _ := by
        rw [← Measure.map_map (hX n) (measurePreserving_crossoverFiniteInnovations (L n)).measurable,
          (measurePreserving_crossoverFiniteInnovations (L n)).map_eq]
        rfl
  have hTail (ε : ℝ) (hε : 0<ε) :
      Tendsto (fun n ↦ (μ n : Measure (Fin (L n) → ℝ)).real {x | ε<dist (Y n x) (X n x)}) atTop (𝓝 0) := by
    have he (n : ℕ) (x : Fin (L n) → ℝ) : dist (Y n x) (X n x)=dist (Y n x).2 (X n x).2 := by
      rw [Prod.dist_eq,show (Y n x).1=(X n x).1 from rfl,dist_self,max_eq_right dist_nonneg]
    simp only [he,Y,X,μ,ProbabilityMeasure.coe_mk]
    exact tendsto_measureReal_crossoverCompleteBlockBridgeEval_grid_error hd t l hl hε
  refine ⟨fun n ↦ (hY n).aemeasurable,hZ.aemeasurable,?_⟩
  refine (tendsto_probabilityMeasure_map_of_coupling_tail μ hX hY hLaw hTail).congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  rfl

end NHBandPoisson
