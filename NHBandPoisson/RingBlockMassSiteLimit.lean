module

public import NHBandPoisson.RingBlockMassBridgeCovariance
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The rescaled mass on any sequence of ring sites has the same
univariate Gaussian limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem diracProba_prod_map_path_eval (t : unitInterval) (P : ProbabilityMeasure C(unitInterval, ℝ)) :
    ((diracProba t).prod P).map (fun p : unitInterval × C(unitInterval, ℝ) ↦ p.2 p.1) =
      P.map (fun f ↦ f t) := by
  have hE : Continuous (fun p : unitInterval × C(unitInterval, ℝ) ↦ p.2 p.1) :=
    continuous_snd.eval continuous_fst
  have hM : Measurable (Prod.mk t : C(unitInterval, ℝ) → unitInterval × C(unitInterval, ℝ)) :=
    measurable_const.prodMk measurable_id
  apply ProbabilityMeasure.toMeasure_injective
  change ((Measure.dirac t).prod (P : Measure C(unitInterval, ℝ))).map
    (fun p : unitInterval × C(unitInterval, ℝ) ↦ p.2 p.1) =
    (P : Measure C(unitInterval, ℝ)).map (fun f ↦ f t)
  rw [Measure.dirac_prod,Measure.map_map hE.measurable hM]
  rfl

theorem tendsto_path_eval_law_of_tendsto {ι : Type*} {l : Filter ι}
    {t : ι → unitInterval} {u : unitInterval} (ht : Tendsto t l (𝓝 u))
    {P : ι → ProbabilityMeasure C(unitInterval, ℝ)} {Q : ProbabilityMeasure C(unitInterval, ℝ)}
    (hP : Tendsto P l (𝓝 Q)) :
    Tendsto (fun n ↦ (P n).map (fun f ↦ f (t n))) l (𝓝 (Q.map (fun f ↦ f u))) := by
  have hE : Continuous (fun p : unitInterval × C(unitInterval, ℝ) ↦ p.2 p.1) :=
    continuous_snd.eval continuous_fst
  have hDir : Tendsto (fun n ↦ diracProba (t n)) l (𝓝 (diracProba u)) :=
    continuous_diracProba.continuousAt.tendsto.comp ht
  have hProd : Tendsto (fun n ↦ (diracProba (t n)).prod (P n)) l (𝓝 ((diracProba u).prod Q)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hDir.prodMk_nhds hP)
  simpa only [diracProba_prod_map_path_eval] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hProd hE

theorem tendsto_quadraticRingCenteredBridge_site_law {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {P : ℕ → ProbabilityMeasure C(unitInterval, ℝ)}
    (hP : Tendsto P atTop (𝓝 (quadraticRingCenteredBridgeLaw q hq hq'))) (t : ℕ → unitInterval) :
    Tendsto (fun n ↦ (P n).map (fun f ↦ f (t n))) atTop
      (𝓝 (⟨gaussianReal 0 (1/(8*(1-q)):ℝ).toNNReal,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨u,_,φ,hφ,hT⟩ := (isCompact_univ : IsCompact (univ : Set unitInterval)).tendsto_subseq
    (x:=fun n ↦ t (ψ n)) (fun _ ↦ mem_univ _)
  refine ⟨φ,?_⟩
  have h := tendsto_path_eval_law_of_tendsto hT (hP.comp (hψ.comp hφ.tendsto_atTop))
  have hEq : (quadraticRingCenteredBridgeLaw q hq hq').map (fun f ↦ f u) =
      (⟨gaussianReal 0 (1/(8*(1-q)):ℝ).toNNReal,inferInstance⟩ : ProbabilityMeasure ℝ) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact quadraticRingCenteredBridgeLaw_map_eval hq hq' u
  rwa [hEq] at h

theorem tendsto_scaledBlockMass_of_fluctuationLaw
    {q : ℝ} (hq : 0 ≤ q) (hBulk : q < 1)
    (k : ℕ → ℕ) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (P : ∀ n, ProbabilityMeasure (RingIncrements (k n+1)))
    (hFluctuation : Tendsto (fun n ↦ (P n).map
      (ringBlockMassFluctuationReadout (k n+1) (Real.sqrt (((k n+1:ℕ):ℝ)/W n)) ∘
        ringIncrementPathReadout (k n+1) (Real.sqrt (W n/((k n+1:ℕ):ℝ)))))
      atTop (𝓝 (quadraticRingCenteredBridgeLaw q hq hBulk)))
    (j : ∀ n, Fin (k n+1)) :
    Tendsto (fun n ↦ (P n).map
      (fun y ↦ Real.sqrt (W n/((k n+1:ℕ):ℝ))*
        (((k n+1:ℕ):ℝ)*normalizedProfileBlockMass ((pinnedIncrementEquiv (k n)).symm y) (j n)-1)))
      atTop (𝓝 (⟨gaussianReal 0 (1/(8*(1-q)):ℝ).toNNReal,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  let c (n : ℕ) := Real.sqrt ((W n)/((k n+1:ℕ):ℝ))
  let ε (n : ℕ) := Real.sqrt (((k n+1:ℕ):ℝ)/(W n))
  let T (n : ℕ) := ringBlockMassFluctuationReadout (k n+1) (ε n) ∘
    ringIncrementPathReadout (k n+1) (c n)
  let t (n : ℕ) := quadraticRingSiteTime (j n)
  have hT (n : ℕ) : Measurable (T n) :=
    ((continuous_ringBlockMassFluctuationReadout (Nat.zero_lt_succ _) _).comp
      (continuous_ringIncrementPathReadout _ _)).measurable
  have hPath : Tendsto (fun n ↦ (P n).map (T n)) atTop
      (𝓝 (quadraticRingCenteredBridgeLaw q hq hBulk)) :=
    hFluctuation
  refine (tendsto_quadraticRingCenteredBridge_site_law hq hBulk hPath t).congr fun n ↦
    ProbabilityMeasure.toMeasure_injective ?_
  change ((P n : Measure (RingIncrements (k n+1))).map (T n)).map (fun f ↦ f (t n)) =
    (P n : Measure (RingIncrements (k n+1))).map _
  rw [Measure.map_map (continuous_eval_const (t n)).measurable (hT n)]
  congr 1
  funext y
  have hEq : ε n = (c n)⁻¹ := by unfold ε c; rw [← Real.sqrt_inv,inv_div]
  have hC : 0 < c n := Real.sqrt_pos.mpr (div_pos (hW n) (by positivity))
  change ringBlockMassFluctuationReadout (k n+1) (ε n) (ringIncrementPathReadout (k n+1) (c n) y)
    (quadraticRingSiteTime (j n)) = _
  rw [hEq]
  exact ringBlockMassFluctuationReadout_at_site (k n) hC y (j n)

theorem tendsto_positiveRingReferenceScaledBlockMass_of_fluctuationLaw
    (z : ℂ) (hBulk : ‖z‖ ^ 2 < 1)
    (k W : ℕ → ℕ) (a : ∀ n, Fin (W n)) (hW : ∀ n, 31 ≤ W n)
    (hFluctuation : Tendsto (fun n ↦ (positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (ringBlockMassFluctuationReadout (k n+1) (Real.sqrt (((k n+1:ℕ):ℝ)/(W n:ℝ))) ∘
        ringIncrementPathReadout (k n+1) (Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ)))))
      atTop (𝓝 (quadraticRingCenteredBridgeLaw (‖z‖^2) (sq_nonneg ‖z‖) hBulk)))
    (j : ∀ n, Fin (k n+1)) :
    Tendsto (fun n ↦ (positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (fun y ↦ Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ))*
        (((k n+1:ℕ):ℝ)*normalizedProfileBlockMass ((pinnedIncrementEquiv (k n)).symm y) (j n)-1)))
      atTop (𝓝 (⟨gaussianReal 0 (1/(8*(1-‖z‖^2)):ℝ).toNNReal,inferInstance⟩ : ProbabilityMeasure ℝ)) :=
  tendsto_scaledBlockMass_of_fluctuationLaw (sq_nonneg ‖z‖) hBulk k (fun n ↦ (W n : ℝ))
    (fun n ↦ Nat.cast_pos.mpr ((by decide : 0 < 31).trans_le (hW n))) _ hFluctuation j

theorem tendsto_positiveRingReferenceScaledBlockMass_of_rootWidth
    (z : ℂ) (hBulk : ‖z‖ ^ 2 < 1)
    (k W : ℕ → ℕ) (hk : ∀ n, 2 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (a : ∀ n, Fin (W n)) (hW : ∀ n, 31 ≤ W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/Real.sqrt (W n:ℝ)) atTop (𝓝 0))
    (j : ∀ n, Fin (k n+1)) :
    Tendsto (fun n ↦ (positiveRingReferenceProbabilityLaw (k n) (a n) z hBulk (hW n)).map
      (fun y ↦ Real.sqrt ((W n:ℝ)/((k n+1:ℕ):ℝ))*
        (((k n+1:ℕ):ℝ)*normalizedProfileBlockMass ((pinnedIncrementEquiv (k n)).symm y) (j n)-1)))
      atTop (𝓝 (⟨gaussianReal 0 (1/(8*(1-‖z‖^2)):ℝ).toNNReal,inferInstance⟩ : ProbabilityMeasure ℝ)) :=
  tendsto_positiveRingReferenceScaledBlockMass_of_fluctuationLaw z hBulk k W a hW
    (tendsto_positiveRingReferenceBlockMassFluctuationLaw_of_rootWidth z hBulk k W hk hK a hW hWidth hScale) j

end NHBandPoisson
