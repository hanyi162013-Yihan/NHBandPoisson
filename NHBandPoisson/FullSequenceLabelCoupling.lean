module

public import NHBandPoisson.CommonUniformLabelCoupling
public import NHBandPoisson.FinitePositiveLabelCore
public import NHBandPoisson.JointPlanarPoissonMatching

/-! Count laws with vanishing total variation at each fixed
resolution admit eventual almost-sure agreement at a slowly
increasing resolution, using one common target and uniform draw. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson

theorem exists_tendsto_diagonal {Q : ℕ → ℕ → Prop}
    (h : ∀ j, ∀ᶠ n in atTop, Q j n) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧ ∀ᶠ n in atTop, Q (d n) n := by
  classical
  choose b hb using fun j ↦ eventually_atTop.mp (h j)
  let d (n : ℕ) := Nat.findGreatest (fun j ↦ b j ≤ n) n
  refine ⟨d,tendsto_atTop.mpr (fun j ↦ ?_),?_⟩
  · filter_upwards [eventually_ge_atTop (max j (b j))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  · filter_upwards [eventually_ge_atTop (b 0)] with n hn
    exact hb (d n) n (Nat.findGreatest_spec (P:=fun j ↦ b j ≤ n) (m:=0) (Nat.zero_le n) hn)

set_option maxHeartbeats 1600000 in
theorem exists_fullSequenceCommonUniformLabelCoupling
    {Y : Type*} {X K : ℕ → Type*} [MeasurableSpace Y]
    [∀ n, MeasurableSpace (X n)] [∀ j, MeasurableSpace (K j)]
    [∀ j, DiscreteMeasurableSpace (K j)] [∀ j, Countable (K j)]
    (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Y) [IsProbabilityMeasure ν] (f : ∀ j n, X n → K j) (g : ∀ j, Y → K j)
    (hf : ∀ j n, Measurable (f j n)) (hg : ∀ j, Measurable (g j))
    (h : ∀ j ε, 0 < ε → ∀ᶠ n in atTop, ∀ S : Set (K j),
      |((μ n).map (f j n)).real S - (ν.map (g j)).real S| ≤ ε) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
      ∃ P : Measure ((Y × ℝ) × (∀ n, X n)),
        P.map Prod.fst = ν.prod openUnitUniform ∧ (∀ n, P.map (fun p ↦ p.2 n) = μ n) ∧
        ∀ᵐ p ∂P, ∀ᶠ n in atTop, f (d n) n (p.2 n) = g (d n) p.1.1 := by
  classical
  let ε (j : ℕ) := (1/2:ℝ)^j
  have hε j : 0 < ε j := by unfold ε; positivity
  let v (j : ℕ) := ν.map (g j)
  have : ∀ j, IsProbabilityMeasure (v j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (hg j).aemeasurable).mpr inferInstance
  choose T hTail hPos using fun j ↦ exists_finset_positiveProb_compl_lt (v j) (hε j)
  choose c hc hBound using fun j ↦ exists_pos_le_all_finset_of_positive (T j) (fun k ↦ (v j).real {k})
    (hPos j)
  let w (j n : ℕ) (k : K j) :=
    matchedLabelThreshold (μ n (f j n ⁻¹' {k})) (ν (g j ⁻¹' {k}))
  have hThreshold (j : ℕ) : ∀ᶠ n in atTop, ∀ k ∈ T j, 1 - ε j ≤ w j n k := by
    filter_upwards [h j (ε j*c j) (mul_pos (hε j) (hc j))] with n hn
    intro k hk
    let a := μ n (f j n ⁻¹' {k})
    let b := ν (g j ⁻¹' {k})
    have hb : (v j).real {k} = b.toReal := by
      rw [Measure.real,show v j = ν.map (g j) from rfl,
        Measure.map_apply (hg j) (measurableSet_singleton _)]
    have ha : ((μ n).map (f j n)).real {k} = a.toReal := by
      rw [Measure.real,Measure.map_apply (hf j n) (measurableSet_singleton _)]
    have hDiff := hn {k}
    rw [ha,hb,abs_sub_comm] at hDiff
    have hb₀ : b ≠ 0 := by
      intro hzero
      have hp := hPos j k hk
      rw [hb,hzero,ENNReal.toReal_zero] at hp
      exact (lt_irrefl _) hp
    apply one_sub_le_matchedLabelThreshold (measure_ne_top (μ n) _) (measure_ne_top ν _) hb₀ (hε j).le
    exact (le_abs_self _).trans (hDiff.trans
      (mul_le_mul_of_nonneg_left (hb ▸ hBound j k hk) (hε j).le))
  obtain ⟨d,hd,hStage⟩ := exists_tendsto_diagonal hThreshold
  obtain ⟨P,hP,hMarg,hAgree⟩ := exists_commonUniformLabelCoupling μ ν
    (fun n ↦ f (d n) n) (fun n ↦ g (d n)) (fun n ↦ hf (d n) n) (fun n ↦ hg (d n))
    (fun n ↦ T (d n))
  refine ⟨d,hd,P,hP,hMarg,?_⟩
  have hCore : ∀ᵐ y ∂ν, ∀ᶠ j in atTop, g j y ∈ T j := by
    let E (j : ℕ) := (g j) ⁻¹' (T j : Set (K j))
    have hE j : MeasurableSet (E j) := (hg j) (T j).finite_toSet.measurableSet
    refine ae_eventually_mem_of_summable_failure ν E hE (fun j ↦ (hε j).le)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (fun j ↦ ?_)
    have ht := hTail j
    rw [probReal_compl_eq_one_sub (T j).finite_toSet.measurableSet] at ht
    have he : ν.real (E j) = (v j).real (T j : Set (K j)) := by
      rw [Measure.real,Measure.real,show v j = ν.map (g j) from rfl,
        Measure.map_apply (hg j) (T j).finite_toSet.measurableSet]
    rw [he]
    linarith only [ht]
  have hProjY : P.map (fun p ↦ p.1.1) = ν := by
    change P.map (Prod.fst ∘ Prod.fst) = ν
    rw [← Measure.map_map measurable_fst measurable_fst,hP,Measure.map_fst_prod,measure_univ,one_smul]
  have hProjU : P.map (fun p ↦ p.1.2) = openUnitUniform := by
    change P.map (Prod.snd ∘ Prod.fst) = openUnitUniform
    rw [← Measure.map_map measurable_snd measurable_fst,hP,Measure.map_snd_prod,measure_univ,one_smul]
  have hCY := ae_of_ae_map (measurable_fst.comp measurable_fst).aemeasurable (hProjY.symm ▸ hCore)
  have hU := ae_of_ae_map (measurable_snd.comp measurable_fst).aemeasurable
    (hProjU.symm ▸ ae_mem_openUnitUniform)
  have hSmall : Tendsto (ε ∘ d) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).comp hd
  filter_upwards [hAgree,hCY,hU] with p hp hy hu
  change p.1.2 ∈ Ioo (0:ℝ) 1 at hu
  have hErr : ∀ᶠ n in atTop, ε (d n) < 1 - p.1.2 :=
    hSmall.eventually (gt_mem_nhds (by linarith only [hu.2]))
  filter_upwards [hd.eventually hy,hErr,hStage] with n hn hErrn hStageN
  apply hp n hn
  exact ⟨hu.1,(show p.1.2 < 1 - ε (d n) by linarith only [hErrn]).trans_le (hStageN _ hn)⟩

end NHBandPoisson
