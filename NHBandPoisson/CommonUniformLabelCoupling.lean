module

public import NHBandPoisson.UniformLabelMatchingKernel
public import NHBandPoisson.CommonMarginalCouplings

/-! A common uniform variable controls label agreement across a
sequence while preserving every source law and the common target. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

theorem one_sub_le_matchedLabelThreshold {a b : ℝ≥0∞} {d : ℝ}
    (ha : a ≠ ∞) (hb : b ≠ ∞) (hb₀ : b ≠ 0) (hd : 0 ≤ d)
    (hClose : b.toReal - a.toReal ≤ d*b.toReal) :
    1-d ≤ matchedLabelThreshold a b := by
  have hB : 0 < b.toReal := ENNReal.toReal_pos hb₀ hb
  have hW : b.toReal*matchedLabelThreshold a b = (min a b).toReal := by
    have h := congrArg ENNReal.toReal (mul_ofReal_matchedLabelThreshold a hb)
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (show 0 ≤ matchedLabelThreshold a b from ENNReal.toReal_nonneg)] using h
  have hMin : (1-d)*b.toReal ≤ (min a b).toReal := by
    rcases le_total a b with h | h
    · rw [min_eq_left h]
      nlinarith only [hClose]
    · rw [min_eq_right h]
      nlinarith only [mul_nonneg hd hB.le]
  apply le_of_mul_le_mul_left ?_ hB
  rw [hW,mul_comm]
  exact hMin

theorem exists_commonUniformLabelCoupling
    {Y : Type*} {X K : ℕ → Type*} [MeasurableSpace Y]
    [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace (K n)]
    [∀ n, DiscreteMeasurableSpace (K n)] [∀ n, Countable (K n)]
    (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Y) [IsProbabilityMeasure ν] (f : ∀ n, X n → K n) (g : ∀ n, Y → K n)
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n)) (T : ∀ n, Finset (K n)) :
    ∃ P : Measure ((Y × ℝ) × (∀ n, X n)),
      P.map Prod.fst = ν.prod openUnitUniform ∧ (∀ n, P.map (fun p ↦ p.2 n) = μ n) ∧
      ∀ᵐ p ∂P, ∀ n, g n p.1.1 ∈ T n →
        p.1.2 ∈ Ioo 0 (matchedLabelThreshold
          (μ n (f n ⁻¹' {g n p.1.1})) (ν (g n ⁻¹' {g n p.1.1}))) →
          f n (p.2 n) = g n p.1.1 := by
  classical
  choose κ hMarkov hMarg hAcc using fun n ↦ exists_uniformLabelMatchingKernel
    (μ n) ν (hf n) (hg n) (T n)
  let baseLaw := ν.prod openUnitUniform
  let P := baseLaw ⊗ₘ independentKernelProduct κ
  have hPair (n : ℕ) : P.map (fun p ↦ (p.1,p.2 n)) = baseLaw ⊗ₘ κ n :=
    map_compProd_independentKernelProduct_eval _ _ n
  have hProj (n : ℕ) : Measurable (fun p : (Y × ℝ) × (∀ n, X n) ↦ (p.1,p.2 n)) :=
    measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)
  refine ⟨P,Measure.fst_compProd baseLaw _,fun n ↦ ?_,?_⟩
  · calc
      _ = (P.map (fun p ↦ (p.1,p.2 n))).map Prod.snd :=
        (Measure.map_map measurable_snd (hProj n)).symm
      _ = _ := (congrArg (Measure.map Prod.snd) (hPair n)).trans (hMarg n)
  rw [ae_all_iff]
  intro n
  let w (k : K n) := matchedLabelThreshold (μ n (f n ⁻¹' {k})) (ν (g n ⁻¹' {k}))
  let PAccept (p : (Y × ℝ) × X n) := g n p.1.1 ∈ T n ∧ p.1.2 ∈ Ioo 0 (w (g n p.1.1))
  let EqLabel (p : (Y × ℝ) × X n) := f n p.2 = g n p.1.1
  have hG : Measurable (fun p : (Y × ℝ) × X n ↦ g n p.1.1) :=
    (hg n).comp (measurable_fst.comp measurable_fst)
  have hU : Measurable (fun p : (Y × ℝ) × X n ↦ p.1.2) := measurable_snd.comp measurable_fst
  have hAG : MeasurableSet {p | PAccept p} :=
    (hG (T n).finite_toSet.measurableSet).inter
      ((measurableSet_lt measurable_const hU).inter
        (measurableSet_lt hU ((Measurable.of_discrete : Measurable w).comp hG)))
  have hEq : MeasurableSet {p | EqLabel p} := measurableSet_eq_fun ((hf n).comp measurable_snd) hG
  have hOk : MeasurableSet {p | PAccept p → EqLabel p} := by
    convert hAG.compl.union hEq using 1
    ext p
    simp only [mem_ofPred_eq,mem_union,mem_compl_iff]
    tauto
  have hAe : ∀ᵐ p ∂(baseLaw ⊗ₘ κ n), PAccept p → EqLabel p := by
    apply (Measure.ae_compProd_iff hOk).mpr
    apply ae_of_all
    intro a
    by_cases ha : g n a.1 ∈ T n ∧ a.2 ∈ Ioo 0 (w (g n a.1))
    · exact (hAcc n a ha.1 ha.2).mono fun b hb _ ↦ hb
    · exact ae_of_all _ fun b hb ↦ (ha hb).elim
  have h := ae_of_ae_map (hProj n).aemeasurable ((hPair n).symm ▸ hAe)
  filter_upwards [h] with p hp h1 h2
  exact hp ⟨h1,h2⟩

end NHBandPoisson
