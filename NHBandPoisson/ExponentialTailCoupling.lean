module

public import NHBandPoisson.ExponentialParticipationCLT
public import NHBandPoisson.FiniteMeasurePiProduct
public import Mathlib.Probability.ConditionalProbability

/-! A sample assembled from independent lower values and tail records
has the original exponential product law. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology

namespace NHBandPoisson

def mergeOnSet {X : Type*} (s : Set X) (x : X × X) : X :=
  if x.2 ∈ s then x.1 else x.2

theorem measurable_mergeOnSet {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) : Measurable (mergeOnSet s) :=
  Measurable.piecewise (measurable_snd hs) measurable_fst measurable_snd

theorem measurePreserving_mergeOnSet {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {s : Set X} (hs : MeasurableSet s) (hPos : μ s ≠ 0) :
    MeasurePreserving (mergeOnSet s) ((cond μ s).prod μ) μ := by
  let := cond_isProbabilityMeasure (μ := μ) hPos
  refine ⟨measurable_mergeOnSet hs, ?_⟩
  ext E hE
  have hPre : mergeOnSet s ⁻¹' E = (E ×ˢ s) ∪ (univ ×ˢ (E \ s)) := by
    ext x
    by_cases h : x.2 ∈ s <;> simp [mergeOnSet, h]
  have hDis : Disjoint (E ×ˢ s) (univ ×ˢ (E \ s)) := by
    refine Set.disjoint_left.mpr ?_
    intro x h₁ h₂
    exact h₂.2.2 h₁.2
  rw [Measure.map_apply (measurable_mergeOnSet hs) hE, hPre,
    measure_union hDis (MeasurableSet.univ.prod (hE.diff hs)), Measure.prod_prod, Measure.prod_prod,
    measure_univ, one_mul, cond_mul_eq_inter hs, Set.inter_comm]
  exact measure_inter_add_sdiff E hs

theorem unitExp_Iic_ne_zero {t : ℝ} (ht : 0 < t) : expMeasure 1 (Iic t) ≠ 0 := by
  have h := measureReal_compl (μ := expMeasure 1) measurableSet_Ioi (s := Ioi t)
  rw [compl_Ioi, real_unitExp_Ioi ht.le] at h
  have hPos : 0 < (expMeasure 1).real (Iic t) := by
    rw [h, probReal_univ, sub_pos]
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (neg_lt_zero.mpr ht)
  exact fun hz ↦ hPos.ne' (by simp [measureReal_def, hz])

def lowerExponentialSample (W : ℕ) (t : ℝ) : Measure (Fin W → ℝ) :=
  Measure.pi fun _ ↦ cond (expMeasure 1) (Iic t)

theorem isProbabilityMeasure_lowerExponentialSample (W : ℕ) {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (lowerExponentialSample W t) := by
  let := cond_isProbabilityMeasure (unitExp_Iic_ne_zero ht)
  unfold lowerExponentialSample
  infer_instance

def mergeExponentialSample (W : ℕ) (t : ℝ)
    (z : (Fin W → ℝ) × (Fin W → ℝ)) (j : Fin W) : ℝ :=
  mergeOnSet (Iic t) (z.1 j, z.2 j)

theorem measurable_mergeExponentialSample (W : ℕ) (t : ℝ) :
    Measurable (mergeExponentialSample W t) :=
  Measurable.of_eval fun j ↦ (measurable_mergeOnSet measurableSet_Iic).comp
    (((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd))

theorem measurePreserving_mergeExponentialSample (W : ℕ) {t : ℝ} (ht : 0 < t) :
    MeasurePreserving (mergeExponentialSample W t)
      ((lowerExponentialSample W t).prod (unitExpSample W)) (unitExpSample W) := by
  let μ := expMeasure 1
  let ν := cond μ (Iic t)
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure (unitExp_Iic_ne_zero ht)
  exact (measurePreserving_pi (fun _ : Fin W ↦ ν.prod μ) (fun _ ↦ μ)
    (fun _ ↦ measurePreserving_mergeOnSet μ measurableSet_Iic (unitExp_Iic_ne_zero ht))).comp
    (measurePreserving_pi_prod_assemble (fun _ : Fin W ↦ ν) (fun _ ↦ μ))

theorem ae_lowerExponentialSample_le (W : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂lowerExponentialSample W t, ∀ j, x j ≤ t := by
  have hBase : ∀ᵐ x ∂cond (expMeasure 1) (Iic t), x ≤ t := by
    rw [ae_iff, show {x : ℝ | ¬ x ≤ t} = (Iic t)ᶜ from rfl,
      cond_apply measurableSet_Iic, Set.inter_compl_self, measure_empty, mul_zero]
  rw [ae_all_iff]
  intro j
  let _ := cond_isProbabilityMeasure (unitExp_Iic_ne_zero ht)
  exact ae_of_ae_map (measurable_pi_apply j).aemeasurable
    ((measurePreserving_eval (fun _ : Fin W ↦ cond (expMeasure 1) (Iic t)) j).map_eq.symm ▸ hBase)

end NHBandPoisson
