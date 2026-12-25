module

public import NHBandPoisson.UniformLabelSelection
public import NHBandPoisson.FiniteMeasureAllocationKernel
public import NHBandPoisson.MeasureFiberCoupling

/-! Sample a law conditional on an accepted target label, with a
residual law on the remaining outcomes. The source marginal is
preserved exactly. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal BigOperators NHBandPoisson

namespace NHBandPoisson

theorem exists_uniformLabelMatchingKernel
    {Ω Ω' K : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace K] [DiscreteMeasurableSpace K]
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → K} {g : Ω' → K} (hf : Measurable f) (hg : Measurable g) (T : Finset K) :
    ∃ κ : Kernel (Ω' × ℝ) Ω, IsMarkovKernel κ ∧
      ((ν.prod openUnitUniform) ⊗ₘ κ).map Prod.snd = μ ∧
      ∀ a : Ω' × ℝ, g a.1 ∈ T →
        a.2 ∈ Ioo 0 (matchedLabelThreshold (μ (f ⁻¹' {g a.1})) (ν (g ⁻¹' {g a.1}))) →
          ∀ᵐ x ∂κ a, f x = g a.1 := by
  classical
  let U (k : K) := f ⁻¹' {k}
  let V (k : K) := g ⁻¹' {k}
  let w (k : K) := matchedLabelThreshold (μ (U k)) (ν (V k))
  let m (k : K) := min (μ (U k)) (ν (V k))
  let ρ (i : ↥T) := m i.val • ProbabilityTheory.cond μ (U i.val)
  let M := ∑ i, ρ i
  have hU k : MeasurableSet (U k) := hf (measurableSet_singleton k)
  have hρ (i : ↥T) : ρ i ≤ μ.restrict (U i.val) := smul_cond_le_restrict (min_le_left _ _)
  have hM : M ≤ μ := calc
    _ ≤ ∑ i : ↥T, μ.restrict (U i.val) := Finset.sum_le_sum (fun i _ ↦ hρ i)
    _ = μ.restrict (⋃ k ∈ T, U k) := by
      rw [Measure.restrict_biUnion_finset (pairwiseDisjoint_fiber f T) hU,Measure.sum_fintype]
    _ ≤ _ := Measure.restrict_le_self
  have : IsFiniteMeasure M := isFiniteMeasure_of_le μ hM
  have hρMass (i : ↥T) : ρ i univ = m i.val := by
    by_cases h : μ (U i.val) = 0
    · simp [ρ,m,h]
    · have := cond_isProbabilityMeasure h
      change (m i.val • ProbabilityTheory.cond μ (U i.val)) univ = _
      rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  let D : Fin 1 ⊕ ↥T → Measure Ω := Sum.elim (fun _ ↦ μ-M) ρ
  have : ∀ t, IsFiniteMeasure (D t) := by
    intro t
    cases t with
    | inl _ => exact isFiniteMeasure_of_le μ Measure.sub_le
    | inr i => exact isFiniteMeasure_of_le μ ((hρ i).trans Measure.restrict_le_self)
  have hSum : ∑ t, D t = μ := by
    rw [Fintype.sum_sum_type]
    simp only [D,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
    change μ-M+M=μ
    exact Measure.sub_add_cancel_of_le hM
  let baseLaw := ν.prod openUnitUniform
  let l := uniformSelectedLabel T g w
  let P := baseLaw.map l
  have hl : Measurable l := measurable_uniformSelectedLabel T hg w
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).mpr inferInstance
  have hSome (i : ↥T) : P {Sum.inr i} = D (Sum.inr i) univ := by
    change baseLaw.map l {Sum.inr i} = ρ i univ
    rw [map_uniformSelectedLabel_inr ν T hg w i (matchedLabelThreshold_le_one _ (measure_ne_top ν _)),
      hρMass]
    exact mul_ofReal_matchedLabelThreshold _ (measure_ne_top ν _)
  have hMass : ∀ t, P {t} = D t univ := by
    intro t
    cases t with
    | inr i => exact hSome i
    | inl j =>
      have hTotal : ∑ t : Fin 1 ⊕ ↥T, P {t} = ∑ t, D t univ := by
        rw [sum_measure_singleton,Finset.coe_univ,← Measure.finsetSum_apply,hSum,measure_univ,measure_univ]
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at hTotal
      simp only [Fintype.sum_unique,hSome] at hTotal
      have hf : (∑ i : ↥T, D (Sum.inr i) univ) ≠ ∞ := by
        rw [← Measure.finsetSum_apply]
        exact measure_ne_top M univ
      have hj : j=0 := Subsingleton.elim _ _
      rw [hj]
      rw [show (default : Fin 1) = 0 from Subsingleton.elim _ _] at hTotal
      exact (ENNReal.add_left_inj hf).mp hTotal
  let κ := finiteMeasureAllocationKernel μ D hl
  refine ⟨κ,inferInstanceAs (IsMarkovKernel (finiteMeasureAllocationKernel μ D hl)),
    map_snd_compProd_finiteMeasureAllocationKernel μ baseLaw D hl hMass hSum,?_⟩
  intro a ha ht
  let i : ↥T := ⟨g a.1,ha⟩
  have hSel : l a = Sum.inr i := (uniformSelectedLabel_eq_inr_iff T g w a i).mpr ⟨rfl,ht⟩
  have hw : 0 < w i.val := ht.1.trans ht.2
  have hα : μ (U i.val) ≠ 0 := ne_zero_of_matchedLabelThreshold_pos hw
  have hβ : ν (V i.val) ≠ 0 := by
    intro hz
    simp [w,matchedLabelThreshold,hz] at hw
  have hPos : ρ i univ ≠ 0 := by
    rw [hρMass]
    exact (lt_min (pos_iff_ne_zero.mpr hα) (pos_iff_ne_zero.mpr hβ)).ne'
  change ∀ᵐ x ∂finiteMeasureAllocationKernel μ D hl a, f x = g a.1
  rw [finiteMeasureAllocationKernel_apply,hSel]
  change ∀ᵐ x ∂normalizeMeasureOr μ (ρ i), f x = g a.1
  rw [normalizeMeasureOr,ite_eq_right hPos,ProbabilityTheory.cond,Measure.restrict_univ]
  exact ae_smul_measure (ae_smul_measure (ae_cond_mem (μ:=μ) (hU i.val)) _) _

end NHBandPoisson
