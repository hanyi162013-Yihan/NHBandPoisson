module

public import NHBandPoisson.MeasureFiberCoupling
public import Mathlib.MeasureTheory.Measure.Real

/-! Coupling sources whose measurable labels have close laws, with
one label map taking values in a finite set. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal

namespace NHBandPoisson

theorem exists_measureCoupling_of_finset_labelVariation
    {Ω Ω' K : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace K] [MeasurableSingletonClass K]
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → K} {g : Ω' → K} (hf : Measurable f) (hg : Measurable g)
    (T : Finset K) (hRange : ∀ x, f x ∈ T) {ε : ℝ}
    (hVar : ∀ D : Set K, MeasurableSet D → |(μ.map f).real D - (ν.map g).real D| ≤ ε) :
    ∃ γ : Measure (Ω × Ω'), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      γ.real {p | f p.1 ≠ g p.2} ≤ ε := by
  classical
  let U (k : K) := f ⁻¹' {k}
  let V (k : K) := g ⁻¹' {k}
  have hU k : MeasurableSet (U k) := hf (measurableSet_singleton k)
  have hV k : MeasurableSet (V k) := hg (measurableSet_singleton k)
  let m k := min (μ (U k)) (ν (V k))
  let C := Measure.sum fun k : ↥T ↦ matchedFiberCoupling μ ν (U k) (V k)
  let C₁ := C.map Prod.fst
  let C₂ := C.map Prod.snd
  have hC₁ : C₁ ≤ μ := calc
    _ = Measure.sum (fun k : ↥T ↦ m k • ProbabilityTheory.cond μ (U k)) := by
      dsimp [C₁,C]
      rw [Measure.map_sum measurable_fst.aemeasurable]
      simp only [map_fst_matchedFiberCoupling,m]
    _ ≤ Measure.sum (fun k : ↥T ↦ μ.restrict (U k)) :=
      by
        apply Measure.le_iff.mpr
        intro s hs
        rw [Measure.sum_apply _ hs,Measure.sum_apply _ hs]
        exact ENNReal.tsum_le_tsum fun k ↦ smul_cond_le_restrict (U:=U k) (min_le_left _ _) s
    _ = μ.restrict (⋃ k ∈ T, U k) :=
      (Measure.restrict_biUnion_finset (pairwiseDisjoint_fiber f T) hU).symm
    _ ≤ μ := Measure.restrict_le_self
  have hC₂ : C₂ ≤ ν := calc
    _ = Measure.sum (fun k : ↥T ↦ m k • ProbabilityTheory.cond ν (V k)) := by
      dsimp [C₂,C]
      rw [Measure.map_sum measurable_snd.aemeasurable]
      simp only [map_snd_matchedFiberCoupling,m]
    _ ≤ Measure.sum (fun k : ↥T ↦ ν.restrict (V k)) :=
      by
        apply Measure.le_iff.mpr
        intro s hs
        rw [Measure.sum_apply _ hs,Measure.sum_apply _ hs]
        exact ENNReal.tsum_le_tsum fun k ↦ smul_cond_le_restrict (U:=V k) (min_le_right _ _) s
    _ = ν.restrict (⋃ k ∈ T, V k) :=
      (Measure.restrict_biUnion_finset (pairwiseDisjoint_fiber g T) hV).symm
    _ ≤ ν := Measure.restrict_le_self
  have hm₁ : C₁ univ = C univ := by simp [C₁, Measure.map_apply measurable_fst]
  have hm₂ : C₂ univ = C univ := by simp [C₂, Measure.map_apply measurable_snd]
  have : IsFiniteMeasure C₁ := isFiniteMeasure_of_le μ hC₁
  have : IsFiniteMeasure C₂ := isFiniteMeasure_of_le ν hC₂
  have hMass : C univ = ∑ k ∈ T, m k := by
    dsimp only [C]
    rw [Measure.sum_fintype, Measure.finsetSum_apply]
    simp_rw [matchedFiberCoupling_univ]
    change (∑ k : ↥T, m k) = _
    exact Finset.sum_coe_sort T m
  have hAgree : ∀ᵐ p ∂C, f p.1 = g p.2 := by
    apply Measure.ae_sum_iff.mpr
    intro k
    filter_upwards [matchedFiberCoupling_ae_mem (μ:=μ) (ν:=ν) (hU k) (hV k)] with p hp
    exact (show f p.1 = k.val from hp.1).trans (show g p.2 = k.val from hp.2).symm
  have hRemain : (μ - C₁) univ = (ν - C₂) univ := by
    rw [Measure.sub_apply MeasurableSet.univ hC₁,Measure.sub_apply MeasurableSet.univ hC₂,
      hm₁,hm₂,(measure_univ : μ univ = 1),(measure_univ : ν univ = 1)]
  obtain ⟨R,hR₁,hR₂⟩ := exists_measureCoupling_of_equal_mass hRemain
  refine ⟨R + C, ?_, ?_, ?_⟩
  · rw [Measure.map_add _ _ measurable_fst,hR₁]
    exact Measure.sub_add_cancel_of_le hC₁
  · rw [Measure.map_add _ _ measurable_snd,hR₂]
    exact Measure.sub_add_cancel_of_le hC₂
  have hRmass : R univ = 1 - C univ := calc
    _ = (R.map Prod.fst) univ := by simp [Measure.map_apply measurable_fst]
    _ = _ := by
      rw [hR₁,Measure.sub_apply MeasurableSet.univ hC₁,hm₁,(measure_univ : μ univ = 1)]
  have hZu : μ.real (f ⁻¹' (T : Set K)) = 1 := by
    have he : f ⁻¹' (T : Set K) = univ := eq_univ_of_forall hRange
    simp [he]
  let D : Finset K := T.filter fun k ↦ ν (V k) < μ (U k)
  have hD : MeasurableSet (D : Set K) := D.finite_toSet.measurableSet
  have hDiff : (ν.map g).real (D : Set K) = ∑ k ∈ D, ν.real (V k) := by
    rw [Measure.real,Measure.map_apply hg hD,← Measure.real]
    exact (sum_measureReal_preimage_singleton D fun k _ ↦ hV k).symm
  have hDiff' : (μ.map f).real (D : Set K) = ∑ k ∈ D, μ.real (U k) := by
    rw [Measure.real,Measure.map_apply hf hD,← Measure.real]
    exact (sum_measureReal_preimage_singleton D fun k _ ↦ hU k).symm
  have hCzero : C {p : Ω × Ω' | f p.1 ≠ g p.2} = 0 := by
    simpa only [ae_iff] using hAgree
  rw [Measure.real,Measure.add_apply,hCzero,add_zero]
  calc
    _ ≤ (R univ).toReal := ENNReal.toReal_mono (by rw [hRmass]; exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      (measure_mono (subset_univ _))
    _ = 1 - ∑ k ∈ T, (m k).toReal := by
      rw [hRmass,ENNReal.toReal_sub_of_le (hm₁ ▸ (hC₁ univ).trans_eq (measure_univ : μ univ = 1))
        ENNReal.one_ne_top,ENNReal.toReal_one,hMass,ENNReal.toReal_sum]
      intro k _
      exact ne_top_of_le_ne_top (measure_ne_top μ _) (min_le_left _ _)
    _ = ∑ k ∈ D, (μ.real (U k) - ν.real (V k)) := by
      rw [← hZu, ← sum_measureReal_preimage_singleton T (fun k _ ↦ hU k),← Finset.sum_sub_distrib]
      dsimp only [D]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs with hk
      · simp only [m,min_eq_right hk.le,Measure.real,U]
      · simp only [m,min_eq_left (le_of_not_gt hk),Measure.real,U,sub_self]
    _ = (μ.map f).real (D : Set K) - (ν.map g).real (D : Set K) := by
      rw [hDiff,hDiff',Finset.sum_sub_distrib]
    _ ≤ ε := (le_abs_self _).trans (hVar D hD)

/-- An event forced by label agreement and almost-sure marginal
conditions has probability at least one minus the label-law error. -/
theorem exists_measureCoupling_of_finset_labels_for_event
    {Ω Ω' K : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace K] [MeasurableSingletonClass K]
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → K} {g : Ω' → K} (hf : Measurable f) (hg : Measurable g)
    (T : Finset K) (hRange : ∀ x, f x ∈ T) {ε : ℝ}
    (hVar : ∀ D : Set K, MeasurableSet D → |(μ.map f).real D - (ν.map g).real D| ≤ ε)
    {P : Ω → Prop} {Q : Ω' → Prop} (hP : ∀ᵐ x ∂μ, P x) (hQ : ∀ᵐ y ∂ν, Q y)
    {E : Set (Ω × Ω')} (hE : MeasurableSet E)
    (hGood : ∀ x y, P x → Q y → f x = g y → (x,y) ∈ E) :
    ∃ γ : Measure (Ω × Ω'), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      1 - ε ≤ γ.real E := by
  obtain ⟨γ,hγ₁,hγ₂,hMismatch⟩ := exists_measureCoupling_of_finset_labelVariation hf hg T hRange hVar
  have : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff
    measurable_fst.aemeasurable).mp (hγ₁.symm ▸ inferInstanceAs (IsProbabilityMeasure μ))
  refine ⟨γ,hγ₁,hγ₂,?_⟩
  have hLeft := ae_of_ae_map measurable_fst.aemeasurable (hγ₁.symm ▸ hP)
  have hRight := ae_of_ae_map measurable_snd.aemeasurable (hγ₂.symm ▸ hQ)
  have hSub : Eᶜ ≤ᵐ[γ] {a | f a.1 ≠ g a.2} := by
    filter_upwards [hLeft,hRight] with a ha hb hn he
    exact hn (hGood a.1 a.2 ha hb he)
  have hFail : γ.real Eᶜ ≤ ε :=
    (ENNReal.toReal_mono (measure_ne_top γ _) (measure_mono_ae hSub)).trans hMismatch
  rw [probReal_compl_eq_one_sub hE] at hFail
  linarith only [hFail]

end NHBandPoisson
