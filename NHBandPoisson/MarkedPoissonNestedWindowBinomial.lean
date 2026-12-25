module

public import NHBandPoisson.PoissonConditionedArrivalTails
public import NHBandPoisson.ProportionalPoissonAllocation
public import NHBandPoisson.ConditionalEventVariation
public import Mathlib.Probability.Distributions.Binomial

/-! The count in a subset of a conditioned window has the exact
binomial law with parameter given by the ratio of the two areas. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal unitInterval Classical

namespace NHBandPoisson.MarkedPoissonSample

theorem law_spectralWindowCountVector_singleton_eq_product {α : Type*} [Fintype α]
    {B : α → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    (hDis : ∀ i j, i ≠ j → volume (B i ∩ B j) = 0) (k : α → ℕ) :
    law {x | (fun i ↦ spectralWindowCount (B i) x) = k} =
      planarPoissonWindowCountVectorLaw B {k} := by
  let F (y : PlanarPoissonSample.State) (i : α) := PlanarPoissonSample.borelWindowCount (B i) y
  have hF : Measurable F := Measurable.of_eval (fun i ↦ PlanarPoissonSample.measurable_borelWindowCount (hB i))
  have hk : MeasurableSet ({k} : Set (α → ℕ)) := measurableSet_singleton _
  change law ((F ∘ forgetLocations) ⁻¹' {k}) = _
  rw [← Measure.map_apply (hF.comp measurable_forgetLocations) hk,
    ← Measure.map_map hF measurable_forgetLocations, map_law_forgetLocations]
  change PlanarPoissonSample.borelWindowCountVectorLaw B {k} = _
  rw [PlanarPoissonSample.borelWindowCountVectorLaw_eq_product hB hBb hDis]

theorem spectralWindowCount_add_sdiff {B D : Set ℂ} (hBD : B ⊆ D) (hB : MeasurableSet B)
    (hD : MeasurableSet D) (hDb : Bornology.IsBounded D) (x : State) :
    spectralWindowCount D x = spectralWindowCount B x + spectralWindowCount (D \ B) x := by
  let y := forgetLocations x
  have hUnion : D = B ∪ (D \ B) := (union_sdiff_cancel hBD).symm
  have hDis : Disjoint B (D \ B) := disjoint_sdiff_right
  have h := (congrArg (PlanarPoissonSample.atoms y) hUnion).trans (measure_union hDis (hD.diff hB))
  rw [PlanarPoissonSample.atoms_apply_eq_borelWindowCount hD hDb,
    PlanarPoissonSample.atoms_apply_eq_borelWindowCount hB (hDb.subset hBD),
    PlanarPoissonSample.atoms_apply_eq_borelWindowCount (hD.diff hB) (hDb.subset sdiff_subset)] at h
  exact_mod_cast h

def windowCountAreaRatio {B D : Set ℂ} (hBD : B ⊆ D) (hArea : 0 < volume.real D) : I :=
  ⟨volume.real B / volume.real D, div_nonneg measureReal_nonneg hArea.le,
    (div_le_one hArea).mpr (measureReal_mono hBD (fun hn ↦ hArea.ne' (by simp [measureReal_def, hn])))⟩

theorem map_cond_spectralWindowCount_eq_binomial {B D : Set ℂ}
    (hBD : B ⊆ D) (hB : MeasurableSet B) (hD : MeasurableSet D) (hDb : Bornology.IsBounded D)
    (hArea : 0 < volume.real D) (m : ℕ) :
    (cond law {x | spectralWindowCount D x = m}).map (spectralWindowCount B) =
      binomial m (windowCountAreaRatio hBD hArea) := by
  let E := {x | spectralWindowCount D x = m}
  let F := spectralWindowCount B
  let a := (volume D).toNNReal
  have ha : 0 < a := by exact_mod_cast hArea
  have hE : MeasurableSet E := measurableSet_poissonSpectralCountEvent hD m
  have hEvent : law.real E = (poissonMeasure a).real {m} := real_spectralWindowCountEvent hD hDb m
  have hPos : 0 < law.real E := hEvent ▸ poissonMeasure_real_singleton_pos m ha
  have hNonzero : law E ≠ 0 := fun hn ↦ hPos.ne' (by simp [measureReal_def, hn])
  have : IsProbabilityMeasure (cond law E) := cond_isProbabilityMeasure hNonzero
  have hF : Measurable F := measurable_spectralWindowCount hB
  have : IsProbabilityMeasure ((cond law E).map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  apply ext_iff_measureReal_singleton.mpr
  intro k
  change ((cond law E).map F).real {k} = _
  rw [cond_map_real_apply law hE hF (measurableSet_singleton _), binomial_real_singleton]
  by_cases hk : k ≤ m
  · let U : Fin 2 → Set ℂ := ![B, D \ B]
    let v : Fin 2 → ℕ := ![k, m - k]
    have hU (i : Fin 2) : MeasurableSet (U i) := by
      fin_cases i
      · exact hB
      · exact hD.diff hB
    have hUs (i : Fin 2) : U i ⊆ D := by
      fin_cases i
      · exact hBD
      · exact sdiff_subset
    have hDis (i j : Fin 2) (h : i ≠ j) : volume (U i ∩ U j) = 0 := by
      fin_cases i <;> fin_cases j
      · exact (h rfl).elim
      · change volume (B ∩ (D \ B)) = 0
        rw [disjoint_sdiff_right.inter_eq, measure_empty]
      · change volume ((D \ B) ∩ B) = 0
        rw [disjoint_sdiff_right.symm.inter_eq, measure_empty]
      · exact (h rfl).elim
    have hPre : E ∩ F ⁻¹' {k} = {x | (fun i ↦ spectralWindowCount (U i) x) = v} := by
      ext x
      change (spectralWindowCount D x = m ∧ spectralWindowCount B x = k) ↔
        (fun i ↦ spectralWindowCount (U i) x) = v
      rw [spectralWindowCount_add_sdiff hBD hB hD hDb, funext_iff, Fin.forall_fin_two]
      change (spectralWindowCount B x + spectralWindowCount (D \ B) x = m ∧ spectralWindowCount B x = k) ↔
        spectralWindowCount B x = k ∧ spectralWindowCount (D \ B) x = m - k
      omega
    let p (i : Fin 2) := (volume (U i)).toNNReal / a
    have hScale (i : Fin 2) : p i * a = (volume (U i)).toNNReal := div_mul_cancel₀ _ ha.ne'
    have hFinite : volume D ≠ ∞ := ne_top_of_le_ne_top hDb.isCompact_closure.measure_lt_top.ne
      (measure_mono subset_closure)
    have hSumArea : volume.real B + volume.real (D \ B) = volume.real D := by
      rw [← measureReal_union disjoint_sdiff_right (hD.diff hB)
        (ne_top_of_le_ne_top hFinite (measure_mono hBD))
        (ne_top_of_le_ne_top hFinite (measure_mono sdiff_subset)), union_sdiff_cancel hBD]
    have hp : (∑ i, (p i : ℝ)) = 1 := by
      rw [Fin.sum_univ_two]
      change volume.real B / volume.real D + volume.real (D \ B) / volume.real D = 1
      rw [← add_div, hSumArea, div_self hArea.ne']
    have hp₀ : (p 0 : ℝ) = (windowCountAreaRatio hBD hArea : ℝ) := rfl
    have hp₁ : (p 1 : ℝ) = 1 - (windowCountAreaRatio hBD hArea : ℝ) := by
      rw [Fin.sum_univ_two, hp₀] at hp
      linarith
    have hCard : (∑ i, v i) = m := by
      rw [Fin.sum_univ_two]
      change k + (m - k) = m
      omega
    rw [hPre, measureReal_def, law_spectralWindowCountVector_singleton_eq_product hU
      (fun i ↦ hDb.subset (hUs i)) hDis v, ← measureReal_def, hEvent]
    change (poissonCountVectorLaw (fun i ↦ (volume (U i)).toNNReal)).real {v} / (poissonMeasure a).real {m} = _
    have hAlloc := conditional_multinomialAllocationWeight p hp ha v
    rw [hCard, show (fun i ↦ p i * a) = (fun i ↦ (volume (U i)).toNNReal) from funext hScale] at hAlloc
    rw [hAlloc, multinomialAllocationWeight, Fin.prod_univ_two, hp₀, hp₁]
    have hChoose : Nat.multinomial Finset.univ v = m.choose k := by
      rw [Nat.multinomial_univ_two, show k + (m - k) = m by omega,
        ← Nat.choose_mul_factorial_mul_factorial hk, mul_assoc,
        Nat.mul_div_cancel _ (by positivity)]
    rw [hChoose]
    exact (mul_assoc _ _ _).symm
  · have hPre : E ∩ F ⁻¹' {k} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      change spectralWindowCount D x = m ∧ spectralWindowCount B x = k at hx
      have hAdd := spectralWindowCount_add_sdiff hBD hB hD hDb x
      omega
    rw [hPre, measureReal_empty, zero_div, Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]
    simp

theorem volume_radialArea_preimage_Iio (t : ℝ) :
    (volume : Measure ℂ) (radialArea ⁻¹' Iio t) = ENNReal.ofReal t := by
  rw [← radialAreaLebesgue_apply measurableSet_Iio, radialAreaLebesgue, Measure.restrict_apply measurableSet_Iio,
    show Iio t ∩ Ici (0 : ℝ) = Ico 0 t by ext u; simp [and_comm],
    Real.volume_Ico, sub_zero]

theorem cond_law_radialArrivalGe_eq_binomial_Iic {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hT : 0 < T) (m k : ℕ) :
    (cond law {x | spectralWindowCount (radialArea ⁻¹' Iio T) x = m})
      {x | t ≤ PlanarPoissonSample.radialAreaArrival (forgetLocations x) k} =
      binomial m ⟨t / T, div_nonneg ht hT.le, (div_le_one hT).mpr htT⟩ (Iic k) := by
  let B := radialArea ⁻¹' Iio t
  let D := radialArea ⁻¹' Iio T
  let E := {x | spectralWindowCount D x = m}
  let ν := cond law E
  have hB : MeasurableSet B := continuous_radialArea.measurable measurableSet_Iio
  have hD : MeasurableSet D := continuous_radialArea.measurable measurableSet_Iio
  have hDb : Bornology.IsBounded D := by
    rw [show D = Metric.ball (0 : ℂ) (Real.sqrt (T / Real.pi)) from radialArea_preimage_Iio hT.le]
    exact Metric.isBounded_ball
  have hSub : B ⊆ D := preimage_mono (Iio_subset_Iio htT)
  have hAreaT : volume.real D = T := by
    simp only [D, measureReal_def, volume_radialArea_preimage_Iio, ENNReal.toReal_ofReal hT.le]
  have hArea : 0 < volume.real D := hAreaT.symm ▸ hT
  have hAreaB : volume.real B = t := by
    simp only [B, measureReal_def, volume_radialArea_preimage_Iio, ENNReal.toReal_ofReal ht]
  have hTail : ∀ᵐ x ∂law, t ≤ PlanarPoissonSample.radialAreaArrival (forgetLocations x) k ↔
      spectralWindowCount B x ≤ k :=
    ae_of_ae_map measurable_forgetLocations.aemeasurable
      (map_law_forgetLocations.symm ▸ PlanarPoissonSample.ae_radialAreaArrival_ge_iff_count ht k)
  have hTailν : ∀ᵐ x ∂ν, t ≤ PlanarPoissonSample.radialAreaArrival (forgetLocations x) k ↔
      spectralWindowCount B x ≤ k := cond_absolutelyContinuous.ae_le hTail
  have hEq : {x | t ≤ PlanarPoissonSample.radialAreaArrival (forgetLocations x) k} =ᵐ[ν]
      (spectralWindowCount B) ⁻¹' Iic k :=
    hTailν.mono fun _ hx ↦ propext hx
  change ν _ = _
  rw [measure_congr hEq, ← Measure.map_apply (measurable_spectralWindowCount hB) measurableSet_Iic,
    map_cond_spectralWindowCount_eq_binomial hSub hB hD hDb hArea m]
  congr 2
  apply Subtype.ext
  change volume.real B / volume.real D = t / T
  rw [hAreaB, hAreaT]

theorem real_cond_law_radialArrivalGe {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hT : 0 < T) (m k : ℕ) :
    (cond law {x | spectralWindowCount (radialArea ⁻¹' Iio T) x = m}).real
      {x | t ≤ PlanarPoissonSample.radialAreaArrival (forgetLocations x) k} =
      ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) * (t / T)^j * (1 - t / T)^(m - j) := by
  rw [measureReal_def, cond_law_radialArrivalGe_eq_binomial_Iic ht htT hT,
    show Iic k = (Finset.range (k + 1) : Set ℕ) by ext j; simp,
    ← measureReal_def, ← sum_measureReal_singleton]
  simp_rw [binomial_real_singleton]

end NHBandPoisson.MarkedPoissonSample
