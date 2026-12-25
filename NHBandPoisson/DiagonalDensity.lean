module

public import NHBandPoisson.EntryDensity
public import NHBandPoisson.DiagonalSplit

/-! The density of the independent diagonal coordinates. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

private theorem lintegral_pi_prod_fin {E : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] {n : ℕ} (f : Fin n → E → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → E, ∏ i, f i (x i) =
      ∏ i, ∫⁻ z, f i z := by
  induction n with
  | zero => simp [volume_pi, Measure.pi_empty_univ]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) 0
    let μ : Measure (E × (Fin n → E)) := (volume : Measure E).prod volume
    have he : MeasurePreserving e.symm μ volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) 0).symm _
    calc
      _ = ∫⁻ p : E × (Fin n → E), f 0 p.1 * ∏ i, f i.succ (p.2 i) ∂μ := by
        rw [← he.lintegral_comp_emb e.symm.measurableEmbedding]
        apply lintegral_congr
        intro p
        have he' : e.symm p = Fin.cons p.1 p.2 := by
          funext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        change (∏ i, f i (e.symm p i)) = _
        rw [he', Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      _ = (∫⁻ z, f 0 z) * ∫⁻ x : Fin n → E, ∏ i, f i.succ (x i) :=
        lintegral_prod_mul (g := fun x : Fin n → E ↦ ∏ i : Fin n, f i.succ (x i))
          (hf 0).aemeasurable
          (Finset.measurable_fun_prod _ fun i _ ↦ (hf i.succ).comp (measurable_pi_apply i)).aemeasurable
      _ = _ := by
        rw [ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ), Fin.prod_univ_succ]

theorem lintegral_pi_prod {I E : Type*} [Fintype I] [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] (f : I → E → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : I → E, ∏ i, f i (x i) =
      ∏ i, ∫⁻ z, f i z := by
  let e := (Fintype.equivFin I).symm
  let changeIndex := MeasurableEquiv.piCongrLeft (fun _ : I ↦ E) e
  have he : MeasurePreserving changeIndex volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : I ↦ E) e
  rw [← he.lintegral_comp_emb changeIndex.measurableEmbedding]
  simp_rw [← e.prod_comp, changeIndex, MeasurableEquiv.piCongrLeft_apply_apply]
  exact lintegral_pi_prod_fin (fun i ↦ f (e i)) (fun i ↦ hf (e i))

noncomputable def diagonalDensity (W ℓ : ℕ) (d : BandVector W ℓ) : ℝ≥0∞ :=
  ∏ i, entryDensity W (d i)

theorem measurable_diagonalDensity (W ℓ : ℕ) :
    Measurable (diagonalDensity W ℓ) :=
  Finset.measurable_fun_prod _ fun i _ ↦ (measurable_entryDensity W).comp (measurable_pi_apply i)

theorem pi_eq_withDensity_prod_of_sigmaFinite {I E : Type*} [Fintype I] [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] (f : I → E → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hfin : ∀ i, SigmaFinite ((volume : Measure E).withDensity (f i))) :
    Measure.pi (fun i ↦ (volume : Measure E).withDensity (f i)) =
      volume.withDensity (fun d ↦ ∏ i, f i (d i)) := by
  let _ := hfin
  apply Measure.pi_eq
  intro U hU
  have hmeas : MeasurableSet (Set.univ.pi U) := MeasurableSet.univ_pi hU
  rw [withDensity_apply _ hmeas, ← lintegral_indicator hmeas]
  have heq : (Set.univ.pi U).indicator (fun d ↦ ∏ i, f i (d i)) =
      fun d ↦ ∏ i, (U i).indicator (f i) (d i) := by
    classical
    funext d
    by_cases hp : d ∈ Set.univ.pi U
    · rw [Set.indicator_of_mem hp]
      exact Finset.prod_congr rfl fun i _ ↦
        (Set.indicator_of_mem (hp i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hp]
      have hn : ¬ ∀ i, d i ∈ U i := fun h ↦ hp (fun i _ ↦ h i)
      push Not at hn
      obtain ⟨i, hi⟩ := hn
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [heq, lintegral_pi_prod _ (fun i ↦ (hf i).indicator (hU i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [lintegral_indicator (hU i), withDensity_apply _ (hU i)]

theorem pi_eq_withDensity_prod {I E : Type*} [Fintype I] [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] (f : I → E → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (hfin : ∀ i, IsFiniteMeasure ((volume : Measure E).withDensity (f i))) :
    Measure.pi (fun i ↦ (volume : Measure E).withDensity (f i)) =
      volume.withDensity (fun d ↦ ∏ i, f i (d i)) := by
  let _ := hfin
  exact pi_eq_withDensity_prod_of_sigmaFinite f hf fun _ ↦ inferInstance

theorem diagonalLaw_eq_withDensity {W ℓ : ℕ} (hW : 0 < W) :
    diagonalLaw W ℓ = volume.withDensity (diagonalDensity W ℓ) := by
  have hfin (i : Site W ℓ) : IsFiniteMeasure ((volume : Measure ℂ).withDensity (entryDensity W)) := by
    rw [← entryLaw_eq_withDensity hW]
    infer_instance
  unfold diagonalLaw diagonalDensity
  simp_rw [entryLaw_eq_withDensity hW]
  exact pi_eq_withDensity_prod (fun _ : Site W ℓ ↦ entryDensity W)
    (fun _ ↦ measurable_entryDensity W) hfin

end NHBandPoisson
