module

public import NHBandPoisson.DiagonalDensity

/-! Fubini's formula for a product of densities on varying coordinate spaces. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

private theorem lintegral_dep_prod_fin {n : ℕ} {E : Fin n → Type*}
    [∀ i, MeasureSpace (E i)] [∀ i, SigmaFinite (volume : Measure (E i))]
    (f : ∀ i, E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : ∀ i, E i, ∏ i, f i (x i)) = ∏ i, ∫⁻ z, f i z := by
  induction n with
  | zero => simp [volume_pi, Measure.pi_empty_univ]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove E 0
    let P := E 0 × (∀ i : Fin n, E i.succ)
    let μ := (volume : Measure P)
    have he : MeasurePreserving e.symm μ volume :=
      (volume_preserving_piFinSuccAbove E 0).symm _
    have hprod : Measurable (fun x : ∀ i : Fin n, E i.succ ↦ ∏ i, f i.succ (x i)) :=
      Finset.measurable_fun_prod _ (fun i _ ↦ (hf i.succ).comp (measurable_pi_apply i))
    calc
      _ = ∫⁻ p : P, f 0 p.1 * ∏ i, f i.succ (p.2 i) ∂μ := by
        rw [← he.lintegral_comp_emb e.symm.measurableEmbedding]
        apply lintegral_congr
        intro p
        have hp₀ : e.symm p 0 = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
        have hpₛ (i : Fin n) : e.symm p i.succ = p.2 i :=
          congrArg (fun q : P ↦ q.2 i) (e.apply_symm_apply p)
        change (∏ i, f i (e.symm p i)) = _
        rw [Fin.prod_univ_succ,hp₀]
        simp only [hpₛ]
      _ = (∫⁻ z, f 0 z) * ∫⁻ x : ∀ i : Fin n, E i.succ, ∏ i, f i.succ (x i) :=
        lintegral_prod_mul (hf 0).aemeasurable hprod.aemeasurable
      _ = _ := by rw [ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ),Fin.prod_univ_succ]

theorem lintegral_dependent_pi_prod {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasureSpace (E i)] [∀ i, SigmaFinite (volume : Measure (E i))]
    (f : ∀ i, E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : ∀ i, E i, ∏ i, f i (x i)) = ∏ i, ∫⁻ z, f i z := by
  let e := (Fintype.equivFin I).symm
  let c := MeasurableEquiv.piCongrLeft E e
  have he : MeasurePreserving c volume volume := volume_measurePreserving_piCongrLeft E e
  rw [← he.lintegral_comp_emb c.measurableEmbedding]
  simp_rw [← e.prod_comp,c,MeasurableEquiv.piCongrLeft_apply_apply]
  exact lintegral_dep_prod_fin (fun i ↦ f (e i)) (fun i ↦ hf (e i))

theorem pi_eq_withDensity_dependent_prod {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasureSpace (E i)] [∀ i, SigmaFinite (volume : Measure (E i))]
    (f : ∀ i, E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (hfin : ∀ i, SigmaFinite ((volume : Measure (E i)).withDensity (f i))) :
    Measure.pi (fun i ↦ (volume : Measure (E i)).withDensity (f i)) =
      volume.withDensity (fun d ↦ ∏ i, f i (d i)) := by
  let _ := hfin
  apply Measure.pi_eq
  intro U hU
  have hmeas : MeasurableSet (univ.pi U) := MeasurableSet.univ_pi hU
  rw [withDensity_apply _ hmeas,← lintegral_indicator hmeas]
  have heq : (univ.pi U).indicator (fun d ↦ ∏ i, f i (d i)) =
      fun d ↦ ∏ i, (U i).indicator (f i) (d i) := by
    classical
    funext d
    by_cases hp : d ∈ univ.pi U
    · rw [indicator_of_mem hp]
      exact Finset.prod_congr rfl (fun i _ ↦ (indicator_of_mem (hp i (mem_univ i)) _).symm)
    · rw [indicator_of_notMem hp]
      have hn : ¬ ∀ i, d i ∈ U i := fun h ↦ hp (fun i _ ↦ h i)
      push Not at hn
      obtain ⟨i,hi⟩ := hn
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [heq,lintegral_dependent_pi_prod _ (fun i ↦ (hf i).indicator (hU i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [lintegral_indicator (hU i),withDensity_apply _ (hU i)]

end NHBandPoisson
