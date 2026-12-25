module

public import NHBandPoisson.OpenMultipleHitCompanion

/-! The first-coordinate marginal of marked ordered pairs with small
gap is the companion density integrated in Section 7. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev OpenEigenvalueLabel (W ℓ : ℕ) := Fin (Fintype.card (Site W ℓ))

noncomputable def openRowPairGapPoint (j k : OpenEigenvalueLabel W ℓ) (A : BandMatrix W ℓ) : ℂ × ℂ :=
  (orderedEigenvalues A j,orderedEigenvalues A k-orderedEigenvalues A j)

theorem measurable_openRowPairGapPoint (j k : OpenEigenvalueLabel W ℓ) :
    Measurable (openRowPairGapPoint j k) := by
  have hj := measurable_orderedEigenvalues (ι := Site W ℓ) |>.eval (a := j)
  have hk := measurable_orderedEigenvalues (ι := Site W ℓ) |>.eval (a := k)
  exact hj.prodMk (hk.sub hj)

noncomputable def openRowPairGapWeight (i : Site W ℓ) (j : OpenEigenvalueLabel W ℓ)
    (A : BandMatrix W ℓ) : ℝ≥0∞ :=
  gaussianRowSpectralMark W A (orderedEigenvalues A j) i (Function.Embedding.subtype
    (fun c : Site W ℓ ↦ OpenAdjacent i.1 c.1))

theorem measurable_openRowPairGapWeight (i : Site W ℓ) (j : OpenEigenvalueLabel W ℓ) :
    Measurable (openRowPairGapWeight i j) := by
  let e : OpenRowColumns i ↪ Site W ℓ := Function.Embedding.subtype _
  let T (A : BandMatrix W ℓ) : BandMatrix W ℓ × ℂ := (A,orderedEigenvalues A j)
  have hT : Measurable T := measurable_id.prodMk (measurable_orderedEigenvalues.eval (a := j))
  change Measurable ((fun p : BandMatrix W ℓ × ℂ ↦ gaussianRowSpectralMark W p.1 p.2 i e) ∘ T)
  exact (measurable_gaussianRowSpectralMark i e).comp hT

noncomputable def openRowPairGapMeasure (i : Site W ℓ) : Measure (ℂ × ℂ) :=
  ∑ j : OpenEigenvalueLabel W ℓ, ∑ k : OpenEigenvalueLabel W ℓ,
    if j=k then 0 else ((openMatrixLaw W ℓ).withDensity (openRowPairGapWeight i j)).map
      (openRowPairGapPoint j k)

theorem lintegral_openRowPairGapMeasure (i : Site W ℓ) {H : ℂ × ℂ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ q, H q ∂openRowPairGapMeasure i)=
    ∫⁻ A, ∑ j : OpenEigenvalueLabel W ℓ, ∑ k : OpenEigenvalueLabel W ℓ,
      openRowPairGapWeight i j A*(if j=k then 0 else H (openRowPairGapPoint j k A))
      ∂openMatrixLaw W ℓ := by
  let F (j k : OpenEigenvalueLabel W ℓ) (A : BandMatrix W ℓ) :=
    openRowPairGapWeight i j A*(if j=k then 0 else H (openRowPairGapPoint j k A))
  have hF (j k : OpenEigenvalueLabel W ℓ) : Measurable (F j k) := by
    unfold F
    split_ifs
    · exact (measurable_openRowPairGapWeight i j).mul measurable_const
    · exact (measurable_openRowPairGapWeight i j).mul (hH.comp (measurable_openRowPairGapPoint j k))
  change (∫⁻ q, H q ∂openRowPairGapMeasure i)=∫⁻ A, ∑ j, ∑ k, F j k A ∂openMatrixLaw W ℓ
  unfold openRowPairGapMeasure
  rw [lintegral_finsetSum _ (fun j _ ↦ Finset.measurable_fun_sum _ (fun k _ ↦ hF j k))]
  simp_rw [lintegral_finset_sum_measure,lintegral_finsetSum _ (fun k _ ↦ hF _ k)]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : j=k
  · simp [h,F]
  · rw [if_neg h,lintegral_map hH (measurable_openRowPairGapPoint j k)]
    let T := H ∘ openRowPairGapPoint j k
    change (∫⁻ A, T A ∂(openMatrixLaw W ℓ).withDensity (openRowPairGapWeight i j))=_
    rw [lintegral_withDensity_eq_lintegral_mul (openMatrixLaw W ℓ) (measurable_openRowPairGapWeight i j)
      (show Measurable T from hH.comp (measurable_openRowPairGapPoint j k))]
    simp only [F,T,Function.comp_apply,Pi.mul_apply,if_neg h]

theorem eigenvalueCompanionMark_eq_labelCount (A : BandMatrix W ℓ) (hA : A.charpoly.Separable)
    (j : OpenEigenvalueLabel W ℓ) (r : ℝ) :
    eigenvalueCompanionMark r (orderedEigenvalues A j,A) =
      ∑ k : OpenEigenvalueLabel W ℓ, if j=k then 0 else
        (ball (0:ℂ) (2*r)).indicator (fun _ ↦ (1:ℝ≥0∞)) (openRowPairGapPoint j k A).2 := by
  classical
  let z := orderedEigenvalues A j
  let U := ball (0:ℂ) (2*r)
  let f (k : OpenEigenvalueLabel W ℓ) := orderedEigenvalues A k-z
  let s := Finset.univ.filter (fun k ↦ j≠k ∧ f k∈U)
  let S : Set ℂ := {u | u∈U ∧ u≠0 ∧ (shiftedDetPolynomial A).eval (z+u)=0}
  have hf : Function.Injective f := fun _ _ he ↦
    orderedEigenvalues_injective_of_separable hA (by unfold f at he; linear_combination he)
  have hIm : f '' (s:Set (OpenEigenvalueLabel W ℓ))=S := by
    ext w
    constructor
    · rintro ⟨k,hk,rfl⟩
      have hk' : j≠k ∧ f k∈U := (Finset.mem_filter.mp hk).2
      refine ⟨hk'.2,sub_ne_zero.mpr ((orderedEigenvalues_injective_of_separable hA).ne hk'.1.symm),?_⟩
      rw [show z+f k=orderedEigenvalues A k by unfold f; abel,eval_shiftedDetPolynomial_eq_zero_iff_isRoot]
      exact orderedEigenvalues_isRoot A k
    · intro hw
      have hRoot : A.charpoly.IsRoot (z+w) :=
        (eval_shiftedDetPolynomial_eq_zero_iff_isRoot A _).mp hw.2.2
      obtain ⟨k,hk⟩ := (mem_roots_iff_exists_orderedEigenvalues A _).mp
        ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hRoot)
      have hkf : f k=w := by unfold f; rw [hk]; abel
      have hne : j≠k := by
        intro he
        apply hw.2.1
        simpa only [← he,f,z,sub_self] using hkf.symm
      exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,hkf ▸ hw.1⟩,hkf⟩
  change (S.encard:ℝ≥0∞)=∑ k, if j=k then 0 else U.indicator (fun _ ↦ (1:ℝ≥0∞)) (f k)
  rw [← hIm,hf.encard_image,encard_coe_eq_coe_finsetCard]
  calc
    _ = ∑ _k ∈ s, (1:ℝ≥0∞) := by simp
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : j=k <;> by_cases hU : f k∈U <;> simp [s,h,hU]

set_option maxHeartbeats 1800000 in
theorem openRowPairGapMeasure_prod_ball_eq_companionDensity (hW : 0<W) (i : Site W ℓ)
    {S : Set ℂ} (hS : MeasurableSet S) (r : ℝ) :
    openRowPairGapMeasure i (S ×ˢ ball (0:ℂ) (2*r)) =
      ∫⁻ z in S, boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (eigenvalueCompanionMark r) z := by
  let P : BoxEntrySupport W ℓ := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let U := ball (0:ℂ) (2*r)
  let K := (S ×ˢ U).indicator (fun _ ↦ (1:ℝ≥0∞))
  let H := (Prod.fst ⁻¹' S).indicator (eigenvalueCompanionMark (W := W) (ℓ:=ℓ) r)
  have hH : Measurable H :=
    (measurable_eigenvalueCompanionMark r).indicator (measurable_fst hS)
  have hK : Measurable K := measurable_const.indicator (hS.prod measurableSet_ball)
  rw [← lintegral_indicator_one (hS.prod measurableSet_ball)]
  change (∫⁻ q, K q ∂openRowPairGapMeasure i)=_
  rw [lintegral_openRowPairGapMeasure i hK,← lintegral_indicator hS,
    ← boxRowMarkedDensity_first_indicator,
    ← lintegral_openRowMarkedSpectralSum hW i hH]
  apply lintegral_congr_ae
  filter_upwards [ae_openCharpoly_separable (ℓ := ℓ) hW] with A hSep
  apply Finset.sum_congr rfl
  intro j _
  let z := orderedEigenvalues A j
  rw [← Finset.mul_sum]
  change openRowPairGapWeight i j A*
    (∑ k : OpenEigenvalueLabel W ℓ, if j=k then 0 else K (openRowPairGapPoint j k A)) =
    openRowPairGapWeight i j A*H (z,A)
  congr 1
  by_cases hz : z∈S
  · have hmem : (z,A)∈Prod.fst ⁻¹' S := hz
    rw [show H (z,A)=eigenvalueCompanionMark r (z,A) from indicator_of_mem hmem _,
      eigenvalueCompanionMark_eq_labelCount A hSep j]
    apply Finset.sum_congr rfl
    intro k _
    have hk : openRowPairGapPoint j k A∈S ×ˢ U ↔ (openRowPairGapPoint j k A).2∈U :=
      and_iff_right hz
    change (if j=k then 0 else (S ×ˢ U).indicator (fun _ ↦ (1:ℝ≥0∞)) (openRowPairGapPoint j k A)) =
      (if j=k then 0 else U.indicator (fun _ ↦ (1:ℝ≥0∞)) (openRowPairGapPoint j k A).2)
    by_cases hU : (openRowPairGapPoint j k A).2∈U
    · rw [indicator_of_mem (hk.mpr hU),indicator_of_mem hU]
    · rw [indicator_of_notMem (fun hp ↦ hU (hk.mp hp)),indicator_of_notMem hU]
  · have hmem : (z,A)∉Prod.fst ⁻¹' S := hz
    rw [show H (z,A)=0 from indicator_of_notMem hmem _]
    have hK₀ (k : OpenEigenvalueLabel W ℓ) : K (openRowPairGapPoint j k A)=0 :=
      indicator_of_notMem (fun h ↦ hz h.1) _
    simp [hK₀]

end NHBandPoisson
