module

public import NHBandPoisson.GaussianPinnedLeftCandidate

/-! Compare the left pin vector on the same conditioned Gaussian samples
used in the right-vector and row estimates. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ r : ℕ}

set_option maxHeartbeats 1800000 in
theorem lintegral_boxIntervalGaussianPinnedLeftDifference_le
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (μ : Measure (BandMatrix W ℓ)) [IsProbabilityMeasure μ] (hW : 0<W)
    (e : Site W r ↪ Site W ℓ) (a : Site W r) (x : DeletedSite a)
    (hAdj : ∀ y : Site W r, R (e a).1 (e y).1 ↔ OpenAdjacent a.1 y.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1)
    (z : ℂ) (hz : ‖z‖≤1) {q : ℝ} (hq : 0<q) (hq' : q≤1/2) (D M E : ℝ≥0∞)
    (hRight : ∀ y : Site W r, OpenAdjacent a.1 y.1 →
      (∫⁻ A, scalarSquarePower q (boxIntervalPinnedCandidateDifference e z a y A) ∂μ)≤D)
    (hFull : ∀ y∈activeMinorSites OpenAdjacent a, (∫⁻ A, scalarSquarePower q
      (boxMinorGreenEntry z (e a) (restrictionOmitEmbedding e a y) (restrictionOmitEmbedding e a x) A) ∂μ)≤M)
    (hDiff : ∀ y∈activeMinorSites OpenAdjacent a, (∫⁻ A, scalarSquarePower q
      (boxIntervalMinorGreenDifference e z a y x A) ∂μ)≤E) :
    (∫⁻ p, scalarSquarePower (q/2)
      (boxIntervalGaussianPinnedLeftDifference R e a hAdj hNoCut z x.val p.1 p.2)
      ∂μ.prod (Measure.pi (fun _ : AdjacentRowColumns R (e a) ↦ entryLaw W)))≤
      ((3*W:ℕ):ℝ≥0∞) *
        ((ENNReal.ofReal (140*(W:ℝ)^2)*D)^(1/2 : ℝ)*M^(1/2 : ℝ)+
          (((35*W:ℕ):ℝ≥0∞))^(1/2 : ℝ)*E^(1/2 : ℝ)) := by
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  let Q : BoxEntrySupport W r := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let : DecidablePred P := fun _ ↦ inferInstanceAs (Decidable (R _ _))
  let : DecidablePred Q := fun _ ↦ inferInstanceAs (Decidable (OpenAdjacent _ _))
  let I := AdjacentRowColumns OpenAdjacent a
  let J := AdjacentRowColumns R (e a)
  let Ω := BandMatrix W ℓ × (J → ℂ)
  let ν := Measure.pi (fun _ : J ↦ entryLaw W)
  let ρ := μ.prod ν
  let f : I ≃ J := intervalRowColumnsEquiv R e a hAdj hNoCut
  let B (p : Ω) (y : Site W ℓ) := gaussianPinnedBoxRowValue P p.1 z (e a) p.2 y
  let C (p : Ω) (y : Site W r) := gaussianPinnedBoxRowValue Q (p.1.submatrix e e) z a (p.2 ∘ f) y
  let S := activeMinorSites OpenAdjacent a
  let DR := ENNReal.ofReal (140*(W:ℝ)^2)*D
  let K := ((35*W:ℕ):ℝ≥0∞)
  have hB (y : Site W ℓ) : Measurable (fun p : Ω ↦ B p y) :=
    measurable_gaussianPinnedBoxRowValue P z (e a) y
  have hSub : Measurable (fun p : Ω ↦ p.1.submatrix e e) :=
    (continuous_id.matrix_submatrix e e).measurable.comp measurable_fst
  have hξ : Measurable (fun p : Ω ↦ p.2 ∘ f) :=
    measurable_pi_iff.mpr fun j : I ↦ (measurable_pi_apply (f j)).comp measurable_snd
  let restrictData (p : Ω) : BandMatrix W r × (I → ℂ) := (p.1.submatrix e e, p.2 ∘ f)
  have hData : Measurable restrictData := hSub.prodMk hξ
  have hC (y : Site W r) : Measurable (fun p : Ω ↦ C p y) := by
    let T (u : BandMatrix W r × (I → ℂ)) := gaussianPinnedBoxRowValue Q u.1 z a u.2 y
    have hT : Measurable T := measurable_gaussianPinnedBoxRowValue Q z a y
    change Measurable (T ∘ restrictData)
    exact hT.comp hData
  have hCard : Fintype.card I≤4*W := by
    have h := card_boxRowColumns_le_of_neighbors OpenAdjacent a (card_open_minorBlockNeighbors_le_two a.1)
    change Fintype.card I≤3*W+1 at h
    omega
  have hSupp : ∀ᵐ p ∂ρ, (∀ v : RestrictionExterior e, B p v.val=0) ∧
      ∀ y : DeletedSite a, y∉S → B p (e y.val)=0 ∧ C p y.val=0 := by
    apply Filter.Eventually.of_forall
    intro p
    refine ⟨fun v ↦ ?_,fun y hy ↦ ?_⟩
    · change gaussianPinnedBoxRowValue P p.1 z (e a) p.2 v.val=0
      have hv : ¬P (e a,v.val) := hNoCut v
      rw [gaussianPinnedBoxRowValue,dite_eq_right hv]
    · have hQ : ¬OpenAdjacent a.1 y.val.1 := fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      have hP : ¬P (e a,e y.val) := fun h ↦ hQ ((hAdj y.val).mp h)
      have hQ' : ¬Q (a,y.val) := hQ
      exact ⟨by unfold B gaussianPinnedBoxRowValue; rw [dite_eq_right hP],
        by unfold C gaussianPinnedBoxRowValue; rw [dite_eq_right hQ']⟩
  have hRow (y : DeletedSite a) (hy : y∈S) :
      (∫⁻ p, scalarSquarePower q (B p (e y.val)-C p y.val) ∂ρ)≤DR := by
    have hyQ : OpenAdjacent a.1 y.val.1 := (Finset.mem_filter.mp hy).2
    have hyP : R (e a).1 (e y.val).1 := (hAdj y.val).mpr hyQ
    let i : I := ⟨y.val,hyQ⟩
    have hEq (p : Ω) : B p (e y.val)-C p y.val =
        boxIntervalGaussianRowDifference R e a hAdj hNoCut z i p.1 p.2 := by
      have hyP' : P (e a,e y.val) := hyP
      have hyQ' : Q (a,y.val) := hyQ
      unfold B C gaussianPinnedBoxRowValue
      rw [dite_eq_left hyP',dite_eq_left hyQ']
      rfl
    simp_rw [hEq]
    exact lintegral_boxIntervalGaussianRowDifference_le R μ hW e a hAdj hNoCut z hz i hq hq' D hRight
  have hG (y : DeletedSite a) (hy : y∈S) :
      (∫⁻ p, scalarSquarePower q (boxMinorGreenEntry z (e a)
        (restrictionOmitEmbedding e a y) (restrictionOmitEmbedding e a x) (Prod.fst p)) ∂ρ)≤M := by
    let F (A : BandMatrix W ℓ) := scalarSquarePower q (boxMinorGreenEntry z (e a)
      (restrictionOmitEmbedding e a y) (restrictionOmitEmbedding e a x) A)
    have hF : Measurable F := (measurable_scalarSquarePower q).comp (measurable_boxMinorGreenEntry z _ _ _)
    exact ((measurePreserving_fst (μ := μ) (ν := ν)).lintegral_comp hF).trans_le (hFull y hy)
  have hE (y : DeletedSite a) (hy : y∈S) :
      (∫⁻ p, scalarSquarePower q (boxIntervalMinorGreenDifference e z a y x (Prod.fst p)) ∂ρ)≤E := by
    let F (A : BandMatrix W ℓ) := scalarSquarePower q (boxIntervalMinorGreenDifference e z a y x A)
    have hF : Measurable F := (measurable_scalarSquarePower q).comp (measurable_boxIntervalMinorGreenDifference e z a y x)
    exact ((measurePreserving_fst (μ := μ) (ν := ν)).lintegral_comp hF).trans_le (hDiff y hy)
  have hRowSub (y : DeletedSite a) :
      (∫⁻ p, scalarSquarePower q (C p y.val) ∂ρ)≤K :=
    lintegral_gaussianPinnedBoxRowValue_prod_le μ hW Q (fun A ↦ A.submatrix e e) z hz
      a y.val (Or.inl rfl) f hCard hq hq'
  let A (p : Ω) : BandMatrix W ℓ := p.1
  have hA : Measurable A := measurable_fst
  have h := lintegral_pinnedLeftFromRow_intervalDifference_le (Ω := Ω) ρ e A hA
    z a x B C hB hC S hSupp hq (by linarith) DR M K E hRow hG (fun y _ ↦ hRowSub y) hE
  refine h.trans ?_
  have hS : S.card≤3*W := card_activeMinorSites_le OpenAdjacent a (card_open_minorBlockNeighbors_le_two a.1)
  exact mul_le_mul_left (by exact_mod_cast hS) _

end NHBandPoisson
