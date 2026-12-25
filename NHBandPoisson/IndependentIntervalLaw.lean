module

public import NHBandPoisson.PathSplitGeometry
public import Mathlib.Probability.ProductMeasure

/-! Restrictions to disjoint intervals have the joint law of independent
ordinary Gaussian paths. The proof keeps the original coupling. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace NHBandPoisson

theorem measurePreserving_pi_groupedRestriction {I J E : Type*} {K : I → Type*}
    [Fintype I] [Fintype J] [∀ i, Fintype (K i)] [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (e : (Σ i, K i) ↪ J) :
    MeasurePreserving (fun x : J → E ↦ fun i j ↦ x (e ⟨i,j⟩))
      (Measure.pi (fun _ : J ↦ ν)) (Measure.pi (fun i ↦ Measure.pi (fun _ : K i ↦ ν))) := by
  let C := MeasurableEquiv.piCurry (fun (_i : I) (_j : K _i) ↦ E)
  have hC : MeasurePreserving C (Measure.pi (fun _ : Σ i, K i ↦ ν))
      (Measure.pi (fun i ↦ Measure.pi (fun _ : K i ↦ ν))) := by
    refine ⟨C.measurable,?_⟩
    unfold C
    simpa only [Measure.infinitePi_eq_pi] using (Measure.infinitePi_map_piCurry (fun (i : I) (_j : K i) ↦ ν))
  exact hC.comp (measurePreserving_pi_restrict_embedding e ν)

variable {W ℓ : ℕ} {I : Type*} [Fintype I]

def disjointOpenIntervalEntryEmbedding (W : ℕ) (s r : I → ℕ) (h : ∀ i, s i+r i≤ℓ)
    (hDis : Pairwise (fun i j ↦ s i+r i≤s j ∨ s j+r j≤s i)) :
    (Σ i, OpenDirectedEntry W (r i)) ↪ OpenDirectedEntry W ℓ where
  toFun u := openIntervalEntryEmbedding W (s u.1) (h u.1) u.2
  inj' := by
    rintro ⟨i,p⟩ ⟨j,p'⟩ he
    by_cases hi : i=j
    · subst j
      exact congrArg (Sigma.mk i) ((openIntervalEntryEmbedding W (s i) (h i)).injective he)
    · have heq := congrArg (fun p : OpenDirectedEntry W ℓ ↦ p.val.1.1.val) he
      change s i+p.val.1.1.val=s j+p'.val.1.1.val at heq
      have hp := p.val.1.1.isLt
      have hp' := p'.val.1.1.isLt
      rcases hDis hi with ht | ht <;> omega

theorem measurePreserving_openIntervalFamily (W : ℕ) (s r : I → ℕ) (h : ∀ i, s i+r i≤ℓ)
    (hDis : Pairwise (fun i j ↦ s i+r i≤s j ∨ s j+r j≤s i)) :
    let E (i : I) := boxIntervalSiteEmbedding W (s i) (h i)
    MeasurePreserving (fun A : BandMatrix W ℓ ↦ fun i ↦ A.submatrix (E i) (E i))
      (openMatrixLaw W ℓ) (Measure.pi (fun i ↦ openMatrixLaw W (r i))) := by
  let E (i : I) := boxIntervalSiteEmbedding W (s i) (h i)
  let J := disjointOpenIntervalEntryEmbedding W s r h hDis
  let T (A : BandMatrix W ℓ) := fun i ↦ A.submatrix (E i) (E i)
  let F (x : OpenDirectedEntry W ℓ → ℂ) := fun i (j : OpenDirectedEntry W (r i)) ↦ x (J ⟨i,j⟩)
  let G (x : ∀ i, OpenDirectedEntry W (r i) → ℂ) := fun i ↦ assembleOpen (x i)
  have hF : MeasurePreserving F (openSampleLaw W ℓ) (Measure.pi (fun i ↦ openSampleLaw W (r i))) :=
    measurePreserving_pi_groupedRestriction (entryLaw W) J
  have hG : MeasurePreserving G (Measure.pi (fun i ↦ openSampleLaw W (r i)))
      (Measure.pi (fun i ↦ openMatrixLaw W (r i))) :=
    measurePreserving_pi _ _ (fun i ↦ ⟨(continuous_assembleOpen W (r i)).measurable,rfl⟩)
  have hT : Measurable T :=
    measurable_pi_iff.mpr fun i ↦ (continuous_id.matrix_submatrix (E i) (E i)).measurable
  have he : T ∘ assembleOpen = G ∘ F := by
    funext x i j k
    change assembleOpen x (E i j) (E i k)=assembleOpen (F x i) j k
    by_cases hs : OpenAdjacent j.1 k.1
    · have hL : OpenAdjacent (E i j).1 (E i k).1 := (openAdjacent_boxInterval_iff (s i) (h i) _ _).mpr hs
      rw [assembleOpen,assembleOpen,dite_eq_left hL,dite_eq_left hs]
      rfl
    · have hL : ¬OpenAdjacent (E i j).1 (E i k).1 := mt (openAdjacent_boxInterval_iff (s i) (h i) _ _).mp hs
      rw [assembleOpen,assembleOpen,dite_eq_right hL,dite_eq_right hs]
  refine ⟨hT,?_⟩
  change ((openSampleLaw W ℓ).map assembleOpen).map T=_
  rw [Measure.map_map hT (continuous_assembleOpen W ℓ).measurable,he]
  exact (hG.comp hF).map_eq

theorem measurePreserving_ringOpenIntervalFamily (W : ℕ) (s r : I → ℕ) (h : ∀ i, s i+r i≤ℓ)
    (hDis : Pairwise (fun i j ↦ s i+r i≤s j ∨ s j+r j≤s i)) :
    let E (i : I) := boxIntervalSiteEmbedding W (s i) (h i)
    MeasurePreserving (fun A : BandMatrix W ℓ ↦ fun i ↦ (cutPeriodicWrap A).submatrix (E i) (E i))
      (matrixLaw W ℓ) (Measure.pi (fun i ↦ openMatrixLaw W (r i))) :=
  (measurePreserving_openIntervalFamily W s r h hDis).comp
    ⟨(continuous_cutPeriodicWrap W ℓ).measurable,matrixLaw_map_cutPeriodicWrap W ℓ⟩

end NHBandPoisson
