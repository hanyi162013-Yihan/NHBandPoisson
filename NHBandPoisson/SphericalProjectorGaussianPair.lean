module

public import NHBandPoisson.CircularGaussianProductComponentLaw
public import NHBandPoisson.EntrySplitEmbedding
public import NHBandPoisson.KernelSphereLaw

/-! A two-coordinate unitary transform makes either off-diagonal
component a difference of two squared complex Gaussian coordinates,
while preserving the total length used in the spherical normalization. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate BigOperators

namespace NHBandPoisson

def projectorPartRotation (imag : Bool) (z : ℂ) : ℂ :=
  if imag then z * (-Complex.I) else z

private theorem measurable_projectorPartRotation (imag : Bool) : Measurable (projectorPartRotation imag) := by
  cases imag
  · exact measurable_id
  · exact (continuous_id.mul continuous_const).measurable

private theorem measurePreserving_projectorPartRotation (imag : Bool) :
    MeasurePreserving (projectorPartRotation imag) (circularGaussian (1 / 2)) (circularGaussian (1 / 2)) := by
  refine ⟨measurable_projectorPartRotation imag, ?_⟩
  cases imag
  · exact Measure.map_id
  · have hI : ‖-Complex.I‖₊ = 1 := by
      apply NNReal.eq
      simp
    change (circularGaussian (1 / 2)).map (fun z ↦ z * (-Complex.I)) = _
    simpa [hI] using circularGaussian_map_mul_const (1 / 2) (-Complex.I)

def projectorPartGaussianPair (imag : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  gaussianSumDifference (p.1, projectorPartRotation imag p.2)

theorem measurePreserving_projectorPartGaussianPair (imag : Bool) :
    MeasurePreserving (projectorPartGaussianPair imag)
      ((circularGaussian (1 / 2)).prod (circularGaussian (1 / 2)))
      ((circularGaussian (1 / 2)).prod (circularGaussian (1 / 2))) :=
  (measurePreserving_gaussianSumDifference _).comp
    ((MeasurePreserving.id _).prod (measurePreserving_projectorPartRotation imag))

theorem complexPart_mul_conj_eq_projectorPartGaussianPair (imag : Bool) (p : ℂ × ℂ) :
    complexPart imag (p.2 * conj p.1) =
      (‖(projectorPartGaussianPair imag p).1‖ ^ 2 - ‖(projectorPartGaussianPair imag p).2‖ ^ 2) / 2 := by
  rw [projectorPartGaussianPair, ← re_mul_conj_eq_sumDifference]
  cases imag
  · rfl
  · change (p.2 * conj p.1).im = ((p.2 * -Complex.I) * conj p.1).re
    rw [mul_right_comm p.2]
    simp [Complex.mul_re]

theorem normSq_projectorPartGaussianPair (imag : Bool) (p : ℂ × ℂ) :
    ‖(projectorPartGaussianPair imag p).1‖ ^ 2 + ‖(projectorPartGaussianPair imag p).2‖ ^ 2 =
      ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [projectorPartGaussianPair, normSq_gaussianSumDifference]
  cases imag <;> simp [projectorPartRotation]

variable {I : Type*} [Fintype I]

theorem directionLengthSq_sum_of_pair_and_exterior (e : Fin 2 ↪ I) (x : I → ℂ) :
    letI := entryEmbeddingExteriorFintype e
    directionLengthSq x = ‖x (e 0)‖ ^ 2 + ‖x (e 1)‖ ^ 2 +
      ∑ i : EntryEmbeddingExterior e, ‖x i.val‖ ^ 2 := by
  classical
  let t := Equiv.ofInjective e e.injective
  let : DecidablePred (fun i : I ↦ i ∈ Set.range e) := Classical.decPred _
  let : Fintype (Set.range e) := Subtype.fintype (fun i : I ↦ i ∈ Set.range e)
  let : Fintype (EntryEmbeddingExterior e) := entryEmbeddingExteriorFintype e
  have h := Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ Set.range e) (fun i ↦ ‖x i‖ ^ 2)
  have hS : (∑ i : Set.range e, ‖x i.val‖ ^ 2) = ‖x (e 0)‖ ^ 2 + ‖x (e 1)‖ ^ 2 := by
    rw [← Fintype.sum_equiv t (fun j ↦ ‖x (e j)‖ ^ 2) (fun i ↦ ‖x i.val‖ ^ 2) (fun _ ↦ rfl),
      Fin.sum_univ_two]
  rw [hS] at h
  have hU :
      @Finset.univ {i : I // i ∉ Set.range e} (Subtype.fintype (fun i : I ↦ i ∉ Set.range e)) =
      @Finset.univ (EntryEmbeddingExterior e) (entryEmbeddingExteriorFintype e) := by
    ext i
    simp
  rw [hU] at h
  exact h.symm

theorem card_entryEmbeddingExterior_finTwo (e : Fin 2 ↪ I) :
    letI := entryEmbeddingExteriorFintype e
    Fintype.card (EntryEmbeddingExterior e) + 2 = Fintype.card I := by
  classical
  let : DecidablePred (fun i : I ↦ i ∈ Set.range e) := Classical.decPred _
  let : Fintype (Set.range e) := Subtype.fintype (fun i : I ↦ i ∈ Set.range e)
  let : Fintype (EntryEmbeddingExterior e) := entryEmbeddingExteriorFintype e
  have hR : Fintype.card (Set.range e) = 2 := by
    rw [← Fintype.card_congr (Equiv.ofInjective e e.injective), Fintype.card_fin]
  have h : Fintype.card ((Set.range e) ⊕ EntryEmbeddingExterior e) = Fintype.card I :=
    Fintype.card_congr (Equiv.sumCompl (fun i : I ↦ i ∈ Set.range e))
  rw [Fintype.card_sum, hR] at h
  omega

set_option maxHeartbeats 6800000 in
theorem measurePreserving_projectorPartGaussianPair_norms (e : Fin 2 ↪ I) (imag : Bool) :
    letI := entryEmbeddingExteriorFintype e
    MeasurePreserving
      (fun z : I → ℂ ↦
        let p := projectorPartGaussianPair imag (z (e 0), z (e 1))
        ((‖p.1‖ ^ 2, ‖p.2‖ ^ 2), fun i : EntryEmbeddingExterior e ↦ ‖z i.val‖ ^ 2))
      (Measure.pi (fun _ : I ↦ circularGaussian (1 / 2)))
      (((expMeasure 1).prod (expMeasure 1)).prod (Measure.pi (fun _ : EntryEmbeddingExterior e ↦ expMeasure 1))) := by
  let : Fintype (EntryEmbeddingExterior e) := entryEmbeddingExteriorFintype e
  let μ := circularGaussian (1 / 2)
  let F (z : ℂ) := ‖z‖ ^ 2
  have hF : MeasurePreserving F μ (expMeasure 1) := by
    refine ⟨(continuous_norm.pow 2).measurable, ?_⟩
    simpa [μ, F] using circularGaussian_map_norm_sq (σ := 1 / 2) (by norm_num)
  have hE := measurePreserving_entrySplitEmbedding e μ
  have hC := measurePreserving_finTwoArrow μ
  have hV : MeasurePreserving (fun z : EntryEmbeddingExterior e → ℂ ↦ fun i ↦ F (z i))
      (Measure.pi (fun _ : EntryEmbeddingExterior e ↦ μ))
      (Measure.pi (fun _ : EntryEmbeddingExterior e ↦ expMeasure 1)) :=
    measurePreserving_pi _ _ fun _ ↦ hF
  have hP := (hF.prod hF).comp ((measurePreserving_projectorPartGaussianPair imag).comp hC)
  let G (z : I → ℂ) :=
    let p := projectorPartGaussianPair imag (z (e 0), z (e 1))
    ((F p.1, F p.2), fun i : EntryEmbeddingExterior e ↦ F (z i.val))
  have hPres := (hP.prod hV).comp hE
  have hEq :
      (Prod.map (Prod.map F F ∘ projectorPartGaussianPair imag ∘ MeasurableEquiv.finTwoArrow)
        (fun (z : EntryEmbeddingExterior e → ℂ) i ↦ F (z i))) ∘ entrySplitEmbedding e
        = G := by
    funext z
    simp [G, Function.comp_def, MeasurableEquiv.finTwoArrow, Prod.map]
  rw [hEq] at hPres
  exact hPres

end NHBandPoisson
