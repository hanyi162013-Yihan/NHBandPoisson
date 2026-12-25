module

public import PeriodicBands.ComplexOrderedEntryLabels

/-! # Replace every original independent matrix entry using C.32

All hybrid arrays retain their exact original product laws. First-two-moment
cancellation is performed in each scalar section before its outside integral.
No probability, differentiability, or integrability contract is left open.
-/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem expected_complex_regularized_entry_replacement
    (L R : ι × ι → CenteredUnitLaw)
    (hSecond : ∀ p, complexEntrySecondMoment (L p) = complexEntrySecondMoment (R p)) (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (D : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    |(∫ x, regularizedLogDet (complexVarianceProfileMatrix S D x) η ∂complexFlatEntryMeasure R) -
      (∫ x, regularizedLogDet (complexVarianceProfileMatrix S D x) η ∂complexFlatEntryMeasure L)| ≤
        ∑ i, ∑ j, (2 * S i j / (Fintype.card ι * η ^ 2)) *
          (complexLindebergMoment (L (i, j)) (Real.sqrt (S i j) / η) +
            complexLindebergMoment (R (i, j)) (Real.sqrt (S i j) / η)) := by
  let e : Fin (Fintype.card (ι × ι)) ≃ ι × ι := (Fintype.equivFin _).symm
  let LF := fun i => L (e i)
  let RF := fun i => R (e i)
  let C := fun i => (LF i).law.prod (RF i).law
  let μ := Measure.pi (fun i => (C i))
  let G := fun x => regularizedLogDet (complexVarianceProfileMatrix S D (orderedComplexLabels e x)) η
  let B := fun p : ι × ι => (2 * S p.1 p.2 / (Fintype.card ι * η ^ 2)) *
    (complexLindebergMoment (L p) (Real.sqrt (S p.1 p.2) / η) + complexLindebergMoment (R p) (Real.sqrt (S p.1 p.2) / η))
  have hObs : Measurable (fun x => regularizedLogDet (complexVarianceProfileMatrix S D x) η) :=
    (contDiff_regularizedLogDet (ι := ι) 0 hη).continuous.measurable.comp (complexVarianceProfileMatrix_measurable S D)
  have hG : Measurable G := hObs.comp (orderedComplexLabels_measurePreserving L e).measurable
  have hPrefix (k : ℕ) : Integrable (fun x => G (coupledPrefix (fun _ => Prod.fst) (fun _ => Prod.snd) k x)) μ :=
    complex_hybrid_regularized_log_integrable LF RF e S D hη k
  have hStep : ∀ (i : Fin (Fintype.card (ι × ι))) (x : Fin (Fintype.card (ι × ι)) → ℂ),
      Integrable (fun y : ℂ × ℂ => G (Function.update x i y.2)) (C i) ∧
      Integrable (fun y : ℂ × ℂ => G (Function.update x i y.1)) (C i) ∧
      |(∫ y : ℂ × ℂ, G (Function.update x i y.2) ∂(C i)) -
        (∫ y : ℂ × ℂ, G (Function.update x i y.1) ∂(C i))| ≤ orderedCoordinateBound e B i.val := by
    intro i x
    let p := e i
    let s := S p.1 p.2
    let A := complexVarianceProfileMatrix S D (Function.update (orderedComplexLabels e x) p 0)
    have hs : 0 ≤ s := hS _ _
    have hValue (u : ℂ) : G (Function.update x i u) = complexRegularizedEntryValue A η p.1 p.2 ((Real.sqrt s : ℂ) * u) :=
      ordered_complex_profile_update_eq_value e S D η x i u
    have hLine : Measurable (fun y => complexRegularizedEntryValue A η p.1 p.2 ((Real.sqrt s : ℂ) * y)) :=
      (complexRegularizedEntryValue_scaled_continuous A hη p.1 p.2 s).measurable
    have hRi : Integrable (fun y : ℂ × ℂ => complexRegularizedEntryValue A η p.1 p.2 ((Real.sqrt s : ℂ) * y.2)) (C i) :=
      (measurePreserving_snd (μ := (LF i).law) (ν := (RF i).law)).integrable_comp_of_integrable (complex_entry_line_integrable (RF i) A hη hs p.1 p.2)
    have hLi : Integrable (fun y : ℂ × ℂ => complexRegularizedEntryValue A η p.1 p.2 ((Real.sqrt s : ℂ) * y.1)) (C i) :=
      (measurePreserving_fst (μ := (LF i).law) (ν := (RF i).law)).integrable_comp_of_integrable (complex_entry_line_integrable (LF i) A hη hs p.1 p.2)
    simp only [hValue, orderedCoordinateBound_atFin]
    refine ⟨hRi, hLi, ?_⟩
    have hRight : (∫ y : ℂ × ℂ, complexRegularizedEntryValue A η p.1 p.2 ((Real.sqrt s : ℂ) * y.2) ∂(C i)) =
        ∫ y, complexRegularizedEntryValue A η p.1 p.2 ((Real.sqrt s : ℂ) * y) ∂(RF i).law :=
      integral_comp_measurePreserving (measurePreserving_snd (μ := (LF i).law) (ν := (RF i).law)) hLine.aestronglyMeasurable
    have hLeft : (∫ y : ℂ × ℂ, complexRegularizedEntryValue A η p.1 p.2 ((Real.sqrt s : ℂ) * y.1) ∂(C i)) =
        ∫ y, complexRegularizedEntryValue A η p.1 p.2 ((Real.sqrt s : ℂ) * y) ∂(LF i).law :=
      integral_comp_measurePreserving (measurePreserving_fst (μ := (LF i).law) (ν := (RF i).law)) hLine.aestronglyMeasurable
    rw [hRight, hLeft]
    simpa only [B, LF, RF, p, s, add_comm] using complex_single_entry_regularized_comparison (RF i) (LF i) (hSecond p).symm A hη hs p.1 p.2
  have hMain := finite_product_expectation_replacement (fun i => (C i))
    (fun _ => Prod.fst) (fun _ => Prod.snd) (fun _ => measurable_fst) (fun _ => measurable_snd)
    hG hPrefix (orderedCoordinateBound e B) hStep
  have hFst := measurePreserving_pi (fun i => (C i)) (fun i => (LF i).law) (fun i => (measurePreserving_fst (μ := (LF i).law) (ν := (RF i).law)))
  have hSnd := measurePreserving_pi (fun i => (C i)) (fun i => (RF i).law) (fun i => (measurePreserving_snd (μ := (LF i).law) (ν := (RF i).law)))
  have hLMP := (orderedComplexLabels_measurePreserving L e).comp hFst
  have hRMP := (orderedComplexLabels_measurePreserving R e).comp hSnd
  have hLeft : (∫ x, G (fun i => (x i).1) ∂μ) =
      ∫ x, regularizedLogDet (complexVarianceProfileMatrix S D x) η ∂complexFlatEntryMeasure L :=
    integral_comp_measurePreserving hLMP hObs.aestronglyMeasurable
  have hRight : (∫ x, G (fun i => (x i).2) ∂μ) =
      ∫ x, regularizedLogDet (complexVarianceProfileMatrix S D x) η ∂complexFlatEntryMeasure R :=
    integral_comp_measurePreserving hRMP hObs.aestronglyMeasurable
  change |(∫ x, G (fun i => (x i).2) ∂μ) - (∫ x, G (fun i => (x i).1) ∂μ)| ≤ _ at hMain
  rw [hRight, hLeft, orderedCoordinateBound_sum] at hMain
  simpa only [B, Fintype.sum_prod_type] using hMain

end PeriodicBands
