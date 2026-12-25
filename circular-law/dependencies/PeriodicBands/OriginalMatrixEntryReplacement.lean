module

public import PeriodicBands.OriginalHybridEntryLaw

/-! # Replace every original independent matrix entry using C.32

All hybrid arrays retain their exact original product laws. First-two-moment
cancellation is performed in each scalar section before its outside integral.
No probability, differentiability, or integrability contract is left open.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem expected_original_regularized_entry_replacement
    (L R : ι × ι → RealEntryLaw) (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (D : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    |(∫ x, regularizedLogDet (varianceProfileMatrix S D x) η ∂originalFlatEntryMeasure R) -
      (∫ x, regularizedLogDet (varianceProfileMatrix S D x) η ∂originalFlatEntryMeasure L)| ≤
        ∑ i, ∑ j, (2 * S i j / (Fintype.card ι * η ^ 2)) *
          (lindebergMoment (L (i, j)) (Real.sqrt (S i j) / η) +
            lindebergMoment (R (i, j)) (Real.sqrt (S i j) / η)) := by
  let e : Fin (Fintype.card (ι × ι)) ≃ ι × ι := (Fintype.equivFin _).symm
  let LF := fun i => L (e i)
  let RF := fun i => R (e i)
  let C := fun i => independentRealEntryCoupling (LF i) (RF i)
  let μ := Measure.pi (fun i => (C i).joint)
  let G := fun x => regularizedLogDet (varianceProfileMatrix S D (orderedOriginalLabels e x)) η
  let B := fun p : ι × ι => (2 * S p.1 p.2 / (Fintype.card ι * η ^ 2)) *
    (lindebergMoment (L p) (Real.sqrt (S p.1 p.2) / η) + lindebergMoment (R p) (Real.sqrt (S p.1 p.2) / η))
  have hObs : Measurable (fun x => regularizedLogDet (varianceProfileMatrix S D x) η) :=
    (contDiff_regularizedLogDet (ι := ι) 0 hη).continuous.measurable.comp (varianceProfileMatrix_measurable S D)
  have hG : Measurable G := hObs.comp (orderedOriginalLabels_measurePreserving L e).measurable
  have hPrefix (k : ℕ) : Integrable (fun x => G (coupledPrefix (fun _ => Prod.fst) (fun _ => Prod.snd) k x)) μ :=
    original_hybrid_regularized_log_integrable LF RF C e S D hη k
  have hStep : ∀ (i : Fin (Fintype.card (ι × ι))) (x : Fin (Fintype.card (ι × ι)) → ℝ),
      Integrable (fun y : ℝ × ℝ => G (Function.update x i y.2)) (C i).joint ∧
      Integrable (fun y : ℝ × ℝ => G (Function.update x i y.1)) (C i).joint ∧
      |(∫ y : ℝ × ℝ, G (Function.update x i y.2) ∂(C i).joint) -
        (∫ y : ℝ × ℝ, G (Function.update x i y.1) ∂(C i).joint)| ≤ orderedCoordinateBound e B i.val := by
    intro i x
    let p := e i
    let s := S p.1 p.2
    let A := varianceProfileMatrix S D (Function.update (orderedOriginalLabels e x) p 0)
    have hs : 0 ≤ s := hS _ _
    have hValue (u : ℝ) : G (Function.update x i u) = regularizedEntryLine A η p.1 p.2 (Real.sqrt s * u) :=
      ordered_regularized_profile_update_eq_line e S D η x i u
    have hLine : Measurable (fun y => regularizedEntryLine A η p.1 p.2 (Real.sqrt s * y)) :=
      (regularizedEntryLine_contDiff A hη p.1 p.2).continuous.measurable.comp (measurable_const.mul measurable_id)
    have hRi : Integrable (fun y : ℝ × ℝ => regularizedEntryLine A η p.1 p.2 (Real.sqrt s * y.2)) (C i).joint :=
      (C i).snd_measurePreserving.integrable_comp_of_integrable (original_entry_line_integrable (RF i) A hη hs p.1 p.2)
    have hLi : Integrable (fun y : ℝ × ℝ => regularizedEntryLine A η p.1 p.2 (Real.sqrt s * y.1)) (C i).joint :=
      (C i).fst_measurePreserving.integrable_comp_of_integrable (original_entry_line_integrable (LF i) A hη hs p.1 p.2)
    simp only [hValue, orderedCoordinateBound_atFin]
    refine ⟨hRi, hLi, ?_⟩
    have hRight : (∫ y : ℝ × ℝ, regularizedEntryLine A η p.1 p.2 (Real.sqrt s * y.2) ∂(C i).joint) =
        ∫ y, regularizedEntryLine A η p.1 p.2 (Real.sqrt s * y) ∂(RF i).law :=
      integral_comp_measurePreserving (C i).snd_measurePreserving hLine.aestronglyMeasurable
    have hLeft : (∫ y : ℝ × ℝ, regularizedEntryLine A η p.1 p.2 (Real.sqrt s * y.1) ∂(C i).joint) =
        ∫ y, regularizedEntryLine A η p.1 p.2 (Real.sqrt s * y) ∂(LF i).law :=
      integral_comp_measurePreserving (C i).fst_measurePreserving hLine.aestronglyMeasurable
    rw [hRight, hLeft]
    simpa only [B, LF, RF, p, s, add_comm] using original_single_entry_regularized_comparison (RF i) (LF i) A hη hs p.1 p.2
  have hMain := finite_product_expectation_replacement (fun i => (C i).joint)
    (fun _ => Prod.fst) (fun _ => Prod.snd) (fun _ => measurable_fst) (fun _ => measurable_snd)
    hG hPrefix (orderedCoordinateBound e B) hStep
  have hFst := measurePreserving_pi (fun i => (C i).joint) (fun i => (LF i).law) (fun i => (C i).fst_measurePreserving)
  have hSnd := measurePreserving_pi (fun i => (C i).joint) (fun i => (RF i).law) (fun i => (C i).snd_measurePreserving)
  have hLMP := (orderedOriginalLabels_measurePreserving L e).comp hFst
  have hRMP := (orderedOriginalLabels_measurePreserving R e).comp hSnd
  have hLeft : (∫ x, G (fun i => (x i).1) ∂μ) =
      ∫ x, regularizedLogDet (varianceProfileMatrix S D x) η ∂originalFlatEntryMeasure L :=
    integral_comp_measurePreserving hLMP hObs.aestronglyMeasurable
  have hRight : (∫ x, G (fun i => (x i).2) ∂μ) =
      ∫ x, regularizedLogDet (varianceProfileMatrix S D x) η ∂originalFlatEntryMeasure R :=
    integral_comp_measurePreserving hRMP hObs.aestronglyMeasurable
  change |(∫ x, G (fun i => (x i).2) ∂μ) - (∫ x, G (fun i => (x i).1) ∂μ)| ≤ _ at hMain
  rw [hRight, hLeft, orderedCoordinateBound_sum] at hMain
  simpa only [B, Fintype.sum_prod_type] using hMain

end PeriodicBands
