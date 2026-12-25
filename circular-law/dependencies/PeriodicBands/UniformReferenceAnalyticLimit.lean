module

public import PeriodicBands.UniformNormalizedLargeHeight
public import EllipticLaw.Appendix.ReciprocalAnalyticLimit
public import EllipticLaw.Appendix.DysonMatrixUniqueness

/-! # The actual independent-reference height-trace limit for arbitrary profiles

The proved large-height bound determines the analytic limit on an accumulating
axis. Holomorphic uniqueness extends its Dyson equation to the upper half-plane.
The actual nonnegative height structure selects the unique positive branch.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Set Topology
open scoped ComplexConjugate Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem uniform_reference_normal_family_limit (P : IndependentProfileSequence) (z : ℂ) :
    ∃ F : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      DifferentiableOn ℂ F positiveImaginaryDomain ∧
      TendstoLocallyUniformlyOn (uniformSequenceMeanBlock P z) F atTop positiveImaginaryDomain ∧
      (∀ η : ℝ, 4 < η → F ((η : ℂ) * Complex.I) =
        dysonReferenceBlock (ellipticDysonV 0 z η) (ellipticDysonB 0 z η)) := by
  let L := fun ξ : ℂ => dysonReferenceBlock (ellipticDysonV 0 z ξ.im) (ellipticDysonB 0 z ξ.im)
  obtain ⟨F, hFa, hFl, hFA⟩ := holomorphic_normal_family_limit positiveImaginaryDomain_isOpen
    largeImaginaryAxis_subset (uniformSequenceMeanBlock P z)
    (fun n ξ hξ => (uniformSequenceMeanBlock_differentiableAt P z n hξ).differentiableWithinAt)
    (uniformSequenceMeanBlock_equicontinuous P z)
    (fun ξ => 2 / ξ.val.im) (fun n ξ => uniformSequenceMeanBlock_norm_le P z n ξ.property)
    L (by
      intro ξ hξ
      have he : ξ = (ξ.im : ℂ) * Complex.I := by
        apply Complex.ext
        · simpa only [Complex.mul_I_re, Complex.ofReal_im, neg_zero] using hξ.1
        · simp
      have h := uniformSequenceMeanBlock_large_height_tendsto P z hξ.2
      rw [← he] at h
      exact h)
    (fun f g hf hg he => largeImaginaryAxis_analytic_uniqueness f g hf hg he)
  refine ⟨F, hFa, hFl, ?_⟩
  intro η hη
  have hAxis : (η : ℂ) * Complex.I ∈ largeImaginaryAxis := by
    constructor
    · simp
    · simpa using! hη
  simpa only [L, Complex.mul_I_im, Complex.ofReal_re] using! hFA _ hAxis

theorem uniform_reference_analytic_limit_dyson (P : IndependentProfileSequence) (z : ℂ) :
    ∃ F : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      DifferentiableOn ℂ F positiveImaginaryDomain ∧
      TendstoLocallyUniformlyOn (uniformSequenceMeanBlock P z) F atTop positiveImaginaryDomain ∧
      (∀ ξ ∈ positiveImaginaryDomain,
        F ξ * (spectralShiftBlock z - ξ • 1 - ellipticCovarianceMap 0 (F ξ)) = 1) := by
  obtain ⟨F, hFa, hFl, hLarge⟩ := uniform_reference_normal_family_limit P z
  have hDef (η : ℝ) (hη : 4 < η) : matrixDysonDefect 0 z F ((η : ℂ) * Complex.I) = 0 := by
    have hη0 : 0 < η := by linarith
    let sol := ellipticDysonSolution (by norm_num : (0 : ℝ) ≤ 0) (by norm_num) hη0 z
    unfold matrixDysonDefect
    rw [hLarge η hη]
    exact sub_eq_zero.mpr sol.matrix_left_inverse
  have hZero := largeImaginaryAxis_analytic_uniqueness (matrixDysonDefect 0 z F) (fun _ => 0)
    (matrixDysonDefect_differentiableOn 0 z F hFa) (differentiableOn_const 0) (by
      intro ξ hξ
      have he : ξ = (ξ.im : ℂ) * Complex.I := by
        apply Complex.ext
        · simpa only [Complex.mul_I_re, Complex.ofReal_im, neg_zero] using hξ.1
        · simp
      rw [he]
      exact hDef ξ.im hξ.2)
  refine ⟨F, hFa, hFl, ?_⟩
  intro ξ hξ
  exact sub_eq_zero.mp (hZero hξ)

theorem uniform_reference_height_trace_tendsto (P : IndependentProfileSequence) (z : ℂ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => expectedRegularizedHeightTrace
      (originalFlatEntryMeasure (ι := Fin (P.size n)) (fun _ => uniformRealEntryLaw))
      (varianceProfileMatrix (P.S n) (Matrix.scalar (Fin (P.size n)) z)) η) atTop
      (nhds (ellipticDysonV 0 z η)) := by
  obtain ⟨F, hFa, hFl, hDyson⟩ := uniform_reference_analytic_limit_dyson P z
  let ξ : ℂ := (η : ℂ) * Complex.I
  have hξ : ξ ∈ positiveImaginaryDomain := by
    simpa only [ξ, positiveImaginaryDomain, mem_setOf_eq, Complex.mul_I_im, Complex.ofReal_re] using hη
  have hPoint : Tendsto (fun n => uniformSequenceMeanBlock P z n ξ) atTop (nhds (F ξ)) := hFl.tendsto_at hξ
  have hSet : F ξ ∈ nonnegativeHeightBlockSet :=
    nonnegativeHeightBlockSet_isClosed.mem_of_tendsto hPoint (Eventually.of_forall (fun n => by
      haveI := P.nonempty n
      exact normalizedOriginalMeanBlock_mem_heightSet _ _ _ hη))
  have hRef := matrix_eq_referenceBlock_of_heightSet (F ξ) hSet
  have hRoot := hDyson ξ hξ
  have hRootRef : dysonReferenceBlock (F ξ 0 0).im (-F ξ 0 1) *
      (spectralShiftBlock z - ((η : ℂ) * Complex.I) • 1 -
        ellipticCovarianceMap 0 (dysonReferenceBlock (F ξ 0 0).im (-F ξ 0 1))) = 1 := by
    rw [← hRef]
    exact hRoot
  have hValues := dyson_matrix_root_values (by norm_num : (0 : ℝ) ≤ 0) (by norm_num) hη hSet.2.2.2 hRootRef
  have hLim := (Complex.continuous_im.comp (matrixEntryCLM 0 0).continuous).tendsto (F ξ) |>.comp hPoint
  have he (n : ℕ) : (uniformSequenceMeanBlock P z n ξ 0 0).im =
      expectedRegularizedHeightTrace (originalFlatEntryMeasure (fun _ => uniformRealEntryLaw))
        (varianceProfileMatrix (P.S n) (Matrix.scalar (Fin (P.size n)) z)) η := by
    haveI := P.nonempty n
    rw [uniformSequenceMeanBlock, normalizedOriginalMeanBlock_height_diagonal _ _ _ hη 0]
    simp only [Complex.mul_I_im, Complex.ofReal_re]
  change Tendsto (fun n => (uniformSequenceMeanBlock P z n ξ 0 0).im) atTop (nhds ((F ξ 0 0).im)) at hLim
  simp_rw [he] at hLim
  rw [hValues.1] at hLim
  exact hLim

end PeriodicBands
