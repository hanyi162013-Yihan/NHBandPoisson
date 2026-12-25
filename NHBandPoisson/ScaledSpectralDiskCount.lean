module

public import NHBandPoisson.CoupledDiskLaplace
public import NHBandPoisson.PathPartitionIntervals

/-! Disk counts in the scaled point process agree exactly with counts in
the corresponding microscopic disks of the original matrix. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped BigOperators

namespace NHBandPoisson

theorem unfoldedPoint_mem_ball_iff {s : ℝ} (hs : 0 < s) (z w u : ℂ) (r : ℝ) :
    (s:ℂ)*(w-z) ∈ ball u r ↔ w ∈ ball (z+u/(s:ℂ)) (r/s) := by
  have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have he : (s:ℂ)*(w-z)-u = (s:ℂ)*(w-(z+u/(s:ℂ))) := by
    field_simp
    ring
  rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, he, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, lt_div_iff₀ hs, mul_comm]

theorem configurationDiskCount_unfolded_eq_eigenvalueCountIn {W ℓ : ℕ}
    (A : BandMatrix W ℓ) {s : ℝ} (hs : 0 < s) (z u : ℂ) (r : ℝ) :
    configurationDiskCount (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) u r =
      (eigenvalueCountIn A (ball (z+u/(s:ℂ)) (r/s)):ℝ) := by
  classical
  rw [configurationDiskCount, eigenvalueCountIn_cast_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [indicator_apply, unfoldedPoint_mem_ball_iff hs]


theorem measurable_unfoldedRingEigenvalues {W ℓ : ℕ} (s : ℝ) (z : ℂ) :
    Measurable (fun A : BandMatrix W ℓ ↦
      fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) := by
  apply measurable_pi_iff.mpr
  intro j
  exact ((measurable_orderedEigenvalues.eval (a := j)).sub_const z).const_mul _

namespace OpenPathPartition

variable {W ℓ : ℕ}

/-- The set of eigenvalue indices in the independent path configurations. -/
abbrev LeafEigenvalue (P : OpenPathPartition ℓ) (W : ℕ) :=
  Σ l : P.Leaf, Fin (Fintype.card (Site W (P.leafLength l)))

noncomputable def unfoldedRingLeafEigenvalues (P : OpenPathPartition ℓ) (s : ℝ)
    (z : ℂ) (A : BandMatrix W ℓ) : P.LeafEigenvalue W → ℂ :=
  fun j ↦ (s:ℂ)*(orderedEigenvalues (P.leafMatrix (cutPeriodicWrap A) j.1) j.2-z)

theorem configurationDiskCount_unfoldedRingLeaves_eq (P : OpenPathPartition ℓ)
    (A : BandMatrix W ℓ) {s : ℝ} (hs : 0 < s) (z u : ℂ) (r : ℝ) :
    configurationDiskCount (P.unfoldedRingLeafEigenvalues s z A) u r =
      (P.eigenvalueCount (ball (z+u/(s:ℂ)) (r/s)) (cutPeriodicWrap A):ℝ) := by
  classical
  rw [configurationDiskCount, Fintype.sum_sigma, P.eigenvalueCount_eq_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro l _
  exact configurationDiskCount_unfolded_eq_eigenvalueCountIn (P.leafMatrix (cutPeriodicWrap A) l) hs z u r


theorem measurable_unfoldedRingLeafEigenvalues (P : OpenPathPartition ℓ) (s : ℝ) (z : ℂ) :
    Measurable (P.unfoldedRingLeafEigenvalues s z : BandMatrix W ℓ → P.LeafEigenvalue W → ℂ) := by
  apply measurable_pi_iff.mpr
  intro j
  have hLeaf : Measurable (fun A : BandMatrix W ℓ ↦ P.leafMatrix (cutPeriodicWrap A) j.1) :=
    (measurable_pi_apply j.1).comp (P.measurePreserving_ringLeafMatrix W).measurable
  have hE : Measurable (fun A : BandMatrix W ℓ ↦
      orderedEigenvalues (P.leafMatrix (cutPeriodicWrap A) j.1) j.2) :=
    (measurable_orderedEigenvalues.eval (a := j.2)).comp hLeaf
  exact (hE.sub_const z).const_mul _

/-- The Laplace functional of the cut configuration is computed on the
product of the independent Gaussian path laws. -/
theorem integral_unfoldedRingLeafLaplace_eq_product (P : OpenPathPartition ℓ)
    (s : ℝ) (z : ℂ) {f : ℂ → ℝ} (hf : Measurable f) :
    (∫ A : BandMatrix W ℓ, Real.exp (-(∑ j, f (P.unfoldedRingLeafEigenvalues s z A j)))
        ∂matrixLaw W ℓ) =
      ∫ x, Real.exp (-(∑ l : P.Leaf, ∑ j, f ((s:ℂ)*(orderedEigenvalues (x l) j-z))))
        ∂Measure.pi (fun l ↦ openMatrixLaw W (P.leafLength l)) := by
  let G (x : ∀ l : P.Leaf, BandMatrix W (P.leafLength l)) :=
    Real.exp (-(∑ l : P.Leaf, ∑ j, f ((s:ℂ)*(orderedEigenvalues (x l) j-z))))
  have hGsum : Measurable (fun x : ∀ l : P.Leaf, BandMatrix W (P.leafLength l) ↦
      ∑ l : P.Leaf, ∑ j, f ((s:ℂ)*(orderedEigenvalues (x l) j-z))) := by
    apply Finset.measurable_fun_sum
    intro l _
    apply Finset.measurable_fun_sum
    intro j _
    exact hf.comp
      ((((measurable_orderedEigenvalues.eval (a := j)).comp (measurable_pi_apply l)).sub_const z).const_mul _)
  have hG : Measurable G := Real.measurable_exp.comp hGsum.neg
  change _ = ∫ x, G x ∂Measure.pi (fun l ↦ openMatrixLaw W (P.leafLength l))
  have hM := P.measurePreserving_ringLeafMatrix W
  rw [← hM.map_eq, integral_map hM.measurable.aemeasurable hG.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun A ↦ by
    simp only [G,unfoldedRingLeafEigenvalues,Fintype.sum_sigma]

end OpenPathPartition

end NHBandPoisson
