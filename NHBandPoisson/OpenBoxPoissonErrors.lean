module

public import NHBandPoisson.IndependentBoxLaplace
public import NHBandPoisson.UnfoldedLeafDiskMass

/-! Relate the elementary independent-box error terms to the count and
multiple-hit count for ordinary Gaussian paths. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

noncomputable def multipleHitCount (n : ℝ) : ℝ := if 2≤n then n else 0

theorem multipleHitCount_monotone : Monotone multipleHitCount := by
  intro a b h
  unfold multipleHitCount
  by_cases ha : 2≤a
  · rw [if_pos ha,if_pos (ha.trans h)]
    exact h
  · rw [if_neg ha]
    split_ifs with hb
    · exact (by norm_num : (0:ℝ)≤2).trans hb
    · exact le_rfl

theorem measurable_multipleHitCount : Measurable multipleHitCount :=
  measurable_id.ite (measurableSet_Ici (a := (2:ℝ))) measurable_const

noncomputable def expectedOpenDiskMultipleHit (W ℓ : ℕ) (z : ℂ) (r : ℝ) : ℝ :=
  ∫ A : BandMatrix W ℓ, multipleHitCount (eigenvalueCountIn A (ball z r):ℝ) ∂openMatrixLaw W ℓ

variable {I : Type*} [Fintype I] {X J : I → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, Fintype (J i)]

theorem expectedBoxLoss_nonneg (μ : (i : I) → Measure (X i))
    (a : (i : I) → X i → J i → ℝ) (i : I) (h₀ : ∀ x j, 0≤a i x j) :
    0≤expectedBoxLoss μ a i :=
  integral_nonneg (fun x ↦ poissonCellLoss_nonneg (h₀ x))

theorem expectedBoxLoss_le_linearized (μ : (i : I) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (a : (i : I) → X i → J i → ℝ)
    (i : I) (ha : Measurable (a i)) (h₀ : ∀ x j, 0≤a i x j) :
    expectedBoxLoss μ a i≤expectedBoxLinearized μ a i := by
  have hp : Integrable (fun x ↦ poissonCellLoss (a i x)) (μ i) :=
    Integrable.of_bound ((measurable_poissonCellLoss _).comp ha).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (poissonCellLoss_nonneg (h₀ x))]
        exact poissonCellLoss_le_one _)
  have hm : Integrable (fun x ↦ poissonCellLinearized (a i x)) (μ i) :=
    Integrable.of_bound ((measurable_poissonCellLinearized _).comp ha).aestronglyMeasurable (Fintype.card (J i))
      (Filter.Eventually.of_forall fun x ↦ by
        have h₁ := (poissonCellLoss_nonneg (h₀ x)).trans (poissonCellLoss_le_linearized (h₀ x))
        rw [Real.norm_of_nonneg h₁]
        exact (poissonCellLinearized_le_hitCount _).trans (poissonCellHitCount_le_card _))
  exact integral_mono hp hm (fun x ↦ poissonCellLoss_le_linearized (h₀ x))

private theorem poissonCellHitCount_le_configurationDiskCount {J : Type*} [Fintype J]
    (w : J → ℂ) (f : ℂ → ℝ) (R : ℝ) (hSupp : ∀ z, f z≠0 → ‖z‖<R) :
    poissonCellHitCount (fun j ↦ f (w j))≤configurationDiskCount w 0 R := by
  unfold poissonCellHitCount configurationDiskCount
  apply Finset.sum_le_sum
  intro j _
  by_cases h : f (w j)=0
  · rw [if_pos h]
    by_cases hm : w j∈ball (0:ℂ) R <;> simp [hm]
  · rw [if_neg h]
    have hj : w j∈ball (0:ℂ) R := by simpa only [mem_ball,dist_zero_right] using hSupp _ h
    rw [indicator_of_mem hj]

namespace OpenPathPartition

variable {W ℓ : ℕ}

/-- Each path loss is bounded by its expected disk count and the
independent-array multiple-hit term is bounded by the disk multiple hit. -/
theorem expectedBoxLoss_and_multipleHit_le_disk (P : OpenPathPartition ℓ) (l : P.Leaf)
    {s : ℝ} (hs : 0<s) (z : ℂ) (R : ℝ) {f : ℂ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ w, 0≤f w) (hSupp : ∀ w, f w≠0 → ‖w‖<R) :
    let μ (i : P.Leaf) := openMatrixLaw W (P.leafLength i)
    let a (i : P.Leaf) (A : BandMatrix W (P.leafLength i)) := fun j ↦ f ((s:ℂ)*(orderedEigenvalues A j-z))
    expectedBoxLoss μ a l ≤
      (∫ A : BandMatrix W (P.leafLength l),
        configurationDiskCount (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) 0 R ∂μ l) ∧
      expectedBoxMultipleHit μ a l≤expectedOpenDiskMultipleHit W (P.leafLength l) z (R/s) := by
  intro μ a
  let F (A : BandMatrix W (P.leafLength l)) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  let D (A : BandMatrix W (P.leafLength l)) := configurationDiskCount (F A) 0 R
  have hF : Measurable F := measurable_unfoldedRingEigenvalues s z
  have hA : Measurable (a l) := by
    apply measurable_pi_iff.mpr
    intro j
    exact hf.comp ((measurable_pi_apply j).comp hF)
  have hD : Measurable D := measurable_configurationDiskCount F hF 0 R
  have hDi : Integrable D (μ l) := integrable_configurationDiskCount (μ l) hF 0 R
  have hCount (A : BandMatrix W (P.leafLength l)) : poissonCellHitCount (a l A)≤D A :=
    poissonCellHitCount_le_configurationDiskCount (F A) f R hSupp
  have hPi : Integrable (fun A ↦ poissonCellLoss (a l A)) (μ l) :=
    Integrable.of_bound ((measurable_poissonCellLoss _).comp hA).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun A ↦ by
        rw [Real.norm_of_nonneg (poissonCellLoss_nonneg (fun _ ↦ hf₀ _))]
        exact poissonCellLoss_le_one _)
  have hEi : Integrable (fun A ↦ poissonCellMultipleHit (a l A)) (μ l) :=
    Integrable.of_bound ((measurable_poissonCellMultipleHit _).comp hA).aestronglyMeasurable
      (Fintype.card (Fin (Fintype.card (Site W (P.leafLength l)))))
      (Filter.Eventually.of_forall fun A ↦ by
        unfold poissonCellMultipleHit
        split_ifs with hhit
        · rw [Real.norm_of_nonneg (poissonCellHitCount_nonneg _)]
          exact poissonCellHitCount_le_card _
        · simpa only [norm_zero] using (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin (Fintype.card (Site W (P.leafLength l)))))))
  have hDE : Integrable (fun A ↦ multipleHitCount (D A)) (μ l) :=
    Integrable.of_bound (measurable_multipleHitCount.comp hD).aestronglyMeasurable
      (Fintype.card (Fin (Fintype.card (Site W (P.leafLength l)))))
      (Filter.Eventually.of_forall fun A ↦ by
        unfold multipleHitCount
        split_ifs with hhit
        · rw [Real.norm_of_nonneg (configurationDiskCount_nonneg _ _ _)]
          exact configurationDiskCount_le_card _ _ _
        · simpa only [norm_zero] using (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin (Fintype.card (Site W (P.leafLength l)))))))
  constructor
  · exact integral_mono hPi hDi (fun A ↦ (poissonCellLoss_le_linearized (fun _ ↦ hf₀ _)).trans
      ((poissonCellLinearized_le_hitCount _).trans (hCount A)))
  · have hBound : expectedBoxMultipleHit μ a l≤∫ A, multipleHitCount (D A) ∂μ l :=
      integral_mono hEi hDE (fun A ↦ multipleHitCount_monotone (hCount A))
    have hD' (A : BandMatrix W (P.leafLength l)) :
        D A = (eigenvalueCountIn A (ball z (R/s)):ℝ) := by
      unfold D F
      simpa only [zero_div, add_zero] using configurationDiskCount_unfolded_eq_eigenvalueCountIn A hs z 0 R
    simpa only [hD',expectedOpenDiskMultipleHit] using hBound

end OpenPathPartition

end NHBandPoisson
