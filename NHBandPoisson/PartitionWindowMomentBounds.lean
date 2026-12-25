module

public import NHBandPoisson.PartitionWindowMomentPoissonError
public import NHBandPoisson.PoissonPathErrors
public import NHBandPoisson.UniformRadialTail

/-! Relate the independent-window count moments to the same disk
estimates and exact coupled path matrices used in Theorem 1.4. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped BigOperators

namespace NHBandPoisson

theorem integrable_multipleHitCount_scaledBandWindowCount {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] (s : ℝ) (z : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) :
    Integrable (fun A ↦ multipleHitCount (scaledBandWindowCount s z B A:ℝ)) μ := by
  let F (A : BandMatrix W L) := (scaledBandWindowCount s z B A:ℝ)
  let G := multipleHitCount ∘ F
  have hF : Measurable F := Measurable.of_discrete.comp (measurable_scaledBandWindowCount s z hB)
  have hG : Measurable G := measurable_multipleHitCount.comp hF
  apply (integrable_scaledBandWindowCount_real μ s z hB).mono' hG.aestronglyMeasurable
  apply ae_of_all
  intro A
  change ‖multipleHitCount (F A)‖≤F A
  have h₀ : 0≤F A := Nat.cast_nonneg _
  unfold multipleHitCount
  split_ifs
  · exact (Real.norm_of_nonneg h₀).le
  · simpa only [norm_zero] using h₀

theorem integral_scaledBandWindowCount_le_expectedOpenUnfoldedDiskCount {W L : ℕ}
    (s : ℝ) (z : ℂ) {R : ℝ} {B : Set ℂ} (hB : MeasurableSet B) (hSub : B⊆ball (0:ℂ) R) :
    (∫ A : BandMatrix W L,(scaledBandWindowCount s z B A:ℝ) ∂openMatrixLaw W L)≤
      expectedOpenUnfoldedDiskCount W L s z R := by
  let μ := openMatrixLaw W L
  let F (A : BandMatrix W L) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  have hF : Measurable F := measurable_unfoldedRingEigenvalues s z
  unfold expectedOpenUnfoldedDiskCount
  apply integral_mono (integrable_scaledBandWindowCount_real μ s z hB)
    (integrable_configurationDiskCount μ hF 0 R)
  intro A
  have he : (scaledBandWindowCount s z (ball 0 R) A:ℝ)=configurationDiskCount (F A) 0 R :=
    scaledBandWindowCount_cast_eq_sum s z _ A
  change (scaledBandWindowCount s z B A:ℝ)≤configurationDiskCount (F A) 0 R
  rw [← he]
  exact_mod_cast scaledBandWindowCount_mono s z A hSub

theorem integral_scaledBandWindowMultipleHit_le_expectedOpenDiskMultipleHit {W L : ℕ}
    {s : ℝ} (hs : 0<s) (z : ℂ) {R : ℝ} {B : Set ℂ} (hB : MeasurableSet B)
    (hSub : B⊆ball (0:ℂ) R) :
    (∫ A : BandMatrix W L,multipleHitCount (scaledBandWindowCount s z B A:ℝ) ∂openMatrixLaw W L)≤
      expectedOpenDiskMultipleHit W L z (R/s) := by
  let μ := openMatrixLaw W L
  let F (A : BandMatrix W L) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  have h₁ := integral_mono (integrable_multipleHitCount_scaledBandWindowCount μ s z hB)
    (integrable_multipleHitCount_scaledBandWindowCount μ s z (B:=ball 0 R) measurableSet_ball)
    (fun A ↦ multipleHitCount_monotone (by exact_mod_cast scaledBandWindowCount_mono s z A hSub))
  refine h₁.trans_eq ?_
  unfold expectedOpenDiskMultipleHit
  apply integral_congr_ae
  apply ae_of_all
  intro A
  have he : (scaledBandWindowCount s z (ball 0 R) A:ℝ)=configurationDiskCount (F A) 0 R :=
    scaledBandWindowCount_cast_eq_sum s z _ A
  change multipleHitCount (scaledBandWindowCount s z (ball 0 R) A:ℝ)=
    multipleHitCount (eigenvalueCountIn A (ball z (R/s)):ℝ)
  rw [he,configurationDiskCount_unfolded_eq_eigenvalueCountIn A hs z 0 R,zero_div,add_zero]

namespace OpenPathPartition

variable {W L : ℕ} {I : Type*} [Fintype I]

theorem measurable_unfoldedRingLeafWindowCountVector (P : OpenPathPartition L) (W : ℕ)
    (s : ℝ) (z : ℂ) {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) :
    Measurable (P.unfoldedRingLeafWindowCountVector (W:=W) s z B) := by
  apply measurable_pi_iff.mpr
  intro i
  apply Finset.measurable_fun_sum
  intro l _
  have hT : Measurable (fun A : BandMatrix W L ↦ P.leafMatrix (cutPeriodicWrap A) l) :=
    (measurable_pi_apply l).comp (P.measurePreserving_ringLeafMatrix W).measurable
  exact (measurable_scaledBandWindowCount s z (hB i)).comp hT

theorem integrable_unfoldedRingLeafWindowCountVector_real (P : OpenPathPartition L) (W : ℕ)
    (s : ℝ) (z : ℂ) {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (i : I) :
    Integrable (fun A : BandMatrix W L ↦ (P.unfoldedRingLeafWindowCountVector s z B A i:ℝ))
      (matrixLaw W L) := by
  simp_rw [unfoldedRingLeafWindowCountVector,Nat.cast_sum]
  apply integrable_finsetSum
  intro l _
  have hT : MeasurePreserving (fun A : BandMatrix W L ↦ P.leafMatrix (cutPeriodicWrap A) l)
      (matrixLaw W L) (openMatrixLaw W (P.leafLength l)) :=
    (measurePreserving_eval (μ:=fun j ↦ openMatrixLaw W (P.leafLength j)) l).comp
      (P.measurePreserving_ringLeafMatrix W)
  exact hT.integrable_comp_of_integrable (integrable_scaledBandWindowCount_real _ s z (hB i))

set_option maxHeartbeats 650000 in
theorem integral_unfoldedRingLeafWindowCountVector_eq_sum (P : OpenPathPartition L) (W : ℕ)
    (s : ℝ) (z : ℂ) {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (i : I) :
    (∫ A : BandMatrix W L,(P.unfoldedRingLeafWindowCountVector s z B A i:ℝ) ∂matrixLaw W L)=
      ∑ l : P.Leaf,∫ A,(scaledBandWindowCount s z (B i) A:ℝ) ∂openMatrixLaw W (P.leafLength l) := by
  let F (l : P.Leaf) (A : BandMatrix W (P.leafLength l)) := (scaledBandWindowCount s z (B i) A:ℝ)
  let T (l : P.Leaf) (A : BandMatrix W L) := P.leafMatrix (cutPeriodicWrap A) l
  have hT (l : P.Leaf) : MeasurePreserving (T l) (matrixLaw W L) (openMatrixLaw W (P.leafLength l)) :=
    (measurePreserving_eval (μ:=fun j ↦ openMatrixLaw W (P.leafLength j)) l).comp
      (P.measurePreserving_ringLeafMatrix W)
  have hI (l : P.Leaf) : Integrable (F l) (openMatrixLaw W (P.leafLength l)) :=
    integrable_scaledBandWindowCount_real _ s z (hB i)
  simp_rw [unfoldedRingLeafWindowCountVector,Nat.cast_sum]
  change (∫ A,∑ l,F l (T l A) ∂matrixLaw W L)=_
  have hI' (l : P.Leaf) : Integrable (fun A ↦ F l (T l A)) (matrixLaw W L) :=
    (hT l).integrable_comp_of_integrable (hI l)
  rw [integral_finsetSum _ (fun l _ ↦ hI' l)]
  apply Finset.sum_congr rfl
  intro l _
  change (∫ A,F l (T l A) ∂matrixLaw W L)=∫ A,F l A ∂openMatrixLaw W (P.leafLength l)
  rw [← (hT l).map_eq,integral_map (hT l).measurable.aemeasurable]
  exact (hT l).map_eq ▸ (hI l).aestronglyMeasurable

theorem configurationDiskCount_eq_unfoldedRingLeafWindowCountVector
    (P : OpenPathPartition L) (A : BandMatrix W L) (s : ℝ) (z : ℂ)
    (u : I→ℂ) (r : I→ℝ) (i : I) :
    configurationDiskCount (P.unfoldedRingLeafEigenvalues s z A) (u i) (r i)=
      (P.unfoldedRingLeafWindowCountVector s z (fun j ↦ ball (u j) (r j)) A i:ℝ) := by
  rw [configurationDiskCount,Fintype.sum_sigma,unfoldedRingLeafWindowCountVector,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [scaledBandWindowCount_cast_eq_sum]
  rfl

end OpenPathPartition

end NHBandPoisson
