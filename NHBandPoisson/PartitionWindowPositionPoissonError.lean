module

public import NHBandPoisson.IndependentWindowPoissonMomentError

/-! The independent-position estimate applies to the Gaussian paths
obtained by cutting the periodic matrix. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson.OpenPathPartition

open FinitePlanarPoisson PlanarVagueMeasure

noncomputable section

variable {W L : ℕ}

/-- The finite configuration of unfolded eigenvalues of the cut paths
that lie in the observation window. -/
def unfoldedRingLeafWindowConfiguration (P : OpenPathPartition L)
    (s : ℝ) (z : ℂ) (B : Set ℂ) (A : BandMatrix W L) : PlanarVagueMeasure :=
  finiteSum (fun l : P.Leaf ↦ configuration (windowState B
    (fun j ↦ (s:ℂ)*(orderedEigenvalues (P.leafMatrix (cutPeriodicWrap A) l) j-z))))

theorem measure_unfoldedRingLeafWindowConfiguration_eq_restrict (P : OpenPathPartition L)
    (s : ℝ) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B) (A : BandMatrix W L) :
    (P.unfoldedRingLeafWindowConfiguration s z B A).measure=
      (PlanarVagueMeasure.ofFinite (P.unfoldedRingLeafEigenvalues s z A)).measure.restrict B := by
  apply Measure.ext
  intro S hS
  unfold unfoldedRingLeafWindowConfiguration finiteSum
  simp_rw [measure_configuration_windowState_eq_restrict B hB]
  rw [Measure.finsetSum_apply _ _ _,Measure.restrict_apply hS]
  simp_rw [Measure.restrict_apply hS]
  change (∑ l : P.Leaf,(∑ j,Measure.dirac ((s:ℂ)*
      (orderedEigenvalues (P.leafMatrix (cutPeriodicWrap A) l) j-z))) (S∩B))=
    (∑ j,Measure.dirac ((P.unfoldedRingLeafEigenvalues s z A) j)) (S∩B)
  simp_rw [Measure.finsetSum_apply _ _ (S∩B)]
  rw [Fintype.sum_sigma]
  rfl

/-- The actual first intensity of the independent paths in the window. -/
def unfoldedLeafMeanWindowIntensity (P : OpenPathPartition L) (W : ℕ)
    (s : ℝ) (z : ℂ) (B : Set ℂ) : Measure ℂ :=
  ∑ l : P.Leaf,meanWindowIntensity (openMatrixLaw W (P.leafLength l))
    (fun A j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) B

instance (P : OpenPathPartition L) (W : ℕ) (s : ℝ) (z : ℂ) (B : Set ℂ) :
    IsFiniteMeasure (P.unfoldedLeafMeanWindowIntensity W s z B) := by
  unfold unfoldedLeafMeanWindowIntensity
  infer_instance

set_option maxHeartbeats 1250000 in
theorem map_unfoldedRingLeafWindowConfiguration_eq_independent (P : OpenPathPartition L) (W : ℕ)
    (s : ℝ) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    (matrixLaw W L).map (P.unfoldedRingLeafWindowConfiguration s z B)=
      independentWindowConfigurationLaw (fun l : P.Leaf ↦ openMatrixLaw W (P.leafLength l))
        (fun l A j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) B := by
  let Z (A : BandMatrix W L) := fun l : P.Leaf ↦ P.leafMatrix (cutPeriodicWrap A) l
  let μ (l : P.Leaf) := openMatrixLaw W (P.leafLength l)
  let Y (l : P.Leaf) (A : BandMatrix W (P.leafLength l)) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  let F (p : (l : P.Leaf)→BandMatrix W (P.leafLength l)) := fun l ↦ windowState B (Y l (p l))
  let G (x : P.Leaf→State) := finiteSum (fun l ↦ configuration (x l))
  have hZ : MeasurePreserving Z (matrixLaw W L) (Measure.pi μ) := P.measurePreserving_ringLeafMatrix W
  have hY (l : P.Leaf) : Measurable (Y l) := measurable_unfoldedRingEigenvalues s z
  have hF : Measurable F := measurable_pi_iff.mpr fun l ↦
    ((measurable_windowState hB).comp (hY l)).comp (measurable_pi_apply l)
  have hG : Continuous G := continuous_finiteSum.comp
    (continuous_pi fun l ↦ continuous_configuration.comp (continuous_apply l))
  change (matrixLaw W L).map (G ∘ F ∘ Z)=(Measure.pi μ).map (G ∘ F)
  rw [← hZ.map_eq,Measure.map_map (hG.measurable.comp hF) hZ.measurable]
  rfl

theorem measurable_unfoldedRingLeafWindowConfiguration (P : OpenPathPartition L) (W : ℕ)
    (s : ℝ) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (P.unfoldedRingLeafWindowConfiguration (W:=W) s z B) := by
  let X (A : BandMatrix W L) := fun l : P.Leaf ↦ windowState B
    (fun j ↦ (s:ℂ)*(orderedEigenvalues (P.leafMatrix (cutPeriodicWrap A) l) j-z))
  let F (p : P.Leaf→State) := finiteSum (fun l ↦ configuration (p l))
  have hX : Measurable X := measurable_pi_iff.mpr fun l ↦
    ((measurable_windowState hB).comp (measurable_unfoldedRingEigenvalues s z)).comp
      ((measurable_pi_apply l).comp (P.measurePreserving_ringLeafMatrix W).measurable)
  have hF : Continuous F := continuous_finiteSum.comp
    (continuous_pi fun l ↦ continuous_configuration.comp (continuous_apply l))
  exact hF.measurable.comp hX

/-- The finite periodic-to-path comparison is between laws of the actual
point configurations, including their positions. -/
theorem abs_unfoldedRingLeafWindowConfigurationLaw_sub_Poisson_le_of_moments (P : OpenPathPartition L)
    (W : ℕ) (s : ℝ) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B)
    {S : Set PlanarVagueMeasure} (hS : MeasurableSet S) :
    let μ (l : P.Leaf) := openMatrixLaw W (P.leafLength l)
    |((matrixLaw W L).map (P.unfoldedRingLeafWindowConfiguration s z B)).real S-
      (law (P.unfoldedLeafMeanWindowIntensity W s z B):Measure PlanarVagueMeasure).real S|≤
      (∑ l,(∫ A,(scaledBandWindowCount s z B A:ℝ) ∂μ l)^2)+
      2*(∑ l,∫ A,multipleHitCount (scaledBandWindowCount s z B A:ℝ) ∂μ l) := by
  intro μ
  rw [P.map_unfoldedRingLeafWindowConfiguration_eq_independent W s z hB]
  exact abs_independentWindowConfigurationLaw_sub_Poisson_le_of_moments μ
    (fun l A j ↦ (s:ℂ)*(orderedEigenvalues A j-z))
    (fun _ ↦ measurable_unfoldedRingEigenvalues s z) hB hS

end

end NHBandPoisson.OpenPathPartition
