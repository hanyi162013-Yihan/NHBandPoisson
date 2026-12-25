module

public import NHBandPoisson.IndependentCountVectorPoissonError
public import NHBandPoisson.UnfoldedLeafDiskMass

/-! Apply the quantitative count-vector approximation to the actual
Gaussian path matrices sampled by cutting a periodic box. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson.OpenPathPartition

variable {W L : ℕ} {I : Type*} [Fintype I]

/-- The unfolded count in each window after all partition cuts. -/
noncomputable def unfoldedRingLeafWindowCountVector (P : OpenPathPartition L) (s : ℝ) (z : ℂ)
    (B : I→Set ℂ) (A : BandMatrix W L) (i : I) : ℕ :=
  ∑ l : P.Leaf,scaledBandWindowCount s z (B i) (P.leafMatrix (cutPeriodicWrap A) l)

theorem map_unfoldedRingLeafWindowCountVector (P : OpenPathPartition L) (W : ℕ)
    (s : ℝ) (z : ℂ) {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) :
    (matrixLaw W L).map (P.unfoldedRingLeafWindowCountVector s z B)=
      (Measure.pi (fun l : P.Leaf ↦ scaledBandWindowCountVectorLaw
        (openMatrixLaw W (P.leafLength l)) s z B)).map sumCountVectors := by
  let μ (l : P.Leaf) := openMatrixLaw W (P.leafLength l)
  let T (A : BandMatrix W L) (l : P.Leaf) := P.leafMatrix (cutPeriodicWrap A) l
  let F (l : P.Leaf) (A : BandMatrix W (P.leafLength l)) :=
    fun i ↦ scaledBandWindowCount s z (B i) A
  let V (A : (l : P.Leaf)→BandMatrix W (P.leafLength l)) (l : P.Leaf) := F l (A l)
  let Q (l : P.Leaf) := scaledBandWindowCountVectorLaw (μ l) s z B
  have hT : MeasurePreserving T (matrixLaw W L) (Measure.pi μ) := P.measurePreserving_ringLeafMatrix W
  have hF (l : P.Leaf) : Measurable (F l) := measurable_scaledBandWindowCountVector s z hB
  have hV : Measurable V := measurable_pi_iff.mpr (fun l ↦ (hF l).comp (measurable_pi_apply l))
  have hSumMeas : Measurable (sumCountVectors (I:=I) (J:=P.Leaf)) := Measurable.of_discrete
  let : ∀ l,IsProbabilityMeasure ((μ l).map (F l)) := fun l ↦
    (Measure.isProbabilityMeasure_map_iff (hF l).aemeasurable).mpr inferInstance
  have hQ : (Measure.pi μ).map V=Measure.pi Q :=
    Measure.pi_map_pi (fun l ↦ (hF l).aemeasurable)
  change (matrixLaw W L).map ((sumCountVectors ∘ V) ∘ T)=(Measure.pi Q).map sumCountVectors
  rw [← Measure.map_map (hSumMeas.comp hV) hT.measurable,hT.map_eq,
    ← Measure.map_map hSumMeas hV,hQ]

/-- Error after cutting the Gaussian ring into independent ordinary paths. -/
theorem abs_unfoldedRingLeafWindowCountLaw_sub_poisson_le (P : OpenPathPartition L) (W : ℕ)
    (s : ℝ) (z : ℂ) {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (S : Set (I→ℕ)) :
    let μ (l : P.Leaf) := scaledBandWindowCountVectorLaw (openMatrixLaw W (P.leafLength l)) s z B
    let ρ (l : P.Leaf) (i : I) := (μ l {unitCountVector i}).toNNReal
    |((matrixLaw W L).map (P.unfoldedRingLeafWindowCountVector s z B)).real S-
      (poissonCountVectorLaw (fun i ↦ ∑ l,ρ l i)).real S|≤
        ∑ l,((μ l).real (atMostOneCountSupport I)ᶜ+(∑ i,(ρ l i:ℝ))^2) := by
  intro μ ρ
  let : ∀ l,IsProbabilityMeasure (μ l) := fun l ↦
    isProbabilityMeasure_scaledBandWindowCountVectorLaw (openMatrixLaw W (P.leafLength l)) s z hB
  rw [map_unfoldedRingLeafWindowCountVector P W s z hB]
  exact abs_independentCountVectorSum_sub_poisson_le μ S

end NHBandPoisson.OpenPathPartition
