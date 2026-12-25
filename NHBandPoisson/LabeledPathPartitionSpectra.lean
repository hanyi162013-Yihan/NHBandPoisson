module

public import NHBandPoisson.ProportionalOpenLeafLimits

/-! A fixed set of labels can follow the actual path pieces through
a sequence of cuts of either ensemble. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Function
open scoped Topology

namespace NHBandPoisson.OpenPathPartition

variable {I : Type*} [Fintype I] {W L : ℕ}

def labeledLeafConfiguration (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (s : ℝ) (z : ℂ) (A : BandMatrix W L) (i : I) : PlanarVagueMeasure :=
  PlanarVagueMeasure.ofFinite (fun j ↦ (s:ℂ)*(orderedEigenvalues (P.leafMatrix A (e i)) j-z))

theorem map_labeledLeafConfiguration_of_measurePreserving (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (s : ℝ) (z : ℂ) (μ : Measure (BandMatrix W L)) (T : BandMatrix W L → BandMatrix W L)
    (hT : MeasurePreserving (fun A ↦ P.leafMatrix (T A)) μ
      (Measure.pi fun j ↦ openMatrixLaw W (P.leafLength j))) :
    μ.map (labeledLeafConfiguration P e s z ∘ T)=
      (independentOpenLeafSpectraLaw W (fun i ↦ P.leafLength (e i)) s z :
        Measure (I → PlanarVagueMeasure)) := by
  let G (j : P.Leaf) (A : BandMatrix W (P.leafLength j)) :=
    PlanarVagueMeasure.ofFinite (fun k ↦ (s:ℂ)*(orderedEigenvalues A k-z))
  have hG j : Measurable (G j) :=
    PlanarVagueMeasure.continuous_ofFinite.measurable.comp (measurable_unfoldedRingEigenvalues s z)
  let E := (MeasurableEquiv.piCongrLeft (fun _ : P.Leaf ↦ PlanarVagueMeasure) e).symm
  let X (p : ∀ j : P.Leaf,BandMatrix W (P.leafLength j)) (j : P.Leaf) := G j (p j)
  have hX : Measurable X := Measurable.of_eval fun j ↦ (hG j).comp (measurable_pi_apply j)
  let ν (j : P.Leaf) : Measure PlanarVagueMeasure :=
    scaledBandSpectralPointProcessLaw (openMatrixLaw W (P.leafLength j)) s z
  have hMap : (Measure.pi fun j ↦ openMatrixLaw W (P.leafLength j)).map X=Measure.pi ν := by
    unfold X
    rw [Measure.pi_map_pi (fun j ↦ (hG j).aemeasurable)]
    rfl
  have hReindex :
      (Measure.pi ν).map E=Measure.pi (fun i ↦ ν (e i)) :=
    (measurePreserving_piCongrLeft ν e).symm.map_eq
  have hComp : E ∘ (X ∘ (fun A ↦ P.leafMatrix (T A)))=
      labeledLeafConfiguration P e s z ∘ T := by
    funext A i
    rfl
  rw [← hComp,← Measure.map_map E.measurable (hX.comp hT.measurable),
    ← Measure.map_map hX hT.measurable,hT.map_eq,hMap,hReindex]
  rfl

theorem map_ringLabeledLeafConfiguration (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (s : ℝ) (z : ℂ) :
    (matrixLaw W L).map (labeledLeafConfiguration P e s z ∘ cutPeriodicWrap)=
      (independentOpenLeafSpectraLaw W (fun i ↦ P.leafLength (e i)) s z :
        Measure (I → PlanarVagueMeasure)) :=
  map_labeledLeafConfiguration_of_measurePreserving P e s z _ _ (P.measurePreserving_ringLeafMatrix W)

theorem map_openLabeledLeafConfiguration (P : OpenPathPartition L) (e : I ≃ P.Leaf)
    (s : ℝ) (z : ℂ) :
    (openMatrixLaw W L).map (labeledLeafConfiguration P e s z)=
      (independentOpenLeafSpectraLaw W (fun i ↦ P.leafLength (e i)) s z :
        Measure (I → PlanarVagueMeasure)) :=
  map_labeledLeafConfiguration_of_measurePreserving P e s z _ id (P.measurePreserving_leafMatrix W)

theorem tendsto_labeledLeafSpectraLaws
    (hOpen : OpenChainPoissonLimit bulkMeanDensityLimit)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ → ℕ) (P : ∀ n,OpenPathPartition (L n))
    (e : ∀ n,I ≃ (P n).Leaf) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hLeaf : ∀ n,(P n).minimumLength 4)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (p : I → Ioi (0:ℝ))
    (hP : ∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ)))
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) :
    Tendsto (fun n ↦ independentOpenLeafSpectraLaw (W n) (fun i ↦ (P n).leafLength (e n i))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n))
      atTop (𝓝 (independentProportionalPlanarPoissonLaw p)) :=
  tendsto_independentOpenLeafSpectraLaw hOpen hδ hδ' W L (fun n i ↦ (P n).leafLength (e n i))
    hW hL (fun n i ↦ (P n).leafLength_ge_of_minimumLength (hLeaf n) (e n i))
    (fun n i ↦ (Nat.le_add_left ..).trans ((P n).leafStart_add_leafLength_le (e n i)))
    hN hScale p hP z hz

end NHBandPoisson.OpenPathPartition
