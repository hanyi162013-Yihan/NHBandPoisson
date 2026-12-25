module

public import NHBandPoisson.ProportionalRingPartitionLimit

/-! The partition comparison for one leaf gives an absolute
Laplace-observable estimate for the actual periodic/open pair. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace NHBandPoisson

open PlanarVagueMeasure

theorem OpenPathPartition.leafMatrix_single {W L : ℕ} (A : BandMatrix W L) :
    (OpenPathPartition.single L).leafMatrix A ()=A := by
  have he (i : Site W L) : (OpenPathPartition.single L).leafSiteEmbedding W () i=i := by
    apply Prod.ext
    · apply Fin.ext
      exact zero_add _
    · rfl
  funext i j
  exact congrArg₂ (fun a b : Site W L ↦ A a b) (he i) (he j)

theorem OpenPathPartition.superpose_labeledSingleLeaf {W L : ℕ} (s : ℝ) (z : ℂ)
    (A : BandMatrix W L) :
    superpose ((OpenPathPartition.single L).labeledLeafConfiguration (Equiv.refl Unit) s z A)=
      ofFinite (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) := by
  apply ext_measure
  change (∑ i : Unit,(ofFinite (fun j ↦ (s:ℂ)*
    (orderedEigenvalues ((OpenPathPartition.single L).leafMatrix A i) j-z))).measure)=_
  simp [OpenPathPartition.leafMatrix_single] <;> rfl

theorem tendsto_integral_abs_singleCutLaplaceDifference
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ → ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) (f : PlanarLaplaceTest) :
    Tendsto (fun n ↦
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      ∫ A : BandMatrix (W n) (L n),
        |(laplace (ofFinite (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z n))) f:ℝ)-
          (laplace (ofFinite (fun j ↦ (s:ℂ)*(orderedEigenvalues (cutPeriodicWrap A) j-z n))) f:ℝ)|
          ∂matrixLaw (W n) (L n)) atTop (𝓝 0) := by
  let P n := OpenPathPartition.single (L n)
  let e (n : ℕ) : Unit ≃ (P n).Leaf := Equiv.refl Unit
  let p (_ : Unit) : Ioi (0:ℝ) := ⟨1,zero_lt_one⟩
  have hProportion (i : Unit) : Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ))
      atTop (𝓝 (p i:ℝ)) := by
    change Tendsto (fun n ↦ (L n:ℝ)/(L n:ℝ)) atTop (𝓝 1)
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    exact (div_self (by exact_mod_cast ((by decide : 0<4).trans_le (hL n)).ne')).symm
  have h := tendsto_integral_abs_ringPartitionLaplaceDifference hLower hδ hδ' W L P e hW hL hN hScale
    p hProportion z hz f
  simpa only [P,e,OpenPathPartition.superpose_labeledSingleLeaf] using h

end NHBandPoisson
