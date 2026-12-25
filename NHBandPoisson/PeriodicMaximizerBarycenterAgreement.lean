module

public import NHBandPoisson.PeriodicMaximizerDominantLeaf
public import NHBandPoisson.PeriodicEigenlineBarycenterAgreement
public import NHBandPoisson.PeriodicCutEigenvectorEntryLimit

/-! Every block-mass maximizer and the block-mass barycenter give
asymptotically the same location in a bounded unfolded window. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace NHBandPoisson

variable {W L : ℕ}

def periodicEigenvectorMaximizersAgree (U : Set ℂ) (η : ℝ) (A : BandMatrix W L) : Prop :=
  ∀ w∈U,∀ v : BandVector W L,totalMass v=1 → (RightEigenpair A w v ∨ LeftEigenpair A w v) →
    ∀ c : Fin L,(∀ j,blockMass v j≤blockMass v c) → |blockCoordinate c-blockBarycenter v|≤η

def BulkPeriodicEigenvectorMaximizersAgree : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,MeasurableSet B → Bornology.IsBounded B → ∀ η : ℝ,0<η →
        let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
        Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real {A |
          ¬periodicEigenvectorMaximizersAgree ((fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B) η A}) atTop (𝓝 0)

set_option maxHeartbeats 2200000 in
theorem bulkPeriodicEigenvectorMaximizersAgree_of_cut_control
    (hCut : BulkPeriodicCutMaximizerMassLimit)
    (hMass : BulkPeriodicPartitionWindowEigenvectorMass) :
    BulkPeriodicEigenvectorMaximizersAgree := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb η hη s
  let : ∀ n,NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let μ n := matrixLaw (W n) (L n)
  let U n := (fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B
  let ε n := poissonLocalizationTolerance (W n) (W n*L n)
  have hLtop := tendsto_ringBlockCount_atTop_of_poissonScale W L hW hL hN hScale
  obtain ⟨k,hk⟩ := exists_nat_gt (4/η)
  have hk' : 4/η<(k+1:ℝ) := hk.trans_le (by linarith)
  have hk₀ : 0<(k+1:ℝ) := by positivity
  have hLimit : 1/(k+1:ℝ)<η/4 := by
    apply (div_lt_iff₀ hk₀).mpr
    have h := (div_lt_iff₀ hη).mp hk'
    linarith
  let I := Fin (k+1)
  let P n := OpenPathPartition.balancedPath (L n) k
  let e n := OpenPathPartition.balancedPathLeafEquiv (L n) k
  let E n := (P n).periodicCutEdges
  have hCard (n : ℕ) : Fintype.card (P n).Leaf≤k+1 := by
    rw [← Fintype.card_congr (e n),Fintype.card_fin]
  have hE (n : ℕ) : (E n).card≤k+2 :=
    (P n).card_periodicCutEdges_le.trans (Nat.add_le_add_right (hCard n) 1)
  obtain ⟨a,_,hCutT⟩ := hCut δ hδ hδ' W L hW hL hN hScale E (k+2) hE z hz B hB hBb 1 zero_lt_one
  let r n := poissonCollarBlocks a (W n) (W n*L n)
  let C n := cutMaximizerMassEvent (W:=W n) (E n) (U n) (r n) (((W n*L n:ℕ):ℝ)^(-(1:ℝ)))
  let M n := partitionUnitEigenvectorsHighMassEvent (W:=W n) (P n) (U n) (ε n)
  have hMassT := hMass δ hδ hδ' W L hW hL hN hScale P (k+1) hCard z hz B hB hBb
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_poissonLocalizationTolerance W (fun n ↦ W n*L n) hScale
  have hWidth : ∀ᶠ n in atTop,∀ i : I,((P n).leafLength (e n i):ℝ)/(L n:ℝ)<η/4 :=
    eventually_all.mpr (fun i ↦ (tendsto_order.mp
      (OpenPathPartition.tendsto_balancedPath_leafProportion L hLtop k i)).2 _ hLimit)
  have hBound : Tendsto (fun n ↦ (μ n).real (C n)ᶜ+(μ n).real (M n)ᶜ) atTop (𝓝 0) := by
    change Tendsto (fun n ↦ (μ n).real (C n)ᶜ) atTop (𝓝 0) at hCutT
    change Tendsto (fun n ↦ (μ n).real (M n)ᶜ) atTop (𝓝 0) at hMassT
    simpa only [add_zero] using hCutT.add hMassT
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hBound
  filter_upwards [hWidth,(tendsto_order.mp hε).2 (η/4) (by positivity)] with n hn hεn
  refine (measureReal_mono ?_ (measure_ne_top (μ n) ((C n)ᶜ∪(M n)ᶜ))).trans
    (measureReal_union_le _ _)
  intro A hBad
  by_contra h
  have hClear : A∈C n := not_not.mp (not_or.mp h).1
  have hGood : A∈M n := not_not.mp (not_or.mp h).2
  apply hBad
  intro w hw v hv hV c hc
  obtain ⟨hAway,hBall,_⟩ := hClear w hw v hv hV c hc
  obtain ⟨i,hi,_⟩ : ∃! i : (P n).Leaf,1-ε n≤∑ b∈(P n).leafBlocks i,blockMass v b := by
    rcases hV with hr | hl
    · exact hGood.1 w hw v hv hr
    · exact hGood.2 w hw v hv hl
  have hEps : ε n≤1/4 := min_le_left _ _
  have hLoc := (P n).abs_maximizerCoordinate_sub_barycenter_le hv hAway hBall i hEps hi
  have hI := hn ((e n).symm i)
  rw [Equiv.apply_symm_apply] at hI
  exact hLoc.trans (by linarith only [hI,hεn,hη])

end NHBandPoisson
