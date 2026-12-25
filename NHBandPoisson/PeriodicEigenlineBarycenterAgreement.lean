module

public import NHBandPoisson.PeriodicEigenlineBlockBarycenter
public import NHBandPoisson.BalancedPathPartitionProportions

/-! The normalized block-mass barycenters of all left and right
eigenvectors at each eigenvalue agree asymptotically. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace NHBandPoisson

variable {W L : ℕ}

def periodicEigenvectorBarycentersAgree (U : Set ℂ) (η : ℝ) (A : BandMatrix W L) : Prop :=
  ∀ w∈U,∀ v u : BandVector W L,totalMass v=1 → totalMass u=1 →
    (RightEigenpair A w v ∨ LeftEigenpair A w v) →
    (RightEigenpair A w u ∨ LeftEigenpair A w u) →
    |blockBarycenter v-blockBarycenter u|≤η

theorem periodicEigenvectorBarycentersAgree_of_matching
    (P : OpenPathPartition L) (hL : 0<L) (s : ℝ) (z : ℂ) (B : Set ℂ)
    {ε r η : ℝ} (hWidth : ∀ i : P.Leaf,2*((P.leafLength i:ℝ)/(L:ℝ)+ε)≤η)
    (A : BandMatrix W L) (hMatch : HasPhysicalLeafMatching P s z B ε r A) :
    periodicEigenvectorBarycentersAgree ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) η A := by
  intro w hw v u hv hu hV hU
  change (s:ℂ)*(w-z)∈B at hw
  obtain ⟨j,hj⟩ := exists_index_of_orientedEigenpair A w hv hV
  obtain ⟨e,hE⟩ := hMatch
  let x k := (s:ℂ)*(orderedEigenvalues A k-z)
  let j' : ↥(FinitePlanarPoisson.selectedIndices B x) :=
    ⟨j,(mem_selectedIndices_iff B x j).mpr (by simpa only [x,hj] using hw)⟩
  let i := (e j').val.1
  have hJ : orderedEigenvalues A j'.val=w := hj
  have h₁ := (hE j').2 v hv (by simpa only [hJ] using hV)
  have h₂ := (hE j').2 u hu (by simpa only [hJ] using hU)
  have hB₁ := P.abs_blockBarycenter_sub_leafStart_le hL i hv h₁
  have hB₂ := P.abs_blockBarycenter_sub_leafStart_le hL i hu h₂
  exact (abs_sub_le _ ((P.leafStart i:ℝ)/(L:ℝ)) _).trans
    (by rw [abs_sub_comm ((P.leafStart i:ℝ)/(L:ℝ))]; linarith only [hB₁,hB₂,hWidth i])

def BulkPeriodicEigenvectorBarycentersAgree : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,MeasurableSet B → Bornology.IsBounded B → ∀ η : ℝ,0<η →
        let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
        Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real {A |
          ¬periodicEigenvectorBarycentersAgree ((fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B) η A}) atTop (𝓝 0)

theorem bulkPeriodicEigenvectorBarycentersAgree_of_matching
    (hMatch : BulkPeriodicPhysicalLeafMatching.{0}) : BulkPeriodicEigenvectorBarycentersAgree := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb η hη s
  have hL₀ n : 0<L n := (by decide : 0<4).trans_le (hL n)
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
  let p (_ : I) : Ioi (0:ℝ) := ⟨1/(k+1:ℝ),by change 0<1/(k+1:ℝ); positivity⟩
  have hp (i : I) : Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ)) :=
    OpenPathPartition.tendsto_balancedPath_leafProportion L hLtop k i
  let ε n := poissonLocalizationTolerance (W n) (W n*L n)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_poissonLocalizationTolerance W (fun n ↦ W n*L n) hScale
  have hWidth : ∀ᶠ n in atTop,∀ i : I,((P n).leafLength (e n i):ℝ)/(L n:ℝ)<η/4 :=
    eventually_all.mpr (fun i ↦ (tendsto_order.mp (hp i)).2 _ hLimit)
  have hM := hMatch δ hδ hδ' W L hW hL hN hScale I P e p hp z hz B hB hBb 1 zero_lt_one
  refine squeeze_zero' (Eventually.of_forall fun n ↦ measureReal_nonneg) ?_ hM
  filter_upwards [hWidth,(tendsto_order.mp hε).2 (η/4) (by positivity)] with n hn hεn
  apply measureReal_mono _ (measure_ne_top (matrixLaw (W n) (L n)) _)
  intro A hBad hMgood
  apply hBad
  apply periodicEigenvectorBarycentersAgree_of_matching (P n) (hL₀ n) (s n) (z n) B (ε:=ε n) (r:=1) _ A hMgood
  intro i
  have hh := hn ((e n).symm i)
  rw [Equiv.apply_symm_apply] at hh
  linarith only [hh,hεn]

end NHBandPoisson
