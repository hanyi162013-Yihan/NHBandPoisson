module

public import NHBandPoisson.PeriodicEigenlineBlockBarycenter
public import NHBandPoisson.BalancedPathPartitionProportions
public import NHBandPoisson.PeriodicPartitionWindowMassLimit

/-! The entire normalized block-mass distribution concentrates
at its barycenter for every bulk eigenline in a bounded window. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace NHBandPoisson

variable {W L : ℕ}

def blockBarycenterDeviation (v : BandVector W L) : ℝ :=
  ∑ b : Fin L,|blockCoordinate b-blockBarycenter v| * blockMass v b

theorem blockBarycenterDeviation_nonneg (v : BandVector W L) : 0≤blockBarycenterDeviation v :=
  Finset.sum_nonneg fun _b _ ↦ mul_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem OpenPathPartition.blockBarycenterDeviation_le_of_high_mass (P : OpenPathPartition L)
    (hL : 0<L) (i : P.Leaf) {v : BandVector W L} (hv : totalMass v=1)
    {ε : ℝ} (hMass : 1-ε≤∑ b∈P.leafBlocks i,blockMass v b) :
    blockBarycenterDeviation v≤2*((P.leafLength i:ℝ)/(L:ℝ)+ε) := by
  classical
  let U := P.leafBlocks i
  let V : Finset (Fin L) := Finset.univ \ U
  let t := (P.leafStart i:ℝ)/(L:ℝ)
  let d := (P.leafLength i:ℝ)/(L:ℝ)
  let E (b : Fin L) := |blockCoordinate b-blockBarycenter v| * blockMass v b
  have hMassNonneg (b : Fin L) : 0≤blockMass v b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hMassU : (∑ b∈U,blockMass v b)≤1 := by
    rw [← hv]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun b _ _ ↦ hMassNonneg b)
  have hMassV : (∑ b∈V,blockMass v b)≤ε := by
    have hPart : (∑ b∈V,blockMass v b)+(∑ b∈U,blockMass v b)=1 := by
      rw [Finset.sum_sdiff (Finset.subset_univ U)]
      exact hv
    linarith only [hPart,hMass]
  have hε : 0≤ε := le_trans (Finset.sum_nonneg (fun b _ ↦ hMassNonneg b)) hMassV
  have hd : 0≤d := by dsimp [d]; positivity
  have hNear : |blockBarycenter v-t|≤d+ε := P.abs_blockBarycenter_sub_leafStart_le hL i hv hMass
  have hInside (b : Fin L) (hb : b∈U) : |blockCoordinate b-blockBarycenter v|≤2*d+ε := by
    have hbStart : |blockCoordinate b-t|≤d := P.abs_blockCoordinate_sub_leafStart_le i hb
    have h := (abs_sub_le (blockCoordinate b) t (blockBarycenter v)).trans
      (add_le_add hbStart (abs_sub_comm (blockBarycenter v) t ▸ hNear))
    linarith only [h]
  have hOuter (b : Fin L) : |blockCoordinate b-blockBarycenter v|≤1 := by
    have hx := blockCoordinate_mem_unitInterval b
    have hy := blockBarycenter_mem_unitInterval hv
    rw [abs_le]
    exact ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩
  change (∑ b,E b)≤2*(d+ε)
  calc
    _=(∑ b∈V,E b)+∑ b∈U,E b := (Finset.sum_sdiff (Finset.subset_univ U)).symm
    _≤(∑ b∈V,blockMass v b)+∑ b∈U,(2*d+ε)*blockMass v b :=
      add_le_add (Finset.sum_le_sum fun b _ ↦ mul_le_of_le_one_left (hMassNonneg b) (hOuter b))
        (Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right (hInside b hb) (hMassNonneg b))
    _≤ε+(2*d+ε)*1 := by
      rw [← Finset.mul_sum]
      exact add_le_add hMassV (mul_le_mul_of_nonneg_left hMassU (by positivity))
    _=_ := by ring

theorem abs_blockMass_average_sub_barycenter_le (v : BandVector W L) (hv : totalMass v=1)
    {K : ℝ≥0} {f : ℝ→ℝ} (hf : LipschitzWith K f) :
    |(∑ b : Fin L,f (blockCoordinate b)*blockMass v b)-f (blockBarycenter v)|≤
      (K:ℝ)*blockBarycenterDeviation v := by
  have hDiff : (∑ b : Fin L,f (blockCoordinate b)*blockMass v b)-f (blockBarycenter v)=
      ∑ b,(f (blockCoordinate b)-f (blockBarycenter v))*blockMass v b := by
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [show (∑ b,blockMass v b)=1 from hv,mul_one]
  rw [hDiff,blockBarycenterDeviation,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro b _
  have hm : 0≤blockMass v b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h := hf.dist_le_mul (blockCoordinate b) (blockBarycenter v)
  simp only [Real.dist_eq] at h
  rw [abs_mul,abs_of_nonneg hm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hm

def periodicBlockMassConcentrates (U : Set ℂ) (η : ℝ) (A : BandMatrix W L) : Prop :=
  ∀ w∈U,∀ v : BandVector W L,totalMass v=1 →
    (RightEigenpair A w v ∨ LeftEigenpair A w v) → blockBarycenterDeviation v≤η

def BulkPeriodicBlockMassConcentration : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,MeasurableSet B → Bornology.IsBounded B → ∀ η : ℝ,0<η →
        let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
        Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real {A |
          ¬periodicBlockMassConcentrates ((fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B) η A}) atTop (𝓝 0)

theorem bulkPeriodicBlockMassConcentration_of_partitionMass
    (hMass : BulkPeriodicPartitionWindowEigenvectorMass) : BulkPeriodicBlockMassConcentration := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb η hη s
  have hL₀ (n : ℕ) : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hLtop := tendsto_ringBlockCount_atTop_of_poissonScale W L hW hL hN hScale
  obtain ⟨k,hk⟩ := exists_nat_gt (4/η)
  have hk' : 4/η<(k+1:ℝ) := hk.trans_le (by linarith)
  have hk₀ : 0<(k+1:ℝ) := by positivity
  have hLimit : 1/(k+1:ℝ)<η/4 := by
    apply (div_lt_iff₀ hk₀).mpr
    have h := (div_lt_iff₀ hη).mp hk'
    linarith
  let P n := OpenPathPartition.balancedPath (L n) k
  let e n := OpenPathPartition.balancedPathLeafEquiv (L n) k
  let ε n := poissonLocalizationTolerance (W n) (W n*L n)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_poissonLocalizationTolerance W (fun n ↦ W n*L n) hScale
  have hWidth : ∀ᶠ n in atTop,∀ i : Fin (k+1),((P n).leafLength (e n i):ℝ)/(L n:ℝ)<η/4 :=
    eventually_all.mpr (fun i ↦ (tendsto_order.mp
      (OpenPathPartition.tendsto_balancedPath_leafProportion L hLtop k i)).2 _ hLimit)
  have hCard n : Fintype.card (P n).Leaf≤k+1 := by
    rw [Fintype.card_congr (e n).symm,Fintype.card_fin]
  have hM := hMass δ hδ hδ' W L hW hL hN hScale P (k+1) hCard z hz B hB hBb
  refine squeeze_zero' (Eventually.of_forall fun n ↦ measureReal_nonneg) ?_ hM
  filter_upwards [hWidth,(tendsto_order.mp hε).2 (η/4) (by positivity)] with n hn hεn
  apply measureReal_mono _ (measure_ne_top (matrixLaw (W n) (L n)) _)
  intro A hBad hGood
  apply hBad
  intro w hw v hv hPair
  have hLeaf : ∃ i : (P n).Leaf,1-ε n≤∑ b∈(P n).leafBlocks i,blockMass v b := by
    rcases hPair with hR | hL
    · exact (hGood.1 w hw v hv hR).exists
    · exact (hGood.2 w hw v hv hL).exists
  obtain ⟨i,hi⟩ := hLeaf
  have h := (P n).blockBarycenterDeviation_le_of_high_mass (hL₀ n) i hv hi
  have hWidthI := hn ((e n).symm i)
  rw [Equiv.apply_symm_apply] at hWidthI
  linarith only [h,hWidthI,hεn]

end NHBandPoisson
