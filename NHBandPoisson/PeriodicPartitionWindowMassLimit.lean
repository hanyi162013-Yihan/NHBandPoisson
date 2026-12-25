module

public import NHBandPoisson.PathPartitionEigenvectorMass
public import NHBandPoisson.SimultaneousWindowEigenlineMarks

/-! Every unit left and right eigenvector in a bounded unfolded
window puts almost all its mass in one of the prescribed path pieces,
with probability tending to one. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Set
open scoped Topology Matrix

namespace NHBandPoisson

theorem poissonLocalizationCollarWidthFraction_le_intervalBound
    {W L : ℕ} (hW : 1≤W) (hL : 4≤L) :
    (((4*periodicLocalizationBlockRadius W (poissonLocalizationTolerance W (W*L))+1:ℕ):ℝ)/(L:ℝ))≤
      (2*800000009 : ℝ)*(W:ℝ)*((W:ℝ)+1)/(poissonLocalizationTolerance W (W*L))^4/((W*L:ℕ):ℝ) := by
  let ε := poissonLocalizationTolerance W (W*L)
  let C : ℝ := 2*800000009
  have hN₁ : 1<W*L := (by decide : 1<4).trans_le (hL.trans (Nat.le_mul_of_pos_left _ hW))
  have hε := poissonLocalizationTolerance_pos_lt_half hW hN₁
  have hW₀ : (0:ℝ)<W := by exact_mod_cast Nat.succ_le_iff.mp hW
  have hL₀ : (0:ℝ)<L := by exact_mod_cast (by decide : 0<4).trans_le hL
  have hLength : 8*(profileLocalizationRadius W ε:ℝ)+1≤800000009*((W:ℝ)+1)/ε^4 :=
    localizationBlockLength_le W hε.1 hε.2
  change (((4*periodicLocalizationBlockRadius W ε+1:ℕ):ℝ)/(L:ℝ))≤C*(W:ℝ)*((W:ℝ)+1)/ε^4/((W*L:ℕ):ℝ)
  calc
    _≤(C*((W:ℝ)+1)/ε^4)/(L:ℝ) := by
      apply div_le_div_of_nonneg_right _ hL₀.le
      simp only [periodicLocalizationBlockRadius,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,C]
      calc
        _≤2*(8*(profileLocalizationRadius W ε:ℝ)+1) := by linarith
        _≤2*(800000009*((W:ℝ)+1)/ε^4) := mul_le_mul_of_nonneg_left hLength (by norm_num)
        _=_ := by ring
    _=_ := by
      rw [Nat.cast_mul]
      field_simp [hW₀.ne',hL₀.ne',hε.1.ne']

theorem tendsto_poissonLocalizationCollarWidthFraction
    (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (((4*periodicLocalizationBlockRadius (W n)
      (poissonLocalizationTolerance (W n) (W n*L n))+1:ℕ):ℝ)/(L n:ℝ))) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun n ↦ by positivity)
    (Eventually.of_forall fun n ↦ poissonLocalizationCollarWidthFraction_le_intervalBound (hW n) (hL n))
    (tendsto_poissonLocalizationIntervalFraction W L hW hL hN hScale (C:=2*800000009) (by positivity))

theorem periodicPartitionCollarFraction_le {L : ℕ} [NeZero L]
    (P : OpenPathPartition L) (M : ℕ) (hM : Fintype.card P.Leaf≤M) (r : ℕ) :
    ((cyclicLabelCollar P.blockLeaf (2*r)).card:ℝ)/(L:ℝ)≤(M:ℝ)*(((4*r+1:ℕ):ℝ)/(L:ℝ)) := by
  have hCard : (cyclicLabelCollar P.blockLeaf (2*r)).card≤M*(4*r+1) := by
    have h := (card_cyclicLabelCollar_le P.blockLeaf (2*r)).trans
      (Nat.mul_le_mul_right _ (P.card_cyclicLabelBoundary_blockLeaf_le.trans hM))
    simpa only [← Nat.mul_assoc,Nat.reduceMul] using h
  have hCard' := div_le_div_of_nonneg_right (by exact_mod_cast hCard :
    ((cyclicLabelCollar P.blockLeaf (2*r)).card:ℝ)≤(M:ℝ)*((4*r+1:ℕ):ℝ)) (Nat.cast_nonneg L)
  simpa only [mul_div_assoc] using hCard'

theorem tendsto_periodicPartitionLocalizationCollarFraction
    (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (P : ∀ n,OpenPathPartition (L n)) (M : ℕ) (hM : ∀ n,Fintype.card (P n).Leaf≤M) :
    letI : ∀ n,NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
    Tendsto (fun n ↦ ((cyclicLabelCollar (P n).blockLeaf
      (2*periodicLocalizationBlockRadius (W n) (poissonLocalizationTolerance (W n) (W n*L n)))).card:ℝ)/
        (L n:ℝ)) atTop (𝓝 0) := by
  letI : ∀ n,NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let r (n : ℕ) := periodicLocalizationBlockRadius (W n) (poissonLocalizationTolerance (W n) (W n*L n))
  change Tendsto (fun n ↦ ((cyclicLabelCollar (P n).blockLeaf (2*r n)).card:ℝ)/(L n:ℝ)) atTop (𝓝 0)
  have hWidth := tendsto_poissonLocalizationCollarWidthFraction W L hW hL hN hScale
  have hTarget := hWidth.const_mul (M:ℝ)
  rw [mul_zero] at hTarget
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hTarget
  exact Eventually.of_forall fun n ↦ periodicPartitionCollarFraction_le (P n) M (hM n) (r n)

def BulkPeriodicPartitionWindowEigenvectorMass : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (P : ∀ n,OpenPathPartition (L n)) (M : ℕ),(∀ n,Fintype.card (P n).Leaf≤M) →
        ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
          ∀ B : Set ℂ,MeasurableSet B → Bornology.IsBounded B →
            let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
            Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
              (partitionUnitEigenvectorsHighMassEvent (P n)
                ((fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B)
                (poissonLocalizationTolerance (W n) (W n*L n)))ᶜ) atTop (𝓝 0)

set_option maxHeartbeats 2400000 in
theorem bulkPeriodicPartitionWindowEigenvectorMass_of_mean_and_densityLower
    (hMean : BulkGrowingWindowMeanUpper matrixLaw)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkPeriodicPartitionWindowEigenvectorMass := by
  intro δ hδ hδ' W L hW hL hN hScale P M hM z hz B hB hBb s
  let : ∀ n,NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let ε n := poissonLocalizationTolerance (W n) (W n*L n)
  let r n := periodicLocalizationBlockRadius (W n) (ε n)
  let S n := cyclicLabelCollar (P n).blockLeaf (2*r n)
  let U n := (fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B
  let μ n := matrixLaw (W n) (L n)
  obtain ⟨R,hR,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  have hRad : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R+1)) atTop (𝓝 0) := by
    have hRoot := hScale.sqrt.sqrt
    simp only [Real.sqrt_zero] at hRoot
    simpa only [poissonObservationErrorScale,mul_zero] using
      hRoot.const_mul ((1+(R+1))^2*Real.sqrt (1+(R+1)))
  have hLocal := bulkWindowEigenlineLocalization_of_mean matrixLaw_blockBallWindowLocalizationFailureBound hMean hLower
  obtain ⟨D,hD,hGood⟩ := eventually_poissonWindowEigenlineGoodEvent_compl_le_of_growing
    hLocal (fun _ _ hw ↦ ae_charpoly_separable hw) matrixLaw_map_adjoint hδ hδ' W L hW hL hN hScale
    (fun _ ↦ R) (fun _ ↦ hR) hRad
  have hCollar := bulkGrowingWindowPeriodicEigenlineBlockSetBound_of_mean hMean
  obtain ⟨C,hC,a,ha,hCbound⟩ := hCollar δ hδ hδ' W L hW hL hN hScale
  have hFrac : Tendsto (fun n ↦ ((S n).card:ℝ)/(L n:ℝ)) atTop (𝓝 0) :=
    tendsto_periodicPartitionLocalizationCollarFraction W L hW hL hN hScale P M hM
  have hUpper : Tendsto (fun n ↦ D*poissonObservationErrorScale (W n) (W n*L n) (R+1)+
      C*((S n).card/(L n:ℝ))*volume.real B/(1/4:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,zero_div,add_zero] using
      (hRad.const_mul D).add (((hFrac.const_mul C).mul_const (volume.real B)).div_const (1/4:ℝ))
  refine squeeze_zero' (Eventually.of_forall fun n ↦ measureReal_nonneg) ?_ hUpper
  filter_upwards [hGood,hCbound,(tendsto_order.mp hRad).2 a ha] with n hn hc hSmall
  have hN₁ : 1<W n*L n :=
    (by decide : 1<4).trans_le ((hL n).trans (Nat.le_mul_of_pos_left _ (hW n)))
  have hε := (poissonLocalizationTolerance_pos_lt_half (hW n) hN₁).2
  have hS := compl_partitionUnitEigenvectorsHighMassEvent_subset (W:=W n) (P n) (U n) hε
  let E := (eigenlineWindowGoodEvent (U n) (periodicBlockBallLocalizedMarks (W n) (L n) (ε n)))ᶜ
  let F := {A : BandMatrix (W n) (L n) | periodicEigenlineWindowBlockSetFailure (U n) (S n) (1/4) A}
  have h₁ : (μ n).real E≤D*poissonObservationErrorScale (W n) (W n*L n) (R+1) :=
    hn (z n) (hz n) B (hBR.trans ball_subset_closedBall) hB
  have h₂ : (μ n).real F≤C*((S n).card/(L n:ℝ))*volume.real B/(1/4:ℝ) :=
    hc R hR hSmall.le (z n) (hz n) B hB (hBR.trans ball_subset_closedBall) (S n) (1/4) (by norm_num)
  exact ((measureReal_mono hS (measure_ne_top (μ n) _)).trans (measureReal_union_le E F)).trans
    (add_le_add h₁ h₂)

end NHBandPoisson
