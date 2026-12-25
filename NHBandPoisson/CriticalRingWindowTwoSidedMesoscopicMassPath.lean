module

public import NHBandPoisson.CriticalRingMesoscopicTwoSidedReadout

/-! The physical mass paths on the two sides of a moving ring site
converge to independent Brownian branches with the same profile amplitude. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)
local notation "Segment" => C(unitInterval, ℝ)

def doubleRingArc {L : ℕ} (b : Fin L) : Fin L :=
  ⟨min (2*b.val) (L-1),(min_le_right _ _).trans_lt (by have := b.pos; omega)⟩

theorem doubleRingArc_pos {L : ℕ} (b : Fin L) (hb : 0 < b.val) :
    0 < (doubleRingArc b).val := by
  change 0 < min (2*b.val) (L-1)
  have := b.isLt
  exact lt_min (by omega) (by omega)

theorem doubleRingArc_val_eq_of_lt {L : ℕ} (b : Fin L) (hb : 2*b.val < L) :
    (doubleRingArc b).val = 2*b.val :=
  min_eq_left (by omega)

theorem coe_blockCoordinate_sub_eq_mesoscopicTime {L : ℕ} [NeZero L] (a b : Fin L) :
    (blockCoordinate (a-b):UnitAddCircle) =
      (blockCoordinate a:UnitAddCircle)+((-(quadraticRingSiteTime b:ℝ)):UnitAddCircle) := by
  change (blockCoordinate (a-b):UnitAddCircle) =
    (blockCoordinate a:UnitAddCircle)+(-(blockCoordinate b:UnitAddCircle))
  rw [sub_eq_add_neg,coe_blockCoordinate_add,coe_blockCoordinate_neg]

set_option maxHeartbeats 12500000 in
theorem tendsto_centeredRingMesoscopicMassJointLaw_of_profileLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (b : ∀ n, Fin (k n+1)) (hb : ∀ n, 0 < (b n).val)
    (hBlock : Tendsto (fun n ↦ (b n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((b n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0)) 
    {Q : ProbabilityMeasure Segment}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) 
    (i : ∀ n, Fin (k n+1)) (u : UnitAddCircle)
    (hSite : Tendsto (fun n ↦ (blockCoordinate (i n):UnitAddCircle)) atTop (𝓝 u)) :
    Tendsto (fun n ↦ centeredRingMesoscopicMassJointLaw
      ((ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)).map ringPeriodicPath)
      ((m n+2:ℕ):ℝ) (b n) (blockCoordinate (i n):UnitAddCircle))
      atTop (𝓝 (centeredCircleMassZoomLimitLaw (Q.map ringPeriodicPath) 1 u)) := by
  let b₂ (n : ℕ) := doubleRingArc (b n)
  let j (n : ℕ) := i n-b n
  let L (n : ℕ) := k n+1
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  have hW (n : ℕ) : 0 < W n := by dsimp [W]; positivity
  have hFrac : Tendsto (fun n ↦ ((b n).val:ℝ)/(L n:ℝ)) atTop (𝓝 0) := by
    have h := hRate.div_const A₀
    rw [zero_div] at h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ h
    filter_upwards [hLower] with n hn
    have hWL := (le_div_iff₀ (hW n)).mp hn
    rw [div_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (hW n) hA₀) (by rwa [mul_comm])
  have hShort : ∀ᶠ n in atTop, 2*(b n).val < L n := by
    filter_upwards [hFrac.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
    have hL : 0 < (L n:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h := (div_lt_iff₀ hL).mp (show ((b n).val:ℝ)/(L n:ℝ) < 1/2 from hn)
    exact_mod_cast (show 2*((b n).val:ℝ) < (L n:ℝ) by linarith only [h])
  have hDouble : ∀ᶠ n in atTop, (b₂ n).val = 2*(b n).val :=
    hShort.mono fun n hn ↦ doubleRingArc_val_eq_of_lt (b n) hn
  have hb₂ (n : ℕ) : 0 < (b₂ n).val := doubleRingArc_pos (b n) (hb n)
  have hBlock₂ : Tendsto (fun n ↦ (b₂ n).val) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hBlock
    filter_upwards [hDouble] with n hn
    rw [hn]
    omega
  have hRate₂ : Tendsto (fun n ↦ ((b₂ n).val:ℝ)/W n) atTop (𝓝 0) := by
    have h := hRate.const_mul (2:ℝ)
    rw [mul_zero] at h
    refine squeeze_zero (fun n ↦ by positivity [hW n]) (fun n ↦ ?_) h
    have hB : (b₂ n).val ≤ 2*(b n).val := min_le_left _ _
    have hB' : ((b₂ n).val:ℝ) ≤ 2*((b n).val:ℝ) := by exact_mod_cast hB
    refine (div_le_div_of_nonneg_right hB' (hW n).le).trans_eq ?_
    change (2*((b n).val:ℝ))/W n =
      2*(((b n).val:ℝ)/W n)
    ring
  have hSite₂ : Tendsto (fun n ↦ (blockCoordinate (j n):UnitAddCircle)) atTop (𝓝 u) := by
    have hNeg := hFrac.neg
    rw [neg_zero] at hNeg
    have h : Tendsto (fun n ↦ ((-(((b n).val:ℝ)/(L n:ℝ))):UnitAddCircle))
        atTop (𝓝 (((0:ℝ):UnitAddCircle))) :=
      ((AddCircle.continuous_mk' (1:ℝ)).tendsto (0:ℝ)).comp hNeg
    rw [AddCircle.coe_zero] at h
    have hT := hSite.add h
    rw [add_zero] at hT
    refine hT.congr fun n ↦ ?_
    exact (coe_blockCoordinate_sub_eq_mesoscopicTime (i n) (b n)).symm
  have h := tendsto_circleRingMesoscopicMassJointLaw_of_profileLimit
    m k hk hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left
    b₂ hb₂ hBlock₂ hRate₂ hQ j u hSite₂
  have hSplit := (ProbabilityMeasure.continuous_map continuous_circleMassZoomSplit).continuousAt.tendsto.comp h
  rw [map_circleMassZoomSplit_limitLaw] at hSplit
  refine hSplit.congr' (hDouble.mono fun n hn ↦ ?_)
  change (circleRingMesoscopicMassJointLaw
    ((ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)).map ringPeriodicPath)
    (W n) (b₂ n) (blockCoordinate (j n):UnitAddCircle)).map circleMassZoomSplit = _
  rw [show (blockCoordinate (j n):UnitAddCircle) =
    (blockCoordinate (i n):UnitAddCircle)+((-(quadraticRingSiteTime (b n):ℝ)):UnitAddCircle) from
      coe_blockCoordinate_sub_eq_mesoscopicTime (i n) (b n)]
  exact circleRingMesoscopicMassJointLaw_map_midpoint _ _ (hW n) (b n) (b₂ n) (hb n) hn _

end NHBandPoisson
