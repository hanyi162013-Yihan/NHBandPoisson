module

public import NHBandPoisson.RingPartitionWindowPoissonError
public import NHBandPoisson.PoissonUnfoldedRingWindowMean
public import NHBandPoisson.UnfoldedDiskCutComparison

/-! A finite-size error for joint counts in disjoint unfolded disks
from the collar comparison and the finite Gaussian path estimates. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

theorem abs_integral_unfoldedRingWindowCount_sub_area_le {W L : ℕ} (hW : 0<W) (hL : 0<L)
    (z : ℂ) (hν : 0<bulkMeanDensityLimit W z) {B : Set ℂ} {R η : ℝ}
    (hB : MeasurableSet B) (hSub : B⊆closedBall (0:ℂ) R)
    (hρ : ∀ u∈B,|unfoldedRingDensity W L z u-1|≤η) :
    let s := Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z)
    |(∫ A : BandMatrix W L,(scaledBandWindowCount s z B A:ℝ) ∂matrixLaw W L)-
      volume.real B|≤η*volume.real B := by
  intro s
  rw [integral_unfoldedRingWindowCount_eq_density hW hL z hν hB]
  have hCont : Continuous (unfoldedRingDensity W L z) :=
    ((continuous_finiteRingDensity_toReal hW hL).comp
      (continuous_const.add (continuous_id.div_const _))).div_const _
  exact abs_integral_density_sub_area_le hCont hB hSub hρ

namespace OpenPathPartition

variable {I : Type*} [Fintype I]

theorem ringLeafWindowCountGap_disk_eq {W L : ℕ} (P : OpenPathPartition L)
    (s : ℝ) (z u : ℂ) (r : ℝ) :
    P.ringLeafWindowCountGap W s z (ball u r)=
      ∫ A : BandMatrix W L,
        |configurationDiskCount (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) u r-
          configurationDiskCount (P.unfoldedRingLeafEigenvalues s z A) u r| ∂matrixLaw W L := by
  unfold ringLeafWindowCountGap
  congr 1
  funext A
  rw [scaledBandWindowCount_cast_eq_sum,← P.configurationDiskCount_eq_unfoldedRingLeafWindowCountVector
    A s z (fun _ : Unit ↦ u) (fun _ : Unit ↦ r) ()]
  rfl

end OpenPathPartition

set_option maxHeartbeats 1300000 in
/-- Quantitative Poisson count approximation for disjoint disks. The finite
mean-density error enters multiplied by the total area of the disks. -/
theorem exists_ringDiskCountPoisson_rate
    {I : Type*} [Fintype I]
    {δ p R₀ c C D : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hp : 0≤p) (hR₀ : 0<R₀)
    (hc : 0<c) (hC : 0≤C) (hD : 0≤D)
    {M : ℕ} (hOpen : OpenBulkDensityUpper δ C M) (hHits : OpenDiskMultipleHitBound δ D M) :
    ∃ a>0,∃ b>0,∀ {W L k h : ℕ} (P : OpenPathPartition L),
      3≤L → 0<W → 0<k → 0<h → 2*h+2*h<L →
      P.minimumLength k → (∀ l : P.Leaf,P.leafLength l≤2*k) → 2*h≤k → M≤2*h →
      a*(W:ℝ)*Real.log ((W*L:ℕ):ℝ)≤((h-1:ℕ):ℝ) →
      ∀ {z : ℂ},z∈bulk δ → c≤bulkMeanDensityLimit W z →
      ∀ {R : ℝ},0<R →
      let N : ℝ := ((W*L:ℕ):ℝ)
      let s := Real.sqrt (N*bulkMeanDensityLimit W z)
      let q := (W:ℝ)*(k:ℝ)/N
      let area := Real.pi*R^2/c
      let χ := Real.sqrt ((R/Real.sqrt c)*(Real.sqrt (2*q)*Real.log (2*N)))
      R/s≤R₀ → R/s≤δ/8 →
      ∀ (u : I→ℂ) (r : I→ℝ),(∀ i,0≤r i) → (∀ i,‖u i‖+r i≤R) →
        (Pairwise fun i j ↦ Disjoint (ball (u i) (r i)) (ball (u j) (r j))) →
        ∀ {η : ℝ},(∀ v∈ball (0:ℂ) R,|unfoldedRingDensity W L z v-1|≤η) →
        ∀ S : Set (I→ℕ),
        let B := fun i ↦ ball (u i) (r i)
        let V := ∑ i,Real.pi*(r i)^2
        |(scaledBandWindowCountVectorLaw (matrixLaw W L) s z B).real S-
          (planarPoissonWindowCountVectorLaw B).real S|≤
          2*((8*C/c)*V*((h:ℝ)/(k:ℝ))+(Fintype.card I:ℝ)*b*N^(-p))+
          2*(C*area)^2*q+2*D*area*χ+η*V := by
  obtain ⟨a,ha,b,hb,hCut⟩ := exists_unfoldedDisk_cut_comparison_length hδ hδ' hp hR₀ hc hC
  refine ⟨a,ha,b,hb,?_⟩
  intro W L k h P hL hW hk hh hhL hMin hSizes hhK hM hLog z hz hν R hR
    N s q area χ hRsmall hRbulk u r hr hGeom hDis η hρ S B V
  have hL₀ : 0<L := (by decide : 0<3).trans_le hL
  have hN₀ : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL₀
  have hν₀ := hc.trans_le hν
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN₀ hν₀)
  have hsN : c*N≤s^2 := by
    change c*N≤Real.sqrt (N*bulkMeanDensityLimit W z)^2
    rw [Real.sq_sqrt (by positivity),mul_comm c]
    exact mul_le_mul_of_nonneg_left hν hN₀.le
  have hB (i : I) : MeasurableSet (B i) := measurableSet_ball
  have hSub (i : I) : B i⊆ball (0:ℂ) R := by
    intro v hv
    rw [mem_ball,dist_zero_right]
    have hv' : ‖v-u i‖<r i := by simpa only [B,mem_ball,dist_eq_norm] using hv
    calc
      ‖v‖=‖(v-u i)+u i‖ := by rw [sub_add_cancel]
      _≤‖v-u i‖+‖u i‖ := norm_add_le _ _
      _<R := by linarith [hGeom i]
  have hBall : ball z (R/s)⊆bulk (δ/2) := by
    have hBGeo : (‖(0:ℂ)‖+R)/s≤δ/8 := by simpa only [norm_zero,zero_add] using hRbulk
    have hClosed := unfolded_closedBall_subset_bulk hδ hδ' hs hz hBGeo
    simpa only [zero_div,add_zero] using ball_subset_closedBall.trans hClosed
  have hGap (i : I) : P.ringLeafWindowCountGap W s z (B i)≤
      (8*C*Real.pi*(r i)^2/c)*((h:ℝ)/(k:ℝ))+b*N^(-p) := by
    have hRad : r i≤R := (le_add_of_nonneg_left (norm_nonneg _)).trans (hGeom i)
    have hSmall := (div_le_div_of_nonneg_right hRad hs.le).trans hRsmall
    have hBulk := (div_le_div_of_nonneg_right (hGeom i) hs.le).trans hRbulk
    have hN' : c*((L*W:ℕ):ℝ)≤s^2 := by rwa [Nat.mul_comm L W]
    have hLog' : a*(W:ℝ)*Real.log ((L*W:ℕ):ℝ)≤((h-1:ℕ):ℝ) := by rwa [Nat.mul_comm L W]
    have hOne := hCut P hL hW hk hh hhL hMin hhK hLog' hs hN' hz
      (u i) (r i) (hr i) hSmall hBulk (hOpen _ _ hW (by omega)) (hOpen _ _ hW hM)
    rw [Nat.mul_comm L W] at hOne
    change P.ringLeafWindowCountGap W s z (ball (u i) (r i))≤_
    rw [P.ringLeafWindowCountGap_disk_eq]
    exact hOne
  have hGapSum : (∑ i,P.ringLeafWindowCountGap W s z (B i))≤
      (8*C/c)*V*((h:ℝ)/(k:ℝ))+(Fintype.card I:ℝ)*b*N^(-p) := by
    calc
      _≤∑ i,((8*C*Real.pi*(r i)^2/c)*((h:ℝ)/(k:ℝ))+b*N^(-p)) :=
        Finset.sum_le_sum fun i _ ↦ hGap i
      _=_ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        have hh' : (∑ i,(8*C*Real.pi*(r i)^2/c)*((h:ℝ)/(k:ℝ)))=
            (8*C/c)*V*((h:ℝ)/(k:ℝ)) := by
          unfold V
          rw [Finset.mul_sum,Finset.sum_mul]
          exact Finset.sum_congr rfl (fun i _ ↦ by ring)
        rw [hh']
        ring
  let ν (i : I) := (volume (B i)).toNNReal
  have hV (i : I) : volume.real (B i)=Real.pi*(r i)^2 := by
    change (volume (ball (u i) (r i))).toReal=_
    rw [Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (hr i),
      ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
  have hMean : (∑ i,|(∫ A : BandMatrix W L,(scaledBandWindowCount s z (B i) A:ℝ)
      ∂matrixLaw W L)-(ν i:ℝ)|)≤η*V := by
    rw [show η*V=∑ i,η*(Real.pi*(r i)^2) by unfold V; rw [Finset.mul_sum]]
    apply Finset.sum_le_sum
    intro i _
    change |(∫ A : BandMatrix W L,(scaledBandWindowCount s z (B i) A:ℝ) ∂matrixLaw W L)-
      volume.real (B i)|≤_
    rw [← hV i]
    exact abs_integral_unfoldedRingWindowCount_sub_area_le hW hL₀ z hν₀ (hB i)
      ((hSub i).trans ball_subset_closedBall) (fun v hv ↦ hρ v (hSub i hv))
  have h := P.abs_ringWindowCountLaw_sub_targetPoisson_le hc hC hD hOpen hHits hW hL₀
    (hM.trans hhK) hk hMin hSizes hs hsN hR hBall hB hSub hDis ν S
  change |(scaledBandWindowCountVectorLaw (matrixLaw W L) s z B).real S-
    (poissonCountVectorLaw ν).real S|≤
      2*(∑ i,P.ringLeafWindowCountGap W s z (B i))+2*(C*area)^2*q+2*D*area*χ+
      ∑ i,|(∫ A : BandMatrix W L,(scaledBandWindowCount s z (B i) A:ℝ) ∂matrixLaw W L)-(ν i:ℝ)| at h
  change |(scaledBandWindowCountVectorLaw (matrixLaw W L) s z B).real S-
    (poissonCountVectorLaw ν).real S|≤_
  linarith only [h,hGapSum,hMean]

end NHBandPoisson
