module

public import CrossoverArcClosedCoreRestriction
public import CrossoverArcRectangleTraceMass
public import CrossoverArcRimCalibration

/-! Expected rim traces of the lattice pencils with bounded
piecewise constant diagonal profiles. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "A" => AddCircle (1:ℝ)

theorem crossoverArcPartitionRim_subset_closedBalls {q : ℕ} (j : Fin q)
    {r : ℝ} (hr : 0≤r) {x : ℝ} (hx : x∈crossoverArcPartitionInterval j\crossoverArcPartitionCore j r) :
    (x:A)∈closedBall (((j.val:ℝ)/q:ℝ):A) (2*r) ∪
      closedBall ((((j.val:ℝ)+1)/q:ℝ):A) (2*r) := by
  let a := (j.val:ℝ)/q
  let b := ((j.val:ℝ)+1)/q
  obtain ⟨ha,hb,_⟩ := crossoverArcPartitionInterval_bounds j
  have hx₀ := crossoverArcPartitionInterval_subset j hx.1
  have hx₁ : a≤x ∧ x<b := hx.1
  have ha₀ : a∈Icc (0:ℝ) 1 := ⟨ha,hx₁.1.trans hx₀.2.le⟩
  have hb₀ : b∈Icc (0:ℝ) 1 := ⟨hx₀.1.trans hx₁.2.le,hb⟩
  by_cases h : x<a+2*r
  · left
    rw [mem_closedBall,dist_unitAddCircle_coe_eq_of_mem_unitInterval x a ⟨hx₀.1,hx₀.2.le⟩ ha₀]
    rw [abs_of_nonneg (sub_nonneg.mpr hx₁.1)]
    exact (min_le_left _ _).trans (by linarith only [h])
  · right
    have h' : b-2*r<x := lt_of_not_ge fun hx' ↦ hx.2 ⟨le_of_not_gt h,hx'⟩
    rw [mem_closedBall,dist_unitAddCircle_coe_eq_of_mem_unitInterval x b ⟨hx₀.1,hx₀.2.le⟩ hb₀]
    rw [abs_of_nonpos (sub_nonpos.mpr hx₁.2.le)]
    exact (min_le_left _ _).trans (by linarith only [h'])

theorem crossoverArcSampledSupport_sdiff {W L : ℕ} (S R : Set ℝ) :
    crossoverArcSampledSupport W L (S\R)=
      crossoverArcSampledSupport W L S \ crossoverArcSampledSupport W L R := by
  ext i
  simp only [Finset.mem_sdiff,mem_crossoverArcSampledSupport,Set.mem_sdiff]

set_option linter.unusedVariables false in
theorem exists_eventually_crossoverArcPartitionRim_rectangleTraceMass
    (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁≤a₂) (hb : b₁≤b₂) :
    ∃ M c C : ℝ, 0≤M ∧ 0<c ∧ 0≤C ∧
      ∀ {τ : ℝ} (hτ : 0<τ) (hT : 2≤3*τ/2) (l k : ℕ→ℕ)
        (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
        (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
        {q : ℕ} (j : Fin q) {r K δ : ℝ} (hr : 0<r) (hr₁ : r≤1/2)
        (hFit : 4*r<1/(q:ℝ)) (hK : 0≤K) (hδ : 0<δ)
        (S : Set ℝ) (Sₙ Rₙ : ℕ→Set ℝ) (hS : MeasurableSet S) (hFS : (frontier S).Countable)
        (hDS : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n)
          (crossoverArcStepMark (Sₙ n)) (crossoverArcStepMark S)) atTop (𝓝 0))
        (hDR : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n)
          (crossoverArcStepMark (Rₙ n))
          (crossoverArcStepMark (crossoverArcPartitionInterval j\crossoverArcPartitionCore j r)))
          atTop (𝓝 0)),
        ∀ᶠ n in atTop,∀ h : Fin (l n+1)→ℂ,(∀ i,‖h i‖≤K) →
          let U := crossoverArcSampledSupport (1+k n) (l n+1) (Sₙ n)
          let R := crossoverArcSampledSupport (1+k n) (l n+1) (Rₙ n)
          let H (i : Site (1+k n) (l n+1)) := h i.1
          let ε : ℂ := (crossoverArcIntervalMicroscopicScale (l n) (k n) : ℂ)
          let f := (planarClosedRectangle a₁ a₂ b₁ b₂).indicator (fun _ ↦ (1:ℂ))
          (∫⁻ X,‖crossoverArcEndpointTrace U X H (crossoverArcSiteIndicator R) ε f‖ₑ
            ∂matrixLaw (1+k n) (l n+1))≤
            ENNReal.ofReal (M*(Real.pi⁻¹*(16*r+C*Real.exp (-c*(3*τ/2)*r))+δ)) := by
  obtain ⟨D,M,hD,hM,hTrace⟩ :=
    exists_crossoverArcEndpointTrace_rectangleMass_of_marked_bound a₁ a₂ b₁ b₂ ha hb
  obtain ⟨c,C,hc,hC,hCal⟩ := exists_eventually_crossoverArcCenterMarkedBorderProduct_rim_le
  refine ⟨M,c,C,hM,hc,hC,?_⟩
  intro τ hτ hT l k hl hk hLen hRatio q j r K δ hr hr₁ hFit hK hδ S Sₙ Rₙ hS hFS hDS hDR
  let R := crossoverArcPartitionInterval j\crossoverArcPartitionCore j r
  have hR : MeasurableSet R := measurableSet_Ico.diff measurableSet_Icc
  have hFR := countable_frontier_crossoverArc_sdiff (frontier_crossoverArcPartitionInterval_countable j)
    (frontier_crossoverArcPartitionCore_countable j hFit)
  let p : A := ((j.val:ℝ)/q:ℝ)
  let q' : A := (((j.val:ℝ)+1)/q:ℝ)
  have hSupp (x : A) (hx : x∉closedBall p (2*r) ∪ closedBall q' (2*r)) :
      crossoverArcStepMark R (crossoverRankOneMarkTime x)=0 := by
    apply indicator_of_notMem
    intro ht
    have h := crossoverArcPartitionRim_subset_closedBalls j hr.le ht
    rw [crossoverRankOneMarkTime_coe_circle] at h
    exact hx h
  have hMoment := hCal hτ hT l k hl hk hLen hRatio (crossoverArcStepMark S) (crossoverArcStepMark R)
    (measurable_crossoverArcStepMark hS) (measurable_crossoverArcStepMark hR)
    (norm_crossoverArcStepMark_le_one S) (norm_crossoverArcStepMark_le_one R)
    (ae_continuousAt_crossoverArcStepMark hFS) (ae_continuousAt_crossoverArcStepMark hFR)
    (fun n ↦ crossoverArcStepMark (Sₙ n)) (fun n ↦ crossoverArcStepMark (Rₙ n))
    (fun n ↦ norm_crossoverArcStepMark_le_one (Sₙ n)) (fun n ↦ norm_crossoverArcStepMark_le_one (Rₙ n))
    hDS hDR hr hr₁ p q' hSupp (add_nonneg hD hK) hδ
  filter_upwards [hMoment] with n hn h hh
  have he := hTrace (crossoverArcSampledSupport (1+k n) (l n+1) (Sₙ n))
    h hK hh (crossoverArcStepMark (Rₙ n)) (crossoverArcStepMark (Sₙ n))
    (norm_crossoverArcStepMark_le_one _) (fun i ↦ (crossoverArcStepMark_eq_siteIndicator _ i).symm)
    _ ENNReal.ofReal_ne_top hn
  simpa only [crossoverArcStepMark_eq_siteIndicator,ENNReal.ofReal_mul hM] using he

end NHBandPoisson
