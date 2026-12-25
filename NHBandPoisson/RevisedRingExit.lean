module

public import NHBandPoisson.RevisedRingObserved

/-! Reduce the complete ring column estimate to a finite allocation
inequality. Every statement involving the continuous profile or the
Gaussian variables has been discharged. -/

@[expose] public noncomputable section

open Finset MeasureTheory Filter
open scoped ENNReal

namespace NHBandPoisson.RevisedRing

variable {k W m : ℕ} {z : ℂ} {T U H : ℝ}

def CountBound (W k : ℕ) (z : ℂ) (T H : ℝ) : Prop :=
  ∀ a : Fin W, ∀ μ : Fin (k+1) → ℝ, (∀ b, 0<μ b) →
    sumForced a z μ (allocationLoss W z T) ≤ H * (W:ℝ)⁻¹^5 * sumForced a z μ (observed W z 1)

theorem sumForced_mono (a : Fin W) (z : ℂ) (μ : Fin (k+1) → ℝ)
    {F G : Position (k+1) → ℝ} (h : ∀ s, F (μ,forcedCount (s : Finset (Site W (k+1)))) ≤ G (μ,forcedCount s)) :
    sumForced a z μ F ≤ sumForced a z μ G :=
  sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (h s) (forcedWeight_nonneg _ _)

theorem split_point (j : Site (m+2) (k+1)) (hk : 4≤k+1) (hz : ‖z‖ ≤ 1)
    (hH : 0 ≤ H) (hb : CountBound (m+2) k z T H)
    (y : PinnedFreeCoordinates j) (hy : y ∈ pinnedFreeDomain j) :
    let w := ((m+2:ℕ):ℝ)
    let η := columnEta (m+2)
    let μ := normalizedMass (ringFiberVector j y)
    densityWeight z (ringFiberVector j y) *
      ENNReal.ofReal (sumForced j.2 z μ (exceptional (m+2) z (max T U) η)) ≤
    ENNReal.ofReal (H*w⁻¹^5) * fiberObserved j z y +
      5 * (fiberDensity j z y * exitWeight k (U*η) (fiberStep j y)) := by
  intro w η μ
  have hm : ∀ b, 0 < μ b := normalizedMass_pos _
  by_cases hg : fiberStep j y ∈ incrementCube (k+1) (U*η)
  · have hμ (b) : |Real.log (μ (b+1)) - Real.log (μ b)| ≤ max T U * η := by
      unfold μ
      rw [normalized_increment]
      exact (hg b).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    have hsum := (sumForced_mono j.2 z μ
      (F:=exceptional (m+2) z (max T U) η) (G:=allocationLoss (m+2) z T)
      (fun _ ↦ exceptional_split (by omega) hm (le_max_left _ _) hμ)).trans (hb _ μ hm)
    refine le_add_right ((mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hsum)).trans_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity),mul_left_comm]
    rfl
  · have hsum := sumForced_mono j.2 z μ
      (F:=exceptional (m+2) z (max T U) η) (G:=observed (m+2) z 1)
      (fun _ ↦ exceptional_le (by omega) hm)
    rw [exitWeight,Set.indicator_of_mem (Set.mem_compl hg)]
    exact le_add_left ((mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hsum)).trans
      (fiberObserved_bound z j hk hz y hy))

theorem relative_point (hk : 4≤k+1) (hz : ‖z‖ ≤ 1)
    (hη : 0 < columnEta (m+2)) (hH : 0 ≤ H)
    (hb : CountBound (m+2) k z T H) (he : CubeExit (m+2) k z U m) :
    let j : Site (m+2) (k+1) := (0,0)
    let w := ((m+2:ℕ):ℝ)
    columnRingMarked (m+2) (k+1) z =
      (∫⁻ ω, ENNReal.ofReal (fullMark (m+2) z ω) ∂jointMeasure j z) →
    (∫⁻ ω, ENNReal.ofReal (exceptional (m+2) z (max T U) (columnEta (m+2)) ω)
        ∂jointMeasure j z) ≤ ENNReal.ofReal ((H+40*Real.exp 1)*w⁻¹^5) *
          (1+finiteRingDensity (m+2) (k+1) z) := by
  intro j w hm
  have hw : 0<m+2 := by omega
  have hcap : columnRingMarked (m+2) (k+1) z ≤ 1 := by
    refine (boxMarkedDensity_one_le _ hw (Nat.succ_pos _) z).trans ?_
    exact ENNReal.ofReal_le_one.mpr (div_le_self zero_le_one (by linarith [Real.pi_gt_three]))
  let c := ENNReal.ofReal (H*w⁻¹^5)
  let d := ENNReal.ofReal (8*Real.exp 1*w⁻¹^5)
  let I := finiteRingDensity (m+2) (k+1) z
  have hcd : ENNReal.ofReal ((H+40*Real.exp 1)*w⁻¹^5) = c + 5*d := by
    rw [show (H+40*Real.exp 1)*w⁻¹^5=H*w⁻¹^5+5*(8*Real.exp 1*w⁻¹^5) by ring]
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (show (0:ℝ) ≤ 5 by norm_num), ENNReal.ofReal_ofNat]
  rw [hcd,joint_sum j z exceptional_measurable (fun _ h ↦ exceptional_nonneg (by omega) h hη)]
  have hpt := fun y ↦ split_point (U:=U) j hk hz hH hb y
  refine (lintegral_mono_ae ((ae_restrict_mem (measurableSet_pinnedFreeDomain j)).mono hpt)).trans ?_
  have hMeas : Measurable (fun y ↦ c * fiberObserved j z y) :=
    (measurable_fiberObserved j z).const_mul _
  change (∫⁻ y in pinnedFreeDomain j, c * fiberObserved j z y +
    5 * (fiberDensity j z y * exitWeight k (U * columnEta (m+2)) (fiberStep j y))) ≤ _
  rw [lintegral_add_left hMeas, lintegral_const_mul _ (measurable_fiberObserved j z),
    fiberObserved_total j z hw hk hm, lintegral_const_mul' 5 _ (by norm_num), add_mul]
  apply add_le_add
  · exact mul_le_mul' le_rfl ((add_le_add le_rfl hcap).trans_eq (add_comm _ _))
  · rw [mul_assoc]
    exact mul_le_mul' le_rfl ((fiber_exit z hk he).trans (mul_le_mul' le_rfl le_add_self))

def AllocationBound : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∀ A : ℝ, 0<A → ∃ T≥0, ∃ H≥0, ∀ᶠ W : ℕ in atTop,
    ∀ k : ℕ, W≤k+1 → ((k+1:ℕ):ℝ) ≤ A*((W:ℝ)*Real.log (2*(W:ℝ))) →
      ∀ z ∈ bulk δ, CountBound W k z T H

theorem relative_of_allocation (h : AllocationBound) : RelativeMass := by
  intro δ hδ hδ' A hA
  obtain ⟨T,hT,H,hH,ht⟩ := h δ hδ hδ' A hA
  obtain ⟨U,hU,hu⟩ := exists_cube_exit (A:=A) hδ hδ'
  refine ⟨max T U, hT.trans (le_max_left _ _),H+40*Real.exp 1,by positivity,?_⟩
  filter_upwards [ht,hu,large_eventually hδ hT,eventually_ge_atTop 4]
    with W ht hu hw h₄ k hW hk hsize
  have hk' : 4≤k+1 := by omega
  filter_upwards [joint_mark hW hk'] with z hm hz
  obtain ⟨m,rfl⟩ : ∃ m, W=m+2 := ⟨W-2,by omega⟩
  have hnorm : ‖z‖≤1 := by nlinarith only [show ‖z‖^2≤1-δ from hz,hδ]
  exact relative_point hk' hnorm hw.pos hH (ht k hk hsize z hz) (hu m k rfl hk' hsize z hz) hm

theorem ringColumnComparison_of_allocation (h : AllocationBound) : RingColumnComparison :=
  ringColumnComparison_of_exceptional (exceptional_of_relative (relative_of_allocation h))

end NHBandPoisson.RevisedRing
