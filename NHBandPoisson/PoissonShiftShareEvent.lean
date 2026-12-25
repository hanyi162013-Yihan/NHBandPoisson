module

public import NHBandPoisson.PoissonShiftBetaTail
public import NHBandPoisson.GrowingDensityKernelDiskReadout

/-! Transfer the exponential share tail to the actual matrix law by
normalizing the two branches together. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

def probeMatrixShare {W n : ℕ} (i : Site W n) (z : ℂ) (A : BandMatrix W n) :=
  growingDensityPinShare (pinnedRowCandidate A z i) i

theorem measurable_probeMatrixShare {W n : ℕ} (i : Site W n) (z : ℂ) :
    Measurable (probeMatrixShare i z) := by
  have h := measurable_pinnedRowCandidate_fixedParameter z i
  exact ((h.eval (a := i)).norm.pow_const 2).div ((continuous_blockMass i.1).measurable.comp h)

private theorem probeShare_event (k : ℕ) {n : ℕ} (z : ℂ) (r : Fin (n+1))
    {δ : ℝ} (hδ : 0 < δ) (hq : ‖z‖ ^ 2 ∈ Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k:ℝ)+2)) {S : Set ℝ} (hS : MeasurableSet S) :
    let i : Site (k+2) (n+1) := (r,0)
    gaussianProjectiveChartConstant (Fintype.card (DeletedSite i)) *
      openMatrixLaw (k+2) (n+1) (probeMatrixShare i z ⁻¹' S) =
      growingDensityPinnedJointConstant k r z * ((k+1:ℕ) *
        (probeShareBranchMass k r false (‖z‖^2) S + probeShareBranchMass k r true (‖z‖^2) S)) := by
  intro i
  let F (p : (Fin n → ℝ) × ℝ) := S.indicator (fun _ ↦ (1:ℝ≥0∞)) p.2
  have hF : Measurable F := (measurable_const.indicator hS).comp measurable_snd
  have he := lintegral_growingDensityOpenPinnedKernel_jointWeight k z r hF
  have hGamma : kernelGammaNormalization (k+1) n ≠ ∞ := by
    have hF' : (((k+1).factorial:ℕ):ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (k+1)).ne'
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hF')) (ENNReal.natCast_ne_top _)
  have hc : growingDensityPinnedJointConstant k r z ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hGamma ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hi (y : Fin n → ℝ) :
      (∫⁻ u in Ioo (0:ℝ) 1, growingDensityPinnedJointWeight k r (‖z‖^2) y u * F (y,u)) =
      ∫⁻ u in Ioo (0:ℝ) 1 ∩ S, growingDensityPinnedJointWeight k r (‖z‖^2) y u := by
    rw [inter_comm,← setLIntegral_indicator hS]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ S <;> simp [F,hu]
  have he' : (∫⁻ A, F (openKernelLogMassIncrements (pinnedRowCandidate A z i),
      growingDensityPinShare (pinnedRowCandidate A z i) i) ∂openMatrixLaw (k+2) (n+1)) =
      openMatrixLaw (k+2) (n+1) (probeMatrixShare i z ⁻¹' S) := by
    rw [← setLIntegral_one,← lintegral_indicator ((measurable_probeMatrixShare i z) hS)]
    apply lintegral_congr
    intro A
    by_cases ha : probeMatrixShare i z A ∈ S
    · exact (indicator_of_mem ha _).trans (indicator_of_mem (mem_preimage.mpr ha) (fun _ ↦ (1:ℝ≥0∞))).symm
    · have hb : A ∉ probeMatrixShare i z ⁻¹' S := ha
      exact (indicator_of_notMem ha _).trans (indicator_of_notMem hb _).symm
  dsimp only at he
  rw [he',lintegral_const_mul' _ _ hc] at he
  simp_rw [hi] at he
  rw [probeShare_joint k r hδ hq hWide] at he
  exact he

theorem probeMatrixShare_tail_of_branches (k : ℕ) {n : ℕ} (z : ℂ) (r : Fin (n+1))
    {δ : ℝ} (hδ : 0 < δ) (hq : ‖z‖ ^ 2 ∈ Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k:ℝ)+2)) {U : ℝ} {E : ℝ≥0∞}
    (h : ∀ b, probeShareBranchMass k r b (‖z‖^2) (Ioi U) ≤
      E * probeShareBranchMass k r b (‖z‖^2) univ) :
    openMatrixLaw (k+2) (n+1) {A | U < probeMatrixShare (r,0) z A} ≤ E := by
  have hu := probeShare_event k z r hδ hq hWide MeasurableSet.univ
  simp only [preimage_univ,measure_univ,mul_one] at hu
  let i : Site (k+2) (n+1) := (r,0)
  let m := Fintype.card (DeletedSite i)
  apply (ENNReal.mul_le_mul_iff_right (gaussianProjectiveChartConstant_ne_zero m)
    (gaussianProjectiveChartConstant_ne_top m)).mp
  refine (probeShare_event k z r hδ hq hWide (measurableSet_Ioi (a := U))).le.trans ?_
  refine (mul_le_mul_right (mul_le_mul_right (add_le_add (h false) (h true)) _) _).trans_eq ?_
  rw [← mul_add,hu]
  ac_rfl

end NHBandPoisson

