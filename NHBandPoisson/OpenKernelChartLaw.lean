module

public import NHBandPoisson.OpenKernelDiagonalSplit
public import NHBandPoisson.FixedKernelChartMeasure
public import NHBandPoisson.GaussianRowSpectralChart

/-! Apply the fixed-parameter kernel chart to the full open Gaussian ensemble. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def pinnedKernelFreeCoordinates (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    DeletedSite i → ℂ :=
  fun j ↦ pinnedRowCandidate A z i j.val

theorem measurable_pinnedKernelFreeCoordinates (z : ℂ) (i : Site W ℓ) :
    Measurable (fun A : BandMatrix W ℓ ↦ pinnedKernelFreeCoordinates A z i) := by
  have h : Measurable (fun A : BandMatrix W ℓ ↦ (A,z)) := measurable_id.prodMk measurable_const
  have hK : Measurable (fun A : BandMatrix W ℓ ↦ pinnedRowCandidate A z i) := by
    change Measurable ((fun p : BandMatrix W ℓ × ℂ ↦ pinnedRowCandidate p.1 p.2 i) ∘
      fun A : BandMatrix W ℓ ↦ (A,z))
    exact (measurable_pinnedRowCandidate_joint i).comp h
  exact measurable_pi_iff.mpr fun j ↦ hK.eval (a := j.val)

theorem pinnedKernelFreeCoordinates_assembleOpenKernelSplit (z : ℂ) (i : Site W ℓ)
    (d : DeletedSite i → ℂ) (b : OpenKernelOtherEntry i → ℂ) :
    pinnedKernelFreeCoordinates (assembleOpenKernelSplit i (d,b)) z i =
      fixedKernelFreeVector (assembleOpenKernelOther i b) z i d := by
  funext j
  exact (fixedKernelFreeVector_eq_pinnedRowCandidate _ z i d j).symm

theorem ae_openKernelSplit_goodDiagonals {n : ℕ} (hW : 0 < W) (z : ℂ) (a : Fin W) :
    let i : Site W (n+1) := (Fin.last n,a)
    ∀ᵐ b ∂Measure.pi (fun _ : OpenKernelOtherEntry i ↦ entryLaw W),
      ∀ᵐ d ∂Measure.pi (fun _ : DeletedSite i ↦ entryLaw W),
        d ∈ fixedKernelGoodDiagonals (assembleOpenKernelOther i b) z i := by
  let i : Site W (n+1) := (Fin.last n,a)
  let A := assembleOpenKernelSplit i
  let S := {M : BandMatrix W (n+1) | (principalMinor (shiftedBandMatrix M z) i).det ≠ 0 ∧
    ∀ j : DeletedSite i, pinnedKernelFreeCoordinates M z i j ≠ 0}
  have hS : MeasurableSet S := by
    have hB : Continuous (fun M : BandMatrix W (n+1) ↦ (principalMinor (shiftedBandMatrix M z) i).det) :=
      ((continuous_shiftedBandMatrix z).matrix_submatrix Subtype.val Subtype.val).matrix_det
    have hP : MeasurableSet {M : BandMatrix W (n+1) | ∀ j : DeletedSite i, pinnedKernelFreeCoordinates M z i j ≠ 0} := by
      rw [show {M : BandMatrix W (n+1) | ∀ j : DeletedSite i, pinnedKernelFreeCoordinates M z i j ≠ 0} =
        ⋂ j : DeletedSite i, {M : BandMatrix W (n+1) | pinnedKernelFreeCoordinates M z i j ≠ 0} by ext M; simp]
      exact MeasurableSet.iInter fun j ↦ (measurableSet_singleton (0 : ℂ)).compl.preimage
        ((measurable_pinnedKernelFreeCoordinates z i).eval (a := j))
    exact ((measurableSet_singleton (0 : ℂ)).compl.preimage hB.measurable).inter hP
  have hG : ∀ᵐ M ∂openMatrixLaw W (n+1), M ∈ S := by
    filter_upwards [ae_openShiftedPrincipalMinor_ne_zero hW z i, ae_openPinnedRowCandidate_coords_ne_zero hW z a] with M hB hC
    exact ⟨hB,fun j ↦ hC j.val⟩
  rw [openMatrixLaw_eq_map_openKernelSplit i] at hG
  have hM := (continuous_assembleOpenKernelSplit i).measurable
  have hp := (ae_map_iff hM.aemeasurable hS).mp hG
  have hpre : MeasurableSet {p : (DeletedSite i → ℂ) × (OpenKernelOtherEntry i → ℂ) |
      A (p.1,p.2) ∈ S} := hS.preimage hM
  have hswap := (Measure.ae_ae_comm (p := fun d b ↦ A (d,b) ∈ S) hpre).mp
    (Measure.ae_ae_of_ae_prod hp)
  filter_upwards [hswap] with b hb
  filter_upwards [hb] with d hd
  change A (d,b) ∈ S at hd
  refine ⟨?_,?_⟩
  · rw [fixedKernelMinor_eq_shiftedPrincipalMinor]
    exact hd.1
  · intro j
    have he : fixedKernelFreeVector (assembleOpenKernelOther i b) z i d j =
        pinnedKernelFreeCoordinates (A (d,b)) z i j := by
      rw [pinnedKernelFreeCoordinates_assembleOpenKernelSplit]
    rw [he]
    exact hd.2 j

set_option maxHeartbeats 850000 in
/-- Exact Gaussian area formula for the pinned open-chain kernel line,
tested against any nonnegative measurable mark of the matrix and line. -/
theorem lintegral_openPinnedKernel_chart {n : ℕ} (hW : 0 < W) (z : ℂ) (a : Fin W)
    {H : BandMatrix W (n+1) × (DeletedSite ((Fin.last n,a) : Site W (n+1)) → ℂ) → ℝ≥0∞}
    (hH : Measurable H) :
    let i : Site W (n+1) := (Fin.last n,a)
    (∫⁻ A, H (A,pinnedKernelFreeCoordinates A z i) ∂openMatrixLaw W (n+1)) =
      ∫⁻ b, (∫⁻ x in fixedKernelChartDomain (assembleOpenKernelOther i b) z i,
        let O := assembleOpenKernelOther i b
        let d := fixedKernelDiagonal O z i x
        ENNReal.ofReal (‖(fixedKernelMinor O z i d).det‖ ^ 2 / (∏ j, ‖x j‖ ^ 2)) *
          (fixedKernelDiagonalDensity i d * H (assembleOpenKernelSplit i (d,b),x)))
        ∂Measure.pi (fun _ : OpenKernelOtherEntry i ↦ entryLaw W) := by
  let i : Site W (n+1) := (Fin.last n,a)
  let V := DeletedSite i → ℂ
  let Y := OpenKernelOtherEntry i → ℂ
  let μ := Measure.pi (fun _ : DeletedSite i ↦ entryLaw W)
  let ν := Measure.pi (fun _ : OpenKernelOtherEntry i ↦ entryLaw W)
  let F (A : BandMatrix W (n+1)) := H (A,pinnedKernelFreeCoordinates A z i)
  let G (p : V × Y) := F (assembleOpenKernelSplit i p)
  have hF : Measurable F := hH.comp (measurable_id.prodMk (measurable_pinnedKernelFreeCoordinates z i))
  have hm := (continuous_assembleOpenKernelSplit i).measurable
  have hG : Measurable G := hF.comp hm
  change (∫⁻ M, F M ∂openMatrixLaw W (n+1)) = _
  rw [openMatrixLaw_eq_map_openKernelSplit i, lintegral_map hF hm]
  change (∫⁻ p, G p ∂μ.prod ν) = _
  rw [lintegral_prod _ hG.aemeasurable]
  rw [lintegral_lintegral_swap (f := fun d b ↦ G (d,b)) hG.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_openKernelSplit_goodDiagonals hW z a] with b hb
  let O := assembleOpenKernelOther i b
  let M (p : V × V) := H (assembleOpenKernelSplit i (p.1,b),p.2)
  have hB : Measurable (fun p : V × V ↦ assembleOpenKernelSplit i (p.1,b)) :=
    hm.comp (measurable_fst.prodMk measurable_const)
  have hM : Measurable M := hH.comp (hB.prodMk measurable_snd)
  have hEq (d : V) : G (d,b) = M (d,fixedKernelFreeVector O z i d) := by
    unfold G F M O
    rw [pinnedKernelFreeCoordinates_assembleOpenKernelSplit]
  rw [lintegral_congr hEq]
  have hre : μ.restrict (fixedKernelGoodDiagonals O z i) = μ := restrict_eq_self_of_ae_mem hb
  rw [← hre]
  exact lintegral_fixedKernelFreeVector_changeOfVariables hW O z i hM

end NHBandPoisson
