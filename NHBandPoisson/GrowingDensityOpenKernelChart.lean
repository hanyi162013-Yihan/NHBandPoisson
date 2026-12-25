module

public import NHBandPoisson.GrowingDensityOpenKernelWitness
public import NHBandPoisson.OpenKernelChartLaw

/-! The fixed-parameter kernel chart with an omitted row at any block. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

private theorem pinnedRowCandidate_ne_zero_iff_cramer (A : BandMatrix W n) (z : ℂ)
    (i : Site W n) (j : DeletedSite i)
    (hB : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0) :
    pinnedRowCandidate A z i j.val ≠ 0 ↔
      (principalMinor (shiftedBandMatrix A z) i).cramer
        (fun k : DeletedSite i ↦ shiftedBandMatrix A z k.val i) j ≠ 0 := by
  let M := shiftedBandMatrix A z
  let B := principalMinor M i
  let c (k : DeletedSite i) := M k.val i
  have he : pinnedRowCandidate A z i j.val = -((B⁻¹ *ᵥ c) j) := by
    change ((Pi.single i 1+extendAtZero i (-(B⁻¹ *ᵥ c))) : BandVector W n) j.val = _
    rw [Pi.add_apply, Pi.single_eq_of_ne j.property, extendAtZero_at_retained, zero_add, Pi.neg_apply]
  rw [he, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    neg_ne_zero, mul_ne_zero_iff, Matrix.cramer_eq_adjugate_mulVec]
  exact and_iff_right (inv_ne_zero hB)

theorem ae_growingDensityOpenPinnedRowCandidate_coords_ne_zero {W n : ℕ}
    (hW : 0 < W) (z : ℂ) (i : Site W n) :
    ∀ᵐ A ∂openMatrixLaw W n, ∀ j, pinnedRowCandidate A z i j ≠ 0 := by
  let : NullSingletonClass (entryLaw W) := entryLaw_nullSingletonClass hW
  have hMinor := ae_openShiftedPrincipalMinor_ne_zero hW z i
  rw [openMatrixLaw, (measurableEmbedding_assembleOpen W n).ae_map_iff] at hMinor ⊢
  rw [ae_all_iff]
  intro j
  by_cases hj : j = i
  · subst j
    exact ae_of_all _ fun _ ↦ by simp
  · let k : DeletedSite i := ⟨j,hj⟩
    let M := symbolicOpenMatrix W n - (MvPolynomial.C z : MvPolynomial (OpenDirectedEntry W n) ℂ) • 1
    let p := (M.submatrix (Subtype.val : DeletedSite i → Site W n) Subtype.val).cramer
      (fun j : DeletedSite i ↦ M j.val i) k
    have hM (x : OpenDirectedEntry W n → ℂ) :
        M.map (MvPolynomial.eval x) = shiftedBandMatrix (assembleOpen x) z := by
      ext r s
      have he := congrArg (fun G : BandMatrix W n ↦ G r s) (symbolicOpenMatrix_map_eval x)
      change MvPolynomial.eval x (symbolicOpenMatrix W n r s) = assembleOpen x r s at he
      simp only [M, shiftedBandMatrix, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, map_sub, map_mul, MvPolynomial.eval_C, he]
      by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs]
    have hEval (x : OpenDirectedEntry W n → ℂ) :
        MvPolynomial.eval x p = (principalMinor (shiftedBandMatrix (assembleOpen x) z) i).cramer
          (fun j : DeletedSite i ↦ shiftedBandMatrix (assembleOpen x) z j.val i) k := by
      unfold p
      rw [Matrix.cramer_apply, Matrix.cramer_apply, RingHom.map_det, RingHom.mapMatrix_apply,
        Matrix.map_updateCol]
      congr 1
      change Matrix.updateCol ((M.map (MvPolynomial.eval x)).submatrix Subtype.val Subtype.val) k
        (fun j : DeletedSite i ↦ (M.map (MvPolynomial.eval x)) j.val i) = _
      rw [hM]
      rfl
    have hp : p ≠ 0 := by
      obtain ⟨x,hx,hv⟩ := exists_growingDensityOpenKernelWitness i z
      have hc := (pinnedRowCandidate_ne_zero_iff_cramer _ z i k hx).mp (by rw [hv]; exact one_ne_zero)
      intro hp0
      rw [← hEval, hp0, map_zero] at hc
      exact hc rfl
    filter_upwards [ae_eval_ne_zero_pi (entryLaw W) p hp,hMinor] with x hx hm
    exact (pinnedRowCandidate_ne_zero_iff_cramer _ z i k hm).mpr (by rwa [← hEval])

theorem ae_growingDensityOpenKernelSplit_goodDiagonals (hW : 0 < W) (z : ℂ) (i : Site W n) :
    ∀ᵐ b ∂Measure.pi (fun _ : OpenKernelOtherEntry i ↦ entryLaw W),
      ∀ᵐ d ∂Measure.pi (fun _ : DeletedSite i ↦ entryLaw W),
        d ∈ fixedKernelGoodDiagonals (assembleOpenKernelOther i b) z i := by
  let A := assembleOpenKernelSplit i
  let S := {M : BandMatrix W n | (principalMinor (shiftedBandMatrix M z) i).det ≠ 0 ∧
    ∀ j : DeletedSite i, pinnedKernelFreeCoordinates M z i j ≠ 0}
  have hS : MeasurableSet S := by
    have hB : Continuous (fun M : BandMatrix W n ↦ (principalMinor (shiftedBandMatrix M z) i).det) :=
      ((continuous_shiftedBandMatrix z).matrix_submatrix Subtype.val Subtype.val).matrix_det
    have hP : MeasurableSet {M : BandMatrix W n | ∀ j : DeletedSite i, pinnedKernelFreeCoordinates M z i j ≠ 0} := by
      rw [show {M : BandMatrix W n | ∀ j : DeletedSite i, pinnedKernelFreeCoordinates M z i j ≠ 0} =
        ⋂ j : DeletedSite i, {M : BandMatrix W n | pinnedKernelFreeCoordinates M z i j ≠ 0} by ext M; simp]
      exact MeasurableSet.iInter fun j ↦ (measurableSet_singleton (0 : ℂ)).compl.preimage
        ((measurable_pinnedKernelFreeCoordinates z i).eval (a := j))
    exact ((measurableSet_singleton (0 : ℂ)).compl.preimage hB.measurable).inter hP
  have hG : ∀ᵐ M ∂openMatrixLaw W n, M ∈ S := by
    filter_upwards [ae_openShiftedPrincipalMinor_ne_zero hW z i, ae_growingDensityOpenPinnedRowCandidate_coords_ne_zero hW z i] with M hB hC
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
theorem lintegral_growingDensityOpenPinnedKernel_chart (hW : 0 < W) (z : ℂ) (i : Site W n)
    {H : BandMatrix W n × (DeletedSite i → ℂ) → ℝ≥0∞}
    (hH : Measurable H) :
      (∫⁻ A, H (A,pinnedKernelFreeCoordinates A z i) ∂openMatrixLaw W n) =
      ∫⁻ b, (∫⁻ x in fixedKernelChartDomain (assembleOpenKernelOther i b) z i,
        let O := assembleOpenKernelOther i b
        let d := fixedKernelDiagonal O z i x
        ENNReal.ofReal (‖(fixedKernelMinor O z i d).det‖ ^ 2 / (∏ j, ‖x j‖ ^ 2)) *
          (fixedKernelDiagonalDensity i d * H (assembleOpenKernelSplit i (d,b),x)))
        ∂Measure.pi (fun _ : OpenKernelOtherEntry i ↦ entryLaw W) := by
  let V := DeletedSite i → ℂ
  let Y := OpenKernelOtherEntry i → ℂ
  let μ := Measure.pi (fun _ : DeletedSite i ↦ entryLaw W)
  let ν := Measure.pi (fun _ : OpenKernelOtherEntry i ↦ entryLaw W)
  let F (A : BandMatrix W n) := H (A,pinnedKernelFreeCoordinates A z i)
  let G (p : V × Y) := F (assembleOpenKernelSplit i p)
  have hF : Measurable F := hH.comp (measurable_id.prodMk (measurable_pinnedKernelFreeCoordinates z i))
  have hm := (continuous_assembleOpenKernelSplit i).measurable
  have hG : Measurable G := hF.comp hm
  change (∫⁻ M, F M ∂openMatrixLaw W n) = _
  rw [openMatrixLaw_eq_map_openKernelSplit i, lintegral_map hF hm]
  change (∫⁻ p, G p ∂μ.prod ν) = _
  rw [lintegral_prod _ hG.aemeasurable]
  rw [lintegral_lintegral_swap (f := fun d b ↦ G (d,b)) hG.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_growingDensityOpenKernelSplit_goodDiagonals hW z i] with b hb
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
