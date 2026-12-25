module

public import NHBandPoisson.OpenKernelChartLaw

/-! The fixed-parameter open kernel law as a density in its free coordinates. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The solved-diagonal area weight for given exterior entries. -/
noncomputable def openKernelChartWeight (z : ℂ) (i : Site W ℓ)
    (b : OpenKernelOtherEntry i → ℂ) (x : DeletedSite i → ℂ) : ℝ≥0∞ :=
  let O := assembleOpenKernelOther i b
  let d := fixedKernelDiagonal O z i x
  ENNReal.ofReal (‖(fixedKernelMinor O z i d).det‖ ^ 2 / (∏ j, ‖x j‖ ^ 2)) *
    fixedKernelDiagonalDensity i d

/-- The assembled matrix at the solved diagonal. -/
noncomputable def openKernelMatrixAtChart (z : ℂ) (i : Site W ℓ)
    (b : OpenKernelOtherEntry i → ℂ) (x : DeletedSite i → ℂ) : BandMatrix W ℓ :=
  assembleOpenKernelSplit i (fixedKernelDiagonal (assembleOpenKernelOther i b) z i x,b)

theorem measurable_openKernelDiagonal_joint (z : ℂ) (i : Site W ℓ) :
    Measurable (fun p : (OpenKernelOtherEntry i → ℂ) × (DeletedSite i → ℂ) ↦
      fixedKernelDiagonal (assembleOpenKernelOther i p.1) z i p.2) := by
  let P := (OpenKernelOtherEntry i → ℂ) × (DeletedSite i → ℂ)
  let O (p : P) := assembleOpenKernelOther i p.1
  have hO : Continuous O := (continuous_assembleOpenKernelOther i).comp continuous_fst
  have hB : Continuous (fun p ↦ principalMinor (O p) i) :=
    hO.matrix_submatrix Subtype.val Subtype.val
  have hV : Continuous (fun p : P ↦ principalMinor (O p) i *ᵥ p.2) :=
    hB.matrix_mulVec continuous_snd
  apply measurable_pi_iff.mpr
  intro j
  have hN : Measurable (fun p : P ↦ (principalMinor (O p) i *ᵥ p.2) j + O p j.val i) :=
    ((continuous_apply j).comp hV).measurable.add (hO.matrix_elem _ _).measurable
  exact measurable_const.sub (hN.div ((measurable_pi_apply j).comp measurable_snd))

theorem measurable_openKernelMatrixAtChart (z : ℂ) (i : Site W ℓ) :
    Measurable (fun p : (OpenKernelOtherEntry i → ℂ) × (DeletedSite i → ℂ) ↦
      openKernelMatrixAtChart z i p.1 p.2) :=
  (continuous_assembleOpenKernelSplit i).measurable.comp
    ((measurable_openKernelDiagonal_joint z i).prodMk measurable_fst)

theorem measurable_openKernelChartWeight (z : ℂ) (i : Site W ℓ) :
    Measurable (fun p : (OpenKernelOtherEntry i → ℂ) × (DeletedSite i → ℂ) ↦
      openKernelChartWeight z i p.1 p.2) := by
  let P := (OpenKernelOtherEntry i → ℂ) × (DeletedSite i → ℂ)
  let D (p : P) := fixedKernelDiagonal (assembleOpenKernelOther i p.1) z i p.2
  let O (p : P) := assembleOpenKernelOther i p.1
  have hD : Measurable D := measurable_openKernelDiagonal_joint z i
  have hO : Continuous O := (continuous_assembleOpenKernelOther i).comp continuous_fst
  have hPM : Measurable (fun p : P ↦ fixedKernelMinor (O p) z i (D p)) := by
    apply Measurable.of_eval_matrix
    intro r s
    by_cases h : r = s
    · subst s
      simp only [fixedKernelMinor, Matrix.add_apply, Matrix.diagonal_apply_eq]
      exact (hO.matrix_elem r.val r.val).measurable.add ((hD.eval (a := r)).sub_const z)
    · simp only [fixedKernelMinor, Matrix.add_apply, Matrix.diagonal_apply_ne _ h, add_zero]
      exact (hO.matrix_elem r.val s.val).measurable
  have hDet : Measurable (fun p : P ↦ ‖(fixedKernelMinor (O p) z i (D p)).det‖ ^ 2) :=
    ((continuous_id.matrix_det.measurable.comp hPM).norm.pow_const 2)
  have hNorm : Measurable (fun p : P ↦ ∏ j, ‖p.2 j‖ ^ 2) :=
    Finset.measurable_fun_prod _ fun j _ ↦ ((measurable_pi_apply j).comp measurable_snd).norm.pow_const 2
  exact (ENNReal.measurable_ofReal.comp (hDet.div hNorm)).mul
    ((measurable_fixedKernelDiagonalDensity i).comp hD)

theorem openKernelChartWeight_eq_zero_of_not_mem (z : ℂ) (i : Site W ℓ)
    (b : OpenKernelOtherEntry i → ℂ) (x : DeletedSite i → ℂ)
    (hx : x ∉ fixedKernelChartDomain (assembleOpenKernelOther i b) z i) :
    openKernelChartWeight z i b x = 0 := by
  by_cases hn : ∀ j, x j ≠ 0
  · have hd : (fixedKernelMinor (assembleOpenKernelOther i b) z i
        (fixedKernelDiagonal (assembleOpenKernelOther i b) z i x)).det = 0 :=
      not_ne_iff.mp fun he ↦ hx ⟨hn,he⟩
    simp [openKernelChartWeight, hd]
  · obtain ⟨j,hj⟩ := not_forall.mp hn
    have he : x j = 0 := not_ne_iff.mp hj
    have hprod : (∏ k, ‖x k‖ ^ 2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [he])
    simp [openKernelChartWeight, hprod]

/-- Integrate a mark of the open kernel over its free coordinates, with
the solved-diagonal weight averaged over the independent remaining box entries. -/
theorem lintegral_openPinnedKernel_chartDensity {n : ℕ} (hW : 0 < W) (z : ℂ) (a : Fin W)
    {H : BandMatrix W (n+1) × (DeletedSite ((Fin.last n,a) : Site W (n+1)) → ℂ) → ℝ≥0∞}
    (hH : Measurable H) :
    let i : Site W (n+1) := (Fin.last n,a)
    (∫⁻ A, H (A,pinnedKernelFreeCoordinates A z i) ∂openMatrixLaw W (n+1)) =
      ∫⁻ x, ∫⁻ b, openKernelChartWeight z i b x * H (openKernelMatrixAtChart z i b x,x)
        ∂Measure.pi (fun _ : OpenKernelOtherEntry i ↦ entryLaw W) := by
  let i : Site W (n+1) := (Fin.last n,a)
  let P := (OpenKernelOtherEntry i → ℂ) × (DeletedSite i → ℂ)
  let ν := Measure.pi (fun _ : OpenKernelOtherEntry i ↦ entryLaw W)
  let G (p : P) := openKernelChartWeight z i p.1 p.2 * H (openKernelMatrixAtChart z i p.1 p.2,p.2)
  have hG : Measurable G := (measurable_openKernelChartWeight z i).mul
    (hH.comp ((measurable_openKernelMatrixAtChart z i).prodMk measurable_snd))
  refine (lintegral_openPinnedKernel_chart hW z a hH).trans ?_
  simp_rw [← mul_assoc]
  change (∫⁻ b, (∫⁻ x in fixedKernelChartDomain (assembleOpenKernelOther i b) z i,
    G (b,x)) ∂ν) = _
  have hEq (b : OpenKernelOtherEntry i → ℂ) :
      (∫⁻ x in fixedKernelChartDomain (assembleOpenKernelOther i b) z i, G (b,x)) =
        ∫⁻ x, G (b,x) := by
    let S := fixedKernelChartDomain (assembleOpenKernelOther i b) z i
    rw [← lintegral_indicator (measurableSet_fixedKernelChartDomain _ z i)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ S
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx]
      dsimp only [G]
      rw [openKernelChartWeight_eq_zero_of_not_mem _ _ _ _ hx, zero_mul]
  simp_rw [hEq]
  exact lintegral_lintegral_swap (f := fun b x ↦ G (b,x)) hG.aemeasurable

end NHBandPoisson
