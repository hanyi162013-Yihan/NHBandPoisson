module

public import PeriodicBands.OriginalResolventResampling

/-! # Single-entry approximate integration by parts under the original product law

Only the selected scalar law needs the displayed support bound. The other
original laws, the profile, and the deterministic mean remain arbitrary.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem original_bounded_entry_resolvent_integration
    (laws : ι × ι → RealEntryLaw) (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (D : Matrix ι ι ℂ) (i j : ι) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ᵐ y ∂(laws (i, j)).law, |y| ≤ M) {ξ : ℂ} (hξ : 0 < ξ.im) :
    let R := originalProfileResolvent S D ξ
    let C := (S i j : ℝ) • entryHermitianDirection i j
    ‖(∫ x, ((Real.sqrt (S i j) * x (i, j) : ℝ) : ℂ) • R x ∂originalFlatEntryMeasure laws) +
      (∫ x, R x * C * R x ∂originalFlatEntryMeasure laws)‖ ≤
        12 * M ^ 3 * S i j * Real.sqrt (S i j) / ξ.im ^ 3 := by
  intro R C
  letI : Nonempty ι := ⟨i⟩
  let μ := originalFlatEntryMeasure laws
  let L := laws (i, j)
  let r := Real.sqrt (S i j)
  let E := entryHermitianDirection i j
  let H := fun x : ι × ι → ℝ => hermitization (varianceProfileMatrix S D (Function.update x (i, j) 0))
  let W := fun y : ℝ => (r * y) • E
  let a := fun y : ℝ => ((r * y : ℝ) : ℂ)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hWc : Continuous W := (continuous_const.mul continuous_id).smul continuous_const
  have hW (y : ℝ) : (W y).IsHermitian := by
    exact (hermitization_isHermitian (Matrix.single i j 1)).smul (by simp [IsSelfAdjoint])
  have hac : Continuous a := Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)
  have ha0 : (∫ y, a y ∂L.law) = 0 := by
    dsimp only [a, L]
    rw [integral_complex_ofReal, integral_const_mul, (laws (i, j)).centered, mul_zero, Complex.ofReal_zero]
  have ha : ∀ᵐ y ∂L.law, ‖a y‖ ≤ r * M := by
    filter_upwards [hBound] with y hy
    simpa only [a, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr] using
      mul_le_mul_of_nonneg_left hy hr
  have hb : ∀ᵐ y ∂L.law, ‖W y‖ ≤ 2 * r * M := by
    filter_upwards [ha] with y hy
    calc
      ‖W y‖ = ‖a y‖ * ‖E‖ := by simp only [W, a, norm_smul, Complex.norm_real]
      _ ≤ (r * M) * 2 := mul_le_mul hy (entryHermitianDirection_norm_le i j) (norm_nonneg _) (mul_nonneg hr hM)
      _ = _ := by ring
  have hRc := originalProfileResolvent_continuous S D hξ.ne'
  have hReplace := original_coordinate_resampling_continuous i j
  have he (p : (ι × ι → ℝ) × ℝ) : hermitianResolvent (H p.1 + W p.2) ξ =
      R (Function.update p.1 (i, j) p.2) := by
    rw [← original_hermitization_resampling S D p.1 i j p.2]
    rfl
  have hRm : AEStronglyMeasurable (fun p : (ι × ι → ℝ) × ℝ => hermitianResolvent (H p.1 + W p.2) ξ)
      (μ.prod L.law) := by
    simp_rw [he]
    exact (hRc.comp hReplace).aestronglyMeasurable
  have hRmf (x : ι × ι → ℝ) : AEStronglyMeasurable (fun y => hermitianResolvent (H x + W y) ξ) L.law := by
    have he' (y : ℝ) := he (x, y)
    simp_rw [he']
    exact (hRc.comp (hReplace.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have hh := bounded_resolvent_block_averaged μ L.law H (fun _ => hermitization_isHermitian _)
    W hWc.aestronglyMeasurable hW a hac.aestronglyMeasurable ha0 (mul_nonneg hr hM)
    (by positivity : 0 ≤ 2 * r * M) ha hb hξ hRm hRmf
  have hCov : (∫ y, a y • W y ∂L.law) = C := by
    change (∫ y, ((Real.sqrt (S i j) * y : ℝ) : ℂ) •
      ((Real.sqrt (S i j) * y : ℝ) • entryHermitianDirection i j) ∂(laws (i, j)).law) = _
    rw [original_resampling_covariance, Real.sq_sqrt (hS i j)]
  dsimp only at hh
  rw [hCov] at hh
  simp_rw [he] at hh
  have hMP := original_coordinate_resampling_measurePreserving laws (i, j)
  have hLabel : Continuous (fun x : ι × ι → ℝ => a (x (i, j))) := hac.comp (continuous_apply _)
  have hLeft := integral_comp_measurePreserving hMP (hLabel.smul hRc).aestronglyMeasurable
    (g := fun x => a (x (i, j)) • R x)
  have hLeft' : (∫ p : (ι × ι → ℝ) × ℝ, a p.2 • R (Function.update p.1 (i, j) p.2) ∂μ.prod L.law) =
      ∫ x, a (x (i, j)) • R x ∂μ := by
    simpa only [Function.update_self] using! hLeft
  have hRight := integral_comp_measurePreserving hMP
    ((hRc.mul continuous_const).mul hRc).aestronglyMeasurable (g := fun x => R x * C * R x)
  rw [hLeft', hRight] at hh
  apply hh.trans_eq
  congr 1
  calc
    3 * (r * M) * (2 * r * M) ^ 2 = 12 * M ^ 3 * (r ^ 2) * r := by ring
    _ = _ := by rw [show r ^ 2 = S i j by exact Real.sq_sqrt (hS i j)]

end PeriodicBands
