module

public import NHBandPoisson.PoissonDirectionSlice
public import NHBandPoisson.SpectralRotation

/-! A deterministic shift increases the Gaussian second moment of the
determinant in the pin chart. We remove one shifted row at a time by
pairing the two signs of its centered part. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace NHBandPoisson

namespace PoissonShortDirection

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

def reflectRow (i : I) (Z : Matrix I J ℂ) : Matrix I J ℂ :=
  fun k ↦ if k = i then -Z k else Z k

theorem gaussian_reflectRow (i : I) (σ : ℝ≥0) :
    MeasurePreserving (reflectRow (J:=J) i) (circularGaussianRowArrayLaw I J σ)
      (circularGaussianRowArrayLaw I J σ) := by
  have hneg : MeasurePreserving (fun z : ℂ ↦ -z) (circularGaussian σ) (circularGaussian σ) :=
    ⟨measurable_id.neg,by simpa using circularGaussian_map_mul_unit σ (-1) (by simp)⟩
  let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
  let R (k : I) (v : J → ℂ) := if k = i then -v else v
  have hR (k : I) : MeasurePreserving (R k) μ μ := by
    by_cases hk : k = i
    · simp only [R,hk,ite_true]
      exact measurePreserving_pi _ _ (fun _ : J ↦ hneg)
    · simp only [R,hk,ite_false]
      exact MeasurePreserving.id μ
  exact measurePreserving_pi _ _ hR

def detMass (A : Matrix I I ℂ) := ENNReal.ofReal (‖A.det‖^2)

theorem detMass_row (i : I) (Y A : Matrix I I ℂ) :
    detMass (Y + A.updateRow i 0) + detMass (Y + A.updateRow i 0) ≤
      detMass (Y+A) + detMass (reflectRow i Y + A) := by
  let D := Y+A
  have he : Y + A.updateRow i 0 = D.updateRow i (Y i) := by
    ext k l
    by_cases hk : k = i <;> simp [Matrix.updateRow_apply,hk,D]
  have hp : (Y+A).det = (D.updateRow i (Y i)).det + (D.updateRow i (A i)).det := by
    rw [← Matrix.det_updateRow_add]
    exact congrArg Matrix.det (D.updateRow_eq_self i).symm
  have hm : (reflectRow i Y + A).det =
      -(D.updateRow i (Y i)).det + (D.updateRow i (A i)).det := by
    have ha : reflectRow i Y + A = D.updateRow i (-Y i + A i) := by
      ext k l
      by_cases hk : k = i <;> simp [Matrix.updateRow_apply,reflectRow,hk,D]
    rw [ha,Matrix.det_updateRow_add,← neg_one_smul ℂ (Y i),Matrix.det_updateRow_smul,neg_one_mul]
  unfold detMass
  rw [he,hp,hm,← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  generalize (D.updateRow i (Y i)).det = u
  generalize (D.updateRow i (A i)).det = v
  rw [neg_add_eq_sub, norm_sub_rev, parallelogram_law_with_norm ℂ]
  linarith [sq_nonneg ‖v‖]

/-- For any continuous matrix-valued function respecting row signs, the
second moment of its determinant is minimized at the zero shift. -/
theorem detMass_integral (σ : ℝ≥0) (T : Matrix I J ℂ → Matrix I I ℂ) (hT : Continuous T)
    (hR : ∀ i Z, T (reflectRow i Z) = reflectRow i (T Z)) (A : Matrix I I ℂ) :
    (∫⁻ Z, detMass (T Z) ∂circularGaussianRowArrayLaw I J σ) ≤
      ∫⁻ Z, detMass (T Z + A) ∂circularGaussianRowArrayLaw I J σ := by
  let μ := circularGaussianRowArrayLaw I J σ
  let g (B : Matrix I I ℂ) (Z : Matrix I J ℂ) := detMass (T Z + B)
  have hg (B) : Measurable (g B) :=
    (((hT.add continuous_const).matrix_det.norm.measurable).pow_const 2).ennreal_ofReal
  let H (B : Matrix I I ℂ) := ∫⁻ Z, g B Z ∂μ
  have hstep (B : Matrix I I ℂ) (i : I) : H (B.updateRow i 0) ≤ H B := by
    apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp
    rw [two_mul,two_mul]
    calc
      _ ≤ H B + ∫⁻ Z, g B (reflectRow i Z) ∂μ := by
        unfold H
        rw [← lintegral_add_left (hg _),← lintegral_add_left (hg _)]
        refine lintegral_mono fun Z ↦ ?_
        unfold g
        rw [hR]
        exact detMass_row i (T Z) B
      _ = _ := congrArg (H B + ·) ((gaussian_reflectRow i σ).lintegral_comp (hg B))
  have h (s : Finset I) : ∀ B : Matrix I I ℂ, (∀ i ∉ s, B i = 0) → H 0 ≤ H B := by
    induction s using Finset.induction_on with
    | empty =>
      intro B hB
      rw [show B = 0 from funext (fun i ↦ hB i (Finset.notMem_empty _))]
    | @insert i s _ ih =>
      intro B hB
      refine (ih (B.updateRow i 0) ?_).trans (hstep B i)
      intro k hk
      by_cases he : k = i
      · subst k
        exact Matrix.updateRow_self
      · rw [Matrix.updateRow_ne he]
        exact hB k (by simp [he,hk])
  simpa only [H,g,μ,add_zero] using h Finset.univ A (by simp)

end PoissonShortDirection

end NHBandPoisson
