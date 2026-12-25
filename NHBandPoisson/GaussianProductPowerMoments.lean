module

public import NHBandPoisson.CircularGaussianMoments
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! All finite moments for the scalar Gaussian coordinates, and a
determinant moment computed from moment bounds on its entries. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace NHBandPoisson

theorem memLp_id_circularGaussian (σ p : ℝ≥0) :
    MemLp (fun z : ℂ ↦ z) p (circularGaussian σ) := by
  have hRe : MemLp Complex.re p (circularGaussian σ) :=
    (memLp_id_gaussianReal p).comp_measurePreserving
      ⟨Complex.continuous_re.measurable,circularGaussian_map_re σ⟩
  have hIm : MemLp Complex.im p (circularGaussian σ) :=
    (memLp_id_gaussianReal p).comp_measurePreserving
      ⟨Complex.continuous_im.measurable,circularGaussian_map_im σ⟩
  apply (hRe.norm.add hIm.norm).of_le measurable_id.aestronglyMeasurable
  exact ae_of_all _ (fun z ↦ by
    change ‖z‖≤‖‖z.re‖+‖z.im‖‖
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    simpa only [Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im z)

theorem memLp_eval_circularGaussian_pi {J : Type*} [Fintype J] (σ p : ℝ≥0) (j : J) :
    MemLp (fun x : J → ℂ ↦ x j) p (Measure.pi fun _ ↦ circularGaussian σ) :=
  (memLp_id_circularGaussian σ p).comp_measurePreserving (measurePreserving_eval _ j)

theorem norm_det_le_of_entries_le {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) {C : ℝ} (h : ∀ i j, ‖A i j‖≤C) :
    ‖A.det‖≤(Fintype.card (Equiv.Perm I):ℝ)*C^(Fintype.card I) := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have hTerm (e : Equiv.Perm I) :
      ‖((Equiv.Perm.sign e : ℤ):ℂ)*(∏ i, A (e i) i)‖≤C^(Fintype.card I) := by
    have hs : ‖((Equiv.Perm.sign e : ℤ):ℂ)‖=1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign e) with he | he <;> simp [he]
    simp only [norm_mul,hs,one_mul,norm_prod]
    rw [show C^(Fintype.card I)=(∏ _ : I, C) by simp]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ h _ _)
  exact (Finset.sum_le_sum (fun e _ ↦ hTerm e)).trans_eq (by simp)

theorem integrable_norm_det_pow_of_entry_memLp {I Ω : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (A : Ω → Matrix I I ℂ) (k : ℕ)
    (hMeas : Measurable A) (h : ∀ i j, MemLp (fun x ↦ A x i j) (↑(Fintype.card I*k):ℝ≥0∞) μ) :
    Integrable (fun x ↦ ‖(A x).det‖^k) μ := by
  let E (x : Ω) := ∑ i : I, ∑ j : I, ‖A x i j‖
  have hE : MemLp E (↑(Fintype.card I*k):ℝ≥0∞) μ :=
    memLp_finsetSum _ (fun i _ ↦ memLp_finsetSum _ (fun j _ ↦ (h i j).norm))
  have hE₀ (x : Ω) : 0≤E x :=
    Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))
  let M : ℝ := Fintype.card (Equiv.Perm I)
  have hDom : Integrable (fun x ↦ M^k*‖E x‖^(Fintype.card I*k)) μ :=
    (hE.integrable_norm_pow').const_mul _
  refine hDom.mono' (((continuous_id.matrix_det.measurable.comp hMeas).norm.pow measurable_const)).aestronglyMeasurable ?_
  refine ae_of_all _ (fun x ↦ ?_)
  have hEntry (i j : I) : ‖A x i j‖≤E x :=
    (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)) (Finset.mem_univ i))
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),Real.norm_eq_abs,abs_of_nonneg (hE₀ x),
    pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_det_le_of_entries_le _ hEntry) _

end NHBandPoisson
