module

public import NHBandPoisson.FiniteGinibreDetMarginal
public import NHBandPoisson.GinibreHadamardBound
public import NHBandPoisson.WindowFactorialDensities

/-! The normalized finite-rank Ginibre law on ordered points. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Filter
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate Topology

namespace NHBandPoisson

def finiteGinibreDensity (N : ℕ) {k : ℕ} (x : Fin k → ℂ) : ℝ :=
  (finiteGinibreDet N x).re

theorem finiteGinibreKernelMatrix_posSemidef (N : ℕ) {k : ℕ} (x : Fin k → ℂ) :
    (Matrix.of fun i j ↦ finiteGinibreKernel N (x i) (x j)).PosSemidef := by
  rw [← finiteGinibreKernelMatrix N k x]
  unfold ginibreFeatureMatrix
  exact Matrix.posSemidef_sum _ fun j _ ↦ posSemidef_vecMulVec_self_star (ginibreFeature j ∘ x)

theorem finiteGinibreDensity_nonneg (N : ℕ) {k : ℕ} (x : Fin k → ℂ) :
    0 ≤ finiteGinibreDensity N x :=
  (Complex.nonneg_iff.mp (finiteGinibreKernelMatrix_posSemidef N x).det_nonneg).1

theorem continuous_finiteGinibreDensity (N k : ℕ) :
    Continuous (finiteGinibreDensity N (k := k)) := by
  have h : Continuous (fun x : Fin k → ℂ ↦ Matrix.of
      (fun i j ↦ finiteGinibreKernel N (x i) (x j))) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun x : Fin k → ℂ ↦
      ∑ a : Fin N, ginibreFeature a.val (x i) * conj (ginibreFeature a.val (x j)))
    apply continuous_finsetSum
    intro a _
    exact ((continuous_ginibreFeature a.val).comp (continuous_apply i)).mul
      (Complex.continuous_conj.comp ((continuous_ginibreFeature a.val).comp (continuous_apply j)))
  exact Complex.continuous_re.comp h.matrix_det

theorem finiteGinibreDensity_le (N : ℕ) {k : ℕ} (x : Fin k → ℂ) :
    finiteGinibreDensity N x ≤ (Real.pi⁻¹)^k := by
  have h (i : Fin k) : (finiteGinibreKernel N (x i) (x i)).re ≤ Real.pi⁻¹ := by
    let z := x i
    let F (j : ℕ) := (ginibreFeature j z * conj (ginibreFeature j z)).re
    have hs : HasSum F Real.pi⁻¹ := by
      have hh := Complex.reCLM.hasSum (hasSum_ginibreFeature z z)
      change HasSum F (ginibreKernel z z).re at hh
      rw [ginibreKernel_diagonal,← Complex.ofReal_inv,Complex.ofReal_re] at hh
      exact hh
    have he : (finiteGinibreKernel N z z).re = ∑ j ∈ Finset.range N, F j := by
      unfold finiteGinibreKernel
      rw [← Fin.sum_univ_eq_sum_range]
      exact map_sum Complex.reCLM _ _
    change (finiteGinibreKernel N z z).re ≤ _
    rw [he,← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun i _ ↦ by
      unfold F
      rw [Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
      positivity)
  refine (re_det_le_prod_re_diagonal_of_posSemidef _
    (finiteGinibreKernelMatrix_posSemidef N x)).trans ?_
  have h₀ (i : Fin k) : 0 ≤ (finiteGinibreKernel N (x i) (x i)).re :=
    (Complex.nonneg_iff.mp ((finiteGinibreKernelMatrix_posSemidef N x).diag_nonneg (i := i))).1
  calc
    _ ≤ ∏ _i : Fin k, Real.pi⁻¹ := Finset.prod_le_prod₀ (fun i _ ↦ h₀ i) (fun i _ ↦ h i)
    _ = _ := by simp

theorem tendsto_finiteGinibreDensity {k : ℕ} (x : Fin k → ℂ) :
    Tendsto (fun N ↦ finiteGinibreDensity N x) atTop (𝓝 (ginibreFactorialDensity x)) := by
  have h := ((Complex.continuous_re.comp continuous_id.matrix_det).tendsto _).comp
    (tendsto_ginibreFeatureMatrix x)
  have he (N : ℕ) : (ginibreFeatureMatrix x N).det.re = finiteGinibreDensity N x := by
    rw [finiteGinibreKernelMatrix N k x]
    rfl
  exact h.congr he

theorem lintegral_finiteGinibreDensity_cons (N k : ℕ) (hk : k ≤ N) (x : Fin k → ℂ) :
    (∫⁻ z, ENNReal.ofReal (finiteGinibreDensity N (Fin.cons z x))) =
      ((N-k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (finiteGinibreDensity N x) := by
  have hI := integrable_finiteGinibreDet_cons N x
  have hr : Integrable (fun z ↦ finiteGinibreDensity N (Fin.cons z x)) := hI.re
  rw [← ofReal_integral_eq_lintegral_ofReal hr
    (Eventually.of_forall (fun z ↦ finiteGinibreDensity_nonneg N (Fin.cons z x)))]
  have h := congrArg Complex.re (integral_finiteGinibreDet_cons N x)
  have hr₀ := integral_re hI
  change (∫ z, (finiteGinibreDet N (Fin.cons z x)).re) =
    (∫ z, finiteGinibreDet N (Fin.cons z x)).re at hr₀
  rw [← hr₀,Complex.mul_re,Complex.sub_re,Complex.sub_im] at h
  simp only [Complex.natCast_re,Complex.natCast_im,sub_self,zero_mul,sub_zero,← Nat.cast_sub hk] at h
  change (∫ z, finiteGinibreDensity N (Fin.cons z x)) = (↑(N-k) : ℝ) * finiteGinibreDensity N x at h
  rw [h,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]

theorem volume_preserving_finCons (k : ℕ) :
    MeasurePreserving (fun p : ℂ × (Fin k → ℂ) ↦ Fin.cons p.1 p.2)
      (volume : Measure (ℂ × (Fin k → ℂ))) (volume : Measure (Fin (k+1) → ℂ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) ↦ ℂ) 0
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) ↦ ℂ) 0).symm _
  have he : (e.symm : (ℂ × (Fin k → ℂ)) → Fin (k+1) → ℂ) = fun p ↦ Fin.cons p.1 p.2 := by
    funext p i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact congrArg Prod.fst (e.apply_symm_apply p)
    · exact congrArg (fun p : ℂ × (Fin k → ℂ) ↦ p.2 j) (e.apply_symm_apply p)
  rw [← he]
  exact h

theorem lintegral_finiteGinibreDensity (N k : ℕ) (hk : k ≤ N) :
    (∫⁻ x : Fin k → ℂ, ENNReal.ofReal (finiteGinibreDensity N x)) =
      (N.descFactorial k : ℝ≥0∞) := by
  induction k with
  | zero =>
    have he (x : Fin 0 → ℂ) : finiteGinibreDensity N x = 1 := by
      unfold finiteGinibreDensity finiteGinibreDet
      rw [Matrix.det_isEmpty,Complex.one_re]
    simp only [he,ENNReal.ofReal_one,lintegral_const,one_mul,Nat.descFactorial_zero,Nat.cast_one]
    exact Measure.pi_empty_univ _
  | succ k ih =>
    have hm : Measurable (fun x : Fin (k+1) → ℂ ↦ ENNReal.ofReal (finiteGinibreDensity N x)) :=
      ENNReal.measurable_ofReal.comp (continuous_finiteGinibreDensity N (k+1)).measurable
    rw [← (volume_preserving_finCons k).lintegral_comp hm]
    change (∫⁻ p : ℂ × (Fin k → ℂ), ENNReal.ofReal (finiteGinibreDensity N (Fin.cons p.1 p.2))
      ∂(volume : Measure ℂ).prod volume) = _
    have hp : Measurable (fun p : ℂ × (Fin k → ℂ) ↦ ENNReal.ofReal (finiteGinibreDensity N (Fin.cons p.1 p.2))) :=
      hm.comp (volume_preserving_finCons k).measurable
    rw [lintegral_prod_symm _ hp.aemeasurable]
    simp_rw [lintegral_finiteGinibreDensity_cons N k (Nat.le_of_succ_le hk)]
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),ih (Nat.le_of_succ_le hk),
      Nat.descFactorial_succ,Nat.cast_mul]

def finiteGinibreTupleLaw (N : ℕ) : Measure (Fin N → ℂ) :=
  volume.withDensity (fun x ↦ (N.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal (finiteGinibreDensity N x))

instance (N : ℕ) : IsProbabilityMeasure (finiteGinibreTupleLaw N) := by
  constructor
  rw [finiteGinibreTupleLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_const_mul' _ _
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero N)),
    lintegral_finiteGinibreDensity N N le_rfl,Nat.descFactorial_self]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero N) (ENNReal.natCast_ne_top _)

end NHBandPoisson
