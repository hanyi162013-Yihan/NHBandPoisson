module

public import Mathlib.Probability.Distributions.Gaussian.Basic

/-! An independent difference of a centered Gaussian has the dilated
law. A countable cover then yields positive mass in every ball at zero. -/

@[expose] public noncomputable section

open MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem map_prod_sub_eq_map_sqrt_two_smul_of_centeredGaussian
    (μ : Measure E) [IsGaussian μ]
    (hZero : ∀ L : StrongDual ℝ E, ∫ x, L x ∂μ = 0) :
    (μ.prod μ).map (fun p : E × E ↦ p.1 - p.2) =
      μ.map (fun x ↦ Real.sqrt 2 • x) := by
  let J : E × E →L[ℝ] E := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E
  let T : E →L[ℝ] E := Real.sqrt 2 • ContinuousLinearMap.id ℝ E
  change (μ.prod μ).map J = μ.map T
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map J L, charFunDual_prod, charFunDual_map T L]
  have hL₁ : (L.comp J).comp (ContinuousLinearMap.inl ℝ E E) = L := by
    ext x
    simp [J]
  have hL₂ : (L.comp J).comp (ContinuousLinearMap.inr ℝ E E) = -L := by
    ext x
    simp [J]
  have hLT : L.comp T = Real.sqrt 2 • L := by
    ext x
    simp [T]
  have hNeg : variance ((-L : StrongDual ℝ E) : E → ℝ) μ = variance L μ := by
    change variance (fun x ↦ -L x) μ = _
    exact variance_fun_neg
  have hScale : variance ((Real.sqrt 2 • L : StrongDual ℝ E) : E → ℝ) μ = 2 * variance L μ := by
    change variance (fun x ↦ Real.sqrt 2 * L x) μ = _
    rw [variance_const_mul, Real.sq_sqrt (by norm_num)]
  rw [hL₁, hL₂, hLT, IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq]
  simp only [integral_complex_ofReal, hZero, Complex.ofReal_zero, zero_mul, zero_sub,
    hNeg, hScale, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Complex.exp_add]
  congr 1
  ring

theorem measure_ball_zero_pos_of_centeredGaussian
    (μ : Measure E) [IsGaussian μ] (hZero : ∀ L : StrongDual ℝ E, ∫ x, L x ∂μ = 0)
    {r : ℝ} (hr : 0 < r) : 0 < μ (ball 0 r) := by
  have hCover : (⋃ n : ℕ, ball (denseSeq E n) (r / 2)) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := (denseRange_denseSeq E).exists_dist_lt x (half_pos hr)
    exact ⟨n, hn⟩
  have hSome : ∃ n : ℕ, 0 < μ (ball (denseSeq E n) (r / 2)) := by
    by_contra! h
    have hNull := measure_iUnion_null_iff.mpr (fun n ↦ le_antisymm (h n) zero_le)
    rw [hCover, measure_univ] at hNull
    exact one_ne_zero hNull
  obtain ⟨n, hn⟩ := hSome
  let A := ball (denseSeq E n) (r / 2)
  have hProd : 0 < (μ.prod μ) (A ×ˢ A) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hn.ne' hn.ne'
  have hSub : A ×ˢ A ⊆ (fun p : E × E ↦ p.1 - p.2) ⁻¹' ball 0 r := by
    intro p hp
    change dist p.1 (denseSeq E n) < r / 2 ∧ dist p.2 (denseSeq E n) < r / 2 at hp
    change dist (p.1 - p.2) 0 < r
    rw [dist_zero_right, ← dist_eq_norm]
    apply (dist_triangle _ (denseSeq E n) _).trans_lt
    rw [dist_comm (denseSeq E n) p.2]
    linarith only [hp.1, hp.2]
  have hMapped : 0 < ((μ.prod μ).map (fun p : E × E ↦ p.1 - p.2)) (ball 0 r) := by
    have hJ : Measurable (fun p : E × E ↦ p.1 - p.2) :=
      (continuous_fst.sub continuous_snd).measurable
    rw [Measure.map_apply hJ measurableSet_ball]
    exact hProd.trans_le (measure_mono hSub)
  have hShrink : (fun x : E ↦ Real.sqrt 2 • x) ⁻¹' ball 0 r ⊆ ball 0 r := by
    intro x hx
    change dist (Real.sqrt 2 • x) 0 < r at hx
    change dist x 0 < r
    rw [dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hx
    exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))).trans_lt hx
  have hT : Measurable (fun x : E ↦ Real.sqrt 2 • x) :=
    (continuous_id.const_smul (Real.sqrt 2)).measurable
  rw [map_prod_sub_eq_map_sqrt_two_smul_of_centeredGaussian μ hZero,
    Measure.map_apply hT measurableSet_ball] at hMapped
  exact hMapped.trans_le (measure_mono hShrink)

theorem measure_ball_smul_pos_of_centeredGaussian_add_gaussianReal
    (μ : Measure E) [IsGaussian μ] (hZero : ∀ L : StrongDual ℝ E, ∫ x, L x ∂μ = 0)
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (g : E) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < (((gaussianReal m v).prod μ).map (fun p : ℝ × E ↦ p.2 + p.1 • g)) (ball (a • g) r) := by
  let G := gaussianReal m v
  let η := (r / 2) / (‖g‖ + 1)
  let A := ball a η
  let B := ball (0 : E) (r / 2)
  let K (p : ℝ × E) := p.2 + p.1 • g
  have hη : 0 < η := div_pos (half_pos hr) (by positivity)
  have hA : 0 < G A := by
    apply pos_iff_ne_zero.mpr
    intro hNull
    exact (Metric.measure_ball_pos volume a hη).ne'
      (gaussianReal_absolutelyContinuous' m hv hNull)
  have hB : 0 < μ B := measure_ball_zero_pos_of_centeredGaussian μ hZero (half_pos hr)
  have hK : Measurable K := (continuous_snd.add (continuous_fst.smul continuous_const)).measurable
  have hSub : A ×ˢ B ⊆ K ⁻¹' ball (a • g) r := by
    intro p hp
    have h₁ : |p.1 - a| < η := by
      have h := hp.1
      change dist p.1 a < η at h
      rwa [Real.dist_eq] at h
    have h₂ : ‖p.2‖ < r / 2 := by
      have h := hp.2
      change dist p.2 0 < r / 2 at h
      rwa [dist_zero_right] at h
    have hSmall : |p.1 - a| * ‖g‖ < r / 2 := by
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)).trans_lt
        ((lt_div_iff₀ (by positivity : 0 < ‖g‖ + 1)).mp h₁)
    change dist (K p) (a • g) < r
    rw [dist_eq_norm]
    have he : K p - a • g = p.2 + (p.1 - a) • g := by
      dsimp only [K]
      rw [sub_smul, add_sub_assoc]
    rw [he]
    apply (norm_add_le _ _).trans_lt
    rw [norm_smul, Real.norm_eq_abs]
    linarith only [h₂, hSmall]
  change 0 < ((G.prod μ).map K) (ball (a • g) r)
  rw [Measure.map_apply hK measurableSet_ball]
  refine lt_of_lt_of_le ?_ (measure_mono hSub)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos hA.ne' hB.ne'

end NHBandPoisson

