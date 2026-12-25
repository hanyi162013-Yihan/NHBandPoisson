module

public import NHBandPoisson.GaussianBoundedCovarianceMoments
public import NHBandPoisson.QuadraticRingInterpolatedWeights

/-! Weighted Gaussian prefix sums interpolate to a continuous path with
a covariance bound uniform in the number of sites. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal InnerProductSpace Topology

namespace NHBandPoisson

variable {ℓ : ℕ}

def gaussianWeightedPrefixPath (b : Fin ℓ → ℝ) :
    EuclideanSpace ℝ (Fin ℓ) →L[ℝ] C(unitInterval, ℝ) :=
  ∑ i, (PiLp.proj 2 (fun _ : Fin ℓ ↦ ℝ) i).smulRight
    ⟨fun t ↦ b i * quadraticRingPrefixWeight ℓ (t : ℝ) i,
      continuous_const.mul ((continuous_quadraticRingPrefixWeight ℓ i).comp continuous_subtype_val)⟩

theorem gaussianWeightedPrefixPath_apply (b : Fin ℓ → ℝ) (x : EuclideanSpace ℝ (Fin ℓ))
    (t : unitInterval) :
    gaussianWeightedPrefixPath b x t = ∑ i, x i * (b i * quadraticRingPrefixWeight ℓ (t : ℝ) i) := by
  simp only [gaussianWeightedPrefixPath, sum_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  rfl

theorem gaussianWeightedPrefixPath_zero (b : Fin ℓ → ℝ) (x : EuclideanSpace ℝ (Fin ℓ)) :
    gaussianWeightedPrefixPath b x 0 = 0 := by
  rw [gaussianWeightedPrefixPath_apply]
  have h (i : Fin ℓ) : quadraticRingPrefixWeight ℓ (0 : unitInterval) i = 0 := by
    change quadraticRingPrefixWeight ℓ 0 i = 0
    simp only [quadraticRingPrefixWeight, mul_zero, zero_sub,
      max_eq_left (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) i.val)), min_eq_right zero_le_one]
  simp_rw [h, mul_zero, Finset.sum_const_zero]

theorem sum_sq_sub_quadraticRingPrefixWeight_le (s t : unitInterval) :
    (∑ i, (quadraticRingPrefixWeight ℓ (t : ℝ) i -
      quadraticRingPrefixWeight ℓ (s : ℝ) i)^2) ≤ (ℓ : ℝ) * dist t s := by
  wlog h : (s : ℝ) ≤ (t : ℝ) generalizing s t
  · have h' := this t s (le_of_not_ge h)
    simpa only [dist_comm s t, show ∀ a b : ℝ, (a-b)^2 = (b-a)^2 by intros; ring] using h'
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h), mul_sub,
    ← sum_quadraticRingPrefixWeight ℓ t.property, ← sum_quadraticRingPrefixWeight ℓ s.property,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h0 := sub_nonneg.mpr (monotone_quadraticRingPrefixWeight ℓ i h)
  have h1 := (sub_le_self _ (quadraticRingPrefixWeight_nonneg ℓ (s : ℝ) i)).trans
    (quadraticRingPrefixWeight_le_one ℓ (t : ℝ) i)
  nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]

theorem gaussianWeightedPrefixPath_apply_sub_eq_inner (b : Fin ℓ → ℝ)
    (x : EuclideanSpace ℝ (Fin ℓ)) (s t : unitInterval) :
    gaussianWeightedPrefixPath b x t - gaussianWeightedPrefixPath b x s =
      (innerSL ℝ (WithLp.toLp 2 fun i ↦ b i * (quadraticRingPrefixWeight ℓ (t : ℝ) i -
        quadraticRingPrefixWeight ℓ (s : ℝ) i))) x := by
  rw [gaussianWeightedPrefixPath_apply, gaussianWeightedPrefixPath_apply, ← Finset.sum_sub_distrib]
  change _ = ⟪_, x⟫_ℝ
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  apply Finset.sum_congr rfl
  intro i _
  change _ = x i * (b i * (_ - _))
  ring

theorem hasSubgaussianMGF_gaussianWeightedPrefixPath_sub
    {v τ : ℝ≥0} {S : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hS : S.PosSemidef)
    (hCov : ((v : ℝ) • 1 - S).PosSemidef) (b : Fin ℓ → ℝ)
    {A : ℝ} (hb : ∀ i, |b i| ≤ A) (s t : unitInterval)
    (hτ : (v : ℝ) * A^2 * (ℓ : ℝ) * dist t s ≤ τ) :
    HasSubgaussianMGF
      (fun x ↦ gaussianWeightedPrefixPath b x t - gaussianWeightedPrefixPath b x s) τ
      (multivariateGaussian 0 S) := by
  let u (i : Fin ℓ) := b i * (quadraticRingPrefixWeight ℓ (t : ℝ) i -
    quadraticRingPrefixWeight ℓ (s : ℝ) i)
  let L : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 u)
  have hL : ‖L‖^2 ≤ A^2 * (ℓ : ℝ) * dist t s := by
    dsimp only [L]
    rw [innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ i, A^2 * (quadraticRingPrefixWeight ℓ (t : ℝ) i -
          quadraticRingPrefixWeight ℓ (s : ℝ) i)^2 := by
        apply Finset.sum_le_sum
        intro i _
        change (u i)^2 ≤ _
        dsimp only [u]
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (by rw [← sq_abs (b i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hb i) 2) (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left (sum_sq_sub_quadraticRingPrefixWeight_le s t) (sq_nonneg A)
  simp_rw [gaussianWeightedPrefixPath_apply_sub_eq_inner]
  exact hasSubgaussianMGF_multivariateGaussian_dual_of_covariance_bound hS hCov L
    ((mul_le_mul_of_nonneg_left hL v.coe_nonneg).trans (by convert hτ using 1; ring))

theorem gaussianWeightedPrefixPath_apply_site (b : Fin ℓ → ℝ) (x : EuclideanSpace ℝ (Fin ℓ))
    (j : Fin ℓ) :
    let t : unitInterval := ⟨(j.val : ℝ)/(ℓ : ℝ),
      ⟨by positivity, (div_le_one₀ (Nat.cast_pos.mpr j.pos)).mpr (by exact_mod_cast j.isLt.le)⟩⟩
    gaussianWeightedPrefixPath b x t = ∑ i ∈ prefixBonds j, b i * x i := by
  intro t
  rw [gaussianWeightedPrefixPath_apply]
  rw [prefixBonds, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have h : quadraticRingPrefixWeight ℓ (t : ℝ) i = if i ∈ prefixBonds j then 1 else 0 := by
    have hw := congrFun (quadraticRingCenteredPrefixWeight_at_site j) i
    rw [centeredIndicatorDirection_apply, card_prefixBonds] at hw
    change quadraticRingPrefixWeight ℓ (t : ℝ) i - (t : ℝ) = _ - (t : ℝ) at hw
    linarith only [hw]
  rw [h]
  simp only [prefixBonds, Finset.mem_filter, Finset.mem_univ, true_and]
  split <;> simp [mul_comm]

theorem gaussianWeightedPrefixPath_one (b : Fin ℓ → ℝ) (x : EuclideanSpace ℝ (Fin ℓ)) :
    gaussianWeightedPrefixPath b x 1 = ∑ i, b i*x i := by
  rw [gaussianWeightedPrefixPath_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (i.val:ℝ)+1≤(ℓ:ℝ) := by exact_mod_cast i.isLt
  have h : 1≤(ℓ:ℝ)-(i.val:ℝ) := by linarith
  change x i*(b i*min 1 (max 0 ((ℓ:ℝ)*1-(i.val:ℝ))))=_
  rw [mul_one,max_eq_right (zero_le_one.trans h),min_eq_left h,mul_one,mul_comm]

theorem continuous_gaussianWeightedPrefixPath_joint :
    Continuous (fun z : (Fin ℓ → ℝ) × EuclideanSpace ℝ (Fin ℓ) ↦
      gaussianWeightedPrefixPath z.1 z.2) := by
  let w (i : Fin ℓ) : C(unitInterval, ℝ) :=
    ⟨fun t ↦ quadraticRingPrefixWeight ℓ (t : ℝ) i,
      (continuous_quadraticRingPrefixWeight ℓ i).comp continuous_subtype_val⟩
  have he (z : (Fin ℓ → ℝ) × EuclideanSpace ℝ (Fin ℓ)) :
      gaussianWeightedPrefixPath z.1 z.2 = ∑ i, (z.2 i * z.1 i) • w i := by
    ext t
    rw [gaussianWeightedPrefixPath_apply, ContinuousMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    change z.2 i * (z.1 i * quadraticRingPrefixWeight ℓ (t : ℝ) i) =
      (z.2 i * z.1 i) * quadraticRingPrefixWeight ℓ (t : ℝ) i
    ring
  simp_rw [he]
  apply continuous_finsetSum
  intro i _
  have hX := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    (continuous_snd : Continuous (Prod.snd : (Fin ℓ → ℝ) × EuclideanSpace ℝ (Fin ℓ) → _))
  have hB := (continuous_apply i).comp
    (continuous_fst : Continuous (Prod.fst : (Fin ℓ → ℝ) × EuclideanSpace ℝ (Fin ℓ) → _))
  exact (hX.mul hB).smul continuous_const

end NHBandPoisson
