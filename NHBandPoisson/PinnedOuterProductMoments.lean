module

public import NHBandPoisson.NormalizedPinnedOuterProduct
public import NHBandPoisson.FractionalProductEnvelope
public import NHBandPoisson.FractionalBlockProducts

/-! Fractional moments of active outer products from the coordinate
moments of the left and right vectors. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators Matrix.Norms.Frobenius

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem squareMassPower_le_sum_scalarSquarePower {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) {p : ℝ} (hp : 0<p) (hp' : p≤1) :
    squareMassPower p A≤∑ j, ∑ i, scalarSquarePower p (A i j) := by
  unfold squareMassPower matrixSquareMass
  have h (j : J) := real_finset_sum_rpow_le Finset.univ (fun i ↦ ‖A i j‖^2)
    (fun _ _ ↦ sq_nonneg _) hp hp'
  refine (ENNReal.ofReal_le_ofReal (real_finset_sum_rpow_le Finset.univ (fun j ↦ ∑ i, ‖A i j‖^2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hp hp')).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)]
  apply Finset.sum_le_sum
  intro j _
  refine (ENNReal.ofReal_le_ofReal (h j)).trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)]
  rfl

theorem scalarSquarePower_mono_norm {p : ℝ} (hp : 0≤p) {u v : ℂ} (h : ‖u‖≤‖v‖) :
    scalarSquarePower p u≤scalarSquarePower p v := by
  simp only [scalarSquarePower_eq_ofReal_norm_rpow]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) h (by positivity))

theorem scalarSquarePower_activePinnedOuterProduct_sub_le
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (l r l' r' : BandVector W ℓ)
    (x y : Site W ℓ) {p : ℝ} (hp : 0<p) (hp' : p≤1/2) :
    scalarSquarePower p (activePinnedOuterProduct R l r x y-activePinnedOuterProduct R l' r' x y)≤
      scalarSquarePower p ((l x-l' x)*r y)+scalarSquarePower p (l' x*(r y-r' y)) := by
  by_cases h : R x.1 y.1
  · simp only [activePinnedOuterProduct,ite_eq_left h]
    rw [show l x*r y-l' x*r' y=(l x-l' x)*r y+l' x*(r y-r' y) by ring]
    exact scalarSquarePower_add_le hp hp' _ _
  · simp only [activePinnedOuterProduct,ite_eq_right h,sub_self,scalarSquarePower_eq_ofReal_norm_rpow,
      norm_zero,Real.zero_rpow (show 2*p≠0 by positivity),ENNReal.ofReal_zero,zero_le]

noncomputable def sumRootCoordinateMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (q : ℝ) (v : Ω → BandVector W ℓ) : ℝ≥0∞ :=
  ∑ x, (∫⁻ ω, scalarSquarePower q (v ω x) ∂μ)^(1/2 : ℝ)

theorem lintegral_squareMassPower_activePinnedOuterProduct_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (l r l' r' : Ω → BandVector W ℓ)
    (hL : ∀ x, Measurable (fun ω ↦ l ω x)) (hR : ∀ x, Measurable (fun ω ↦ r ω x))
    (hL' : ∀ x, Measurable (fun ω ↦ l' ω x)) (hR' : ∀ x, Measurable (fun ω ↦ r' ω x))
    {q : ℝ} (hq : 0<q) (hq' : q≤1) :
    (∫⁻ ω, squareMassPower (q/2) (activePinnedOuterProduct R (l ω) (r ω)-
      activePinnedOuterProduct R (l' ω) (r' ω)) ∂μ) ≤
      sumRootCoordinateMoment μ q (fun ω x ↦ l ω x-l' ω x) * sumRootCoordinateMoment μ q r +
        sumRootCoordinateMoment μ q l' * sumRootCoordinateMoment μ q (fun ω x ↦ r ω x-r' ω x) := by
  let p := q/2
  let F (x y : Site W ℓ) (ω : Ω) := scalarSquarePower p ((l ω x-l' ω x)*r ω y)
  let G (x y : Site W ℓ) (ω : Ω) := scalarSquarePower p (l' ω x*(r ω y-r' ω y))
  have hF x y : Measurable (F x y) :=
    (measurable_scalarSquarePower p).comp (((hL x).sub (hL' x)).mul (hR y))
  have hG x y : Measurable (G x y) :=
    (measurable_scalarSquarePower p).comp ((hL' x).mul ((hR y).sub (hR' y)))
  have hp : 0<p := by dsimp [p]; positivity
  have hp' : p≤1/2 := by dsimp [p]; linarith
  calc
    _ ≤ ∫⁻ ω, ∑ y, ∑ x, (F x y ω+G x y ω) ∂μ := by
      apply lintegral_mono
      intro ω
      refine (squareMassPower_le_sum_scalarSquarePower _ hp (hp'.trans (by norm_num))).trans ?_
      exact Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun x _ ↦
        scalarSquarePower_activePinnedOuterProduct_sub_le R (l ω) (r ω) (l' ω) (r' ω) x y hp hp'
    _ = ∑ y, ∑ x, ((∫⁻ ω, F x y ω ∂μ)+(∫⁻ ω, G x y ω ∂μ)) := by
      let K (x y : Site W ℓ) (ω : Ω) := F x y ω+G x y ω
      let H (y : Site W ℓ) (ω : Ω) := ∑ x, K x y ω
      have hK x y : Measurable (K x y) := (hF x y).add (hG x y)
      have hH y : Measurable (H y) := Finset.measurable_fun_sum _ (fun x _ ↦ hK x y)
      change (∫⁻ ω, ∑ y, H y ω ∂μ) = _
      rw [lintegral_finsetSum Finset.univ (fun y _ ↦ hH y)]
      apply Finset.sum_congr rfl
      intro y _
      change (∫⁻ ω, ∑ x, K x y ω ∂μ) = _
      rw [lintegral_finsetSum Finset.univ (fun x _ ↦ hK x y)]
      exact Finset.sum_congr rfl (fun x _ ↦ lintegral_add_left (hF x y) _)
    _ ≤ ∑ y, ∑ x, (((∫⁻ ω, scalarSquarePower q (l ω x-l' ω x) ∂μ)^(1/2 : ℝ) *
        (∫⁻ ω, scalarSquarePower q (r ω y) ∂μ)^(1/2 : ℝ))+
      ((∫⁻ ω, scalarSquarePower q (l' ω x) ∂μ)^(1/2 : ℝ) *
        (∫⁻ ω, scalarSquarePower q (r ω y-r' ω y) ∂μ)^(1/2 : ℝ))) := by
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro x _
      exact add_le_add (lintegral_scalarSquarePower_mul_two_le μ _ _ ((hL x).sub (hL' x)) (hR y) q)
        (lintegral_scalarSquarePower_mul_two_le μ _ _ (hL' x) ((hR y).sub (hR' y)) q)
    _ = _ := by
      simp only [sumRootCoordinateMoment,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]

theorem norm_normalizedPinnedOuterProduct_entry_le_prod
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (l r : BandVector W ℓ)
    (h : 1≤‖activePinnedOuterProduct R l r‖) (x y : Site W ℓ) :
    ‖normalizedPinnedOuterProduct R l r x y‖≤‖l x*r y‖ := by
  unfold normalizedPinnedOuterProduct normalizeByNorm
  rw [Matrix.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases hxy : R x.1 y.1
  · rw [activePinnedOuterProduct,ite_eq_left hxy]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h)
  · rw [activePinnedOuterProduct,ite_eq_right hxy,norm_zero,mul_zero]
    exact norm_nonneg _

theorem scalarSquarePower_normalizedPinnedOuterProduct_entry_sub_le
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (l r l' r' : BandVector W ℓ)
    (a : Site W ℓ) (ha : R a.1 a.1) (hl : l a=1) (hr : r a=1) (hl' : l' a=1) (hr' : r' a=1)
    (x y : Site W ℓ) {p : ℝ} (hp : 0≤p) :
    scalarSquarePower p (normalizedPinnedOuterProduct R l r x y-normalizedPinnedOuterProduct R l' r' x y)≤
      ENNReal.ofReal ((2:ℝ)^(2*p)) *
        squareMassPower p (activePinnedOuterProduct R l r-activePinnedOuterProduct R l' r') := by
  let A := activePinnedOuterProduct R l r-activePinnedOuterProduct R l' r'
  let B := normalizedPinnedOuterProduct R l r-normalizedPinnedOuterProduct R l' r'
  have hN : ‖B x y‖≤2*‖A‖ :=
    (norm_entry_le_frobeniusNorm B x y).trans
      (norm_normalizedPinnedOuterProduct_sub_le R R l r l' r' a ha ha hl hr hl' hr')
  change scalarSquarePower p (B x y)≤_
  rw [scalarSquarePower_eq_ofReal_norm_rpow,squareMassPower_eq_ofReal_norm_rpow,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),← Real.mul_rpow (by norm_num) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hN (by positivity))

end NHBandPoisson
