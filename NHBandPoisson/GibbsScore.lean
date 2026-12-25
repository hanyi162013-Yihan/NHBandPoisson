module

public import NHBandPoisson.ScoreGradient
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Group.LIntegral

/-! The deterministic Taylor estimate and the Gibbs translation argument
underlying equation (6.1). -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem quadratic_upper_of_second_derivative {f d dd : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t, HasDerivAt f (d t) t) (hd : ∀ t, HasDerivAt d (dd t) t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, dd t ≤ C) : f 1 ≤ f 0 + d 0 + C / 2 := by
  let g (t : ℝ) := f t - f 0 - t * d 0 - (C / 2) * t ^ 2
  let p (t : ℝ) := d t - d 0 - C * t
  have hg (t : ℝ) : HasDerivAt g (p t) t := by
    have hh := (((hf t).sub_const (f 0)).sub ((hasDerivAt_id t).mul_const (d 0))).sub
      (((hasDerivAt_id t).pow 2).const_mul (C / 2))
    convert hh using 1
    · funext u
      rfl
    · simp only [p, id_eq]
      norm_num
      ring
  have hp (t : ℝ) : HasDerivAt p (dd t - C) t := by
    have hh : HasDerivAt p (dd t - C * 1) t :=
      ((hd t).sub_const (d 0)).sub ((hasDerivAt_id t).const_mul C)
    simpa only [mul_one] using hh
  have hanti : AntitoneOn p (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.2 (fun t ↦ (hp t).continuousAt)).continuousOn
    · exact fun t _ ↦ (hp t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hp t).deriv]
      exact sub_nonpos.mpr (hb t (interior_subset ht))
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hganti : AntitoneOn g (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.2 (fun t ↦ (hg t).continuousAt)).continuousOn
    · exact fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg t).deriv]
      have hh : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      simpa [p] using hanti hzero hh hh.1
  have hu := hganti hzero hone zero_le_one
  dsimp [g] at hu
  linarith

theorem quadratic_abs_error_le_of_second_derivative {f d dd : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t, HasDerivAt f (d t) t) (hd : ∀ t, HasDerivAt d (dd t) t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |dd t| ≤ C) : |f 1 - f 0 - d 0| ≤ C / 2 := by
  have hp := quadratic_upper_of_second_derivative hf hd
    (fun t ht ↦ (le_abs_self _).trans (hb t ht))
  have hn := quadratic_upper_of_second_derivative (fun t ↦ (hf t).neg) (fun t ↦ (hd t).neg)
    (fun t ht ↦ (neg_le_abs _).trans (hb t ht))
  change -f 1 ≤ -f 0 + -d 0 + C / 2 at hn
  exact abs_le.mpr ⟨by linarith only [hn], by linarith only [hp]⟩

theorem periodicEnergy_taylor_upper {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {ℓ : ℕ} (y h : Fin ℓ → ℝ) :
    periodicEnergy q (fun i ↦ y i + h i) ≤
      periodicEnergy q y + (∑ i, h i * periodicScore q y i) + 7 * (∑ i, h i ^ 2) := by
  let f (t : ℝ) := periodicEnergy q (fun i ↦ y i + t * h i)
  let d (t : ℝ) := ∑ i, h i * periodicScore q (fun j ↦ y j + t * h j) i
  let dd (t : ℝ) := periodicEnergyCurvature q (fun i ↦ y i + t * h i) h
  have hf (t : ℝ) : HasDerivAt f (d t) t := periodicEnergy_firstDerivative q y h t
  have hderiv : deriv f = d := funext fun t ↦ (hf t).deriv
  have hd (t : ℝ) : HasDerivAt d (dd t) t :=
    hderiv ▸ hasDerivAt_deriv_periodicEnergy q y h t
  have hh := quadratic_upper_of_second_derivative hf hd
    (C := 14 * ∑ i, h i ^ 2) fun t _ ↦
      (le_abs_self _).trans (periodicEnergyCurvature_abs_le hq₀ hq₁ _ _)
  simp only [f, d, zero_mul, add_zero, one_mul] at hh
  linarith only [hh]

theorem continuous_periodicEnergy (q : ℝ) (ℓ : ℕ) :
    Continuous (periodicEnergy q (ℓ := ℓ)) := by
  unfold periodicEnergy
  apply continuous_finsetSum
  intro i _
  let D (y : Fin ℓ → ℝ) := neighborhoodRatio (y ((finRotate ℓ).symm i)) (y i)
  have hD : Continuous D := by unfold D neighborhoodRatio; fun_prop
  have h₀ (y : Fin ℓ → ℝ) : D y ≠ 0 := (neighborhoodRatio_pos _ _).ne'
  have hlog : Continuous (fun y ↦ Real.log (D y / 3)) :=
    (hD.div_const 3).log fun y ↦ div_ne_zero (h₀ y) (by norm_num)
  exact hlog.add (((continuous_const.div hD h₀).sub continuous_const).const_mul q)

/-- Increment vectors on a ring with zero cyclic sum. -/
def incrementHyperplane (ℓ : ℕ) : Submodule ℝ (Fin ℓ → ℝ) where
  carrier := {y | ∑ i, y i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ i, (x i + y i) = 0
    simp only [Set.mem_ofPred_eq] at hx hy
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  smul_mem' := by
    intro c x hx
    change ∑ i, c * x i = 0
    simp only [Set.mem_ofPred_eq] at hx
    rw [← Finset.mul_sum, hx, mul_zero]

abbrev RingIncrements (ℓ : ℕ) := ↥(incrementHyperplane ℓ)

noncomputable def gibbsWeight {ℓ : ℕ} (q W : ℝ) (H : RingIncrements ℓ → ℝ)
    (y : RingIncrements ℓ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-W * periodicEnergy q y.val + H y))

theorem measurable_gibbsWeight {ℓ : ℕ} (q W : ℝ) {H : RingIncrements ℓ → ℝ}
    (hH : Measurable H) : Measurable (gibbsWeight q W H) := by
  have he := (continuous_periodicEnergy q ℓ).measurable.comp
    (measurable_subtype_coe : Measurable (fun y : RingIncrements ℓ ↦ y.val))
  exact ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp ((he.const_mul (-W)).add hH))

/-- The unnormalized moment estimate for the score in any direction on the
zero-sum subspace. The shift of the log prefactor is controlled in the ℓ¹ norm. -/
theorem score_weighted_lintegral_le {q W L : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hW : 0 ≤ W)
    {ℓ : ℕ} (μ : Measure (RingIncrements ℓ)) [IsAddRightInvariant μ]
    {H : RingIncrements ℓ → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y - H z ≤ L * ∑ i, |y.val i - z.val i|)
    (v : RingIncrements ℓ) (a : ℝ) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (-W * periodicEnergy q y.val + H y +
      W * a * (∑ i, v.val i * periodicScore q y.val i))) ∂μ) ≤
      ENNReal.ofReal (Real.exp (L * |a| * (∑ i, |v.val i|) +
        7 * W * a ^ 2 * (∑ i, v.val i ^ 2))) * ∫⁻ y, gibbsWeight q W H y ∂μ := by
  let z : RingIncrements ℓ := (-a) • v
  let B := L * |a| * (∑ i, |v.val i|) + 7 * W * a ^ 2 * (∑ i, v.val i ^ 2)
  have hstep (y : RingIncrements ℓ) :
      -W * periodicEnergy q y.val + H y + W * a * (∑ i, v.val i * periodicScore q y.val i) ≤
        B + (-W * periodicEnergy q (y + z).val + H (y + z)) := by
    have hy := periodicEnergy_taylor_upper hq₀ hq₁ y.val z.val
    have hshift : (fun i ↦ y.val i + z.val i) = (y + z).val := rfl
    rw [hshift] at hy
    have hlin :
        (∑ i, z.val i * periodicScore q y.val i) =
          -a * ∑ i, v.val i * periodicScore q y.val i := by
      simp_rw [z, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    have hsq : (∑ i, z.val i ^ 2) = a ^ 2 * ∑ i, v.val i ^ 2 := by
      simp_rw [z, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_pow, neg_sq, Finset.mul_sum]
    rw [hlin, hsq] at hy
    have hHp := hLip y (y + z)
    have hdiff (i : Fin ℓ) : y.val i - (y + z).val i = a * v.val i := by
      change y.val i - (y.val i + (-a) * v.val i) = _
      ring
    simp_rw [hdiff, abs_mul, ← Finset.mul_sum, ← mul_assoc] at hHp
    dsimp only [B]
    nlinarith only [hHp, mul_le_mul_of_nonneg_left hy hW]
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp B) * gibbsWeight q W H (y + z) ∂μ := by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (Real.exp _) ≤ ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (Real.exp _)
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg B), ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hstep y))
    _ = _ := by
      have hm : Measurable (fun y : RingIncrements ℓ ↦ gibbsWeight q W H (y + z)) :=
        (measurable_gibbsWeight q W hH).comp (measurable_id.add_const z)
      rw [lintegral_const_mul _ hm, lintegral_add_right_eq_self]

end NHBandPoisson
