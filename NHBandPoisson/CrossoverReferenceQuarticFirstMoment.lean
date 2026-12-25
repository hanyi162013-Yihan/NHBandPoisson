module

public import NHBandPoisson.CrossoverRankOneScalarCorrectionExpansion
public import NHBandPoisson.SquareMomentComparison

/-! The physical scalar quartic has the same first-moment limit
for the unshifted and the fixed-winding pinned references. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace NHBandPoisson

private theorem memLp_crossoverPinnedScalarQuarticAverage_sub {L : ℕ} (q W c : ℝ) :
    MemLp (fun x : Fin L → ℝ ↦ crossoverPinnedScalarQuarticAverage q W x-c) 2
      (Measure.pi (fun _ : Fin L ↦ gaussianReal 0 1)) := by
  let μ := Measure.pi (fun _ : Fin L ↦ gaussianReal 0 1)
  let e := (finRotate L).symm
  let T := Finset.range L
  let w := crossoverPinnedScalarFilter L (crossoverScalarARWeight q L)
  let F (x : Fin L → ℝ) := crossoverPinnedScalarQuarticAverage q W x
  let f (x : Fin L → ℝ) := crossoverFilteredInnovation e T w x
  let N := (∑ i, crossoverScalarQuarticReferenceMean e T w q i)/W
  have hF : Measurable F := by
    unfold F crossoverPinnedScalarQuarticAverage crossoverScalarActionQuartic crossoverFilteredInnovation
    fun_prop
  have he (x : Fin L → ℝ) : F x-N=
      (∑ i, (crossoverScalarActionQuartic q (f x (e i)) (f x i)-
        crossoverScalarQuarticReferenceMean e T w q i))/W := by
    rw [Finset.sum_sub_distrib,sub_div]
    rfl
  have hSq : Integrable (fun x ↦ (F x-N)^2) μ := by
    simp_rw [he,div_pow,div_eq_mul_inv]
    exact (integrable_sq_crossoverScalarQuarticGaussianSum e T w Finset.univ q).mul_const _
  have hLp : MemLp (fun x ↦ F x-N) 2 μ :=
    (memLp_two_iff_integrable_sq (hF.sub_const N).aestronglyMeasurable).mpr hSq
  have h : (fun x ↦ F x-c)=(fun x ↦ F x-N)+(fun _ ↦ N-c) := by
    funext x
    change F x-c=F x-N+(N-c)
    ring
  rw [h]
  exact hLp.add (memLp_const _)

theorem integrable_abs_crossoverShiftedPinnedScalarQuarticAverage_sub
    {L : ℕ} {q : ℝ} (hq : 0≤q) (hq' : q≤1) (W t c : ℝ) :
    Integrable (fun x : Fin L → ℝ ↦ |crossoverShiftedPinnedScalarQuarticAverage q W t x-c|)
      (Measure.pi (fun _ : Fin L ↦ gaussianReal 0 1)) := by
  let μ := Measure.pi (fun _ : Fin L ↦ gaussianReal 0 1)
  let e := (finRotate L).symm
  let w := crossoverPinnedScalarFilter L (crossoverScalarARWeight q L)
  let T := Finset.range L
  let f (x : Fin L → ℝ) := crossoverFilteredInnovation e T w x
  let A (x : Fin L → ℝ) := crossoverShiftedPinnedScalarQuarticAverage q W t x
  let B (x : Fin L → ℝ) := crossoverPinnedScalarQuarticAverage q W x
  have hShift : Integrable (fun x ↦ |A x-B x|) μ := by
    change Integrable (fun x ↦ |(∑ i, crossoverScalarActionQuartic q (f x (e i)+t) (f x i+t))/W-
      (∑ i, crossoverScalarActionQuartic q (f x (e i)) (f x i))/W|) μ
    simp_rw [← sub_div,← Finset.sum_sub_distrib,abs_div,div_eq_mul_inv]
    exact (integrable_and_integral_abs_crossoverScalarQuarticShift_le e T w hq hq' t).1.mul_const _
  have hB : Integrable (fun x ↦ |B x-c|) μ := by
    have h := (memLp_crossoverPinnedScalarQuarticAverage_sub (L:=L) q W c).integrable (by norm_num)
    simpa only [Real.norm_eq_abs] using h.norm
  have hAm : Measurable A := by
    unfold A crossoverShiftedPinnedScalarQuarticAverage crossoverScalarActionQuartic crossoverFilteredInnovation
    fun_prop
  refine (hShift.add hB).mono' ((continuous_abs.measurable.comp (hAm.sub_const c)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  change ‖|A x-c|‖≤|A x-B x|+|B x-c|
  rw [Real.norm_eq_abs,abs_abs]
  exact abs_sub_le _ _ _

set_option maxHeartbeats 1500000 in
theorem tendsto_integral_abs_crossoverRankOneScalarQuarticAction_sub
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ) (hτ : 0<τ)
    (q W : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) (m : ℤ) :
    let Z := τ*crossoverScalarQuarticLimitConstant q₀
    let F (n : ℕ) (x : Fin (l n+1) → ℝ) := |crossoverRankOneScalarQuarticAction (q n) (W n)
      (fun i ↦ crossoverRankOneScalarReference (q n) (W n) x i+crossoverRankOneWindingMean (l n+1) m)-Z|
    let ν n := crossoverGaussianBlockLaw (l n+1)
    (∀ᶠ n in atTop, Integrable (F n) (ν n)) ∧
      Tendsto (fun n ↦ ∫ x, F n x ∂ν n) atTop (𝓝 0) := by
  intro Z F ν
  let L n := l n+1
  let d n := crossoverRankOneWindingMean (L n) m
  let t n := Real.sqrt (W n)*d n
  let A n := crossoverShiftedPinnedScalarQuarticAverage (L:=L n) (q n) (W n) (t n)
  let B n := crossoverPinnedScalarQuarticAverage (L:=L n) (q n) (W n)
  let D n := fun x ↦ |A n x-B n x|
  let C n := fun x ↦ |B n x-Z|
  have hF (n : ℕ) (hw : 0<W n) (x : Fin (L n) → ℝ) : F n x=|A n x-Z| := by
    unfold F A t d
    rw [crossoverRankOneScalarQuarticAction_reference_eq _ hw]
  have hI : ∀ᶠ n in atTop, Integrable (F n) (ν n) := by
    filter_upwards [hBulk,hW.eventually_gt_atTop 0] with n hb hw
    rw [funext (hF n hw)]
    exact integrable_abs_crossoverShiftedPinnedScalarQuarticAverage_sub hb.1
      (hb.2.trans (sub_le_self _ hδ.le)) (W n) (t n) Z
  refine ⟨hI,?_⟩
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
  have ht : Tendsto t atTop (𝓝 0) := tendsto_crossoverScalarQuarticWindingShift hτ L W m hW hAspect
  have hD := tendsto_crossoverPinnedScalarQuartic_shift_error hδ hδ₁ (show 0≤τ+1 by positivity)
    L q W t hL hW ht hBulk (hAspect.eventually_le_const (lt_add_one τ))
  have hSq := tendsto_crossoverPinnedScalarQuartic_mean_square hδ hδ₁ h₀ h₀' q W hq hBulk l hl hW hAspect
  have hC : Tendsto (fun n ↦ ∫ x, C n x ∂ν n) atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
    rw [Real.sqrt_zero] at hs
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (fun n ↦ integral_abs_le_sqrt_integral_sq (memLp_crossoverPinnedScalarQuarticAverage_sub (q n) (W n) Z)) hs
  have hT := hD.add hC
  rw [zero_add] at hT
  refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun x ↦ abs_nonneg _) ?_ hT
  filter_upwards [hBulk,hW.eventually_gt_atTop 0,hI] with n hb hw hi
  have hA' : Integrable (fun x ↦ |A n x-Z|) (ν n) := by rwa [funext (hF n hw)] at hi
  have hC' : Integrable (C n) (ν n) := by
    have h := (memLp_crossoverPinnedScalarQuarticAverage_sub (L:=L n) (q n) (W n) Z).integrable (by norm_num)
    simpa only [C,B,ν,crossoverGaussianBlockLaw,Real.norm_eq_abs] using h.norm
  have hD' : Integrable (D n) (ν n) := by
    unfold D A B crossoverShiftedPinnedScalarQuarticAverage crossoverPinnedScalarQuarticAverage
    simp_rw [← sub_div,← Finset.sum_sub_distrib,abs_div,div_eq_mul_inv]
    exact (integrable_and_integral_abs_crossoverScalarQuarticShift_le _ _ _ hb.1
      (hb.2.trans (sub_le_self _ hδ.le)) (t n)).1.mul_const _
  rw [funext (hF n hw)]
  change (∫ x, |A n x-Z| ∂ν n)≤(∫ x, D n x ∂ν n)+(∫ x, C n x ∂ν n)
  rw [← integral_add hD' hC']
  exact integral_mono hA' (hD'.add hC') (fun x ↦ abs_sub_le _ _ _)

end NHBandPoisson
