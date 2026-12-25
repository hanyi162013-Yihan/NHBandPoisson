module

public import NHBandPoisson.CrossoverRankOneQuadraticTraceReflection
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! The reflection-invariant reference forces the limiting
quadratic logarithm to be real. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ComplexConjugate Topology ProbabilityTheory

namespace NHBandPoisson

def crossoverRankOneReferenceReflection (L : ℕ) :
    ((Fin L → ℝ)×(Fin L → ℝ)) ≃ᵐ ((Fin L → ℝ)×(Fin L → ℝ)) :=
  (MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.neg _)

theorem measurePreserving_crossoverRankOneReferenceReflection (L : ℕ) :
    let ν := Measure.pi (fun _ : Fin L ↦ gaussianReal 0 1)
    MeasurePreserving (crossoverRankOneReferenceReflection L) (Measure.prod ν ν)
      (Measure.prod ν ν) := by
  intro ν
  have h : MeasurePreserving (fun x : ℝ ↦ -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg,by rw [gaussianReal_map_neg,neg_zero]⟩
  have hp : MeasurePreserving (fun x : Fin L → ℝ ↦ -x) ν ν :=
    measurePreserving_pi _ _ (fun _ ↦ h)
  exact (MeasurePreserving.id ν).prod hp

theorem crossoverRankOneReferenceIncrement_reflection (L : ℕ) (w : ℕ → ℝ) (W : ℝ)
    (x : (Fin L → ℝ)×(Fin L → ℝ)) :
    crossoverRankOneReferenceIncrement w W true (crossoverRankOneReferenceReflection L x)=
      crossoverRankOneReferenceIncrement w W true x ∧
    crossoverRankOneReferenceIncrement w W false (crossoverRankOneReferenceReflection L x)=
      -crossoverRankOneReferenceIncrement w W false x := by
  constructor
  · rfl
  · funext i
    change crossoverFilteredInnovation _ _ w (-x.2) i/Real.sqrt W=
      -(crossoverFilteredInnovation _ _ w x.2 i/Real.sqrt W)
    simp only [crossoverFilteredInnovation,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,neg_div]

theorem exists_tendsto_integral_norm_crossoverRankOneRegularQuadraticTrace_real_limit
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : Tendsto W atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let L (n : ℕ) := l n+1
    let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (crossoverScalarARWeight (‖a n‖^2) (L n))
    let ν (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)
    ∃ z : ℝ, ∀ m : ℤ, Tendsto (fun n ↦ ∫ x, ‖crossoverRankOneRegularQuadraticTrace (a n)
      (crossoverRankOneReferenceIncrement (w n) (W n) true x)
      (fun i ↦ crossoverRankOneReferenceIncrement (w n) (W n) false x i+
        crossoverRankOneWindingMean (L n) m)-(z:ℂ)‖
        ∂(Measure.prod (ν n) (ν n))) atTop (𝓝 0) := by
  intro L w ν
  obtain ⟨z,hZ⟩ := exists_tendsto_integral_norm_crossoverRankOneRegularQuadraticTrace_fixed_winding
    hδ hδ₁ a a₀ ha hA hBulk l hl W hW hAspect
  let X (n : ℕ) := (Fin (L n) → ℝ)×(Fin (L n) → ℝ)
  let μ (n : ℕ) := Measure.prod (ν n) (ν n)
  let F (n : ℕ) (x : X n) := crossoverRankOneRegularQuadraticTrace (a n)
    (crossoverRankOneReferenceIncrement (w n) (W n) true x)
    (crossoverRankOneReferenceIncrement (w n) (W n) false x)
  have h₀ : Tendsto (fun n ↦ ∫ x, ‖F n x-z‖ ∂μ n) atTop (𝓝 0) := by
    simpa only [crossoverRankOneWindingMean,Int.cast_zero,mul_zero,zero_div,add_zero] using hZ 0
  have hc : Tendsto (fun n ↦ ∫ x, ‖F n x-conj z‖ ∂μ n) atTop (𝓝 0) := by
    refine h₀.congr' ?_
    filter_upwards [hBulk,(tendsto_atTop.1 hl) 2] with n hn hL
    have hG := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn).1
    have hA₁ : ‖a n‖≤1 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by nlinarith only [hδ,hn])
    let e := crossoverRankOneReferenceReflection (L n)
    have hMP : MeasurePreserving e (μ n) (μ n) := measurePreserving_crossoverRankOneReferenceReflection (L n)
    rw [← hMP.integral_comp' (fun x ↦ ‖F n x-z‖)]
    apply integral_congr_ae
    filter_upwards with x
    have hR := crossoverRankOneReferenceIncrement_reflection (L n) (w n) (W n) x
    have hf : F n (e x)=conj (F n x) := by
      unfold F e
      rw [hR.1,hR.2,crossoverRankOneRegularQuadraticTrace_angle_neg (by omega) (a n) hA₁ hG]
    rw [hf,← show conj (F n x-conj z)=conj (F n x)-z by simp,Complex.norm_conj]
  have hC : ‖z-conj z‖≤0 := by
    have h := h₀.add hc
    rw [zero_add] at h
    apply ge_of_tendsto h
    filter_upwards [hBulk,hW.eventually_gt_atTop 0] with n hn hWn
    have hG := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn).1
    have hI : Integrable (F n) (μ n) := by
      have h := integrable_crossoverRankOneRegularQuadraticTrace_reference_winding (a n) hG
        (crossoverScalarARWeight (‖a n‖^2) (L n)) hWn.le 0
      simpa only [add_zero] using h
    have hI₁ : Integrable (fun x ↦ ‖F n x-z‖) (μ n) := (hI.sub (integrable_const z)).norm
    have hI₂ : Integrable (fun x ↦ ‖F n x-conj z‖) (μ n) := (hI.sub (integrable_const (conj z))).norm
    have hDom (x : X n) : ‖z-conj z‖≤‖F n x-z‖+‖F n x-conj z‖ := by
      rw [norm_sub_rev (F n x) z,← show (z-F n x)+(F n x-conj z)=z-conj z by abel]
      exact norm_add_le _ _
    have hM := integral_mono (integrable_const (‖z-conj z‖)) (hI₁.add hI₂) hDom
    change (∫ _ : X n, ‖z-conj z‖ ∂μ n)≤∫ x, ‖F n x-z‖+‖F n x-conj z‖ ∂μ n at hM
    rwa [integral_const,probReal_univ,one_smul,integral_add hI₁ hI₂] at hM
  have hz : z=conj z := sub_eq_zero.mp (norm_le_zero_iff.mp hC)
  have hzI : z.im=0 := by
    have h := congrArg Complex.im hz
    rw [Complex.conj_im] at h
    linarith only [h]
  have hzR : (z.re:ℂ)=z := by
    apply Complex.ext
    · simp
    · simp [hzI]
  exact ⟨z.re,fun m ↦ by simpa only [hzR] using hZ m⟩

end NHBandPoisson
