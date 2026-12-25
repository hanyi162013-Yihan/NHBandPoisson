module

public import NHBandPoisson.GinibreFrameShiftMomentDisintegration

/-! Applying the disintegration to the actual tangent-law shear shift. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 3000000 in
theorem lintegral_ginibreFrameTangentRowShift_eq_product
    {k n : ℕ} (q W : ℝ) (j : Fin k) (m : ℕ) :
    let ρ : Measure (RingIncrements (n+1)) := quadraticRingGaussianIncrementLaw q W n
    let ν := Measure.pi (fun _ : GinibreTangentFrozenComponent k ↦ ρ)
    let τ := Measure.pi (fun _ : GinibreTangentShearComponent k ↦ ρ)
    let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
    (∫⁻ x, ENNReal.ofReal (‖ginibreFrameTangentRowShift x j‖^m) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (‖ginibreFrameRowMeanShift (ginibreTangentFrozenClosingWeight z.1)
        (ginibreTangentConjugateShearRow z.2) j‖^m) ∂ν.prod τ := by
  intro ρ ν τ μ
  let U := GinibreTangentFrozenComponent k → RingIncrements (n+1)
  let V := GinibreTangentShearComponent k → RingIncrements (n+1)
  let E := ginibreTangentFrozenClosingWeight (k:=k) (n:=n)
  let r (z : U × V) : (Fin (n+1) → Matrix (Fin k) (Fin k) ℂ) × V := (E z.1,z.2)
  let F (w : (Fin (n+1) → Matrix (Fin k) (Fin k) ℂ) × V) :=
    ginibreFrameRowMeanShift w.1 (ginibreTangentConjugateShearRow w.2) j
  let G (z : U × V) := ENNReal.ofReal (‖F (r z)‖^m)
  have hPre : Measurable (fun z : U × V ↦ E z.1) := measurable_ginibreTangentFrozenClosingWeight.comp
    (measurable_fst : Measurable (Prod.fst : U × V → U))
  have hR : Measurable r := hPre.prodMk measurable_snd
  have hF : Measurable F := measurable_ginibreFrameFrozenShift_apply j
  have hG : Measurable G := ((hF.comp hR).norm.pow_const m).ennreal_ofReal
  change (∫⁻ x, G (ginibreTangentRowSplit k n x) ∂μ) = ∫⁻ z, G z ∂ν.prod τ
  exact (measurePreserving_ginibreTangentRowSplit k n q W).lintegral_comp hG

set_option maxHeartbeats 4300000 in
theorem exists_lintegral_ginibreFrameTangentRowShift_pow_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ C > (0:ℝ), ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W →
      ∀ (n : ℕ) (j : Fin k)
        (A B : (GinibreTangentFrozenComponent k → RingIncrements (n+1)) → ℝ),
        (∀ f, 0<A f) → (∀ f, 0<B f) →
        (∀ f i a b, ‖(ginibreTangentFrozenClosingWeight f i-1) a b‖≤A f) →
        (∀ f a b, ‖(ginibreFrameMeanWeight (ginibreTangentFrozenClosingWeight f))⁻¹ a b‖≤B f) →
        let ρ : Measure (RingIncrements (n+1)) := quadraticRingGaussianIncrementLaw q W n
        let ν := Measure.pi (fun _ : GinibreTangentFrozenComponent k ↦ ρ)
        let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
        let m := (p+1)*2
        (∫⁻ x, ENNReal.ofReal (‖ginibreFrameTangentRowShift x j‖^m) ∂μ) ≤
          ENNReal.ofReal C*∫⁻ f, ENNReal.ofReal
            ((A f*B f*Real.sqrt ((n+1:ℝ)/W)/(n+1))^m) ∂ν := by
  obtain ⟨C,hC,hRow⟩ := exists_lintegral_ginibreFrameRowShift_pow_le hδ hδ' k p
  refine ⟨C,hC,?_⟩
  intro q W hq hq' hW n j A B hA hB hDiff hInv ρ ν μ m
  rw [lintegral_ginibreFrameTangentRowShift_eq_product q W j m]
  exact hRow hq hq' hW n ν ginibreTangentFrozenClosingWeight j A B
    isUnit_det_sum_ginibreTangentFrozenClosingWeight hA hB hDiff hInv

end NHBandPoisson
