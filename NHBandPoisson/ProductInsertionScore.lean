module

public import Mathlib.MeasureTheory.Integral.Prod

/-! A bounded centered score compares two alternatives in an
independent factor. A unit increase between the alternatives gives
an exact mixed moment even when the baseline varies. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set

namespace NHBandPoisson

def insertionScore {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (A₀ A₁ : Set Y) (y : Y) : ℝ :=
  A₁.indicator (fun _ ↦ ν.real A₀) y - A₀.indicator (fun _ ↦ ν.real A₁) y

theorem measurable_insertionScore {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) {A₀ A₁ : Set Y}
    (h₀ : MeasurableSet A₀) (h₁ : MeasurableSet A₁) : Measurable (insertionScore ν A₀ A₁) :=
  (measurable_const.indicator h₁).sub (measurable_const.indicator h₀)

theorem abs_insertionScore_le_one {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (A₀ A₁ : Set Y) (y : Y) : |insertionScore ν A₀ A₁ y| ≤ 1 := by
  have h (A B : Set Y) : A.indicator (fun _ ↦ ν.real B) y ∈ Icc (0:ℝ) 1 := by
    by_cases hA : y ∈ A
    · rw [indicator_of_mem hA]
      exact ⟨measureReal_nonneg,by
        have h := measureReal_mono (μ:=ν) (subset_univ B)
        simpa only [probReal_univ] using h⟩
    · rw [indicator_of_notMem hA]
      exact ⟨le_rfl,zero_le_one⟩
  exact abs_le.mpr ⟨by unfold insertionScore; linarith [(h A₁ A₀).1,(h A₀ A₁).2],
    by unfold insertionScore; linarith [(h A₁ A₀).2,(h A₀ A₁).1]⟩

theorem integral_insertionScore_eq_zero {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {A₀ A₁ : Set Y} (h₀ : MeasurableSet A₀) (h₁ : MeasurableSet A₁) :
    (∫ y, insertionScore ν A₀ A₁ y ∂ν) = 0 := by
  unfold insertionScore
  rw [integral_sub ((integrable_const _).indicator h₁) ((integrable_const _).indicator h₀),
    integral_indicator h₁,integral_indicator h₀, setIntegral_const,setIntegral_const]
  simp only [smul_eq_mul]
  ring

private theorem mixed_indicator_moment {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {F : X × Y → ℝ} {H : X → ℝ} {A : Set Y} (hA : MeasurableSet A)
    (h : ∀ᵐ p ∂μ.prod ν, p.2 ∈ A → F p = H p.1) (c : ℝ) :
    (∫ p, F p * A.indicator (fun _ ↦ c) p.2 ∂μ.prod ν) =
      (∫ x, H x ∂μ) * (ν.real A*c) := by
  calc
    _ = ∫ p, H p.1 * A.indicator (fun _ ↦ c) p.2 ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [h] with p hp
      by_cases hm : p.2 ∈ A
      · rw [hp hm]
      · rw [indicator_of_notMem hm,mul_zero,mul_zero]
    _ = _ := by rw [integral_prod_mul,integral_indicator hA,setIntegral_const,smul_eq_mul]

theorem integral_mul_insertionScore {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {F : X × Y → ℝ} (hF : Integrable F (μ.prod ν)) {H J : X → ℝ}
    (hJ : Integrable J μ) {A₀ A₁ : Set Y} (h₀ : MeasurableSet A₀) (h₁ : MeasurableSet A₁)
    (hPos : ν A₀ ≠ 0)
    (hBase : ∀ᵐ p ∂μ.prod ν, p.2 ∈ A₀ → F p = H p.1)
    (hUp : ∀ᵐ p ∂μ.prod ν, p.2 ∈ A₁ → F p = H p.1 + J p.1) :
    (∫ p, F p * insertionScore ν A₀ A₁ p.2 ∂μ.prod ν) =
      ν.real A₀ * ν.real A₁ * (∫ x, J x ∂μ) := by
  have hBase' : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, y ∈ A₀ → F (x,y) = H x := by
    have hSwap : ∀ᵐ p : Y × X ∂ν.prod μ, p.1 ∈ A₀ → F (p.2,p.1) = H p.2 :=
      (Measure.measurePreserving_swap (μ:=ν) (ν:=μ)).quasiMeasurePreserving.ae hBase
    exact Measure.ae_ae_of_ae_prod hSwap
  obtain ⟨y,hy,hyF,hyBase⟩ :=
    ((frequently_ae_iff.mpr hPos).and_eventually (hF.prod_left_ae.and hBase')).exists
  have hH : Integrable H μ := hyF.congr (hyBase.mono (fun _ hx ↦ hx hy))
  have hBound (A : Set Y) (c : ℝ) (p : X × Y) :
      ‖A.indicator (fun _ ↦ c) p.2‖ ≤ ‖c‖ := by
    by_cases hp : p.2 ∈ A
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp,norm_zero]
      exact norm_nonneg _
  have hInt (A : Set Y) (hA : MeasurableSet A) (c : ℝ) :
      Integrable (fun p ↦ F p * A.indicator (fun _ ↦ c) p.2) (μ.prod ν) :=
    hF.mul_bdd ((measurable_const.indicator hA).comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ (hBound A c))
  simp only [insertionScore,mul_sub]
  rw [integral_sub (hInt A₁ h₁ _) (hInt A₀ h₀ _),
    mixed_indicator_moment h₁ (H:=fun x ↦ H x+J x) hUp,
    mixed_indicator_moment h₀ hBase,integral_add hH hJ]
  ring

end NHBandPoisson
