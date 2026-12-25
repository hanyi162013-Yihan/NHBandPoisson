module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Dominated convergence of positive densities gives total variation
convergence after normalization. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem integral_pos_of_measurable_pos {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [NeZero μ] {f : X → ℝ} (hf : Measurable f)
    (hInt : Integrable f μ) (hPos : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  have hS : Function.support (fun x ↦ ENNReal.ofReal (f x)) = (univ : Set X) := by
    ext x
    exact iff_of_true (ENNReal.ofReal_pos.mpr (hPos x)).ne' (mem_univ x)
  have h : 0 < ∫⁻ x, ENNReal.ofReal (f x) ∂μ := (lintegral_pos_iff_support hf.ennreal_ofReal).mpr (by
    rw [hS]
    exact pos_iff_ne_zero.mpr (NeZero.ne (μ univ)))
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun x ↦ (hPos x).le),
    ENNReal.ofReal_pos] at h
  exact h

/-- The probability law with real density normalized by its positive integral. -/
def normalizedPositiveDensityLaw {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [NeZero μ] (f : X → ℝ) (hf : Measurable f) (hInt : Integrable f μ)
    (hPos : ∀ x, 0 < f x) : ProbabilityMeasure X := by
  let Z := ∫ x, f x ∂μ
  have hZ : 0 < Z := integral_pos_of_measurable_pos μ hf hInt hPos
  refine ⟨μ.withDensity (fun x ↦ ENNReal.ofReal (f x / Z)), ⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hInt.div_const _) (ae_of_all _ fun x ↦ (div_pos (hPos x) hZ).le),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]

private theorem tvDist_of_pos_density_common_base {X : Type*} [MeasurableSpace X]
    {μ P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 < g x)
    (hP : P = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hQ : Q = μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) :
    tvDist P Q = ∫ x, |f x - g x| ∂μ := by
  let d (x : X) := ENNReal.ofReal (f x / g x)
  have hd : Measurable d := (hf.div hg).ennreal_ofReal
  have hD : Q.withDensity d = P := by
    rw [hQ, ← withDensity_mul μ hg.ennreal_ofReal hd, hP]
    congr 1
    funext x
    change ENNReal.ofReal (g x) * ENNReal.ofReal (f x / g x) = ENNReal.ofReal (f x)
    rw [← ENNReal.ofReal_mul (hg₀ x).le]
    congr 1
    field_simp [(hg₀ x).ne']
  have hInt : Integrable d Q := by
    refine ⟨hd.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, d x ∂Q) < ∞
    have h := withDensity_apply (μ := Q) d MeasurableSet.univ
    rw [Measure.restrict_univ, hD] at h
    rw [← h]
    exact measure_lt_top _ _
  rw [← hD, tvDist_withDensity_self_eq_integral hInt]
  conv_lhs => rw [hQ]
  rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
    (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  change (ENNReal.ofReal (g x)).toReal * |1 - (ENNReal.ofReal (f x / g x)).toReal| = _
  rw [ENNReal.toReal_ofReal (hg₀ x).le, ENNReal.toReal_ofReal (div_nonneg (hf₀ x) (hg₀ x).le)]
  have h : g x * (1 - f x / g x) = g x - f x := by field_simp [(hg₀ x).ne']
  calc
    _ = |g x * (1 - f x / g x)| := by rw [abs_mul, abs_of_pos (hg₀ x)]
    _ = _ := by rw [h, abs_sub_comm]

theorem abs_exp_sub_exp_le_of_abs_sub_le {a b d : ℝ} (h : |a - b| ≤ d) :
    |Real.exp a - Real.exp b| ≤ (Real.exp d - 1) * Real.exp b := by
  have h₁ : Real.exp a ≤ Real.exp (b + d) := Real.exp_le_exp.mpr (by linarith only [(abs_le.mp h).2])
  have h₂ : Real.exp (b - d) ≤ Real.exp a := Real.exp_le_exp.mpr (by linarith only [(abs_le.mp h).1])
  have h₃ : 2 ≤ Real.exp d + Real.exp (-d) := by
    linarith only [Real.add_one_le_exp d, Real.add_one_le_exp (-d)]
  rw [Real.exp_add] at h₁
  rw [sub_eq_add_neg, Real.exp_add] at h₂
  have hz := mul_le_mul_of_nonneg_left h₃ (Real.exp_pos b).le
  apply abs_le.mpr
  constructor <;> linarith only [h₁, h₂, hz]

theorem tvDist_normalizedPositiveDensityLaw_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [NeZero μ] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hFI : Integrable f μ) (hGI : Integrable g μ)
    (hFP : ∀ x, 0 < f x) (hGP : ∀ x, 0 < g x) :
    tvDist (normalizedPositiveDensityLaw μ f hf hFI hFP : Measure X)
      (normalizedPositiveDensityLaw μ g hg hGI hGP : Measure X) ≤
        2 * (∫ x, |f x - g x| ∂μ) / (∫ x, g x ∂μ) := by
  let F := ∫ x, f x ∂μ
  let G := ∫ x, g x ∂μ
  have hF : 0 < F := integral_pos_of_measurable_pos μ hf hFI hFP
  have hG : 0 < G := integral_pos_of_measurable_pos μ hg hGI hGP
  rw [tvDist_of_pos_density_common_base
    (P := (normalizedPositiveDensityLaw μ f hf hFI hFP : Measure X))
    (Q := (normalizedPositiveDensityLaw μ g hg hGI hGP : Measure X))
    (f := fun x ↦ f x / F) (g := fun x ↦ g x / G)
    (hf.div_const _) (hg.div_const _) (fun x ↦ div_nonneg (hFP x).le hF.le)
    (fun x ↦ div_pos (hGP x) hG) rfl rfl]
  let A (x : X) := |F⁻¹ - G⁻¹| * f x
  let B (x : X) := |f x - g x| / G
  have hA : Integrable A μ := hFI.const_mul _
  have hB : Integrable B μ := (hFI.sub hGI).abs.div_const _
  have hPoint (x : X) : |f x / F - g x / G| ≤ A x + B x := by
    rw [show f x / F - g x / G = (F⁻¹ - G⁻¹) * f x + (f x - g x) / G by
      simp only [div_eq_mul_inv]; ring]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_of_pos (hFP x), abs_div, abs_of_pos hG])
  have hZ : |F⁻¹ - G⁻¹| * F = |F - G| / G := by
    calc
      _ = |(F⁻¹ - G⁻¹) * F| := by rw [abs_mul, abs_of_pos hF]
      _ = |(G - F) / G| := by
        congr 1
        field_simp [hF.ne', hG.ne']
      _ = _ := by rw [abs_div, abs_of_pos hG, abs_sub_comm]
  have hD : |F - G| ≤ ∫ x, |f x - g x| ∂μ := by
    rw [← integral_sub hFI hGI]
    exact abs_integral_le_integral_abs
  have hAbs : Integrable (fun x ↦ |f x / F - g x / G|) μ :=
    ((hFI.div_const _).sub (hGI.div_const _)).abs
  calc
    _ ≤ ∫ x, (A x + B x) ∂μ := integral_mono hAbs (hA.add hB) hPoint
    _ = |F - G| / G + (∫ x, |f x - g x| ∂μ) / G := by
      rw [integral_add hA hB]
      unfold A B
      rw [integral_const_mul, integral_div, hZ]
    _ ≤ _ := (add_le_add (div_le_div_of_nonneg_right hD hG.le) le_rfl).trans_eq (by ring)

theorem tendsto_tvDist_normalizedPositiveDensityLaw_of_dominated
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [NeZero μ]
    (F : ℕ → X → ℝ) (f B : X → ℝ) (hB : Integrable B μ) (hB₀ : ∀ x, 0 ≤ B x)
    (hF : ∀ n, Measurable (F n)) (hf : Measurable f)
    (hFI : ∀ n, Integrable (F n) μ) (hfI : Integrable f μ)
    (hFP : ∀ n x, 0 < F n x) (hfP : ∀ x, 0 < f x)
    (hBound : ∀ᶠ n in atTop, ∀ x, F n x ≤ B x)
    (hPoint : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ tvDist
      (normalizedPositiveDensityLaw μ (F n) (hF n) (hFI n) (hFP n) : Measure X)
      (normalizedPositiveDensityLaw μ f hf hfI hfP : Measure X)) atTop (𝓝 0) := by
  let Z (n : ℕ) := ∫ x, F n x ∂μ
  let z := ∫ x, f x ∂μ
  have hZP (n : ℕ) : 0 < Z n := integral_pos_of_measurable_pos μ (hF n) (hFI n) (hFP n)
  have hz : 0 < z := integral_pos_of_measurable_pos μ hf hfI hfP
  have hZ : Tendsto Z atTop (𝓝 z) :=
    tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun n ↦ (hF n).aestronglyMeasurable)
      (hBound.mono fun n hn ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hFP n x).le]
        exact hn x)
      hB (ae_of_all _ hPoint)
  have hFB (x : X) : f x ≤ B x := le_of_tendsto (hPoint x) (hBound.mono fun n hn ↦ hn x)
  let G (n : ℕ) (x : X) := F n x / Z n
  let g (x : X) := f x / z
  have hG (n : ℕ) : Measurable (G n) := (hF n).div_const _
  have hg : Measurable g := hf.div_const _
  have hG₀ (n : ℕ) (x : X) : 0 ≤ G n x := (div_pos (hFP n x) (hZP n)).le
  have hg₀ (x : X) : 0 < g x := div_pos (hfP x) hz
  have hGap : ∀ᶠ n in atTop, z / 2 < Z n :=
    hZ.eventually (Ioi_mem_nhds (half_lt_self hz))
  have hDom : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖|G n x - g x|‖ ≤ 3 / z * B x := by
    filter_upwards [hBound, hGap] with n hBn hGn
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    have hGn' : G n x ≤ 2 / z * B x := by
      calc
        _ ≤ B x / Z n := div_le_div_of_nonneg_right (hBn x) (hZP n).le
        _ ≤ B x / (z / 2) := div_le_div_of_nonneg_left (hB₀ x) (half_pos hz) hGn.le
        _ = _ := by ring
    have hg' : g x ≤ B x / z := div_le_div_of_nonneg_right (hFB x) hz.le
    calc
      _ ≤ |G n x| + |g x| := abs_sub _ _
      _ = G n x + g x := by rw [abs_of_nonneg (hG₀ n x), abs_of_pos (hg₀ x)]
      _ ≤ _ := (add_le_add hGn' hg').trans_eq (by ring)
  have hPoint' (x : X) : Tendsto (fun n ↦ |G n x - g x|) atTop (𝓝 0) := by
    have h := ((hPoint x).div hZ hz.ne').sub (tendsto_const_nhds (x := g x))
    simpa only [g, G, Pi.div_apply, sub_self, abs_zero] using h.abs
  have hT := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (fun x ↦ 3 / z * B x) (Eventually.of_forall fun n ↦
      (continuous_abs.measurable.comp ((hG n).sub hg)).aestronglyMeasurable)
    hDom (hB.const_mul _) (ae_of_all _ hPoint')
  simp only [integral_zero] at hT
  refine hT.congr fun n ↦ ?_
  exact (tvDist_of_pos_density_common_base
    (P := (normalizedPositiveDensityLaw μ (F n) (hF n) (hFI n) (hFP n) : Measure X))
    (Q := (normalizedPositiveDensityLaw μ f hf hfI hfP : Measure X))
    (hG n) hg (hG₀ n) hg₀ rfl rfl).symm

end NHBandPoisson
