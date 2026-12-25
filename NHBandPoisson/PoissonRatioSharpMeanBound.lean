module

public import NHBandPoisson.PoissonRatioSharpStatement

/-! Section 4.1. Using the exponential moments at opposite tilts to
control the mean absolute deviation of the log block mass ratio. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace NHBandPoisson

/-- Both signs carry the same quadratic cost once the linear term has
been centered. The two normalized exponentials each have mean at most two. -/
private theorem mean_abs_centered_of_both_tilts {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → ℝ} (hS : Measurable S)
    {τ D p : ℝ} (hp : p ∈ Ioc (0:ℝ) 1)
    (h : ∀ u : ℝ, |u| ≤ 1 → Integrable (fun X ↦ Real.exp (-u * S X)) μ ∧
      (∫ X, Real.exp (-u * S X) ∂μ) ≤ 2 * Real.exp (τ * ((u^2-u)/2 + p^2/2) + D)) :
    Integrable S μ ∧ (∫ X, |S X - τ/2| ∂μ) ≤ p*τ + (D+4)/p := by
  let A u := τ * ((u^2-u)/2 + p^2/2) + D
  let F (u : ℝ) (X : Ω) := Real.exp (-A u) * Real.exp (-u * S X)
  have hF (u : ℝ) (hu : |u| ≤ 1) : Integrable (F u) μ ∧ (∫ X, F u X ∂μ) ≤ 2 := by
    obtain ⟨hi,he⟩ := h u hu
    refine ⟨hi.const_mul _,?_⟩
    unfold F
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)).trans_eq ?_
    change Real.exp (-A u) * (2 * Real.exp (A u)) = 2
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  obtain ⟨hi,he⟩ := hF p (by rw [abs_of_pos hp.1]; exact hp.2)
  obtain ⟨hi',he'⟩ := hF (-p) (by rw [abs_neg,abs_of_pos hp.1]; exact hp.2)
  let B := p^2 * τ + D
  let G (X : Ω) := (B + (F p X + F (-p) X))/p
  have hG : Integrable G μ := ((integrable_const B).add (hi.add hi')).div_const p
  have hpt (X : Ω) : |S X - τ/2| ≤ G X := by
    have hlin (u : ℝ) : -A u + -u*S X ≤ F u X := by
      unfold F
      rw [← Real.exp_add]
      linarith only [Real.add_one_le_exp (-A u + -u*S X)]
    apply (le_div_iff₀ hp.1).mpr
    rcases le_total (S X) (τ/2) with hL|hR
    · rw [abs_of_nonpos (sub_nonpos.mpr hL)]
      have h := hlin p
      unfold A at h
      unfold B
      linarith only [h, show 0 ≤ F (-p) X by unfold F; positivity]
    · rw [abs_of_nonneg (sub_nonneg.mpr hR)]
      have h := hlin (-p)
      unfold A at h
      unfold B
      linarith only [h, show 0 ≤ F p X by unfold F; positivity]
  have hI : Integrable (fun X ↦ S X - τ/2) μ :=
    hG.mono' (hS.sub_const _).aestronglyMeasurable
      (ae_of_all _ fun X ↦ by rw [Real.norm_eq_abs]; exact hpt X)
  constructor
  · have h : Integrable (fun X ↦ S X - τ/2 + τ/2) μ := hI.add (integrable_const (τ/2))
    simpa only [sub_add_cancel] using h
  · refine (integral_mono hI.abs hG hpt).trans ?_
    have hi₂ : Integrable (fun X ↦ F p X + F (-p) X) μ := hi.add hi'
    unfold G
    rw [integral_div,integral_add (integrable_const B) hi₂,integral_add hi hi',
      integral_const,probReal_univ,one_smul]
    refine (div_le_div_of_nonneg_right (add_le_add_right (add_le_add he he') B) hp.1.le).trans_eq ?_
    have hpos := hp.1
    unfold B
    field_simp
    ring

/-- Integrability of the log ratios and a uniform affine bound on their
mean absolute deviations, with any slope in (0,1]. -/
theorem poisson_ratio_sharp_mean_bound_of_mgf {δ : ℝ} (h : PoissonRatioSharpMGF δ)
    {p : ℝ} (hp : p ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ z ∈ bulk δ, ∀ i : Site W n, ∀ j : Fin n,
      let τ := poissonColumnTime i j z
      let S := openColumnLogRatio i j z
      let μ := openMatrixLaw W n
      Integrable S μ ∧ (∫ X, |S X - τ/2| ∂μ) ≤ p*τ + C := by
  have hp₀ := hp.1
  obtain ⟨D,hD,hE⟩ := h (p^2/2) (by positivity)
  refine ⟨(D+4)/p,by positivity,?_⟩
  filter_upwards [hE] with W hW n hn hn' z hz i j
  refine mean_abs_centered_of_both_tilts (measurable_openColumnLogRatio i j z) hp ?_
  intro u hu
  obtain ⟨hi,_,he⟩ := hW n hn hn' z hz i j u hu
  exact ⟨hi,he⟩

end NHBandPoisson
