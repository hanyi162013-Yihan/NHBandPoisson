module

public import NHBandPoisson.CenteredExponentialMomentComparison

/-! Exponential moments close to one are stable under a perturbation
whose absolute value has exponential moments close to one. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_integral_exp_centered_of_sparse_difference
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (μ : (n : ℕ) → Measure (X n))
    [∀ n, IsProbabilityMeasure (μ n)]
    (F G D : (n : ℕ) → X n → ℝ) (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    (hD : ∀ n, Measurable (D n))
    (hBound : ∀ᶠ n in atTop, (∃ C : ℝ, ∀ x, |F n x| ≤ C) ∧ (∃ C : ℝ, ∀ x, |G n x| ≤ C))
    (hPoint : ∀ᶠ n in atTop, ∀ x, |F n x - G n x| ≤ D n x)
    (hGExp : ∀ t, Tendsto (fun n ↦ ∫ x, Real.exp (t * (G n x - ∫ y, G n y ∂μ n)) ∂μ n) atTop (𝓝 1))
    (hDExp : ∀ t ≥ (0 : ℝ), (∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (t * D n x)) (μ n)) ∧
      Tendsto (fun n ↦ ∫ x, Real.exp (t * D n x) ∂μ n) atTop (𝓝 1)) (t : ℝ) :
    Tendsto (fun n ↦ ∫ x, Real.exp (t * (F n x - ∫ y, F n y ∂μ n)) ∂μ n) atTop (𝓝 1) := by
  let mF (n : ℕ) := ∫ y, F n y ∂μ n
  let mG (n : ℕ) := ∫ y, G n y ∂μ n
  have hFI : ∀ᶠ n in atTop, Integrable (F n) (μ n) ∧ Integrable (G n) (μ n) := hBound.mono fun n hn ↦
    ⟨integrable_of_measurable_abs_le (hF n) hn.1.choose_spec,
      integrable_of_measurable_abs_le (hG n) hn.2.choose_spec⟩
  have hExp (r : ℝ) : ∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (r * (F n x - mF n))) (μ n) ∧
      Integrable (fun x ↦ Real.exp (r * (G n x - mG n))) (μ n) := by
    filter_upwards [hBound] with n hn
    refine ⟨integrable_exp_of_measurable_abs_le (((hF n).sub_const (mF n)).const_mul r)
      (M := |r| * (hn.1.choose + |mF n|)) fun x ↦ ?_,
      integrable_exp_of_measurable_abs_le (((hG n).sub_const (mG n)).const_mul r)
      (M := |r| * (hn.2.choose + |mG n|)) fun x ↦ ?_⟩
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hn.1.choose_spec x) le_rfl)) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hn.2.choose_spec x) le_rfl)) (abs_nonneg _)
  have hMean : Tendsto (fun n ↦ |mF n - mG n|) atTop (𝓝 0) := by
    obtain ⟨hDI, hDL⟩ := hDExp 1 zero_le_one
    simp only [one_mul] at hDI hDL
    have h := hDL.sub_const 1
    rw [sub_self] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ h
    filter_upwards [hFI, hPoint, hDI] with n hn hp hd
    have hA : Integrable (fun x ↦ |F n x - G n x|) (μ n) := (hn.1.sub hn.2).abs
    have hAbs : |mF n - mG n| ≤ ∫ x, |F n x - G n x| ∂μ n := by
      have h := abs_integral_le_integral_abs (f := fun x ↦ F n x - G n x) (μ := μ n)
      rwa [integral_sub hn.1 hn.2] at h
    refine hAbs.trans ((integral_mono hA (hd.sub (integrable_const 1)) fun x ↦ ?_).trans_eq ?_)
    · have h := Real.add_one_le_exp (D n x)
      change |F n x - G n x| ≤ Real.exp (D n x) - 1
      linarith only [h, hp x]
    · change (∫ x, Real.exp (D n x) - 1 ∂μ n) = _
      rw [integral_sub hd (integrable_const 1), integral_const]
      simp [measureReal_def]
  let A (n : ℕ) := Real.exp (|t| * |mF n - mG n|)
  have hA : Tendsto A atTop (𝓝 1) := by
    have h := hMean.const_mul |t|
    rw [mul_zero] at h
    simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h
  obtain ⟨hDI, hDL⟩ := hDExp (2 * |t|) (by positivity)
  have hRight := hA.mul (((Real.continuous_sqrt.tendsto 1).comp (hGExp (2 * t))).mul
    ((Real.continuous_sqrt.tendsto 1).comp hDL))
  simp only [Real.sqrt_one, one_mul, Function.comp_def] at hRight
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRight ?_ ?_
  · filter_upwards [hFI, hExp t] with n hn he
    exact one_le_integral_exp_centered hn.1 he.1
  · filter_upwards [hExp t, hExp (2 * t), hDI, hPoint] with n hIt hI₂ hDn hp
    let U (x : X n) := t * (G n x - mG n)
    let V (x : X n) := |t| * D n x
    have hUM : Measurable U := ((hG n).sub_const (mG n)).const_mul t
    have hVM : Measurable V := (hD n).const_mul |t|
    have hU₂ : Integrable (fun x ↦ Real.exp (2 * U x)) (μ n) := by
      simpa only [U, mul_assoc] using hI₂.2
    have hV₂ : Integrable (fun x ↦ Real.exp (2 * V x)) (μ n) := by
      simpa only [V, mul_assoc] using hDn
    obtain ⟨hI, hL⟩ := integrable_integral_exp_add_le hUM hVM hU₂ hV₂
    have hB (x : X n) : Real.exp (t * (F n x - mF n)) ≤ A n * Real.exp (U x + V x) := by
      unfold A
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h₁ : t * (F n x - G n x) ≤ |t| * D n x := (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp x) (abs_nonneg _))
      have h₂ : -(t * (mF n - mG n)) ≤ |t| * |mF n - mG n| := by
        have h := neg_le_abs (t * (mF n - mG n))
        rwa [abs_mul] at h
      unfold U V
      nlinarith only [h₁, h₂]
    refine (integral_mono hIt.1 (hI.const_mul (A n)) hB).trans ?_
    rw [integral_const_mul]
    have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ A n from (Real.exp_pos _).le)
    simpa only [U, V, mul_assoc] using h

theorem tendsto_integral_exp_centered_add
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (μ : (n : ℕ) → Measure (X n))
    [∀ n, IsProbabilityMeasure (μ n)]
    (F G : (n : ℕ) → X n → ℝ) (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    (hBound : ∀ᶠ n in atTop, (∃ C : ℝ, ∀ x, |F n x| ≤ C) ∧ (∃ C : ℝ, ∀ x, |G n x| ≤ C))
    (hFExp : ∀ t, Tendsto (fun n ↦ ∫ x, Real.exp (t * (F n x - ∫ y, F n y ∂μ n)) ∂μ n) atTop (𝓝 1))
    (hGExp : ∀ t, Tendsto (fun n ↦ ∫ x, Real.exp (t * (G n x - ∫ y, G n y ∂μ n)) ∂μ n) atTop (𝓝 1))
    (t : ℝ) :
    Tendsto (fun n ↦ ∫ x, Real.exp (t * (F n x + G n x - ∫ y, (F n y + G n y) ∂μ n)) ∂μ n)
      atTop (𝓝 1) := by
  have h := ((Real.continuous_sqrt.tendsto 1).comp (hFExp (2 * t))).mul
    ((Real.continuous_sqrt.tendsto 1).comp (hGExp (2 * t)))
  simp only [Real.sqrt_one, one_mul, Function.comp_def] at h
  have hB : ∀ᶠ n in atTop,
      let J (x : X n) := Real.exp (t * (F n x + G n x - ∫ y, (F n y + G n y) ∂μ n))
      1 ≤ (∫ x, J x ∂μ n) ∧ (∫ x, J x ∂μ n) ≤
        Real.sqrt (∫ x, Real.exp ((2 * t) * (F n x - ∫ y, F n y ∂μ n)) ∂μ n) *
        Real.sqrt (∫ x, Real.exp ((2 * t) * (G n x - ∫ y, G n y ∂μ n)) ∂μ n) := by
    filter_upwards [hBound] with n hn
    let U (x : X n) := t * (F n x - ∫ y, F n y ∂μ n)
    let V (x : X n) := t * (G n x - ∫ y, G n y ∂μ n)
    have hFi : Integrable (F n) (μ n) := integrable_of_measurable_abs_le (hF n) hn.1.choose_spec
    have hGi : Integrable (G n) (μ n) := integrable_of_measurable_abs_le (hG n) hn.2.choose_spec
    have hUM : Measurable U := ((hF n).sub_const _).const_mul _
    have hVM : Measurable V := ((hG n).sub_const _).const_mul _
    have hU₂ : Integrable (fun x ↦ Real.exp (2 * U x)) (μ n) := by
      refine integrable_exp_of_measurable_abs_le (hUM.const_mul 2)
        (M := 2 * |t| * (hn.1.choose + |∫ y, F n y ∂μ n|)) fun x ↦ ?_
      unfold U
      rw [abs_mul, abs_mul t, abs_of_pos (by norm_num : 0 < (2 : ℝ)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hn.1.choose_spec x) le_rfl)) (by positivity)
    have hV₂ : Integrable (fun x ↦ Real.exp (2 * V x)) (μ n) := by
      refine integrable_exp_of_measurable_abs_le (hVM.const_mul 2)
        (M := 2 * |t| * (hn.2.choose + |∫ y, G n y ∂μ n|)) fun x ↦ ?_
      unfold V
      rw [abs_mul, abs_mul t, abs_of_pos (by norm_num : 0 < (2 : ℝ)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hn.2.choose_spec x) le_rfl)) (by positivity)
    obtain ⟨hI, hL⟩ := integrable_integral_exp_add_le hUM hVM hU₂ hV₂
    let J (x : X n) := Real.exp (t * (F n x + G n x - ∫ y, (F n y + G n y) ∂μ n))
    have he : J = fun x ↦ Real.exp (U x + V x) := by
      funext x
      unfold J U V
      rw [integral_add hFi hGi]
      congr 1
      ring
    have hJI : Integrable J (μ n) := by rw [he]; exact hI
    refine ⟨one_le_integral_exp_centered (hFi.add hGi) (show Integrable J (μ n) from hJI), ?_⟩
    change (∫ x, J x ∂μ n) ≤ _
    rw [he]
    simpa only [U, V, mul_assoc] using hL
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (hB.mono fun _ hn ↦ hn.1)
    (hB.mono fun _ hn ↦ hn.2)

end NHBandPoisson
