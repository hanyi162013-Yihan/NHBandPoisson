module

public import NHBandPoisson.OpenPathTwoFifthsEndpointSymmetry
public import NHBandPoisson.OpenPathCompensatedEndpointCoshLimit

/-! The homogeneous open Gibbs endpoint has a second-order exponential
moment expansion, including the negative moment after the terminal tilt. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace NHBandPoisson

def openPathTwoFifthsEndpointMoment (n : ℕ) (W : ℝ) (hW : 1 ≤ W) (t : ℝ) : ℝ :=
  ∫ y, Real.exp (t * ∑ i, y i) ∂(openPathTwoFifthsGibbsProbabilityLaw n W hW : Measure (Fin (n + 1) → ℝ))

theorem openPathTwoFifthsEndpointMoment_eq_integral_div (n : ℕ) (W : ℝ) (hW : 1 ≤ W) (t : ℝ) :
    openPathTwoFifthsEndpointMoment n W hW t =
      (∫ x : Fin (n + 1) → ℝ, scaledOpenPathCompensatedDensity (2 / 5) (2 / 5) W (openPathEndpointLogTilt t) x) /
        ∫ x : Fin (n + 1) → ℝ, scaledOpenPathCompensatedDensity (2 / 5) (2 / 5) W (fun _ ↦ 0) x := by
  let q : ℝ := 2 / 5
  let X := Fin (n + 1) → ℝ
  let μ := openPathTwoFifthsGibbsProbabilityLaw n W hW
  let T (y : X) (i : Fin (n + 1)) := Real.sqrt W * y i
  let E (x : X) := Real.exp (t * scaledOpenPathEndpoint W x)
  let f := scaledOpenPathCompensatedDensity (n := n) q q W (fun _ ↦ 0)
  have hWp := zero_lt_one.trans_le hW
  have hs := Real.sqrt_pos.mpr hWp
  have hTS (y : X) : scaledOpenPathEndpoint W (T y) = ∑ i, y i := by
    unfold scaledOpenPathEndpoint T
    rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hT : Measurable T := by unfold T X; fun_prop
  have hE : Measurable E := by unfold E scaledOpenPathEndpoint X; fun_prop
  have hf : Integrable f := integrable_scaledOpenPathCompensatedDensity (L := 0)
    (by norm_num [q]) (by norm_num [q]) (by norm_num [q]) (by norm_num [q]) hW
    (by positivity [openPathCoercivityConstant_pos (by norm_num : (2 / 5 : ℝ) < 2 / 3)])
    measurable_const (fun _ ↦ by simp)
  have hScale : (μ : Measure X).map T = scaledOpenPathCompensatedProbabilityLaw q q W
      (fun _ ↦ 0) measurable_const hf := by
    change ((μ.map T : ProbabilityMeasure X) : Measure X) = _
    apply congrArg (fun P : ProbabilityMeasure X ↦ (P : Measure X))
    unfold μ
    rw [openPathTwoFifthsGibbsProbabilityLaw_eq_compensated]
    exact openPathCompensatedGibbsProbabilityLaw_map_scale q q W hWp (fun _ ↦ 0) measurable_const
      (integrable_openPathTwoFifthsCompensatedGibbsDensity hW n) hf
  calc
    _ = ∫ y, E (T y) ∂(μ : Measure X) := by
      apply integral_congr_ae
      refine ae_of_all _ fun y ↦ ?_
      change Real.exp (t * ∑ i, y i) = Real.exp (t * scaledOpenPathEndpoint W (T y))
      rw [hTS]
    _ = ∫ x, E x ∂((μ : Measure X).map T) := (integral_map hT.aemeasurable hE.aestronglyMeasurable).symm
    _ = (∫ x, f x * E x) / ∫ x, f x := by
      rw [hScale]
      exact integral_normalizedPositiveDensityLaw_eq_div volume
        (measurable_scaledOpenPathCompensatedDensity q q W measurable_const) hf (fun _ ↦ Real.exp_pos _) E
    _ = _ := by
      unfold E f
      simp_rw [← scaledOpenPathCompensatedDensity_endpointTilt]
      rfl

theorem tendsto_openPathTwoFifthsEndpointMoment_sub_one_div_ratio
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * Real.sqrt (Real.log (W n) / W n)) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ (openPathTwoFifthsEndpointMoment (k n) (W n) (hW n) t - 1) /
      (((k n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 (5 * t ^ 2 / 4)) := by
  let q : ℝ := 2 / 5
  let F (s : ℝ) (n : ℕ) := scaledOpenPathCompensatedDensity q q (W n) (openPathEndpointLogTilt (n := k n) s)
  let f (n : ℕ) := scaledOpenPathCompensatedDensity (n := k n) q q (W n) (fun _ ↦ 0)
  let A (n : ℕ) := ∫ x, f n x
  have hf (n : ℕ) : Integrable (f n) :=
    integrable_scaledOpenPathCompensatedDensity (L := 0) (by norm_num [q]) (by norm_num [q])
      (by norm_num [q]) (by norm_num [q]) (hW n)
      (by positivity [openPathCoercivityConstant_pos (by norm_num : (2 / 5 : ℝ) < 2 / 3)])
      measurable_const (fun _ ↦ by simp)
  have hA (n : ℕ) : 0 < A n := integral_pos_of_measurable_pos volume
    (measurable_scaledOpenPathCompensatedDensity q q (W n) measurable_const) (hf n) (fun _ ↦ Real.exp_pos _)
  have hF (s : ℝ) : ∀ᶠ n in atTop, Integrable (F s n) :=
    eventually_integrable_scaledOpenPathCompensatedDensity_endpointTilt (by norm_num [q]) (by norm_num [q])
      (by norm_num [q]) (by norm_num [q]) k W hW hWidth s
  have hI (n : ℕ) : (∫ x, F t n x) = ∫ x, F (-t) n x := by
    have h : openPathTwoFifthsEndpointMoment (k n) (W n) (hW n) t =
        openPathTwoFifthsEndpointMoment (k n) (W n) (hW n) (-t) :=
      integral_exp_endpoint_openPathTwoFifthsGibbs_eq_neg (k n) (W n) (hW n) t
    rw [openPathTwoFifthsEndpointMoment_eq_integral_div, openPathTwoFifthsEndpointMoment_eq_integral_div] at h
    exact (div_left_inj' (hA n).ne').mp h
  have h := tendsto_integral_openPathCompensatedDensity_mul_cosh_sub_one
    (q := q) (r := q) (by norm_num [q]) (by norm_num [q]) (by norm_num [q]) (by norm_num [q])
    k hk W hW hWidth hScale t
  rw [show (t ^ 2 / 2) * (3 / (2 * (1 - q))) = 5 * t ^ 2 / 4 by norm_num [q]; ring] at h
  refine h.congr' ?_
  filter_upwards [hF t, hF (-t)] with n hu hv
  change (∫ x, f n x * (Real.cosh (t * scaledOpenPathEndpoint (W n) x) - 1)) / A n / _ =
    (openPathTwoFifthsEndpointMoment (k n) (W n) (hW n) t - 1) / _
  have hE (x : Fin (k n + 1) → ℝ) :
      f n x * (Real.cosh (t * scaledOpenPathEndpoint (W n) x) - 1) =
        (F t n x + F (-t) n x) / 2 - f n x :=
    scaledOpenPathCompensatedDensity_mul_endpoint_cosh_sub_one q q (W n) t x
  simp_rw [hE]
  have hPlus : Integrable (fun x ↦ (F t n x + F (-t) n x) / 2) := (hu.add hv).div_const _
  rw [integral_sub hPlus (hf n), integral_div, integral_add (f := F t n) (g := F (-t) n) hu hv, ← hI n,
    show ((∫ x, F t n x) + (∫ x, F t n x)) / 2 = ∫ x, F t n x by ring]
  rw [openPathTwoFifthsEndpointMoment_eq_integral_div]
  change ((∫ x, F t n x) - A n) / A n / _ = ((∫ x, F t n x) / A n - 1) / _
  rw [sub_div, div_self (hA n).ne']

/-- Its width-rescaled deficit is fifteen sixty-fourths for the
homogeneous Gibbs law with terminal tilt. -/
theorem tendsto_openPathTwoFifthsTiltedNegativeEndpointMoment_deficit
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 1 ≤ W n)
    (hWidth : Tendsto W atTop atTop)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) * Real.sqrt (Real.log (W n) / W n)) atTop (𝓝 0)) :
    let μ (n : ℕ) : Measure (Fin (k n + 1) → ℝ) := openPathTwoFifthsGibbsProbabilityLaw (k n) (W n) (hW n)
    Tendsto (fun n ↦ (1 - (∫ y, Real.exp (-(3 / 4) * ∑ i, y i)
      ∂(μ n).tilted (fun y ↦ (∑ i, y i) / 2))) / (((k n + 1 : ℕ) : ℝ) / W n)) atTop (𝓝 (15 / 64)) := by
  intro μ
  let p (n : ℕ) := ((k n + 1 : ℕ) : ℝ) / W n
  let A (t : ℝ) (n : ℕ) := openPathTwoFifthsEndpointMoment (k n) (W n) (hW n) t
  let D (t : ℝ) (n : ℕ) := (A t n - 1) / p n
  have hp : Tendsto p atTop (𝓝 0) :=
    (openPathGaussianShellCutoff_limits (q := 2 / 5) (by norm_num) (by norm_num) k W hW hWidth hScale).2.2.2.2.2
  have hD (t : ℝ) : Tendsto (D t) atTop (𝓝 (5 * t ^ 2 / 4)) :=
    tendsto_openPathTwoFifthsEndpointMoment_sub_one_div_ratio k hk W hW hWidth hScale t
  have hp₁ (n : ℕ) : 0 < p n := div_pos (by positivity) (zero_lt_one.trans_le (hW n))
  have hA (t : ℝ) : Tendsto (A t) atTop (𝓝 1) := by
    have h := ((hD t).mul hp).add_const 1
    rw [mul_zero, zero_add] at h
    refine h.congr fun n ↦ ?_
    change (A t n - 1) / p n * p n + 1 = A t n
    rw [div_mul_cancel₀ _ (hp₁ n).ne', sub_add_cancel]
  have hNum := (hD (1 / 2)).sub (hD (1 / 4))
  have h := hNum.div (hA (1 / 2)) one_ne_zero
  rw [show (5 * ((1 / 2 : ℝ) ^ 2) / 4 - 5 * ((1 / 4 : ℝ) ^ 2) / 4) / 1 = 15 / 64 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [(hA (1 / 2)).eventually (Ioi_mem_nhds zero_lt_one)] with n hAn
  change (D (1 / 2) n - D (1 / 4) n) / A (1 / 2) n =
    (1 - (∫ y, Real.exp (-(3 / 4) * ∑ i, y i) ∂(μ n).tilted (fun y ↦ (∑ i, y i) / 2))) / p n
  rw [integral_exp_neg_threeQuarters_endpoint_openPathTwoFifthsTilt_eq_ratio (k n) (W n) (hW n)]
  change ((A (1 / 2) n - 1) / p n - (A (1 / 4) n - 1) / p n) / A (1 / 2) n =
    (1 - A (1 / 4) n / A (1 / 2) n) / p n
  field_simp [(hp₁ n).ne', (show 0 < A (1 / 2) n from hAn).ne']
  ring

end NHBandPoisson
