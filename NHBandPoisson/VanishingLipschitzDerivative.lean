module

public import NHBandPoisson.IndependentCenteredShiftTailError
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.Compact

/-! A function with a finite limit along a translation-invariant filter
has vanishing derivative when the derivative is Lipschitz. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace NHBandPoisson

theorem tendsto_zero_of_lipschitz_derivative_of_tendsto
    {l : Filter ℝ} {f g : ℝ → ℝ} {L b : ℝ} (hb : 0 ≤ b)
    (hShift : ∀ d : ℝ, Tendsto (fun x : ℝ ↦ x+d) l l)
    (hf : Tendsto f l (𝓝 L)) (hD : ∀ x, HasDerivAt f (g x) x)
    (hLip : ∀ x y, |g x-g y| ≤ b*|x-y|) :
    Tendsto g l (𝓝 0) := by
  have hg : Continuous g := by
    have h : LipschitzWith b.toNNReal g := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [Real.coe_toNNReal _ hb,Real.dist_eq,Real.dist_eq]
      exact hLip s t
    exact h.continuous
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε/(2*(b+1))
  have hb' : 0 < 2*(b+1) := by positivity
  have hd : 0 < d := div_pos hε hb'
  have hBd : b*d ≤ ε/2 := by
    have hE : d*(2*(b+1)) = ε := div_mul_cancel₀ _ hb'.ne'
    nlinarith
  have hT : Tendsto (fun x ↦ |f (x+d)-f x|) l (𝓝 0) := by
    have h := ((hf.comp (hShift d)).sub hf).abs
    simpa only [Function.comp_def,sub_self,abs_zero] using h
  filter_upwards [hT.eventually (gt_mem_nhds (show 0 < d*(ε/2) by positivity))] with x hSmall
  have hh := abs_intervalIntegral_sub_mul_le_of_lipschitz hb hLip (x+d) x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hD t) (hg.intervalIntegrable _ _),
    show x-(x+d) = -d by ring] at hh
  have he : d*g x = (f x-f (x+d)-(-d)*g x)+(f (x+d)-f x) := by ring
  have h := abs_add_le (f x-f (x+d)-(-d)*g x) (f (x+d)-f x)
  rw [← he,abs_mul,abs_of_nonneg hd.le] at h
  have hG : d*|g x| < d*ε := by
    calc
      _ ≤ b*(-d)^2+|f (x+d)-f x| := h.trans (add_le_add hh le_rfl)
      _ < b*(-d)^2+d*(ε/2) := add_lt_add_of_le_of_lt le_rfl hSmall
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hBd hd.le]
  rw [Real.dist_eq,sub_zero]
  by_contra! h
  exact hG.not_ge (mul_le_mul_of_nonneg_left h hd.le)

theorem exists_eq_iSup_abs_of_tendsto_zero_at_ends
    {f : ℝ → ℝ} (hf : Continuous f) (hTop : Tendsto f atTop (𝓝 0))
    (hBot : Tendsto f atBot (𝓝 0)) {x₀ : ℝ} (h₀ : 0 < |f x₀|) :
    ∃ x : ℝ, |f x| = ⨆ t, |f t| := by
  let r := |f x₀|/2
  have hr : 0 < r := half_pos h₀
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hTop.abs.eventually (gt_mem_nhds (by simpa using hr)))
  obtain ⟨a,ha⟩ := eventually_atBot.mp (hBot.abs.eventually (gt_mem_nhds (by simpa using hr)))
  let u := min a x₀
  let v := max b x₀
  have hx₀ : x₀ ∈ Icc u v := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨x,hx,hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨x₀,hx₀⟩ hf.abs.continuousOn
  have hBase : |f x₀| ≤ |f x| := hMax hx₀
  have hB (t : ℝ) : |f t| ≤ |f x| := by
    by_cases ht : t ∈ Icc u v
    · exact hMax ht
    · rcases lt_or_ge t u with h | h
      · exact ((ha t (h.le.trans (min_le_left _ _))).trans (half_lt_self h₀)).le.trans hBase
      · have hv : v < t := lt_of_not_ge fun h' ↦ ht ⟨h,h'⟩
        exact ((hb t ((le_max_left _ _).trans hv.le)).trans (half_lt_self h₀)).le.trans hBase
  exact ⟨x,le_antisymm (le_ciSup ⟨|f x|,by rintro _ ⟨t,rfl⟩; exact hB t⟩ x) (ciSup_le hB)⟩

end NHBandPoisson
