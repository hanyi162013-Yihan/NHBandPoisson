module

public import NHBandPoisson.PoissonRatioSharpTail

/-! A lower bound from three neighboring exponential moments. For the
middle tilt a+r, the moments at a and a+2r control the contributions
below and above a narrow interval. The remaining integral bounds the
probability of that interval from below. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {S : Ω → ℝ} {τ η D : ℝ}

/-- Both signs of the centered ratio have the same quadratic exponent. -/
private theorem centered_ratio_moment
    (h : ∀ p : ℝ, |p| ≤ 1 →
      Integrable (fun X ↦ Real.exp (-p*S X)) μ ∧
      Real.exp (τ*((p^2-p)/2-η)-D)/2 ≤ (∫ X, Real.exp (-p*S X) ∂μ) ∧
      (∫ X, Real.exp (-p*S X) ∂μ) ≤ 2*Real.exp (τ*((p^2-p)/2+η)+D))
    {s : ℝ} (hs : s=1 ∨ s= -1) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    let Z := fun X ↦ s*(S X-τ/2)
    Integrable (fun X ↦ Real.exp (q*Z X)) μ ∧
    Real.exp ((q^2/2-η)*τ-D)/2 ≤ (∫ X, Real.exp (q*Z X) ∂μ) ∧
    (∫ X, Real.exp (q*Z X) ∂μ) ≤ 2*Real.exp ((q^2/2+η)*τ+D) := by
  intro Z
  have hp : |-(q*s)| ≤ 1 := by
    rcases hs with rfl|rfl <;> simpa [abs_of_nonneg hq.1] using hq.2
  obtain ⟨hi,hl,hu⟩ := h _ hp
  let c := Real.exp (-(q*s)*τ/2)
  have he : (fun X ↦ Real.exp (q*Z X)) =
      fun X ↦ c * Real.exp (- -(q*s) * S X) := by
    funext X
    unfold c Z
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he,integral_const_mul]
  have hc : 0 ≤ c := (Real.exp_pos _).le
  refine ⟨hi.const_mul c,?_,?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl hc)
    unfold c
    rw [← mul_div_assoc, ← Real.exp_add]
    rcases hs with rfl|rfl <;> ring_nf
  · refine (mul_le_mul_of_nonneg_left hu hc).trans_eq ?_
    unfold c
    rw [mul_left_comm, ← Real.exp_add]
    rcases hs with rfl|rfl <;> ring_nf

/-- The argument uses neither an absolutely continuous law for S nor a
choice of tilted probability measure. The middle interval is closed. -/
theorem sharpRatio_tilted_window_inequality [IsFiniteMeasure μ] (hS : Measurable S)
    (h : ∀ p : ℝ, |p| ≤ 1 →
      Integrable (fun X ↦ Real.exp (-p*S X)) μ ∧
      Real.exp (τ*((p^2-p)/2-η)-D)/2 ≤ (∫ X, Real.exp (-p*S X) ∂μ) ∧
      (∫ X, Real.exp (-p*S X) ∂μ) ≤ 2*Real.exp (τ*((p^2-p)/2+η)+D))
    {s : ℝ} (hs : s=1 ∨ s= -1) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (har : a+2*r ≤ 1) :
    let E := {X | s*(S X - τ/2) ∈ Icc (a*τ) ((a+2*r)*τ)}
    Real.exp (((a+r)^2/2-η)*τ-D)/2 ≤
      4*Real.exp ((((a+r)^2/2-r^2/2+η)*τ)+D) +
        μ.real E * Real.exp ((a+r)*(a+2*r)*τ) := by
  intro E
  let Z := fun X ↦ s*(S X-τ/2)
  let F (p : ℝ) := fun X ↦ Real.exp (p*Z X)
  have hZ : Measurable Z := (hS.sub_const _).const_mul _
  have hE : MeasurableSet E := hZ measurableSet_Icc
  obtain ⟨h₀,_,u₀⟩ := centered_ratio_moment h hs (q:=a) ⟨ha,by linarith⟩
  obtain ⟨h₁,l₁,_⟩ := centered_ratio_moment h hs (q:=a+r) ⟨by positivity,by linarith⟩
  obtain ⟨h₂,_,u₂⟩ := centered_ratio_moment h hs (q:=a+2*r) ⟨by positivity,har⟩
  let c₀ := Real.exp (r*a*τ)
  let c₂ := Real.exp (-r*(a+2*r)*τ)
  let M := Real.exp ((a+r)*(a+2*r)*τ)
  let G := E.indicator (fun _ ↦ M)
  have hG : Integrable G μ := (integrable_const _).indicator hE
  have hPt (X : Ω) : F (a+r) X ≤ (c₀*F a X + c₂*F (a+2*r) X) + G X := by
    have hL : 0 ≤ c₀*F a X := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hR : 0 ≤ c₂*F (a+2*r) X := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hM : 0 ≤ G X := indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) X
    by_cases hX : X ∈ E
    · unfold G
      rw [indicator_of_mem hX]
      refine le_add_of_nonneg_of_le (add_nonneg hL hR) (Real.exp_le_exp.mpr ?_)
      rw [mul_assoc (a+r)]
      exact mul_le_mul_of_nonneg_left (show Z X ≤ (a+2*r)*τ from hX.2) (by positivity)
    refine le_add_of_le_of_nonneg ?_ hM
    by_cases hLow : Z X ≤ a*τ
    · refine le_add_of_le_of_nonneg ?_ hR
      unfold c₀ F
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hLow hr.le]
    · have hHigh : (a+2*r)*τ ≤ Z X := le_of_not_ge fun he ↦ hX ⟨le_of_not_ge hLow,he⟩
      refine le_add_of_nonneg_of_le hL ?_
      unfold c₂ F
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hHigh hr.le]
  have hi₀ : Integrable (fun X ↦ c₀*F a X) μ := h₀.const_mul _
  have hi₂ : Integrable (fun X ↦ c₂*F (a+2*r) X) μ := h₂.const_mul _
  have hi₀₂ : Integrable (fun X ↦ c₀*F a X + c₂*F (a+2*r) X) μ := hi₀.add hi₂
  have hv : (∫ X, G X ∂μ) = μ.real E * M := by
    unfold G
    rw [integral_indicator hE,setIntegral_const,smul_eq_mul]
  calc
    _ ≤ ∫ X, F (a+r) X ∂μ := l₁
    _ ≤ ∫ X, (c₀*F a X + c₂*F (a+2*r) X) + G X ∂μ :=
      integral_mono h₁ ((hi₀.add hi₂).add hG) hPt
    _ = c₀*(∫ X, F a X ∂μ) + c₂*(∫ X, F (a+2*r) X ∂μ) + μ.real E * M := by
      rw [integral_add hi₀₂ hG, integral_add hi₀ hi₂, integral_const_mul,
        integral_const_mul, hv]
    _ ≤ _ := by
      refine add_le_add_left ?_ _
      refine (add_le_add (mul_le_mul_of_nonneg_left u₀ (show 0 ≤ c₀ from (Real.exp_pos _).le))
        (mul_le_mul_of_nonneg_left u₂ (show 0 ≤ c₂ from (Real.exp_pos _).le))).trans_eq ?_
      unfold c₀ c₂
      rw [mul_left_comm _ (2:ℝ), ← Real.exp_add, mul_left_comm _ (2:ℝ), ← Real.exp_add]
      ring_nf

end NHBandPoisson
