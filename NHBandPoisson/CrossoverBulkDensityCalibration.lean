module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Calibration of the rank-one microscopic intensity from bulk
tests of the expected empirical spectral measure, as in Theorem 16.1. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

private theorem exists_crossoverBulkDensity_positiveTest (U : Set ℂ) (hU : IsOpen U)
    {z : ℂ} (hz : z∈U) :
    ∃ φ : ℂ → ℝ, Continuous φ ∧ HasCompactSupport φ ∧ tsupport φ⊆U ∧
      (∀ x, 0≤φ x) ∧ 0<φ z := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU z hz
  let φ (w : ℂ) := max 0 (r/2-dist w z)
  have hφ : Continuous φ := continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hs : Function.support φ⊆Metric.closedBall z (r/2) := by
    intro w hw
    apply Metric.mem_closedBall.mpr
    by_contra! hn
    exact hw (max_eq_left (by linarith only [hn]))
  have hc : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) hs
  have hts : tsupport φ⊆Metric.closedBall z (r/2) :=
    closure_minimal hs Metric.isClosed_closedBall
  refine ⟨φ,hφ,hc,hts.trans ((Metric.closedBall_subset_ball (by linarith only [hr])).trans hball),
    fun _ ↦ le_max_left _ _,?_⟩
  simp [φ,hr]

private theorem crossoverBulkDensity_nonpos_of_test
    {U : Set ℂ} (hU : IsOpen U) (f : ℂ → ℝ) (hf : Continuous f)
    (hTest : ∀ φ : ℂ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ⊆U →
      (∀ x, 0≤φ x) → ∫ x, φ x*f x≤0) :
    ∀ z∈U, f z≤0 := by
  intro z hz
  by_contra! hpos
  let V := U∩{x | 0<f x}
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_const hf)
  obtain ⟨φ,hφ,hc,hSub,hNonneg,hφz⟩ := exists_crossoverBulkDensity_positiveTest V hV
    (show z∈V from ⟨hz,hpos⟩)
  have hProd : Continuous (fun x ↦ φ x*f x) := hφ.mul hf
  have hC : HasCompactSupport (fun x ↦ φ x*f x) := hc.mul_right
  have hn (x : ℂ) : 0≤φ x*f x := by
    by_cases hx : φ x=0
    · simp [hx]
    · have hs : x∈V := hSub (subset_closure (show x∈Function.support φ from hx))
      exact mul_nonneg (hNonneg x) hs.2.le
  have hPos := integral_pos_of_integrable_nonneg_nonzero hProd
    (hProd.integrable_of_hasCompactSupport (μ:=volume) hC) hn (x:=z) (mul_pos hφz hpos).ne'
  exact hPos.not_ge (hTest φ hφ hc (hSub.trans inter_subset_left) hNonneg)

theorem crossoverBulkDensity_eq_const_of_tests {U : Set ℂ} (hU : IsOpen U)
    (f : ℂ → ℝ) (hf : Continuous f) (c : ℝ)
    (hTest : ∀ φ : ℂ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ⊆U →
      (∀ x, 0≤φ x) → (∫ x, φ x*f x)=c*(∫ x, φ x)) :
    EqOn f (fun _ ↦ c) U := by
  have h₁ := crossoverBulkDensity_nonpos_of_test hU (fun x ↦ f x-c) (hf.sub continuous_const)
  have h₂ := crossoverBulkDensity_nonpos_of_test hU (fun x ↦ c-f x) (continuous_const.sub hf)
  have hDiff (φ : ℂ → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) (hSub : tsupport φ⊆U)
      (hn : ∀ x, 0≤φ x) :
      (∫ x, φ x*f x)-(∫ x, φ x*c)=0 := by
    rw [hTest φ hφ hc hSub hn,integral_mul_const,mul_comm,sub_self]
  have hIntegrable (φ : ℂ → ℝ) (hφ : Continuous φ) (hC : HasCompactSupport φ)
      (g : ℂ → ℝ) (hg : Continuous g) : Integrable (fun x ↦ φ x*g x) :=
    (hφ.mul hg).integrable_of_hasCompactSupport hC.mul_right
  intro z hz
  refine le_antisymm ?_ ?_
  · apply sub_nonpos.mp (h₁ ?_ z hz)
    intro φ hφ hc hSub hn
    simp_rw [mul_sub]
    rw [integral_sub (hIntegrable _ hφ hc f hf) (hIntegrable _ hφ hc (fun _ ↦ c) continuous_const)]
    exact (hDiff φ hφ hc hSub hn).le
  · apply sub_nonpos.mp (h₂ ?_ z hz)
    intro φ hφ hc hSub hn
    simp_rw [mul_sub]
    rw [integral_sub (hIntegrable _ hφ hc (fun _ ↦ c) continuous_const) (hIntegrable _ hφ hc f hf)]
    exact (sub_eq_zero.mpr (sub_eq_zero.mp (hDiff φ hφ hc hSub hn)).symm).le

private theorem tendsto_crossoverBulkDensity_test_of_uniform
    (p : ℂ → ℝ) (hp : Continuous p) (q : ℕ → ℂ → ℝ) (hq : ∀ n, Continuous (q n))
    (φ : ℂ → ℝ) (hφ : Continuous φ) (hComp : HasCompactSupport φ)
    (hUnif : TendstoUniformlyOn q p atTop (tsupport φ)) :
    Tendsto (fun n ↦ ∫ x, φ x*q n x) atTop (𝓝 (∫ x, φ x*p x)) := by
  let M (x : ℂ) := |φ x| * (1+|p x|)
  have hM : Integrable M := (hφ.abs.mul (continuous_const.add hp.abs)).integrable_of_hasCompactSupport
    hComp.abs.mul_right
  refine tendsto_integral_filter_of_dominated_convergence M ?_ ?_ hM ?_
  · exact Eventually.of_forall fun n ↦ (hφ.mul (hq n)).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUnif 1 zero_lt_one] with n hn
    apply Eventually.of_forall
    intro x
    by_cases hx : x∈tsupport φ
    · have h₁ : |q n x-p x|<1 := by simpa only [Real.dist_eq,abs_sub_comm] using hn x hx
      have h₂ : |q n x|≤1+|p x| := (abs_sub_abs_le_abs_sub _ _).trans h₁.le |> fun h ↦ by linarith only [h]
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
    · have hx₀ : φ x=0 := by
        by_contra h
        exact hx (subset_closure (show x∈Function.support φ from h))
      simp [M,hx₀]
  · apply Eventually.of_forall
    intro x
    by_cases hx : x∈tsupport φ
    · exact tendsto_const_nhds.mul (hUnif.tendsto_at hx)
    · have hx₀ : φ x=0 := by
        by_contra h
        exact hx (subset_closure (show x∈Function.support φ from h))
      simp only [hx₀,zero_mul]
      exact tendsto_const_nhds

/-- A locally uniform relative density and a constant bulk weak
limit fix the absolute intensity, including along moving sources. -/
theorem crossoverBulkDensity_calibrate {U : Set ℂ} (hU : IsOpen U)
    (z₀ : ℂ) (hz₀ : z₀∈U) (c : ℝ)
    (a : ℕ → ℝ) (q : ℕ → ℂ → ℝ) (p : ℂ → ℝ)
    (hp : Continuous p) (hpp : ∀ x∈U, 0<p x) (hNorm : p z₀=1)
    (hq : ∀ n, Continuous (q n))
    (hUnif : ∀ K : Set ℂ, IsCompact K → K⊆U → TendstoUniformlyOn q p atTop K)
    (hWeak : ∀ φ : ℂ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ⊆U →
      (∀ x, 0≤φ x) → Tendsto (fun n ↦ ∫ x, φ x*(a n*q n x)) atTop (𝓝 (c*∫ x, φ x))) :
    Tendsto a atTop (𝓝 c) ∧
      ∀ z : ℕ → ℂ, ∀ x∈U, Tendsto z atTop (𝓝 x) →
        Tendsto (fun n ↦ a n*q n (z n)) atTop (𝓝 c) := by
  let T (φ : ℂ → ℝ) (n : ℕ) := ∫ x, φ x*q n x
  let P (φ : ℂ → ℝ) := ∫ x, φ x*p x
  have hL (φ : ℂ → ℝ) (hφ : Continuous φ) (hComp : HasCompactSupport φ) (hSub : tsupport φ⊆U) :
      Tendsto (T φ) atTop (𝓝 (P φ)) :=
    tendsto_crossoverBulkDensity_test_of_uniform p hp q hq φ hφ hComp (hUnif _ hComp hSub)
  have hW (φ : ℂ → ℝ) (hφ : Continuous φ) (hComp : HasCompactSupport φ) (hSub : tsupport φ⊆U)
      (hNonneg : ∀ x, 0≤φ x) :
      Tendsto (fun n ↦ a n*T φ n) atTop (𝓝 (c*∫ x, φ x)) := by
    convert hWeak φ hφ hComp hSub hNonneg using 1
    funext n
    unfold T
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by ring
  obtain ⟨φ,hφ,hComp,hSub,hNonneg,hφz⟩ := exists_crossoverBulkDensity_positiveTest U hU hz₀
  have hPos : 0<P φ := by
    have hProd (x : ℂ) : 0≤φ x*p x := by
      by_cases hx : φ x=0
      · simp [hx]
      · exact mul_nonneg (hNonneg x) (hpp x (hSub (subset_closure (show x∈Function.support φ from hx)))).le
    exact integral_pos_of_integrable_nonneg_nonzero (hφ.mul hp)
      ((hφ.mul hp).integrable_of_hasCompactSupport hComp.mul_right) hProd
      (mul_pos hφz (hpp z₀ hz₀)).ne'
  let b := (c*(∫ x, φ x))/(P φ)
  have ha : Tendsto a atTop (𝓝 b) := by
    have h₁ := (hW φ hφ hComp hSub hNonneg).div (hL φ hφ hComp hSub) hPos.ne'
    have h₂ := (hL φ hφ hComp hSub).eventually_ne hPos.ne'
    refine h₁.congr' ?_
    filter_upwards [h₂] with n hn
    exact mul_div_cancel_right₀ (a n) hn
  have hC : EqOn (fun x ↦ b*p x) (fun _ ↦ c) U := by
    apply crossoverBulkDensity_eq_const_of_tests hU _ (hp.const_mul b)
    intro g hg hKg hSg hNg
    rw [show (fun x ↦ g x*(b*p x))=fun x ↦ b*(g x*p x) by funext x; ring,integral_const_mul]
    exact tendsto_nhds_unique (ha.mul (hL g hg hKg hSg)) (hW g hg hKg hSg hNg)
  have hb : b=c := by simpa only [hNorm,mul_one] using hC hz₀
  rw [hb] at ha hC
  refine ⟨ha,fun z x hx hz ↦ ?_⟩
  obtain ⟨r,hr,hR⟩ := Metric.isOpen_iff.mp hU x hx
  let K := Metric.closedBall x (r/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K⊆U := (Metric.closedBall_subset_ball (by linarith only [hr])).trans hR
  have hzK : ∀ᶠ n in atTop, z n∈K :=
    (hz.eventually (Metric.closedBall_mem_nhds x (half_pos hr)))
  have hNear : Tendsto (fun n ↦ q n (z n)-p (z n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hUnif K hK hKU) ε hε,hzK] with n hn hzn
    simpa only [Real.dist_eq,sub_zero,abs_sub_comm] using hn (z n) hzn
  have hpz := hp.continuousAt.tendsto.comp hz
  have hqz : Tendsto (fun n ↦ q n (z n)) atTop (𝓝 (p x)) := by
    have h := hNear.add hpz
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h
  have hFinal := ha.mul hqz
  have hValue : c*p x=c := hC hx
  rwa [hValue] at hFinal

end NHBandPoisson
