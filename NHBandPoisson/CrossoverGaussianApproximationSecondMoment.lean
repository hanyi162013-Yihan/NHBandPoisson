module

public import NHBandPoisson.CrossoverGaussianApproximationLimit
public import NHBandPoisson.SquareMomentComparison

/-! When the approximating Gaussian CLTs also carry their second
moments, the L² approximation identifies the variance of the limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory

namespace NHBandPoisson

private theorem sqrt_integral_sq_triangle {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω→ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Real.sqrt (∫ x,X x^2 ∂μ)≤Real.sqrt (∫ x,Y x^2 ∂μ)+Real.sqrt (∫ x,(X x-Y x)^2 ∂μ) := by
  let D (x : Ω) := X x-Y x
  let A := ∫ x,X x^2 ∂μ
  let B := ∫ x,Y x^2 ∂μ
  let C := ∫ x,D x^2 ∂μ
  have hD : MemLp D 2 μ := hX.sub hY
  have hI : Integrable (fun x ↦ Y x*D x) μ := hY.integrable_mul hD
  have hf : (fun x ↦ X x^2)=(fun x ↦ (Y x^2+2*(Y x*D x))+D x^2) :=
    funext fun x ↦ by unfold D; ring
  have hExp : A=B+2*(∫ x,Y x*D x ∂μ)+C := by
    unfold A
    rw [hf]
    erw [integral_add (hY.integrable_sq.add (hI.const_mul (2:ℝ))) hD.integrable_sq,
      integral_add hY.integrable_sq (hI.const_mul (2:ℝ)),integral_const_mul]
  have hB : 0≤B := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0≤C := integral_nonneg fun _ ↦ sq_nonneg _
  have hCross : (∫ x,Y x*D x ∂μ)≤Real.sqrt B*Real.sqrt C := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [norm_mul] using integral_mul_norm_le_sqrt_integral_sq hY hD
  change Real.sqrt A≤Real.sqrt B+Real.sqrt C
  apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
  nlinarith only [hExp,hCross,Real.sq_sqrt hB,Real.sq_sqrt hC]

theorem abs_sqrt_integral_sq_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω→ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |Real.sqrt (∫ x,X x^2 ∂μ)-Real.sqrt (∫ x,Y x^2 ∂μ)|≤
      Real.sqrt (∫ x,(X x-Y x)^2 ∂μ) := by
  have h₁ := sqrt_integral_sq_triangle hX hY
  have h₂ := sqrt_integral_sq_triangle hY hX
  have h : (fun x ↦ (Y x-X x)^2)=(fun x ↦ (X x-Y x)^2) := funext fun x ↦ by ring
  rw [h] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

private theorem charFun_gaussianReal_zero_at_one (v : ℝ≥0) :
    charFun (gaussianReal 0 v) 1=(Real.exp (-(v:ℝ)/2):ℂ) := by
  rw [charFun_gaussianReal,Complex.ofReal_exp]
  congr 1
  norm_num
  ring

set_option maxHeartbeats 9800000 in
theorem exists_gaussianLimit_and_secondMoment_of_L2_approximations
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (X : ∀ n,Ω n→ℝ) (Y : ℕ→∀ n,Ω n→ℝ)
    (hX : ∀ n,MemLp (X n) 2 (μ n)) (hY : ∀ k n,MemLp (Y k n) 2 (μ n))
    (v : ℕ→ℝ≥0) (B : ℝ≥0) (hv : ∀ k,v k≤B)
    (hG : ∀ k,TendstoInDistribution (Y k) atTop (id : ℝ→ℝ) μ (gaussianReal 0 (v k)))
    (hMoment : ∀ k,Tendsto (fun n ↦ ∫ x,(Y k n x)^2 ∂μ n) atTop (𝓝 (v k:ℝ)))
    (δ : ℕ→ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hApprox : ∀ k,∀ᶠ n in atTop,(∫ x,(X n x-Y k n x)^2 ∂μ n)≤δ k) :
    ∃ σ : ℝ≥0,σ≤B ∧ TendstoInDistribution X atTop (id : ℝ→ℝ) μ (gaussianReal 0 σ) ∧
      Tendsto (fun n ↦ ∫ x,(X n x)^2 ∂μ n) atTop (𝓝 (σ:ℝ)) := by
  obtain ⟨σ,hσ,hDistrib⟩ := exists_tendstoInDistribution_gaussian_of_L2_approximations
    μ X Y hX hY v B hv hG δ hδ hApprox
  refine ⟨σ,hσ,hDistrib,?_⟩
  let C (w : ℝ≥0) := Real.exp (-(w:ℝ)/2)
  have hCompare (k : ℕ) : |C (v k)-C σ|≤2*Real.sqrt (δ k) := by
    have h₁ := (hG k).tendsto_charFun 1
    have h₂ := hDistrib.tendsto_charFun 1
    have hN := (h₂.sub h₁).norm
    simp only [Measure.map_id,charFun_gaussianReal_zero_at_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs] at hN
    rw [abs_sub_comm] at hN
    apply le_of_tendsto hN
    filter_upwards [hApprox k] with n hn
    have h := norm_charFun_map_sub_le_sqrt_integral_sq_sub (hX n) (hY k n) 1
    exact h.trans (by rw [abs_one,mul_one]; gcongr)
  have hSmall : Tendsto (fun k ↦ Real.sqrt (δ k)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hδ
    rw [Real.sqrt_zero] at h
    exact h
  have hExp : Tendsto (fun k ↦ C (v k)) atTop (𝓝 (C σ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hh := (hSmall.const_mul 2).eventually_lt_const (by simpa using hε)
    filter_upwards [hh] with k hk
    rw [Real.dist_eq]
    exact (hCompare k).trans_lt hk
  have hV : Tendsto (fun k ↦ (v k:ℝ)) atTop (𝓝 (σ:ℝ)) := by
    have hLog : Tendsto (fun k ↦ Real.log (C (v k))) atTop (𝓝 (Real.log (C σ))) :=
      (Real.continuousAt_log (Real.exp_pos (-(σ:ℝ)/2)).ne').tendsto.comp hExp
    simp only [C,Real.log_exp] at hLog
    have h (x : ℝ) : (-2:ℝ)*(-x/2)=x := by ring
    simpa only [h] using hLog.const_mul (-2)
  let R (n : ℕ) := Real.sqrt (∫ x,(X n x)^2 ∂μ n)
  have hR : Tendsto R atTop (𝓝 (Real.sqrt (σ:ℝ))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hh : 0<ε/3 := by positivity
    have hV' : Tendsto (fun k ↦ Real.sqrt (v k:ℝ)) atTop (𝓝 (Real.sqrt (σ:ℝ))) :=
      (Real.continuous_sqrt.tendsto _).comp hV
    obtain ⟨k,hk,hk'⟩ := ((hSmall.eventually_lt_const hh).and (Metric.tendsto_nhds.mp hV' _ hh)).exists
    have hY' : Tendsto (fun n ↦ Real.sqrt (∫ x,(Y k n x)^2 ∂μ n)) atTop (𝓝 (Real.sqrt (v k:ℝ))) :=
      (Real.continuous_sqrt.tendsto _).comp (hMoment k)
    filter_upwards [hApprox k,Metric.tendsto_nhds.mp hY' _ hh] with n hn hn'
    let r := Real.sqrt (∫ x,(Y k n x)^2 ∂μ n)
    have hD : dist (R n) r≤Real.sqrt (δ k) := by
      rw [Real.dist_eq]
      exact (abs_sqrt_integral_sq_sub_le (hX n) (hY k n)).trans (Real.sqrt_le_sqrt hn)
    have h₁ := dist_triangle (R n) r (Real.sqrt (σ:ℝ))
    have h₂ := dist_triangle r (Real.sqrt (v k:ℝ)) (Real.sqrt (σ:ℝ))
    change dist r (Real.sqrt (v k:ℝ)) < ε/3 at hn'
    linarith
  simpa only [R,Real.sq_sqrt (by positivity : 0≤(σ:ℝ)),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] using hR.pow 2

end NHBandPoisson
