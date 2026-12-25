module

public import NHBandPoisson.CrossoverRetainedWickUnitaryFullEndpoint
public import NHBandPoisson.CrossoverCompactWickOpenGridProduct
public import NHBandPoisson.CharacteristicFunctionL2Comparison

/-! The untruncated cyclic Gaussian Wick score decouples from every
continuous test of the full unitary endpoint. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k×Fin k
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 17000000 in
theorem tendsto_integral_crossoverCompactWickReadout_sub_zero {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (H : I→M)
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (U : ∀ n,(Fin (L n)×I→ℝ)→Y) (hU : ∀ n,Measurable (U n))
    (ξ : ℝ) (g : C(Y,ℂ))
    (hRetained : ∀ m : ℕ,
      let ν n := Measure.pi (fun _ : Fin (L n)×I ↦ gaussianReal 0 1)
      let B := crossoverCompactWickTerms I (Finset.range m)
      let c := crossoverCompactWickCoefficient H (crossoverScalarInfiniteARWeight q₀)
      let R n := crossoverNormalizedChannelWickSumOn B crossoverCompactWickLag crossoverCompactWickLabel c
        (crossoverRetainedWickSites (L n) ((m+1)^2) m)
      let z n (x : Fin (L n)×I→ℝ) := Complex.exp (Complex.I*(↑(ξ*R n x):ℂ))
      Tendsto (fun n ↦ (∫ x,z n x*g (U n x) ∂ν n)-(∫ x,z n x ∂ν n)*(∫ x,g (U n x) ∂ν n))
        atTop (𝓝 0)) :
    let ν n := Measure.pi (fun _ : Fin (L n)×I ↦ gaussianReal 0 1)
    let W n := crossoverCompactWickScore H (crossoverScalarARWeight (q n) (L n)) (L n)
    let s n (x : Fin (L n)×I→ℝ) := Complex.exp (Complex.I*(↑(ξ*W n x):ℂ))
    Tendsto (fun n ↦ (∫ x,s n x*g (U n x) ∂ν n)-(∫ x,s n x ∂ν n)*(∫ x,g (U n x) ∂ν n))
      atTop (𝓝 0) := by
  intro ν W s
  let B m := crossoverCompactWickTerms I (Finset.range m)
  let c := crossoverCompactWickCoefficient H (crossoverScalarInfiniteARWeight q₀)
  let Y m n := crossoverNormalizedChannelWickSumOn (B m) crossoverCompactWickLag crossoverCompactWickLabel c
    (crossoverRetainedWickSites (L n) ((m+1)^2) m)
  let z m n (x : Fin (L n)×I→ℝ) := Complex.exp (Complex.I*(↑(ξ*Y m n x):ℂ))
  have hPhase (n : ℕ) (F : (Fin (L n)×I→ℝ)→ℝ) (hF : Measurable F) :
      Measurable (fun x ↦ Complex.exp (Complex.I*(↑(ξ*F x):ℂ))) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (hF.const_mul ξ)))
  have hs (n : ℕ) : Measurable (s n) := hPhase n _ (measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _)
  have hz (m n : ℕ) : Measurable (z m n) := hPhase n _ (measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _)
  have hS (n : ℕ) (x : Fin (L n)×I→ℝ) : ‖s n x‖≤1 := (Complex.norm_exp_I_mul_ofReal _).le
  have hZ (m n : ℕ) (x : Fin (L n)×I→ℝ) : ‖z m n x‖≤1 := (Complex.norm_exp_I_mul_ofReal _).le
  let A n := compactCharacteristicCovarianceCLM (ν n) (hU n) (hs n) (hS n) g
  let Z m n := compactCharacteristicCovarianceCLM (ν n) (hU n) (hz m n) (hZ m n) g
  have hZlim (m : ℕ) : Tendsto (Z m) atTop (𝓝 0) := hRetained m
  obtain ⟨D,hD,hErr⟩ := exists_crossoverCompactWickScore_retained_sq_error
    H hδ hδ' h₀ h₀' q hq hBulk L hL
  have hBound (m : ℕ) : ∀ᶠ n in atTop,‖A n-Z m n‖≤4*‖g‖*|ξ| *Real.sqrt (D m) := by
    filter_upwards [hErr m] with n hn
    have hX₂ : MemLp (W n) 2 (ν n) := memLp_crossoverCompactWickScore _ _ _
    have hY₂ : MemLp (Y m n) 2 (ν n) := memLp_crossoverNormalizedChannelWickSumOn _ _ _ _ _
    have hD₂ := hY₂.sub hX₂
    have hAbs : Integrable (fun x ↦ |Y m n x-W n x|) (ν n) := by
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using (hD₂.integrable (by norm_num)).norm
    have hPhaseBound (x : Fin (L n)×I→ℝ) : ‖s n x-z m n x‖≤(2*|ξ|)*|Y m n x-W n x| := by
      have h := norm_exp_mul_I_sub_le (ξ*W n x) (ξ*Y m n x)
      have hEq : |ξ*W n x-ξ*Y m n x|=|ξ| * |Y m n x-W n x| := by
        rw [← mul_sub,abs_mul,abs_sub_comm (W n x)]
      simpa only [s,z,mul_comm Complex.I,hEq,mul_assoc] using h
    have hP : Integrable (fun x ↦ ‖s n x-z m n x‖) (ν n) := by
      refine (hAbs.const_mul (2*|ξ|)).mono' (((hs n).sub (hz m n)).norm.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hPhaseBound x
    refine (norm_compactCharacteristicCovarianceCLM_mark_sub_le_integral
      (ν n) (hU n) (hs n) (hz m n) (hS n) (hZ m n) g).trans ?_
    have hI : (∫ x,‖s n x-z m n x‖ ∂ν n)≤(2*|ξ|)*Real.sqrt (D m) := by
      refine (integral_mono hP (hAbs.const_mul (2*|ξ|)) hPhaseBound).trans ?_
      rw [integral_const_mul]
      have h := (integral_abs_le_sqrt_integral_sq hD₂).trans (Real.sqrt_le_sqrt hn)
      exact mul_le_mul_of_nonneg_left h (by positivity)
    exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq (by ring)
  have hD₀ : Tendsto (fun m ↦ 4*‖g‖*|ξ| *Real.sqrt (D m)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using hD.sqrt.const_mul (4*‖g‖*|ξ|)
  change Tendsto A atTop (𝓝 0)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := (hD₀.eventually_lt_const (half_pos hε)).exists
  have hSmall : ∀ᶠ n in atTop,‖Z m n‖<ε/2 := by
    have hh := (hZlim m).eventually (Metric.ball_mem_nhds 0 (half_pos hε))
    simpa only [Metric.mem_ball,dist_zero_right] using hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hBound m).and hSmall)
  refine ⟨N,fun n hn ↦ ?_⟩
  rw [dist_zero_right,show A n=A n-Z m n+Z m n by rw [sub_add_cancel]]
  have h := hN n hn
  exact (norm_add_le _ _).trans_lt ((add_lt_add (h.1.trans_lt hm) h.2).trans_eq (add_halves ε))

set_option maxHeartbeats 17000000 in
theorem tendsto_integral_crossoverCompactWickGaussianEndpoint_sub_zero [Nonempty (Fin k)]
    (H : I→M)
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (ht₀ : Tendsto t atTop (𝓝 0)) (T : ℝ) (hT : ∀ᶠ n in atTop,(L n:ℝ)*t n≤T)
    (ξ : ℝ) (g : C(G,ℂ)) :
    let ν n := Measure.pi (fun _ : Fin (L n)×I ↦ gaussianReal 0 1)
    let W n := crossoverCompactWickScore H (crossoverScalarARWeight (q n) (L n)) (L n)
    let U n (x : Fin (L n)×I→ℝ) := crossoverGaussianUnitaryPrefix (t n) x le_rfl
    let s n (x : Fin (L n)×I→ℝ) := Complex.exp (Complex.I*(↑(ξ*W n x):ℂ))
    Tendsto (fun n ↦ (∫ x,s n x*g (U n x) ∂ν n)-(∫ x,s n x ∂ν n)*(∫ x,g (U n x) ∂ν n))
      atTop (𝓝 0) := by
  intro ν W U s
  refine tendsto_integral_crossoverCompactWickReadout_sub_zero H hδ hδ' h₀ h₀'
    q hq hBulk L hL U (fun _ ↦ (continuous_crossoverGaussianUnitaryPrefix _ le_rfl).measurable) ξ g ?_
  intro m
  have hd : 0<(m+1)^2+m := by positivity
  exact tendsto_integral_crossoverRetainedWickUnitaryFullEndpoint_sub_zero hd
    (crossoverCompactWickTerms I (Finset.range m)) crossoverCompactWickLag crossoverCompactWickLabel
    (crossoverCompactWickCoefficient H (crossoverScalarInfiniteARWeight q₀))
    (fun _ hu r ↦ crossoverCompactWickLag_le hu r) L hL t ht ht₀ T hT ξ g

end NHBandPoisson
