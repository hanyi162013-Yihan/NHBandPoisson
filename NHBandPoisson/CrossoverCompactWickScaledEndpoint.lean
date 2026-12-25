module

public import NHBandPoisson.CrossoverCompactWickGaussianEndpoint

/-! The endpoint factorization survives the convergent diffusion
rescaling of the compact Gaussian score. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k×Fin k
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 12000000 in
theorem exists_eventually_integral_abs_crossoverCompactWickScore_le
    (H : I→M) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (q : ℕ→ℝ) (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) :
    let ν n := Measure.pi (fun _ : Fin (L n)×I ↦ gaussianReal 0 1)
    let W n := crossoverCompactWickScore H (crossoverScalarARWeight (q n) (L n)) (L n)
    ∃ C≥0,∀ᶠ n in atTop,(∫ x,|W n x| ∂ν n)≤C := by
  intro ν W
  let C := (∑ b : Fin 2×(I×(I×I)),|crossoverCompactWickMatrixCoefficient H b|)*(12/δ^2)^3
  have hC : 0≤C := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  refine ⟨Real.sqrt (18*C^2),Real.sqrt_nonneg _,?_⟩
  filter_upwards [hBulk,hL.eventually_ge_atTop 1] with n hn hL₁
  let B := crossoverCompactWickTerms I (Finset.range (L n))
  let w := crossoverScalarARWeight (q n) (L n)
  let c := crossoverCompactWickCoefficient H w
  have hW : (∑ j∈Finset.range (L n),|w j|)≤12/δ^2 := by
    simpa only [w,Nat.Ico_zero_eq_range,pow_zero,mul_one] using
      sum_abs_crossoverScalarARWeight_tail_le hn.1 hδ hδ' hn.2
        (show 0<L n from hL₁) (Nat.zero_le (L n))
  have hCoef : (∑ b∈B,|c b|)≤C := by
    unfold B c C
    rw [sum_abs_crossoverCompactWickCoefficient]
    gcongr
  have h := integral_sq_crossoverNormalizedChannelWickSumOn_le (L:=L n)
    B crossoverCompactWickLag crossoverCompactWickLabel c Finset.univ
  have hL₀ : (L n:ℝ)≠0 := by exact_mod_cast (show 0<L n from hL₁).ne'
  simp only [Finset.card_univ,Fintype.card_fin,div_self hL₀,mul_one] at h
  have hSq : (∫ x,(W n x)^2 ∂ν n)≤18*C^2 := by
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hCoef 2) (by norm_num))
  have h₂ : MemLp (W n) 2 (ν n) := memLp_crossoverCompactWickScore _ _ _
  exact (integral_abs_le_sqrt_integral_sq h₂).trans (Real.sqrt_le_sqrt hSq)

set_option maxHeartbeats 15000000 in
theorem tendsto_integral_crossoverCompactWickScaledReadout_sub_zero {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (H : I→M) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (q : ℕ→ℝ) (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (U : ∀ n,(Fin (L n)×I→ℝ)→Y) (hU : ∀ n,Measurable (U n))
    (ξ : ℕ→ℝ) {ξ₀ : ℝ} (hξ : Tendsto ξ atTop (𝓝 ξ₀)) (g : C(Y,ℂ))
    (hFixed :
      let ν n := Measure.pi (fun _ : Fin (L n)×I ↦ gaussianReal 0 1)
      let W n := crossoverCompactWickScore H (crossoverScalarARWeight (q n) (L n)) (L n)
      let z n (x : Fin (L n)×I→ℝ) := Complex.exp (Complex.I*(↑(ξ₀*W n x):ℂ))
      Tendsto (fun n ↦ (∫ x,z n x*g (U n x) ∂ν n)-(∫ x,z n x ∂ν n)*(∫ x,g (U n x) ∂ν n))
        atTop (𝓝 0)) :
    let ν n := Measure.pi (fun _ : Fin (L n)×I ↦ gaussianReal 0 1)
    let W n := crossoverCompactWickScore H (crossoverScalarARWeight (q n) (L n)) (L n)
    let s n (x : Fin (L n)×I→ℝ) := Complex.exp (Complex.I*(↑(ξ n*W n x):ℂ))
    Tendsto (fun n ↦ (∫ x,s n x*g (U n x) ∂ν n)-(∫ x,s n x ∂ν n)*(∫ x,g (U n x) ∂ν n))
      atTop (𝓝 0) := by
  intro ν W s
  let z n (x : Fin (L n)×I→ℝ) := Complex.exp (Complex.I*(↑(ξ₀*W n x):ℂ))
  have hPhase (n : ℕ) (b : ℝ) : Measurable (fun x ↦ Complex.exp (Complex.I*(↑(b*W n x):ℂ))) := by
    have hW : Measurable (W n) := measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _
    exact Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (hW.const_mul b)))
  have hs (n : ℕ) : Measurable (s n) := hPhase n (ξ n)
  have hz (n : ℕ) : Measurable (z n) := hPhase n ξ₀
  have hS (n : ℕ) (x : Fin (L n)×I→ℝ) : ‖s n x‖≤1 := (Complex.norm_exp_I_mul_ofReal _).le
  have hZ (n : ℕ) (x : Fin (L n)×I→ℝ) : ‖z n x‖≤1 := (Complex.norm_exp_I_mul_ofReal _).le
  let A n := compactCharacteristicCovarianceCLM (ν n) (hU n) (hs n) (hS n) g
  let Z n := compactCharacteristicCovarianceCLM (ν n) (hU n) (hz n) (hZ n) g
  have hZlim : Tendsto Z atTop (𝓝 0) := hFixed
  obtain ⟨C,hC,hC₁⟩ := exists_eventually_integral_abs_crossoverCompactWickScore_le H hδ hδ' q hBulk L hL
  have hUpper : Tendsto (fun n ↦ (4*‖g‖*C)*|ξ n-ξ₀|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero] using ((hξ.sub_const ξ₀).abs.const_mul (4*‖g‖*C))
  have hDiff : Tendsto (fun n ↦ A n-Z n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hC₁] with n hn
    have hW₂ : MemLp (W n) 2 (ν n) := memLp_crossoverCompactWickScore _ _ _
    have hAbs : Integrable (fun x ↦ |W n x|) (ν n) := by
      simpa only [Real.norm_eq_abs] using (hW₂.integrable (by norm_num)).norm
    have hPhaseBound (x : Fin (L n)×I→ℝ) :
        ‖s n x-z n x‖≤(2*|ξ n-ξ₀|)*|W n x| := by
      have h := norm_exp_mul_I_sub_le (ξ n*W n x) (ξ₀*W n x)
      have hEq : |ξ n*W n x-ξ₀*W n x|=|ξ n-ξ₀| * |W n x| := by rw [← sub_mul,abs_mul]
      simpa only [s,z,mul_comm Complex.I,hEq,mul_assoc] using h
    have hP : Integrable (fun x ↦ ‖s n x-z n x‖) (ν n) := by
      refine (hAbs.const_mul (2*|ξ n-ξ₀|)).mono' (((hs n).sub (hz n)).norm.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hPhaseBound x
    have hI : (∫ x,‖s n x-z n x‖ ∂ν n)≤(2*|ξ n-ξ₀|)*C := by
      refine (integral_mono hP (hAbs.const_mul (2*|ξ n-ξ₀|)) hPhaseBound).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hn (by positivity)
    refine (norm_compactCharacteristicCovarianceCLM_mark_sub_le_integral
      (ν n) (hU n) (hs n) (hz n) (hS n) (hZ n) g).trans ?_
    exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq (by ring)
  change Tendsto A atTop (𝓝 0)
  simpa only [sub_add_cancel,zero_add] using hDiff.add hZlim

set_option maxHeartbeats 15000000 in
theorem tendsto_integral_crossoverCompactWickScaledEndpoint_sub_zero [Nonempty (Fin k)]
    (H : I→M)
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (ht₀ : Tendsto t atTop (𝓝 0)) (T : ℝ) (hT : ∀ᶠ n in atTop,(L n:ℝ)*t n≤T)
    (ξ : ℕ→ℝ) {ξ₀ : ℝ} (hξ : Tendsto ξ atTop (𝓝 ξ₀)) (g : C(G,ℂ)) :
    let ν n := Measure.pi (fun _ : Fin (L n)×I ↦ gaussianReal 0 1)
    let W n := crossoverCompactWickScore H (crossoverScalarARWeight (q n) (L n)) (L n)
    let U n (x : Fin (L n)×I→ℝ) := crossoverGaussianUnitaryPrefix (t n) x le_rfl
    let s n (x : Fin (L n)×I→ℝ) := Complex.exp (Complex.I*(↑(ξ n*W n x):ℂ))
    Tendsto (fun n ↦ (∫ x,s n x*g (U n x) ∂ν n)-(∫ x,s n x ∂ν n)*(∫ x,g (U n x) ∂ν n))
      atTop (𝓝 0) := by
  intro ν W U s
  exact tendsto_integral_crossoverCompactWickScaledReadout_sub_zero H hδ hδ' q hBulk L hL
    U (fun _ ↦ (continuous_crossoverGaussianUnitaryPrefix _ le_rfl).measurable) ξ hξ g
    (tendsto_integral_crossoverCompactWickGaussianEndpoint_sub_zero H hδ hδ' h₀ h₀'
      q hq hBulk L hL t ht ht₀ T hT ξ₀ g)

end NHBandPoisson
