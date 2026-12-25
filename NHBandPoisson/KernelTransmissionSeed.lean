module

public import NHBandPoisson.KernelTransmissionDensity
public import NHBandPoisson.PathEnergyScores

/-! A seed set carrying at least half of the actual tilted angle law. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {k n : ℕ}

noncomputable def kernelScoreSeedThreshold (W : ℕ) : ℝ :=
  17/(W : ℝ) + Real.sqrt (44*Real.log (4*(W : ℝ)^2)/(W : ℝ))

noncomputable def kernelScoreSeed (k n : ℕ) (z : ℂ) (θ : ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ e, |openPathEdgeScore (kernelTransmissionCoefficient k n z θ) x e|≤kernelScoreSeedThreshold (k+1)}

theorem measurableSet_kernelScoreSeed (k n : ℕ) (z : ℂ) (θ : ℝ) :
    MeasurableSet (kernelScoreSeed k n z θ) := by
  have hEq : kernelScoreSeed k n z θ = ⋂ e : Fin n,
      {x : Fin n → ℝ | |openPathEdgeScore (kernelTransmissionCoefficient k n z θ) x e|≤
        kernelScoreSeedThreshold (k+1)} := by ext x; simp [kernelScoreSeed]
  rw [hEq]
  exact MeasurableSet.iInter fun e ↦ measurableSet_le (continuous_abs.measurable.comp (measurable_openPathEdgeScore _ e)) measurable_const

theorem lintegral_le_twice_of_compl_le_half {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) {G : Set α} (hG : MeasurableSet G)
    (hfin : (∫⁻ x, f x ∂μ) ≠ ∞)
    (hsmall : (∫⁻ x in Gᶜ, f x ∂μ) ≤ (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, f x ∂μ) :
    (∫⁻ x, f x ∂μ) ≤ 2*∫⁻ x in G, f x ∂μ := by
  let Z := ∫⁻ x, f x ∂μ
  let T := ∫⁻ x in G, f x ∂μ
  let h := (2 : ℝ≥0∞)⁻¹
  have hOne : 2*h=1 := ENNReal.mul_inv_cancel (by norm_num) (by simp)
  have hHalf : h*Z+h*Z=Z := by rw [← add_mul,← two_mul,hOne,one_mul]
  have hZ : T + (∫⁻ x in Gᶜ, f x ∂μ) = Z := lintegral_add_compl f hG
  have hhfin : h*Z ≠ ∞ := ENNReal.mul_ne_top (by simp [h]) hfin
  have hStep : h*Z≤T := by
    apply ENNReal.le_of_add_le_add_left hhfin
    rw [hHalf,add_comm]
    exact hZ.symm.le.trans (add_le_add le_rfl hsmall)
  calc
    Z = 2*(h*Z) := by rw [← mul_assoc,hOne,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hStep zero_le

/-- For up to (W^2) increments the score seed has half the tilted
mass, uniformly over the terminal angle. -/
theorem kernelTransmissionWeight_halfOnSeed (hk : 0 < k) (hkL : 34≤k) (hn : n≤(k+1)^2)
    (z : ℂ) (hz : ‖z‖^2≤1) (θ p : ℝ) (hθ : 0≤θ) (hθ' : θ≤1) (hp : |p|≤1) :
    (∫⁻ x : Fin n → ℝ, kernelTransmissionWeight k hk z θ p x) ≤
      2 * ∫⁻ x in kernelScoreSeed k n z θ, kernelTransmissionWeight k hk z θ p x := by
  let W := k+1
  let u := Real.log (4*(W : ℝ)^2)
  let Q := kernelTransmissionCoefficient k n z θ
  let G := kernelScoreSeed k n z θ
  let ρ := kernelTransmissionWeight (n := n) k hk z θ p
  have hW : (0 : ℝ)<W := by unfold W; positivity
  have hW1 : (1 : ℝ)≤W := by exact_mod_cast (show 1≤W by unfold W; omega)
  have hSq : 1≤(W : ℝ)^2 := one_le_pow₀ hW1
  have hu : 0≤u := by unfold u; exact Real.log_nonneg (by linarith only [hSq])
  have hQ := kernelTransmissionCoefficient_mem (k := k) (n := n) z hz θ hθ hθ'
  have hv := openPathGibbs_anyTail_le (fun b ↦ (hQ b).1) (fun b ↦ (hQ b).2) hW
    (volume : Measure (Fin n → ℝ)) (continuous_kernelTransmissionLogPrefactor hk z θ p hθ hθ').measurable
    (fun i x t ↦ kernelTransmissionLogPrefactor_coordinate_le hk z θ p hθ hθ' hp x i t) hu
  have hGc : Gᶜ = {x | ∃ i, 17/(W : ℝ)+Real.sqrt (44*u/(W : ℝ)) < |openPathEdgeScore Q x i|} := by
    ext x
    simp [G,W,u,Q,kernelScoreSeed,kernelScoreSeedThreshold,not_le]
  have hCoeff : (n : ℝ≥0∞)*ENNReal.ofReal (2*Real.exp (-u))≤(2 : ℝ≥0∞)⁻¹ := by
    have hU : Real.exp (-u)=(4*(W : ℝ)^2)⁻¹ := by
      unfold u
      rw [Real.exp_neg,Real.exp_log (by positivity)]
    have hN : (n : ℝ)≤(W : ℝ)^2 := by exact_mod_cast hn
    have hR : (n : ℝ)*(2*Real.exp (-u))≤(1/2 : ℝ) := by
      rw [hU]
      have he : (n : ℝ)*(2*(4*(W : ℝ)^2)⁻¹)=(2*(n : ℝ))/(4*(W : ℝ)^2) := by ring
      rw [he,div_le_iff₀ (by positivity : (0 : ℝ)<4*(W : ℝ)^2)]
      linarith only [hN]
    calc
      _ = ENNReal.ofReal ((n : ℝ)*(2*Real.exp (-u))) := by rw [ENNReal.ofReal_mul (by positivity)]; simp
      _ ≤ ENNReal.ofReal (1/2 : ℝ) := ENNReal.ofReal_le_ofReal hR
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ)<2)]; simp
  change (∫⁻ x, ρ x) ≤ 2*(∫⁻ x in G, ρ x)
  apply lintegral_le_twice_of_compl_le_half _
    _ (measurableSet_kernelScoreSeed k n z θ) (kernelTransmissionWeight_lintegral_ne_top hk hkL z hz θ p hθ hθ' hp)
  rw [hGc]
  exact hv.trans (mul_le_mul_of_nonneg_right hCoeff zero_le)

end NHBandPoisson
