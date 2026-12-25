module

public import NHBandPoisson.CrossoverBulkDamagedRadialSite

/-! The radial tail absorbs the compensation for a failed lower cone. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem exists_lintegral_crossoverBulkDamagedRadialPenalty_far_le (hk : 0<k)
    (p : ℕ) {r : ℝ} (hr : 0<r) :
    ∃ C β : ℝ,0<C ∧ 0<β ∧ ∀ n W : ℕ,k≤W → n≤W → 4*p≤W →
      ∀ c : ℝ,0≤c → c*(8*(k:ℝ)^2)≤β →
      (∫⁻ A : M in {A | r<‖A-1‖},
        crossoverBulkDamagedRadialPenalty n r c A*ENNReal.ofReal ((1+‖A‖)^p)
          ∂ginibreScaledWishartLaw (W:ℝ) W k)≤
      ENNReal.ofReal (C*Real.exp (-β*W)) := by
  obtain ⟨C,b,hC,hb,Hbound⟩ := exists_crossoverWishartRadius_far_power_bound hk p hr
  refine ⟨C,b/2,hC,half_pos hb,fun n W hW hn hp c hc hRate ↦ ?_⟩
  let μ := ginibreScaledWishartLaw (W:ℝ) W k
  let s : Set M := {A | r<‖A-1‖}
  let A₀ := ENNReal.ofReal (Real.exp (c*(n:ℝ)*(8*(k:ℝ)^2)))
  have hs : MeasurableSet s := measurableSet_lt measurable_const ((continuous_id.sub continuous_const).norm.measurable)
  have h : (∫⁻ A in s,crossoverBulkDamagedRadialPenalty n r c A*ENNReal.ofReal ((1+‖A‖)^p) ∂μ) =
      ∫⁻ A in s,A₀*ENNReal.ofReal ((1+‖A‖)^p) ∂μ := by
    apply setLIntegral_congr_fun hs
    intro A hA
    change (if r<‖A-1‖ then A₀ else 1) * ENNReal.ofReal ((1+‖A‖)^p) =
      A₀ * ENNReal.ofReal ((1+‖A‖)^p)
    rw [ite_eq_left (show r<‖A-1‖ from hA)]
  rw [h,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (Hbound W hW hp)).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),mul_left_comm,← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  have hₙ : (n:ℝ)≤W := Nat.cast_le.mpr hn
  have h₁ := mul_le_mul_of_nonneg_left hₙ (show 0≤c*(8*(k:ℝ)^2) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hRate (Nat.cast_nonneg W)
  nlinarith only [h₁,h₂]

end NHBandPoisson
