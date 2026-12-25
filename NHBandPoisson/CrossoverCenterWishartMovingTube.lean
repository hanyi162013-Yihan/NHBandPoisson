module

public import NHBandPoisson.GinibreWishartFieldTail
public import NHBandPoisson.GinibreWishartQuadraticTail

/-! At bounded aspect ratio the entire independent Wishart radial
field stays close to the identity on a shrinking operator-norm tube. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

set_option maxHeartbeats 3700000 in
theorem exists_tendsto_measure_crossoverCenterWishartMovingTube_compl
    (k : ℕ) (l W : ℕ→ℕ) (hW : ∀ n,0<W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {B : ℝ} (hB : 0≤B) (hLen : ∀ᶠ n in atTop,(l n+1:ℝ)/W n≤B) :
    let μ n := Measure.pi (fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
    ∃ s : ℕ→ℝ,(∀ n,0≤s n) ∧ Tendsto s atTop (𝓝 0) ∧
      Tendsto (fun n ↦ μ n (ginibreScalarWishartTube (k:=k) (l:=l n) (s n))ᶜ) atTop (𝓝 0) := by
  intro μ
  let K := (k+1:ℝ)
  let w n := Real.sqrt (W n:ℝ)
  let ε n := (Real.sqrt (w n))⁻¹
  let s n := 4*K*ε n
  have hK : 0<K := by unfold K; positivity
  have hw (n : ℕ) : 0<w n := Real.sqrt_pos.mpr (by exact_mod_cast hW n)
  have hw₂ (n : ℕ) : (w n)^2=(W n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hwTop : Tendsto w atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
  have hε (n : ℕ) : 0<ε n := inv_pos.mpr (Real.sqrt_pos.mpr (hw n))
  have hεT : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hwTop)
  have hScale (n : ℕ) : (ε n)^2*(W n:ℝ)=w n := by
    rw [← hw₂ n,show (ε n)^2=(w n)⁻¹ by
      unfold ε
      rw [inv_pow,Real.sq_sqrt (hw n).le]]
    field_simp [(hw n).ne']
  refine ⟨s,fun n ↦ mul_nonneg (by positivity) (hε n).le,?_,?_⟩
  · simpa only [s,mul_zero] using hεT.const_mul (4*K)
  · let b n := (4*K^2*B)*((w n)^2*Real.exp (-(1/4:ℝ)*w n))
    have hDecay : Tendsto (fun n ↦ (w n)^2*Real.exp (-(1/4:ℝ)*w n)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) (1/4) (by norm_num)).comp hwTop
      simpa only [Function.comp_def,Real.rpow_two] using h
    have hLim : Tendsto (fun n ↦ ENNReal.ofReal (b n)) atTop (𝓝 0) := by
      have hB' : Tendsto b atTop (𝓝 0) := by simpa only [b,mul_zero] using hDecay.const_mul (4*K^2*B)
      simpa only [Function.comp_def,ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hLen,hεT.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n hn hε₁
    have hTail := measure_ginibreWishart_field_outside_tube_le (k:=k) (l:=l n)
      (W n) (hW n) (hε n) hε₁ (show 4*(k+1:ℝ)*ε n≤s n from le_rfl)
    refine hTail.trans ?_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hL : ((l n+1:ℕ):ℝ)≤B*(w n)^2 := by
      rw [hw₂ n,Nat.cast_succ]
      exact (div_le_iff₀ (show 0<(W n:ℝ) by exact_mod_cast hW n)).mp hn
    have hRate := mul_le_mul_of_nonneg_right
      (sq_div_four_le_ginibreWishartTwoSidedRate (hε n).le hε₁) (Nat.cast_nonneg (W n))
    rw [div_mul_eq_mul_div,hScale] at hRate
    have hExp : Real.exp (-ginibreWishartTwoSidedRate (ε n)*(W n:ℝ))≤Real.exp (-(1/4:ℝ)*w n) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul]
      linarith only [hRate]
    calc
      _ ≤ (B*(w n)^2)*(4*K^2*Real.exp (-(1/4:ℝ)*w n)) :=
        mul_le_mul hL (mul_le_mul_of_nonneg_left hExp (by positivity)) (by positivity) (by positivity)
      _ = _ := by unfold b; ring

end NHBandPoisson
