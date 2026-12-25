module

public import NHBandPoisson.CrossoverCompactHeatQuadraticMoment

/-! A polynomial difference bound turns moment control of two input
fields and their difference into an integral bound for the score error. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem integrable_and_integral_abs_crossoverScore_sub_le
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : E→ℝ) (hF : Continuous F)
    {m : ℕ} (hm : 0<m) {D : ℝ} (hD : 0≤D)
    (hLocal : ∀ x y,|F x-F y|≤D*(max ‖x‖ ‖y‖)^m*‖x-y‖)
    (X Y : Ω→E) {v w e : ℝ} (hv : 0≤v) (hw : 0≤w) (he : 0<e)
    (hX : MemLp X ((2*m:ℕ):ℝ≥0∞) μ) (hY : MemLp Y ((2*m:ℕ):ℝ≥0∞) μ)
    (hΔ : MemLp (X-Y) 2 μ)
    (hXN : eLpNorm X ((2*m:ℕ):ℝ≥0∞) μ≤ENNReal.ofReal v)
    (hYN : eLpNorm Y ((2*m:ℕ):ℝ≥0∞) μ≤ENNReal.ofReal v)
    (hDN : eLpNorm (X-Y) 2 μ≤ENNReal.ofReal (w*e)) :
    Integrable (fun x ↦ F (X x)-F (Y x)) μ ∧
    (∫ x,|F (X x)-F (Y x)| ∂μ)≤(D/2)*(w^2+2*v^(2*m))*e := by
  let g (x : Ω) := ‖(X-Y) x‖^2
  let a (x : Ω) := ‖X x‖^(2*m)
  let b (x : Ω) := ‖Y x‖^(2*m)
  let U (x : Ω) := (D/2)*(e⁻¹*g x+e*(a x+b x))
  have hg : Integrable g μ := hΔ.integrable_norm_pow two_ne_zero
  have ha : Integrable a μ := hX.integrable_norm_pow'
  have hb : Integrable b μ := hY.integrable_norm_pow'
  have hU : Integrable U μ := ((hg.const_mul _).add ((ha.add hb).const_mul _)).const_mul _
  have hGu : (∫ x,g x ∂μ)≤(w*e)^2 :=
    integral_norm_pow_le_of_eLpNorm_le_ofReal μ (by decide : 0<(2:ℕ)) (by positivity) hΔ hDN
  have hA : (∫ x,a x ∂μ)≤v^(2*m) :=
    integral_norm_pow_le_of_eLpNorm_le_ofReal μ (by omega) hv hX hXN
  have hB : (∫ x,b x ∂μ)≤v^(2*m) :=
    integral_norm_pow_le_of_eLpNorm_le_ofReal μ (by omega) hv hY hYN
  have hPoint (x : Ω) : |F (X x)-F (Y x)|≤U x := by
    let s := (max ‖X x‖ ‖Y x‖)^m
    let d := ‖(X-Y) x‖
    have hs : s^2≤a x+b x := by
      dsimp only [s,a,b]
      rw [← pow_mul, Nat.mul_comm m 2]
      rcases le_total ‖X x‖ ‖Y x‖ with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
    have hYoung : 2*s*d≤e⁻¹*d^2+e*s^2 := by
      apply le_of_mul_le_mul_right _ he
      calc
        (2*s*d)*e ≤ d^2+(e*s)^2 := by nlinarith only [sq_nonneg (d-e*s)]
        _ = (e⁻¹*d^2+e*s^2)*e := by field_simp
    calc
      _ ≤ D*s*d := hLocal _ _
      _ = (D/2)*(2*s*d) := by ring
      _ ≤ (D/2)*(e⁻¹*d^2+e*s^2) := mul_le_mul_of_nonneg_left hYoung (by positivity)
      _ ≤ U x := by
        dsimp only [U,g,d]
        gcongr
  have hS : AEStronglyMeasurable (fun x ↦ F (X x)-F (Y x)) μ :=
    (hF.comp_aestronglyMeasurable hX.aestronglyMeasurable).sub
      (hF.comp_aestronglyMeasurable hY.aestronglyMeasurable)
  have hI : Integrable (fun x ↦ F (X x)-F (Y x)) μ :=
    hU.mono' hS (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hPoint x)
  refine ⟨hI, (integral_mono (hI.abs) hU hPoint).trans ?_⟩
  change (∫ x,(D/2)*(e⁻¹*g x+e*(a x+b x)) ∂μ)≤_
  have hAB : Integrable (fun x ↦ e*(a x+b x)) μ := (ha.add hb).const_mul e
  rw [integral_const_mul,integral_add (hg.const_mul _) hAB,
    integral_const_mul,integral_const_mul,integral_add ha hb]
  calc
    _ ≤ (D/2)*(e⁻¹*(w*e)^2+e*(v^(2*m)+v^(2*m))) := by gcongr
    _ = _ := by field_simp; ring

theorem integrable_and_integral_abs_crossoverScoreSum_sub_le
    {Ω E J : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [Fintype J]
    (μ : Measure Ω) (F : E→ℝ) (U V : J→Ω→E) (s : ℝ) {C : ℝ}
    (hBound : ∀ i,Integrable (fun x ↦ F (U i x)-F (V i x)) μ ∧
      (∫ x,|F (U i x)-F (V i x)| ∂μ)≤C) :
    let X (x : Ω) := s*∑ i,F (U i x)
    let Y (x : Ω) := s*∑ i,F (V i x)
    Integrable (fun x ↦ X x-Y x) μ ∧
      (∫ x,|X x-Y x| ∂μ)≤(|s| *(Fintype.card J:ℝ))*C := by
  intro X Y
  let f (i : J) (x : Ω) := F (U i x)-F (V i x)
  have hSum (x : Ω) : X x-Y x=s*∑ i,f i x := by
    dsimp only [X,Y,f]
    rw [Finset.sum_sub_distrib,mul_sub]
  have hInt : Integrable (fun x ↦ ∑ i,f i x) μ := integrable_finsetSum _ fun i _ ↦ (hBound i).1
  have hAbs : Integrable (fun x ↦ ∑ i,|f i x|) μ := integrable_finsetSum _ fun i _ ↦ (hBound i).1.abs
  refine ⟨?_,?_⟩
  · simp_rw [hSum]
    exact hInt.const_mul s
  · simp_rw [hSum,abs_mul]
    rw [integral_const_mul]
    calc
      _ ≤ |s| *(∫ x,∑ i,|f i x| ∂μ) :=
        mul_le_mul_of_nonneg_left (integral_mono hInt.abs hAbs (fun _ ↦ Finset.abs_sum_le_sum_abs _ _)) (abs_nonneg _)
      _ ≤ |s| *(∑ _i : J,C) := by
        rw [integral_finsetSum _ fun i _ ↦ (hBound i).1.abs]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hBound i).2) (abs_nonneg _)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

end NHBandPoisson
