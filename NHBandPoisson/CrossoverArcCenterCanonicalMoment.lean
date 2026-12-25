module

public import NHBandPoisson.CrossoverArcCenterCanonicalWindingLimit
public import NHBandPoisson.CrossoverArcWeightedClipError

/-! A uniform second moment of the finite canonical reference
determinant suffices to recover its unclipped short-arc limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal ComplexConjugate

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "Ω[" l "]" => (RingIncrements (l+1)×(Fin (l+1)→ℝ))

set_option maxHeartbeats 5000000 in
theorem tendsto_crossoverArcCenterCanonicalReference_moment_of_weightedL2
    (l : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    {w : ℂ} (hw : w≠0) {d : ℝ} (hd : 0≤d) (hd₁ : d≤1)
    (a : ∀ n,Fin (l n+1)→ℂ)
    (R : ∀ n,ℤ→Ω[l n]→Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (hR : ∃ η>0, ∀ m, ∀ H≥0, ∀ ρ>0, ρ≤η → ∀ᶠ n in atTop, ∀ x,
      crossoverArcCenterReferencePaths (l:=l n) (W n) m x ∈
        crossoverArcReferencePathChart (l n) H ρ → ∀ i,‖R n m x i-1‖≤ρ)
    (hMeas : ∀ n m, Measurable (fun x ↦
      crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n m x) x)) :
    let T n := 3*((l n+1:ℝ)/W n)/2
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
    let F n m x := crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n m x) x
    let Q n m := crossoverGaussianWindingWeight (T n) m*(∫ x,‖F n m x‖^2 ∂μ n)
    ∀ {C : ℝ}, 0≤C →
      (∀ᶠ n in atTop, (∀ m, MemLp (F n m) 2 (μ n)) ∧ Summable (Q n) ∧ (∑' m,Q n m)≤C) →
      Tendsto (fun n ↦ Complex.exp ((d*‖w‖^2:ℝ):ℂ)*
        ∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*∫ x,F n m x ∂μ n)) atTop
        (𝓝 (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2):ℂ)) := by
  intro T S μ F Q C hC hMom
  let E := Complex.exp ((d*‖w‖^2:ℝ):ℂ)
  let r := (Real.sqrt (S:ℝ):ℂ)*w
  let s := (Real.sqrt (S:ℝ):ℂ)*conj w
  let μ₀ := (crossoverBrownianBridgePathLaw (S:ℝ) : Measure P)
  let K (j : ℕ) := (j+1:ℝ)
  let A (j n : ℕ) := E*∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*
    ∫ x,crossoverArcDeterminantClip (K j) (F n m x) ∂μ n)
  let L (j : ℕ) := E*∑' m : ℤ,(crossoverGaussianWindingWeight S m:ℂ)*((-1:ℂ)^m*
    ∫ f,crossoverArcDeterminantClip (K j) (crossoverArcBridgeResponse r s d m f) ∂μ₀.prod μ₀)
  have hS' : 0<(S:ℝ) := by
    change 0<3*τ/2
    positivity
  have hS : 0<S := by exact_mod_cast hS'
  have hT₀ (n : ℕ) : 0<T n := by dsimp only [T]; positivity [hW n]
  have hK (j : ℕ) : 0<K j := by dsimp only [K]; positivity
  have hKTop : Tendsto K atTop atTop :=
    tendsto_atTop_mono (fun j ↦ le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num))
      tendsto_natCast_atTop_atTop
  apply tendsto_crossoverArc_of_clipped_limits _ A L _
  · intro j
    have h := tendsto_crossoverArcCenterCanonicalReference_clip_radialField
      l hl hL W hW hWidth
      hτ hRatio hw d (hK j) a R hB ha hR hMeas
    exact h.const_mul E
  · exact tendsto_crossoverArcRankOneClippedCausalSecondMoment hS hd hd₁ w K hK hKTop
  · intro ε hε
    have hError : Tendsto (fun j ↦ ‖E‖*(2*C/K j)) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp hKTop).const_mul (‖E‖*(2*C))
      simpa only [Function.comp_def,div_eq_mul_inv,mul_assoc,mul_zero] using h
    filter_upwards [hError.eventually (Iio_mem_nhds hε)] with j hj
    filter_upwards [hMom] with n hn
    have hFin : IsFiniteMeasure (μ n) := by dsimp only [μ]; infer_instance
    have hClip := norm_crossoverArcWindingClip_error_le_weightedSecondMoment
      (hT₀ n) (hK j) (F n) hn.1 hn.2.1
    dsimp only [A]
    rw [← mul_sub,norm_mul]
    refine (mul_le_mul_of_nonneg_left (hClip.trans
      (mul_le_mul_of_nonneg_left hn.2.2 (by positivity))) (norm_nonneg _)).trans ?_
    convert hj.le using 1
    ring


set_option maxHeartbeats 5000000 in
theorem tendsto_crossoverArcCenterCanonicalReference_moment_of_L2
    (l : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    {w : ℂ} (hw : w≠0) {d : ℝ} (hd : 0≤d) (hd₁ : d≤1)
    (a R : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (hR : ∀ ρ>0, ∀ᶠ n in atTop, ∀ i,‖R n i-1‖≤ρ)
    (hMeas : ∀ n m, Measurable (crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n)) :=
      fun n m ↦ measurable_crossoverArcCenterCanonicalReferenceValue (hl n) (W n) w d m (a n) (R n)) :
    let T n := 3*((l n+1:ℝ)/W n)/2
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
    let F n m := crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n)
    ∀ {C : ℝ}, 0≤C →
      (∀ᶠ n in atTop, ∀ m, MemLp (F n m) 2 (μ n) ∧ (∫ x,‖F n m x‖^2 ∂μ n)≤C) →
      Tendsto (fun n ↦ Complex.exp ((d*‖w‖^2:ℝ):ℂ)*
        ∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*∫ x,F n m x ∂μ n)) atTop
        (𝓝 (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2):ℂ)) := by
  intro T S μ F C hC hMom
  let U : ℝ := S+1
  let H := ∑' m : ℤ,crossoverGaussianWindingWeight U m
  have hU : 0<U := by
    change 0<3*τ/2+1
    positivity
  have hH : 0≤H := tsum_nonneg (fun _ ↦ Real.exp_nonneg _)
  have hT : Tendsto T atTop (𝓝 (S:ℝ)) := (hRatio.const_mul 3).div_const 2
  have hT₀ (n : ℕ) : 0<T n := by dsimp only [T]; positivity [hW n]
  apply tendsto_crossoverArcCenterCanonicalReference_moment_of_weightedL2 l hl hL W hW hWidth
    hτ hRatio hw hd hd₁ a (fun n _ _ ↦ R n) hB ha
    ⟨1,one_pos,fun _ _ _ ρ hρ _ ↦ (hR ρ hρ).mono fun _ hn _ _ i ↦ hn i⟩ hMeas
    (C:=C*H) (mul_nonneg hC hH)
  filter_upwards [hMom,hT.eventually (Iio_mem_nhds (lt_add_one (S:ℝ)))] with n hn hTime
  have hQ (m : ℤ) : crossoverGaussianWindingWeight (T n) m*(∫ x,‖F n m x‖^2 ∂μ n)≤
      C*crossoverGaussianWindingWeight U m := by
    rw [mul_comm C]
    exact (mul_le_mul_of_nonneg_left (hn m).2 (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_right
        (crossoverGaussianWindingWeight_mono_time (hT₀ n) hTime.le m) hC)
  have hDom := (summable_crossoverGaussianWindingWeight hU).mul_left C
  have hSum := hDom.of_nonneg_of_le (fun m ↦ mul_nonneg (Real.exp_nonneg _)
    (integral_nonneg (fun x ↦ sq_nonneg ‖F n m x‖))) hQ
  exact ⟨fun m ↦ (hn m).1,hSum,(hSum.tsum_le_tsum hQ hDom).trans_eq tsum_mul_left⟩

end NHBandPoisson
