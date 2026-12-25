module

public import NHBandPoisson.GinibreConditionalHaarFormMoment
public import NHBandPoisson.GinibreGammaBlockTail

/-! The Gaussian coupling has exponential tails for both its
quadratic-form error and its distance from the equal-mass vector. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

set_option maxHeartbeats 4500000 in
theorem measure_ginibreCoupledGaussianForm_ge_le (L k : ℕ) (hL : 0<L)
    (A : Matrix (Fin L×Fin (k+1)) (Fin L×Fin (k+1)) ℂ) (hA : A.IsHermitian) (hContract : ‖A‖≤1)
    {t : ℝ} (ht : 0≤t) :
    let W := k+1
    let N := (W:ℝ)*L
    let μ := (Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W))).prod
      (Measure.pi (fun _ : Fin L ↦ gammaMeasure W 1))
    μ {p | t≤|ginibreHermitianForm A (ginibreVectorOfBlockMass (fun i ↦ p.2 i/N) p.1)-A.trace.re/N|}≤
      2*ENNReal.ofReal (Real.exp (-N*min (t^2) t/8)) := by
  intro W N μ
  let U := Fin L→Fin W→ℂ
  let Y := Fin L→ℝ
  let I := Fin L×Fin W
  let ν := Measure.pi (fun _ : Fin L ↦ gammaMeasure W 1)
  let κ := Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W))
  have hW : 0<W := Nat.succ_pos _
  have hN : 0<N := mul_pos (Nat.cast_pos.mpr hW) (Nat.cast_pos.mpr hL)
  have : Nonempty I := ⟨⟨⟨0,hL⟩,⟨0,hW⟩⟩⟩
  let _ : IsProbabilityMeasure (gammaMeasure W 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hW) zero_lt_one
  let Q := ginibreCenteredHermitianQuadratic A
  let F := ginibreCoupledGaussianRaw (W:=W) (L:=L)
  let E : Set (I→ℂ) := {x | N*t≤|Q x|}
  let D : Set (U×Y) := {p | t≤|ginibreHermitianForm A (ginibreVectorOfBlockMass (fun i ↦ p.2 i/N) p.1)-A.trace.re/N|}
  have hQ : Measurable Q := measurable_ginibreCenteredHermitianQuadratic A
  have hE : MeasurableSet E := measurableSet_le measurable_const (continuous_abs.measurable.comp hQ)
  have hF : Measurable F := measurable_ginibreCoupledGaussianRaw
  have hOne (i : Fin L) : ∀ᵐ y ∂ν,0≤y i :=
    (measurePreserving_eval (μ:=fun _ : Fin L ↦ gammaMeasure W 1) i).quasiMeasurePreserving.ae
      (ae_realShapeGamma_nonneg W 1)
  have hAll : ∀ᵐ y ∂ν,∀ i,0≤y i := ae_all_iff.mpr hOne
  have hP : ∀ᵐ p : U×Y ∂μ,∀ i,0≤p.2 i :=
    (measurePreserving_snd : MeasurePreserving (Prod.snd : U×Y→Y) (κ.prod ν) ν)
      |>.quasiMeasurePreserving.ae hAll
  have hCard : (Fintype.card I:ℝ)=N := by simp only [I,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,N,mul_comm]
  have hEvent : D =ᵐ[μ] F ⁻¹' E := by
    filter_upwards [hP] with p hp
    apply propext
    change t≤|ginibreHermitianForm A (ginibreVectorOfBlockMass (fun i ↦ p.2 i/N) p.1)-A.trace.re/N| ↔
      N*t≤|Q (F p)|
    have hh := ginibreHermitianForm_normalizedGaussian_sub_trace A (F p)
    dsimp only at hh
    rw [hCard] at hh
    rw [ginibreVectorOfBlockMass_gamma_eq_normalized N p.1 p.2 hp,hh,abs_div,abs_of_pos hN,le_div_iff₀ hN,
      mul_comm t]
  have hMap : μ.map F=Measure.pi (fun _ : I ↦ circularGaussian (1/2)) := by
    simpa only [μ,F,W,I,Nat.cast_succ] using map_ginibreCoupledGaussianRaw L k
  change μ D≤_
  rw [measure_congr hEvent,← Measure.map_apply hF hE,hMap]
  have H := measure_abs_ginibreCenteredHermitianQuadratic_ge_le A hA hContract ht
  dsimp only at H
  rw [hCard] at H
  exact H

set_option maxHeartbeats 4100000 in
theorem norm_ginibreGaussianBlockCoupling_sub_uniform_le {W L : ℕ}
    (hW : 0<W) (hL : 0<L) (y : Fin L→ℝ) (hy : ∀ i,0≤y i)
    (u : Fin L→Fin W→ℂ) (hu : ∀ i,directionLengthSq (u i)=1)
    {t : ℝ} (ht : 0≤t) (h : ∀ i,|y i/W-1|≤t) :
    let N := (W:ℝ)*L
    ‖ginibreVectorOfBlockMass (fun i ↦ y i/N) u-ginibreVectorOfBlockMass (fun _ ↦ (L:ℝ)⁻¹) u‖≤t := by
  intro N
  apply (sq_le_sq₀ (norm_nonneg _) ht).mp
  rw [norm_sq_ginibreGaussianBlockCoupling_sub_uniform hW hL y u hu]
  have hW' : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  have hL' : 0<(L:ℝ) := Nat.cast_pos.mpr hL
  have h₁ (i : Fin L) : (Real.sqrt (y i/W)-1)^2≤t^2 := by
    have hq : 0≤y i/W := div_nonneg (hy i) hW'.le
    have h' : y i/W-1=(Real.sqrt (y i/W)-1)*(Real.sqrt (y i/W)+1) := by nlinarith [Real.sq_sqrt hq]
    have h'' : |Real.sqrt (y i/W)-1|≤|y i/W-1| := by
      conv_rhs => rw [h',abs_mul,abs_of_nonneg (by positivity : 0≤Real.sqrt (y i/W)+1)]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [Real.sqrt_nonneg (y i/W)])
    exact sq_le_sq.mpr ((h''.trans (h i)).trans_eq (abs_of_nonneg ht).symm)
  calc
    _ ≤ (L:ℝ)⁻¹*∑ _ : Fin L,t^2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ h₁ i) (inv_nonneg.mpr hL'.le)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
      inv_mul_cancel₀ hL'.ne',one_mul]

end NHBandPoisson
