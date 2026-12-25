module

public import NHBandPoisson.GinibreRetainedRadialSchurAssembly
public import NHBandPoisson.GinibreSchurGramFrameLift
public import NHBandPoisson.GinibreOutsideChartSourceIntegral

/-! Gaussian Schur decay gives product integrability for the
translated radial integral under a polynomial radial moment. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "T[" k "]" => (FlagLowerEntry (k+1)→ℂ)

attribute [local irreducible] ginibreSchurMassCost ginibreRingSpecialRadialFactor

set_option maxHeartbeats 2900000 in
theorem integrable_ginibreRetainedRadialSchur_product_of_moment {k l n m : ℕ}
    (hL : 3≤l+1) (d : (F[k]⊕Fin m)≃Site (k+1+n) (l+1))
    (x : X[k,l]) (a : ℂ) (z : F[k]→ℂ) (hz : ∀ i,‖z i‖≤1)
    {W : ℝ} (hW : 4*(k+1:ℝ)/3+1≤W) (Y : J[l]→G[k])
    (ν : Measure (J[l]→M[k])) [IsFiniteMeasure ν]
    (hMoment : Integrable (fun r : J[l]→M[k] ↦ (1+‖r‖)^(2*ginibreRingSpecialDimension (k+1) l)) ν) :
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let A (t : T[k]) := schurFlagUpperOfSpectral z t
    let Q := ginibreGramBlockAmplitude B
    let U := ginibreGramBlockComplement B
    let S (r : J[l]→M[k]) (t : T[k]) := ginibreRingSpecialRadialFactor z (A t) Q U
      (fun i ↦ r i-ginibreRingRadialShift z Y i) Y
    Integrable (fun p : (J[l]→M[k])×T[k] ↦
      (ginibreRingPhysicalSchurTriangularWeight x a z W p.2:ℂ)*S p.1 p.2) (ν.prod volume) := by
  intro B A Q U S
  let P := (J[l]→M[k])×T[k]
  let B₀ := anchoredConeField (ginibreFrameClosedAnchoredReadout x)
  have hB₀ (i : J[l]) : (B₀ i).PosDef := by
    rw [show B₀ i=_ from ginibreFrameClosedAnchoredReadout_gram x i]
    apply Matrix.PosDef.mul_conjTranspose_self
    exact Matrix.vecMul_injective_of_isUnit (ginibreFrameActualTangentPrefix x i).isUnit
  obtain ⟨hB,hSum⟩ := ginibreNormalizeSchurMassField_positive B₀ hB₀
  obtain ⟨g,hg,hRoot⟩ := exists_ginibreGramBlockAmplitude_squareRoots d B hB hSum
  let V := schurFlagUnitaryColumns g
  let Λ (i : J[l]) := ginibreRingBlockRows Q i
  have hU : Uᴴ*U=1 := ginibreFrameComplement_isometry _ Q
  let α (t : T[k]) := ginibreSchurMassCost B (A t)
  have hα (t : T[k]) : α t=schurFlagRingSchurCost d V (A t) := by
    unfold α
    rw [← hg]
    exact ginibreSchurMassCost_eq_ringSchurCost hL d V (A t)
  have hCov (i : J[l]) : (schurFlagRingBlockCovariance d V i).PosDef := by
    rw [← ginibreRingAmplitudeActive_gram_eq_blockCovariance d g Q Λ hRoot]
    exact ginibreRingAmplitudeActive_gram_posDef hL d g Q Λ hRoot i
  have hCost (t : T[k]) : (∑ p,‖t p‖^2)≤α t := by
    rw [hα t]
    exact (sum_norm_sq_schurUpper_le_gramTrace z t).trans
      (trace_conjTranspose_mul_le_schurFlagRingSchurCost_of_covariance_posDef d V (A t)
        (schurFlagUnitaryColumns_gram g) hCov)
  let D (i : J[l]) := ginibreRingRadialShift z Y i
  let p := 2*ginibreRingSpecialDimension (k+1) l
  let C := ginibreRingSpecialEnvelopeBase (k+1)^(ginibreRingSpecialDimension (k+1) l)*(1+‖D‖)^p
  let E (r : J[l]→M[k]) := (1+‖r‖)^p
  have hC : 0≤C := by unfold C ginibreRingSpecialEnvelopeBase; positivity
  have hSpecial (r : J[l]→M[k]) (t : T[k]) :
      ‖S r t‖≤C*E r*Real.exp (4*(k+1:ℝ)*((1/3)*α t)) := by
    have hd : 1+‖r-D‖≤(1+‖r‖)*(1+‖D‖) := by
      nlinarith only [norm_sub_le r D,mul_nonneg (norm_nonneg r) (norm_nonneg D)]
    have hb := norm_det_ginibreRingSpecial_polynomial_le (n:=n) hL (Nat.succ_pos _) d g Q U Λ
      hU hRoot z (A t) (r-D) Y hz
    have hb' : ‖S r t‖≤ginibreRingSpecialEnvelopeBase (k+1)^(ginibreRingSpecialDimension (k+1) l)*
        (1+‖r-D‖)^p*Real.exp (4*(k+1:ℝ)*((1/3)*α t)) := by
      rw [hα t]
      simpa only [S,ginibreRingSpecialRadialFactor,Pi.sub_apply,D,Nat.cast_succ,p] using hb
    refine hb'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hd p) (by unfold ginibreRingSpecialEnvelopeBase; positivity))
      (Real.exp_nonneg _)).trans_eq ?_)
    unfold C E
    rw [mul_pow]
    ring
  let H (t : T[k]) := Real.exp (-(∑ i,‖t i‖^2))
  have hHM : Measurable H := by
    unfold H
    exact Real.measurable_exp.comp
      (Finset.measurable_fun_sum _ fun i _ ↦ (measurable_pi_apply i).norm.pow_const (2:ℕ)).neg
  have hHI : Integrable H := by
    refine ⟨hHM.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hNorm (t : T[k]) : ‖H t‖=H t := Real.norm_of_nonneg (Real.exp_nonneg _)
    simp_rw [hNorm]
    change (∫⁻ t : T[k],ENNReal.ofReal (Real.exp (-(∑ i,‖t i‖^2))))<⊤
    rw [lintegral_schurUpper_gaussian]
    exact (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top
  let G (p : P) := (Real.exp (-W*α p.2):ℂ)*S p.1 p.2
  have hGA : Measurable (fun p : P ↦ A p.2) :=
    continuous_schurFlagUpperOfSpectral.measurable.comp (measurable_const.prodMk measurable_snd)
  have hGR : Measurable (fun p : P ↦ p.1-D) := by
    apply measurable_pi_iff.mpr
    intro i
    apply Measurable.of_eval_matrix
    intro a b
    exact (((measurable_pi_apply i).comp measurable_fst).eval_matrix (i:=a) (j:=b)).sub measurable_const
  have hS : Measurable (fun p : P ↦ S p.1 p.2) := by
    have h₀ := measurable_ginibreRingRedistributedIntegrand_of_measurable z
      hGA (measurable_const (a:=Q)) (measurable_const (a:=U)) hGR
      (measurable_const (a:=Y)) 0
    simpa only [ginibreRingRedistributedIntegrand,ginibreFormalFactoredDeterminant,pow_zero,
      Finset.prod_const_one,mul_one,ginibreRingSpecialRadialFactor,Function.comp_apply,S,Pi.sub_apply,D] using h₀
  have hαM : Measurable (fun p : P ↦ α p.2) :=
    measurable_ginibreSchurMassCost.comp (measurable_const.prodMk hGA)
  have hGM : Measurable G :=
    (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (hαM.const_mul (-W)))).mul hS
  have hGI : Integrable G (ν.prod volume) := by
    have hE : Integrable E ν := hMoment
    refine ((hE.const_mul C).mul_prod hHI).mono' hGM.aestronglyMeasurable (.of_forall ?_)
    intro y
    change ‖(Real.exp (-W*α y.2):ℂ)*S y.1 y.2‖≤C*E y.1*H y.2
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hSpecial y.1 y.2) (Real.exp_nonneg _)).trans ?_
    rw [mul_left_comm,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (by unfold E; positivity))
    apply Real.exp_le_exp.mpr
    have h₁ : 0≤α y.2 := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (hCost y.2)
    have h₂ := mul_nonneg (sub_nonneg.mpr hW) h₁
    nlinarith only [hCost y.2,h₂]
  let b := 2*((((l+1:ℕ):ℂ))*a*star (∑ i,(z i-a))).re
  let c := Real.exp (W*(‖a‖^2*ginibreSchurMassCost B (1:M[k])+b))
  have hWeight (t : T[k]) :
      ginibreRingPhysicalSchurTriangularWeight x a z W t=c*Real.exp (-W*α t) := by
    have hEq := ginibreSchurMassShiftedWeight_eq_physicalSchurTriangularWeight hL x a z W t
    have hTr : (schurFlagUpperOfSpectral (fun i ↦ z i-a) t).trace=∑ i,(z i-a) := by
      simp only [Matrix.trace,Matrix.diag_apply,schurFlagUpperOfSpectral_diag]
    dsimp only at hEq
    rw [hTr] at hEq
    change Real.exp (-W*(α t-‖a‖^2*ginibreSchurMassCost B (1:M[k])))=
      Real.exp (-W*b)*ginibreRingPhysicalSchurTriangularWeight x a z W t at hEq
    have hE : W*(‖a‖^2*ginibreSchurMassCost B (1:M[k])+b)+(-W*α t) =
        W*b+(-W*(α t-‖a‖^2*ginibreSchurMassCost B (1:M[k]))) := by ring
    unfold c
    rw [← Real.exp_add,hE,Real.exp_add,hEq,← mul_assoc,← Real.exp_add]
    simp only [show W*b+(-W*b)=0 by ring,Real.exp_zero,one_mul]
  simp_rw [hWeight,Complex.ofReal_mul,mul_assoc]
  exact hGI.const_mul (c:ℂ)

set_option maxHeartbeats 1500000 in
theorem integrable_ginibreRetainedRadialSchur_product {k l n m : ℕ}
    (hL : 3≤l+1) (d : (F[k]⊕Fin m)≃Site (k+1+n) (l+1))
    (x : X[k,l]) (a : ℂ) (z : F[k]→ℂ) (hz : ∀ i,‖z i‖≤1)
    {W : ℝ} (hW : 4*(k+1:ℝ)/3+1≤W) (Y : J[l]→G[k])
    (ν : Measure (J[l]→M[k])) [IsFiniteMeasure ν] {R : ℝ} (hR : 0≤R)
    (hTube : ∀ᵐ r ∂ν,‖r‖≤R) :
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let A (t : T[k]) := schurFlagUpperOfSpectral z t
    let Q := ginibreGramBlockAmplitude B
    let U := ginibreGramBlockComplement B
    let S (r : J[l]→M[k]) (t : T[k]) := ginibreRingSpecialRadialFactor z (A t) Q U
      (fun i ↦ r i-ginibreRingRadialShift z Y i) Y
    Integrable (fun p : (J[l]→M[k])×T[k] ↦
      (ginibreRingPhysicalSchurTriangularWeight x a z W p.2:ℂ)*S p.1 p.2) (ν.prod volume) := by
  apply integrable_ginibreRetainedRadialSchur_product_of_moment hL d x a z hz hW Y ν
  let p := 2*ginibreRingSpecialDimension (k+1) l
  have hM : Measurable (fun r : J[l]→M[k] ↦ (1+‖r‖)^p) := by
    change Measurable (fun r : J[l]→F[k]→F[k]→ℂ ↦ (1+‖r‖)^p)
    exact ((continuous_const.add continuous_norm).pow p).measurable
  refine (integrable_const ((1+R)^p)).mono' hM.aestronglyMeasurable ?_
  filter_upwards [hTube] with r hr
  change ‖(1+‖r‖)^p‖≤(1+R)^p
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (add_le_add_right hr 1) p

end NHBandPoisson
