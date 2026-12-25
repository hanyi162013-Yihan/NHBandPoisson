module

public import NHBandPoisson.CrossoverRankOneSchurPinnedIntegral
public import NHBandPoisson.CrossoverRankOneHaarWeight
public import NHBandPoisson.SchurFlagCoareaRegularity

/-! The absolute rank-one coarea normalization in the periodic
Gaussian model. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin 1 ⊕ Fin m
local notation "P" => FlagLowerEntry 1 → ℂ

theorem schurFlagReferenceVolumeFactor_mul_crossoverRankOneNormalization
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (l k : ℕ) (a : ℂ)
    (ha : δ≤1-‖a‖^2) :
    let N := (k+1)*(l+1)
    schurFlagReferenceVolumeFactor N 1 *
      (((2*Real.pi)⁻¹)^l * (crossoverRankOneSchurConstraintConstant k l a).toReal *
        crossoverRankOnePhysicalNormalization l k a) = (N:ℝ)/Real.pi := by
  intro N
  let W := (k+1:ℝ)
  let L := (l+1:ℝ)
  let q := ‖a‖^2
  let F₀ := ((N-1).factorial:ℝ)
  let G := (k.factorial:ℝ)
  have hn : (N:ℝ)=W*L := by unfold N W L; push_cast; rfl
  have hW : 0<W := by unfold W; positivity
  have hF : 0<F₀ := by unfold F₀; positivity
  have hG : 0<G := by unfold G; positivity
  have hCount : N-1=k*(l+1)+l := by unfold N; rw [Nat.add_mul,one_mul]; omega
  have hNpos : 0<N := by unfold N; positivity
  have hCount' : (N-1)+1=N := Nat.sub_add_cancel (Nat.succ_le_of_lt hNpos)
  have hConst : (crossoverRankOneSchurConstraintConstant k l a).toReal =
      G⁻¹^(l+1) * F₀ * ((W/Real.pi)^N*Real.exp (-(N:ℝ)*q)) := by
    unfold crossoverRankOneSchurConstraintConstant
    simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_natCast]
    rw [ENNReal.toReal_ofReal (by positivity)]
  have hVol : schurFlagReferenceVolumeFactor N 1=Real.pi^(N-1)/F₀ := by
    simp [schurFlagReferenceVolumeFactor,F₀]
  have hGamma : (crossoverRadialGammaConstant k W q)^(l+1) =
      G^(l+1)/(W^k)^(l+1)*Real.exp ((N:ℝ)*q) := by
    unfold crossoverRadialGammaConstant
    rw [mul_pow,div_pow,← Real.exp_nat_mul,hn]
    congr 2
    push_cast
    unfold L
    ring
  have hP : Real.pi^N=Real.pi^(N-1)*Real.pi := by rw [← pow_succ,hCount']
  have hWN : W^N=W^(k*(l+1))*W^l*W := by
    rw [← pow_add,← hCount,← pow_succ,hCount']
  rw [hConst,hVol,crossoverRankOnePhysicalNormalization_eq hδ hδ₁ l k a ha]
  change Real.pi^(N-1)/F₀ * ((2*Real.pi)⁻¹^l * _ *
    ((crossoverRadialGammaConstant k W q)^(l+1) * (L*(2*Real.pi/W)^l))) = _
  rw [hGamma,div_pow (2*Real.pi) W l,div_pow W Real.pi N,← pow_mul W k,
    hWN,hP,inv_pow,inv_pow,neg_mul,Real.exp_neg,hn]
  field_simp [hF.ne',hG.ne',hW.ne',Real.pi_pos.ne']

theorem schurFlagHaarPhysicalDensity_rankOne_eq_lintegral
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) :
    let S := schurFlagReindexedRingSupport d
    let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
    let z : Fin 1 → ℂ := fun _ ↦ a
    schurFlagHaarPhysicalDensity S q σ z =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) *
        ∫⁻ u, crossoverRankOneHaarProfileWeight d q a u ∂complexUnitaryHaar R := by
  intro S σ z
  let : IsEmpty (FlagLowerEntry 1) := isEmpty_flagLowerEntry_one
  have hVol : (volume : Measure P) = Measure.dirac 0 := Measure.volume_pi_eq_dirac 0
  have hV : ‖(Matrix.vandermonde z).det‖^2=1 := by simp [Matrix.vandermonde]
  unfold schurFlagHaarPhysicalDensity
  rw [hV,ENNReal.ofReal_one,one_mul,hVol,lintegral_dirac' 0 Subsingleton.measurable]
  rfl

private theorem coe_lintegral_toReal_eq_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Z : X→ℝ≥0∞) (hZ : Measurable Z) (hFin : (∫⁻ u,Z u ∂μ)≠⊤) :
    ((∫⁻ u,Z u ∂μ).toReal:ℂ)=∫ u, ((Z u).toReal:ℂ) ∂μ := by
  have h := integral_toReal hZ.aemeasurable (ae_lt_top hZ hFin)
  exact (congrArg Complex.ofReal h.symm).trans (integral_complex_ofReal (μ:=μ)).symm

private theorem lintegral_crossoverRankOneHaarProfileWeight_ne_top
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ)
    (hFin : schurFlagFiniteDividedDensity d q (fun _ ↦ a) ≠ ⊤) :
    (∫⁻ u,crossoverRankOneHaarProfileWeight d q a u ∂complexUnitaryHaar R) ≠ ⊤ := by
  let z : Fin 1 → ℂ := fun _ ↦ a
  have hSize : 1+m=(l+1)*(1+k) := by
    have h := Fintype.card_congr d
    simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Site] using h
  have hV : ‖(Matrix.vandermonde z).det‖^2=1 := by simp [Matrix.vandermonde]
  have hc : ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)≠0 := ENNReal.ofReal_ne_zero_iff.mpr (by
    unfold schurFlagReferenceVolumeFactor
    simp only [Fin.prod_univ_one]
    positivity)
  have hPhysFin : schurFlagHaarPhysicalDensity (schurFlagReindexedRingSupport d) q
      (6*(((1+k:ℕ):ℝ≥0)))⁻¹ z ≠ ⊤ := by
    rw [schurFlagHaarPhysicalDensity_eq_finiteFlagFormula d q (by omega : 0<1+k) hSize z,hV,ENNReal.ofReal_one,one_mul]
    exact hFin
  intro he
  have hPhys := schurFlagHaarPhysicalDensity_rankOne_eq_lintegral d q a
  change schurFlagHaarPhysicalDensity (schurFlagReindexedRingSupport d) q (6*(((1+k:ℕ):ℝ≥0)))⁻¹ z =
    _ at hPhys
  rw [hPhys,he,ENNReal.mul_top hc] at hPhysFin
  exact hPhysFin rfl

private theorem coe_lintegral_crossoverRankOneHaarProfileWeight_eq
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ)
    (hFin : schurFlagFiniteDividedDensity d q (fun _ ↦ a) ≠ ⊤) :
    ((∫⁻ u,crossoverRankOneHaarProfileWeight d q a u ∂complexUnitaryHaar R).toReal:ℂ) =
      crossoverRankOneHaarProfileIntegral d q a 0 (fun _ ↦ 1) := by
  have h := coe_lintegral_toReal_eq_integral (complexUnitaryHaar R)
    (crossoverRankOneHaarProfileWeight d q a) (measurable_crossoverRankOneHaarProfileWeight d q a)
    (lintegral_crossoverRankOneHaarProfileWeight_ne_top d q a hFin)
  refine h.trans ?_
  unfold crossoverRankOneHaarProfileIntegral
  simp only [mul_one]
  rfl

theorem toReal_schurFlagHaarPhysicalDensity_rankOne_eq_pinned
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hL : 3≤l+1)
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a : ℂ) (ha : δ≤1-‖a‖^2) {ε : ℝ}
    (hTop : ∀ (j : ℤ) (D : Finset J),
      (∫⁻ z, crossoverPinnedPhysicalRankOneDefectDensity j ε D k a z) ≠ ⊤)
    (hFin : schurFlagFiniteDividedDensity d q (fun _ ↦ a) ≠ ⊤) :
    ((schurFlagHaarPhysicalDensity (schurFlagReindexedRingSupport d) q
      (6*(((1+k:ℕ):ℝ≥0)))⁻¹ (fun _ ↦ a)).toReal:ℂ) =
      ((((k+1)*(l+1):ℕ):ℝ)/Real.pi:ℂ) *
        crossoverRankOnePinnedWindingIntegral l k a (fun _ ↦ 1) := by
  let N := (k+1)*(l+1)
  have hN : 1+m=N := by
    have h := Fintype.card_congr d
    have hSize : 1+m=(l+1)*(1+k) := by
      simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Site] using h
    rw [hSize]
    unfold N
    rw [Nat.add_comm 1 k,Nat.mul_comm]
  have hPhys := schurFlagHaarPhysicalDensity_rankOne_eq_lintegral d q a
  dsimp only at hPhys
  rw [hN] at hPhys
  have hH := crossoverRankOneHaarProfileIntegral_eq_pinned hL d q a (0:P)
    (measurable_const (a:=(1:ℂ))) zero_le_one (fun _ ↦ by simp) hTop
    (crossoverRankOnePhysicalNormalization_pos hδ hδ₁ l k a ha).ne'
  rw [hPhys,ENNReal.toReal_mul,Complex.ofReal_mul,coe_lintegral_crossoverRankOneHaarProfileWeight_eq d q a hFin,hH]
  have hC : (ENNReal.ofReal (schurFlagReferenceVolumeFactor N 1)).toReal =
      schurFlagReferenceVolumeFactor N 1 := ENNReal.toReal_ofReal (by
    unfold schurFlagReferenceVolumeFactor; positivity)
  rw [hC]
  have hNorm : (schurFlagReferenceVolumeFactor N 1:ℂ) *
      (((2*Real.pi)⁻¹)^l * (crossoverRankOneSchurConstraintConstant k l a).toReal *
        crossoverRankOnePhysicalNormalization l k a:ℂ) = (((N:ℝ)/Real.pi:ℝ):ℂ) := by
    exact_mod_cast schurFlagReferenceVolumeFactor_mul_crossoverRankOneNormalization hδ hδ₁ l k a ha
  rw [← mul_assoc,hNorm]
  simp only [N,Complex.ofReal_div,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

end NHBandPoisson
