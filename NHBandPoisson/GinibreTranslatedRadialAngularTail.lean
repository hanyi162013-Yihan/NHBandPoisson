module

public import NHBandPoisson.GinibreTranslatedRadialTube
public import NHBandPoisson.GinibreWishartFieldExponentialTail
public import NHBandPoisson.GinibreGramAngularRadialError

/-! The translated Wishart tube tail preserves the Gaussian angular
factor under the original Haar integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "L[" l "]" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "R[" m "]" => F⊕Fin m
local notation "U[" l "]" => (L[l]→ComplexUnitary F)

def ginibreRadialTranslatedTubeError {l n m : ℕ}
    (d : R[m]≃Site (k+1+n) (l+1)) (u : ComplexUnitary R[m])
    (z : F→ℂ) (A : M) (r : ℝ) (Y : U[l]) : ℂ :=
  let W := k+1+n
  let μ := Measure.pi (fun _ : L[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
  let S (X : L[l]→M) := ginibreRingSpecialRadialFactor z A (ginibreRingCanonicalAmplitude d u)
    (ginibreRingCanonicalComplement d u) (fun i ↦ X i-ginibreRingRadialShift z Y i) Y
  ginibreRingRadialReplacementPrefactor (W:ℝ) n z Y*
    ((∫ X,S X ∂μ)-(∫ X in ginibreScalarWishartTube (k:=k) (l:=l) r,S X ∂μ))

set_option maxHeartbeats 6800000 in
theorem exists_lintegral_ginibreRadialTranslatedTubeError_uniform_chart
    {qMax : ℝ} (hqMax₁ : qMax<1) :
    ∃ Θ c : ℝ,0<Θ ∧ 0<c ∧ ∀ {r : ℝ},0<r → ∃ σ C : ℝ,0<σ ∧ 0<C ∧
      ∀ {l n m : ℕ},3≤l+1 →
      4*(2*ginibreRingSpecialDimension (k+1) l)≤k+1+n →
      ∀ (d : R[m]≃Site (k+1+n) (l+1)) (u : ComplexUnitary R[m]),
      (∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef) →
      ∀ (z : F→ℂ) (A : M) (a : ℂ) {ρ θ : ℝ},
      (∀ j,‖z j‖≤1) → ‖a‖^2≤qMax → 0≤ρ →
      (∀ j,‖z j-a‖≤min Θ ρ) → θ≤Θ^2 →
      let W := k+1+n
      let α := schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A
      let J₀ := ((l+1:ℕ):ℝ)*((W:ℝ)*((k+1:ℝ)*‖a‖^2+4*(k+1:ℝ)^5*ρ)+(k+1:ℝ)*Real.log 2)
      let ν := Measure.pi (fun _ : L[l] ↦ complexUnitaryHaar F)
      (∫⁻ Y in (ginibreAngularFieldFailure θ)ᶜ,‖ginibreRadialTranslatedTubeError d u z A r Y‖ₑ ∂ν)≤
      ENNReal.ofReal ((ginibreWishartTiltMass (W:ℝ) (k+1) n).toReal^(l+1)*
        Real.exp (J₀+(4*(k+1:ℝ)/3)*α+C*(l+1:ℝ)-σ*(W:ℝ))) *
      (ENNReal.ofReal ((20*(k+1:ℝ)^3)^((k+1)*(k+1))*
        Real.Gamma ((((k+1)*(k+1):ℕ):ℝ)/2+1)*(2*(c*(W:ℝ)))^(-((((k+1)*(k+1):ℕ):ℝ)/2))))^l := by
  let K := (k+1:ℝ)
  let E := ginibreRingSpecialEnvelopeBase (k+1)
  let b := 4*((k+1)*(k+1))
  have hK : 0<K := by unfold K; positivity
  have hE : 1≤E := by
    unfold E ginibreRingSpecialEnvelopeBase
    linarith only [show 0≤((k+1:ℕ):ℝ)*(1+((k+1:ℕ):ℝ))^2 by positivity]
  obtain ⟨Θ₀,hΘ₀,HShift⟩ := exists_ginibreRingRadialShift_chart (Nat.succ_pos k) (b:=1) zero_lt_one
  obtain ⟨Θ₁,hΘ₁,c,hc,HLog⟩ := exists_ginibreRingAngularChart_log_le (k:=k+1) hqMax₁
  let Θ := min Θ₀ Θ₁
  refine ⟨Θ,c,lt_min hΘ₀ hΘ₁,hc,?_⟩
  intro r hr
  obtain ⟨σ,hσ,C₀,hC₀,HTail⟩ := exists_lintegral_ginibreWishart_field_outside_tube_degree_le_exp k b hr
  let C := C₀+(b:ℝ)*(Real.log E+Real.log 3)+Real.log (2*K)
  have hC : 0<C := by
    unfold C
    apply add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hC₀
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Real.log_nonneg hE) (Real.log_nonneg (by norm_num)))))
    apply Real.log_nonneg
    unfold K
    linarith only [Nat.cast_nonneg (α:=ℝ) k]
  refine ⟨σ,C,hσ,hC,?_⟩
  intro l n m hL hDegree d u hMass z A a ρ θ hz ha hρ hNear hθ W α J₀ ν
  let p := 2*ginibreRingSpecialDimension (k+1) l
  have hpEq : p=b*l := by unfold p b ginibreRingSpecialDimension; ring
  have hp : p≤b*(l+1) := by rw [hpEq]; exact Nat.mul_le_mul_left b (Nat.le_succ l)
  let μ := Measure.pi (fun _ : L[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
  let D := ginibreScalarWishartTube (k:=k) (l:=l) r
  let P := (ginibreWishartTiltMass (W:ℝ) (k+1) n).toReal^(l+1)
  let T := (l+1:ℝ)
  let v := (4*K/3)*α
  have hRaw := HTail l W p (Nat.le_add_right _ _) hDegree hp
  have hW : 0<(W:ℝ) := Nat.cast_pos.mpr (by unfold W; omega)
  have hTa : 1≤T := by unfold T; linarith only [Nat.cast_nonneg (α:=ℝ) l]
  have hA : ‖a‖≤1 := by nlinarith only [ha,hqMax₁,norm_nonneg a]
  have hDom (Y : U[l]) (hY : Y∈(ginibreAngularFieldFailure θ)ᶜ) :
      ‖ginibreRadialTranslatedTubeError d u z A r Y‖ₑ≤
        ENNReal.ofReal (P*Real.exp (J₀+v+C*T-σ*(W:ℝ))) *
        ENNReal.ofReal (Real.exp (-(c*(W:ℝ))*(∑ i,ginibreRingAngularGap Y i))) := by
    have hY' := ginibreAngularFieldFailure_compl_subset_ringAngularChart
      (lt_min hΘ₀ hΘ₁).le hθ hY
    have hY₀ := ginibreRingAngularChart_mono (min_le_left _ _) hY'
    have hY₁ := ginibreRingAngularChart_mono (min_le_right _ _) hY'
    have hNear₀ (j : F) : ‖z j-a‖≤Θ₀ := ((hNear j).trans (min_le_left _ _)).trans (min_le_left _ _)
    have hShift := HShift l hL Y a z hA hz hNear₀
      (fun i ↦ (hY₀ i).1) (fun i ↦ (hY₀ i).2)
    have hNorm (i : L[l]) : ‖ginibreRingRadialShift z Y i‖≤(2:ℝ) := by
      have hZ := norm_add_le (ginibreRingRadialShift z Y i-‖a‖^2 • (1:M)) (‖a‖^2 • (1:M))
      rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_one,mul_one] at hZ
      exact hZ.trans ((add_le_add (hShift i).2 (ha.trans hqMax₁.le)).trans_eq (by norm_num))
    have hS := (integrable_and_enorm_ginibreTranslatedSpecial_sub_tube_le d hL u hMass z A hz Y
      (b:=2) (by norm_num) hNorm r (by omega)).2
    have hE₁ : E^(ginibreRingSpecialDimension (k+1) l)*(1+2:ℝ)^p *
        (2*K*Real.exp (C₀*T-σ*(W:ℝ)))≤Real.exp (C*T-σ*(W:ℝ)) := by
      have hp' : (p:ℝ)≤(b:ℝ)*T := by unfold T; exact_mod_cast hp
      have hDimNat : ginibreRingSpecialDimension (k+1) l≤p := by unfold p; omega
      have hDim : (ginibreRingSpecialDimension (k+1) l:ℝ)≤(b:ℝ)*T :=
        (Nat.cast_le.mpr hDimNat).trans hp'
      have hPow (a : ℝ) (ha : 0<a) (j : ℕ) : a^j=Real.exp ((j:ℝ)*Real.log a) := by
        rw [Real.exp_nat_mul,Real.exp_log ha]
      rw [show (1+2:ℝ)=3 by norm_num,
        hPow E (zero_lt_one.trans_le hE),hPow 3 (by norm_num),
        ← Real.exp_log (show 0<2*K from mul_pos (by norm_num) hK)]
      repeat' rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_right hDim (Real.log_nonneg hE)
      have h₂ := mul_le_mul_of_nonneg_right hp' (Real.log_nonneg (show 1≤(3:ℝ) by norm_num))
      have h₃ := mul_le_mul_of_nonneg_right hTa (Real.log_nonneg (show 1≤2*K by
        unfold K; linarith only [Nat.cast_nonneg (α:=ℝ) k]))
      unfold C
      nlinarith only [h₁,h₂,h₃]
    have hP := norm_ginibreRingRadialReplacementPrefactor_le n z Y a hρ hA hz
      (fun j ↦ (hNear j).trans (min_le_right _ _)) (HLog l hL Y hY₁ _ (sq_nonneg _) ha)
    have hTube : ‖(∫ X : L[l]→M,ginibreRingSpecialRadialFactor z A (ginibreRingCanonicalAmplitude d u)
        (ginibreRingCanonicalComplement d u) (fun i ↦ X i-ginibreRingRadialShift z Y i) Y ∂μ)-
        (∫ X in D,ginibreRingSpecialRadialFactor z A (ginibreRingCanonicalAmplitude d u)
          (ginibreRingCanonicalComplement d u) (fun i ↦ X i-ginibreRingRadialShift z Y i) Y ∂μ)‖ₑ≤
        ENNReal.ofReal (Real.exp (C*T-σ*(W:ℝ))*Real.exp v) := by
      refine hS.trans ((mul_le_mul' le_rfl hRaw).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change E^(ginibreRingSpecialDimension (k+1) l)*(1+2:ℝ)^p*
        Real.exp (4*K*((1/3)*α))*(2*K*Real.exp (C₀*T-σ*(W:ℝ)))≤_
      rw [show 4*K*((1/3)*α)=v by unfold v; ring]
      calc
        _ = (E^(ginibreRingSpecialDimension (k+1) l)*(1+2:ℝ)^p*
          (2*K*Real.exp (C₀*T-σ*(W:ℝ))))*Real.exp v := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hE₁ (Real.exp_nonneg _)
    unfold ginibreRadialTranslatedTubeError
    rw [enorm_mul,← ofReal_norm]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hP) hTube).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold P v J₀
    simp only [mul_assoc,← Real.exp_add]
    congr 2
    simp only [W,K,Nat.cast_add,Nat.cast_one]
    ring
  let H (Y : U[l]) := ENNReal.ofReal (P*Real.exp (J₀+v+C*T-σ*(W:ℝ)))*
    ENNReal.ofReal (Real.exp (-(c*(W:ℝ))*(∑ i,ginibreRingAngularGap Y i)))
  have hFirst :
      (∫⁻ Y in (ginibreAngularFieldFailure θ)ᶜ,‖ginibreRadialTranslatedTubeError d u z A r Y‖ₑ ∂ν)≤
        ∫⁻ Y,H Y ∂ν := by
    rw [← lintegral_indicator (measurableSet_ginibreAngularFieldFailure θ).compl]
    apply lintegral_mono
    intro Y
    by_cases hY : Y∈(ginibreAngularFieldFailure θ)ᶜ
    · rw [indicator_of_mem hY]
      exact hDom Y hY
    · rw [indicator_of_notMem hY]
      exact bot_le
  refine hFirst.trans ?_
  unfold H
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul' le_rfl
  simpa only [Nat.cast_succ] using lintegral_ginibreRingAngularPenalty_gaussian_le
    (l:=l) (Nat.succ_pos k) (mul_pos hc hW)


set_option maxHeartbeats 6800000 in
theorem exists_lintegral_ginibreRadialTranslatedTubeError_le
    {qMax r : ℝ} (_hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) (hr : 0<r) :
    ∃ Θ c σ C : ℝ,0<Θ ∧ 0<c ∧ 0<σ ∧ 0<C ∧
      ∀ {l n m : ℕ},3≤l+1 →
      4*(2*ginibreRingSpecialDimension (k+1) l)≤k+1+n →
      ∀ (d : R[m]≃Site (k+1+n) (l+1)) (u : ComplexUnitary R[m]),
      (∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef) →
      ∀ (z : F→ℂ) (A : M) (a : ℂ) {ρ θ : ℝ},
      (∀ j,‖z j‖≤1) → ‖a‖^2≤qMax → 0≤ρ →
      (∀ j,‖z j-a‖≤min Θ ρ) → θ≤Θ^2 →
      let W := k+1+n
      let α := schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A
      let J₀ := ((l+1:ℕ):ℝ)*((W:ℝ)*((k+1:ℝ)*‖a‖^2+4*(k+1:ℝ)^5*ρ)+(k+1:ℝ)*Real.log 2)
      let ν := Measure.pi (fun _ : L[l] ↦ complexUnitaryHaar F)
      (∫⁻ Y in (ginibreAngularFieldFailure θ)ᶜ,‖ginibreRadialTranslatedTubeError d u z A r Y‖ₑ ∂ν)≤
      ENNReal.ofReal ((ginibreWishartTiltMass (W:ℝ) (k+1) n).toReal^(l+1)*
        Real.exp (J₀+(4*(k+1:ℝ)/3)*α+C*(l+1:ℝ)-σ*(W:ℝ))) *
      (ENNReal.ofReal ((20*(k+1:ℝ)^3)^((k+1)*(k+1))*
        Real.Gamma ((((k+1)*(k+1):ℕ):ℝ)/2+1)*(2*(c*(W:ℝ)))^(-((((k+1)*(k+1):ℕ):ℝ)/2))))^l := by
  obtain ⟨Θ,c,hΘ,hc,H⟩ := exists_lintegral_ginibreRadialTranslatedTubeError_uniform_chart (k:=k) hqMax₁
  obtain ⟨σ,C,hσ,hC,H⟩ := H hr
  exact ⟨Θ,c,σ,C,hΘ,hc,hσ,hC,H⟩

end NHBandPoisson
