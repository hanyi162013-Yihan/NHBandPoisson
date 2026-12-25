module

public import NHBandPoisson.GinibreHaarTubeMarkedOrbital
public import NHBandPoisson.GinibreMicroscopicDividedUnits
public import NHBandPoisson.CrossoverRankOneHaarWeight

/-! At the center of the rank-one window the angular source is one.
The retained marked integral has the same dense units as its unmarked
counterpart. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "X[" l "]" => GinibreHermitianComponent 1→RingIncrements (l+1)
local notation "R[" l "]" => J[l]→Matrix (Fin 1) (Fin 1) ℂ
local notation "U[" l "]" => J[l]→ComplexUnitary (Fin 1)
local notation "Ω[" l "]" => (X[l]×R[l])×U[l]

theorem ginibreCenteredMicroscopicTrace_zero {k l : ℕ} (a : ℂ) (W : ℝ)
    (Y : J[l]→ComplexUnitary (Fin k)) :
    ginibreCenteredMicroscopicTrace a (0:Fin k→ℂ) W Y=0 := by
  let M := Matrix (Fin k) (Fin k) ℂ
  have hZ : Matrix.diagonal (fun _ : Fin k ↦ a)=a • (1:M) := by
    ext i j
    change Matrix.diagonal (fun _ : Fin k ↦ a) i j=a*(1:Matrix (Fin k) (Fin k) ℂ) i j
    by_cases h : i=j <;> simp [h,Matrix.one_apply]
  have hTrace (i : J[l]) : (ginibreRingRadialShift (fun _ ↦ a) Y i).trace=
      (‖a‖^2:ℝ) • ((ginibreRingRadialAngularFactor Y i)⁻¹).trace := by
    have hY : (Y i).val⁻¹=(Y i).valᴴ :=
      Matrix.inv_eq_left_inv (complexUnitary_conjTranspose_mul (Y i))
    unfold ginibreRingRadialShift ginibreRingRadialAngularFactor
    rw [hZ,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_smul,Matrix.mul_one,smul_smul,Matrix.smul_mul,Matrix.trace_smul,
      Matrix.mul_inv_rev,hY,Matrix.trace_mul_comm (ginibreRingAngularLower Y i)⁻¹,
      smul_eq_mul,mul_comm (star a) a]
    have ha : a*star a=((‖a‖^2:ℝ):ℂ) := by
      rw [← Complex.normSq_eq_norm_sq]
      exact Complex.mul_conj a
    rw [ha,Complex.real_smul]
  unfold ginibreCenteredMicroscopicTrace
  simp [hTrace]

set_option maxHeartbeats 9600000 in
theorem ginibreRankOneHaarTranslatedTubeMarkedValue_eq_dense {l n m : ℕ}
    (d : (Fin 1⊕Fin m)≃Site (1+n) (l+1))
    (pv : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (hL : 3≤l+1) (a : ℂ) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hBulk : ‖a‖^2≤1-δ)
    (hW : 4*(1:ℝ)/3+1≤((1+n:ℕ):ℝ))
    (rGram r : ℝ) (hr : 0<r) (χ : U[l]→ℝ) (hχ : Measurable χ)
    (hRange : ∀ Y,χ Y∈Icc (0:ℝ) 1)
    (hν₀ : ginibreFrameTrueTangentMeasure 0 l (1+n) (‖a‖^2) univ≠0)
    (hν₁ : ginibreFrameTrueTangentMeasure 0 l (1+n) (‖a‖^2) univ≠⊤)
    (mark : R[l]→ℂ) (hMark : Measurable mark) {c : ℝ} (hc : 0≤c) :
    let W := 1+n
    let N := W*(l+1)
    let z : Fin 1→ℂ := fun _ ↦ a
    let q := ‖a‖^2
    let μ := (ginibreFrameNormalizedTrueTangentMeasure 0 l W q).restrict (ginibreTangentGramIncrementChart 0 l rGram)
    let ν := ginibreTranslatedWishartTubeMeasure 0 l n r
    let H := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin 1))
    let B := ginibreNormalizeSchurMassField ∘ anchoredConeField ∘
      (ginibreFrameClosedAnchoredReadout (k:=0) (n:=l))
    let f (x : Ω[l]) := (χ x.2:ℂ)*ginibreRingOrdinaryAngularFactor W n q x.2*
      (ginibreCanonicalShiftedSchurIntegral a z W x.1.1 x.1.2 x.2*mark (B x.1.1))
    let P := (ginibrePositiveFramePartition (k:=1) (n:=l) W q).toReal
    let V := ginibreFlatPositiveFrameGaussianVolume 1 (l+1) W
    let U := (ginibreFlatCompactNormalization (l+1) 1 n).re
    let F := (ginibreFlatPositiveFramePartition (k:=1) (n:=l) W).toReal
    let b := (V/F)*(ginibreDenseMoment (n*(l+1)) 1 N/ginibreDenseMoment (N-1) 1 N)
    ‖a‖≤1 →
    (∀ Y,χ Y≠0 → ∀ i,‖ginibreRingRadialShift z Y i‖≤2) →
    (∀ Y,χ Y≠0 → ‖ginibreRingRadialReplacementPrefactor (W:ℝ) n z Y‖≤c) →
    0<V → 0<U → Integrable f ((μ.prod ν).prod H) →
    ginibreSchurHaarTranslatedTubeMarkedValue d pv z rGram r χ mark=
      (ginibreMicroscopicDividedScale 1 N:ℂ)*(b:ℂ)*
        ((((P/V)*(1/U)*ginibreTangentFourierDeterminant l q:ℝ):ℂ)*(∫ x,f x ∂(μ.prod ν).prod H)) := by
  intro W N z q μ ν H B f P V U F b ha hShift hPref hV hU hInt
  let v : Fin 1→ℂ := 0
  have hz : (fun i : Fin 1 ↦ crossoverMicroscopicTestPoint (l+1) W a (v i))=z := by
    funext i
    simp [z,v,crossoverMicroscopicTestPoint]
  have hTrace (Y : U[l]) : Complex.exp (ginibreCenteredMicroscopicTrace a v (W:ℝ) Y)=1 := by
    rw [show v=0 from rfl,ginibreCenteredMicroscopicTrace_zero,Complex.exp_zero]
  have hW' : 4*(((0:ℕ):ℝ)+1)/3+1≤((0+1+n:ℕ):ℝ) :=
    by simpa only [Nat.zero_add,Nat.cast_zero,zero_add] using hW
  have hRaw := ginibreHaarTranslatedTubeMarkedValue_eq_orbital (k:=0) d pv hL a v hδ hδ' hBulk
    hW' rGram r hr χ hχ hRange hν₀ hν₁ mark hMark hc
  dsimp only at hRaw
  have hz' : (fun i : Fin 1 ↦ crossoverMicroscopicTestPoint ((l:ℝ)+1) ((0+1+n:ℕ):ℝ) a (v i))=z := hz
  rw [hz'] at hRaw
  let I := ∫ x,f x ∂(μ.prod ν).prod H
  let K := (complexWishartDensityConstant 1 n)^(l+1)*(complexWishartDensityConstant 1 (N-1))⁻¹
  let S := schurFlagReferenceVolumeFactor N 1*((W:ℝ)/Real.pi)^(1*N)*K.toReal
  let M := (ginibreWishartTiltMass (W:ℝ) 1 n).toReal
  let Δ := ginibreTangentFourierDeterminant l q
  have hα (x : Ω[l]) :
      mark (B x.1.1)*((χ x.2:ℂ)*ginibreRingOrdinaryAngularFactor W n q x.2*
        Complex.exp (ginibreCenteredMicroscopicTrace a v W x.2)*
        ginibreCanonicalShiftedSchurIntegral a z W x.1.1 x.1.2 x.2)=f x := by
    rw [hTrace,mul_one]
    unfold f
    ring
  have hInt' := hInt.congr (ae_of_all _ fun x ↦ (hα x).symm)
  have hCard : Fintype.card (FlagLowerEntry 1)=0 := by
    let _ := isEmpty_flagLowerEntry_one
    exact Fintype.card_eq_zero
  have hV' : 0<1+n := by omega
  have hUnits := ginibreMicroscopicDividedScale_eq_retained_units 1 l n hV'
  dsimp only at hUnits
  simp only [hCard,pow_zero,div_one] at hUnits
  have hrRaw := hRaw (fun i ↦ by simpa [z,v,crossoverMicroscopicTestPoint] using ha) hShift hPref hInt'
  have hIEq : (∫ x : Ω[l],mark (B x.1.1)*((χ x.2:ℂ)*ginibreRingOrdinaryAngularFactor W n q x.2*
      Complex.exp (ginibreCenteredMicroscopicTrace a v W x.2)*
      ginibreCanonicalShiftedSchurIntegral a z W x.1.1 x.1.2 x.2) ∂(μ.prod ν).prod H)=I :=
    integral_congr_ae (ae_of_all _ hα)
  have hT : ginibreSchurHaarTranslatedTubeMarkedValue d pv z rGram r χ mark=
      ((S*P:ℝ):ℂ)*(Δ:ℂ)*(M:ℂ)^(l+1)*I := by
    have HH : ((1:ℂ))*ginibreSchurHaarTranslatedTubeMarkedValue d pv z rGram r χ mark=
        ((S*P:ℝ):ℂ)*(Δ:ℂ)*(M:ℂ)^(l+1)*
          (∫ x : Ω[l],mark (B x.1.1)*((χ x.2:ℂ)*ginibreRingOrdinaryAngularFactor W n q x.2*
            Complex.exp (ginibreCenteredMicroscopicTrace a v W x.2)*
            ginibreCanonicalShiftedSchurIntegral a z W x.1.1 x.1.2 x.2) ∂(μ.prod ν).prod H) := by
      simpa only [S,P,Δ,M,B,W,N,q,μ,ν,H,hCard,pow_zero,Fintype.card_prod,Fintype.card_fin,Nat.zero_add,
        Nat.mul_one,Nat.one_mul,pow_one,Complex.ofReal_one,one_mul,Function.comp_apply] using hrRaw
    rwa [one_mul,hIEq] at HH
  rw [hT]
  have hUnit : (S:ℂ)*(V:ℂ)*((M:ℂ)^(l+1)*(U:ℂ))=(ginibreMicroscopicDividedScale 1 N:ℂ)*(b:ℂ) := by
    exact_mod_cast hUnits
  rw [← hUnit]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hV.ne',Complex.ofReal_ne_zero.mpr hU.ne']
  ring

end NHBandPoisson
