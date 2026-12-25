module

public import NHBandPoisson.GinibreOffChartGaussianScales
public import NHBandPoisson.GinibreOutsideChartEnvelopeScale
public import NHBandPoisson.GinibreOutsideChartMicroscopicRadius

/-! The Schur reference measure cancels the width powers in the radial,
angular and positive-frame bounds. Only a fixed polynomial and the
recorded exponential action costs remain. -/

@[expose] public noncomputable section

open scoped ENNReal BigOperators

namespace NHBandPoisson

private theorem pow_le_exp_of_le {x L : ℝ} {m : ℕ}
    (hx : 0≤x) (hm : (m:ℝ)≤L) : x^m≤Real.exp (x*L) := by
  calc
    _ ≤ (Real.exp x)^m :=
      pow_le_pow_left₀ hx (by linarith only [Real.add_one_le_exp x]) _
    _ = Real.exp ((m:ℝ)*x) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hx (sub_nonneg.mpr hm)])

theorem exists_ginibreOffChart_normalized_envelope_le (k : ℕ) (C₁ C₂ : ℝ) :
    ∃ C≥(0:ℝ), ∀ (l n : ℕ), 0<k+n →
      ∀ {q q' : ℝ}, q≤1 → 0≤q' → q'≤1 → ∀ u t δ₀ : ℝ,
      let W := k+n
      let L := l+1
      let N := W*L
      let v₀ := (W:ℝ)-(4*(k:ℝ)/3+1)
      let p := ginibreRingSpecialDimension k l
      let B := ginibreRingSpecialEnvelopeBase k^p*(1+q')^(2*p)
      let A := ((W:ℝ)^(-((k:ℝ)^2/2)))^l
      ENNReal.ofReal (schurFlagReferenceVolumeFactor N k)*
        ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*N)*B*Real.exp (-v₀*((k:ℝ)*(L:ℝ)*q)))*
        (ENNReal.ofReal Real.pi)^(Fintype.card (FlagLowerEntry k))*
        (ginibreAlignedWishartMass (W:ℝ) q' k n)^L*
        ENNReal.ofReal (A*Real.exp (-u*(W:ℝ)+C₁*(L:ℝ)))*
        (((complexWishartDensityConstant k n)^L*(complexWishartDensityConstant k (N-k))⁻¹)*
          ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume k L W*
            Real.exp (-(δ₀/2)*t*(W:ℝ)+C₂*(L:ℝ)))) ≤
        ENNReal.ofReal ((((W:ℝ)*(L:ℝ))^(k*k))*
          Real.exp (-(u+(δ₀/2)*t)*(W:ℝ)+C*(L:ℝ)+(k:ℝ)*((W:ℝ)*(L:ℝ))*(q'-q))) := by
  let D := (2*Real.pi)^((k:ℝ)/2)*Real.pi^((k:ℝ)*((k:ℝ)-1)/2)
  let F := (complexWishartSquareDensityConstant k).toReal
  let P := Real.pi⁻¹^k*Real.pi^(Fintype.card (FlagLowerEntry k))
  let E := 4*ginibreRingSpecialEnvelopeBase k
  let S := (4*(k:ℝ)/3+1)*(k:ℝ)
  let C := |C₁|+ |C₂|+D+F+P+E*(2*(k:ℝ)^2)+S
  have hD : 0≤D := by unfold D; positivity
  have hF : 0≤F := ENNReal.toReal_nonneg
  have hP : 0≤P := by unfold P; positivity
  have hE : 0≤E := by unfold E ginibreRingSpecialEnvelopeBase; positivity
  have hS : 0≤S := by unfold S; positivity
  refine ⟨C, by unfold C; positivity,?_⟩
  intro l n hW q q' hq hq' hq'₁ u t δ₀ W L N v₀ p B A
  have hL' : (l:ℝ)≤(L:ℝ) := by unfold L; exact_mod_cast Nat.le_succ l
  have hL : (1:ℝ)≤(L:ℝ) := by unfold L; exact_mod_cast Nat.succ_pos l
  have hW' : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  have hB : 0≤B := by unfold B ginibreRingSpecialEnvelopeBase; positivity
  have hB₁ : B≤E^p := by
    unfold B E
    rw [mul_comm 4,mul_pow,two_mul,pow_add,← mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold ginibreRingSpecialEnvelopeBase; positivity)
    rw [← sq]
    have hSq : (1+q')^2≤(2:ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hq'₁]) 2
    exact pow_le_pow_left₀ (by positivity) (by norm_num at hSq ⊢; exact hSq) _
  have hp : (p:ℝ)≤2*(k:ℝ)^2*(L:ℝ) := by
    unfold p ginibreRingSpecialDimension
    push_cast
    nlinarith only [mul_nonneg (sq_nonneg (k:ℝ)) (sub_nonneg.mpr hL')]
  have hB₂ : B≤Real.exp (E*(2*(k:ℝ)^2)*(L:ℝ)) := by
    exact hB₁.trans (by
      simpa only [mul_assoc] using pow_le_exp_of_le hE hp)
  have hNormalize := ginibreOffChart_width_normalization_eq k l n hW q q'
  dsimp only at hNormalize
  have hScales := ginibreOffChart_gaussian_scales_mul_eq k l hW
  dsimp only at hScales
  let G := ginibreFlatPositiveFrameGaussianVolume k L W
  let Q := (k:ℝ)*((W:ℝ)*(L:ℝ))*(q'-q)
  let K := Real.exp (-v₀*((k:ℝ)*(L:ℝ)*q))
  let J := Real.exp (-u*(W:ℝ)+C₁*(L:ℝ))
  let H := Real.exp (-(δ₀/2)*t*(W:ℝ)+C₂*(L:ℝ))
  have hG : 0≤G := by unfold G ginibreFlatPositiveFrameGaussianVolume; positivity
  have hA : 0≤A := by unfold A; positivity
  have hSplit : ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*N)*B*K)=
      ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*N)*K)*ENNReal.ofReal B := by
    rw [mul_right_comm,ENNReal.ofReal_mul (by positivity)]
  have hF' : complexWishartSquareDensityConstant k=ENNReal.ofReal F :=
    (ENNReal.ofReal_toReal (complexWishartSquareDensityConstant_ne_top k)).symm
  let R := (ginibreAlignedWishartMass (W:ℝ) q' k n)^L
  let Y := (complexWishartDensityConstant k n)^L*(complexWishartDensityConstant k (N-k))⁻¹
  let Z := ENNReal.ofReal (schurFlagReferenceVolumeFactor N k)
  let U := (ENNReal.ofReal Real.pi)^(Fintype.card (FlagLowerEntry k))
  change Z*ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*N)*B*K)*U*R*
    ENNReal.ofReal (A*J)*(Y*ENNReal.ofReal (G*H))≤_
  rw [hSplit]
  calc
    _ = (Z*ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*N)*K)*R*Y)*
        (ENNReal.ofReal B*U*ENNReal.ofReal (A*J)*ENNReal.ofReal (G*H)) := by ac_rfl
    _ = ENNReal.ofReal (((L:ℝ)^((k:ℝ)^2/2)*D^l*(W:ℝ)^(k*k))*
        (P*F^L*B)*Real.exp (Q+S*(L:ℝ)*q)*J*H) := by
      unfold Z R Y K
      rw [hNormalize,hF',← ENNReal.ofReal_pow hF]
      unfold U
      rw [← ENNReal.ofReal_pow Real.pi_pos.le]
      simp only [← ENNReal.ofReal_mul hB]
      have hv : (W:ℝ)^(k*k*L)*G*A=(L:ℝ)^((k:ℝ)^2/2)*D^l*(W:ℝ)^(k*k) := by
        simpa only [G,A,D,L,Nat.cast_succ] using hScales
      repeat' rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← hv]
      unfold P Q S
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hPoly : (L:ℝ)^((k:ℝ)^2/2)≤(L:ℝ)^(k*k) := by
        rw [← Real.rpow_natCast (L:ℝ) (k*k)]
        apply Real.rpow_le_rpow_of_exponent_le hL
        push_cast
        nlinarith only [sq_nonneg (k:ℝ)]
      have hCL₁ : C₁*(L:ℝ)≤|C₁| *(L:ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have hCL₂ : C₂*(L:ℝ)≤|C₂| *(L:ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have hSq : S*(L:ℝ)*q≤S*(L:ℝ) := mul_le_of_le_one_right (by positivity) hq
      calc
        _ = ((L:ℝ)^((k:ℝ)^2/2)*(W:ℝ)^(k*k))*
            (D^l*P*F^L*B)*
            (Real.exp (Q+S*(L:ℝ)*q)*J*H) := by ring
        _ ≤ ((L:ℝ)^(k*k)*(W:ℝ)^(k*k))*
            (Real.exp (D*(L:ℝ))*Real.exp (P*(L:ℝ))*Real.exp (F*(L:ℝ))*
              Real.exp (E*(2*(k:ℝ)^2)*(L:ℝ)))*
            (Real.exp (Q+S*(L:ℝ))*Real.exp (-u*(W:ℝ)+ |C₁| *(L:ℝ))*
              Real.exp (-(δ₀/2)*t*(W:ℝ)+ |C₂| *(L:ℝ))) := by
          have hPl : P≤Real.exp (P*(L:ℝ)) := by
            simpa only [pow_one] using pow_le_exp_of_le hP (m:=1) (by exact_mod_cast hL)
          have hJl : J≤Real.exp (-u*(W:ℝ)+ |C₁| *(L:ℝ)) :=
            Real.exp_le_exp.mpr (add_le_add_right hCL₁ _)
          have hHl : H≤Real.exp (-(δ₀/2)*t*(W:ℝ)+ |C₂| *(L:ℝ)) :=
            Real.exp_le_exp.mpr (add_le_add_right hCL₂ _)
          have hQl : Real.exp (Q+S*(L:ℝ)*q)≤Real.exp (Q+S*(L:ℝ)) :=
            Real.exp_le_exp.mpr (add_le_add_right hSq _)
          have hDl := pow_le_exp_of_le hD hL'
          have hFl := pow_le_exp_of_le hF (le_refl (L:ℝ))
          gcongr
        _ = _ := by
          rw [mul_comm ((L:ℝ)^(k*k)),← mul_pow]
          simp only [mul_assoc,← Real.exp_add]
          congr 2
          unfold C Q
          ring

end NHBandPoisson
