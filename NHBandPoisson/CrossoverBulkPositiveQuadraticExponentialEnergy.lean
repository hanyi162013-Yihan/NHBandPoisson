module

public import NHBandPoisson.CrossoverPositiveDefectWidthShift
public import NHBandPoisson.CrossoverQuadraticFrameMeasure
public import NHBandPoisson.GinibreFrameEnergyMoments
public import NHBandPoisson.RingCoordinateEnergySplit

/-! A fixed positive-frame energy weight can be absorbed by a fixed
decrease in the width of the closed quadratic reference. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem ginibreFrameFieldEnergy_le_quadratic {k l : ℕ} {δ q : ℝ}
    (hδ : 0≤δ) (hδ₁ : δ≤1) (hq : 0≤q) (hBulk : q≤1-δ)
    (Y : Fin (l+1)→HermitianMatrixCoordinates (k+1)) :
    (δ/9)*ginibreFrameFieldEnergy (k:=k) Y≤ginibrePositiveFrameQuadratic q Y := by
  rw [ginibrePositiveFrameQuadratic_eq_scalar]
  unfold ginibreFrameFieldEnergy
  simp_rw [ginibreHermitianFrobeniusSq_eq_component]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have h := flatScoreLinear_coercive hq hδ hδ₁ hBulk
    (fun i ↦ ginibreHermitianTangentComponent (Y i) p)
  unfold quadraticRingEnergy
  linarith only [h]

set_option maxHeartbeats 4000000 in
theorem exists_lintegral_exp_crossoverBulkQuadraticPositiveEnergy_le
    {δ H A : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hA : 0≤A) (k : ℕ) :
    ∃ (W₀ : ℕ) (B : ℝ≥0∞),B≠⊤ ∧
      ∀ {l W : ℕ}, W₀≤W → (l+1:ℝ)/W≤H →
      ∀ {q : ℝ},0≤q → q≤1-δ →
      (∫⁻ x,ENNReal.ofReal (Real.exp (A*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)))
        ∂ginibreFrameQuadraticTangentMeasure k l q (W:ℝ))≤B := by
  obtain ⟨p,hp⟩ := exists_nat_gt (9*A/δ)
  have hp' : A≤(p:ℝ)*(δ/9) := by
    have h := (div_lt_iff₀ hδ).mp hp
    linarith only [h]
  obtain ⟨B,hB,hMass⟩ := exists_ginibreFrameQuadraticTangentMeasure_univ_le (H:=2*H) hδ hδ₁ k
  let C := Real.exp ((p:ℝ)*(((k+1:ℝ)^2/2)*(2*H)))
  refine ⟨2*p+1,ENNReal.ofReal C*B,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB,?_⟩
  intro l W hW hRatio q hq hBulk
  let V := W-p
  have hV : 0<V := by unfold V; omega
  have hW₀ : 0<W := by omega
  have hWV : W=V+p := by unfold V; omega
  have hV₂ : (W:ℝ)≤2*(V:ℝ) := by exact_mod_cast (show W≤2*V by unfold V; omega)
  have hVcast : 0<(V:ℝ) := by exact_mod_cast hV
  have hWcast : 0<(W:ℝ) := by exact_mod_cast hW₀
  have hRatio' : (l+1:ℝ)/V≤2*H := by
    calc
      _ ≤ 2*((l+1:ℝ)/W) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hVcast hWcast]
        nlinarith only [mul_le_mul_of_nonneg_left hV₂ (show 0≤(l+1:ℝ) by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hRatio (by norm_num)
  let Z (w : ℕ) := ginibreFrameTangentFreePartition (k+1) l q (w:ℝ)
  let Q (w : ℕ) := ginibreFrameQuadraticTangentMeasure k l q (w:ℝ)
  let D (y : Fin (l+1)→HermitianMatrixCoordinates (k+1)) := ginibrePositiveFrameQuadratic q y
  let F (x : Fin l→HermitianMatrixCoordinates (k+1)) := ENNReal.ofReal (Real.exp
    (A*ginibreFrameFieldEnergy (ginibreFrameCloseCoordinates (k:=k+1) x)))
  have hF : Measurable F := ((measurable_ginibreFrameFieldEnergy (k:=k) (n:=l).comp
    (measurable_ginibreFrameCloseCoordinates (k:=k+1) (n:=l))).const_mul A).exp.ennreal_ofReal
  have hZ : Z V≤ENNReal.ofReal C*Z W := by
    have h := ginibreFrameTangentFreePartition_le_add_width (k+1) l V p hq hδ hδ₁ hBulk hV
    rw [← hWV] at h
    refine h.trans (mul_le_mul' ?_ le_rfl)
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h₂ : (l:ℝ)/V≤2*H :=
      (div_le_div_of_nonneg_right (show (l:ℝ)≤l+1 by linarith) hVcast.le).trans hRatio'
    simp only [Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) (Nat.cast_nonneg p)
  have hDom (y : Fin l→HermitianMatrixCoordinates (k+1)) :
      ginibreFrameQuadraticHaarWeight q (W:ℝ) y*F y≤ginibreFrameQuadraticHaarWeight q (V:ℝ) y := by
    let x := ginibreFrameCloseCoordinates (k:=k+1) y
    have hE₀ : 0≤ginibreFrameFieldEnergy (k:=k) x := ginibreFrameFieldEnergy_nonneg x
    have hE : A*ginibreFrameFieldEnergy (k:=k) x≤(p:ℝ)*D x := by
      refine (mul_le_mul_of_nonneg_right hp' hE₀).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (ginibreFrameFieldEnergy_le_quadratic hδ.le hδ₁ hq hBulk x) (Nat.cast_nonneg p)
    let J := Real.exp (∑ i, ginibreFrameHaarLogDensity (y i))
    have hJ : 0≤J := Real.exp_nonneg _
    change ENNReal.ofReal (J*Real.exp (-(W:ℝ)*D x))*ENNReal.ofReal (Real.exp (A*ginibreFrameFieldEnergy x))≤
      ENNReal.ofReal (J*Real.exp (-(V:ℝ)*D x))
    simp only [ENNReal.ofReal_mul hJ]
    rw [mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have he : (W:ℝ)=(V:ℝ)+(p:ℝ) := by exact_mod_cast hWV
    rw [he]
    linarith only [hE]
  obtain ⟨hZ₀,hZ₁,_⟩ := ginibreFrameTangentFreeDensity (k:=k+1) (n:=l) hq hδ hδ₁ hBulk hWcast
  have hLeft := (lintegral_ginibreFrameQuadraticHaarWeight_eq_tangent
    (k:=k) (n:=l) hq hδ hδ₁ hBulk hWcast hF).symm
  have hRight := lintegral_ginibreFrameQuadraticHaarWeight_eq_tangent
    (k:=k) (n:=l) hq hδ hδ₁ hBulk hVcast (f:=fun _ ↦ 1) measurable_const
  have hLift : Z W*(∫⁻ x, F (ginibreFrameQuadraticReadout x) ∂Q W)≤
      Z W*(ENNReal.ofReal C*B) := by
    rw [hLeft]
    have hG : (∫⁻ x : Fin l→HermitianMatrixCoordinates (k+1), ginibreFrameQuadraticHaarWeight q (V:ℝ) x)≤Z V*B := by
      rw [show (∫⁻ x : Fin l→HermitianMatrixCoordinates (k+1), ginibreFrameQuadraticHaarWeight q (V:ℝ) x)=Z V*(Q V) univ from
        by simpa only [mul_one,lintegral_const,one_mul] using hRight]
      exact mul_le_mul' le_rfl (hMass hq hBulk hVcast hRatio')
    exact (lintegral_mono hDom).trans (hG.trans ((mul_le_mul' hZ le_rfl).trans_eq (by ac_rfl)))
  have h := mul_le_mul' (le_rfl : (Z W)⁻¹≤(Z W)⁻¹) hLift
  change Z W≠0 at hZ₀
  change Z W≠⊤ at hZ₁
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel hZ₀ hZ₁,one_mul,F,
    ginibreFrameClosedTangentField,ginibreFrameQuadraticReadout,Q] using h

end NHBandPoisson
