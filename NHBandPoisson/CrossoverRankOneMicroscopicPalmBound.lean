module

public import NHBandPoisson.CrossoverRankOneMicroscopicIntensity
public import NHBandPoisson.CrossoverRankOneComplementPalm

/-! The microscopic tilt leaves exactly the Gaussian squared
displacement in the mixed complementary determinant moment. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace NHBandPoisson

set_option maxHeartbeats 3200000 in
theorem exists_eventually_crossoverRankOneTiltedPalmDet_le
    {δ T : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hT : 0<T) :
    ∃ A B : ℝ, 0<A ∧ 0<B ∧
      ∀ (l k : ℕ→ℕ) (a : ℕ→ℂ) (a₀ : ℂ), Tendsto k atTop atTop →
      Tendsto a atTop (𝓝 a₀) → δ<1-‖a₀‖^2 →
      (∀ᶠ n in atTop, 3≤l n+1 ∧ ((l n+1:ℕ):ℝ)≤T*(k n+1:ℝ)) →
      (∀ᶠ n in atTop, ((k n+1)*(l n+1):ℕ)/(2*Real.pi:ℝ)≤
        crossoverRankOneSpectralDensity (l n) (k n) (a n)) →
      ∀ R≥(0:ℝ), ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖≤R →
        let d := crossoverRankOneRingLayout (l n) (k n)
        let q := schurFlagRingPivots d (by omega : 1≤1+k n)
        let N := ((k n+1)*(l n+1):ℕ)
        let z := crossoverMicroscopicTestPoint ((l n+1:ℕ):ℝ) (k n+1:ℝ) (a n) u
        let t := Complex.exp ((-(Real.sqrt (N:ℝ):ℂ)*conj (a n))*u)
        ENNReal.ofReal (Real.exp (-‖u‖^2)) *
          (∫⁻ p,ENNReal.ofReal (‖t*crossoverRankOnePinnedDet d q (a n) z p/
            crossoverRankOnePinnedDet d q (a n) (a n) p‖^2)
            ∂crossoverRankOneComplementPalmMeasure d q (a n))≤
          ENNReal.ofReal (A*Real.exp (B*R)) := by
  obtain ⟨A,B,hA,hB,H⟩ := exists_eventually_crossoverRankOneMicroscopicIntensity_le hδ hδ₁ hT
  refine ⟨2*A,B,by positivity,hB,?_⟩
  intro l k a a₀ hk ha hBulk hL hPin R hR
  filter_upwards [H l k a a₀ hk ha hBulk hL R hR,hPin] with n hn hp u hu d q N z t
  let J₀ := crossoverRankOnePinTestIntensity d q (a n) (a n)
  let J := crossoverRankOnePinTestIntensity d q (a n) z
  let K : ℝ := (N:ℝ)/Real.pi
  let F := Real.exp (-‖u‖^2)
  let E := Real.exp ((N:ℝ)*(‖z‖^2-‖a n‖^2))
  have hN : 0<(N:ℝ) := by unfold N; positivity
  have hK : 0<K := div_pos hN Real.pi_pos
  have hNorm : (N:ℝ)=((l n+1:ℕ):ℝ)*(k n+1:ℝ) := by unfold N; push_cast; ring
  have hz : z=a n+(((Real.sqrt (N:ℝ))⁻¹:ℝ):ℂ)*u := by
    unfold z crossoverMicroscopicTestPoint
    rw [hNorm]
  obtain ⟨hJ,hJ₁⟩ := hn u hu
  change J≠⊤ at hJ
  change J.toReal/K≤E*(A*Real.exp (B*R)) at hJ₁
  have hJ₂ := (div_le_iff₀ hK).mp hJ₁
  have hPin' : K/2≤J₀.toReal := by
    change K/2≤(crossoverRankOnePinTestIntensity d q (a n) (a n)).toReal
    rw [toReal_crossoverRankOnePinTestIntensity_self]
    convert hp using 1
    unfold K N
    ring
  have hProof : 0<J₀.toReal := (half_pos hK).trans_le hPin'
  have hJ₀ := ENNReal.toReal_pos_iff.mp hProof
  have hRatio : J₀.toReal⁻¹*K≤2 := by
    rw [mul_comm,← div_eq_mul_inv]
    apply (div_le_iff₀ hProof).mpr
    linarith only [hPin']
  have hTilt : F*‖t‖^2*E=1 := by
    have hh : E*‖t‖^2=Real.exp (‖u‖^2) := by
      unfold E t
      rw [hz]
      exact crossover_mixedSourceGaussian_mul_tilt (a n) u hN
    rw [mul_right_comm F,mul_assoc,hh]
    unfold F
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hAbs := lintegral_crossoverRankOneComplementPalmMeasure_ratio_le d q (a n) z t
  refine (mul_le_mul' le_rfl hAbs).trans ?_
  change ENNReal.ofReal F*(J₀⁻¹*(ENNReal.ofReal (‖t‖^2)*J))≤_
  rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hJ₀.1.ne'),← ENNReal.ofReal_toReal hJ,
    ENNReal.toReal_inv,← ENNReal.ofReal_mul (sq_nonneg ‖t‖),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ← ENNReal.ofReal_mul (show 0≤F from Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    F*(J₀.toReal⁻¹*(‖t‖^2*J.toReal)) ≤
        F*(J₀.toReal⁻¹*(‖t‖^2*(E*(A*Real.exp (B*R))*K))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ₂ (sq_nonneg _))
        (inv_nonneg.mpr ENNReal.toReal_nonneg)) (Real.exp_nonneg _)
    _ = (F*‖t‖^2*E)*(J₀.toReal⁻¹*K)*(A*Real.exp (B*R)) := by ring
    _ ≤ _ := by
      rw [hTilt,one_mul]
      exact (mul_le_mul_of_nonneg_right hRatio (by positivity)).trans_eq (by ring)

end NHBandPoisson
