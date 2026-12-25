module

public import NHBandPoisson.CrossoverBulkPhysicalChartSize
public import NHBandPoisson.GinibreFrameEnergyMoments
public import NHBandPoisson.GinibreWishartOperatorEnergy

/-! The three energy envelopes imply a second moment for the retained
determinant on the likelihood-weighted product. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 5300000 in
theorem lintegral_crossoverBulkRetainedScalarFactor_sq_sub_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure (J→M)) (ν : Measure Ω)
    (κ : Measure (Fin l→X)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure κ]
    (Y : Ω→J→M) (hY : Measurable Y)
    (A : Set ((J→M)×(Ω×(Fin l→X))))
    (f : (J→M)×(Ω×(Fin l→X))→ℂ) (c : ℂ) {H : ℝ} (hH : 0≤H)
    (hRad : ∀ z∈A,∀ i,‖z.1 i-1‖≤1)
    (hEnv : ∀ z∈A,‖f z‖≤Real.exp (H*∑ i,(crossoverBulkPhysicalChartSize (k:=k)
      (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 (Y z.2.1) i)^2))
    {R U P D : ℝ≥0∞}
    (hR : (∫⁻ x,ENNReal.ofReal (Real.exp ((2*H)*ginibreWishartFieldClippedOperatorEnergy x)) ∂μ)≤R)
    (hU : (∫⁻ x,ENNReal.ofReal (Real.exp ((4*H)*∑ i,‖Y x i‖^2)) ∂ν)≤U)
    (hP : (∫⁻ x,ENNReal.ofReal (Real.exp ((6*H)*ginibreFrameFieldEnergy
      (ginibreFrameCloseCoordinates (k:=k+1) x))) ∂κ)≤P)
    (hD : (μ.prod (ν.prod κ)) univ≤D) :
    (∫⁻ z,ENNReal.ofReal (‖A.indicator f z-c‖^2) ∂μ.prod (ν.prod κ))≤
      2*((R*(U*P))+ENNReal.ofReal (‖c‖^2)*D) := by
  let ρ := μ.prod (ν.prod κ)
  let E (S : J→M) := ginibreWishartFieldClippedOperatorEnergy S
  let G (x : Ω) := ∑ i,‖Y x i‖^2
  let Jp (x : Fin l→X) := ginibreFrameFieldEnergy (ginibreFrameCloseCoordinates (k:=k+1) x)
  let a (S : J→M) := ENNReal.ofReal (Real.exp ((2*H)*E S))
  let b (x : Ω) := ENNReal.ofReal (Real.exp ((4*H)*G x))
  let d (x : Fin l→X) := ENNReal.ofReal (Real.exp ((6*H)*Jp x))
  have ha : Measurable a := (measurable_ginibreWishartFieldClippedOperatorEnergy.const_mul _).exp.ennreal_ofReal
  have hG : Measurable G := Finset.measurable_sum _ fun i _ ↦
    (((measurable_pi_apply i : Measurable (fun x : J→M ↦ x i)).comp hY).norm).pow_const 2
  have hb : Measurable b := (hG.const_mul _).exp.ennreal_ofReal
  have hd : Measurable d := ((measurable_ginibreFrameFieldEnergy.comp
    measurable_ginibreFrameCloseCoordinates).const_mul _).exp.ennreal_ofReal
  have hProduct (z : (J→M)×(Ω×(Fin l→X))) :
      ENNReal.ofReal (‖A.indicator f z‖^2)≤a z.1*(b z.2.1*d z.2.2) := by
    by_cases hz : z∈A
    · have hRad' : (∑ i,‖z.1 i-1‖^2)=E z.1 := by
        unfold E ginibreWishartFieldClippedOperatorEnergy
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [min_eq_right (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hRad z hz i) 2)]
      have hPos : (∑ i,ginibreFrameCoordinateSize (k:=k)
          (ginibreFrameCloseCoordinates (k:=k+1) z.2.2 i)^2)=Jp z.2.2 := by
        unfold Jp ginibreFrameFieldEnergy ginibreFrameCoordinateSize
        exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (ginibreComplexFrobeniusSq_nonneg _)
      have hR := sum_pow_crossoverBulkPhysicalChartSize_le (k:=k)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 (Y z.2.1) 2
      rw [hRad',hPos] at hR
      rw [indicator_of_mem hz]
      have hF := pow_le_pow_left₀ (norm_nonneg _) (hEnv z hz) 2
      rw [← Real.exp_nat_mul] at hF
      unfold a b d
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← Real.exp_add,← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      refine hF.trans (Real.exp_le_exp.mpr ?_)
      have h := mul_le_mul_of_nonneg_left hR hH
      change H*(∑ i,(crossoverBulkPhysicalChartSize (k:=k)
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 (Y z.2.1) i)^2)≤
        H*(E z.1+2*G z.2.1+3*Jp z.2.2) at h
      push_cast
      linarith only [h]
    · rw [indicator_of_notMem hz,norm_zero,zero_pow (by decide : (2:ℕ)≠0),ENNReal.ofReal_zero]
      exact zero_le
  have hPt (z : (J→M)×(Ω×(Fin l→X))) :
      ENNReal.ofReal (‖A.indicator f z-c‖^2)≤
        2*(a z.1*(b z.2.1*d z.2.2)+ENNReal.ofReal (‖c‖^2)) := by
    have hP' := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (A.indicator f z) c) 2
    have hE : ‖A.indicator f z-c‖^2≤2*(‖A.indicator f z‖^2+‖c‖^2) := by
      nlinarith only [hP',sq_nonneg (‖A.indicator f z‖-‖c‖)]
    refine (ENNReal.ofReal_le_ofReal hE).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    simp only [ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl (add_le_add (hProduct z) le_rfl)
  refine (lintegral_mono hPt).trans ?_
  have hbd : Measurable (fun z : Ω×(Fin l→X) ↦ b z.1*d z.2) :=
    (hb.comp measurable_fst).mul (hd.comp measurable_snd)
  have habd : Measurable (fun z : (J→M)×(Ω×(Fin l→X)) ↦ a z.1*(b z.2.1*d z.2.2)) :=
    (ha.comp measurable_fst).mul (hbd.comp measurable_snd)
  let u (z : (J→M)×(Ω×(Fin l→X))) := a z.1*(b z.2.1*d z.2.2)+ENNReal.ofReal (‖c‖^2)
  have hu : Measurable u := habd.add measurable_const
  change (∫⁻ z,2*u z ∂ρ)≤_
  rw [lintegral_const_mul _ hu]
  have hSum : (∫⁻ z,u z ∂ρ)=(∫⁻ z,a z.1*(b z.2.1*d z.2.2) ∂ρ)
      +(∫⁻ _,ENNReal.ofReal (‖c‖^2) ∂ρ) :=
    lintegral_add_left habd _
  rw [hSum,lintegral_const,lintegral_prod_mul ha.aemeasurable hbd.aemeasurable,
    lintegral_prod_mul hb.aemeasurable hd.aemeasurable]
  exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' hR (mul_le_mul' hU hP)) (mul_le_mul' le_rfl hD))

end NHBandPoisson
