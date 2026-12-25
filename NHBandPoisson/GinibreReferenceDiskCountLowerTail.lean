module

public import NHBandPoisson.GinibreReferenceLaw
public import NHBandPoisson.GinibrePairCorrelation
public import NHBandPoisson.GinibreEigenlineMicroscopicMassMoment
public import Mathlib.Data.Nat.Choose.Cast

/-! A large fixed Ginibre disk has enough eigenvalues for any fixed
nearest-eigenvalue selection, by the first two factorial moments. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

def ginibreWindowCountBelow (m : ℕ) : Set PlanarVagueMeasure :=
  {p | p.measure.real univ<(m:ℝ)}

theorem measurableSet_ginibreWindowCountBelow (m : ℕ) : MeasurableSet (ginibreWindowCountBelow m) := by
  have h : Measurable (fun p : PlanarVagueMeasure ↦ p.measure.real univ) :=
    (((Measure.measurable_coe MeasurableSet.univ).comp PlanarVagueMeasure.measurable_measure)).ennreal_toReal
  exact measurableSet_lt h measurable_const

set_option maxHeartbeats 7300000 in
theorem measureReal_ginibreReferenceDiskCountBelow_le (R : ℝ) (hR : 0≤R) (m : ℕ) (hm : (m:ℝ)<R^2) :
    (((ginibreReferenceLaw : Measure PlanarVagueMeasure).map
      (fun p ↦ p.restrict (closedBall (0:ℂ) R))).real (ginibreWindowCountBelow m))≤R^2/(R^2-(m:ℝ))^2 := by
  let B := closedBall (0:ℂ) R
  let σ := (volume : Measure ℂ).restrict B
  let s := R^2
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBd : Bornology.IsBounded B := isBounded_closedBall
  let _ : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  obtain ⟨P,hMap,hFactors⟩ := hasGinibreWindowLaws_ginibreReferenceLaw B hB hBd
  let μ := (P:Measure WindowConfigurationState)
  have hArea : σ.real univ=Real.pi*s := by
    have h := volume_ginibreMicroscopicDisk_mul_dimension (0:ℂ) hR (show (0:ℝ)<1 by norm_num)
    simp only [Real.sqrt_one,div_one,ENNReal.ofReal_one,mul_one] at h
    rw [Measure.real,show σ univ=volume B by exact Measure.restrict_apply_univ B,
      show volume B=ENNReal.ofReal (Real.pi*s) from h,ENNReal.toReal_ofReal (by positivity)]
  have hMom (k : ℕ) : (windowTupleMeasure σ k).real univ=(Real.pi*s)^k := by
    rw [Measure.real,windowTupleMeasure,Measure.pi_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ENNReal.toReal_pow]
    exact congrArg (·^k) hArea
  obtain ⟨hI₁,h₁⟩ := (hFactors 1 one_pos).integral_choose
  have hi₁ : Integrable (fun x : WindowConfigurationState ↦ (x.1:ℝ)) μ := by
    simpa only [Nat.choose_one_right] using hI₁
  have hmean : (∫ x : WindowConfigurationState,(x.1:ℝ) ∂μ)=s := by
    simp only [Nat.choose_one_right,Nat.factorial_one,Nat.cast_one,div_one,ginibreFactorialDensity_one] at h₁
    rw [h₁,integral_const,hMom 1,pow_one,smul_eq_mul]
    field_simp
  obtain ⟨hI₂,h₂⟩ := (hFactors 2 (by norm_num)).integral_choose
  have hBound : (∫ x : WindowConfigurationState,(x.1.choose 2:ℝ) ∂μ)≤s^2/2 := by
    have H : (∫ x : Fin 2→ℂ,ginibreFactorialDensity x ∂windowTupleMeasure σ 2)≤s^2 := by
      let _ : IsFiniteMeasure (windowTupleMeasure σ 2) := inferInstanceAs
        (IsFiniteMeasure (Measure.pi (fun _ : Fin 2 ↦ σ)))
      calc
        _ ≤ ∫ _ : Fin 2→ℂ,(Real.pi⁻¹)^2 ∂windowTupleMeasure σ 2 :=
          integral_mono_of_nonneg (ae_of_all _ ginibreFactorialDensity_nonneg)
            (integrable_const _) (ae_of_all _ ginibreFactorialDensity_le)
        _ = _ := by
          rw [integral_const,hMom 2,smul_eq_mul,← mul_pow]
          congr 1
          field_simp
    rw [h₂]
    norm_num [Nat.factorial]
    exact div_le_div_of_nonneg_right H (by norm_num)
  let F (x : WindowConfigurationState) := ((x.1:ℝ)-s)^2
  have hF (x : WindowConfigurationState) :
      F x=2*(x.1.choose 2:ℝ)+(1-2*s)*(x.1:ℝ)+s^2 := by
    unfold F
    rw [Nat.cast_choose_two]
    ring
  have hInt : Integrable F μ :=
    ((hI₂.const_mul 2).add (hi₁.const_mul (1-2*s))).add (integrable_const _)
      |>.congr (ae_of_all _ fun x ↦ (hF x).symm)
  have hVar : (∫ x,F x ∂μ)≤s := by
    simp_rw [hF]
    let f (x : WindowConfigurationState) := 2*(x.1.choose 2:ℝ)
    let g (x : WindowConfigurationState) := (1-2*s)*(x.1:ℝ)
    have hf : Integrable f μ := hI₂.const_mul 2
    have hg : Integrable g μ := hi₁.const_mul _
    have hFG : (∫ x,f x+g x ∂μ)=(∫ x,f x ∂μ)+(∫ x,g x ∂μ) := integral_add hf hg
    have hG : (∫ x,f x+g x+s^2 ∂μ)=(∫ x,f x+g x ∂μ)+(∫ _ : WindowConfigurationState,s^2 ∂μ) :=
      integral_add (hf.add hg) (integrable_const _)
    change (∫ x,f x+g x+s^2 ∂μ)≤s
    rw [hG,hFG]
    unfold f g
    rw [integral_const_mul,integral_const_mul,hmean,integral_const,probReal_univ,one_smul]
    nlinarith only [hBound]
  let h := (s-(m:ℝ))^2
  have hh : 0<h := sq_pos_of_pos (sub_pos.mpr hm)
  have hSmall : μ.real {x : WindowConfigurationState | (x.1:ℝ)<m}≤s/h := by
    apply (le_div_iff₀ hh).mpr
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) ?_) hh.le).trans
      ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _) hInt h).trans hVar)
    intro x hx
    change (x.1:ℝ)<m at hx
    change (s-(m:ℝ))^2≤((x.1:ℝ)-s)^2
    have H := pow_le_pow_left₀ (sub_nonneg.mpr hm.le) (sub_le_sub_left hx.le s) 2
    nlinarith only [H]
  change (((ginibreReferenceLaw : Measure PlanarVagueMeasure).map
      (fun p ↦ p.restrict B)).real (ginibreWindowCountBelow m))≤s/h
  rw [← hMap,Measure.real,Measure.map_apply FinitePlanarPoisson.continuous_configuration.measurable
    (measurableSet_ginibreWindowCountBelow m)]
  have hSet : FinitePlanarPoisson.configuration ⁻¹' ginibreWindowCountBelow m=
      {x : WindowConfigurationState | (x.1:ℝ)<m} := by
    ext x
    change (FinitePlanarPoisson.configuration x).measure.real univ<(m:ℝ) ↔ _
    rw [Measure.real,FinitePlanarPoisson.measure_configuration_univ_eq_count,ENNReal.toReal_natCast]
    rfl
  rw [hSet]
  exact hSmall

end NHBandPoisson
