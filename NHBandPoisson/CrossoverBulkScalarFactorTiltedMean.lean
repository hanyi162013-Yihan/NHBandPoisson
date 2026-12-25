module

public import NHBandPoisson.CrossoverWeightedProbabilityTransfer
public import NHBandPoisson.CrossoverCoupledFramePairMoments

/-! An energy bound under the likelihood-weighted measure suffices to
replace the determinant factor in each bounded test. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 3900000 in
theorem tendsto_integral_norm_zero_of_mass_and_sq
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) (f : ∀ n,Ω n→ℂ) (hf : ∀ n,Measurable (f n))
    {M B : ℝ} (hM : 0≤M) (hB : 0≤B)
    (hMass : ∀ᶠ n in atTop,μ n univ≤ENNReal.ofReal M)
    (hSq : ∀ᶠ n in atTop,Integrable (fun x ↦ ‖f n x‖^2) (μ n) ∧
      (∫ x,‖f n x‖^2 ∂μ n)≤B)
    (hProb : ∀ ε>0,Tendsto (fun n ↦ (μ n).real {x | ε<‖f n x‖}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x,‖f n x‖ ∂μ n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h ↦ .of_forall fun _ ↦ h.trans_le (integral_nonneg fun _ ↦ norm_nonneg _),?_⟩
  intro a ha
  let e := a/(3*(M+1))
  let d := a/(3*(B+1))
  have he : 0<e := by unfold e; positivity
  have hd : 0<d := by unfold d; positivity
  let S (n : ℕ) : Set (Ω n) := {x | e<‖f n x‖}
  have hS n : MeasurableSet (S n) := measurableSet_lt measurable_const (hf n).norm
  have hTail : Tendsto (fun n ↦ (4*d)⁻¹*(μ n).real (S n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hProb e he).const_mul ((4*d)⁻¹)
  filter_upwards [hMass,hSq,hTail.eventually_lt_const (show 0<a/3 by positivity)] with n hn hI hT
  let : IsFiniteMeasure (μ n) := ⟨hn.trans_lt ENNReal.ofReal_lt_top⟩
  let j (x : Ω n) := (S n).indicator (fun _ ↦ (4*d)⁻¹) x
  have hj : Integrable j (μ n) := (integrable_const _).indicator (hS n)
  have hP (x : Ω n) : ‖f n x‖≤e+d*‖f n x‖^2+j x := by
    by_cases hx : x∈S n
    · rw [show j x=(4*d)⁻¹ from indicator_of_mem hx _]
      have h : ‖f n x‖≤d*‖f n x‖^2+(4*d)⁻¹ := by
        apply le_of_mul_le_mul_right _ (show 0<4*d by positivity)
        have hInv : (4*d)⁻¹*(4*d)=1 := inv_mul_cancel₀ (by positivity)
        rw [add_mul,hInv]
        nlinarith only [sq_nonneg (2*d*‖f n x‖-1)]
      exact h.trans (by linarith only [he])
    · rw [show j x=0 from indicator_of_notMem hx _]
      have h : ‖f n x‖≤e := le_of_not_gt hx
      exact h.trans (by linarith only [mul_nonneg hd.le (sq_nonneg ‖f n x‖)])
  have hU := ((integrable_const e).add (hI.1.const_mul d)).add hj
  have hInt : Integrable (fun x ↦ ‖f n x‖) (μ n) :=
    hU.mono' (hf n).norm.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hP x)
  have hBound := integral_mono hInt hU hP
  change (∫ x,‖f n x‖ ∂μ n)≤∫ x,e+d*‖f n x‖^2+j x ∂μ n at hBound
  have hSum := integral_add ((integrable_const e).add (hI.1.const_mul d)) hj
  have hSum' := integral_add (integrable_const e) (hI.1.const_mul d)
  simp only [Pi.add_apply] at hSum hSum'
  rw [hSum,hSum',integral_const,integral_const_mul,
    show (∫ x,j x ∂μ n)=(4*d)⁻¹*(μ n).real (S n) by
      rw [show j=(S n).indicator (fun _ ↦ (4*d)⁻¹) from rfl,
        integral_indicator (hS n),setIntegral_const,smul_eq_mul,mul_comm],
    smul_eq_mul,mul_comm ((μ n).real univ)] at hBound
  have hM' : (μ n).real univ≤M := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq
    (ENNReal.toReal_ofReal hM)
  have heM : e*M≤a/3 := by
    refine (mul_le_mul_of_nonneg_left (show M≤M+1 by linarith) he.le).trans_eq ?_
    unfold e
    field_simp
  have hdB : d*B≤a/3 := by
    refine (mul_le_mul_of_nonneg_left (show B≤B+1 by linarith) hd.le).trans_eq ?_
    unfold d
    field_simp
  exact hBound.trans_lt (by
    have he' := (mul_le_mul_of_nonneg_left hM' he.le).trans heM
    have hd' := (mul_le_mul_of_nonneg_left hI.2 hd.le).trans hdB
    linarith only [he',hd',hT])


set_option maxHeartbeats 3300000 in
theorem tendsto_integral_norm_crossoverBulkScalarFactor_underDensity
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (d : ∀ n,Ω n→ℝ≥0∞) (hd : ∀ n,Measurable (d n))
    (f : ∀ n,Ω n→ℂ) (hf : ∀ n,Measurable (f n)) (c : ℂ)
    {B C : ℝ≥0∞} (hB : B≠⊤) (hC : C≠⊤)
    (hD : ∀ᶠ n in atTop,(∫⁻ x,(d n x)^2 ∂μ n)≤B)
    (hMom : ∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (‖f n x-c‖^2) ∂(μ n).withDensity (d n))≤C)
    (hProb : ∀ ε>0,Tendsto (fun n ↦ (μ n).real {x | ε<‖f n x-c‖}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x,‖f n x-c‖ ∂(μ n).withDensity (d n)) atTop (𝓝 0) := by
  let ν n := (μ n).withDensity (d n)
  let M := (B^(1/2:ℝ)).toReal
  have hTop : B^(1/2:ℝ)≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB
  have hMeas n : Measurable (fun x ↦ f n x-c) := (hf n).sub_const c
  have hMass : ∀ᶠ n in atTop,ν n univ≤ENNReal.ofReal M := by
    filter_upwards [hD] with n hn
    have h := withDensity_apply_le_lintegral_sq_mul_measure_sqrt (μ n) (hd n) MeasurableSet.univ
    rw [measure_univ (μ:=μ n),ENNReal.one_rpow,mul_one] at h
    rw [show ENNReal.ofReal M=B^(1/2:ℝ) from ENNReal.ofReal_toReal hTop]
    exact h.trans (ENNReal.rpow_le_rpow hn (by norm_num))
  have h₂ : ∀ᶠ n in atTop,Integrable (fun x ↦ ‖f n x-c‖^2) (ν n) ∧
      (∫ x,‖f n x-c‖^2 ∂ν n)≤C.toReal := hMom.mono fun n hn ↦
    integrable_nonneg_le_toReal_of_lintegral_ofReal_le ((hMeas n).norm.pow_const 2)
      (fun _ ↦ sq_nonneg _) hC hn
  refine tendsto_integral_norm_zero_of_mass_and_sq ν (fun n x ↦ f n x-c) hMeas
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hMass h₂ ?_
  intro ε hε
  let S (n : ℕ) : Set (Ω n) := {x | ε<‖f n x-c‖}
  have hSet n : MeasurableSet (S n) := measurableSet_lt measurable_const ((hMeas n).norm)
  have hSmall : Tendsto (fun n ↦ μ n (S n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top _ _)).mp (hProb ε hε)
  have h := tendsto_scaled_withDensity_apply_zero μ d hd S hSet (fun _ ↦ 1) hB ENNReal.one_ne_top hD
    (.of_forall fun _ ↦ le_rfl) hSmall
  simp only [one_mul] at h
  exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h

end NHBandPoisson
