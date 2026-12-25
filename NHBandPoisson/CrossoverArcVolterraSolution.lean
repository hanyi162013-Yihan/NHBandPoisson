module

public import NHBandPoisson.CrossoverArcVolterraWord
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.ProjIcc

/-! The factorially convergent Volterra series constructs the transfer
for bounded coefficients, including the indicator of an arc. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [CompleteSpace A] [NormOneClass A]

def crossoverArcVolterraSolution (C : ℝ→A) (t : ℝ) : A :=
  ∑' n : ℕ,crossoverArcVolterraWord C n t

omit [CompleteSpace A] [NormOneClass A] in
theorem crossoverArcVolterraSolution_zero (C : ℝ→A) :
    crossoverArcVolterraSolution C 0=1 := by
  rw [crossoverArcVolterraSolution,tsum_eq_single 0]
  · rfl
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => simp [crossoverArcVolterraWord]

omit [CompleteSpace A] in
private theorem crossoverArcVolterraWord_le_uniform (C : ℝ→A)
    (hC : ∀ t,IntervalIntegrable C volume 0 t) {M : ℝ} (hM : 0≤M)
    (hBound : ∀ t∈Icc 0 1,‖C t‖≤M) (n : ℕ) (t : ℝ) (ht : t∈Icc 0 1) :
    ‖crossoverArcVolterraWord C n t‖≤M^n/(n.factorial:ℝ) := by
  refine (norm_crossoverArcVolterraWord_le_of_intervalIntegrable C hC hM hBound n t ht).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (mul_nonneg hM ht.1) (mul_le_of_le_one_right hM ht.2) _

theorem continuousOn_crossoverArcVolterraSolution (C : ℝ→A)
    (hC : ∀ t,IntervalIntegrable C volume 0 t) {M : ℝ} (hM : 0≤M)
    (hBound : ∀ t∈Icc 0 1,‖C t‖≤M) :
    ContinuousOn (crossoverArcVolterraSolution C) (Icc 0 1) :=
  continuousOn_tsum (fun n ↦ (continuous_crossoverArcVolterraWord_of_intervalIntegrable C hC n).continuousOn)
    (Real.summable_pow_div_factorial M) (crossoverArcVolterraWord_le_uniform C hC hM hBound)

theorem crossoverArcVolterraSolution_eq_integral (C : ℝ→A)
    (hC : ∀ t,IntervalIntegrable C volume 0 t) {M : ℝ} (hM : 0≤M)
    (hBound : ∀ t∈Icc 0 1,‖C t‖≤M) {t : ℝ} (ht : t∈Icc 0 1) :
    crossoverArcVolterraSolution C t=1+
      (∫ x in (0:ℝ)..t, C x*crossoverArcVolterraSolution C x) := by
  let W := crossoverArcVolterraWord C
  let Φ := crossoverArcVolterraSolution C
  let G (n : ℕ) (x : ℝ) := C x*W n x
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hW (n : ℕ) (x : ℝ) (hx : x∈Icc 0 1) := crossoverArcVolterraWord_le_uniform C hC hM hBound n x hx
  have hSum (x : ℝ) (hx : x∈Icc 0 1) : Summable (fun n ↦ W n x) :=
    (Real.summable_pow_div_factorial M).of_norm_bounded (fun n ↦ hW n x hx)
  have hI (n : ℕ) : Integrable (G n) μ :=
    ((hC t).mul_continuousOn (continuous_crossoverArcVolterraWord_of_intervalIntegrable C hC n).continuousOn).1
  have hNorm (n : ℕ) : (∫ x,‖G n x‖ ∂μ)≤(μ.real univ*M)*(M^n/(n.factorial:ℝ)) := by
    let B := M*(M^n/(n.factorial:ℝ))
    have hBI : Integrable (fun _ : ℝ ↦ B) μ :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hP : ∀ᵐ x ∂μ,‖G n x‖≤B := by
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with x hx
      have hx' : x∈Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.trans ht.2⟩
      exact (norm_mul_le _ _).trans (mul_le_mul (hBound x hx') (hW n x hx') (norm_nonneg _) hM)
    exact (integral_mono_ae (hI n).norm hBI hP).trans_eq
      (by rw [integral_const,smul_eq_mul]; exact (mul_assoc _ _ _).symm)
  have hSi : Summable (fun n ↦ ∫ x,‖G n x‖ ∂μ) :=
    ((Real.summable_pow_div_factorial M).mul_left (μ.real univ*M)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hNorm
  have hPoint (x : ℝ) (hx : x∈Icc 0 1) : C x*Φ x=∑' n,G n x :=
    ((hSum x hx).hasSum.mul_left (C x)).tsum_eq.symm
  have hInt :
      (∫ x in (0:ℝ)..t,C x*Φ x)=∑' n : ℕ,W (n+1) t := by
    rw [intervalIntegral.integral_of_le ht.1]
    change (∫ x,C x*Φ x ∂μ)=_
    have hAE : (fun x ↦ C x*Φ x)=ᵐ[μ](fun x ↦ ∑' n,G n x) := by
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with x hx
      exact hPoint x ⟨hx.1.le,hx.2.trans ht.2⟩
    rw [integral_congr_ae hAE]
    rw [← integral_tsum_of_summable_integral_norm hI hSi]
    apply tsum_congr
    intro n
    change (∫ x in Ioc (0:ℝ) t,G n x)=W (n+1) t
    rw [← intervalIntegral.integral_of_le ht.1]
    rfl
  change Φ t=1+(∫ x in (0:ℝ)..t,C x*Φ x)
  rw [hInt]
  change (∑' n,W n t)=W 0 t+_
  simpa only [Finset.sum_range_one] using ((hSum t ht).sum_add_tsum_nat_add 1).symm

theorem hasDerivAt_crossoverArcVolterraSolution (C : ℝ→A)
    (hC : ∀ t,IntervalIntegrable C volume 0 t) (hCm : StronglyMeasurable C)
    {M : ℝ} (hM : 0≤M) (hBound : ∀ t∈Icc 0 1,‖C t‖≤M)
    {t : ℝ} (ht : t∈Ioo 0 1) (hCt : ContinuousAt C t) :
    HasDerivAt (crossoverArcVolterraSolution C) (C t*crossoverArcVolterraSolution C t) t := by
  let Φ := crossoverArcVolterraSolution C
  let Ψ (x : ℝ) := Φ (projIcc 0 1 zero_le_one x)
  have hΦ : ContinuousOn Φ (Icc 0 1) := continuousOn_crossoverArcVolterraSolution C hC hM hBound
  have hΨ : Continuous Ψ := (continuousOn_iff_continuous_domRestrict.mp hΦ).comp continuous_projIcc
  have hEq (x : ℝ) (hx : x∈Icc 0 1) : Ψ x=Φ x := by
    change Φ (projIcc 0 1 zero_le_one x)=Φ x
    rw [projIcc_of_mem zero_le_one hx]
  let G (x : ℝ) := C x*Ψ x
  have hGi : IntervalIntegrable G volume 0 t := (hC t).mul_continuousOn hΨ.continuousOn
  have hGm : StronglyMeasurable G := hCm.mul hΨ.stronglyMeasurable
  have hGc : ContinuousAt G t := hCt.mul hΨ.continuousAt
  have hD := intervalIntegral.integral_hasDerivAt_right hGi
    hGm.aestronglyMeasurable.stronglyMeasurableAtFilter hGc
  have hEvt : Φ =ᶠ[𝓝 t] (fun u ↦ 1+(∫ x in (0:ℝ)..u,G x)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    have hu' : u∈Icc (0:ℝ) 1 := mem_Icc_of_Ioo hu
    have hJ : (∫ x in (0:ℝ)..u,C x*Φ x)=∫ x in (0:ℝ)..u,G x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hu'.1] at hx
      change C x*Φ x=C x*Ψ x
      rw [hEq x (Icc_subset_Icc_right hu'.2 hx)]
    exact (crossoverArcVolterraSolution_eq_integral C hC hM hBound hu').trans (congrArg (1+·) hJ)
  have h := (hD.const_add (1:A)).congr_of_eventuallyEq hEvt
  change HasDerivAt Φ (C t*Ψ t) t at h
  rwa [hEq t (mem_Icc_of_Ioo ht)] at h

end NHBandPoisson
