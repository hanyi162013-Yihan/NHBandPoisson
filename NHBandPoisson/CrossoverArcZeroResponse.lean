module

public import NHBandPoisson.CrossoverArcBipartiteBridgeTransfer

/-! At zero coupling the response is the first alternating coefficient. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

theorem crossoverArcBipartiteTransfer_zero (p q : ℝ→ℂ) (t : ℝ) :
    crossoverArcBipartiteTransfer 0 0 p q t=1 := by
  have h (u : ℝ) : crossoverArcBipartiteCoefficient 0 0 p q u=0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [crossoverArcBipartiteCoefficient,crossoverArcBipartiteCoupling]
  unfold crossoverArcBipartiteTransfer crossoverArcVolterraSolution
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => simp [crossoverArcVolterraWord,h]

theorem crossoverArcBipartiteResponse_zero_eq_product (p q : ℝ→ℂ)
    (hp : IntervalIntegrable p volume 0 1) (hq : IntervalIntegrable q volume 0 1) :
    crossoverArcBipartiteResponse 0 0 p q=
      (∫ t in (0:ℝ)..1,p t)*(∫ t in (0:ℝ)..1,q t) := by
  unfold crossoverArcBipartiteResponse
  simp only [crossoverArcBipartiteTransfer_zero,mul_one]
  rw [integral_crossoverArcBipartiteDiagonal p q hp hq,Matrix.det_diagonal,Fin.prod_univ_two]
  rfl

theorem crossoverArcAlternatingIntegral_two_sum_eq_product (p q : ℝ→ℂ)
    (hp : ∀ t,IntervalIntegrable p volume 0 t)
    (hq : ∀ t,IntervalIntegrable q volume 0 t) (hpm : Measurable p) (hqm : Measurable q)
    {S : Set ℝ} (hS : S.Countable)
    (hP : ∀ t∈Ioo (0:ℝ) 1 \ S, ContinuousAt p t)
    (hQ : ∀ t∈Ioo (0:ℝ) 1 \ S, ContinuousAt q t) :
    crossoverArcAlternatingIntegral 2 q p 1+crossoverArcAlternatingIntegral 2 p q 1=
      (∫ t in (0:ℝ)..1,p t)*(∫ t in (0:ℝ)..1,q t) := by
  let P (t : ℝ) := ∫ x in (0:ℝ)..t,p x
  let Q (t : ℝ) := ∫ x in (0:ℝ)..t,q x
  have hPc : Continuous P := intervalIntegral.continuous_primitive (fun u v ↦ (hp u).symm.trans (hp v)) 0
  have hQc : Continuous Q := intervalIntegral.continuous_primitive (fun u v ↦ (hq u).symm.trans (hq v)) 0
  have hD (t : ℝ) (ht : t∈Ioo (0:ℝ) 1 \ S) :
      HasDerivAt (fun x ↦ P x*Q x) (q t*P t+p t*Q t) t := by
    have h₁ : HasDerivAt P (p t) t := intervalIntegral.integral_hasDerivAt_right (hp t)
      hpm.aestronglyMeasurable.stronglyMeasurableAtFilter (hP t ht)
    have h₂ : HasDerivAt Q (q t) t := intervalIntegral.integral_hasDerivAt_right (hq t)
      hqm.aestronglyMeasurable.stronglyMeasurableAtFilter (hQ t ht)
    convert h₁.mul h₂ using 1
    ring
  have h₁ : IntervalIntegrable (fun t ↦ q t*P t) volume 0 1 := (hq 1).mul_continuousOn hPc.continuousOn
  have h₂ : IntervalIntegrable (fun t ↦ p t*Q t) volume 0 1 := (hp 1).mul_continuousOn hQc.continuousOn
  have h := integral_eq_of_hasDerivAt_off_countable_of_le _ _ zero_le_one hS
    (hPc.mul hQc).continuousOn hD (h₁.add h₂)
  have hP₀ : P 0=0 := intervalIntegral.integral_same
  have hQ₀ : Q 0=0 := intervalIntegral.integral_same
  change (∫ t in (0:ℝ)..1,q t*P t+p t*Q t)=P 1*Q 1-P 0*Q 0 at h
  rw [intervalIntegral.integral_add h₁ h₂,hP₀,hQ₀,mul_zero,sub_zero] at h
  simpa [crossoverArcAlternatingIntegral,P,Q] using h

theorem crossoverArcBridgeResponse_zero_eq_alternatingSeries (d : ℝ) (m : ℤ)
    (f : C(unitInterval,ℝ)×C(unitInterval,ℝ)) :
    crossoverArcBridgeResponse 0 0 d m f=∑' n : ℕ,(0:ℂ)^n*
      (crossoverArcBridgeAlternatingWord (n+1) m false (crossoverArcIntervalMark d) f+
        crossoverArcBridgeAlternatingWord (n+1) m true (crossoverArcIntervalMark d) f) := by
  let q (t : ℝ) := Complex.exp (crossoverArcBridgePhaseOnLine m f t)
  let qInv (t : ℝ) := Complex.exp (-crossoverArcBridgePhaseOnLine m f t)
  let p (t : ℝ) := crossoverArcIntervalMark d t*qInv t
  have hQ : Continuous q := Complex.continuous_exp.comp (continuous_crossoverArcBridgePhaseOnLine m f)
  have hInv : Continuous qInv :=
    Complex.continuous_exp.comp (continuous_crossoverArcBridgePhaseOnLine m f).neg
  have hP (t : ℝ) : IntervalIntegrable p volume 0 t :=
    intervalIntegrable_crossoverArcIntervalMark_mul d qInv hInv t
  have hPc (t : ℝ) (ht : t∈Ioo (0:ℝ) 1 \ ({d}:Set ℝ)) : ContinuousAt p t :=
    (continuousAt_crossoverArcIntervalMark_of_pos ht.1.1 (by simpa only [mem_singleton_iff] using ht.2)
      ).mul hInv.continuousAt
  change crossoverArcBipartiteResponse 0 0 p q=_
  rw [tsum_eq_single 0]
  · rw [pow_zero,one_mul,crossoverArcBipartiteResponse_zero_eq_product p q (hP 1)
      (hQ.intervalIntegrable 0 1)]
    exact (crossoverArcAlternatingIntegral_two_sum_eq_product p q hP
      (hQ.intervalIntegrable 0) ((measurable_crossoverArcIntervalMark d).mul hInv.measurable)
      hQ.measurable (countable_singleton d) hPc (fun _ _ ↦ hQ.continuousAt)).symm
  · intro n hn
    rw [zero_pow hn,zero_mul]

end NHBandPoisson
