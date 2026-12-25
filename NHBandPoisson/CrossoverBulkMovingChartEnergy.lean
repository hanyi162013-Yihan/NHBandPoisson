module

public import NHBandPoisson.CrossoverBulkTraceProbability

/-! Vanishing fourth energy and bounded second energy give a single
moving chart cutoff and a vanishing cubic trace-log remainder. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

set_option maxHeartbeats 5300000 in
theorem exists_crossoverBulkMovingChartEnergy_of_fourth
    {Ω J : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] [∀ n,Fintype (J n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsFiniteMeasure (μ n)]
    (r : ∀ n,Ω n→J n→ℝ) (hr : ∀ n x i,0≤r n x i)
    (hI₄ : ∀ᶠ n in atTop,Integrable (fun x ↦ ∑ i,(r n x i)^4) (μ n))
    (hFour : Tendsto (fun n ↦ ∫ x,∑ i,(r n x i)^4 ∂μ n) atTop (𝓝 0))
    {B : ℝ} (hTwo : ∀ᶠ n in atTop,Integrable (fun x ↦ ∑ i,(r n x i)^2) (μ n) ∧
      (∫ x,∑ i,(r n x i)^2 ∂μ n)≤B) :
    ∃ b : ℕ→ℝ,(∀ n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (μ n).real {x | ∃ i,b n<r n x i}) atTop (𝓝 0) ∧
      ∀ e>0,Tendsto (fun n ↦ (μ n).real {x | e<b n*∑ i,(r n x i)^2}) atTop (𝓝 0) := by
  let F n (x : Ω n) := ∑ i,(r n x i)^4
  let E n (x : Ω n) := ∑ i,(r n x i)^2
  let α n := ∫ x,F n x ∂μ n
  have hF (n : ℕ) (x : Ω n) : 0≤F n x := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hr n x i) _
  have hα n : 0≤α n := integral_nonneg (hF n)
  let u n := Real.sqrt (α n)
  let v n := Real.sqrt (Real.sqrt (u n))
  let d n := (((n+1:ℕ):ℝ))⁻¹
  let b n := v n+d n
  have hu₀ n : 0≤u n := Real.sqrt_nonneg _
  have hv₀ n : 0≤v n := Real.sqrt_nonneg _
  have hd n : 0<d n := by unfold d; positivity
  have hb n : 0<b n := add_pos_of_nonneg_of_pos (hv₀ n) (hd n)
  have hSqrt {g : ℕ→ℝ} (hg : Tendsto g atTop (𝓝 0)) :
      Tendsto (fun n ↦ Real.sqrt (g n)) atTop (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ g) atTop (𝓝 0)
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hg
  have hu : Tendsto u atTop (𝓝 0) := hSqrt hFour
  have hv : Tendsto v atTop (𝓝 0) := hSqrt (hSqrt hu)
  have hClock : Tendsto (fun n : ℕ ↦ ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ n) tendsto_id)
  have hd' : Tendsto d atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hClock
  have hB₀ : Tendsto b atTop (𝓝 0) := by simpa only [b,zero_add] using hv.add hd'
  refine ⟨b,hb,hB₀,?_,?_⟩
  · refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hu
    filter_upwards [hI₄] with n hn
    have hb₄ : 0<(b n)^4 := pow_pos (hb n) _
    have hv₄ : (v n)^4=u n := by
      unfold v
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (hu₀ n)]
    have hU : u n≤(b n)^4 := by
      rw [← hv₄]
      exact pow_le_pow_left₀ (hv₀ n) (le_add_of_nonneg_right (hd n).le) 4
    have hSub : {x : Ω n | ∃ i,b n<r n x i} ⊆ {x | (b n)^4≤F n x} := by
      rintro x ⟨i,hi⟩
      exact (pow_le_pow_left₀ (hb n).le hi.le 4).trans
        (Finset.single_le_sum (fun j _ ↦ pow_nonneg (hr n x j) _) (Finset.mem_univ i))
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hF n)) hn ((b n)^4)
    have hCap : (μ n).real {x | ∃ i,b n<r n x i}*(b n)^4≤α n :=
      (mul_le_mul_of_nonneg_right (measureReal_mono hSub (measure_ne_top _ _)) hb₄.le).trans
        (by simpa only [mul_comm] using h)
    have hMul : α n≤u n*(b n)^4 := by
      rw [← Real.sq_sqrt (hα n)]
      exact (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hU (hu₀ n) :
        (Real.sqrt (α n))^2≤u n*(b n)^4)
    exact le_of_mul_le_mul_right (hCap.trans hMul) hb₄
  · intro e he
    have hLimit : Tendsto (fun n ↦ b n*B/e) atTop (𝓝 0) := by
      simpa only [zero_mul,zero_div] using (hB₀.mul_const B).div_const e
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hLimit
    filter_upwards [hTwo] with n hn
    have hF' : Integrable (fun x ↦ b n*E n x) (μ n) := hn.1.const_mul _
    have hE' (x : Ω n) : 0≤b n*E n x :=
      mul_nonneg (hb n).le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hE') hF' e
    apply (le_div_iff₀ he).mpr
    rw [integral_const_mul] at h
    exact (mul_le_mul_of_nonneg_right (measureReal_mono (fun _ hx ↦ (show e<b n*E n _ from hx).le)
      (measure_ne_top _ _)) he.le).trans ((by simpa only [mul_comm e] using h :
      (μ n).real {x | e≤b n*E n x}*e≤b n*∫ x,E n x ∂μ n).trans (mul_le_mul_of_nonneg_left hn.2 (hb n).le))

end NHBandPoisson
