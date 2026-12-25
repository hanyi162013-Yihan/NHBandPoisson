module

public import NHBandPoisson.CriticalRingMassIncrementBound

/-! Mean square increment estimates control the change in increment
energy when the endpoint of the increment is moved. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def unitIntervalMassIncrementEnergy (μ : Measure C(unitInterval, ℝ)) (t : unitInterval) : ℝ :=
  ∫ f, (f t-f 0)^2 ∂μ

theorem abs_unitIntervalMassIncrementEnergy_sub_le
    (μ : Measure C(unitInterval, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ s t : unitInterval, Integrable (fun f ↦ (f s-f t)^2) μ ∧
      (∫ f, (f s-f t)^2 ∂μ) ≤ M*dist s t)
    (s t : unitInterval) (hst : (s:ℝ) ≤ t) :
    |unitIntervalMassIncrementEnergy μ s-unitIntervalMassIncrementEnergy μ t| ≤
      2*M*Real.sqrt (dist s t)*Real.sqrt (t:ℝ) := by
  let X := C(unitInterval, ℝ)
  let A (f : X) := f s-f t
  let B (f : X) := (f s-f 0)+(f t-f 0)
  have hC (r u : unitInterval) : Continuous (fun f : X ↦ f r-f u) :=
    (continuous_eval_const r).sub (continuous_eval_const u)
  have hLp (r u : unitInterval) : MemLp (fun f : X ↦ f r-f u) 2 μ :=
    (memLp_two_iff_integrable_sq (hC r u).aestronglyMeasurable).mpr (hBound r u).1
  have hA : MemLp A 2 μ := hLp s t
  have hB : MemLp B 2 μ := (hLp s 0).add (hLp t 0)
  have hBI : Integrable (fun f ↦ (B f)^2) μ :=
    (memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mp hB
  have hD : (∫ f, (B f)^2 ∂μ) ≤ 4*M*(t:ℝ) := by
    calc
      _ ≤ ∫ f : X, 2*((f s-f 0)^2+(f t-f 0)^2) ∂μ := by
        refine integral_mono hBI (((hBound s 0).1.add (hBound t 0).1).const_mul 2) (fun f ↦ ?_)
        unfold B
        nlinarith only [sq_nonneg ((f s-f 0)-(f t-f 0))]
      _ ≤ 2*(M*(s:ℝ)+M*(t:ℝ)) := by
        rw [integral_const_mul,integral_add (hBound s 0).1 (hBound t 0).1]
        have hZ (r : unitInterval) : dist r (0:unitInterval) = (r:ℝ) := by
          change |(r:ℝ)-0| = _
          rw [sub_zero,abs_of_nonneg r.property.1]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
        · simpa only [hZ] using (hBound s 0).2
        · simpa only [hZ] using (hBound t 0).2
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hst hM]
  unfold unitIntervalMassIncrementEnergy
  rw [← integral_sub (hBound s 0).1 (hBound t 0).1]
  have hEq (f : X) : (f s-f 0)^2-(f t-f 0)^2 = A f*B f := by
    dsimp [A,B]
    ring
  simp_rw [hEq]
  calc
    _ ≤ ∫ f, ‖A f‖*‖B f‖ ∂μ := by
      have h := norm_integral_le_integral_norm (fun f ↦ A f*B f) (μ := μ)
      simpa only [norm_mul,Real.norm_eq_abs] using h
    _ ≤ Real.sqrt (∫ f, (A f)^2 ∂μ)*Real.sqrt (∫ f, (B f)^2 ∂μ) :=
      integral_mul_norm_le_sqrt_integral_sq hA hB
    _ ≤ Real.sqrt (M*dist s t)*Real.sqrt (4*M*(t:ℝ)) :=
      mul_le_mul (Real.sqrt_le_sqrt (hBound s t).2) (Real.sqrt_le_sqrt hD)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [show 4*M*(t:ℝ) = 4*(M*(t:ℝ)) by ring,
        Real.sqrt_mul hM,Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)),Real.sqrt_mul hM]
      have h4 : Real.sqrt 4 = 2 := by norm_num
      rw [h4]
      calc
        _ = 2*(Real.sqrt M)^2*Real.sqrt (dist s t)*Real.sqrt (t:ℝ) := by ring
        _ = _ := by rw [Real.sq_sqrt hM]

theorem exists_uniform_unitIntervalMassIncrementEnergy_bounds
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E)) :
    ∃ M > (0:ℝ),
      let μ := (R : Measure C(unitInterval, ℝ))
      (∀ t : unitInterval, 0 ≤ unitIntervalMassIncrementEnergy μ t ∧
        unitIntervalMassIncrementEnergy μ t ≤ M*(t:ℝ)) ∧
      ∀ s t : unitInterval, (s:ℝ) ≤ t →
        |unitIntervalMassIncrementEnergy μ s-unitIntervalMassIncrementEnergy μ t| ≤
          2*M*Real.sqrt ((t:ℝ)-s)*Real.sqrt (t:ℝ) := by
  obtain ⟨M,hM,h⟩ := exists_uniform_integral_abs_massIncrement_pow_le_of_reference_comparison 2 ha hC R hComp
  let μ := (R : Measure C(unitInterval, ℝ))
  have hB (s t : unitInterval) : Integrable (fun f ↦ (f s-f t)^2) μ ∧
      (∫ f, (f s-f t)^2 ∂μ) ≤ M*dist s t := by
    simpa only [sq_abs,Real.sq_sqrt dist_nonneg] using h s t
  refine ⟨M,hM,?_,?_⟩
  · intro t
    refine ⟨integral_nonneg (fun _ ↦ sq_nonneg _),?_⟩
    have hd : dist t (0:unitInterval) = (t:ℝ) := by
      change |(t:ℝ)-0| = _
      rw [sub_zero,abs_of_nonneg t.property.1]
    simpa only [unitIntervalMassIncrementEnergy,hd] using (hB t 0).2
  · intro s t hst
    have hd : dist s t = (t:ℝ)-s := by
      rw [dist_comm]
      change |(t:ℝ)-(s:ℝ)| = _
      rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    simpa only [hd] using abs_unitIntervalMassIncrementEnergy_sub_le μ hM.le hB s t hst

end NHBandPoisson
