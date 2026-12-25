module

public import NHBandPoisson.RealDensityShiftCommutation

/-! A finite list of density derivatives has uniform bounds
under convolution with an independent shift. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace NHBandPoisson

structure RealDensityDerivativeChain (P : Measure ℝ) (m : ℕ) where
  value : ℕ → ℝ → ℝ
  bound : ℕ → ℝ
  bounds : ∀ j ≤ m, DensityDerivativeBounds (value j) (bound j)
  nonneg : ∀ t, 0 ≤ value 0 t
  hasDeriv : ∀ j < m, ∀ t, HasDerivAt (value j) (value (j+1) t) t
  tailIntegral : ∀ s t : ℝ, P.real (Ioi s)-P.real (Ioi t) = ∫ x in s..t, value 0 x

namespace RealDensityDerivativeChain

def congr {P Q : Measure ℝ} {m : ℕ} (D : RealDensityDerivativeChain P m) (h : P = Q) :
    RealDensityDerivativeChain Q m where
  value := D.value
  bound := D.bound
  bounds := D.bounds
  nonneg := D.nonneg
  hasDeriv := D.hasDeriv
  tailIntegral := h ▸ D.tailIntegral

theorem measure_eq_withDensity {P : Measure ℝ} [IsFiniteMeasure P] {m : ℕ}
    (D : RealDensityDerivativeChain P m) :
    P = volume.withDensity (fun x ↦ ENNReal.ofReal (D.value 0 x)) :=
  measure_eq_withDensity_of_tail_integral
    (D.bounds 0 (Nat.zero_le m)).translation.integrable D.nonneg D.tailIntegral

def add_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    {m : ℕ} (D : RealDensityDerivativeChain (μ.map X) m) :
    RealDensityDerivativeChain (μ.map (fun p ↦ X p+Y p)) m where
  value j t := ∫ p, D.value j (t-Y p) ∂μ
  bound := D.bound
  bounds j hj := by
    simpa only [probReal_univ,mul_one] using (D.bounds j hj).integral_shift μ hY
  nonneg t := integral_nonneg fun p ↦ D.nonneg (t-Y p)
  hasDeriv j hj t :=
    (D.bounds j hj.le).hasDerivAt_integral_shift μ hY (D.bounds (j+1) (by omega)) (D.hasDeriv j hj) t
  tailIntegral := measureReal_map_add_Ioi_sub_Ioi_eq_intervalIntegral_of_indepFun hX hY hInd
    (D.bounds 0 (Nat.zero_le m)).translation.measurable D.nonneg
    (fun x ↦ (le_abs_self _).trans ((D.bounds 0 (Nat.zero_le m)).pointwise x)) D.tailIntegral

end RealDensityDerivativeChain

end NHBandPoisson
