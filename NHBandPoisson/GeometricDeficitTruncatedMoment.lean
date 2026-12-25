module

public import NHBandPoisson.RingWindowSymmetricGeometricDeficit
public import NHBandPoisson.SetIntegralSquareMomentBound
public import NHBandPoisson.GaussianProductSquareSumBound
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The geometric deficit reduces to a truncated second moment of the
logarithmic ratio, with a tail error controlled by a square moment. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace NHBandPoisson

def truncatedSquare (R x : ℝ) : ℝ := {y : ℝ | |y| ≤ R}.indicator (fun y ↦ y^2) x

theorem measurable_truncatedSquare (R : ℝ) : Measurable (truncatedSquare R) :=
  (continuous_id.fun_pow 2).measurable.indicator (measurableSet_le continuous_abs.measurable measurable_const)

theorem truncatedSquare_bounds (R x : ℝ) : 0 ≤ truncatedSquare R x ∧ truncatedSquare R x ≤ R^2 := by
  unfold truncatedSquare
  by_cases h : |x| ≤ R
  · rw [indicator_of_mem (show x ∈ {y : ℝ | |y| ≤ R} from h)]
    exact ⟨sq_nonneg _,by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2⟩
  · rw [indicator_of_notMem (show x ∉ {y : ℝ | |y| ≤ R} from h)]
    exact ⟨le_rfl,sq_nonneg _⟩

theorem tendsto_integral_truncatedSquare_gaussianReal (v : ℝ≥0) :
    Tendsto (fun N : ℕ ↦ ∫ x, truncatedSquare (N:ℝ) x ∂gaussianReal 0 v)
      atTop (𝓝 (v:ℝ)) := by
  let μ := gaussianReal 0 v
  have hInt : Integrable (fun x : ℝ ↦ x^2) μ :=
    (memLp_sq_gaussianReal_zero v).integrable (by norm_num)
  have hEq (x : ℝ) : (fun N : ℕ ↦ truncatedSquare (N:ℝ) x) =ᶠ[atTop] fun _ ↦ x^2 := by
    have hNat : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hNat.eventually_ge_atTop |x|] with N hN
    exact indicator_of_mem (show x ∈ {y : ℝ | |y| ≤ (N:ℝ)} from hN) _
  have hPoint (x : ℝ) : Tendsto (fun N : ℕ ↦ truncatedSquare (N:ℝ) x) atTop (𝓝 (x^2)) :=
    tendsto_const_nhds.congr' (hEq x).symm
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun x : ℝ ↦ x^2)
    (Eventually.of_forall fun N : ℕ ↦ (measurable_truncatedSquare (N:ℝ)).aestronglyMeasurable)
    (Eventually.of_forall fun N : ℕ ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (truncatedSquare_bounds _ _).1]
      unfold truncatedSquare
      by_cases hx : |x| ≤ (N:ℝ)
      · rw [indicator_of_mem (show x ∈ {y : ℝ | |y| ≤ (N:ℝ)} from hx)]
      · rw [indicator_of_notMem (show x ∉ {y : ℝ | |y| ≤ (N:ℝ)} from hx)]
        exact sq_nonneg _)
    hInt (ae_of_all _ hPoint)
  rwa [integral_sq_gaussianReal_zero] at h

set_option maxHeartbeats 5500000 in
theorem abs_integral_scaledGeometricDeficit_sub_truncatedMoment_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hPos : ∀ᵐ x ∂P, 0 < X x ∧ 0 < Y x)
    (hXI : Integrable X P) (hMean : (∫ x, X x ∂P) = 1)
    {c R : ℝ} (hc : 0 < c) (hR₀ : 0 ≤ R) (hR : R ≤ c)
    (hSq : MemLp (fun x ↦ c^2*(Real.sqrt (Y x)-Real.sqrt (X x))^2) 2 P)
    (θ : unitInterval) :
    let Z (x : Ω) := c*(Real.log (Y x)-Real.log (X x))
    let K (x : Ω) := c^2*(Real.sqrt (Y x)-Real.sqrt (X x))^2
    let D (x : Ω) := c^2*symmetricGeometricMassDeficit (X x) (Y x) θ
    let a := (θ:ℝ)*(1-(θ:ℝ))/2
    |(∫ x, D x ∂P)-a*(∫ x, X x*truncatedSquare R (Z x) ∂P)| ≤
      (3/2)*R^3/c+(1/2)*Real.sqrt (∫ x, (K x)^2 ∂P)*Real.sqrt (P.real {x | R < |Z x|}) := by
  intro Z K D a
  let S := {x : Ω | R < |Z x|}
  let V (x : Ω) := X x*truncatedSquare R (Z x)
  let b := (3/2)*R^3/c
  have hZ : Measurable Z := ((Real.measurable_log.comp hY).sub (Real.measurable_log.comp hX)).const_mul _
  have hS : MeasurableSet S := measurableSet_lt measurable_const (continuous_abs.measurable.comp hZ)
  have hD : Measurable D := ((measurable_symmetricGeometricMassDeficit_pair θ).comp (hX.prodMk hY)).const_mul _
  have hV : Measurable V := hX.mul ((measurable_truncatedSquare R).comp hZ)
  have hK (x : Ω) : 0 ≤ K x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hKI : Integrable K P := hSq.integrable (by norm_num)
  have hDa : ∀ᵐ x ∂P, 0 ≤ D x ∧ D x ≤ (1/2)*K x := by
    filter_upwards [hPos] with x hx
    refine ⟨mul_nonneg (sq_nonneg _) (symmetricGeometricMassDeficit_nonneg hx.1 hx.2 θ),?_⟩
    exact (mul_le_mul_of_nonneg_left (symmetricGeometricMassDeficit_le_sqrt_sub_sq hx.1 hx.2 θ)
      (sq_nonneg c)).trans_eq (by dsimp [K]; ring)
  have hDI : Integrable D P := by
    refine (hKI.const_mul (1/2:ℝ)).mono' hD.aestronglyMeasurable ?_
    filter_upwards [hDa] with x hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  have hVI : Integrable V P := by
    refine (hXI.const_mul (R^2)).mono' hV.aestronglyMeasurable ?_
    filter_upwards [hPos] with x hx
    change ‖X x*truncatedSquare R (Z x)‖ ≤ R^2*X x
    rw [Real.norm_of_nonneg (mul_nonneg hx.1.le (truncatedSquare_bounds _ _).1),mul_comm (R^2)]
    exact mul_le_mul_of_nonneg_left (truncatedSquare_bounds _ _).2 hx.1.le
  have hErr : ∀ᵐ x ∂P, ‖D x-a*V x‖ ≤ b*X x+(1/2)*S.indicator K x := by
    filter_upwards [hPos,hDa] with x hx hd
    rw [Real.norm_eq_abs]
    by_cases hs : x ∈ S
    · have hz : ¬ |Z x| ≤ R := not_le.mpr hs
      have he : truncatedSquare R (Z x) = 0 :=
        indicator_of_notMem (show Z x ∉ {y : ℝ | |y| ≤ R} from hz) _
      have hb : 0 ≤ b := by unfold b; positivity
      dsimp only [V]
      rw [he,mul_zero,mul_zero,sub_zero,abs_of_nonneg hd.1,indicator_of_mem hs]
      exact hd.2.trans (le_add_of_nonneg_left (mul_nonneg hb hx.1.le))
    · have hz : |Z x| ≤ R := le_of_not_gt hs
      have he : truncatedSquare R (Z x) = (Z x)^2 :=
        indicator_of_mem (show Z x ∈ {y : ℝ | |y| ≤ R} from hz) _
      dsimp only [V]
      rw [he,indicator_of_notMem hs,mul_zero,add_zero,mul_left_comm a]
      have h := abs_scaled_symmetricGeometricMassDeficit_error_le hx.1 hx.2 hc θ hz hR
      change |D x-X x*a*(Z x)^2| ≤ X x*b at h
      rw [mul_assoc,mul_comm (X x) b] at h
      exact h
  have hI : Integrable (fun x ↦ b*X x+(1/2)*S.indicator K x) P :=
    (hXI.const_mul _).add ((hKI.indicator hS).const_mul _)
  have hVmul : Integrable (fun x ↦ a*V x) P := hVI.const_mul _
  have hIn : |(∫ x, D x ∂P)-a*(∫ x, V x ∂P)| ≤
      ∫ x, b*X x+(1/2)*S.indicator K x ∂P := by
    rw [← integral_const_mul,← integral_sub hDI hVmul,← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hI hErr
  have hE : (∫ x, b*X x+(1/2)*S.indicator K x ∂P) =
      b+(1/2)*(∫ x in S, K x ∂P) := by
    rw [integral_add (hXI.const_mul _) ((hKI.indicator hS).const_mul _),
      integral_const_mul,integral_const_mul,hMean,mul_one,integral_indicator hS]
  rw [hE] at hIn
  exact hIn.trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left (setIntegral_le_sqrt_integral_sq_mul_sqrt_measureReal hSq hS) (by norm_num)).trans_eq
    (by ring)))

end NHBandPoisson
