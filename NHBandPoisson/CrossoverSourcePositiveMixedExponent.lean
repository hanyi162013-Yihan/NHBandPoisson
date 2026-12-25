module

public import NHBandPoisson.CrossoverSourcePositiveMixedPairing
public import NHBandPoisson.CrossoverSourceShiftedPositivePathLimit
public import NHBandPoisson.CrossoverSourceMicroscopicScales
public import NHBandPoisson.CrossoverWeightedProbabilityTransfer
public import NHBandPoisson.GinibrePhysicalGradeZeroMeasurable

/-! The microscopic translated positive cross exponent vanishes after
weighting by the actual clipped positive likelihood. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal ComplexOrder

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

set_option maxHeartbeats 4900000 in
theorem ginibreRingPhysicalSchurMixedError_eq_crossoverSourcePositiveMixedPairing
    {k l : ℕ} (a : ℂ) (u : U[k+1,l]) (T : M[k+1]) (hT : T.trace = 0) (e : ℝ) :
    ginibreRingPhysicalSchurMixedError a u ((e:ℂ) • T) =
      2*e*(a*crossoverSourcePositiveMixedPairing T u).re := by
  let H := ginibreFramePhysicalPrefix u
  let F := ginibreFrameSiteMass H
  have hF (i : Fin (l+1)) : (F i).PosDef := Matrix.PosDef.mul_conjTranspose_self _
    (Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (ginibreFramePhysicalPrefix_isUnit_det u i)))
  have hCost (A : M[k+1]) : ginibreRingPhysicalSchurCost u A = ginibreSchurMassCost F A := by
    simp only [ginibreRingPhysicalSchurCost,ginibreSchurFrameCost,ginibreSchurFramePairing,
      ginibreSchurMassCost,Complex.re_sum,frameMassThreePointAverage,ginibreFrameSmoothedMass,F,H]
  have hMix := ginibreSchurMassCost_shifted_source F hF a e T
  unfold ginibreRingPhysicalSchurMixedError
  rw [hCost,hCost,hCost,Matrix.trace_smul,hT,smul_zero,star_zero,mul_zero,Complex.zero_re,mul_zero,add_zero]
  unfold crossoverSourcePositiveMixedPairing
  linarith only [hMix]

set_option maxHeartbeats 8500000 in
theorem exists_tendsto_lintegral_crossoverSourcePositive_mixedExponent_gt
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (T : M[k+1]) (hT : T.trace = 0) (a : ℕ → ℂ) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ᶠ n in atTop, ‖a n‖ ≤ A) :
    let μ (n : ℕ) := ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[k+1,l n])
    let e (n : ℕ) := (Real.sqrt (W n*(l n+1:ℝ)))⁻¹
    let D (n : ℕ) (u : U[k+1,l n]) := W n * ginibreRingPhysicalSchurMixedError (a n) u ((e n:ℂ) • T)
    let f (n : ℕ) (u : U[k+1,l n]) := ENNReal.ofReal (Real.exp (-W n*ginibreFrameExactClosedRemainder (q n) u))
    ∃ η₀ > 0, ∀ η > 0, η ≤ η₀ → ∀ ε > 0,
      Tendsto (fun n ↦ ∫⁻ u in {u | ε < |D n u|}, f n u ∂(μ n).restrict (ginibreFrameClippingBox η)) atTop (𝓝 0) := by
  intro μ e D f
  let μ₀ (n : ℕ) := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ₀ n : Measure U[k+1,l n]))
  let c (n : ℕ) := (((2*W n*e n:ℝ):ℂ))*a n
  have hScale : Tendsto (fun n ↦ W n*e n) atTop (𝓝 (Real.sqrt τ)⁻¹) := by
    have h := (tendsto_crossoverSource_microscopic_scales 0 (fun n ↦ (l n+1:ℝ)) W
      (fun _ ↦ by positivity) hW hWide hτ hRatio).1
    simpa only [Nat.cast_zero,sub_zero] using h
  let B := (Real.sqrt τ)⁻¹+1
  have hB : 0 < B := by unfold B; positivity
  have hC : ∀ᶠ n in atTop, ‖c n‖ ≤ 2*B*A := by
    filter_upwards [ha,hScale.eventually_le_const (lt_add_of_pos_right _ zero_lt_one)] with n hn hWn
    have hE : 0 ≤ e n := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hZ : 0 ≤ 2*W n*e n := mul_nonneg (mul_nonneg (by norm_num) (hW n).le) hE
    unfold c
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hZ,mul_assoc (2:ℝ) (W n) (e n)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hWn (by norm_num)) hn (norm_nonneg _) (by positivity)
  have hMix (n : ℕ) (u : U[k+1,l n]) : D n u = (c n*crossoverSourcePositiveMixedPairing T u).re := by
    unfold D c
    rw [ginibreRingPhysicalSchurMixedError_eq_crossoverSourcePositiveMixedPairing _ _ _ hT]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    ring
  have hq₀' : q₀ < 1 := by
    have h := le_of_tendsto hQL (.of_forall hBulk)
    linarith
  obtain ⟨η₀,C,hη₀,_,hSq⟩ := exists_lintegral_crossoverNormalizedQuadraticCutoffLikelihood_le
    q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio k 2 hFin
  refine ⟨η₀,hη₀,?_⟩
  intro η hη hcut ε hε
  let ν (n : ℕ) := (μ n).restrict (ginibreFrameClippingBox η)
  let E (n : ℕ) : Set U[k+1,l n] := {u | ε < |D n u|}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((measurable_ginibreRingPhysicalSchurMixedError (a n)).comp
        (measurable_id.prodMk measurable_const) |>.const_mul _))
  have hf (n : ℕ) : Measurable (f n) :=
    ((measurable_ginibreFrameExactClosedRemainder _).const_mul _).exp.ennreal_ofReal
  have hSq' : ∀ᶠ n in atTop, (∫⁻ u, f n u ^ (2:ℕ) ∂ν n) ≤ ENNReal.ofReal C := by
    filter_upwards [hSq hη hcut] with n hn
    have hEq (u : U[k+1,l n]) : f n u ^ (2:ℕ) =
        ENNReal.ofReal (Real.exp (-(2:ℝ)*W n*ginibreFrameExactClosedRemainder (q n) u)) := by
      unfold f
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),pow_two,← Real.exp_add]
      congr 2
      ring
    simpa only [hEq] using hn
  have hP := tendsto_measureReal_crossoverSourcePositive_mixedPairing_gt q hq₀ hδ hδ' hq hBulk hQL l hL W hW hWide
    hτ hRatio k hFin T hT c (2*B*A) (by positivity) hC hε
  have hP' : Tendsto (fun n ↦ (μ n).real (E n)) atTop (𝓝 0) := hP.congr fun n ↦ by
    simp only [E,hMix]
    rfl
  have hμE : Tendsto (fun n ↦ μ n (E n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ ENNReal.ofReal ((μ n).real (E n))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hP'
    exact h.congr fun _ ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hνE : Tendsto (fun n ↦ ν n (E n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hμE (fun _ ↦ bot_le)
      (fun _ ↦ Measure.restrict_le_self _)
  have h := tendsto_scaled_withDensity_apply_zero ν f hf E hE (fun _ ↦ 1)
    ENNReal.ofReal_ne_top ENNReal.one_ne_top hSq' (.of_forall fun _ ↦ le_rfl) hνE
  refine h.congr fun n ↦ ?_
  rw [one_mul,withDensity_apply _ (hE n)]

end NHBandPoisson
