module

public import NHBandPoisson.CrossoverSpatialCriticalRegularStrictTail
public import NHBandPoisson.CrossoverTrueFrameHeightTight

/-! Tightness of the actual anchored prefix and inverse prefix removes
the height cutoff from the exact retained spatial mass. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

set_option maxHeartbeats 3500000 in
theorem measurableSet_crossoverSpatialAnchoredHeightBad (k l : ℕ) (B : ℝ) :
    MeasurableSet {x : X[k,l] | ∃ i, B < max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖} := by
  rw [show {x : X[k,l] | ∃ i, B < max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖} =
      ⋃ i, {x : X[k,l] | B < max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖}
    by ext x; simp]
  apply MeasurableSet.iUnion
  intro i
  have hP : Measurable (fun x : X[k,l] ↦ ginibreFrameAnchoredPrefix x i) :=
    measurable_ginibreFrameActualTangentPrefix_val i
  have hPi : Measurable (fun x : X[k,l] ↦ (ginibreFrameAnchoredPrefix x i)⁻¹) :=
    measurable_complexMatrixInverse.comp hP
  exact measurableSet_lt measurable_const (hP.norm.max hPi.norm)

set_option maxHeartbeats 7400000 in
theorem exists_eventually_crossoverSpatialCriticalRegularHeightTail_le (k : ℕ)
    {D₀ A₀ γ : ℝ} (hD₀ : 0 ≤ D₀) (hγ : 0 < γ)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ)) :
    ∃ β r q : ℝ, 0 < β ∧ 0 < r ∧ 0 < q ∧
    ∀ p : ℝ, 0 < p → ∃ B > 0,
    ∀ (z : (n : ℕ) → F[k] → ℂ) (D : ℕ → M[k]) (a : (n : ℕ) → J[l n] → ℂ) (ε : ℕ → ℝ),
    (∀ᶠ n in atTop, Matrix.diagonal (z n) = (ε n:ℂ) • D n ∧
      (W n:ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 ∧
      (∀ i, ‖a n i‖ ≤ A₀) ∧ (∀ i, ginibreHilbertSchmidtSq (D n-a n i • (1:M[k])) ≤ D₀)) →
    ∀ (U : (n : ℕ) → X[k,l n] → N[k,l n]),
    (∀ᶠ n in atTop, ∀ x ∈ ginibreFrameClippingBox β,
      let V := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      (U n x)ᴴ*(U n x) = 1 ∧ (U n x)*(U n x)ᴴ+V*Vᴴ = 1) →
    ∀ᶠ n in atTop, ∀ s : ℝ, 0 ≤ s →
      (∫⁻ x in ginibreFrameClippingBox β ∩
        {x | ∃ i, B < max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖},
        crossoverSpatialPhysicalRegularStrictMass k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s
          ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) ≤ ENNReal.ofReal p := by
  obtain ⟨β,r,q,hβ,hr,hq,C,hC,Htail⟩ := exists_eventually_crossoverSpatialCriticalRegularStrictTail_le
    k (A₀:=A₀) hD₀ hγ l W hl hW hWpos hRatio
  refine ⟨β,r,q,hβ,hr,hq,?_⟩
  intro p hp
  let η := (p/(C.toReal+1))^2
  have hp' : 0 < p/(C.toReal+1) := by positivity
  have hη : 0 < η := sq_pos_of_pos hp'
  have hSmall : C*(ENNReal.ofReal η)^(1/2:ℝ) ≤ ENNReal.ofReal p := by
    have hRoot : (ENNReal.ofReal η)^(1/2:ℝ) = ENNReal.ofReal (Real.sqrt η) := by
      rw [Real.sqrt_eq_rpow,ENNReal.ofReal_rpow_of_nonneg hη.le (by norm_num)]
    calc
      C*(ENNReal.ofReal η)^(1/2:ℝ) = ENNReal.ofReal (C.toReal*(p/(C.toReal+1))) := by
        rw [hRoot,show Real.sqrt η=p/(C.toReal+1) from Real.sqrt_sq hp'.le,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
      _ ≤ _ := ?_
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < C.toReal+1)).mpr
    nlinarith only [hp]
  obtain ⟨B,hB,HB⟩ := exists_trueFrame_anchoredPrefix_height_tube k (fun _ ↦ 0)
    (q₀:=0) (δ:=1) le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
    tendsto_const_nhds l W hl hWpos (tendsto_natCast_atTop_atTop.comp hW) hγ hRatio hη
  refine ⟨B,hB,?_⟩
  intro z D a ε hSources U hU
  let μ n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
  let S (n : ℕ) := {x : X[k,l n] | ∃ i, B < max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖}
  let g (n : ℕ) := (S n).indicator (fun _ ↦ (1:ℝ≥0∞))
  have hS n : MeasurableSet (S n) := measurableSet_crossoverSpatialAnchoredHeightBad k (l n) B
  have hg n : Measurable (g n) := measurable_const.indicator (hS n)
  have hMoment : ∀ᶠ n in atTop, (∫⁻ x in ginibreFrameClippingBox β, g n x^2 ∂μ n) ≤ ENNReal.ofReal η := by
    filter_upwards [HB] with n hn
    have hEq (x : X[k,l n]) : g n x^2 = g n x := by by_cases hx : x ∈ S n <;> simp [g,hx]
    simp_rw [hEq]
    unfold g
    rw [lintegral_indicator (hS n),lintegral_one,Measure.restrict_apply_univ,Measure.restrict_apply (hS n)]
    exact (measure_mono inter_subset_left).trans hn
  filter_upwards [Htail z D a ε hSources U hU g hg ENNReal.ofReal_ne_top hMoment] with n hn
  intro s hs
  have h := hn s
  let f (x : X[k,l n]) :=
    crossoverSpatialPhysicalRegularStrictMass k (l n) (W n) x (U n x) (z n) (a n) (ε n) r q s
  have hExp : ENNReal.ofReal (Real.exp (-s/5)) ≤ 1 :=
    (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith))).trans_eq ENNReal.ofReal_one
  have hId (x : X[k,l n]) : g n x*f x = (S n).indicator f x := by
    by_cases hx : x ∈ S n <;> simp [g,hx]
  change (∫⁻ x in ginibreFrameClippingBox β, g n x*f x ∂μ n) ≤ _ at h
  simp_rw [hId] at h
  rw [lintegral_indicator (hS n),Measure.restrict_restrict (hS n),inter_comm] at h
  exact h.trans (((mul_le_mul' le_rfl hExp).trans_eq (mul_one _)).trans hSmall)

end NHBandPoisson
