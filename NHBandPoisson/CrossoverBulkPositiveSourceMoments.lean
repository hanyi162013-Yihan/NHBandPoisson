module

public import NHBandPoisson.CrossoverBulkPositiveClippedDensity
public import NHBandPoisson.CrossoverSourcePositiveShiftedEnvelope
public import NHBandPoisson.CrossoverSourcePositiveQuarticMoment
public import NHBandPoisson.GinibreClosedFrameIncrementBounds

/-! On the retained positive frame the unclipped source exponential
has bounded moments of every prescribed order. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "X[" k "," l "]" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

set_option maxHeartbeats 5100000 in
theorem exists_lintegral_crossoverBulkTrueClippedQuartic_le
    {δ H A : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hA : 0≤A) (k : ℕ) :
    ∃ ε₀>0,∃ C : ℝ≥0∞,C≠⊤ ∧
      ∀ {l W : ℕ},3≤l+1 → 0<W → (l+1:ℝ)/W≤H →
      ∀ {q ε : ℝ},0≤q → q≤1-δ → 0<ε → ε≤ε₀ →
      (∫⁻ x in ginibreFrameClippingBox ε,
        ENNReal.ofReal (Real.exp (A*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)))
        ∂ginibreFrameTrueTangentMeasure k l W q)≤C := by
  obtain ⟨r,B,hr,_,hQ⟩ := exists_lintegral_crossoverSourcePositive_quadraticQuartic_le
    (H:=H) hδ hδ₁ (show 0≤2*A by positivity) k
  obtain ⟨s,E,hs,_,hR⟩ := exists_lintegral_ginibreFrameExactClosedRemainder_le_of_ratio_le
    (H:=H) hδ hδ₁ k 2
  refine ⟨min r s,lt_min hr hs,ENNReal.ofReal E+ENNReal.ofReal B,
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩,?_⟩
  intro l W hL hW hRatio q ε hq hBulk hε hCut
  let x₀ (x : U[k,l]) := A*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  let x₁ (x : U[k,l]) := -(W:ℝ)*ginibreFrameExactClosedRemainder q x
  let Q := ginibreFrameQuadraticTangentMeasure k l q (W:ℝ)
  let S := ginibreFrameClippingBox (k:=k) (n:=l) ε
  have hS : MeasurableSet S := measurableSet_ginibreFrameClippingBox ε
  have hM₀ : Measurable x₀ := ((measurable_ginibreFrameFieldQuartic.comp
    measurable_ginibreFrameClosedTangentField).const_mul _)
  have hM₁ : Measurable x₁ := (measurable_ginibreFrameExactClosedRemainder q).const_mul _
  have hRewrite : (ginibreFrameTrueTangentMeasure k l W q).restrict S =
      (Q.restrict S).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (x₁ x))) := by
    rw [ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity,restrict_withDensity hS]
  rw [hRewrite,lintegral_withDensity_eq_lintegral_mul _ hM₁.exp.ennreal_ofReal hM₀.exp.ennreal_ofReal]
  have hPoint (x : U[k,l]) : ENNReal.ofReal (Real.exp (x₁ x))*ENNReal.ofReal (Real.exp (x₀ x))≤
      ENNReal.ofReal (Real.exp (2*x₁ x))+ENNReal.ofReal (Real.exp (2*x₀ x)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    rcases le_total (x₁ x) (x₀ x) with h|h
    · exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [h]))).trans le_add_self
    · exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [h]))).trans le_self_add
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_add_right _ ((hM₀.const_mul 2).exp.ennreal_ofReal)]
  apply add_le_add
  · have he : ∀ x,2*x₁ x=(-2)*(W:ℝ)*ginibreFrameExactClosedRemainder q x := fun x ↦ by unfold x₁; ring
    simp_rw [he]
    exact hR hL hq hBulk (by exact_mod_cast hW) hε (hCut.trans (min_le_right _ _)) hRatio
  · have he : ∀ x,2*x₀ x=(2*A)*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x) :=
      fun x ↦ by unfold x₀; ring
    simp_rw [he]
    exact hQ hq hBulk (by exact_mod_cast hW) hRatio hε (hCut.trans (min_le_left _ _))

set_option maxHeartbeats 5500000 in
theorem exists_lintegral_crossoverBulkClippedPositiveSource_pow_le
    {δ H : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (k j : ℕ) :
    ∃ ε₀>0,∃ C : ℝ≥0∞,C≠⊤ ∧
      ∀ {l W : ℕ},3≤l+1 → 0<W → (l+1:ℝ)/W≤H →
      ∀ {a : ℂ},‖a‖^2≤1-δ → ∀ {ε : ℝ},0<ε → ε≤ε₀ →
      ∀ (D : M[k]),D.trace=0 →
      ∀ hK : (ginibreCyclicComplexRowCovariance l (‖a‖^2) (W:ℝ)).PosDef,
      let κ := ginibreFrameHierarchicalLaw l (‖a‖^2) (W:ℝ) hK (k+1)
      let p := crossoverBulkPositiveClippedReferenceDensity ε (‖a‖^2) (W:ℝ)
      let e := ginibreFrameQuadraticReadoutEquiv (k+1) l
      (∫⁻ x,ENNReal.ofReal ((Real.exp (crossoverSourcePositiveShiftedExponent (W:ℝ) a D (e.symm x)))^j)
        ∂κ.withDensity p)≤C := by
  obtain ⟨A,hA,hEnv⟩ := exists_crossoverSourcePositiveShiftedExponent_upper k
  obtain ⟨s,hs,C,hC,hM⟩ := exists_lintegral_crossoverBulkTrueClippedQuartic_le (H:=H)
    hδ hδ₁ (show 0≤(j:ℝ)*A by positivity) k
  let B := Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)+1
  have hB : 0<B := by unfold B; positivity
  let r := 1/(160*B)
  have hr : 0<r := by unfold r; positivity
  refine ⟨min s r,lt_min hs hr,C,hC,?_⟩
  intro l W hL hW hRatio a ha ε hε hCut D hD hK κ p e
  let f (x : X[k,l]) := ENNReal.ofReal ((Real.exp (crossoverSourcePositiveShiftedExponent (W:ℝ) a D
    (e.symm x)))^j)
  have hF : Measurable f :=
    ((((measurable_crossoverSourcePositiveShiftedExponent _ _ _ hD).comp e.symm.measurable).exp).pow_const j).ennreal_ofReal
  change (∫⁻ x,f x ∂κ.withDensity p)≤_
  rw [← map_crossoverBulkPositiveClippedReferenceDensity hδ hδ₁ (sq_nonneg ‖a‖) ha W hW ε hK,
    lintegral_map hF e.measurable]
  refine (setLIntegral_mono' (measurableSet_ginibreFrameClippingBox ε) fun x hx ↦ ?_).trans
    (hM hL hW hRatio (sq_nonneg ‖a‖) ha hε (hCut.trans (min_le_left _ _)))
  have hSize (i : Fin (l+1)) : ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/160 := by
    refine (ginibreFrameCoordinateSize_le_clipping hε.le x hx i).trans ?_
    have h₁ : Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)≤B :=
      le_add_of_nonneg_right zero_le_one
    exact (mul_le_mul h₁ (hCut.trans (min_le_right _ _)) hε.le hB.le).trans_eq
      (by unfold r; field_simp [hB.ne'])
  have ha₁ : ‖a‖≤1 := le_of_sq_le_sq (by linarith only [hδ,ha]) zero_le_one
  have hUpper := hEnv (show 0<(W:ℝ) by exact_mod_cast hW) a ha₁ D hD x hSize
  unfold f
  rw [e.symm_apply_apply,← Real.exp_nat_mul]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_left hUpper (Nat.cast_nonneg j)).trans_eq (by ring)

end NHBandPoisson
