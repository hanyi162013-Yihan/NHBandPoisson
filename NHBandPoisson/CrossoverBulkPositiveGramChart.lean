module

public import NHBandPoisson.GinibreDenseGramOrbital
public import NHBandPoisson.CrossoverSourcePositiveDefectChartQuartic
public import NHBandPoisson.CrossoverPositiveFrameContiguity

/-! Small closed tangent increments give a congruence-invariant Gram
chart in the finite Schur formula. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)

theorem ginibreFrameGramPairInside_one_of_norm_le {r : ℝ} (A : M[k]) (hA : A.IsHermitian)
    (h : ‖A-1‖≤min (1-Real.exp (-r)) (Real.exp r-1)) :
    ginibreFrameGramPairInside r 1 A := by
  let B := A-1
  have hB : IsSelfAdjoint B := (hA.sub Matrix.isHermitian_one).isSelfAdjoint
  have hLower := Matrix.le_iff.mp hB.neg_algebraMap_norm_le_self
  have hUpper := Matrix.le_iff.mp hB.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one,sub_neg_eq_add] at hLower
  rw [Algebra.algebraMap_eq_smul_one] at hUpper
  have hL : 0≤1-Real.exp (-r)-‖B‖ := sub_nonneg.mpr (h.trans (min_le_left _ _))
  have hR : 0≤Real.exp r-1-‖B‖ := sub_nonneg.mpr (h.trans (min_le_right _ _))
  have hSmul (s : ℝ) : (s:ℂ) • (1:M[k])=s • (1:M[k]) := by
    ext i j
    simp [Complex.real_smul]
  constructor
  · rw [hSmul]
    have hp := hLower.add (Matrix.PosSemidef.one.smul hL : ((1-Real.exp (-r)-‖B‖) • (1:M[k])).PosSemidef)
    convert hp using 1
    unfold B
    module
  · rw [hSmul]
    have hp := hUpper.add (Matrix.PosSemidef.one.smul hR : ((Real.exp r-1-‖B‖) • (1:M[k])).PosSemidef)
    convert hp using 1
    unfold B
    module

theorem exists_ginibreFrameClippingBox_subset_tangentGramIncrementChart {k : ℕ} {r : ℝ} (hr : 0<r) :
    ∃ ε>0,∀ l : ℕ,ginibreFrameClippingBox (k:=k) (n:=l) ε⊆ginibreTangentGramIncrementChart k l r := by
  let G (x : X[k]) := ginibreFrameTriangular x*(ginibreFrameTriangular x)ᴴ
  let d := min (1-Real.exp (-r)) (Real.exp r-1)
  have hd : 0<d := lt_min
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr)))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hr))
  have hG : Continuous G := continuous_ginibreFrameTriangular_allRanks.matrix_mul
    continuous_ginibreFrameTriangular_allRanks.matrix_conjTranspose
  have hG₀ : G 0=1 := by simp [G]
  obtain ⟨e,he,hNear⟩ := Metric.eventually_nhds_iff_ball.mp
    (hG.continuousAt.tendsto.eventually (show Metric.ball (1:M[k]) d ∈ 𝓝 (G 0) by
      rw [hG₀]
      exact Metric.ball_mem_nhds _ hd))
  refine ⟨e/2,half_pos he,?_⟩
  intro m x hx
  change ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))∈
    ginibreGramIncrementChart k m r
  rw [ginibreFrameNormalizedGram_mem_incrementChart_iff]
  intro hOut
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hOut
  let y := (ginibreFrameSuccessiveClosure m (k+1) (ginibreFrameTangentFreeCoordinates x)).1
  let H := ginibreFrameUnitPath m (1:M[k]ˣ) y
  let e₀ := finRotate (m+1)
  let v := ginibreFrameClosedTangentField x i
  have hv : ‖v‖≤e/2 := norm_le_of_ginibreHermitianTangentComponents_le v (half_pos he).le (hx i)
  have hv' : v∈Metric.ball 0 e := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hv.trans_lt (half_lt_self he)
  have hB : ginibreFrameGramPairInside r 1 (G v) :=
    ginibreFrameGramPairInside_one_of_norm_le (G v) (isHermitian_mul_conjTranspose_self _)
      (by have h := hNear v hv'; rw [dist_eq_norm] at h; exact h.le)
  have hGv : frameMassGram (frameMassIncrement e₀ H i)=G v := by
    unfold frameMassGram G
    rw [show (frameMassIncrement e₀ H i).val=ginibreFrameTriangular v from
      ginibreFrameCloseCoordinates_increment y i]
  have hG₁ : (H i).val*frameMassGram (frameMassIncrement e₀ H i)*(H i).valᴴ =
      frameMassGram (H (e₀ i)) := by
    have hMul : H i*frameMassIncrement e₀ H i=H (e₀ i) := by simp [frameMassIncrement,mul_assoc]
    rw [← hMul]
    simp [frameMassGram,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← hGv] at hB
  have hb := ginibreFrameGramPairInside_congruence hB (H i).val
  rw [Matrix.mul_one,hG₁] at hb
  apply hi
  change ginibreFrameGramPairInside r (anchoredConeField (ginibreFrameClosedAnchoredReadout x) i)
    (anchoredConeField (ginibreFrameClosedAnchoredReadout x) (e₀ i))
  unfold ginibreFrameClosedAnchoredReadout
  rw [anchoredConeField_ginibreFrameHaarPath]
  exact hb

theorem tendsto_ginibreFrameTrueTangentMeasure_offGramChart {δ H r : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hH : 0<H) (hr : 0<r)
    (k : ℕ) (q : ℕ→ℝ) (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : ∀ᶠ n in atTop,((l n+1:ℕ):ℝ)/W n≤H) :
    Tendsto (fun n ↦ ginibreFrameTrueTangentMeasure k (l n) (W n) (q n)
      (ginibreTangentGramIncrementChart k (l n) r)ᶜ) atTop (𝓝 0) := by
  obtain ⟨ε,hε,hIn⟩ := exists_ginibreFrameClippingBox_subset_tangentGramIncrementChart (k:=k) hr
  have hTail := tendsto_lintegral_crossoverPositiveExactLikelihood_offBox k q hδ hδ₁ hH hε hq hBulk l W hl hWide hRatio
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTail (fun _ ↦ zero_le) ?_
  intro n
  refine (measure_mono (compl_subset_compl.mpr (hIn (l n)))).trans_eq ?_
  rw [ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity,withDensity_apply _
    (measurableSet_ginibreFrameClippingBox ε).compl]

end NHBandPoisson
