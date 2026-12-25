module

public import NHBandPoisson.ExpandedQUEPointwise
public import NHBandPoisson.GinibreMicroscopicUnfoldedUnits

/-! Corollary 1.7, equation (1.4), with one constant for all energies, sides,
and deterministic Hermitian contractions. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

def expandedQUEErrorLp {W L : ℕ} (p : ℝ≥0∞) (A : BandMatrix W L)
    (Q : Measure (BandMatrix W L)) : ℝ≥0∞ :=
  eLpNorm ginibreEigenlineBlockMassDeviation p Q +
    eLpNorm (fun P ↦ ginibreEigenlineHermitianForm A P - A.trace.re / ((W*L:ℕ):ℝ)) p Q

set_option maxHeartbeats 2400000 in
theorem expandedQUE_moment_uniform {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    ∃ (W₀ : ℕ) (η C : ℝ), 0 < η ∧ 0 < C ∧
      ∀ {W L : ℕ}, 4 ≤ L → W₀ ≤ W → (L:ℝ)/W ≤ η →
      ∀ (A : BandMatrix W L), A.IsHermitian → ‖A‖ ≤ 1 →
      ∀ left : Bool, ∀ z ∈ bulk δ,
        IsProbabilityMeasure (expandedQUEKernel W L left z) ∧
        expandedQUEErrorLp p A (expandedQUEKernel W L left z) ≤
          ENNReal.ofReal (C * ginibreCorrelationErrorScale W L) := by
  have h₀ : 0 < δ/2 := by linarith
  have h₁ : δ/2 < δ := by linarith
  obtain ⟨W₁,η₁,C₁,hη₁,hC₁,H₁⟩ := exists_ginibreRightPalmQUE_eLpNorm h₀
    (h₁.trans hδ').le hp'
  obtain ⟨η₂,W₂,hη₂,H₂⟩ := exists_ringGinibreOnePoint_bounds h₀ (h₁.trans hδ').le
  let C := max 1 (C₁+C₁).toReal
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨max (max W₁ W₂) 2,min η₁ η₂,C,lt_min hη₁ hη₂,hC,?_⟩
  intro W L hL hW hη A hA hOp left z hz
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ W by omega)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ L by omega)
  let s := ginibreCorrelationErrorScale (1+n) (l+1)
  have hs : 0 ≤ s := by unfold s ginibreCorrelationErrorScale ginibreUnfoldingScale; positivity
  have hScale : s = Real.sqrt ((l+1:ℝ)/(1+n:ℕ)) := by
    rw [show s = ginibreCorrelationErrorScale (1+n) (l+1) from rfl,
      ginibreCorrelationErrorScale_eq_sqrt_ratio (by omega), Nat.cast_succ]
  have hη₁' : (l+1:ℝ)/(1+n:ℕ) ≤ η₁ := by
    simpa only [Nat.cast_succ] using hη.trans (min_le_left _ _)
  have hd (a : ℂ) (ha : a ∈ bulk (δ/2)) : 0 < crossoverRankOneSpectralDensity l n a := by
    have hD := H₂ (by omega : 3≤l+1) (by omega : W₂≤1+n)
      (by omega) (hη.trans (min_le_right _ _)) a ha
    rw [crossoverRankOneSpectralDensity_eq_ringGinibreOnePoint]
    exact mul_pos (by positivity) ((show 0 < Real.pi⁻¹/2 by positivity).trans_le hD.1)
  let f := ginibreEigenlineBlockMassDeviation (W:=1+n) (L:=l+1)
  let g (P : BandMatrix (1+n) (l+1)) := ginibreEigenlineHermitianForm A P - A.trace.re / (((1+n)*(l+1):ℕ):ℝ)
  let b := C₁ * ENNReal.ofReal s
  have hb : b ≠ ⊤ := ENNReal.mul_ne_top hC₁ ENNReal.ofReal_ne_top
  have hPalm (a : ℂ) (ha : a ∈ bulk (δ/2)) :
      let d := crossoverRankOneRingLayout l n
      let q := schurFlagRingPivots d (by omega : 1≤1+n)
      let Q := ginibreRankOneFullHaarPalm d q a
      IsProbabilityMeasure Q ∧
        eLpNorm (fun x ↦ f x.2) p Q + eLpNorm (fun x ↦ g x.2) p Q ≤ b := by
    intro d q Q
    unfold b g
    rw [hScale,Nat.cast_mul,Nat.cast_succ]
    exact H₁ (by omega) (by omega) hη₁' a ha A hA hOp
  have hRight {a : ℂ} (ha : a ∈ bulk δ) :
      expandedQUEErrorLp p A (expandedQUEKernel (1+n) (l+1) false a) ≤
        ENNReal.ofReal (C * s) := by
    have hp₀ : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    have hf := expandedQUE_right_transfer (by omega : 2 ≤ 1+n) hL h₁ hd f
      measurable_ginibreEigenlineBlockMassDeviation hp₀ hp' hb
      (fun w hw ↦ ⟨(hPalm w hw).1, (le_self_add).trans (hPalm w hw).2⟩) ha
    have hg := expandedQUE_right_transfer (by omega : 2 ≤ 1+n) hL h₁ hd g
      ((continuous_ginibreEigenlineHermitianForm A).measurable.sub_const _) hp₀ hp' hb
      (fun w hw ↦ ⟨(hPalm w hw).1, (le_add_self).trans (hPalm w hw).2⟩) ha
    refine (add_le_add hf hg).trans ?_
    unfold b
    rw [← add_mul, ENNReal.ofReal_mul hC.le]
    exact mul_le_mul_left (show C₁+C₁ ≤ ENNReal.ofReal C from
      (ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hC₁,hC₁⟩)).symm.trans_le
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))) _
  have hK := (expandedQUEKernel_law (by omega : 2 ≤ 1+n) hL left).1
  refine ⟨inferInstance,?_⟩
  cases left
  · exact hRight hz
  · rw [expandedQUEKernel_left (by omega) (by omega)]
    apply hRight
    change ‖Complex.conjCLE z‖^2 ≤ 1-δ
    simpa only [Complex.conjCLE_apply,Complex.norm_conj] using (show ‖z‖^2 ≤ 1-δ from hz)

end NHBandPoisson
