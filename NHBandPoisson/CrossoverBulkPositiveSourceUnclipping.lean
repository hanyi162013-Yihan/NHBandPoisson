module

public import NHBandPoisson.CrossoverBulkPositiveSourceReplacement
public import NHBandPoisson.CrossoverBulkPositiveSourceMoments
public import NHBandPoisson.CrossoverSourceUnclippingMoments

/-! The exact translated positive Schur weight can be unclipped
in square mean on its finite positive reference. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology ENNReal ComplexOrder

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X[" k "," l "]" => Fin l→HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 6800000 in
theorem exists_crossoverBulkPositiveSource_square_unclipping
    (k : ℕ) (a : ℕ→ℂ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀)
    (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : ∀ n,‖a n‖^2≤1-δ)
    (hQ : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (‖a n‖^2) (W n:ℝ)).PosDef) :
    let q n := ‖a n‖^2
    let κ n := ginibreFrameHierarchicalLaw (l n) (q n) (W n) (hK n) (k+1)
    let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    let U (A : M[k]) (n : ℕ) (z : X[k,l n]) : ℂ :=
      (Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) A (x n z)):ℂ)
    ∃ ε₀>0,∃ P : ℝ≥0∞,P≠⊤ ∧ ∀ ε>0,ε≤ε₀ →
      let ρ n := (κ n).withDensity (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n))
      (∀ᶠ n in atTop,∀ (A : M[k]),A.trace=0 → (∫⁻ z,ENNReal.ofReal (‖U A n z‖^2) ∂ρ n)≤P) ∧
      ∀ (A : M[k]),A.trace=0 →
        let e n (z : X[k,l n]) := ‖U A n z-crossoverComplexClip 1 zero_lt_one (U A n z)‖
        (∀ᶠ n in atTop,Integrable (fun z ↦ (e n z)^2) (ρ n)) ∧
        Tendsto (fun n ↦ ∫ z,(e n z)^2 ∂ρ n) atTop (𝓝 0) := by
  intro q κ x U
  obtain ⟨ε₁,hε₁,hRaw⟩ := exists_tendsto_integral_crossoverBulkPositiveClippedSource_sub_zero k a
    hq₀ hδ hδ₁ hBulk hQ l W hl hW hWide hτ hRatio hK
  obtain ⟨ε₂,hε₂,P,hP,hTwo⟩ := exists_lintegral_crossoverBulkClippedPositiveSource_pow_le
    (H:=τ+1) hδ hδ₁ k 2
  obtain ⟨ε₄,hε₄,Q,hQ₄,hFour⟩ := exists_lintegral_crossoverBulkClippedPositiveSource_pow_le
    (H:=τ+1) hδ hδ₁ k 4
  refine ⟨min ε₁ (min ε₂ ε₄),lt_min hε₁ (lt_min hε₂ hε₄),P,hP,?_⟩
  intro ε hε hCut ρ
  have hL : ∀ᶠ n in atTop,3≤l n+1 :=
    (hl.eventually_ge_atTop 2).mono fun _ h ↦ by omega
  have hR := hRatio.eventually_le_const (lt_add_one τ)
  have hExpNorm A n z : ‖U A n z‖=Real.exp
      (crossoverSourcePositiveShiftedExponent (W n) (a n) A (x n z)) :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (Real.exp_nonneg _))
  refine ⟨?_,?_⟩
  · filter_upwards [hL,hR] with n hn hRn A hA
    simp_rw [hExpNorm]
    exact hTwo hn (hW n) hRn (hBulk n) hε
      (hCut.trans ((min_le_right _ _).trans (min_le_left _ _))) A hA (hK n)
  intro A hA e
  let Y n (z : X[k,l n]) := crossoverClosedTangentStatePath (k+1) (l n) (x n z)
  let V n (z : X[k,l n]) := crossoverSourcePositiveContinuumWeight A (Y n z)
  have hU n : Measurable (U A n) := Complex.continuous_ofReal.measurable.comp
    (((measurable_crossoverSourcePositiveShiftedExponent _ _ _ hA).exp).comp (x n).measurable)
  have hV n z : ‖V n z‖≤1 := by
    change ‖(Real.exp (-crossoverSourcePositiveContinuumCost A (Y n z)):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (crossoverSourcePositiveContinuumCost_nonneg _ _)
  have hNorm n z : ‖U A n z-V n z‖=
      |Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) A (x n z))-
        Real.exp (-crossoverSourcePositiveContinuumCost A (Y n z))| := by
    change ‖(Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) A (x n z)):ℂ)-
      (Real.exp (-crossoverSourcePositiveContinuumCost A (Y n z)):ℂ)‖=_
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨hI,hLim⟩ := hRaw ε hε (hCut.trans (min_le_left _ _)) A hA
  have hM₄ : ∀ᶠ n in atTop,(∫⁻ z,ENNReal.ofReal (‖U A n z‖^4) ∂ρ n)≤Q := by
    filter_upwards [hL,hR] with n hn hRn
    simp_rw [hExpNorm]
    exact hFour hn (hW n) hRn (hBulk n) hε
      (hCut.trans ((min_le_right _ _).trans (min_le_right _ _))) A hA (hK n)
  obtain ⟨hSq,hSqLim⟩ := eventually_integrable_sq_and_tendsto_integral_sq_crossoverSource_clip_error
    ρ (U A) V hU zero_lt_one hV
    (hI.mono fun n hn ↦ by simpa only [hNorm] using hn)
    (hLim.congr fun n ↦ integral_congr_ae (.of_forall fun z ↦ (hNorm n z).symm)) hQ₄ hM₄
  exact ⟨hSq,hSqLim⟩

end NHBandPoisson
