module

public import NHBandPoisson.CrossoverBulkPositiveEndpointReference
public import NHBandPoisson.CrossoverSourcePositiveActualShift
public import NHBandPoisson.CrossoverClippedInsertionMean

/-! The positive Schur insertion on the exact clipped hierarchical
reference differs from its continuum path weight by a vanishing mean. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Matrix
open scoped Topology ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "X[" k "," l "]" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

set_option maxHeartbeats 9000000 in
theorem exists_tendsto_integral_crossoverBulkPositiveClippedSource_sub_zero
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
    let Y (n : ℕ) (z : X[k,l n]) := crossoverClosedTangentStatePath (k+1) (l n) (x n z)
    ∃ ε₀>0,∀ ε>0,ε≤ε₀ → ∀ (A : M[k]),A.trace=0 →
      let ρ n := (κ n).withDensity (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n))
      let H (n : ℕ) (z : X[k,l n]) := |Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) A (x n z))-
        Real.exp (-crossoverSourcePositiveContinuumCost A (Y n z))|
      (∀ᶠ n in atTop,Integrable (H n) (ρ n)) ∧
      Tendsto (fun n ↦ ∫ z,H n z ∂ρ n) atTop (𝓝 0) := by
  intro q κ x Y
  have hq (n : ℕ) : 0≤q n := sq_nonneg _
  have hWr n : 0<(W n:ℝ) := by exact_mod_cast hW n
  have hFin n : ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n:ℝ) univ<⊤ :=
    ginibreFrameQuadraticTangentMeasure_mass_lt_top k (l n) hδ hδ₁ (hq n) (hBulk n) (hWr n)
  have ha : ∀ᶠ n in atTop,‖a n‖≤1 := .of_forall fun n ↦
    le_of_sq_le_sq (by linarith only [hBulk n,hδ]) zero_le_one
  obtain ⟨ε₀,hε₀,hError⟩ := exists_integrableOn_and_tendsto_crossoverSourcePositive_shiftedSource_sub_zero_all_sources
    q hq₀ hδ hδ₁ hq hBulk hQ l hl (fun n ↦ (W n:ℝ)) hWr hWide hτ hRatio k hFin a ha
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε hCut A hA ρ H
  let Q n := crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n:ℝ) (hFin n)
  let η n := (Q n).normalize
  let T n := ginibreFrameTrueTangentMeasure k (l n) (W n) (q n)
  let C (n : ℕ) : Set U[k,l n] := ginibreFrameClippingBox ε
  let G n (u : U[k,l n]) := Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) u)
  let F n (u : U[k,l n]) := |Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) A u)-
    Real.exp (-crossoverSourcePositiveContinuumCost A (crossoverClosedTangentStatePath (k+1) (l n) u))|
  have hF n : Measurable (F n) :=
    continuous_abs.measurable.comp ((measurable_crossoverSourcePositiveShiftedExponent _ _ _ hA).exp.sub
      (((continuous_crossoverSourcePositiveContinuumCost A).measurable.comp
        (measurable_crossoverClosedTangentStatePath _ _)).neg.exp))
  have hG n : Measurable (G n) := ((measurable_ginibreFrameExactClosedRemainder _).const_mul _).exp
  let T₀ : ℝ := 3*τ/(2*(1-q₀))
  have hq₀₁ : q₀<1 := by
    have := le_of_tendsto hQ (.of_forall hBulk)
    linarith only [this,hδ]
  have hT₀ : 0<T₀ := div_pos (by positivity) (mul_pos (by norm_num) (sub_pos.mpr hq₀₁))
  have hMap (n : ℕ) : ((T n).restrict (C n)).map (ginibreFrameQuadraticReadoutEquiv (k+1) (l n))=ρ n :=
    map_crossoverBulkPositiveClippedReferenceDensity hδ hδ₁ (hq n) (hBulk n) (W n) (hW n) ε (hK n)
  have hMeas (n : ℕ) : Measurable (H n) := (hF n).comp (x n).measurable
  have hC (n : ℕ) : MeasurableSet (C n) := measurableSet_ginibreFrameClippingBox ε
  have hT (n : ℕ) : T n=(ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n)).withDensity
      (fun u ↦ ENNReal.ofReal (G n u)) :=
    ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity k (l n) (W n) (q n)
  have hQm (n : ℕ) : ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n)=
      ((Q n).mass:ℝ≥0∞) • (η n:Measure U[k,l n]) :=
    congrArg (fun A : FiniteMeasure U[k,l n] ↦ (A:Measure U[k,l n])) (Q n).self_eq_mass_smul_normalize
  have hReal (n : ℕ) (u : U[k,l n]) : (ENNReal.ofReal (G n u)).toReal=G n u :=
    ENNReal.toReal_ofReal (Real.exp_nonneg _)
  refine ⟨?_,?_⟩
  · filter_upwards [(hError ε hε hCut A hA).1] with n hn
    let e := ginibreFrameQuadraticReadoutEquiv (k+1) (l n)
    rw [← hMap n,integrable_map_measure (hMeas n).aestronglyMeasurable e.measurable.aemeasurable]
    have hEq : (fun z ↦ H n (e z))=F n := funext fun u ↦ by
      change F n (e.symm (e u))=F n u
      rw [e.symm_apply_apply]
    change Integrable (fun u ↦ H n (e u)) ((T n).restrict (C n))
    rw [hEq,hT n,hQm n,withDensity_smul_measure,Measure.restrict_smul]
    apply Integrable.smul_measure _ ENNReal.coe_ne_top
    rw [restrict_withDensity (hC n)]
    apply (integrable_withDensity_iff_integrable_smul' (hG n).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr
    have hI : Integrable (fun u ↦ G n u*F n u) ((η n:Measure U[k,l n]).restrict (C n)) := hn.2
    simpa only [hReal,smul_eq_mul] using hI
  have hMass₀ := tendsto_crossoverQuadraticFramePathMeasure_mass_one q hδ hq hBulk hQ l hl
    (fun n ↦ (W n:ℝ)) hWr hτ hRatio hT₀ rfl k hFin
  have hMass : Tendsto (fun n ↦ ((Q n).mass:ℝ)) atTop (𝓝 1) := by
    simpa only [Q,Function.comp_def,crossoverQuadraticFramePathMeasure_mass,NNReal.coe_one] using
      (NNReal.continuous_coe.continuousAt.tendsto.comp hMass₀)
  have hLim := hMass.mul (hError ε hε hCut A hA).2
  rw [mul_zero] at hLim
  refine hLim.congr fun n ↦ ?_
  let e := ginibreFrameQuadraticReadoutEquiv (k+1) (l n)
  have hMapInt : (∫ z,H n z ∂ρ n)=∫ u in C n,F n u ∂T n := by
    rw [← hMap n,integral_map e.measurable.aemeasurable (hMeas n).aestronglyMeasurable]
    apply integral_congr_ae
    exact .of_forall fun u ↦ by
      change F n (e.symm (e u))=F n u
      rw [e.symm_apply_apply]
  rw [hMapInt,hT n,hQm n,withDensity_smul_measure,Measure.restrict_smul,integral_smul_measure,ENNReal.coe_toReal]
  rw [restrict_withDensity (hC n),integral_withDensity_eq_integral_toReal_smul (hG n).ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [hReal,smul_eq_mul]
  rfl

set_option maxHeartbeats 3800000 in
theorem exists_tendsto_integral_crossoverBulkPositive_clipped_insert_sub_zero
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
    let Y (n : ℕ) (z : X[k,l n]) := crossoverClosedTangentStatePath (k+1) (l n) (x n z)
    ∃ ε₀>0,∀ ε>0,ε≤ε₀ → ∀ (A : M[k]),A.trace=0 →
      let ρ n := (κ n).withDensity (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n))
      let F (n : ℕ) (z : X[k,l n]) :=
        crossoverComplexClip 1 zero_lt_one (Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) A (x n z)):ℂ)
      Tendsto (fun n ↦ ∫ z,‖F n z-crossoverSourcePositiveContinuumWeight A (Y n z)‖ ∂ρ n) atTop (𝓝 0) := by
  intro q κ x Y
  obtain ⟨ε₀,hε₀,hRaw⟩ := exists_tendsto_integral_crossoverBulkPositiveClippedSource_sub_zero k a hq₀
    hδ hδ₁ hBulk hQ l W hl hW hWide hτ hRatio hK
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε hCut A hA ρ F
  let U n (z : X[k,l n]) : ℂ := (Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) A (x n z)):ℂ)
  let V n (z : X[k,l n]) := crossoverSourcePositiveContinuumWeight A (Y n z)
  have hU n : Measurable (U n) := Complex.continuous_ofReal.measurable.comp
    (((measurable_crossoverSourcePositiveShiftedExponent _ _ _ hA).exp).comp (x n).measurable)
  have hV n : Measurable (V n) := (crossoverSourcePositiveContinuumWeight A).continuous.measurable.comp
    ((measurable_crossoverClosedTangentStatePath _ _).comp (x n).measurable)
  have hV₁ n z : ‖V n z‖≤1 := by
    change ‖(Real.exp (-crossoverSourcePositiveContinuumCost A (Y n z)):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (crossoverSourcePositiveContinuumCost_nonneg _ _)
  have hNorm n z : ‖U n z-V n z‖=
      |Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) A (x n z))-
        Real.exp (-crossoverSourcePositiveContinuumCost A (Y n z))| := by
    change ‖(Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) A (x n z)):ℂ)-
      (Real.exp (-crossoverSourcePositiveContinuumCost A (Y n z)):ℂ)‖=_
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨hI,hLim⟩ := hRaw ε hε hCut A hA
  exact tendsto_integral_norm_crossoverComplexClip_sub_of_mean ρ U V hU hV zero_lt_one hV₁
    (hI.mono fun n hn ↦ by simpa only [hNorm] using hn)
    (hLim.congr fun n ↦ integral_congr_ae (.of_forall fun z ↦ (hNorm n z).symm))

end NHBandPoisson
