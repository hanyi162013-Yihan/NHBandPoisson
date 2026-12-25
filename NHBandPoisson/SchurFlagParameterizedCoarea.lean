module

public import NHBandPoisson.SchurFlagLocalCoarea
public import NHBandPoisson.ParameterizedRegularFiberArea

/-! Joint coarea in an affine flag chart and the free matrix entries. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Elementwise ENNReal

namespace NHBandPoisson

variable {k m : ℕ}
local notation "E" => SchurFlagChartCoordinates k m
local notation "R" => Fin k ⊕ Fin m

variable {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℂ P] [FiniteDimensional ℂ P]

set_option maxHeartbeats 1500000 in
theorem analyticAt_schurFlagParameterPivot (q : R → Fin k ↪ R)
    (U : Matrix R R ℂ) (X : P →ₗ[ℂ] Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (z : E × P)
    (hx : ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame z.1) r).det ≠ 0) :
    AnalyticAt ℂ (fun w : E × P ↦ schurFlagAnchoredPivot q U (X w.2) A w.1) z := by
  have hfst : AnalyticAt ℂ (fun w : E × P ↦ w.1) z :=
    (ContinuousLinearMap.fst ℂ E P).analyticAt z
  have hX (i j : R) : AnalyticAt ℂ (fun w : E × P ↦ X w.2 i j) z := by
    let L : P →L[ℂ] ℂ := ((Matrix.entryLinearMap ℂ ℂ i j).comp X).toContinuousLinearMap
    let M : E × P →L[ℂ] ℂ := L.comp (ContinuousLinearMap.snd ℂ E P)
    exact M.analyticAt z
  exact analyticAt_schurFlagAnchoredPivot_family (k := k) (m := m) (P := E × P)
    q U (fun w ↦ X w.2) A Prod.fst z hfst hX hx

variable [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]

/-- Chart coarea where the weight of the partial Jacobian is nonzero. -/
theorem schurFlagWeightedParameterizedCoarea_of_ne_zero
    (μ : Measure (E × P)) [IsAddHaarMeasure μ]
    (q : R → Fin k ↪ R) (U : Matrix R R ℂ) (X : P →ₗ[ℂ] Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsUpperTriangular) (hU : ‖U.det‖ = 1)
    {s : Set (E × P)} (hs : MeasurableSet s)
    (hM : ∀ z ∈ s, ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame z.1) r).det ≠ 0)
    (hJ : ∀ z ∈ s, schurFlagLocalJacobianWeight q U (X z.2) A z.1 ≠ 0)
    (g : E × P → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun w : E × P ↦
      ∑' x : {x : E | (x,w.2) ∈ s ∧ schurFlagAnchoredPivot q U (X w.2) A x = w.1}, g (x,w.2)) ∧
    (∫⁻ w : E × P,
      (∑' x : {x : E | (x,w.2) ∈ s ∧ schurFlagAnchoredPivot q U (X w.2) A x = w.1}, g (x,w.2)) ∂μ) =
      ∫⁻ z in s, ENNReal.ofReal (schurFlagLocalJacobianWeight q U (X z.2) A z.1) * g z ∂μ := by
  let f (w : E × P) := schurFlagAnchoredPivot q U (X w.2) A w.1
  have hD (z : E × P) (hz : z ∈ s) : HasStrictFDerivAt f (fderiv ℝ f z) z := by
    have h := (analyticAt_schurFlagParameterPivot q U X A z (hM z hz)).hasStrictFDerivAt.restrictScalars ℝ
    exact h.hasFDerivAt.fderiv ▸ h
  have hPartial (z : E × P) (hz : z ∈ s) :
      (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E P) =
        fderiv ℝ (schurFlagAnchoredPivot q U (X z.2) A) z.1 := by
    have hd := (hD z hz).hasFDerivAt
    have hdl : HasFDerivAt f (fderiv ℝ f z) (z.1,z.2) := hd
    have h := (hdl.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv.symm
    exact h
  have hDet (z : E × P) (hz : z ∈ s) :
      |((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E P)).det| =
        schurFlagLocalJacobianWeight q U (X z.2) A z.1 := by
    rw [hPartial z hz]
    exact abs_det_fderiv_schurFlagAnchoredPivot_at q U (X z.2) A hA z.1 hU (hM z hz)
  have hNZ (z : E × P) (hz : z ∈ s) :
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E P)).det ≠ 0 := by
    apply abs_ne_zero.mp
    rw [hDet z hz]
    exact hJ z hz
  obtain ⟨hm,he⟩ := parameterized_regular_fiber_area μ hs hD hNZ g hg
  refine ⟨hm, he.trans ?_⟩
  apply setLIntegral_congr_fun hs
  intro z hz
  simp only [hDet z hz]

/-- Chart coarea with the free supported entries as integration variables.
The summed fibre weight is jointly measurable in the matrix entries. -/
theorem schurFlagWeightedParameterizedCoarea
    (μ : Measure (E × P)) [IsAddHaarMeasure μ]
    (q : R → Fin k ↪ R) (U : Matrix R R ℂ) (X : P →ₗ[ℂ] Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsUpperTriangular) (hU : ‖U.det‖ = 1)
    {s : Set (E × P)} (hs : MeasurableSet s)
    (hM : ∀ z ∈ s, ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame z.1) r).det ≠ 0)
    (hS : ∀ z ∈ s, (schurFlagPivotCompletedMatrix q U (X z.2) A z.1).charpoly.Separable)
    (g : E × P → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun w : E × P ↦
      ∑' x : {x : E | (x,w.2) ∈ s ∧ schurFlagAnchoredPivot q U (X w.2) A x = w.1}, g (x,w.2)) ∧
    (∫⁻ w : E × P,
      (∑' x : {x : E | (x,w.2) ∈ s ∧ schurFlagAnchoredPivot q U (X w.2) A x = w.1}, g (x,w.2)) ∂μ) =
      ∫⁻ z in s, ENNReal.ofReal (schurFlagLocalJacobianWeight q U (X z.2) A z.1) * g z ∂μ :=
  schurFlagWeightedParameterizedCoarea_of_ne_zero μ q U X A hA hU hs hM
    (fun z hz ↦ schurFlagLocalJacobianWeight_ne_zero q U (X z.2) A hA z.1 hU
      (hM z hz) (hS z hz)) g hg

end NHBandPoisson
