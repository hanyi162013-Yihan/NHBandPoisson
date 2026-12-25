module

public import NHBandPoisson.SchurFlagPivotTransport
public import NHBandPoisson.ImplicitPivotArea

/-! A square system in the Schur chart and the selected matrix entries,
with its explicit analytic solution. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped BigOperators Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m

/-- The ambient matrix residual of the Schur chart with varying pivot entries. -/
def schurFlagAnchoredResidual (q : R → Fin k ↪ R) (U L X : Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (xp : E × E) : E :=
  let V := U * schurFlagLocalFrame xp.1
  let T := A + schurFlagUpperDirection k m xp.1
  let Y := X + schurFlagInsertPivots q ((schurFlagPivotCoordinates k m).symm xp.2)
  schurFlagChartReadout k m (L * (Y * V - V * T))

/-- The unique pivot increment solving the Schur constraint inside the chart. -/
def schurFlagAnchoredPivot (q : R → Fin k ↪ R) (U X : Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (x : E) : E :=
  schurFlagPivotCoordinates k m
    (schurFlagSolvePivots q (U * schurFlagLocalFrame x)
      (A + schurFlagUpperDirection k m x) X)

private theorem analyticAt_matrix_mul_entry {J I K P : Type*}
    [Fintype I] [NormedAddCommGroup P] [NormedSpace ℂ P]
    {M : P → Matrix J I ℂ} {N : P → Matrix I K ℂ} {x : P}
    (hM : ∀ i j, AnalyticAt ℂ (fun y ↦ M y i j) x)
    (hN : ∀ i j, AnalyticAt ℂ (fun y ↦ N y i j) x) (i : J) (j : K) :
    AnalyticAt ℂ (fun y ↦ (M y * N y) i j) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ (fun l _ ↦ (hM i l).mul (hN l j))

private theorem analyticAt_schurFlagLocalFrame_entry (x : E) (i : R) (j : Fin k) :
    AnalyticAt ℂ (fun y : E ↦ schurFlagLocalFrame y i j) x := by
  cases i with
  | inl i =>
    exact analyticAt_const.add
      (((Matrix.entryLinearMap ℂ ℂ i j).comp
        (schurFlagLowerDirection k m)).toContinuousLinearMap.analyticAt x)
  | inr i =>
    exact ((Matrix.entryLinearMap ℂ ℂ i j).comp
      (schurFlagComplementDirection k m)).toContinuousLinearMap.analyticAt x

private theorem analyticAt_schurFlagUpper_entry
    (A : Matrix (Fin k) (Fin k) ℂ) (x : E) (i j : Fin k) :
    AnalyticAt ℂ (fun y : E ↦ (A + schurFlagUpperDirection k m y) i j) x :=
  analyticAt_const.add (((Matrix.entryLinearMap ℂ ℂ i j).comp
    (schurFlagUpperDirection k m)).toContinuousLinearMap.analyticAt x)

theorem analyticAt_schurFlagAnchoredPivot_family {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    (q : R → Fin k ↪ R) (U : Matrix R R ℂ) (X : P → Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (x : P → E) (y : P)
    (ha : AnalyticAt ℂ x y)
    (hX : ∀ i j, AnalyticAt ℂ (fun z ↦ X z i j) y)
    (hx : ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame (x y)) r).det ≠ 0) :
    AnalyticAt ℂ (fun z ↦ schurFlagAnchoredPivot q U (X z) A (x z)) y := by
  have hV := analyticAt_matrix_mul_entry (M := fun _ : P ↦ U)
    (fun _ _ ↦ analyticAt_const)
    (fun i j ↦ (analyticAt_schurFlagLocalFrame_entry (x y) i j).comp ha)
  have h := analyticAt_schurFlagSolvePivots_family q (fun z ↦ U * schurFlagLocalFrame (x z))
    (fun z ↦ A + schurFlagUpperDirection k m (x z)) X hV
    (fun i j ↦ (analyticAt_schurFlagUpper_entry A (x y) i j).comp ha) hX hx
  exact ((schurFlagPivotCoordinates k m).toLinearMap.toContinuousLinearMap.analyticAt _).comp h

theorem analyticAt_schurFlagAnchoredPivot (q : R → Fin k ↪ R)
    (U X : Matrix R R ℂ) (A : Matrix (Fin k) (Fin k) ℂ) (x : E)
    (hx : ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame x) r).det ≠ 0) :
    AnalyticAt ℂ (schurFlagAnchoredPivot q U X A) x :=
  analyticAt_schurFlagAnchoredPivot_family q U (fun _ ↦ X) A id x
    ((ContinuousLinearMap.id ℂ E).analyticAt x) (fun _ _ ↦ analyticAt_const) hx

theorem analyticAt_schurFlagAnchoredResidual (q : R → Fin k ↪ R)
    (U L X : Matrix R R ℂ) (A : Matrix (Fin k) (Fin k) ℂ) (x : E × E) :
    AnalyticAt ℂ (schurFlagAnchoredResidual q U L X A) x := by
  have hfst := (ContinuousLinearMap.fst ℂ E E).analyticAt x
  have hsnd := (ContinuousLinearMap.snd ℂ E E).analyticAt x
  have hV (i : R) (j : Fin k) : AnalyticAt ℂ
      (fun y : E × E ↦ (U * schurFlagLocalFrame y.1) i j) x :=
    (analyticAt_matrix_mul_entry (M := fun _ : E ↦ U) (fun _ _ ↦ analyticAt_const)
      (analyticAt_schurFlagLocalFrame_entry x.1) i j).comp hfst
  have hT (i j : Fin k) : AnalyticAt ℂ
      (fun y : E × E ↦ (A + schurFlagUpperDirection k m y.1) i j) x :=
    (analyticAt_schurFlagUpper_entry A x.1 i j).comp hfst
  have hY (i j : R) : AnalyticAt ℂ (fun y : E × E ↦
      (X + schurFlagInsertPivots q ((schurFlagPivotCoordinates k m).symm y.2)) i j) x := by
    apply analyticAt_const.add
    by_cases hij : j ∈ Set.range (q i)
    · have hh := ((ContinuousLinearMap.proj hij.choose).comp
        ((ContinuousLinearMap.proj i).comp
          (schurFlagPivotCoordinates k m).symm.toLinearMap.toContinuousLinearMap)).analyticAt x.2
      have he : AnalyticAt ℂ (fun y : E × E ↦
          (schurFlagPivotCoordinates k m).symm y.2 i hij.choose) x := hh.comp hsnd
      simpa only [schurFlagInsertPivots, Matrix.of_apply, dite_eq_left hij] using he
    · simp only [schurFlagInsertPivots_apply_free _ _ _ _ hij]
      exact analyticAt_const
  have hL := analyticAt_matrix_mul_entry (M := fun _ : E × E ↦ L)
    (fun _ _ ↦ analyticAt_const)
    (fun i j ↦ (analyticAt_matrix_mul_entry hY hV i j).sub (analyticAt_matrix_mul_entry hV hT i j))
  exact AnalyticAt.pi (fun a ↦ hL (schurFlagChartEntryEquiv k m a).1
    (schurFlagChartEntryEquiv k m a).2)

theorem schurFlagAnchoredResidual_pivot_eq_zero (q : R → Fin k ↪ R)
    (U L X : Matrix R R ℂ) (A : Matrix (Fin k) (Fin k) ℂ) (x : E)
    (hx : ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame x) r).det ≠ 0) :
    schurFlagAnchoredResidual q U L X A (x,schurFlagAnchoredPivot q U X A x) = 0 := by
  simp only [schurFlagAnchoredResidual, schurFlagAnchoredPivot, LinearEquiv.symm_apply_apply,
    schurFlagSolvePivots_satisfies _ _ _ _ hx, sub_self, Matrix.mul_zero, map_zero]

theorem eventually_schurFlagAnchoredResidual_pivot_eq_zero (q : R → Fin k ↪ R)
    (U L X : Matrix R R ℂ) (A : Matrix (Fin k) (Fin k) ℂ) (x : E)
    (hx : ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame x) r).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, schurFlagAnchoredResidual q U L X A
      (y,schurFlagAnchoredPivot q U X A y) = 0 := by
  have he (r : R) : Continuous (fun y : E ↦
      (schurFlagRowPivotBlock q (U * schurFlagLocalFrame y) r).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    rw [continuous_iff_continuousAt]
    intro y
    exact (analyticAt_matrix_mul_entry (M := fun _ : E ↦ U)
      (fun _ _ ↦ analyticAt_const) (analyticAt_schurFlagLocalFrame_entry y)
      (q r j) i).continuousAt
  have hne : ∀ᶠ y in 𝓝 x, ∀ r,
      (schurFlagRowPivotBlock q (U * schurFlagLocalFrame y) r).det ≠ 0 :=
    Filter.eventually_all.mpr (fun r ↦ (he r).continuousAt.eventually_ne (hx r))
  exact hne.mono (fun y hy ↦ schurFlagAnchoredResidual_pivot_eq_zero q U L X A y hy)

private theorem schurFlagBaseFrame_invariant
    (U X : Matrix R R ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (H : Matrix (Fin k) (Fin m) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (hXU : X * U = U * Matrix.fromBlocks A H 0 D) :
    let V := schurFlagLocalFrame (k := k) (m := m) 0
    X * (U * V) = (U * V) * A := by
  intro V
  rw [← Matrix.mul_assoc X U V,hXU,Matrix.mul_assoc U _ V,Matrix.mul_assoc U V A]
  dsimp only [V]
  rw [schurFlagLocalFrame_zero,Matrix.fromBlocks_mul_fromRows,Matrix.fromRows_mul]
  simp

private theorem schurFlagAnchoredPivot_zero
    (q : R → Fin k ↪ R) (U X : Matrix R R ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (H : Matrix (Fin k) (Fin m) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (hXU : X * U = U * Matrix.fromBlocks A H 0 D) :
    schurFlagAnchoredPivot q U X A 0 = 0 := by
  have hV := schurFlagBaseFrame_invariant U X A H D hXU
  change X * (U * schurFlagLocalFrame 0) = (U * schurFlagLocalFrame 0) * A at hV
  have hRows : schurFlagSolvePivots q (U * schurFlagLocalFrame 0)
      (A + schurFlagUpperDirection k m 0) X = 0 := by
    funext r j
    simp only [schurFlagSolvePivots,map_zero,add_zero,hV,sub_self]
    change (_ *ᵥ (0 : Fin k → ℂ)) j = _
    rw [Matrix.mulVec_zero]
    rfl
  rw [schurFlagAnchoredPivot,hRows,map_zero]

private theorem schurFlagAnchoredResidual_chart_slice
    (q : R → Fin k ↪ R) (U L X : Matrix R R ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (H : Matrix (Fin k) (Fin m) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (hLU : L * U = 1) (hXU : X * U = U * Matrix.fromBlocks A H 0 D) :
    (fun x ↦ schurFlagAnchoredResidual q U L X A (x,0)) = schurFlagChartResidual A H D := by
  funext x
  simpa only [schurFlagAnchoredResidual,map_zero,schurFlagInsertPivots_zero,add_zero] using
    (schurFlagChartResidual_eq_ambient_matrix U L X A H D x hLU hXU).symm

private theorem schurFlagAnchoredResidual_pivot_slice
    (q : R → Fin k ↪ R) (U L X : Matrix R R ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (H : Matrix (Fin k) (Fin m) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (hXU : X * U = U * Matrix.fromBlocks A H 0 D) :
    (fun p ↦ schurFlagAnchoredResidual q U L X A (0,p)) =
      schurFlagTransportedPivotAction q L (U * schurFlagLocalFrame 0) := by
  funext p
  have hV := schurFlagBaseFrame_invariant U X A H D hXU
  simp only [schurFlagAnchoredResidual,schurFlagTransportedPivotAction_apply,
    map_zero,add_zero,Matrix.add_mul,hV,add_sub_cancel_left]

/-- At the base of an adapted Schur chart, the explicit pivot solve has
the spectral Jacobian divided by the squared norms of the pivot minors. -/
theorem abs_det_fderiv_schurFlagAnchoredPivot
    (q : R → Fin k ↪ R) (U L X : Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (H : Matrix (Fin k) (Fin m) ℂ)
    (D : Matrix (Fin m) (Fin m) ℂ) (hA : A.IsUpperTriangular)
    (hLU : L * U = 1) (hL : ‖L.det‖ = 1)
    (hXU : X * U = U * Matrix.fromBlocks A H 0 D)
    (hx : ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame 0) r).det ≠ 0) :
    |(fderiv ℝ (schurFlagAnchoredPivot q U X A) 0).det| =
      (‖(Matrix.vandermonde fun i ↦ A i i).det‖ ^ 2 *
        ∏ j : Fin k, ‖(D - A j j • (1 : Matrix (Fin m) (Fin m) ℂ)).det‖ ^ 2) /
      (∏ r, ‖(schurFlagRowPivotBlock q (U * schurFlagLocalFrame 0) r).det‖ ^ 2) := by
  let F := schurFlagAnchoredResidual q U L X A
  let p := schurFlagAnchoredPivot q U X A
  let DF := fderiv ℝ F (0,0)
  let DP := fderiv ℝ p 0
  have hp0 : p 0 = 0 := schurFlagAnchoredPivot_zero q U X A H D hXU
  have hF : HasFDerivAt F DF (0,0) :=
    ((analyticAt_schurFlagAnchoredResidual q U L X A (0,0)).differentiableAt.restrictScalars ℝ).hasFDerivAt
  have hFg : HasFDerivAt F DF (0,p 0) := by rwa [hp0]
  have hp : HasFDerivAt p DP 0 :=
    ((analyticAt_schurFlagAnchoredPivot q U X A 0 hx).differentiableAt.restrictScalars ℝ).hasFDerivAt
  have hzero : ∀ᶠ y in 𝓝 (0 : E), F (y,p y) = 0 :=
    eventually_schurFlagAnchoredResidual_pivot_eq_zero q U L X A 0 hx
  have hU : DF.comp (ContinuousLinearMap.inl ℝ E E) =
      fderiv ℝ (schurFlagChartResidual A H D) 0 := by
    have h := (hF.comp (g := F) (f := fun x : E ↦ (x,0)) 0
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : E) (0 : E))).fderiv.symm
    change DF.comp (ContinuousLinearMap.inl ℝ E E) = fderiv ℝ (fun x ↦ F (x,0)) 0 at h
    rwa [schurFlagAnchoredResidual_chart_slice q U L X A H D hLU hXU] at h
  have hP : DF.comp (ContinuousLinearMap.inr ℝ E E) =
      (schurFlagTransportedPivotAction q L (U * schurFlagLocalFrame 0)).toContinuousLinearMap.restrictScalars ℝ := by
    have h := (hF.comp (g := F) (f := fun x : E ↦ (0,x)) 0
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : E) (0 : E))).fderiv.symm
    change DF.comp (ContinuousLinearMap.inr ℝ E E) = fderiv ℝ (fun v ↦ F (0,v)) 0 at h
    rw [schurFlagAnchoredResidual_pivot_slice q U L X A H D hXU] at h
    let P := (schurFlagTransportedPivotAction q L (U * schurFlagLocalFrame 0)).toContinuousLinearMap
    exact h.trans (P.hasFDerivAt (x := (0 : E)) |>.restrictScalars ℝ |>.fderiv)
  have hPdet : |(DF.comp (ContinuousLinearMap.inr ℝ E E)).det| =
      ∏ r, ‖(schurFlagRowPivotBlock q (U * schurFlagLocalFrame 0) r).det‖ ^ 2 := by
    rw [hP]
    exact abs_det_schurFlagTransportedPivotAction q L _ hL
  have hPnz : (DF.comp (ContinuousLinearMap.inr ℝ E E)).det ≠ 0 := by
    apply abs_ne_zero.mp
    rw [hPdet]
    exact Finset.prod_ne_zero_iff.mpr (fun r _ ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (hx r)))
  have h := abs_det_implicit_pivot hFg hp hzero hPnz
  rw [hU,abs_det_fderiv_schurFlagChartResidual A H D hA,hPdet] at h
  exact h

end NHBandPoisson
