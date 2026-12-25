module

public import NHBandPoisson.SchurFlagAnchoredPivot
public import NHBandPoisson.SchurFlagRecenterFrame

/-! Relating pivot solves at two centers in the same affine flag chart. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m

private theorem schurFlagInsertPivots_add (q : R → Fin k ↪ R)
    (p u : SchurFlagRows R k) :
    schurFlagInsertPivots q (p + u) = schurFlagInsertPivots q p + schurFlagInsertPivots q u := by
  ext i j
  rw [Matrix.add_apply]
  by_cases hj : j ∈ Set.range (q i)
  · obtain ⟨l,rfl⟩ := hj
    simp [schurFlagInsertPivots_apply_pivot]
  · simp [schurFlagInsertPivots_apply_free _ _ _ _ hj]

def schurFlagPivotCompletedMatrix
    (q : R → Fin k ↪ R) (U X : Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (x : E) : Matrix R R ℂ :=
  X + schurFlagInsertPivots q ((schurFlagPivotCoordinates k m).symm
    (schurFlagAnchoredPivot q U X A x))

theorem schurFlagPivotCompletedMatrix_invariant
    (q : R → Fin k ↪ R) (U X : Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (x : E)
    (hx : ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame x) r).det ≠ 0) :
    schurFlagPivotCompletedMatrix q U X A x * (U * schurFlagLocalFrame x) =
      (U * schurFlagLocalFrame x) * (A + schurFlagUpperDirection k m x) := by
  simp only [schurFlagPivotCompletedMatrix,schurFlagAnchoredPivot,
    LinearEquiv.symm_apply_apply,schurFlagSolvePivots_satisfies _ _ _ _ hx]

theorem schurFlagAnchoredPivot_add_recenter
    (q : R → Fin k ↪ R) (U X : Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (x u : E)
    (hx : ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame (x + u)) r).det ≠ 0) :
    let U' := U * schurFlagChangeFrame x
    let X' := schurFlagPivotCompletedMatrix q U X A x
    let A' := A + schurFlagUpperDirection k m x
    schurFlagAnchoredPivot q U X A (x + u) =
      schurFlagAnchoredPivot q U X A x +
        schurFlagAnchoredPivot q U' X' A' (schurFlagRecenter x u) := by
  intro U' X' A'
  let v := schurFlagRecenter x u
  let p := schurFlagAnchoredPivot q U X A x
  let p' := schurFlagAnchoredPivot q U' X' A' v
  let C := schurFlagPivotCoordinates k m
  have hV : U' * schurFlagLocalFrame v = U * schurFlagLocalFrame (x + u) := by
    change (U * schurFlagChangeFrame x) * schurFlagLocalFrame (schurFlagRecenter x u) = _
    rw [Matrix.mul_assoc,schurFlagChangeFrame_mul_localFrame_recenter]
  have hA : A' + schurFlagUpperDirection k m v = A + schurFlagUpperDirection k m (x + u) := by
    change A + schurFlagUpperDirection k m x + schurFlagUpperDirection k m v = _
    rw [schurFlagUpperDirection_add_recenter,add_assoc]
  have hx' : ∀ r, (schurFlagRowPivotBlock q (U' * schurFlagLocalFrame v) r).det ≠ 0 := by
    rwa [hV]
  have hSol := schurFlagPivotCompletedMatrix_invariant q U' X' A' v hx'
  change (X' + schurFlagInsertPivots q (C.symm p')) * (U' * schurFlagLocalFrame v) =
    (U' * schurFlagLocalFrame v) * (A' + schurFlagUpperDirection k m v) at hSol
  rw [hV,hA] at hSol
  have hX : X' + schurFlagInsertPivots q (C.symm p') =
      X + schurFlagInsertPivots q (C.symm (p + p')) := by
    change X + schurFlagInsertPivots q (C.symm p) + schurFlagInsertPivots q (C.symm p') = _
    rw [map_add,schurFlagInsertPivots_add,add_assoc]
  rw [hX] at hSol
  have hUni := schurFlagSolvePivots_unique q (U * schurFlagLocalFrame (x + u))
    (A + schurFlagUpperDirection k m (x + u)) X (C.symm (p + p')) hx hSol
  change C _ = p + p'
  rw [← hUni,LinearEquiv.apply_symm_apply]

theorem continuous_schurFlagLocalFrame :
    Continuous (schurFlagLocalFrame (k := k) (m := m)) := by
  apply continuous_matrix
  intro i j
  cases i with
  | inl i =>
    exact continuous_const.add
      (((Matrix.entryLinearMap ℂ ℂ i j).comp
        (schurFlagLowerDirection k m)).toContinuousLinearMap.continuous)
  | inr i =>
    exact ((Matrix.entryLinearMap ℂ ℂ i j).comp
      (schurFlagComplementDirection k m)).toContinuousLinearMap.continuous

theorem eventually_schurFlagPivotMinors_ne_zero (q : R → Fin k ↪ R) (U : Matrix R R ℂ)
    (x : E) (hx : ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame x) r).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame y) r).det ≠ 0 := by
  have hV : Continuous (fun y : E ↦ U * schurFlagLocalFrame y) :=
    continuous_const.matrix_mul continuous_schurFlagLocalFrame
  have hD (r : R) : Continuous (fun y : E ↦
      (schurFlagRowPivotBlock q (U * schurFlagLocalFrame y) r).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).comp ((continuous_apply (q r j)).comp hV)
  exact Filter.eventually_all.mpr (fun r ↦ (hD r).continuousAt.eventually_ne (hx r))

/-- The real determinant of the differential is invariant under re-centering
the affine frame and translating the solved pivot entries. -/
theorem abs_det_fderiv_schurFlagAnchoredPivot_recenter
    (q : R → Fin k ↪ R) (U X : Matrix R R ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (x : E)
    (hx : ∀ r, (schurFlagRowPivotBlock q (U * schurFlagLocalFrame x) r).det ≠ 0) :
    let U' := U * schurFlagChangeFrame x
    let X' := schurFlagPivotCompletedMatrix q U X A x
    let A' := A + schurFlagUpperDirection k m x
    |(fderiv ℝ (schurFlagAnchoredPivot q U X A) x).det| =
      |(fderiv ℝ (schurFlagAnchoredPivot q U' X' A') 0).det| := by
  intro U' X' A'
  let p := schurFlagAnchoredPivot q U X A
  let p' := schurFlagAnchoredPivot q U' X' A'
  let L := (schurFlagRecenter x).toContinuousLinearMap.restrictScalars ℝ
  let D := fderiv ℝ p x
  let D' := fderiv ℝ p' 0
  have hNear := eventually_schurFlagPivotMinors_ne_zero q U x hx
  have hTranslate : HasFDerivAt (fun u : E ↦ x + u) (ContinuousLinearMap.id ℝ E) 0 := by
    exact (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_add x
  have hV : U' * schurFlagLocalFrame 0 = U * schurFlagLocalFrame x := by
    have hh := schurFlagChangeFrame_mul_localFrame_recenter x 0
    simp only [map_zero,add_zero] at hh
    change (U * schurFlagChangeFrame x) * schurFlagLocalFrame 0 = _
    rw [Matrix.mul_assoc,hh]
  have hx' : ∀ r, (schurFlagRowPivotBlock q (U' * schurFlagLocalFrame 0) r).det ≠ 0 := by
    rwa [hV]
  have hp : HasFDerivAt p D x :=
    ((analyticAt_schurFlagAnchoredPivot q U X A x hx).differentiableAt.restrictScalars ℝ).hasFDerivAt
  have hp' : HasFDerivAt p' D' 0 :=
    ((analyticAt_schurFlagAnchoredPivot q U' X' A' 0 hx').differentiableAt.restrictScalars ℝ).hasFDerivAt
  have hEq : (fun u : E ↦ p (x + u)) =ᶠ[𝓝 0] (fun u : E ↦ p x + p' (L u)) := by
    have hC : Tendsto (fun u : E ↦ x + u) (𝓝 0) (𝓝 x) := by
      have hC := hTranslate.continuousAt
      change Tendsto (fun u : E ↦ x + u) (𝓝 0) (𝓝 (x + 0)) at hC
      rwa [add_zero] at hC
    filter_upwards [hC.eventually hNear] with u hu
    exact schurFlagAnchoredPivot_add_recenter q U X A x u hu
  have h0 : HasFDerivAt (fun u : E ↦ p (x + u)) D 0 := by
    have hpp : HasFDerivAt p D (x + (0 : E)) := by simpa only [add_zero] using hp
    have hh := hpp.comp 0 hTranslate
    change HasFDerivAt (fun u : E ↦ p (x + u)) (D.comp (ContinuousLinearMap.id ℝ E)) 0 at hh
    rwa [ContinuousLinearMap.comp_id] at hh
  have h1 : HasFDerivAt (fun u : E ↦ p x + p' (L u)) (D'.comp L) 0 := by
    have hpp : HasFDerivAt p' D' (L 0) := by simpa only [map_zero] using hp'
    exact (hpp.comp 0 L.hasFDerivAt).const_add _
  have hh := h0.unique (h1.congr_of_eventuallyEq hEq)
  change |D.det| = |D'.det|
  rw [hh]
  change |LinearMap.det (D'.toLinearMap.comp ((schurFlagRecenter x).restrictScalars ℝ))| = _
  rw [LinearMap.det_comp, LinearMap.det_restrictScalars, det_schurFlagRecenter, map_one, mul_one]

end NHBandPoisson
