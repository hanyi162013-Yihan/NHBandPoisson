module

public import NHBandPoisson.SchurFlagChartFrame
public import NHBandPoisson.SchurFlagPivotAnalytic

/-! Transport of the row pivot determinant to chart coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m

private def schurRowsToColumns (k m : ℕ) :
    Matrix (Fin k ⊕ Fin m) (Fin k) ℂ ≃ₗ[ℂ] (Fin k → Fin k ⊕ Fin m → ℂ) where
  toFun A j r := A r j
  invFun c := Matrix.of fun r j ↦ c j r
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem det_schurFlagResidualLeftMul (L : Matrix R R ℂ) :
    LinearMap.det (mulLeftLinearMap (Fin k) ℂ L) = L.det ^ k := by
  let T := schurRowsToColumns k m
  let M := LinearMap.pi (fun j : Fin k ↦ L.toLin'.comp (LinearMap.proj j))
  have h : mulLeftLinearMap (Fin k) ℂ L = T.symm.toLinearMap ∘ₗ M ∘ₗ T.toLinearMap := by
    apply LinearMap.ext
    intro A
    ext r j
    change (L * A) r j = (L *ᵥ (fun a ↦ A a j)) r
    rfl
  rw [h, show T.toLinearMap = T.symm.symm.toLinearMap by simp, LinearMap.det_conj]
  unfold M
  simp [LinearMap.det_pi, LinearMap.det_toLin']

def schurFlagPivotCoordinates (k m : ℕ) :
    SchurFlagRows (Fin k ⊕ Fin m) k ≃ₗ[ℂ] SchurFlagChartCoordinates k m :=
  (Matrix.ofLinearEquiv ℂ).trans (schurFlagChartReadout k m)

def schurFlagMatrixPivotAction (q : R → Fin k ↪ R) (V : Matrix R (Fin k) ℂ) :
    Matrix R (Fin k) ℂ →ₗ[ℂ] Matrix R (Fin k) ℂ :=
  let T : SchurFlagRows R k ≃ₗ[ℂ] Matrix R (Fin k) ℂ := Matrix.ofLinearEquiv ℂ
  T.toLinearMap ∘ₗ schurFlagRowPivotAction q V ∘ₗ T.symm.toLinearMap

private theorem det_schurFlagMatrixPivotAction (q : R → Fin k ↪ R) (V : Matrix R (Fin k) ℂ) :
    LinearMap.det (schurFlagMatrixPivotAction q V) =
      ∏ r, (schurFlagRowPivotBlock q V r).det := by
  rw [schurFlagMatrixPivotAction,LinearMap.det_conj,det_schurFlagRowPivotAction]

/-- Pivot action when input coordinates are the coordinate entries of the
pivot matrix and output is the residual in the adapted frame. -/
def schurFlagTransportedPivotAction (q : R → Fin k ↪ R)
    (L : Matrix R R ℂ) (V : Matrix R (Fin k) ℂ) : E →ₗ[ℂ] E :=
  let C := schurFlagChartReadout k m
  C.toLinearMap ∘ₗ (mulLeftLinearMap (Fin k) ℂ L) ∘ₗ
    (schurFlagMatrixPivotAction q V) ∘ₗ C.symm.toLinearMap

theorem schurFlagTransportedPivotAction_apply (q : R → Fin k ↪ R)
    (L : Matrix R R ℂ) (V : Matrix R (Fin k) ℂ) (p : E) :
    schurFlagTransportedPivotAction q L V p =
      schurFlagChartReadout k m (L * (schurFlagInsertPivots q ((schurFlagPivotCoordinates k m).symm p) * V)) := by
  rw [schurFlagInsertPivots_mul]
  rfl

theorem abs_det_schurFlagTransportedPivotAction (q : R → Fin k ↪ R)
    (L : Matrix R R ℂ) (V : Matrix R (Fin k) ℂ) (hL : ‖L.det‖ = 1) :
    |LinearMap.det ((schurFlagTransportedPivotAction q L V).restrictScalars ℝ)| =
      ∏ r, ‖(schurFlagRowPivotBlock q V r).det‖ ^ 2 := by
  let C := schurFlagChartReadout k m
  let P := (mulLeftLinearMap (Fin k) ℂ L).comp (schurFlagMatrixPivotAction q V)
  have he : LinearMap.det (schurFlagTransportedPivotAction q L V) = LinearMap.det P := by
    rw [show schurFlagTransportedPivotAction q L V = C.toLinearMap ∘ₗ P ∘ₗ C.symm.toLinearMap by
      apply LinearMap.ext
      intro p
      rfl]
    exact LinearMap.det_conj P C
  rw [LinearMap.det_restrictScalars,he,Algebra.norm_complex_eq]
  change |Complex.normSq (LinearMap.det P)| = _
  rw [abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
  unfold P
  rw [LinearMap.det_comp,det_schurFlagResidualLeftMul,det_schurFlagMatrixPivotAction,
    norm_mul,norm_pow,hL,one_pow,one_mul,norm_prod,Finset.prod_pow]

end NHBandPoisson
