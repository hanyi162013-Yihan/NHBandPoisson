module

public import NHBandPoisson.GinibreCyclicClosureTransfer
public import NHBandPoisson.GinibreCyclicTransferRegularity

/-! The actual cyclic change of Hermitian coordinates preserves
the central closure test uniformly on a fixed product chart. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.Operator ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)
local notation "I" => (Fin k × Fin k)

theorem exists_ginibreCyclicCoordinateTransfer_fractional (k₀ : ℕ) {qMax : ℝ}
    (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax,
      let prev := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let T := ginibreCyclicCoordinateTransfer (k:=k₀) prev β₀ β₁
      let E := @ginibreProductExponential k₀ (Fin (l+1)) _
      ∀ x ∈ ginibreCyclicTransferDomain (k:=k₀) (J:=Fin (l+1)) δ,
        ∀ hξ : ∀ i, (ginibreCyclicCoordinateMatrix x i).IsHermitian,
          E (T x)=fun i ↦
            ginibreAngularFractionalStep β₀ (ginibreCyclicCoordinateMatrix x (prev i)) (hξ (prev i))*
            ginibreAngularFractionalStep β₁ (ginibreCyclicCoordinateMatrix x i) (hξ i) := by
  obtain ⟨r,hr,hExp,hHerm,_⟩ := exists_ginibreHermitianLogProduct_chart (k:=k₀)
  obtain ⟨B,hB,hWeight⟩ := exists_ginibreAngularIncrementWeight_abs_bound hqMax₀ hqMax₁
  have hBp : 0<B := zero_lt_one.trans_le hB
  let δ := r/(2*B)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro l q hq prev β₀ β₁ T E x hx hξ
  let ξ := ginibreCyclicCoordinateMatrix x
  obtain ⟨hβ₀,hβ₁⟩ := hWeight q hq
  have hδB : B*δ<r := by
    have h : B*δ=r/2 := by unfold δ; field_simp
    rw [h]
    exact half_lt_self hr
  have hScale (a : ℝ) (ha : |a|≤B) (i : Fin (l+1)) : ‖a • ξ i‖<r := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul ha (hx i) (norm_nonneg _) hBp.le).trans_lt hδB
  let ζ (i : Fin (l+1)) := ginibreHermitianLogProduct (β₀ • ξ (prev i)) (β₁ • ξ i)
  have hZ (i : Fin (l+1)) : (ζ i).IsHermitian :=
    hHerm _ _ ((hξ (prev i)).smul (IsSelfAdjoint.all β₀))
      ((hξ i).smul (IsSelfAdjoint.all β₁)) (hScale β₀ hβ₀ (prev i)) (hScale β₁ hβ₁ i)
  have hMatrix (i : Fin (l+1)) : ginibreCyclicCoordinateMatrix (T x) i=ζ i := by
    change ginibreHermitianCoordinateMap k₀ (ginibreHermitianCoordinateReadout k₀ (ζ i))=ζ i
    exact ginibreHermitianCoordinateMap_readout_of_isHermitian _ (hZ i)
  funext i
  apply Subtype.ext
  change ginibreMatrixExponential (Complex.I • ginibreCyclicCoordinateMatrix (T x) i) =
    ginibreMatrixExponential (Complex.I • (β₀ • ξ (prev i)))*
      ginibreMatrixExponential (Complex.I • (β₁ • ξ i))
  rw [hMatrix]
  exact hExp _ _ (hScale β₀ hβ₀ (prev i)) (hScale β₁ hβ₁ i)

theorem exists_ginibreCyclicCoordinateTransfer_central_closure (k₀ : ℕ) {qMax : ℝ}
    (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax,
      let prev := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let T := ginibreCyclicCoordinateTransfer (k:=k₀) prev β₀ β₁
      let E := @ginibreProductExponential k₀ (Fin (l+1)) _
      ∀ x ∈ ginibreCyclicTransferDomain (k:=k₀) (J:=Fin (l+1)) δ,
        ∀ φ : ComplexUnitary (Fin k₀) → ℝ≥0∞,
        (∀ g t, φ (g*t*g⁻¹)=φ t) →
        φ (ginibreOrderedFinProduct (E (T x)))=φ (ginibreOrderedFinProduct (E x)) := by
  obtain ⟨δ,hδ,hTransfer⟩ := exists_ginibreCyclicCoordinateTransfer_fractional k₀ hqMax₀ hqMax₁
  refine ⟨δ,hδ,?_⟩
  intro l q hq prev β₀ β₁ T E x hx φ hφ
  let ξ := ginibreCyclicCoordinateMatrix x
  have hξ (i : Fin (l+1)) : (ξ i).IsHermitian := by
    dsimp only [ξ,ginibreCyclicCoordinateMatrix]
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates _
  have hEt : E (T x)=fun i ↦
      ginibreAngularFractionalStep β₀ (ξ (prev i)) (hξ (prev i))*
      ginibreAngularFractionalStep β₁ (ξ i) (hξ i) :=
    hTransfer l q hq x hx hξ
  have hE : E x=fun i ↦ ginibreHermitianExponential (ξ i) (hξ i) := by rfl
  rw [hEt,hE]
  exact ginibreOrderedFinProduct_angularTransfer_central φ hφ ξ hξ β₀ β₁ (by unfold β₁; ring)

end NHBandPoisson
