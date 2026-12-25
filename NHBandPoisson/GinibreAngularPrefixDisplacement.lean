module

public import NHBandPoisson.GinibreCyclicGaugePrefixes
public import NHBandPoisson.GinibreUnitaryChordalDistance
public import NHBandPoisson.GinibreMatrixHeatEnergy

/-! The displacement of an original angular prefix is bounded by the
heat prefix displacement and the two fractional endpoint steps. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

theorem ginibreUnitaryChordalLength_fractional_le (q : ℝ) (X : M) (hX : X.IsHermitian)
    (hBound : ginibreHilbertSchmidtSq (q • X)≤Real.pi^2) :
    ginibreUnitaryChordalLength (ginibreAngularFractionalStep q X hX)≤
      |q| *(k:ℝ)*‖X‖ := by
  let u := ginibreAngularFractionalStep q X hX
  have hHerm : (q • X).IsHermitian := hX.smul (IsSelfAdjoint.all q)
  have hE := (ginibreAngularStepEnergy_hermitian_exponential_bounds (q • X) hHerm u rfl hBound).2
  have hSq : ginibreHilbertSchmidtSq (q • X)≤(|q| *(k:ℝ)*‖X‖)^2 := by
    rw [← Complex.coe_smul,ginibreHilbertSchmidtSq_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (ginibreHilbertSchmidtSq_le_operator X) (sq_nonneg _)).trans_eq
      (by ring)
  unfold ginibreUnitaryChordalLength
  exact (Real.sqrt_le_sqrt (hE.trans hSq)).trans_eq (Real.sqrt_sq (by positivity))

set_option maxHeartbeats 1600000 in
theorem ginibreUnitaryChordalLength_prefix_angularFractionalTransfer_le {n m : ℕ}
    (hm : m≤n+1) (ξ : Fin (n+1) → M) (hξ : ∀ i, (ξ i).IsHermitian)
    (β₀ β₁ : ℝ) (hβ : β₀+β₁=1)
    (hSmall : ∀ i, ginibreHilbertSchmidtSq (β₀ • ξ i)≤Real.pi^2) :
    let x (i : Fin (n+1)) := ginibreHermitianExponential (ξ i) (hξ i)
    let a (i : Fin (n+1)) := ginibreAngularFractionalStep β₀ (ξ i) (hξ i)
    let b (i : Fin (n+1)) := ginibreAngularFractionalStep β₁ (ξ i) (hξ i)
    let y (i : Fin (n+1)) := a ((finRotate (n+1)).symm i)*b i
    let ι (j : ℕ) := (finRotate (n+1)).symm ⟨j%(n+1),Nat.mod_lt _ (by omega)⟩
    ginibreUnitaryChordalLength (ginibreOrderedFinProduct (x ∘ Fin.castLE hm))≤
      ginibreUnitaryChordalLength (ginibreOrderedFinProduct (y ∘ Fin.castLE hm))+
        |β₀| *(k:ℝ)*(‖ξ (ι 0)‖+‖ξ (ι m)‖) := by
  intro x a b y ι
  let X := ginibreOrderedFinProduct (x ∘ Fin.castLE hm)
  let Y := ginibreOrderedFinProduct (y ∘ Fin.castLE hm)
  have hGauge : Y=a (ι 0)*X*(a (ι m))⁻¹ :=
    ginibreOrderedFinProduct_prefix_angularFractionalTransfer hm ξ hξ β₀ β₁ hβ
  have he : X=(a (ι 0))⁻¹*Y*a (ι m) := by rw [hGauge]; group
  change ginibreUnitaryChordalLength X≤ginibreUnitaryChordalLength Y+_
  rw [he]
  calc
    _ ≤ ginibreUnitaryChordalLength ((a (ι 0))⁻¹*Y)+ginibreUnitaryChordalLength (a (ι m)) :=
      ginibreUnitaryChordalLength_mul_le _ _
    _ ≤ (ginibreUnitaryChordalLength ((a (ι 0))⁻¹)+ginibreUnitaryChordalLength Y)+
        ginibreUnitaryChordalLength (a (ι m)) :=
      add_le_add_left (ginibreUnitaryChordalLength_mul_le _ _) _
    _ ≤ _ := by
      rw [ginibreUnitaryChordalLength_inv]
      have h (j : ℕ) : ginibreUnitaryChordalLength (a (ι j))≤|β₀| *(k:ℝ)*‖ξ (ι j)‖ :=
        ginibreUnitaryChordalLength_fractional_le β₀ (ξ (ι j)) (hξ (ι j)) (hSmall (ι j))
      linarith only [h 0,h m]

end NHBandPoisson
