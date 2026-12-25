module

public import NHBandPoisson.CrossoverFrameComplexComponents
public import NHBandPoisson.CrossoverFrameTaylorCoordinatePolynomial

/-! Expand the actual cubic Taylor term into monomials in the two
sets of diagonal, shear and conjugate shear coordinates. -/

@[expose] public noncomputable section

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k + 1)
local notation "X[" k "]" => HermitianMatrixCoordinates (k + 1)
local notation "I[" k "]" => Fin 2 × K[k]
local notation "R[" k "]" => (Fin 3 → I[k]) × (Fin 3 → Fin 2)

def crossoverAdjacentFrameInput {k : ℕ} (p : X[k] × X[k]) (a : Fin 2) : X[k] :=
  if a = 0 then p.1 else p.2

def crossoverFrameCubicComplexIndex {k : ℕ} (b : R[k]) (d : Fin 3) : I[k] :=
  ((b.1 d).1, crossoverFrameComplexComponentChoice (b.1 d).2 (b.2 d))

def crossoverFrameCubicComplexWeight (k : ℕ) (q : ℝ) (b : R[k]) : ℂ :=
  (crossoverFrameTaylorCoordinateCoefficient k 3 q b.1 : ℂ) *
    ∏ d, crossoverFrameComplexComponentWeight (b.1 d).2 (b.2 d)

def crossoverFrameCubicComplexMonomial {k : ℕ} (b : Fin 3 → I[k]) (p : X[k] × X[k]) : ℂ :=
  ∏ d, crossoverFrameComplexComponent (crossoverAdjacentFrameInput p (b d).1) (b d).2

set_option maxHeartbeats 7200000 in
theorem ofReal_trace_re_coeff_crossoverFrameChartActionPolynomial_three_eq_complex_sum
    {k : ℕ} (q : ℝ) (p : X[k] × X[k]) :
    (((crossoverFrameChartActionPolynomial q p.2 p.1).coeff 3).trace.re : ℂ) =
      ∑ b : R[k], crossoverFrameCubicComplexWeight k q b *
        crossoverFrameCubicComplexMonomial (crossoverFrameCubicComplexIndex b) p := by
  let z : EuclideanSpace ℝ I[k] := WithLp.toLp 2
    (fun a ↦ ginibreHermitianTangentComponent (crossoverAdjacentFrameInput p a.1) a.2)
  have hz : ginibreFramePairComponentMap k z = p := by
    change (ginibreHermitianTangentOfComponents (fun a ↦ ginibreHermitianTangentComponent
      (crossoverAdjacentFrameInput p 0) a),
      ginibreHermitianTangentOfComponents (fun a ↦ ginibreHermitianTangentComponent
        (crossoverAdjacentFrameInput p 1) a)) = _
    rw [ginibreHermitianTangentOfComponents_component, ginibreHermitianTangentOfComponents_component]
    simp [crossoverAdjacentFrameInput]
  have h := crossoverFrameChartTaylorCoefficient_eq_coordinate_polynomial q (by decide : 3 < 5) z
  rw [hz] at h
  rw [h]
  push_cast
  unfold z
  simp_rw [ofReal_ginibreHermitianTangentComponent_eq_complex_sum]
  rw [Fintype.sum_prod_type]
  simp only [crossoverFrameCubicComplexWeight, crossoverFrameCubicComplexMonomial,
    crossoverFrameCubicComplexIndex, Fintype.prod_sum, Finset.prod_mul_distrib,
    Finset.mul_sum, mul_assoc]

end NHBandPoisson
