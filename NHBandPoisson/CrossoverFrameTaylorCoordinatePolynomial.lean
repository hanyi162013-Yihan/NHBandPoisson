module

public import NHBandPoisson.CrossoverFrameChartUniformTaylor
public import NHBandPoisson.GinibreFramePairComponents

/-! The Taylor terms of the true local frame action are homogeneous
polynomials in the orthonormal real coordinates of its two increments. -/

@[expose] public noncomputable section

open Polynomial

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates (k + 1)
local notation "I[" k "]" => Fin 2 × GinibreHermitianComponent (k + 1)
local notation "E[" k "]" => EuclideanSpace ℝ I[k]

def crossoverFrameTaylorCoordinateDerivative (k j : ℕ) (q : ℝ) (r : Fin j → I[k]) : ℝ :=
  let b := EuclideanSpace.basisFun I[k] ℝ
  let A := ginibreFramePairComponentMap k
  (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j (crossoverCorrectedFramePairAction q)
    (0 : X[k] × X[k]) (fun i ↦ A (b (r i)))

private theorem crossoverFrameChartTaylorCoefficient_eq_coordinate_derivative
    {k j : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (hj : j < 5) (z : E[k]) :
    ((crossoverFrameChartActionPolynomial q (ginibreFramePairComponentMap k z).2
      (ginibreFramePairComponentMap k z).1).coeff j).trace.re =
      ∑ r : Fin j → I[k], crossoverFrameTaylorCoordinateDerivative k j q r *
        ∏ i, z (r i) := by
  let b := EuclideanSpace.basisFun I[k] ℝ
  let A := ginibreFramePairComponentMap k
  let F := iteratedFDeriv ℝ j (crossoverCorrectedFramePairAction (k := k) q) 0
  have hSum : (∑ u : I[k], z u • A (b u)) = A z := by
    have hz : (∑ u : I[k], z u • b u) = z := by
      change (∑ u : I[k], b.toBasis.repr z u • b.toBasis u) = z
      exact b.toBasis.sum_repr z
    calc
      _ = A (∑ u : I[k], z u • b u) := by simp only [map_sum, map_smul]
      _ = A z := congrArg A hz
  rw [trace_re_coeff_crossoverFrameChartActionPolynomial_eq_taylor hq hq' _ _ hj]
  change (j.factorial : ℝ)⁻¹ * F (fun _ ↦ ((A z).1, (A z).2)) = _
  rw [Prod.eta, ← hSum]
  rw [F.map_sum (fun _ u ↦ z u • A (b u)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [F.map_smul_univ]
  simp only [crossoverFrameTaylorCoordinateDerivative, smul_eq_mul]
  change _ = (j.factorial : ℝ)⁻¹ * F (fun i ↦ A (b (r i))) * _
  ring

def crossoverFrameTaylorCoordinateCoefficient (k j : ℕ) (q : ℝ) (r : Fin j → I[k]) : ℝ :=
  (1 - q) * crossoverFrameTaylorCoordinateDerivative k j 0 r +
    q * crossoverFrameTaylorCoordinateDerivative k j 1 r

theorem crossoverFrameChartTaylorCoefficient_eq_coordinate_polynomial
    {k j : ℕ} (q : ℝ) (hj : j < 5) (z : E[k]) :
    ((crossoverFrameChartActionPolynomial q (ginibreFramePairComponentMap k z).2
      (ginibreFramePairComponentMap k z).1).coeff j).trace.re =
      ∑ r : Fin j → I[k], crossoverFrameTaylorCoordinateCoefficient k j q r *
        ∏ i, z (r i) := by
  rw [trace_re_coeff_crossoverFrameChartActionPolynomial_interpolate,
    crossoverFrameChartTaylorCoefficient_eq_coordinate_derivative le_rfl zero_le_one hj,
    crossoverFrameChartTaylorCoefficient_eq_coordinate_derivative zero_le_one le_rfl hj,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  unfold crossoverFrameTaylorCoordinateCoefficient
  ring

theorem crossoverFrameChartTaylorCoefficient_eq_adjacent_monomials
    {k j : ℕ} {J : Type*} [Fintype J] (q : ℝ) (hj : j < 5)
    (e : Equiv.Perm J) (i : J) (x : J → X[k]) :
    ((crossoverFrameChartActionPolynomial q (x (e.symm i)) (x i)).coeff j).trace.re =
      ∑ r : Fin j → I[k], crossoverFrameTaylorCoordinateCoefficient k j q r *
        ∏ d, ginibreHermitianTangentComponent (x ((e.symm ^ (r d).1.val) i)) (r d).2 := by
  let z : EuclideanSpace ℝ (J × GinibreHermitianComponent (k + 1)) := WithLp.toLp 2
    (fun p ↦ ginibreHermitianTangentComponent (x p.1) p.2)
  let w := ginibreAdjacentCoordinateMap e i z
  have hw : ginibreFramePairComponentMap k w = (x i, x (e.symm i)) := by
    rw [ginibreFramePairComponentMap_adjacent]
    change (ginibreHermitianTangentOfComponents (ginibreHermitianTangentComponent (x i)),
      ginibreHermitianTangentOfComponents (ginibreHermitianTangentComponent (x (e.symm i)))) = _
    rw [ginibreHermitianTangentOfComponents_component, ginibreHermitianTangentOfComponents_component]
  have hread (p : I[k]) : w p =
      ginibreHermitianTangentComponent (x ((e.symm ^ p.1.val) i)) p.2 := by
    rcases p with ⟨p, a⟩
    fin_cases p <;> simp [w, z, ginibreAdjacentCoordinateMap, gaussianCoordinateMap_apply,
      ginibreAdjacentCoordinateIndex]
  calc
    _ = ((crossoverFrameChartActionPolynomial q (ginibreFramePairComponentMap k w).2
        (ginibreFramePairComponentMap k w).1).coeff j).trace.re := by rw [hw]
    _ = _ := by
      rw [crossoverFrameChartTaylorCoefficient_eq_coordinate_polynomial q hj]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      exact Finset.prod_congr rfl (fun d _ ↦ hread (r d))

theorem continuous_crossoverFrameTaylorCoordinateCoefficient (k j : ℕ) (r : Fin j → I[k]) :
    Continuous (fun q : ℝ ↦ crossoverFrameTaylorCoordinateCoefficient k j q r) := by
  unfold crossoverFrameTaylorCoordinateCoefficient
  fun_prop

theorem sum_abs_crossoverFrameTaylorCoordinateCoefficient_le
    (k j : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (∑ r : Fin j → I[k], |crossoverFrameTaylorCoordinateCoefficient k j q r|) ≤
      ∑ r : Fin j → I[k], (|crossoverFrameTaylorCoordinateCoefficient k j 0 r| +
        |crossoverFrameTaylorCoordinateCoefficient k j 1 r|) := by
  apply Finset.sum_le_sum
  intro r _
  unfold crossoverFrameTaylorCoordinateCoefficient
  simp only [sub_zero, zero_mul, one_mul, add_zero, sub_self, zero_add]
  calc
    _ ≤ |(1 - q) * crossoverFrameTaylorCoordinateDerivative k j 0 r| +
        |q * crossoverFrameTaylorCoordinateDerivative k j 1 r| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩))
        (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, hq'⟩))

theorem trace_re_coeff_crossoverFrameChartActionPolynomial_smul
    {k j : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (hj : j < 5)
    (s : ℝ) (x y : X[k]) :
    ((crossoverFrameChartActionPolynomial q (s • x) (s • y)).coeff j).trace.re =
      s ^ j * ((crossoverFrameChartActionPolynomial q x y).coeff j).trace.re := by
  rw [trace_re_coeff_crossoverFrameChartActionPolynomial_eq_taylor hq hq' _ _ hj,
    trace_re_coeff_crossoverFrameChartActionPolynomial_eq_taylor hq hq' _ _ hj]
  let F := iteratedFDeriv ℝ j (crossoverCorrectedFramePairAction (k := k) q) 0
  change (j.factorial : ℝ)⁻¹ * F (fun _ ↦ s • (y, x)) =
      s ^ j * ((j.factorial : ℝ)⁻¹ * F (fun _ ↦ (y, x)))
  rw [F.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

end NHBandPoisson
