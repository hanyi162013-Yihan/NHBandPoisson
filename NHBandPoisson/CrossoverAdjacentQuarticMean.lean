module

public import NHBandPoisson.CrossoverAdjacentQuarticReadout
public import NHBandPoisson.CrossoverQuarticUnrestrictedConcentration

/-! The exact finite cyclic quartic mean is the cycle length times
the expectation of the local quartic under its adjacent Gaussian law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k + 1)
local notation "E[" k "]" => EuclideanSpace ℝ (K[k] × Fin 2)
local notation "X[" k "]" => HermitianMatrixCoordinates (k + 1)

set_option maxHeartbeats 8200000 in
theorem crossoverUnrestrictedQuarticMean_eq_adjacentGaussian
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    let L := n + 1
    let w := crossoverScalarARWeight q L
    let A := crossoverAdjacentFrameCovariance K[k] (crossoverScalarFilterVariance L w)
      (crossoverScalarFilterAdjacentCovariance L w)
    crossoverUnrestrictedQuarticMean k L q =
      (L : ℝ) * ∫ z : E[k], crossoverAdjacentGaussianQuartic k q (fun _ ↦ z) ∂multivariateGaussian 0 A := by
  intro L w A
  let T := Finset.range L
  let e := finRotate L
  let μ := Measure.pi (fun _ : Fin L × K[k] ↦ gaussianReal 0 1)
  let H := crossoverFilteredFrameField (k := k) (L := L) T w
  let C := crossoverFrameGaussianComponents (k := k + 1) (L := L)
  let R := Fin 4 → Fin 2 × K[k]
  let a (b : R) (d : Fin 4) := (b d).1.val
  let u (b : R) (d : Fin 4) := (b d).2
  let c (b : R) := crossoverFrameTaylorCoordinateCoefficient k 4 q b
  let M (i : Fin L) (b : R) := crossoverFilteredCoordinateMonomialMean e.symm T w (a b) (u b) i
  let f (i : Fin L) (z : Fin L × K[k] → ℝ) :=
    ((crossoverFrameChartActionPolynomial q (H z (e.symm i)) (H z i)).coeff 4).trace.re
  have hPro (i : Fin L) (z : Fin L × K[k] → ℝ) : f i z =
      ∑ b : R, c b * ∏ d, crossoverFilteredCoordinate e.symm T w z ((e.symm ^ (a b d)) i) (u b d) := by
    unfold f
    rw [crossoverFrameChartTaylorCoefficient_eq_adjacent_monomials q (by decide) e]
    simp only [H, a, u, c, crossoverFilteredFrameField, ginibreHermitianTangentComponent_ofComponents]
    rfl
  have hSite (i : Fin L) : (∫ z, f i z ∂μ) = ∑ b, c b * M i b := by
    simp_rw [hPro]
    rw [integral_finsetSum _ (fun b _ ↦
      (integrable_crossoverFilteredCoordinateMonomial e.symm T w (a b) (u b) i).const_mul (c b))]
    simp only [integral_const_mul, integral_crossoverFilteredCoordinateMonomial_eq_mean, M]
  have hSum : crossoverUnrestrictedQuarticMean k L q = ∑ i, ∫ z, f i z ∂μ := by
    simp only [hSite]
    change (∑ b : R, c b * (∑ i : Fin L, M i b)) = ∑ i : Fin L, ∑ b : R, c b * M i b
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hH : Measurable H := by
    apply Measurable.of_eval
    intro i
    have h (p : K[k]) : Measurable (fun z : Fin L × K[k] → ℝ ↦
        crossoverFilteredCoordinate e.symm T w z i p) := by
      unfold crossoverFilteredCoordinate crossoverFilteredInnovation
      fun_prop
    exact (Measurable.of_eval fun j ↦ h (.inl j)).prodMk (Measurable.of_eval fun j ↦
      Complex.equivRealProdCLM.symm.continuous.measurable.comp
        (((h (.inr (.inl j))).div_const _).prodMk ((h (.inr (.inr j))).div_const _)))
  have hC : Measurable C := measurable_crossoverFrameGaussianComponents _ _
  have hU : μ.map H = (crossoverHierarchicalFrameCoupling n q 1 (k + 1)).map Prod.snd := by
    have h := map_standardized_crossoverUnrestrictedFrame_eq_fullFilter (k := k) hq hδ hδ'
      hBulk (by norm_num : (0 : ℝ) < 1) (by omega : 2 ≤ n + 1)
    have he : (fun x : Fin (n + 1) → X[k] ↦ Real.sqrt 1 • x) = id := by
      funext x
      rw [Real.sqrt_one, one_smul]
      rfl
    rw [he, Measure.map_id] at h
    exact h.symm
  have hProduct : (μ.map H).map C = Measure.pi (fun _ : K[k] ↦ quadraticRingReferenceGaussian q 1 L) := by
    rw [hU, map_crossoverUnrestrictedFrameGaussianComponents_eq_pi hq hδ hBulk (by norm_num)]
  let Q := crossoverAdjacentGaussianQuartic k q
  let g (z : E[k]) := Q (fun _ ↦ z)
  have hg : Continuous g := Q.cont.comp (continuous_pi fun _ ↦ continuous_id)
  have hMean (i : Fin L) :
      (∫ z, f i z ∂μ) = ∫ z : E[k], g z ∂multivariateGaussian 0 A := by
    let P := crossoverAdjacentFrameGaussianReadout (I := K[k]) i
    have hP : Measurable P := (continuous_crossoverAdjacentFrameGaussianReadout i).measurable
    have hMap : μ.map (P ∘ (C ∘ H)) = multivariateGaussian 0 A := by
      rw [← Measure.map_map hP (hC.comp hH), ← Measure.map_map hC hH, hProduct]
      exact (map_crossoverAdjacentFrameGaussianReadout K[k] hq hδ hδ' hBulk hn i).2
    have he : f i = g ∘ (P ∘ (C ∘ H)) := by
      funext z
      exact (crossoverAdjacentGaussianQuartic_readout q (H z) i).symm
    rw [he]
    change (∫ z, g ((P ∘ (C ∘ H)) z) ∂μ) = _
    rw [← integral_map_of_stronglyMeasurable (hP.comp (hC.comp hH)) hg.stronglyMeasurable, hMap]
  rw [hSum]
  simp only [hMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

end NHBandPoisson
