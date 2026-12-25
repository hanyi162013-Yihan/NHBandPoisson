module

public import NHBandPoisson.CrossoverAdjacentGaussianCovariance
public import NHBandPoisson.GaussianProductCovariance

/-! The adjacent pair of independent cyclic Gaussian coordinates
is a finite-dimensional Gaussian with an explicit two-site covariance. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

def crossoverAdjacentFrameCovariance (I : Type*) [DecidableEq I] (v c : ℝ) :
    Matrix (I × Fin 2) (I × Fin 2) ℝ :=
  fun a b ↦ if a.1 = b.1 then crossoverAdjacentCovarianceMatrix v c a.2 b.2 else 0

theorem continuous_crossoverAdjacentFrameCovariance (I : Type*) [Fintype I] [DecidableEq I] :
    Continuous (fun p : ℝ × ℝ ↦ crossoverAdjacentFrameCovariance I p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases hij : i.1 = j.1
  · by_cases h : i.2 = j.2
    · simpa only [crossoverAdjacentFrameCovariance, crossoverAdjacentCovarianceMatrix, hij, h, ite_true] using
        (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    · simpa only [crossoverAdjacentFrameCovariance, crossoverAdjacentCovarianceMatrix, hij, h, ite_true, ite_false] using
        (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
  · simpa only [crossoverAdjacentFrameCovariance, hij, ite_false] using
      (continuous_const : Continuous (fun _ : ℝ × ℝ ↦ (0 : ℝ)))

def crossoverAdjacentFrameGaussianReadout {I : Type*} {L : ℕ}
    (i : Fin L) (x : I → EuclideanSpace ℝ (Fin L)) : EuclideanSpace ℝ (I × Fin 2) :=
  WithLp.toLp 2 (fun a ↦ x a.1 (crossoverFrameAdjacentSite i a.2))

theorem continuous_crossoverAdjacentFrameGaussianReadout {I : Type*} [Fintype I] {L : ℕ}
    (i : Fin L) : Continuous (crossoverAdjacentFrameGaussianReadout (I := I) i) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦
    (PiLp.continuous_apply 2 (fun _ : Fin L ↦ ℝ) (crossoverFrameAdjacentSite i a.2)).comp
      (continuous_apply a.1))

set_option maxHeartbeats 4500000 in
theorem map_crossoverAdjacentFrameGaussianReadout
    (I : Type*) [Fintype I] [DecidableEq I] {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    let L := n + 1
    let w := crossoverScalarARWeight q L
    let A := crossoverAdjacentFrameCovariance I (crossoverScalarFilterVariance L w)
      (crossoverScalarFilterAdjacentCovariance L w)
    A.PosSemidef ∧
      (Measure.pi (fun _ : I ↦ quadraticRingReferenceGaussian q 1 L)).map
        (crossoverAdjacentFrameGaussianReadout i) =
      multivariateGaussian (0 : EuclideanSpace ℝ (I × Fin 2)) A := by
  intro L w A
  let S := (flatScorePrecision q L)⁻¹
  let C := crossoverAdjacentCovarianceMatrix (crossoverScalarFilterVariance L w)
    (crossoverScalarFilterAdjacentCovariance L w)
  let R := euclideanCoordinateReadout (crossoverFrameAdjacentSite i)
  let ν := quadraticRingReferenceGaussian q 1 L
  let ν₂ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) C
  have hS : S.PosSemidef := (posDef_flatScorePrecision hq hδ hδ' hBulk _).inv.posSemidef
  have hCov : S.submatrix (crossoverFrameAdjacentSite i) (crossoverFrameAdjacentSite i) = C :=
    crossoverFlatScorePrecision_inv_adjacent_submatrix hq hδ hδ' hBulk hn i
  have hC : C.PosSemidef := hCov ▸ hS.submatrix _
  let P : I → GaussianCovarianceCone (Fin 2) := fun _ ↦ ⟨C, hC⟩
  have hA : (rankBlockCovariance P).val = A := rfl
  refine ⟨hA ▸ (rankBlockCovariance P).property, ?_⟩
  have hr : ν.map R = ν₂ := by
    have h := (measurePreserving_euclideanCoordinateReadout_multivariateGaussian
      (crossoverFrameAdjacentSite i) (0 : EuclideanSpace ℝ (Fin L)) hS).map_eq
    rw [map_zero, hCov] at h
    unfold ν quadraticRingReferenceGaussian
    simpa only [inv_one, one_smul] using h
  let join (x : I → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (I × Fin 2) :=
    WithLp.toLp 2 (fun p ↦ x p.1 p.2)
  have hJ : Measurable join := ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun a : I × Fin 2 ↦ (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) a.2).comp
      (continuous_apply a.1))).measurable
  have hJoin : join ∘ splitGaussianRanks = (id : EuclideanSpace ℝ (I × Fin 2) → _) := rfl
  have hFamily : Measurable (fun z : I → EuclideanSpace ℝ (Fin L) ↦ fun j : I ↦ R (z j)) :=
    Measurable.of_eval fun j ↦ R.continuous.measurable.comp (measurable_pi_apply j)
  let _ : IsProbabilityMeasure ν₂ := by unfold ν₂; infer_instance
  let _ : IsProbabilityMeasure (ν.map R) := hr ▸ inferInstanceAs (IsProbabilityMeasure ν₂)
  have hPi : (Measure.pi (fun _ : I ↦ ν)).map (fun z j ↦ R (z j)) =
      Measure.pi (fun _ : I ↦ ν₂) := by
    rw [Measure.pi_map_pi (fun _ ↦ R.continuous.measurable.aemeasurable), hr]
  change (Measure.pi (fun _ : I ↦ ν)).map (join ∘ (fun z j ↦ R (z j))) = _
  rw [← Measure.map_map hJ hFamily, hPi]
  have hSplit := (measurePreserving_splitGaussianRanks P).map_eq
  change (multivariateGaussian 0 (rankBlockCovariance P).val).map splitGaussianRanks =
    Measure.pi (fun _ : I ↦ ν₂) at hSplit
  rw [← hSplit, Measure.map_map hJ continuous_splitGaussianRanks.measurable, hJoin, Measure.map_id, hA]

end NHBandPoisson
