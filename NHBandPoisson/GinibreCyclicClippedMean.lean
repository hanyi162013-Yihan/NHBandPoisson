module

public import NHBandPoisson.GinibreGaussianClippedMean
public import NHBandPoisson.GinibreCyclicClippedGradient

/-! A sum of clipped local remainders has mean proportional to the number of sites. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NHBandPoisson

variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
local notation "V" => EuclideanSpace ℝ (J × K)
local notation "E" => EuclideanSpace ℝ (Fin 2 × K)
local notation "M" => Matrix (J × K) (J × K) ℝ

theorem abs_integral_ginibreAdjacentSumOn_le (I : Finset J) {v : ℝ≥0} {S : M}
    (hS : S.PosSemidef) (hCov : ((v:ℝ) • (1:M)-S).PosSemidef)
    (e : Equiv.Perm J) (he : ∀ i, e.symm i≠i)
    {T C : ℝ} (hT : 0<T) (hC : 0≤C) (P : E [×3]→L[ℝ] ℝ)
    {f : E → ℝ} (hf : Continuous f)
    (h4 : ∀ x, |f x-P (fun _ ↦ ginibreEuclideanClip T x)|≤C*‖ginibreEuclideanClip T x‖^4) :
    let μ := multivariateGaussian (0:V) S
    Integrable (ginibreAdjacentSumOn I e f) μ ∧
      |∫ x, ginibreAdjacentSumOn I e f x ∂μ|≤
        3*C*(Fintype.card (Fin 2 × K):ℝ)^2*(v:ℝ)^2*Fintype.card J := by
  intro μ
  let F (i : J) := f ∘ ginibreAdjacentCoordinateMap e i
  let d := (Fintype.card (Fin 2 × K):ℝ)
  have hLocal (i : J) : Integrable (F i) μ ∧
      |∫ x, F i x ∂μ|≤3*C*d^2*(v:ℝ)^2 := by
    let p := ginibreAdjacentCoordinateIndex (K:=K) e i
    let D := ginibreAdjacentCoordinateMap (K:=K) e i
    have hm : μ.map D=multivariateGaussian (0:E) (S.submatrix p p) :=
      multivariateGaussian_zero_map_ginibreAdjacentCoordinateMap hS e i
    have h := abs_integral_ginibreClippedCubicRemainder_le (hS.submatrix p)
      (posSemidef_ginibreAdjacentCovariance_sub hCov e i (he i)) hT hC P hf h4
    rw [← hm] at h
    exact ⟨h.1.comp_measurable D.continuous.measurable,
      (by
        change |∫ x, f (D x) ∂μ|≤_
        rw [← integral_map D.continuous.measurable.aemeasurable hf.aestronglyMeasurable]
        exact h.2)⟩
  refine ⟨integrable_finsetSum _ (fun i _ ↦ (hLocal i).1),?_⟩
  change |∫ x, ∑ i ∈ I, F i x ∂μ|≤3*C*d^2*(v:ℝ)^2*Fintype.card J
  rw [integral_finsetSum _ (fun i _ ↦ (hLocal i).1)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ (hLocal i).2).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm (I.card:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_univ I) (by positivity)

theorem abs_integral_ginibreAdjacentSum_le {v : ℝ≥0} {S : M}
    (hS : S.PosSemidef) (hCov : ((v:ℝ) • (1:M)-S).PosSemidef)
    (e : Equiv.Perm J) (he : ∀ i, e.symm i≠i)
    {T C : ℝ} (hT : 0<T) (hC : 0≤C) (P : E [×3]→L[ℝ] ℝ)
    {f : E → ℝ} (hf : Continuous f)
    (h4 : ∀ x, |f x-P (fun _ ↦ ginibreEuclideanClip T x)|≤C*‖ginibreEuclideanClip T x‖^4) :
    let μ := multivariateGaussian (0:V) S
    Integrable (ginibreAdjacentSum e f) μ ∧
      |∫ x, ginibreAdjacentSum e f x ∂μ|≤
        3*C*(Fintype.card (Fin 2 × K):ℝ)^2*(v:ℝ)^2*Fintype.card J := by
  exact abs_integral_ginibreAdjacentSumOn_le Finset.univ hS hCov e he hT hC P hf h4

end NHBandPoisson
