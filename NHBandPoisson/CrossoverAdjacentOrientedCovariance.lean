module

public import NHBandPoisson.CrossoverCubicWickCharge
public import NHBandPoisson.CrossoverAdjacentFrameGaussianLaw

/-! The bilinear covariance of adjacent oriented components pairs a
diagonal only with itself and a shear only with its own conjugate. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

local notation "C[" k "]" => GinibreHermitianComponent k
local notation "Z[" k "]" => EuclideanSpace ℝ (C[k] × Fin 2)

def crossoverOrientedComponentRealLabel {k : ℕ} (p : C[k]) (b : Fin 2) : C[k] :=
  match p with
  | .inl i => .inl i
  | .inr (.inl i) | .inr (.inr i) => .inr (if b = 0 then .inl i else .inr i)

def crossoverOrientedComponentRealWeight {k : ℕ} (p : C[k]) (b : Fin 2) : ℂ :=
  match p with
  | .inl _ => if b = 0 then 1 else 0
  | .inr (.inl _) => if b = 0 then (Real.sqrt 2 : ℂ) / 2 else Complex.I * ((Real.sqrt 2 : ℂ) / 2)
  | .inr (.inr _) => if b = 0 then (Real.sqrt 2 : ℂ) / 2 else -Complex.I * ((Real.sqrt 2 : ℂ) / 2)

def crossoverAdjacentOrientedReadout {k : ℕ} (a : Fin 2 × C[k]) (z : Z[k]) : ℂ :=
  crossoverFrameComplexComponent (ginibreHermitianTangentOfComponents (fun p ↦ z (p, a.1))) a.2

theorem crossoverAdjacentOrientedReadout_eq_real_sum {k : ℕ} (a : Fin 2 × C[k]) (z : Z[k]) :
    crossoverAdjacentOrientedReadout a z =
      ∑ b : Fin 2, crossoverOrientedComponentRealWeight a.2 b *
        (z (crossoverOrientedComponentRealLabel a.2 b, a.1) : ℂ) := by
  have h (x : ℝ) : x / Real.sqrt 2 = Real.sqrt 2 / 2 * x := by
    have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    field_simp
    rw [hs]
  rcases a with ⟨t, i | (p | p)⟩
  · simp [crossoverAdjacentOrientedReadout, crossoverFrameComplexComponent, ginibreHermitianTangentOfComponents,
      crossoverOrientedComponentRealLabel, crossoverOrientedComponentRealWeight]
  all_goals
    apply Complex.ext <;>
    simp [crossoverAdjacentOrientedReadout, crossoverFrameComplexComponent, ginibreHermitianTangentOfComponents,
      crossoverOrientedComponentRealLabel, crossoverOrientedComponentRealWeight, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, h]

theorem crossoverOriented_real_covariance_match {k : ℕ} (a b : C[k]) :
    (∑ r : Fin 2, ∑ s : Fin 2,
      crossoverOrientedComponentRealWeight a r * crossoverOrientedComponentRealWeight b s *
        (if crossoverOrientedComponentRealLabel a r = crossoverOrientedComponentRealLabel b s then 1 else 0)) =
      crossoverFrameComplexPairMatch a b := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases a with a | (a | a) <;> rcases b with b | (b | b)
  all_goals
    simp only [Fin.sum_univ_two, crossoverOrientedComponentRealLabel, crossoverOrientedComponentRealWeight,
      crossoverFrameComplexPairMatch, h10, ite_true, ite_false,
      Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl]
  all_goals
    first
    | solve | simp
    | by_cases hab : a = b
      · simp [hab]
        ring_nf
        norm_num [hs, Complex.I_sq]
      · simp [hab]

set_option maxHeartbeats 3000000 in
theorem integral_crossoverAdjacentOrientedReadout_mul {k : ℕ} {v c : ℝ}
    (hA : (crossoverAdjacentFrameCovariance C[k] v c).PosSemidef) (a b : Fin 2 × C[k]) :
    let A := crossoverAdjacentFrameCovariance C[k] v c
    (∫ z : Z[k], crossoverAdjacentOrientedReadout a z * crossoverAdjacentOrientedReadout b z
      ∂multivariateGaussian 0 A) =
      crossoverFrameComplexPairCovariance (crossoverAdjacentCovarianceMatrix v c) a b := by
  intro A
  let μ := multivariateGaussian (0 : Z[k]) A
  let i (a : Fin 2 × C[k]) (r : Fin 2) := (crossoverOrientedComponentRealLabel a.2 r, a.1)
  let B (a : Fin 2 × C[k]) := crossoverOrientedComponentRealWeight a.2
  let P (r s : Fin 2) (z : Z[k]) := B a r * B b s * ((z (i a r) * z (i b s) : ℝ) : ℂ)
  have hP (z : Z[k]) :
      crossoverAdjacentOrientedReadout a z * crossoverAdjacentOrientedReadout b z =
        ∑ r, ∑ s, P r s z := by
    rw [crossoverAdjacentOrientedReadout_eq_real_sum, crossoverAdjacentOrientedReadout_eq_real_sum,
      Finset.sum_mul]
    simp only [Finset.mul_sum, P, B, i, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ mul_mul_mul_comm _ _ _ _
  have hI (r s : Fin 2) : Integrable (P r s) μ := by
    have h : MemLp (fun z : Z[k] ↦ z (i a r) * z (i b s)) 1 μ :=
      (memLp_multivariateGaussian_coordinate A (i a r)).mul (memLp_multivariateGaussian_coordinate A (i b s))
    exact (Complex.ofRealCLM.integrable_comp (h.integrable le_rfl)).const_mul _
  have hC (r s : Fin 2) : (∫ z, P r s z ∂μ) =
      B a r * B b s * (A (i a r) (i b s) : ℂ) := by
    have h := covariance_eval_multivariateGaussian (μ := (0 : Z[k])) hA (i a r) (i b s)
    rw [covariance_eq_sub (memLp_multivariateGaussian_coordinate A (i a r))
      (memLp_multivariateGaussian_coordinate A (i b s)), integral_multivariateGaussian_coordinate,
      zero_mul, sub_zero] at h
    rw [show (fun z ↦ P r s z) = fun z ↦ B a r * B b s * ((z (i a r) * z (i b s) : ℝ) : ℂ) from rfl,
      integral_const_mul, integral_complex_ofReal]
    exact congrArg (fun x : ℝ ↦ B a r * B b s * (x : ℂ)) h
  change (∫ z : Z[k], _ ∂μ) = _
  simp only [hP, integral_finsetSum _ (fun r _ ↦ integrable_finsetSum _ (fun s _ ↦ hI r s)),
    integral_finsetSum _ (fun s _ ↦ hI _ s), hC]
  let V : ℂ := crossoverAdjacentCovarianceMatrix v c a.1 b.1
  have hEntry (r s : Fin 2) :
      B a r * B b s * (A (i a r) (i b s) : ℂ) =
      V * (B a r * B b s * (if (i a r).1 = (i b s).1 then 1 else 0)) := by
    change B a r * B b s *
      ((if (i a r).1 = (i b s).1 then crossoverAdjacentCovarianceMatrix v c a.1 b.1 else 0 : ℝ) : ℂ)
      = _
    by_cases h : (i a r).1 = (i b s).1
    · simp only [h, ite_true, mul_one, V]
      ring
    · simp [h]
  simp only [hEntry, ← Finset.mul_sum]
  exact congrArg (fun t ↦ V * t) (crossoverOriented_real_covariance_match a.2 b.2)

end NHBandPoisson
