module

public import NHBandPoisson.CrossoverConeSpectralMetric

/-! The angular coordinates of the cone metric give the squared
hyperbolic Weyl denominator as their volume density. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

/-- Each strictly upper triangular pair carries two real angular coordinates. -/
abbrev CrossoverConeAngularIndex (k : ℕ) :=
  (Σ i : Fin k, {j : Fin k // i < j}) × Fin 2

def crossoverConeAngularCoefficient {k : ℕ} (x : Fin k → ℝ)
    (p : CrossoverConeAngularIndex k) : ℝ :=
  (2 * Real.sinh ((x p.1.2 - x p.1.1) / 2)) ^ 2

def crossoverConeAngularCoordinates {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (p : CrossoverConeAngularIndex k) : ℝ :=
  Real.sqrt 2 * (![ (A p.1.1 p.1.2).re, (A p.1.1 p.1.2).im ] : Fin 2 → ℝ) p.2

theorem sum_crossoverConeAngularMetric {k : ℕ} (x : Fin k → ℝ)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : Aᴴ = -A) :
    (∑ i, ∑ j, 4 * (Real.sinh ((x j - x i) / 2)) ^ 2 * Complex.normSq (A i j)) =
      ∑ p, crossoverConeAngularCoefficient x p * crossoverConeAngularCoordinates A p ^ 2 := by
  let b (i j : Fin k) := 4 * (Real.sinh ((x j - x i) / 2)) ^ 2 * Complex.normSq (A i j)
  have hSymm (i j : Fin k) : b i j = b j i := by
    have h : conj (A i j) = -A j i := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ ↦ M j i) hA
    have hNorm : Complex.normSq (A i j) = Complex.normSq (A j i) := by
      simpa only [Complex.normSq_conj, Complex.normSq_neg] using congrArg Complex.normSq h
    change 4 * (Real.sinh ((x j - x i) / 2)) ^ 2 * Complex.normSq (A i j) = _
    rw [hNorm, show (x j - x i) / 2 = -((x i - x j) / 2) by ring, Real.sinh_neg, neg_sq]
  let c (i j : Fin k) := if i < j then b i j else 0
  have hSplit (i j : Fin k) : b i j = c i j + c j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [c, ite_eq_left hij, ite_eq_right (not_lt_of_ge hij.le), add_zero]
    · simp [c, b]
    · simp only [c, ite_eq_left hji, ite_eq_right (not_lt_of_ge hji.le), zero_add, hSymm i j]
  have hSwap : (∑ i, ∑ j, c j i) = ∑ i, ∑ j, c i j := Finset.sum_comm
  change (∑ i, ∑ j, b i j) = _
  conv_lhs => simp only [hSplit, Finset.sum_add_distrib, hSwap]
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  simp only [c, ← Finset.sum_filter]
  have hSubtype (i : Fin k) :
      (∑ j : {j : Fin k // i < j}, 2 * b i j) =
        ∑ j ∈ Finset.univ.filter (i < ·), 2 * b i j := by
    exact (Finset.sum_subtype (Finset.univ.filter (i < ·)) (fun j ↦ by simp)
      (fun j ↦ 2 * b i j)).symm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  simp_rw [← two_mul]
  rw [← hSubtype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [crossoverConeAngularCoefficient, crossoverConeAngularCoordinates, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), b, Complex.normSq_apply]
  ring

theorem trace_crossoverConeSpectralTangent_angularCoordinates {k : ℕ} (x u : Fin k → ℝ)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : Aᴴ = -A) :
    let P := crossoverConeSpectralPoint x
    let V := crossoverConeSpectralTangent x u A
    Matrix.trace ((P⁻¹ * V) * (P⁻¹ * V)) =
      ((∑ i, (u i) ^ 2) +
        (∑ p, crossoverConeAngularCoefficient x p * crossoverConeAngularCoordinates A p ^ 2) : ℝ) := by
  intro P V
  rw [trace_crossoverConeSpectralTangent_metric x u A hA, sum_crossoverConeAngularMetric x A hA]

theorem det_crossoverConeAngularMetric {k : ℕ} (x : Fin k → ℝ) :
    (Matrix.diagonal (crossoverConeAngularCoefficient x)).det = (crossoverConeWeylDenominator x) ^ 4 := by
  rw [Matrix.det_diagonal, Fintype.prod_prod_type, Fintype.prod_sigma,
    crossoverConeWeylDenominator_eq_sinh_prod]
  simp only [crossoverConeAngularCoefficient, Fin.prod_univ_two, ← pow_add]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_pow]
  exact (Finset.prod_subtype (Finset.Ioi i) (fun _ ↦ Finset.mem_Ioi)
    (fun j : Fin k ↦ (2 * Real.sinh ((x j - x i) / 2)) ^ 4)).symm

theorem sqrt_det_crossoverConeAngularMetric {k : ℕ} (x : Fin k → ℝ) :
    Real.sqrt (Matrix.diagonal (crossoverConeAngularCoefficient x)).det =
      (crossoverConeWeylDenominator x) ^ 2 := by
  rw [det_crossoverConeAngularMetric, show (4 : ℕ) = 2 * 2 by decide, pow_mul,
    Real.sqrt_sq (sq_nonneg _)]

end NHBandPoisson
