module

public import NHBandPoisson.CrossoverCholeskyRightVolume
public import NHBandPoisson.CrossoverCholeskyMetric
public import Mathlib.MeasureTheory.Group.Prod

/-! Right multiplication by a shear translates one normalized
Cholesky row. The diagonal flows have the Weyl drift read from the
left-invariant volume in orthonormal coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

theorem crossoverCholeskyRightShear_normalizedRow {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : IsUnit A.det)
    (S V : Matrix (Fin 1) (Fin k) ℂ) (d : ℂ) :
    Matrix.fromBlocks A 0 (S*A) (d • (1:Matrix (Fin 1) (Fin 1) ℂ)) *
        Matrix.fromBlocks 1 0 V 1 =
      Matrix.fromBlocks A 0 ((S+d • (V*A⁻¹))*A) (d • (1:Matrix (Fin 1) (Fin 1) ℂ)) := by
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,Matrix.add_mul,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hA]

theorem measurePreserving_crossoverConditionalRowTranslation
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    [AddGroup V] [MeasurableAdd₂ V]
    (μ : Measure Ω) (ν : Measure V) [SFinite μ] [SFinite ν] [ν.IsAddRightInvariant]
    (v : Ω→V) (hv : Measurable v) :
    MeasurePreserving (fun p : Ω×V ↦ (p.1,p.2+v p.1)) (μ.prod ν) (μ.prod ν) :=
  (MeasurePreserving.id μ).skew_product (measurable_snd.add (hv.comp measurable_fst))
    (Filter.Eventually.of_forall fun x ↦ map_add_right_eq_self ν (v x))

theorem crossoverCholeskyRightOrthonormalDiagonal_volume_ratio {k : ℕ}
    (x : Fin k→ℝ) (i : Fin k) (t : ℝ) :
    let y := Pi.single i (t/2)
    (crossoverCholeskyRightDiagonalChart y).det*crossoverCholeskyLogVolume (x+y)/
      crossoverCholeskyLogVolume x =
      Real.exp ((2*(ginibreWeylFrequencyCenter k-(i.val:ℝ)))*t) := by
  intro y
  rw [crossoverCholeskyLogVolume_right_diagonal_ratio,det_crossoverCholeskyAdjointDiagonal]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp only [y,Pi.neg_apply,Pi.single_eq_same]
    ring
  · intro j _ hj
    simp only [y,Pi.neg_apply,Pi.single_eq_of_ne hj,neg_zero,mul_zero]
  · simp

theorem hasDerivAt_log_crossoverCholeskyRightOrthonormalDiagonal_volume_ratio {k : ℕ}
    (x : Fin k→ℝ) (i : Fin k) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦
      let y := Pi.single i (r/2)
      Real.log ((crossoverCholeskyRightDiagonalChart y).det*crossoverCholeskyLogVolume (x+y)/
        crossoverCholeskyLogVolume x))
      (2*(ginibreWeylFrequencyCenter k-(i.val:ℝ))) t := by
  simp only [crossoverCholeskyRightOrthonormalDiagonal_volume_ratio,Real.log_exp]
  simpa only [id_eq,mul_one] using
    (hasDerivAt_id t).const_mul (2*(ginibreWeylFrequencyCenter k-(i.val:ℝ)))

theorem crossoverCholeskyRightDiagonal_drift {k : ℕ} (x : Fin k→ℝ) (i : Fin k) :
    let J (r : ℝ) :=
      let y := Pi.single i (r/2)
      Real.log ((crossoverCholeskyRightDiagonalChart y).det*crossoverCholeskyLogVolume (x+y)/
        crossoverCholeskyLogVolume x)
    (1/2:ℝ)*(deriv J 0)*(1/2:ℝ)=((k:ℝ)-1-2*(i.val:ℝ))/4 := by
  intro J
  rw [(hasDerivAt_log_crossoverCholeskyRightOrthonormalDiagonal_volume_ratio x i 0).deriv]
  unfold ginibreWeylFrequencyCenter
  ring

end NHBandPoisson
