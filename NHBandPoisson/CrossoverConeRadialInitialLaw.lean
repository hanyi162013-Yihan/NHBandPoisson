module

public import NHBandPoisson.CrossoverConeRadialGaussianExpansion
public import NHBandPoisson.CrossoverGaussianProductInitial

/-! As time decreases to zero the radial density starts from the
uniform permutation law on the input logarithms. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem sum_crossoverConeWeylGaussianCoefficient_right {k : ℕ} {x : Fin k → ℝ}
    (hx : crossoverConeWeylDenominator x ≠ 0) (σ : Equiv.Perm (Fin k)) :
    (∑ π, crossoverConeWeylGaussianCoefficient x σ π) = (k.factorial : ℝ)⁻¹ := by
  let c (π : Equiv.Perm (Fin k)) : ℝ := (↑(Equiv.Perm.sign π) : ℤ)
  let D : ℝ := (k.factorial : ℝ) * crossoverConeWeylDenominator x
  let z (i : Fin k) := x (σ i)
  let B := Matrix.of fun i j : Fin k ↦ Real.exp (crossoverConeWeylFrequency i * x j)
  have hExpand : crossoverConeWeylDenominator z =
      ∑ π, c π * Real.exp (∑ i, crossoverConeWeylFrequency (π i) * z i) := by
    unfold crossoverConeWeylDenominator
    simp only [Matrix.det_apply', Matrix.of_apply, ← Real.exp_sum, c, crossoverConeWeylFrequency]
  have hDet : crossoverConeWeylDenominator z = c σ * crossoverConeWeylDenominator x := by
    change (B.submatrix id σ).det = c σ * B.det
    exact Matrix.det_permute' σ B
  have hSign : c σ * c σ = 1 := by
    have hUnit : IsUnit (↑(Equiv.Perm.sign σ) : ℤ) := (Equiv.Perm.sign σ).isUnit
    rcases Int.isUnit_iff.mp hUnit with h | h <;> norm_num [c, h]
  calc
    _ = (c σ / D) *
        ∑ π, c π * Real.exp (∑ i, crossoverConeWeylFrequency (π i) * z i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      change c σ * c π * Real.exp (∑ i, crossoverConeWeylFrequency (π i) * z i) / D =
        c σ / D * (c π * Real.exp (∑ i, crossoverConeWeylFrequency (π i) * z i))
      ring
    _ = _ := by
      rw [← hExpand, hDet, div_mul_eq_mul_div, ← mul_assoc, hSign, one_mul]
      unfold D
      field_simp [hx, Nat.factorial_ne_zero]

theorem tendsto_integral_crossoverConeWeylRadialDensity_initial {k : ℕ} {x : Fin k → ℝ}
    (hx : crossoverConeWeylDenominator x ≠ 0) (f : BoundedContinuousFunction (Fin k → ℝ) ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ y, crossoverConeWeylRadialDensity t x y * f y
        ∂Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ)))
      (𝓝[Set.Ioi 0] 0)
      (𝓝 ((k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), f (x ∘ σ))) := by
  let ν := Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))
  let c := crossoverConeWeylGaussianCoefficient x
  let r (π : Equiv.Perm (Fin k)) (i : Fin k) := crossoverConeWeylFrequency (π i)
  let m (σ : Equiv.Perm (Fin k)) (i : Fin k) := x (σ i)
  let u (t : ℝ) (σ π : Equiv.Perm (Fin k)) := Measure.pi (fun i ↦ gaussianReal (m σ i + t * r π i) t.toNNReal)
  have hTerm (σ π : Equiv.Perm (Fin k)) :
      Tendsto (fun t : ℝ ↦ c σ π * ∫ y, f y ∂u t σ π)
        (𝓝[Set.Ioi 0] 0) (𝓝 (c σ π * f (m σ))) :=
    (tendsto_integral_crossoverGaussianProduct_affine (m σ) (r π) f).const_mul _
  have hTotal : Tendsto (fun t : ℝ ↦ ∑ σ, ∑ π, c σ π * ∫ y, f y ∂u t σ π)
      (𝓝[Set.Ioi 0] 0) (𝓝 (∑ σ, ∑ π, c σ π * f (m σ))) :=
    tendsto_finsetSum _ fun σ _ ↦ tendsto_finsetSum _ fun π _ ↦ hTerm σ π
  have hLim : (∑ σ, ∑ π, c σ π * f (m σ)) =
      (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), f (x ∘ σ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.sum_mul, sum_crossoverConeWeylGaussianCoefficient_right hx]
    rfl
  rw [hLim] at hTotal
  refine hTotal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hT : 0 < t := ht
  let g (σ π : Equiv.Perm (Fin k)) (y : Fin k → ℝ) :=
    (∏ i, gaussianPDFReal (m σ i + t * r π i) t.toNNReal (y i)) * f y
  have hG (σ π : Equiv.Perm (Fin k)) :
      Integrable (g σ π) ν ∧ (∫ y, g σ π y ∂ν) = ∫ y, f y ∂u t σ π :=
    crossoverGaussianProduct_integral hT (fun i ↦ m σ i + t * r π i) f
  have hReadout (y : Fin k → ℝ) : crossoverConeWeylRadialDensity t x y * f y =
      ∑ σ, ∑ π, c σ π * g σ π y := by
    rw [crossoverConeWeylRadialDensity_eq_gaussianExpansion hT, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun π _ ↦ mul_assoc _ _ _
  show _ = ∫ y, crossoverConeWeylRadialDensity t x y * f y ∂ν
  simp_rw [hReadout]
  rw [integral_finsetSum _ (fun σ _ ↦ integrable_finsetSum _ fun π _ ↦ (hG σ π).1.const_mul _)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_finsetSum _ (fun π _ ↦ (hG σ π).1.const_mul _)]
  exact Finset.sum_congr rfl fun π _ ↦ by rw [integral_const_mul, (hG σ π).2]

theorem tendsto_integral_crossoverConeWeylRadialDensity_initial_symmetric {k : ℕ}
    {x : Fin k → ℝ} (hx : StrictMono x) (f : BoundedContinuousFunction (Fin k → ℝ) ℝ)
    (hf : ∀ (y : Fin k → ℝ) (σ : Equiv.Perm (Fin k)), f (y ∘ σ) = f y) :
    Tendsto (fun t : ℝ ↦ ∫ y, crossoverConeWeylRadialDensity t x y * f y
        ∂Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ)))
      (𝓝[Set.Ioi 0] 0) (𝓝 (f x)) := by
  have h := tendsto_integral_crossoverConeWeylRadialDensity_initial
    (crossoverConeWeylDenominator_pos hx).ne' f
  simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul] at h
  exact h

end NHBandPoisson
