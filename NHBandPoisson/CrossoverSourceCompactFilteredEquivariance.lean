module

public import NHBandPoisson.CrossoverSourceCompactFilteredBlockMoments
public import NHBandPoisson.CrossoverSourceCompactEquivariantBlockMean
public import NHBandPoisson.CrossoverCompactVariationScaling

/-! The actual retained inverse-filter block commutes with simultaneous
unitary conjugation of the clipped spectral heat logarithms. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => (Fin k × Fin k → ℝ)

theorem measurable_crossoverSourceCompactFilteredFreeBlock {k K : ℕ} (t a b : ℝ)
    (ζ : G[k] → M[k]) (hζ : Measurable ζ) :
    Measurable (fun x : Fin (K + 1) → G[k] ↦
      Matrix.of (crossoverSourceCompactFilteredBlockScore k K a b
        (crossoverCompactStandardizedLog ζ t ∘ x))) := by
  have hy : Measurable (fun x : Fin (K + 1) → G[k] ↦ crossoverCompactStandardizedLog ζ t ∘ x) :=
    measurable_pi_iff.mpr fun _ ↦ (measurable_crossoverCompactStandardizedLog ζ hζ t).comp (measurable_pi_apply _)
  have h := (continuous_crossoverSourceCompactFilteredBlockScore k K a b).measurable.comp hy
  exact h

set_option maxHeartbeats 2300000 in
theorem crossoverSourceCompactFilteredFreeBlock_conj {k K : ℕ} {t : ℝ} (ht : 0 < t)
    (a b : ℝ) (ζ : G[k] → M[k]) (hHerm : ∀ u, (ζ u).IsHermitian)
    (hConj : ∀ u v, ζ (u * v * u⁻¹) = u.val * ζ v * u.valᴴ)
    (u : G[k]) (x : Fin (K + 1) → G[k]) :
    let y := crossoverCompactStandardizedLog ζ t
    let F (z : Fin (K + 1) → G[k]) := Matrix.of (crossoverSourceCompactFilteredBlockScore k K a b (y ∘ z))
    F (fun i ↦ u * x i * u⁻¹) = u.val * F x * u.valᴴ := by
  intro y F
  let P := crossoverCompactFrobeniusCoordinates k
  let z (v : G[k]) := (Real.sqrt t)⁻¹ • ζ v
  have hP (v : G[k]) : P (y v) = z v := by
    have h := crossoverCompactFrobeniusCoordinates_standardizedLog_smul ht ζ hHerm v
    change Real.sqrt t • P (y v) = ζ v at h
    calc
      _ = (Real.sqrt t)⁻¹ • (Real.sqrt t • P (y v)) := by
        rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr ht).ne', one_smul]
      _ = _ := by rw [h]
  have hZ (v : G[k]) : z (u * v * u⁻¹) = u.val * z v * u.valᴴ := by
    simp only [z, hConj, Matrix.mul_smul, Matrix.smul_mul]
  have hSum (e : Fin K → Fin (K + 1)) :
      P (∑ j : Fin K, (b * a^j.val) • y (u * x (e j) * u⁻¹)) =
        u.val * P (∑ j : Fin K, (b * a^j.val) • y (x (e j))) * u.valᴴ := by
    simp only [map_sum, map_smul, hP, hZ, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  change crossoverSourceAngularInverseQuadratic _ _ =
    u.val * crossoverSourceAngularInverseQuadratic _ _ * u.valᴴ
  simp only [crossoverSourceCompactFilteredBlockPair, Function.comp_apply]
  rw [hSum, hSum, crossoverSourceAngularInverseQuadratic_conj]

end NHBandPoisson
