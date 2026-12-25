module

public import NHBandPoisson.CrossoverConeRadialHeatTangent

/-! The reciprocal hyperbolic Weyl factor is a bounded positive tilt.
After the Gaussian rescaling it removes the extra factor in the
identity heat law exactly. -/

public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "V[" k "]" => Fin k → ℝ

theorem one_le_crossoverNormalizedSinh (x : ℝ) : 1 ≤ crossoverNormalizedSinh x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · apply (mul_le_mul_left_of_neg h).mp
    rw [mul_one,mul_crossoverNormalizedSinh]
    have h' := Real.sinh_le_self_iff.mpr (div_nonpos_of_nonpos_of_nonneg h.le (by norm_num : 0 ≤ (2:ℝ)))
    linarith
  · simp only [crossoverNormalizedSinh_zero,le_refl]
  · apply (mul_le_mul_iff_of_pos_left h).mp
    rw [mul_one,mul_crossoverNormalizedSinh]
    have h' := Real.self_le_sinh_iff.mpr (div_nonneg h.le (by norm_num : 0 ≤ (2:ℝ)))
    linarith

theorem one_le_crossoverConeWeylRatio {k : ℕ} (x : V[k]) : 1 ≤ crossoverConeWeylRatio x := by
  unfold crossoverConeWeylRatio
  apply Finset.one_le_prod₀
  intro i _
  apply Finset.one_le_prod₀
  exact fun j _ ↦ one_le_crossoverNormalizedSinh _

def crossoverConeReciprocalWeylTilt {k : ℕ} (x : V[k]) : ℝ≥0∞ :=
  ENNReal.ofReal ((crossoverConeWeylRatio x)⁻¹)

theorem measurable_crossoverConeReciprocalWeylTilt (k : ℕ) :
    Measurable (crossoverConeReciprocalWeylTilt (k := k)) :=
  (continuous_crossoverConeWeylRatio k).measurable.inv.ennreal_ofReal

theorem crossoverConeReciprocalWeylTilt_pos {k : ℕ} (x : V[k]) :
    0 < crossoverConeReciprocalWeylTilt x :=
  ENNReal.ofReal_pos.mpr (inv_pos.mpr (crossoverConeWeylRatio_pos x))

theorem crossoverConeReciprocalWeylTilt_toReal {k : ℕ} (x : V[k]) :
    (crossoverConeReciprocalWeylTilt x).toReal = (crossoverConeWeylRatio x)⁻¹ :=
  ENNReal.toReal_ofReal (inv_nonneg.mpr (crossoverConeWeylRatio_pos x).le)

theorem crossoverConeReciprocalWeylTilt_le_one {k : ℕ} (x : V[k]) :
    crossoverConeReciprocalWeylTilt x ≤ 1 := by
  unfold crossoverConeReciprocalWeylTilt
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_crossoverConeWeylRatio x))

theorem withDensity_crossoverConeIdentityRadialHeatLaw_reciprocal_scaled {k : ℕ} {T : ℝ}
    (hT : 0<T) :
    (((crossoverConeIdentityRadialHeatLaw (k := k) hT : Measure V[k]).map
      (fun y i ↦ (Real.sqrt T)⁻¹*y i)).withDensity
      (fun x ↦ crossoverConeReciprocalWeylTilt (fun i ↦ Real.sqrt T*x i))) =
      ENNReal.ofReal (Real.exp (-T*ginibreWeylZeroEnergy k/2)) •
        ginibreWeylGaussianLaw k := by
  rw [map_crossoverConeIdentityRadialHeatLaw_tangent hT]
  let f (x : V[k]) := ENNReal.ofReal (crossoverConeRadialHeatTangentTilt T x)
  let g (x : V[k]) := crossoverConeReciprocalWeylTilt (fun i ↦ Real.sqrt T*x i)
  have hf : Measurable f := ((continuous_crossoverConeRadialHeatTangentTilt k).comp
    (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  have hg : Measurable g := (measurable_crossoverConeReciprocalWeylTilt k).comp
    (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).const_mul _)
  change ((ginibreWeylGaussianLaw k).withDensity f).withDensity g = _
  rw [← withDensity_mul _ hf hg]
  have h : f*g = fun _ ↦ ENNReal.ofReal (Real.exp (-T*ginibreWeylZeroEnergy k/2)) := by
    funext x
    let R := crossoverConeWeylRatio (fun i : Fin k ↦ Real.sqrt T*x i)
    let C := Real.exp (-T*ginibreWeylZeroEnergy k/2)
    have hR : 0 < R := crossoverConeWeylRatio_pos _
    change ENNReal.ofReal (C*R)*ENNReal.ofReal R⁻¹ = ENNReal.ofReal C
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) hR.le),mul_assoc,
      mul_inv_cancel₀ hR.ne',mul_one]
  rw [h,withDensity_const]

end NHBandPoisson
