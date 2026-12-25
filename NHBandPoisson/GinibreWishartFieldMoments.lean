module

public import NHBandPoisson.GinibreWishartPolynomialIntegrable
public import NHBandPoisson.GinibreWishartQuadraticMoments

/-! Polynomial moments of the full Wishart field. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ} {J : Type*} [Fintype J] [Nonempty J]

local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem integrable_ginibreScaledWishartField_one_add_norm_pow (w : ℝ≥0) (hw : 0<w) (r : ℕ) (hk : 0<k) (hr : k≤r)
    (p : ℕ) :
    Integrable (fun R : J→M ↦ (1+‖R‖)^p)
      (Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (w:ℝ) r k)) := by
  let μ := ginibreScaledWishartLaw (w:ℝ) r k
  let f (A : M) : ℝ := (1+‖A‖)^p
  have hf : Continuous f := (continuous_const.add continuous_norm).pow p
  have hI : Integrable f μ := by
    have h := integrable_ginibreScaledWishartLaw_of_norm_le hk hr w hw (fun A : M ↦ (f A:ℂ))
      (Complex.continuous_ofReal.measurable.comp hf.measurable) p (by norm_num : (0:ℝ)≤1)
      (fun A ↦ by rw [Complex.norm_real,Real.norm_of_nonneg (by unfold f; positivity),one_mul])
    exact h.re
  let g (r : J→M) : ℝ := ∑ i : J,f (r i)
  have hg : Integrable g (Measure.pi (fun _ : J ↦ μ)) := by
    let : IsProbabilityMeasure μ := by
      unfold μ ginibreScaledWishartLaw
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_const_smul (w:ℝ)⁻¹).aemeasurable).mpr inferInstance
    exact integrable_finsetSum _ fun i _ ↦ (integrable_map_measure hf.measurable.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp ((measurePreserving_eval (μ:=fun _ : J ↦ μ) i).map_eq.symm ▸ hI)
  have hMeas : Measurable (fun R : J→M ↦ (1+‖R‖)^p) := by
    change Measurable (fun R : J→Fin k→Fin k→ℂ ↦ (1+‖R‖)^p)
    exact ((continuous_const.add continuous_norm).pow p).measurable
  refine hg.mono' hMeas.aestronglyMeasurable (.of_forall ?_)
  intro r
  rw [Real.norm_of_nonneg (by positivity)]
  obtain ⟨i,hi,hMax⟩ := Finset.exists_max_image (Finset.univ : Finset J) (fun i ↦ ‖r i‖)
    Finset.univ_nonempty
  have hr := (pi_norm_le_iff_of_nonneg (norm_nonneg (r i))).mpr
    (fun j ↦ hMax j (Finset.mem_univ _))
  exact (pow_le_pow_left₀ (by positivity) (add_le_add_right hr 1) p).trans
    (Finset.single_le_sum (f:=fun j ↦ f (r j)) (fun _ _ ↦ by unfold f; positivity) hi)

theorem integrable_ginibreWishartField_one_add_norm_pow (W : ℕ) (hk : 0<k) (hW : k≤W)
    (p : ℕ) :
    Integrable (fun r : J→M ↦ (1+‖r‖)^p)
      (Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k)) := by
  have h := integrable_ginibreScaledWishartField_one_add_norm_pow (W:ℝ≥0)
    (Nat.cast_pos.mpr (hk.trans_le hW)) W hk hW (J:=J) p
  simpa only [NNReal.coe_natCast] using h

end NHBandPoisson
