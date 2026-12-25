module

public import NHBandPoisson.KernelPrefactorDrift
public import Mathlib.Analysis.Calculus.MeanValue

/-! On profiles near flatness, the finite translation of the kernel
prefactor has bulk coefficient one half and an arbitrary relative tolerance. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace NHBandPoisson

theorem kernelReferencePrefactor_flatTranslation (δ ε : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 < ε) :
    ∃ R > (0 : ℝ), R ≤ 1 / 2 ∧ ∃ C ≥ (0 : ℝ), ∃ W₀ : ℕ,
      ∀ k ≥ W₀, ∀ (hk : 0 < k) (z : ℂ), ‖z‖ ^ 2 ≤ 1 - δ →
      ∀ (m : ℕ) (y : Fin (m + 1) → ℝ), (∀ i, |y i| ≤ R) →
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R,
      |Real.log (kernelReferencePrefactor k hk z (fun i ↦ y i + t) θ) -
        Real.log (kernelReferencePrefactor k hk z (fun i ↦ y i + s) θ) -
        (((m + 1 : ℕ) : ℝ) / 2) * (t - s)| ≤
        (ε * ((m + 1 : ℕ) : ℝ) + C) * |t - s| := by
  obtain ⟨η, hη, C, hC, B, _hB, W₀, hDrift⟩ :=
    kernelReferencePrefactor_bulkDrift_of_tolerance δ 1 ε hδ hδ' zero_le_one hε
  let R := min (1 / 2 : ℝ) (η / 2)
  have hR : 0 < R := lt_min (by norm_num) (half_pos hη)
  have hR₁ : R ≤ 1 / 2 := min_le_left _ _
  have hRη : R ≤ η / 2 := min_le_right _ _
  refine ⟨R, hR, hR₁, C, hC, W₀, ?_⟩
  intro k hW hk z hz m y hy θ hθ s hs t ht
  let M : ℝ := (m + 1 : ℕ)
  let g (u : ℝ) := Real.log (kernelReferencePrefactor k hk z (fun i ↦ y i + u) θ)
  let F (u : ℝ) := g u - (M / 2) * u
  have hF (u : ℝ) (hu : u ∈ Icc (-R) R) :
      ∃ a, HasDerivAt F a u ∧ |a| ≤ ε * M + C := by
    let y' (i : Fin (m + 1)) := y i + u
    have hBound (i : Fin (m + 1)) : |y' i| ≤ 2 * R := by
      have h := (abs_add_le (y i) u).trans (add_le_add (hy i) (abs_le.mpr hu))
      simpa only [y', two_mul] using h
    have hB (i : Fin (m + 1)) : |y' i| ≤ 1 := (hBound i).trans (by linarith only [hR₁])
    have hCount : kernelLargeIncrementCount η y' = 0 := by
      unfold kernelLargeIncrementCount
      apply Finset.sum_eq_zero
      intro i _
      rw [ite_eq_right (not_lt.mpr ((hBound i).trans (by linarith only [hRη])))]
    obtain ⟨a, ha, ha'⟩ := hDrift k hW hk z hz m y' hB θ hθ.1 hθ.2
    rw [hCount, mul_zero, add_zero] at ha'
    have ha₀ : HasDerivAt (fun t : ℝ ↦ Real.log
        (kernelReferencePrefactor k hk z (fun i ↦ y' i + t) θ)) a (u - u) := by
      simpa only [sub_self] using ha
    have hG : HasDerivAt g a u := by
      convert ha₀.comp_sub_const u u using 1
      funext t
      unfold g
      congr 2
      funext i
      unfold y'
      ring
    exact ⟨a - M / 2, hG.fun_sub (((hasDerivAt_id u).const_mul (M / 2)).congr_deriv (mul_one _)), ha'⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu ↦ ((hF u hu).choose_spec.1).differentiableAt)
    (fun u hu ↦ by
      rw [(hF u hu).choose_spec.1.deriv, Real.norm_eq_abs]
      exact (hF u hu).choose_spec.2) (convex_Icc _ _) hs ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have he : F t - F s = g t - g s - (M / 2) * (t - s) := by unfold F; ring
  rw [he] at h
  exact h

end NHBandPoisson
