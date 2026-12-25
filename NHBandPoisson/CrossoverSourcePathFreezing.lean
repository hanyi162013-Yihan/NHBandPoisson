module

public import NHBandPoisson.CrossoverSourceGaussianConjugatedLimit
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Tightness of continuous invertible frame paths supplies the
bounded deterministic-cell approximations used in the source limit. -/

@[expose] public noncomputable section

open Matrix Filter Set MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "Path" => C(unitInterval, M)

set_option maxHeartbeats 1800000 in
theorem exists_crossoverSource_mesh_of_tight_invertible_paths
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) (L : ℕ → ℕ)
    (u : ∀ j, Ω j → Path) (s : ∀ j, Fin (L j) → unitInterval)
    (hTight : ∀ p > (0 : ℝ), ∃ K : Set Path, IsCompact K ∧
      (∀ f ∈ K, ∀ t, IsUnit (f t)) ∧
      ∀ᶠ j in atTop, (μ j).real {x | u j x ∉ K} ≤ p) :
    ∀ p > (0 : ℝ), ∃ B ≥ 0, ∀ η > (0 : ℝ), ∃ m : ℕ,
      ∃ (cell : ∀ j, Fin (L j) → Fin m) (G : ∀ j, Ω j → Fin m → M) (Bad : ∀ j, Set (Ω j)),
      ∀ᶠ j in atTop, (μ j).real (Bad j) ≤ p ∧
        ∀ x ∉ Bad j,
          (∀ i, IsUnit (u j x (s j i)) ∧ ‖u j x (s j i)‖ ≤ B ∧ ‖(u j x (s j i))⁻¹‖ ≤ B) ∧
          (∀ t, IsUnit (G j x t) ∧ ‖G j x t‖ ≤ B ∧ ‖(G j x t)⁻¹‖ ≤ B) ∧
          ∀ i, ‖u j x (s j i) - G j x (cell j i)‖ ≤ η := by
  intro p hp
  obtain ⟨K, hK, hUnit, hProb⟩ := hTight p hp
  let S : Set (Path × unitInterval) := K ×ˢ univ
  let V (a : Path × unitInterval) := a.1 a.2
  have hS : IsCompact S := hK.prod isCompact_univ
  have hV : Continuous V := continuous_eval
  let N (a : Path × unitInterval) := max ‖V a‖ ‖(V a)⁻¹‖
  have hInv : ContinuousOn (fun a ↦ (V a)⁻¹) S := by
    intro z hz
    have hDet : IsUnit (V z).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hUnit z.1 hz.1 z.2)
    have hCont : ContinuousAt (fun A : M ↦ A⁻¹) (V z) := by
      apply continuousAt_matrix_inv
      rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hDet.ne_zero
    exact (hCont.comp hV.continuousAt).continuousWithinAt
  have hN : ContinuousOn N S :=
    continuous_max.comp_continuousOn (hV.continuousOn.norm.prodMk hInv.norm)
  obtain ⟨b, hb⟩ := (hS.image_of_continuousOn hN).bddAbove
  let B := max b 0
  refine ⟨B, le_max_right _ _, ?_⟩
  intro η hη
  obtain ⟨δ, hδ, hClose⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous hV.continuousOn) η hη
  obtain ⟨R, hR, hCover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ.totallyBounded : TotallyBounded (univ : Set unitInterval)) δ hδ
  let := hR.fintype
  let m := Fintype.card R
  let e : Fin m ≃ R := (Fintype.equivFin R).symm
  have hSelect (t : unitInterval) : ∃ j : Fin m, dist t (e j).val < δ := by
    obtain ⟨v, hv⟩ := mem_iUnion.mp (hCover (mem_univ t))
    obtain ⟨hvR, hvδ⟩ := mem_iUnion.mp hv
    refine ⟨e.symm ⟨v, hvR⟩, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact Metric.mem_ball.mp hvδ
  choose bin hbin using hSelect
  let cell (j : ℕ) (i : Fin (L j)) := bin (s j i)
  let G (j : ℕ) (x : Ω j) (t : Fin m) := u j x (e t).val
  let Bad (j : ℕ) := {x | u j x ∉ K}
  refine ⟨m, cell, G, Bad, ?_⟩
  filter_upwards [hProb] with j hj
  refine ⟨hj, fun x hx ↦ ?_⟩
  have hxK : u j x ∈ K := by
    by_contra h
    exact hx h
  have hBnd (t : unitInterval) : IsUnit (u j x t) ∧ ‖u j x t‖ ≤ B ∧ ‖(u j x t)⁻¹‖ ≤ B := by
    have hh : (u j x, t) ∈ S := ⟨hxK, mem_univ _⟩
    have h := (hb (mem_image_of_mem N hh)).trans (le_max_left b 0)
    exact ⟨hUnit _ hxK _, le_max_left _ _ |>.trans h, le_max_right _ _ |>.trans h⟩
  refine ⟨fun i ↦ hBnd _, fun t ↦ hBnd _, fun i ↦ ?_⟩
  let t := s j i
  let v := (e (bin t)).val
  have hDist : dist (u j x, t) (u j x, v) < δ := by
    rw [dist_prod_same_left]
    exact hbin t
  have h := hClose (u j x, t) ⟨hxK, mem_univ _⟩ (u j x, v) ⟨hxK, mem_univ _⟩ hDist
  rw [dist_eq_norm] at h
  exact h.le

theorem tendsto_measureReal_crossoverSource_gaussianPath_conjugated_norm_gt
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (q : ℕ → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hBulk : ∀ j, q j ≤ 1 - δ)
    (l : ℕ → ℕ) (hL : Tendsto l atTop atTop) (r s : Fin 2)
    (u : ∀ j, (Fin (l j + 1) × (Fin k × Fin k) → ℝ) → Path)
    (grid : ∀ j, Fin (l j + 1) → unitInterval) :
    let L (j : ℕ) := l j + 1
    let w (j : ℕ) := crossoverScalarARWeight (q j) (L j)
    let v (j : ℕ) := crossoverAdjacentCovarianceMatrix (crossoverScalarFilterVariance (L j) (w j))
      (crossoverScalarFilterAdjacentCovariance (L j) (w j))
    let μ (j : ℕ) := Measure.pi (fun _ : Fin (L j) × (Fin k × Fin k) ↦ gaussianReal 0 1)
    let G (j : ℕ) (x : Fin (L j) × (Fin k × Fin k) → ℝ) (i : Fin (L j)) :=
      crossoverSourceFilteredHermitian (Finset.range (L j)) (w j) x i
    let X (j : ℕ) (x : Fin (L j) × (Fin k × Fin k) → ℝ) (i : Fin (L j)) := (L j : ℂ)⁻¹ •
      (G j x (((finRotate (L j)).symm ^ r.val) i) * G j x (((finRotate (L j)).symm ^ s.val) i) -
        ((v j r s : ℂ) * (k : ℂ)) • (1 : M))
    (∀ p > (0 : ℝ), ∃ K : Set Path, IsCompact K ∧
      (∀ f ∈ K, ∀ t, IsUnit (f t)) ∧
      ∀ᶠ j in atTop, (μ j).real {x | u j x ∉ K} ≤ p) →
    ∀ ε > (0 : ℝ), Tendsto (fun j ↦ (μ j).real
      {x | ε < ‖∑ i, u j x (grid j i) * X j x i * (u j x (grid j i))⁻¹‖})
      atTop (𝓝 0) := by
  intro L w v μ G X hTight
  exact tendsto_measureReal_crossoverSource_gaussianConjugated_norm_gt hδ hδ' q hq hBulk l hL r s
    (fun j x i ↦ u j x (grid j i)) (exists_crossoverSource_mesh_of_tight_invertible_paths μ L u grid hTight)

end NHBandPoisson
