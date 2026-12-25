module

public import NHBandPoisson.CrossoverSourceCompactRadialExponent
public import NHBandPoisson.CrossoverSourceCompactHeatChartOrbital

/-! Inside the regular closed chart, the full translated radial
angular exponent is approximated by the scaled orbital path integral. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.Elementwise Topology ENNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 6200000 in
theorem tendsto_measureReal_norm_crossoverSourceCompactRadialExponent_sub_gt_anchored
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] (ν : ∀ j, Measure (Ω j))
    [∀ j, IsFiniteMeasure (ν j)]
    {k : ℕ} (hk : 0 < k) (d : Fin k → ℂ) (hD : (Matrix.diagonal d).trace = 0)
    (u₀ : ComplexUnitary (Fin k)) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (A : ∀ j, Set (Ω j))
    (ξ : ∀ j, Ω j → Fin (l j + 1) → M[k])
    (hHerm : ∀ j x i, (ξ j x i).IsHermitian)
    (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j) (hr₀ : Tendsto r atTop (𝓝 0))
    (hCube : Tendsto (fun j ↦ (l j + 1 : ℝ) * (r j)^3) atTop (𝓝 0))
    (hTube : Tendsto (fun j ↦ (ν j).real {x | ∃ i, r j < ginibreMatrixOperatorNorm (ξ j x i)}) atTop (𝓝 0))
    (a w : ℕ → ℂ) (e : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hCoeff : ∀ᶠ j in atTop,
      ‖a j‖ ≤ B ∧ ‖w j * (e j : ℂ)‖ ≤ B ∧ ‖w j * (e j : ℂ)^2 * (l j + 1 : ℂ)‖ ≤ B)
    (Z : ∀ j, Ω j → ℂ) :
    let γ j (x : Ω j) (i : Fin (l j + 1)) := ginibreHermitianExponential (ξ j x i) (hHerm j x i)
    let U j (x : Ω j) (i : Fin (l j + 1)) := u₀ * ginibreGroupIntervalProduct (γ j x) 0 i.val
    let Γ j (x : Ω j) (i : Fin (l j + 1)) := ginibreRingRadialAngularFactor (U j x) i
    let D := Matrix.diagonal d
    let p (j : ℕ) := (finRotate (l j + 1)).symm
    let X j (x : Ω j) := w j * ∑ i, ((ginibreRingRadialShift (fun v ↦ a j + (e j : ℂ) * d v) (U j x) i).trace -
      (ginibreRingRadialShift (fun _ ↦ a j) (U j x) i).trace)
    let Y j (x : Ω j) := w j * (e j : ℂ) * ∑ i, (ginibreMicroscopicLinearSource (a j) D (U j x i) *
      crossoverSourceAngularInverseQuadratic (ξ j x (p j i)) (ξ j x i)).trace
    let O j (x : Ω j) := (∑ i, (ginibreConjugatedSource D (U j x i) * (Γ j x i)⁻¹ * Dᴴ).trace) / (l j + 1 : ℂ)
    let s j := w j * (e j : ℂ)^2 * (l j + 1 : ℂ)
    (∀ j, ∀ᵐ x ∂ν j, x ∈ A j → ginibreOrderedFinProduct (γ j x) = 1) →
    (∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | x ∈ A j ∧ ε < ‖Y j x‖}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | x ∈ A j ∧ ε < ‖O j x - Z j x‖}) atTop (𝓝 0)) →
    ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | x ∈ A j ∧ ε < ‖X j x - s j * Z j x‖}) atTop (𝓝 0) := by
  intro γ U Γ D p X Y O s hClosed hLinear hOrbit ε hε
  obtain ⟨δ, C, hδ, hC, hExpansion⟩ := exists_norm_crossoverSourceCompactRadialExponent_sub_le_anchored (k := k) hk
  let H := C * B * ‖D‖ * B
  have hH : 0 ≤ H := by unfold H; positivity
  have hErrors : Tendsto (fun j ↦ H * ((l j + 1 : ℝ) * (r j)^3)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hCube.const_mul H
  let e₀ := (ε / 3) / (B + 1)
  have he₀ : 0 < e₀ := by unfold e₀; positivity
  let P j : Set (Ω j) := {x | ∃ i, r j < ginibreMatrixOperatorNorm (ξ j x i)}
  let R j : Set (Ω j) := {x | x ∈ A j ∧ ε / 3 < ‖Y j x‖}
  let S j : Set (Ω j) := {x | x ∈ A j ∧ e₀ < ‖O j x - Z j x‖}
  have hRS : Tendsto (fun j ↦ (ν j).real (R j) + (ν j).real (S j)) atTop (𝓝 0) := by
    simpa only [add_zero] using (hLinear (ε/3) (by positivity)).add (hOrbit e₀ he₀)
  have hPRS : Tendsto (fun j ↦ (ν j).real (P j) + ((ν j).real (R j) + (ν j).real (S j))) atTop (𝓝 0) := by
    simpa only [add_zero] using hTube.add hRS
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hPRS
  filter_upwards [hl.eventually_ge_atTop 2, hr₀.eventually_le_const hδ,
    hErrors.eventually_le_const (show 0 < ε / 3 by positivity), hCoeff] with j hj hrj hErr hB'
  have hSub : {x | x ∈ A j ∧ ε < ‖X j x - s j * Z j x‖} ≤ᵐ[ν j] P j ∪ (R j ∪ S j) := by
    filter_upwards [hClosed j] with x hx hxA
    by_contra h
    have hp : x ∉ P j := fun hp ↦ h (Or.inl hp)
    have hSize (i : Fin (l j + 1)) : ginibreMatrixOperatorNorm (ξ j x i) ≤ r j :=
      le_of_not_gt fun hi ↦ hp ⟨i,hi⟩
    have hY : ‖Y j x‖ ≤ ε / 3 := le_of_not_gt fun hr' ↦ h (Or.inr (Or.inl ⟨hxA.1,hr'⟩))
    have hO : ‖O j x - Z j x‖ ≤ e₀ := le_of_not_gt fun hs ↦ h (Or.inr (Or.inr ⟨hxA.1,hs⟩))
    have hExpansion' : ‖X j x - Y j x - s j * O j x‖ ≤ ε / 3 := by
      refine (hExpansion u₀ (l j) (by omega) (a j) (e j) (w j) d hD (ξ j x) (hHerm j x)
        (r j) (hr j) hrj hSize (hx hxA.1)).trans ?_
      refine (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (pow_nonneg (hr j) _))).trans hErr
      unfold H
      gcongr
      exacts [hB'.1, hB'.2.1]
    have hZ : ‖s j * (O j x - Z j x)‖ ≤ ε / 3 := by
      rw [norm_mul]
      have hs : ‖s j‖ ≤ B := hB'.2.2
      refine (mul_le_mul hs hO (norm_nonneg _) hB).trans ?_
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he₀.le).trans_eq
        (by unfold e₀; field_simp)
    have hEq : X j x - s j * Z j x =
        (X j x - Y j x - s j * O j x) + Y j x + s j * (O j x - Z j x) := by ring
    have hAll : ‖X j x - s j * Z j x‖ ≤ ε := by
      rw [hEq]
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hExpansion' hY)) hZ).trans_eq ?_)
      ring
    exact (not_lt_of_ge hAll) hxA.2
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))

set_option maxHeartbeats 6200000 in
theorem tendsto_measureReal_norm_crossoverSourceCompactRadialExponent_sub_gt
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] (ν : ∀ j, Measure (Ω j))
    [∀ j, IsFiniteMeasure (ν j)]
    {k : ℕ} (hk : 0 < k) (d : Fin k → ℂ) (hD : (Matrix.diagonal d).trace = 0)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (A : ∀ j, Set (Ω j))
    (ξ : ∀ j, Ω j → Fin (l j + 1) → M[k])
    (hHerm : ∀ j x i, (ξ j x i).IsHermitian)
    (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j) (hr₀ : Tendsto r atTop (𝓝 0))
    (hCube : Tendsto (fun j ↦ (l j + 1 : ℝ) * (r j)^3) atTop (𝓝 0))
    (hTube : Tendsto (fun j ↦ (ν j).real {x | ∃ i, r j < ginibreMatrixOperatorNorm (ξ j x i)}) atTop (𝓝 0))
    (a w : ℕ → ℂ) (e : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hCoeff : ∀ᶠ j in atTop,
      ‖a j‖ ≤ B ∧ ‖w j * (e j : ℂ)‖ ≤ B ∧ ‖w j * (e j : ℂ)^2 * (l j + 1 : ℂ)‖ ≤ B)
    (Z : ∀ j, Ω j → ℂ) :
    let γ j (x : Ω j) (i : Fin (l j + 1)) := ginibreHermitianExponential (ξ j x i) (hHerm j x i)
    let U j (x : Ω j) (i : Fin (l j + 1)) := ginibreGroupIntervalProduct (γ j x) 0 i.val
    let Γ j (x : Ω j) (i : Fin (l j + 1)) := ginibreRingRadialAngularFactor (U j x) i
    let D := Matrix.diagonal d
    let p (j : ℕ) := (finRotate (l j + 1)).symm
    let X j (x : Ω j) := w j * ∑ i, ((ginibreRingRadialShift (fun v ↦ a j + (e j : ℂ) * d v) (U j x) i).trace -
      (ginibreRingRadialShift (fun _ ↦ a j) (U j x) i).trace)
    let Y j (x : Ω j) := w j * (e j : ℂ) * ∑ i, (ginibreMicroscopicLinearSource (a j) D (U j x i) *
      crossoverSourceAngularInverseQuadratic (ξ j x (p j i)) (ξ j x i)).trace
    let O j (x : Ω j) := (∑ i, (ginibreConjugatedSource D (U j x i) * (Γ j x i)⁻¹ * Dᴴ).trace) / (l j + 1 : ℂ)
    let s j := w j * (e j : ℂ)^2 * (l j + 1 : ℂ)
    (∀ j, ∀ᵐ x ∂ν j, x ∈ A j → ginibreOrderedFinProduct (γ j x) = 1) →
    (∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | x ∈ A j ∧ ε < ‖Y j x‖}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | x ∈ A j ∧ ε < ‖O j x - Z j x‖}) atTop (𝓝 0)) →
    ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | x ∈ A j ∧ ε < ‖X j x - s j * Z j x‖}) atTop (𝓝 0) := by
  have h := tendsto_measureReal_norm_crossoverSourceCompactRadialExponent_sub_gt_anchored
    ν hk d hD 1 l hl A ξ hHerm r hr hr₀ hCube hTube a w e hB hCoeff Z
  simpa only [one_mul] using h

end NHBandPoisson
