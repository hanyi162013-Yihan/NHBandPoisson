module

public import PeriodicBands.ComplexIntermediateSingular
public import PeriodicBands.ComplexPhysicalRow
public import PeriodicBands.ComplexNoisePolynomialCutoff

/-! # Lemma C.10 fresh-square bound (C.28) from the fixed original family

The index w-j-1 is the paper's one-based (w-j)th singular value. The proof
actually controls the following, smaller singular value as well.
-/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem finite_family_complex_intermediate_singular {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → CenteredUnitLaw) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ w j : ℕ, 2 ≤ j → 2 * j ≤ w →
      ∀ tags : Fin w → Fin w → F, ∀ θ : Fin w → Fin w → ℂ,
        (∀ i l, ‖θ i l‖ ∈ Set.Icc ell L) → ∀ D : Matrix (Fin w) (Fin w) ℂ,
      (Measure.pi (fun i : Fin w => Measure.pi (fun l => (laws (tags i l)).law))).real
        {x | matrixSingularValues (complexRectangularNoise θ x + D) (w - j - 1) < c * j / w} ≤
          min 1 (3 * w * Real.exp (-c * j)) := by
  obtain ⟨a, ha, hSmall⟩ := finite_family_complex_weighted_orthogonal_row_bound laws hell hL
  let c := a / 2
  refine ⟨c, div_pos ha (by norm_num), ?_⟩
  intro w j hj hjw tags θ hθ D
  have hw : 0 < w := by omega
  let k := w - j / 2 - 1
  have hRows : k + 1 = w - j / 2 := by dsimp only [k]; omega
  have hk : k < w := by omega
  have hDim : k + 1 ≤ w := by omega
  let e : Fin (k + 1) ↪ Fin w := ⟨fun i => i.castLE hDim, Fin.castLE_injective hDim⟩
  have hCore := hSmall.intermediate_singular_probability ha hj hjw hRows e tags θ hθ D
  let ν := Measure.pi (fun i : Fin w => Measure.pi (fun l => (laws (tags i l)).law))
  apply le_min (measureReal_le_one (μ := ν))
  have hCut : c * j / w = a * j / (2 * w) := by dsimp only [c]; ring
  have hSub : {x : Fin w → Fin w → ℂ |
      matrixSingularValues (complexRectangularNoise θ x + D) (w - j - 1) < c * j / w} ⊆
    {x | (complexPhysicalMatrix (w : ℝ) θ D x).toEuclideanLin.singularValues (w - j) < a * j / (2 * w)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hMono := (complexRectangularNoise θ x + D).toEuclideanLin.singularValues_antitone
      (show w - j - 1 ≤ w - j by omega)
    rw [complex_physical_matrix_eq_noise_add hw, ← hCut]
    exact lt_of_le_of_lt hMono hx
  apply (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
  apply hCore.trans
  have hCoeff : ((k + 1 : ℕ) : ℝ) * 3 ≤ 3 * w := by
    have h : ((k + 1 : ℕ) : ℝ) ≤ w := by exact_mod_cast hDim
    linarith
  have hGap : (j : ℝ) ≤ 2 * (w - k : ℕ) := by
    have h : j ≤ 2 * (w - k) := by dsimp only [k]; omega
    exact_mod_cast h
  have hExp : Real.exp (-a * (w - k : ℕ)) ≤ Real.exp (-c * j) := by
    apply Real.exp_le_exp.mpr
    dsimp only [c]
    nlinarith
  have h := mul_le_mul hCoeff hExp (Real.exp_pos _).le (by positivity : (0 : ℝ) ≤ 3 * w)
  nlinarith

end PeriodicBands
