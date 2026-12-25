module

public import PeriodicBands.VariableOriginalMatrix

/-! # Fresh square normalization by the total matrix dimension

The change from 1/sqrt(w) to 1/sqrt(M) is an exact coefficient rescaling.
Comparable widths preserve uniform positive lower and upper weights.
-/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def ambientSquareWeights (M w : ℕ) (θ : Fin w → Fin w → ℝ) : Fin w → Fin w → ℝ :=
  fun i j => θ i j * Real.sqrt ((w : ℝ) / M)

def ambientOriginalSquareNoise {w : ℕ} (M : ℕ) (θ x : Fin w → Fin w → ℝ) :
    Matrix (Fin w) (Fin w) ℂ := fun i j => ((θ i j * x i j / Real.sqrt M : ℝ) : ℂ)

theorem original_noise_ambient_normalization {w M : ℕ} (hw : 0 < w) (hM : 0 < M)
    (θ x : Fin w → Fin w → ℝ) :
    originalRectangularNoise (ambientSquareWeights M w θ) x = ambientOriginalSquareNoise M θ x := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hwS : Real.sqrt (w : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hwR).ne'
  have hMS : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMR).ne'
  ext i j
  apply congrArg Complex.ofReal
  dsimp only [originalRectangularNoise, ambientSquareWeights, ambientOriginalSquareNoise]
  rw [Real.sqrt_div hwR.le]
  field_simp

theorem ambient_square_weight_bounds {R w M : ℕ} (hR : 0 < R) (hw : 0 < w) (hM : 0 < M)
    (hwM : w ≤ M) (hAspect : M ≤ R * w) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L)
    (θ : Fin w → Fin w → ℝ) (hθ : ∀ i j, θ i j ∈ Set.Icc ell L) :
    ∀ i j, ambientSquareWeights M w θ i j ∈ Set.Icc (ell / Real.sqrt (R : ℝ)) L := by
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hRatioLower : 1 / (R : ℝ) ≤ (w : ℝ) / M := by
    apply (div_le_div_iff₀ hRR hMR).mpr
    have h : (M : ℝ) ≤ R * (w : ℝ) := by exact_mod_cast hAspect
    nlinarith
  have hRatioUpper : (w : ℝ) / M ≤ 1 :=
    (div_le_one hMR).mpr (by exact_mod_cast hwM)
  have hLower := Real.sqrt_le_sqrt hRatioLower
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at hLower
  have hUpper : Real.sqrt ((w : ℝ) / M) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hRatioUpper
  intro i j
  refine ⟨?_, ?_⟩
  · calc
      ell / Real.sqrt (R : ℝ) = ell * (1 / Real.sqrt (R : ℝ)) := by ring
      _ ≤ θ i j * Real.sqrt ((w : ℝ) / M) := mul_le_mul (hθ i j).1 hLower (by positivity) (by linarith [(hθ i j).1])
  · change θ i j * Real.sqrt ((w : ℝ) / M) ≤ L
    simpa only [mul_one] using mul_le_mul (hθ i j).2 hUpper (Real.sqrt_nonneg _) hL.le

def ambientNormalizedVariableMatrix {Ω : Type*} (M : ℕ) (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) (r : ℕ)
    (off : Ω → VariableBlockOutsideData v r) : VariableBlockSamples Ω v r →
      Matrix (VariableBlockIndex v r) (VariableBlockIndex v r) ℂ :=
  variableOriginalMatrix v (fun k => ambientSquareWeights M (v k) (θ k)) r off

theorem ambientNormalizedVariableMatrix_succ {Ω : Type*} (M : ℕ) (v : ℕ → ℕ)
    (θ : (k : ℕ) → Fin (v k) → Fin (v k) → ℝ) (r : ℕ) (hM : 0 < M) (hw : 0 < v r)
    (off : Ω → VariableBlockOutsideData v (r + 1)) (z : VariableBlockSamples Ω v (r + 1)) :
    ambientNormalizedVariableMatrix M v θ (r + 1) off z =
      Matrix.fromBlocks (ambientNormalizedVariableMatrix M v θ r (fun x => (off x).1) z.1)
        (off (variableOutside v r z.1)).2.1 (off (variableOutside v r z.1)).2.2.1
        (ambientOriginalSquareNoise M (θ r) z.2 + (off (variableOutside v r z.1)).2.2.2) := by
  rw [ambientNormalizedVariableMatrix, variableOriginalMatrix_succ,
    original_noise_ambient_normalization hw hM]
  rfl

end PeriodicBands
