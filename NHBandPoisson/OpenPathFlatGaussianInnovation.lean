module

public import NHBandPoisson.CyclicGaussianInnovationBounds
public import NHBandPoisson.RankOnePrecisionInnovationBounds
public import NHBandPoisson.OpenPathFlatEndpointVariance

/-! Three nonnegative precision updates turn the cyclic innovation into
an exact open-chain one with a uniform absolute-sum bound. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace NHBandPoisson

theorem exists_openPathFlatPrecision_inverse_innovation {q : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2) :
    ∃ K > (0 : ℝ), ∀ n, ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      A * Aᵀ = (openPathFlatPrecision q n)⁻¹ ∧
      (∀ x, (∑ i, |(A *ᵥ x) i|) ≤ K * ∑ i, |x i|) ∧
      (∀ x, (∑ i, |(Aᵀ *ᵥ x) i|) ≤ K * ∑ i, |x i|) := by
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hq₁ : q < 1 := by linarith only [hq']
  obtain ⟨K, hK, hA⟩ := exists_flatScorePrecision_inverse_innovation hq₀ hq₁
  let a := -((2 * q - 1) / 9)
  let b := (4 * q - 1) / 12
  let K₁ := K * (1 + a * (K * 2) ^ 2)
  let K₂ := K₁ * (1 + b * (K₁ * 1) ^ 2)
  let K₃ := K₂ * (1 + b * (K₂ * 1) ^ 2)
  have ha : 0 ≤ a := by unfold a; linarith only [hq']
  have hb : 0 ≤ b := by unfold b; linarith only [hq]
  have hK₁ : 0 < K₁ := by unfold K₁; positivity
  have hK₂ : 0 < K₂ := by unfold K₂; positivity
  have hK₃ : 0 < K₃ := by unfold K₃; positivity
  refine ⟨K₃, hK₃, fun n ↦ ?_⟩
  let I := Fin (n + 1)
  let R := flatScorePrecision q (n + 1)
  let H := quadraticOpenBulkPrecision q n
  let v := openIncrementClosingDirection n
  let e : I → ℝ := Pi.single 0 1
  let f : I → ℝ := Pi.single (Fin.last n) 1
  let F := Matrix.vecMulVec e e
  let G := Matrix.vecMulVec f f
  have hR : R.PosDef := posDef_flatScorePrecision hq₀ (sub_pos.mpr hq₁) (by linarith only [hq₀])
    (by linarith) (n + 1)
  have hH := posDef_quadraticOpenBulkPrecision hq₀ hq₁ n
  have hWrap : R + a • Matrix.vecMulVec v v = H := by
    unfold R a
    rw [flatScorePrecision_eq_open_bulk_add_boundary hq₀ hq₁, neg_smul]
    exact add_neg_cancel_right H _
  obtain ⟨A, hCov, hB, hBT⟩ := hA (n + 1)
  obtain ⟨A₁, hCov₁, hB₁, hBT₁⟩ := exists_rankOnePrecisionInnovation_sum_abs_bounds
    hR hCov hK.le hB hBT ha v (by norm_num : (0 : ℝ) ≤ 2) (sum_abs_openIncrementClosingDirection_le n)
  rw [hWrap] at hCov₁
  have hSingle (j : I) : (∑ i : I, |(Pi.single j (1 : ℝ)) i|) ≤ 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  obtain ⟨A₂, hCov₂, hB₂, hBT₂⟩ := exists_rankOnePrecisionInnovation_sum_abs_bounds
    hH hCov₁ hK₁.le hB₁ hBT₁ hb e zero_le_one (hSingle 0)
  have hT : (H + b • F).PosDef := hH.add_posSemidef
    ((by simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star e : F.PosSemidef).smul hb)
  obtain ⟨A₃, hCov₃, hB₃, hBT₃⟩ := exists_rankOnePrecisionInnovation_sum_abs_bounds
    hT hCov₂ hK₂.le hB₂ hBT₂ hb f zero_le_one (hSingle (Fin.last n))
  refine ⟨A₃, ?_, hB₃, hBT₃⟩
  rw [hCov₃]
  congr 1
  change (H + b • F) + b • G = H + b • (F + G)
  rw [smul_add, add_assoc]

theorem exists_openPathFlatQuadraticIncrementLaw_iid_map {q : ℝ} (hq : 1 / 4 ≤ q) (hq' : q ≤ 1 / 2) :
    ∃ K > (0 : ℝ), ∀ n, ∃ T : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ), Measurable T ∧
      (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp) =
        (Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)).map T ∧
      ∀ x y, (∑ i, |T x i - T y i|) ≤ K * ∑ i, |x i - y i| := by
  obtain ⟨K, hK, h⟩ := exists_openPathFlatPrecision_inverse_innovation hq hq'
  refine ⟨K, hK, fun n ↦ ?_⟩
  obtain ⟨A, hA, hB, _⟩ := h n
  let X := Fin (n + 1) → ℝ
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let e : X ≃ᵐ E := MeasurableEquiv.toLp 2 X
  let L := rectangularEuclideanLinear A
  let T := e.symm ∘ L ∘ e
  let ν := Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)
  have hL : Measurable L := L.continuous.measurable
  refine ⟨T, e.symm.measurable.comp (hL.comp e.measurable), ?_, ?_⟩
  · change (openPathFlatQuadraticIncrementLaw q 1 n).map e.symm = ν.map T
    unfold T
    rw [← Measure.map_map e.symm.measurable (hL.comp e.measurable), ← Measure.map_map hL e.measurable,
      show ν.map e = stdGaussian E from map_pi_eq_stdGaussian,
      show (stdGaussian E).map L = multivariateGaussian 0 (A * Aᴴ) from map_stdGaussian_rectangularEuclideanLinear A]
    change (openPathFlatQuadraticIncrementLaw q 1 n).map e.symm = (multivariateGaussian 0 (A * Aᵀ)).map e.symm
    rw [hA, openPathFlatQuadraticIncrementLaw, inv_one, one_smul]
  · intro x y
    change (∑ i, |(A *ᵥ x) i - (A *ᵥ y) i|) ≤ K * ∑ i, |x i - y i|
    have h := hB (x - y)
    rw [Matrix.mulVec_sub] at h
    exact h

end NHBandPoisson
