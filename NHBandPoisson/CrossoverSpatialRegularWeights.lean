module

public import NHBandPoisson.CrossoverSpatialOriginLogComparison
public import NHBandPoisson.CrossoverSpatialRegularInverses

/-! Bounds for the ordinary determinant and pin multiplier on a chart
with bounded radial inverses and bounded height matrices. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "M" => Matrix F F ℂ

private theorem norm_spatialTrace_le (A : M) : ‖A.trace‖ ≤ (k + 1 : ℝ) * ‖A‖ := by
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
    norm_entry_le_ginibreL2OperatorNorm A j j).trans_eq ?_)
  simp [nsmul_eq_mul]

theorem norm_crossoverArcOrdinarySourceLog_le_on_bounded_chart
    {I : Type*} [Fintype I] [Nonempty I] (n W : ℕ) (hW : 0 < W) (hn : n ≤ W)
    {t B A : ℝ} (ht : 0 ≤ t) (hScale : (W : ℝ) * t * Fintype.card I = 1)
    (Q : I → M) (H : I → ℂ) (hQ : ∀ i, ‖Q i‖ ≤ B) (hH : ∀ i, ‖H i‖ ≤ A)
    (hSmall : t * B ≤ 1 / 2) :
    ‖crossoverArcOrdinarySourceLog n W t Q H‖ ≤ (k + 1 : ℝ) * B + A +
      (2 * (k + 1 : ℝ) * B ^ 2 + ((W : ℝ) - (n : ℝ)) * (k + 1 : ℝ) * B) / W := by
  let T := (W : ℂ) * (t : ℂ) * ∑ i, ((Q i).trace - H i)
  have hErr := norm_crossoverArcOrdinarySourceLog_sub_trace_le_inv_width n W hW hn ht hScale Q H hQ hSmall
  have hBound (i : I) : ‖(Q i).trace - H i‖ ≤ (k + 1 : ℝ) * B + A := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hH i))
    exact (norm_spatialTrace_le _).trans (mul_le_mul_of_nonneg_left (hQ i) (by positivity))
  have hSum : ‖∑ i, ((Q i).trace - H i)‖ ≤ (Fintype.card I : ℝ) * ((k + 1 : ℝ) * B + A) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hBound i).trans_eq (by simp [nsmul_eq_mul, mul_add]))
  have hT : ‖T‖ ≤ (k + 1 : ℝ) * B + A := by
    unfold T
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg ht]
    calc
      _ ≤ (W : ℝ) * t * ((Fintype.card I : ℝ) * ((k + 1 : ℝ) * B + A)) :=
        mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = _ := by rw [← mul_assoc, hScale, one_mul]
  calc
    _ = ‖T + (crossoverArcOrdinarySourceLog n W t Q H - T)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hT hErr)

theorem crossoverSpatialMicroscopicScale_sq (W : ℕ) (hW : 0 < W) :
    let ε := (Real.sqrt ((l + 1 : ℝ) * W))⁻¹
    (W : ℝ) * ε ^ 2 * Fintype.card J = 1 := by
  intro ε
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hL : (0 : ℝ) < l + 1 := by positivity
  simp only [ε, inv_pow, Real.sq_sqrt (mul_nonneg hL.le hWr.le), Fintype.card_fin, Nat.cast_succ]
  field_simp

theorem norm_crossoverSpatialOrdinaryRatioBlock_le (D R V : M) (Y : ComplexUnitary F)
    {U : ℝ} (hD : ‖D‖ ≤ U) (hR : ‖R‖ ≤ U) (hV : ‖V‖ ≤ U) :
    ‖R * D * V * Dᴴ * Y.valᴴ‖ ≤ U ^ 4 := by
  have hU : 0 ≤ U := (norm_nonneg D).trans hD
  have hRD : ‖R * D‖ ≤ U ^ 2 := (norm_mul_le _ _).trans
    ((mul_le_mul hR hD (norm_nonneg _) hU).trans_eq (by ring))
  have hRDV : ‖R * D * V‖ ≤ U ^ 3 := (norm_mul_le _ _).trans
    ((mul_le_mul hRD hV (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring))
  have hD' : ‖Dᴴ‖ ≤ U := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hRDVD : ‖R * D * V * Dᴴ‖ ≤ U ^ 4 := (norm_mul_le _ _).trans
    ((mul_le_mul hRDV hD' (norm_nonneg _) (by positivity)).trans_eq (by ring))
  exact (norm_mul_le _ _).trans (by simpa only [Matrix.l2_opNorm_conjTranspose,
    CStarRing.norm_coe_unitary, mul_one] using hRDVD)

theorem norm_crossoverSpatialPinTrace_le (B F₀ V : M) {U : ℝ}
    (hB : ‖B‖ ≤ U) (hF₀ : ‖F₀‖ ≤ U) (hV : ‖V‖ ≤ U) :
    ‖(Bᴴ * F₀ * B * V).trace‖ ≤ (k + 1 : ℝ) * U ^ 4 := by
  have hU : 0 ≤ U := (norm_nonneg B).trans hB
  have hB' : ‖Bᴴ‖ ≤ U := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hBF : ‖Bᴴ * F₀‖ ≤ U ^ 2 := (norm_mul_le _ _).trans
    ((mul_le_mul hB' hF₀ (norm_nonneg _) hU).trans_eq (by ring))
  have hBFB : ‖Bᴴ * F₀ * B‖ ≤ U ^ 3 := (norm_mul_le _ _).trans
    ((mul_le_mul hBF hB (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring))
  have hBFBV : ‖Bᴴ * F₀ * B * V‖ ≤ U ^ 4 := (norm_mul_le _ _).trans
    ((mul_le_mul hBFB hV (norm_nonneg _) (by positivity)).trans_eq (by ring))
  exact (norm_spatialTrace_le _).trans (mul_le_mul_of_nonneg_left hBFBV (by positivity))

end NHBandPoisson
