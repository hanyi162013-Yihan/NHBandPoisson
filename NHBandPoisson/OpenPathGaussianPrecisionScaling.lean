module

public import NHBandPoisson.OpenPathFlatGaussianCubeTail
public import NHBandPoisson.GaussianPrecisionScaling

/-! The exact open Gaussian envelope under a relative precision decrease. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix Pointwise ENNReal

namespace NHBandPoisson

def openPathWidenedGaussianWeight {n : ℕ} (q b : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  openPathFlatGaussianWeight q (Real.sqrt (1 - b) • x)

theorem openPathWidenedGaussianWeight_eq_exp {n : ℕ} (q b : ℝ) (hb : b ≤ 1)
    (x : Fin (n + 1) → ℝ) :
    openPathWidenedGaussianWeight q b x =
      Real.exp (-(1 - b) * (x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)) / 2) := by
  unfold openPathWidenedGaussianWeight openPathFlatGaussianWeight
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  congr 1
  rw [show Real.sqrt (1 - b) * (Real.sqrt (1 - b) * (x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x))) =
    (Real.sqrt (1 - b)) ^ 2 * (x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)) by ring,
    Real.sq_sqrt (sub_nonneg.mpr hb)]
  ring

theorem integrable_openPathWidenedGaussianWeight {q b : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hb : b < 1) (n : ℕ) : Integrable (openPathWidenedGaussianWeight (n := n) q b) :=
  (integrable_openPathFlatGaussianWeight hq hq' n).comp_smul
    (Real.sqrt_pos.mpr (sub_pos.mpr hb)).ne'

theorem integral_openPathWidenedGaussianWeight_le {q b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) (n : ℕ) :
    (∫ x : Fin (n + 1) → ℝ, openPathWidenedGaussianWeight q b x) ≤
      Real.exp (b * ((n + 1 : ℕ) : ℝ)) * (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x) := by
  have hb₀ : 0 ≤ Real.sqrt (1 - b) := Real.sqrt_nonneg _
  unfold openPathWidenedGaussianWeight
  rw [Measure.integral_comp_smul_of_nonneg volume _ _ (hR := hb₀), Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (inv_pow_sqrt_one_sub_le_exp hb hb' (n + 1))
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

private theorem smul_openPathIncrementCube_compl {n : ℕ} {c : ℝ} (hc : 0 < c) (T : ℝ) :
    c • (openPathIncrementCube n T)ᶜ = (openPathIncrementCube n (c * T))ᶜ := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_compl_iff, mem_compl_iff,
    mem_openPathIncrementCube, mem_openPathIncrementCube]
  apply not_congr
  apply forall_congr'
  intro i
  change |c⁻¹ * x i| ≤ T ↔ |x i| ≤ c * T
  rw [abs_mul, abs_of_pos (inv_pos.mpr hc), ← div_eq_inv_mul, div_le_iff₀ hc, mul_comm T]

theorem setIntegral_openPathFlatGaussianWeight_eq_measureReal {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) {n : ℕ} {S : Set (Fin (n + 1) → ℝ)} (hS : MeasurableSet S) :
    (∫ x in S, openPathFlatGaussianWeight q x) =
      ((openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)).real S *
        (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x) := by
  let g := openPathFlatGaussianWeight (n := n) q
  let Z := ∫ x, g x
  have hg := measurable_openPathFlatGaussianWeight q n
  have hgI := integrable_openPathFlatGaussianWeight hq hq' n
  have hZ : 0 < Z := integral_pos_of_measurable_pos volume hg hgI (fun _ ↦ Real.exp_pos _)
  rw [openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq hq' n hgI]
  change (∫ x in S, g x) =
    ((volume.withDensity (fun x ↦ ENNReal.ofReal (g x / Z))).real S) * Z
  rw [Measure.real, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal (hgI.div_const Z).integrableOn
      (ae_of_all _ fun x ↦ div_nonneg (Real.exp_pos _).le hZ.le)]
  have hN : 0 ≤ ∫ x in S, g x / Z := integral_nonneg fun x ↦
    div_nonneg (show 0 ≤ g x from (Real.exp_pos _).le) hZ.le
  rw [ENNReal.toReal_ofReal hN, integral_div, div_mul_cancel₀ _ hZ.ne']

theorem setIntegral_openPathWidenedGaussianWeight_cube_compl_le {q b T : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) (hT : 0 ≤ T) (n : ℕ) :
    (∫ x in (openPathIncrementCube n T)ᶜ, openPathWidenedGaussianWeight q b x) ≤
      (2 * ((n + 1 : ℕ) : ℝ) * Real.exp (b * ((n + 1 : ℕ) : ℝ) - (2 * (1 - q) / 9) * T ^ 2 / 4)) *
        (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x) := by
  let g := openPathFlatGaussianWeight (n := n) q
  let a := 2 * (1 - q) / 9
  let c := Real.sqrt (1 - b)
  let M : ℝ := (n + 1 : ℕ)
  let Z := ∫ x, g x
  let Q := (openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith only [hb'])
  have hZ : 0 ≤ Z := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have ha : 0 ≤ a := by unfold a; positivity [sub_pos.mpr hq']
  change (∫ x in (openPathIncrementCube n T)ᶜ, g (c • x)) ≤ 2 * M * Real.exp (b * M - a * T ^ 2 / 4) * Z
  rw [Measure.setIntegral_comp_smul_of_pos volume g _ hc, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, smul_openPathIncrementCube_compl hc, smul_eq_mul]
  rw [setIntegral_openPathFlatGaussianWeight_eq_measureReal hq hq' (measurableSet_openPathIncrementCube _ _).compl]
  change (c ^ (n + 1))⁻¹ * (Q.real (openPathIncrementCube n (c * T))ᶜ * Z) ≤ _
  have h := measureReal_openPathFlatQuadraticIncrementLaw_map_ofLp_cube_compl_le
    hq hq' zero_lt_one (mul_nonneg hc.le hT) n
  have hB : Q.real (openPathIncrementCube n (c * T))ᶜ ≤ 2 * M * Real.exp (-(a * T ^ 2 / 4)) := by
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    rw [mul_pow, show c ^ 2 = 1 - b from Real.sq_sqrt (by linarith only [hb'])]
    have hA := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - b by linarith only [hb'])
      (mul_nonneg ha (sq_nonneg T))
    change -(1 * a * ((1 - b) * T ^ 2) / 2) ≤ -(a * T ^ 2 / 4)
    linarith only [hA]
  have hcM : (c ^ (n + 1))⁻¹ ≤ Real.exp (b * M) := inv_pow_sqrt_one_sub_le_exp hb hb' _
  calc
    _ ≤ Real.exp (b * M) * (2 * M * Real.exp (-(a * T ^ 2 / 4)) * Z) :=
      mul_le_mul hcM (mul_le_mul_of_nonneg_right hB hZ)
        (mul_nonneg measureReal_nonneg hZ) (Real.exp_pos _).le
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

end NHBandPoisson
