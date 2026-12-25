module

public import NHBandPoisson.OpenPathGaussianPrecisionScaling
public import NHBandPoisson.PositiveDensityMoments
public import NHBandPoisson.GaussianRealCenteredOrdinaryMoments

/-! The reference Gaussian endpoint moment and its response to a
relative precision decrease. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal

namespace NHBandPoisson

def openPathScaledEndpointSquare {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i, x i) ^ 2 / ((n + 1 : ℕ) : ℝ)

theorem openPathScaledEndpointSquare_nonneg {n : ℕ} (x : Fin (n + 1) → ℝ) :
    0 ≤ openPathScaledEndpointSquare x := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem openPathScaledEndpointSquare_smul {n : ℕ} (c : ℝ) (x : Fin (n + 1) → ℝ) :
    openPathScaledEndpointSquare (c • x) = c ^ 2 * openPathScaledEndpointSquare x := by
  unfold openPathScaledEndpointSquare
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_pow]
  ring

theorem openPathFlatQuadraticIncrementLaw_map_ofLp_sum {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    ((openPathFlatQuadraticIncrementLaw q 1 n).map (fun x ↦ x.ofLp)).map
      (fun x ↦ ∑ i, x i) = gaussianReal 0 (openPathFlatEndpointVariance q 1 n) := by
  let X := Fin (n + 1) → ℝ
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let e : E ≃ᵐ X := (MeasurableEquiv.toLp 2 X).symm
  let S (x : X) := ∑ i, x i
  have hS : Measurable S := by unfold S X; fun_prop
  change ((openPathFlatQuadraticIncrementLaw q 1 n).map e).map S = _
  rw [Measure.map_map hS e.measurable]
  have h : S ∘ e = quadraticOpenEndpointSum n := by
    funext x
    rw [quadraticOpenEndpointSum_apply]
    rfl
  rw [h]
  exact openPathFlatQuadraticIncrementLaw_map_endpoint hq hq' zero_le_one n

theorem integral_openPathFlatGaussianWeight_mul_endpointSquare {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    Integrable (fun x : Fin (n + 1) → ℝ ↦ openPathFlatGaussianWeight q x * openPathScaledEndpointSquare x) ∧
    (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x * openPathScaledEndpointSquare x) =
      (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x) *
        ((openPathFlatEndpointVariance q 1 n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  let X := Fin (n + 1) → ℝ
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let G := openPathFlatQuadraticIncrementLaw q 1 n
  let e : E ≃ᵐ X := (MeasurableEquiv.toLp 2 X).symm
  let Q := G.map e
  let S (x : X) := ∑ i, x i
  let d := openPathFlatEndpointVariance q 1 n
  let M : ℝ := (n + 1 : ℕ)
  let f (u : ℝ) := u ^ 2 / M
  let g := openPathFlatGaussianWeight (n := n) q
  have hS : Measurable S := by unfold S X; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have he : Q.map S = gaussianReal 0 d := openPathFlatQuadraticIncrementLaw_map_ofLp_sum hq hq' n
  have hInt : Integrable f (gaussianReal 0 d) :=
    (integrable_pow_of_memLp_four (memLp_id_gaussianReal 4) (by decide : 2 ≤ 4)).div_const _
  have hΦ : Integrable (openPathScaledEndpointSquare (n := n)) Q := by
    change Integrable (f ∘ S) Q
    exact (integrable_map_measure hf.aestronglyMeasurable hS.aemeasurable).mp (he.symm ▸ hInt)
  have hVal : (∫ x, openPathScaledEndpointSquare x ∂Q) = (d : ℝ) / M := by
    change (∫ x, f (S x) ∂Q) = _
    rw [← integral_map hS.aemeasurable hf.aestronglyMeasurable, he]
    unfold f
    rw [integral_div]
    congr 1
    simpa only [sub_zero] using (gaussianReal_centered_ordinary_moments 0 d).2.2.1
  have hg := integrable_openPathFlatGaussianWeight hq hq' n
  have hQ : Q =
      (normalizedPositiveDensityLaw volume g (measurable_openPathFlatGaussianWeight q n)
        hg (fun _ ↦ Real.exp_pos _) : Measure X) :=
    openPathFlatQuadraticIncrementLaw_ofLp_eq_normalized_density hq hq' n hg
  have hMom := integrable_mul_normalizedPositiveDensityLaw volume (measurable_openPathFlatGaussianWeight q n)
    hg (fun _ ↦ Real.exp_pos _) (hQ ▸ hΦ)
  rw [← hQ, hVal] at hMom
  exact hMom

theorem integrable_openPathWidenedGaussianWeight_mul_endpointSquare {q b : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hb : b < 1) (n : ℕ) :
    Integrable (fun x : Fin (n + 1) → ℝ ↦ openPathWidenedGaussianWeight q b x * openPathScaledEndpointSquare x) := by
  let c := Real.sqrt (1 - b)
  have hc := Real.sqrt_pos.mpr (sub_pos.mpr hb)
  have hI := (integral_openPathFlatGaussianWeight_mul_endpointSquare hq hq' n).1.comp_smul hc.ne'
  refine (hI.const_mul (1 - b)⁻¹).congr (ae_of_all _ fun x ↦ ?_)
  change (1 - b)⁻¹ * (openPathFlatGaussianWeight q (c • x) * openPathScaledEndpointSquare (c • x)) = _
  rw [openPathScaledEndpointSquare_smul, show c ^ 2 = 1 - b from Real.sq_sqrt (sub_nonneg.mpr hb.le)]
  unfold openPathWidenedGaussianWeight
  field_simp [(sub_pos.mpr hb).ne']
  exact mul_comm _ _

theorem integral_openPathWidenedGaussianWeight_mul_endpointSquare_le {q b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) (n : ℕ) :
    (∫ x : Fin (n + 1) → ℝ, openPathWidenedGaussianWeight q b x * openPathScaledEndpointSquare x) ≤
      (Real.exp (b * ((n + 1 : ℕ) : ℝ)) / (1 - b)) *
        (∫ x : Fin (n + 1) → ℝ, openPathFlatGaussianWeight q x * openPathScaledEndpointSquare x) := by
  let c := Real.sqrt (1 - b)
  let G (x : Fin (n + 1) → ℝ) := openPathFlatGaussianWeight q x * openPathScaledEndpointSquare x
  have hb₁ : 0 < 1 - b := by linarith only [hb']
  have hG : 0 ≤ ∫ x, G x := integral_nonneg fun x ↦
    mul_nonneg (Real.exp_pos _).le (openPathScaledEndpointSquare_nonneg x)
  have he (x : Fin (n + 1) → ℝ) : openPathWidenedGaussianWeight q b x * openPathScaledEndpointSquare x =
      (1 - b)⁻¹ * G (c • x) := by
    unfold G openPathWidenedGaussianWeight
    rw [openPathScaledEndpointSquare_smul, show c ^ 2 = 1 - b from Real.sq_sqrt hb₁.le]
    field_simp [hb₁.ne']
    exact mul_comm _ _
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume _ _ (hR := Real.sqrt_nonneg _),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
  calc
    _ ≤ (1 - b)⁻¹ * (Real.exp (b * ((n + 1 : ℕ) : ℝ)) * ∫ x, G x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (inv_pow_sqrt_one_sub_le_exp hb hb' _) hG)
        (inv_nonneg.mpr hb₁.le)
    _ = _ := by ring

theorem tendsto_openPathFlatEndpointVariance_div_length {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
    Tendsto (fun n ↦ (openPathFlatEndpointVariance q 1 (k n) : ℝ) / ((k n + 1 : ℕ) : ℝ))
      atTop (𝓝 (3 / (2 * (1 - q)))) := by
  let M (n : ℕ) : ℝ := (k n + 1 : ℕ)
  let V (n : ℕ) : ℝ := openPathFlatEndpointVariance q 1 (k n)
  let A := 3 / (2 * (1 - q))
  let c := 2 * (1 - q) / 9
  let b := (4 * q - 1) / 12
  let K := (|b| / (2 * (1 - q) / 3)) * (2 / (2 * (1 - q) / 3) + (|b| / (2 * (1 - q) / 3)) * (4 / c))
  have hM : Tendsto M atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
  have hMp (n : ℕ) : 0 < M n := by unfold M; positivity
  have hK : Tendsto (fun n ↦ K / M n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp hM).const_mul K
  have hD (n : ℕ) : |V n - A * M n| ≤ K := by
    have h := abs_openPathFlatEndpointVariance_sub_bulk_le hq hq' zero_lt_one (k n)
    rw [coe_quadraticOpenEndpointVariance hq' zero_lt_one, show k n + 2 - 1 = k n + 1 by omega] at h
    change |V n - 3 * M n / (2 * 1 * (1 - q))| ≤ 1⁻¹ * K at h
    rw [show 3 * M n / (2 * 1 * (1 - q)) = A * M n by unfold A; ring, inv_one, one_mul] at h
    exact h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hK
  change dist (V n / M n) A ≤ K / M n
  rw [Real.dist_eq, show V n / M n - A = (V n - A * M n) / M n by field_simp [(hMp n).ne'],
    abs_div, abs_of_pos (hMp n)]
  exact div_le_div_of_nonneg_right (hD n) (hMp n).le

end NHBandPoisson
