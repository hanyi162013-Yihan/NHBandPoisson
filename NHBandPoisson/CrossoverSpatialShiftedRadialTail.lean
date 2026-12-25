module

public import NHBandPoisson.CrossoverWishartRadialDefectMass
public import NHBandPoisson.CrossoverSpatialJointRadialMajorant

/-! A common vanishing shift does not prevent the weighted radial defect
mass from tending to zero at bounded aspect ratio. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter Set
open scoped ENNReal ComplexOrder Matrix.Norms.L2Operator Topology BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem crossoverWishartRadiusDefect_of_sub
    {r : ℝ} (R Δ : M) (hΔ : ‖Δ‖ ≤ r / 2) (hR : r < ‖R - Δ - 1‖) : r / 2 < ‖R - 1‖ := by
  have h := norm_sub_le (R - 1) Δ
  rw [show R - 1 - Δ = R - Δ - 1 by abel] at h
  linarith

private theorem crossoverWishartRadiusDefectWeight_sub_le {r A : ℝ} (p : ℕ)
    (R Δ : M) (hA : 1 ≤ A) (hΔ : ‖Δ‖ ≤ r / 2) (hΔ₁ : ‖Δ‖ ≤ 1) :
    crossoverWishartRadiusDefectWeight r A p (R - Δ) ≤
      crossoverWishartRadiusDefectWeight (r / 2) (2 * A) p R := by
  unfold crossoverWishartRadiusDefectWeight
  by_cases hR : r < ‖R - Δ - 1‖
  · rw [ite_eq_left hR, ite_eq_left (crossoverWishartRadiusDefect_of_sub R Δ hΔ hR)]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (by positivity) _ p
    have h := norm_sub_le R Δ
    calc
      _ ≤ A * (2 + ‖R‖) := mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hA)
      _ ≤ _ := by nlinarith only [hA, norm_nonneg R, mul_nonneg (zero_le_one.trans hA) (norm_nonneg R)]
  · rw [ite_eq_right hR]
    split_ifs with h
    · rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hb : 1 ≤ 2 * A * (1 + ‖R‖) := by nlinarith [norm_nonneg R]
      exact one_le_pow₀ hb
    · rfl

theorem tendsto_setLIntegral_crossoverWishartRadiusDefectWeight_shifted_zero
    (hk : 0 < k) (p : ℕ) {r B D : ℝ} (hr : 0 < r) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (W : ℕ → ℕ) (hW : Tendsto W atTop atTop) (J : ℕ → Type*) [∀ n, Fintype (J n)]
    (hRatio : ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ D * (W n : ℝ))
    (Δ : ℕ → M) (hΔ : Tendsto Δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ S : J n → M in crossoverWishartRadiusBadSet r,
      ∏ i, crossoverWishartRadiusDefectWeight r (B * (1 + Fintype.card (J n)) ^ 2) p (S i)
        ∂Measure.pi (fun _ : J n => (ginibreScaledWishartLaw (W n : ℝ) (W n) k).map (fun R => R - Δ n)))
      atTop (𝓝 0) := by
  have hBound := tendsto_setLIntegral_crossoverWishartRadiusDefectWeight_zero hk p (half_pos hr)
    (show 0 ≤ 2 * B by positivity) hD W hW J hRatio
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound (Eventually.of_forall fun _ => zero_le)
  have hNorm : Tendsto (fun n => ‖Δ n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hΔ.norm
  filter_upwards [hNorm.eventually_lt_const (half_pos hr), hNorm.eventually_lt_const zero_lt_one] with n hΔr hΔ₁
  let μ := ginibreScaledWishartLaw (W n : ℝ) (W n) k
  let E : Set (J n → M) := crossoverWishartRadiusBadSet r
  let E' : Set (J n → M) := crossoverWishartRadiusBadSet (r / 2)
  let A := B * (1 + (Fintype.card (J n) : ℝ)) ^ 2
  let f (S : J n → M) := ∏ i, crossoverWishartRadiusDefectWeight r A p (S i)
  let g (S : J n → M) := ∏ i, crossoverWishartRadiusDefectWeight (r / 2) ((2 * B) * (1 + Fintype.card (J n)) ^ 2) p (S i)
  let e (S : J n → M) (i : J n) := S i - Δ n
  have hE (s : ℝ) : MeasurableSet (crossoverWishartRadiusBadSet (J := J n) (k := k) s) := by
    rw [show crossoverWishartRadiusBadSet (J := J n) (k := k) s = ⋃ i : J n, {S | s < ‖S i - 1‖} by
      ext S
      simp [crossoverWishartRadiusBadSet]]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const ((measurable_pi_apply i).sub_const _).norm
  have hf : Measurable (E.indicator f) :=
    (Finset.measurable_fun_prod _ fun i _ => (measurable_crossoverWishartRadiusDefectWeight r A p).comp
      (measurable_pi_apply i)).indicator (hE r)
  have he : Measurable e := measurable_pi_iff.mpr fun i => (measurable_pi_apply i).sub_const _
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_ginibreScaledWishartLaw_self k (W n)
  have hMap : Measure.pi (fun _ : J n => μ.map (fun R => R - Δ n)) = (Measure.pi (fun _ : J n => μ)).map e :=
    (Measure.pi_map_pi fun _ => (continuous_id.sub continuous_const).measurable.aemeasurable).symm
  have hA : 1 ≤ A := by
    unfold A
    have h : (1 : ℝ) ≤ (1 + (Fintype.card (J n) : ℝ)) ^ 2 :=
      one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact one_le_mul_of_one_le_of_one_le hB h
  change (∫⁻ S in E, f S ∂Measure.pi (fun _ : J n => μ.map (fun R => R - Δ n))) ≤
    ∫⁻ S in E', g S ∂Measure.pi (fun _ : J n => μ)
  rw [hMap, ← lintegral_indicator (hE r), ← lintegral_indicator (hE (r / 2)), lintegral_map hf he]
  apply lintegral_mono
  intro S
  change E.indicator f (e S) ≤ E'.indicator g S
  by_cases hS : e S ∈ E
  · obtain ⟨i, hi⟩ := hS
    have hS' : S ∈ E' := ⟨i, crossoverWishartRadiusDefect_of_sub (S i) (Δ n) hΔr.le hi⟩
    rw [indicator_of_mem (show e S ∈ E from ⟨i, hi⟩), indicator_of_mem hS']
    exact Finset.prod_le_prod fun j _ => by
      simpa only [A, mul_assoc] using crossoverWishartRadiusDefectWeight_sub_le p (S j) (Δ n)
        hA hΔr.le hΔ₁.le
  · rw [indicator_of_notMem hS]
    exact zero_le

theorem tendsto_setLIntegral_ginibreSpatialOrdinaryRadialMeasure_defects_zero
    (hk : 0 < k) (p : ℕ) {r B C D : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (W l : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (hL : ∀ᶠ n in atTop, 3 ≤ l n + 1)
    (hRatio : ∀ᶠ n in atTop, (l n + 1 : ℝ) ≤ D * (W n : ℝ))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hScale : ∀ᶠ n in atTop, (W n : ℝ) * (l n + 1 : ℝ) * ε n ^ 2 = 1)
    (z : ℕ → Fin k → ℂ) (a : ∀ n, Fin (l n + 1) → ℂ)
    (hza : ∀ᶠ n in atTop, ∀ i j, ‖z n j - a n i‖ ≤ B)
    (Y : ∀ n, Fin (l n + 1) → ComplexUnitary (Fin k))
    (S : ∀ n, Fin (l n + 1) → Set (HermitianMatrixCoordinates k))
    (hS : ∀ n i, MeasurableSet (S n i))
    (hPos : ∀ n i, ∀ x ∈ S n i, (hermitianMatrixOfCoordinates x).PosDef) :
    Tendsto (fun n => ∫⁻ R : Fin (l n + 1) → M in crossoverWishartRadiusBadSet r,
      ∏ i, crossoverWishartRadiusDefectWeight r (C * (1 + (l n + 1 : ℝ)) ^ 2) p (R i)
        ∂Measure.pi (fun i => ginibreSpatialOrdinaryRadialMeasure (W n : ℝ) (W n - k)
          (fun j => (ε n : ℂ) * (z n j - a n i)) (Y n) i (S n i))) atTop (𝓝 0) := by
  let J (n : ℕ) := Fin (l n + 1)
  let Δ (n : ℕ) := (((|ε n| * B) ^ 2 : ℝ) : ℂ) • (1 : M)
  have hΔ : Tendsto Δ atTop (𝓝 0) := by
    have hReal : Tendsto (fun n => (|ε n| * B) ^ 2) atTop (𝓝 0) := by
      simpa only [abs_zero, zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using (hε.abs.mul_const B).pow 2
    have hc := (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hReal
    simpa only [Δ, Function.comp_apply, Complex.ofReal_zero, zero_smul] using hc.smul_const (1 : M)
  have hCard : ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ D * (W n : ℝ) := by
    simpa only [J, Fintype.card_fin, Nat.cast_succ] using hRatio
  let μ (n : ℕ) := Measure.pi (fun _ : J n =>
    (ginibreScaledWishartLaw (W n : ℝ) (W n) k).map (fun R => R - Δ n))
  let f (n : ℕ) (R : J n → M) :=
    ∏ i, crossoverWishartRadiusDefectWeight r (C * (1 + (l n + 1 : ℝ)) ^ 2) p (R i)
  let c := ENNReal.ofReal (Real.exp ((k : ℝ) * B ^ 2))
  have hLimit : Tendsto (fun n => c * ∫⁻ R in crossoverWishartRadiusBadSet r, f n R ∂μ n) atTop (𝓝 0) := by
    have h := tendsto_setLIntegral_crossoverWishartRadiusDefectWeight_shifted_zero hk p hr hC hD W hW J hCard Δ hΔ
    have h₁ := ENNReal.Tendsto.const_mul (a := c) h (Or.inr ENNReal.ofReal_ne_top)
    simpa only [J, μ, f, Fintype.card_fin, Nat.cast_succ, mul_zero] using h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hL, hScale, hza, hW.eventually_ge_atTop k] with n hl hs hz hkW
  have hW₀ : (0 : ℝ) < W n := by exact_mod_cast hk.trans_le hkW
  have hDom := measure_pi_ginibreSpatialOrdinaryRadialMeasure_le hl (W n : ℝ) hW₀ (W n - k)
    (z n) (a n) (ε n) hs hB hz (Y n) (S n) (hS n) (hPos n)
  rw [Nat.add_sub_of_le hkW] at hDom
  have hInt := lintegral_mono' (Measure.restrict_mono (show crossoverWishartRadiusBadSet (J := J n) r ⊆
      crossoverWishartRadiusBadSet (J := J n) r from Subset.rfl) hDom) (show f n ≤ f n from le_rfl)
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at hInt
  exact hInt

end NHBandPoisson
