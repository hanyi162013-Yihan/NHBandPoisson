module

public import NHBandPoisson.QuadraticOpenBulkGaussianCoupling
public import NHBandPoisson.QuadraticRingBridgePathLimit
public import NHBandPoisson.GaussianRealCenteredOrdinaryMoments

/-! The boundary covariance update has vanishing effect on the
uniformly scaled centered open path. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix NNReal

namespace NHBandPoisson

theorem norm_quadraticRingInterpolatedPath_le_sum_abs {ℓ : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (v : EuclideanSpace ℝ (Fin ℓ)) :
    ‖quadraticRingInterpolatedPath ℓ c v‖ ≤ c * ∑ i, |v i| := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).mpr
  intro t
  rw [quadraticRingInterpolatedPath_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  have hl := quadraticRingPrefixWeight_nonneg ℓ (t : ℝ) i
  have hu := quadraticRingPrefixWeight_le_one ℓ (t : ℝ) i
  unfold quadraticRingCenteredPrefixWeight
  exact abs_le.mpr ⟨by linarith only [hl, t.property.2], by linarith only [hu, t.property.1]⟩

def quadraticOpenBulkCenteredPathLaw (q W : ℝ) (n : ℕ) :
    ProbabilityMeasure C(unitInterval, ℝ) :=
  let μ := quadraticOpenBulkIncrementLaw q W n
  let T := quadraticRingInterpolatedPath (n + 1) (Real.sqrt (W / ((n + 1 : ℕ) : ℝ)))
  let _ : IsProbabilityMeasure μ := by unfold μ quadraticOpenBulkIncrementLaw; infer_instance
  observationLaw μ T.continuous.measurable

private theorem map_add_direction_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) (ν : Measure ℝ) [IsProbabilityMeasure ν] (v : E) :
    (μ.prod ν).map (fun p : E × ℝ ↦ p.1 + p.2 • v) =
      μ ∗ ν.map (fun z : ℝ ↦ z • v) := by
  have h : Measurable (fun z : ℝ ↦ z • v) := (continuous_id.smul continuous_const).measurable
  have hp := Measure.map_prod_map μ ν measurable_id h
  rw [Measure.map_id] at hp
  have hm : Measurable (Prod.map id (fun z : ℝ ↦ z • v) : E × ℝ → E × E) :=
    measurable_fst.prodMk (h.comp measurable_snd)
  unfold Measure.conv
  rw [hp, Measure.map_map measurable_add hm]
  rfl

private theorem openBulkPathGaussianTail (v : ℝ≥0) {r ε : ℝ} (hε : 0 < ε) :
    (gaussianReal 0 v).real {s : ℝ | ε < r * |s|} ≤ r ^ 2 * (v : ℝ) / ε ^ 2 := by
  let μ := gaussianReal 0 v
  let g (s : ℝ) := r ^ 2 * s ^ 2
  have hg : Integrable g μ :=
    (integrable_pow_of_memLp_four (memLp_id_gaussianReal 4) (by decide : 2 ≤ 4)).const_mul _
  have hI : (∫ s, g s ∂μ) = r ^ 2 * (v : ℝ) := by
    unfold g
    rw [integral_const_mul]
    congr 1
    simpa only [sub_zero] using (gaussianReal_centered_ordinary_moments 0 v).2.2.1
  have hM := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun s ↦ mul_nonneg (sq_nonneg r) (sq_nonneg s)) hg (ε ^ 2)
  have hS : {s : ℝ | ε < r * |s|} ⊆ {s : ℝ | ε ^ 2 ≤ g s} := by
    intro s hs
    change ε < r * |s| at hs
    change ε ^ 2 ≤ r ^ 2 * s ^ 2
    have h := pow_le_pow_left₀ hε.le hs.le 2
    rwa [mul_pow, sq_abs] at h
  rw [hI] at hM
  exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    (by rw [mul_comm]; exact (mul_le_mul_of_nonneg_left (measureReal_mono hS) (sq_nonneg ε)).trans hM)

theorem exists_gaussianPathCoupling_of_rank_one {n : ℕ} {W t K B : ℝ} (hW : 0 < W)
    {U V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef) (v : Fin (n + 1) → ℝ)
    (hDelta : V - U = t • Matrix.vecMulVec v v)
    (hv : (∑ i, |v i|) ≤ K) (ht : |t| ≤ B)
    (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] C(unitInterval, ℝ))
    (hT : ∀ x, ‖T x‖ ≤ Real.sqrt (W / ((n + 1 : ℕ) : ℝ)) * ∑ i, |x i|) :
    let E := EuclideanSpace ℝ (Fin (n + 1)) × ℝ
    ∃ (μ : Measure E) (F G : E → C(unitInterval, ℝ)),
      IsProbabilityMeasure μ ∧ Measurable F ∧ Measurable G ∧
        μ.map F = (multivariateGaussian 0 (W⁻¹ • U)).map T ∧
        μ.map G = (multivariateGaussian 0 (W⁻¹ • V)).map T ∧
        ∀ ε : ℝ, 0 < ε → μ.real {p | ε < dist (F p) (G p)} ≤
          (K ^ 2 * B / ε ^ 2) / ((n + 1 : ℕ) : ℝ) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let u : E := WithLp.toLp 2 v
  let τ := (|t| / W).toNNReal
  let N := gaussianReal 0 τ
  let A := multivariateGaussian 0 (W⁻¹ • U)
  let D := multivariateGaussian 0 (W⁻¹ • V)
  let b := if 0 ≤ t then A else D
  let μ := b.prod N
  let X (p : E × ℝ) := if 0 ≤ t then p.1 else p.1 + p.2 • u
  let Y (p : E × ℝ) := if 0 ≤ t then p.1 + p.2 • u else p.1
  let m : ℝ := (n + 1 : ℕ)
  let c := Real.sqrt (W / m)
  have hm : 0 < m := by unfold m; positivity
  have hb : IsProbabilityMeasure b := by
    unfold b
    split_ifs
    · unfold A; infer_instance
    · unfold D; infer_instance
  let : IsProbabilityMeasure b := hb
  let : IsProbabilityMeasure μ := by unfold μ N; infer_instance
  have hadd : Continuous (fun p : E × ℝ ↦ p.1 + p.2 • u) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have hX : Measurable X := by unfold X; split_ifs; exacts [measurable_fst, hadd.measurable]
  have hY : Measurable Y := by unfold Y; split_ifs; exacts [hadd.measurable, measurable_fst]
  have hFst : μ.map Prod.fst = b := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hSnd : μ.map Prod.snd = N := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hAdd : μ.map (fun p : E × ℝ ↦ p.1 + p.2 • u) =
      b ∗ N.map (fun z : ℝ ↦ z • u) := map_add_direction_prod b N u
  have hτ : (τ : ℝ) = |t| / W := Real.coe_toNNReal _ (div_nonneg (abs_nonneg _) hW.le)
  have hscaled : W⁻¹ • V - W⁻¹ • U = (t / W) • Matrix.vecMulVec v v := by
    rw [← smul_sub, hDelta, smul_smul, div_eq_mul_inv, mul_comm]
  have hLarge (hs : 0 ≤ t) : D = A ∗ N.map (fun z : ℝ ↦ z • u) := by
    have h := multivariateGaussian_conv_gaussianRankOne (hU.smul (inv_nonneg.mpr hW.le)) v τ
    change A ∗ N.map (fun z : ℝ ↦ z • u) =
      multivariateGaussian 0 (W⁻¹ • U + (τ : ℝ) • Matrix.vecMulVec v v) at h
    rw [h, hτ, abs_of_nonneg hs, ← hscaled, add_sub_cancel]
  have hSmall (hs : t ≤ 0) : A = D ∗ N.map (fun z : ℝ ↦ z • u) := by
    have h := multivariateGaussian_conv_gaussianRankOne (hV.smul (inv_nonneg.mpr hW.le)) v τ
    change D ∗ N.map (fun z : ℝ ↦ z • u) =
      multivariateGaussian 0 (W⁻¹ • V + (τ : ℝ) • Matrix.vecMulVec v v) at h
    rw [h, hτ, abs_of_nonpos hs, neg_div, neg_smul, ← hscaled]
    unfold A
    congr 1
    abel
  have hMarginals : μ.map X = A ∧ μ.map Y = D := by
    by_cases hs : 0 ≤ t
    · simp only [X, Y, ite_eq_left hs]
      exact ⟨hFst.trans (ite_eq_left hs), hAdd.trans (by simpa only [b, ite_eq_left hs] using (hLarge hs).symm)⟩
    · simp only [X, Y, ite_eq_right hs]
      exact ⟨hAdd.trans (by simpa only [b, ite_eq_right hs] using (hSmall (le_of_not_ge hs)).symm),
        hFst.trans (ite_eq_right hs)⟩
  refine ⟨μ, T ∘ X, T ∘ Y, inferInstance, T.continuous.measurable.comp hX,
    T.continuous.measurable.comp hY, ?_, ?_, ?_⟩
  · rw [← Measure.map_map T.continuous.measurable hX, hMarginals.1]
  · rw [← Measure.map_map T.continuous.measurable hY, hMarginals.2]
  intro ε hε
  let r := c * K
  have hC : 0 ≤ c := Real.sqrt_nonneg _
  have hNorm : ‖T u‖ ≤ r := (hT u).trans (mul_le_mul_of_nonneg_left hv hC)
  have hD (p : E × ℝ) : dist (T (X p)) (T (Y p)) = |p.2| * ‖T u‖ := by
    by_cases hs : 0 ≤ t
    · simp only [X, Y, ite_eq_left hs, map_add, map_smul]
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    · simp only [X, Y, ite_eq_right hs, map_add, map_smul]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  let S : Set ℝ := {s | ε < r * |s|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hsub : {p : E × ℝ | ε < dist ((T ∘ X) p) ((T ∘ Y) p)} ⊆ Prod.snd ⁻¹' S := by
    intro p hp
    change ε < r * |p.2|
    exact (show ε < dist (T (X p)) (T (Y p)) from hp).trans_le
      (by rw [hD, mul_comm]; exact mul_le_mul_of_nonneg_right hNorm (abs_nonneg _))
  have hset : μ.real (Prod.snd ⁻¹' S) = N.real S := by
    unfold Measure.real
    rw [← Measure.map_apply measurable_snd hS, hSnd]
  have hτ' : (τ : ℝ) ≤ B / W := by rw [hτ]; exact div_le_div_of_nonneg_right ht hW.le
  calc
    _ ≤ μ.real (Prod.snd ⁻¹' S) := measureReal_mono hsub
    _ = N.real S := hset
    _ ≤ r ^ 2 * (τ : ℝ) / ε ^ 2 := openBulkPathGaussianTail τ hε
    _ ≤ r ^ 2 * (B / W) / ε ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτ' (sq_nonneg r)) (sq_nonneg ε)
    _ = _ := by
      unfold r
      rw [mul_pow, show c ^ 2 = W / m from Real.sq_sqrt (div_nonneg hW.le hm.le)]
      change (W / m * K ^ 2) * (B / W) / ε ^ 2 = (K ^ 2 * B / ε ^ 2) / m
      field_simp [hW.ne', hm.ne', hε.ne']

theorem exists_quadraticOpenBulk_centeredPathCoupling {q W : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hW : 0 < W) (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin (n + 1)) × ℝ
    ∃ (μ : Measure E) (F G : E → C(unitInterval, ℝ)),
      IsProbabilityMeasure μ ∧ Measurable F ∧ Measurable G ∧
        μ.map F = (quadraticRingInterpolatedPathLaw q W (n + 1) : Measure C(unitInterval, ℝ)) ∧
        μ.map G = (quadraticOpenBulkCenteredPathLaw q W n : Measure C(unitInterval, ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → μ.real {p | ε < dist (F p) (G p)} ≤
          (81 / ((1 - q) ^ 3 * ε ^ 2)) / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨v, t, hΔ, _, hv, ht⟩ := exists_open_bulk_inverse_boundary_update hq hq' n
  have hδ := sub_pos.mpr hq'
  have hRing := (posDef_flatScorePrecision hq hδ (sub_le_self 1 hq)
    (show q ≤ 1 - (1 - q) by linarith) (n + 1)).inv.posSemidef
  have hOpen := (posDef_quadraticOpenBulkPrecision hq hq' n).inv.posSemidef
  let c := Real.sqrt (W / ((n + 1 : ℕ) : ℝ))
  obtain ⟨μ, F, G, hμ, hF, hG, hLeft, hRight, hBound⟩ :=
    exists_gaussianPathCoupling_of_rank_one hW hRing hOpen v hΔ hv ht
      (quadraticRingInterpolatedPath (n + 1) c)
      (norm_quadraticRingInterpolatedPath_le_sum_abs (Real.sqrt_nonneg _))
  refine ⟨μ, F, G, hμ, hF, hG, hLeft, hRight, fun ε hε ↦ (hBound ε hε).trans_eq ?_⟩
  congr 1
  field_simp [hδ.ne', hε.ne']
  norm_num

end NHBandPoisson
