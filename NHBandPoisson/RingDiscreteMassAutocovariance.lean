module

public import NHBandPoisson.CriticalRingExpectedCovarianceInterpolation

/-! The finite trigonometric interpolant agrees at every grid
point with the actual window-averaged block mass covariance. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate Topology

namespace NHBandPoisson

theorem fourier_blockCoordinate_bmod {L : ℕ} [NeZero L] (j : ℤ) (a : Fin L) :
    fourier (j.bmod L) (blockCoordinate a : UnitAddCircle) =
      fourier j (blockCoordinate a : UnitAddCircle) := by
  conv_rhs => rw [← Int.bmod_add_bdiv j L,fourier_add,
    fourier_blockCoordinate_dvd_eq_one (dvd_mul_right _ _),mul_one]

theorem sum_ringSignedMassPower_character {L : ℕ} [NeZero L] (x : Fin L → ℝ) (a : Fin L) :
    (∑ j ∈ ringSignedFrequencies L, (ringSignedMassPower x j:ℂ)*fourier j (blockCoordinate a : UnitAddCircle)) =
      (L:ℂ)⁻¹*∑ b : Fin L, (((x (b+a)-1)*(x b-1):ℝ):ℂ) := by
  have hSum :
      (∑ j ∈ ringSignedFrequencies L, (ringSignedMassPower x j:ℂ)*fourier j (blockCoordinate a : UnitAddCircle)) =
        ∑ k : Fin L, blockMassVectorFourierCoordinate (k.val:ℤ) (cyclicBlockMassShift a x) *
          conj (blockMassVectorFourierCoordinate (k.val:ℤ) x) := by
    unfold ringSignedFrequencies
    rw [Finset.sum_image (injective_ringSignedFrequency L).injOn]
    apply Finset.sum_congr rfl
    intro k _
    have hK : (k.val:ℤ).bmod L ∈ ringSignedFrequencies L :=
      Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
    rw [ringSignedMassPower,ite_eq_left hK,blockMassVectorFourierCoordinate_bmod,
      fourier_blockCoordinate_bmod,blockMassVectorFourierCoordinate_shift,Complex.ofReal_pow,← Complex.mul_conj']
    ring
  rw [hSum,sum_blockMassVectorFourierCoordinate_mul_conj]
  simp only [cyclicBlockMassShift,Complex.ofReal_mul]

theorem ringWindowCovarianceFourierPath_apply_grid {W L : ℕ} [NeZero L] (left : Bool)
    {U : Set ℂ} (hU : MeasurableSet U) (a : Fin L) :
    ringWindowCovarianceFourierPath W L left U (blockCoordinate a : UnitAddCircle) =
      ∫ x, (((x a-1)*(x 0-1):ℝ):ℂ)
        ∂(ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ)) := by
  let P := ringWindowPhysicalBlockMassProbability W L left U
  let μ := (P : Measure (Fin L → ℝ))
  let F (j : ℤ) (x : Fin L → ℝ) : ℂ :=
    (ringSignedMassPower x j:ℂ)*fourier j (blockCoordinate a : UnitAddCircle)
  let H (b : Fin L) (x : Fin L → ℝ) : ℂ := (((x (b+a)-1)*(x b-1):ℝ):ℂ)
  have hF (j : ℤ) : Integrable (F j) μ := by
    have hC : Continuous (F j) := (Complex.continuous_ofReal.comp (continuous_ringSignedMassPower j)).mul_const _
    apply Integrable.of_bound hC.aestronglyMeasurable 1
    filter_upwards [ae_ringWindowPhysicalBlockMassProbability_fourier_norm_le_one W L left U j] with x hx
    change ‖F j x‖ ≤ 1
    unfold F
    rw [norm_mul,Complex.norm_real,show ‖fourier j (blockCoordinate a : UnitAddCircle)‖ = 1 from Circle.norm_coe _,
      mul_one,Real.norm_of_nonneg (ringSignedMassPower_nonneg x j)]
    by_cases hj : j ∈ ringSignedFrequencies L
    · rw [ringSignedMassPower,ite_eq_left hj]
      exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (one_pow 2)
    · simp [ringSignedMassPower,ite_eq_right hj]
  have hH (b : Fin L) : Continuous (H b) := Complex.continuous_ofReal.comp
    (((continuous_apply (b+a)).sub continuous_const).mul ((continuous_apply b).sub continuous_const))
  have hNorm :
      ∀ᵐ x ∂μ, ∀ b : Fin L, ‖blockMassVectorFourierCoordinate (b.val:ℤ) x‖ ≤ 1 :=
    ae_all_iff.mpr fun b ↦ ae_ringWindowPhysicalBlockMassProbability_fourier_norm_le_one W L left U (b.val:ℤ)
  have hI (b : Fin L) : Integrable (H b) μ := by
    apply Integrable.of_bound (hH b).aestronglyMeasurable ((L:ℝ)^2)
    filter_upwards [hNorm] with x hx
    have hS := sum_sq_blockMassVectorFourierCoordinate x
    have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
    have he : (∑ c : Fin L, (x c-1)^2) =
        (L:ℝ)*(∑ c : Fin L, ‖blockMassVectorFourierCoordinate (c.val:ℤ) x‖^2) := by
      rw [hS,← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul]
    have hB : (∑ c : Fin L, (x c-1)^2) ≤ (L:ℝ)^2 := by
      rw [he,pow_two]
      apply mul_le_mul_of_nonneg_left _ hL.le
      calc
        _ ≤ ∑ _ : Fin L, (1:ℝ) := Finset.sum_le_sum fun c _ ↦
          (pow_le_pow_left₀ (norm_nonneg _) (hx c) 2).trans_eq (one_pow 2)
        _ = _ := by simp
    have h1 := (Finset.single_le_sum (fun c _ ↦ sq_nonneg (x c-1)) (Finset.mem_univ (b+a))).trans hB
    have h2 := (Finset.single_le_sum (fun c _ ↦ sq_nonneg (x c-1)) (Finset.mem_univ b)).trans hB
    dsimp only [H]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
    nlinarith only [h1,h2,sq_nonneg (|x (b+a)-1|-|x b-1|),sq_abs (x (b+a)-1),sq_abs (x b-1)]
  have hEq (b : Fin L) : (∫ x, H b x ∂μ) = ∫ x, H 0 x ∂μ := by
    let T := cyclicBlockMassShift b
    have hMap : μ.map T = μ :=
      congrArg ProbabilityMeasure.toMeasure (ringWindowPhysicalBlockMassProbability_map_shift b left hU)
    calc
      _ = ∫ x, H 0 (T x) ∂μ := by
        apply integral_congr_ae
        apply ae_of_all
        intro x
        simp only [H,T,cyclicBlockMassShift,zero_add,add_comm a b]
      _ = ∫ x, H 0 x ∂μ.map T :=
        (integral_map (measurable_cyclicBlockMassShift b).aemeasurable (hH 0).aestronglyMeasurable).symm
      _ = _ := by rw [hMap]
  calc
    _ = ∑ j ∈ ringSignedFrequencies L, ∫ x, F j x ∂μ := by
      unfold ringWindowCovarianceFourierPath
      rw [ContinuousMap.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      simp only [ContinuousMap.smul_apply,smul_eq_mul,F,ringWindowExpectedSignedMassPower,μ,P,
        integral_mul_const,integral_complex_ofReal]
    _ = ∫ x, ∑ j ∈ ringSignedFrequencies L, F j x ∂μ :=
      (integral_finsetSum _ (fun j _ ↦ hF j)).symm
    _ = ∫ x, (L:ℂ)⁻¹*∑ b, H b x ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x ↦ sum_ringSignedMassPower_character x a)
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum _ (fun b _ ↦ hI b)]
      simp only [hEq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast NeZero.ne L : (L:ℂ) ≠ 0),one_mul]
      simp only [H,zero_add,μ,P]

theorem norm_ringWindowGridCovariance_sub_le {W L : ℕ} [NeZero L] (left : Bool)
    {U : Set ℂ} (hU : MeasurableSet U) (a : Fin L) (K : C(UnitAddCircle, ℂ)) :
    ‖(∫ x, (((x a-1)*(x 0-1):ℝ):ℂ)
        ∂(ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ))) -
      K (blockCoordinate a : UnitAddCircle)‖ ≤ ‖ringWindowCovarianceFourierPath W L left U-K‖ := by
  rw [← ringWindowCovarianceFourierPath_apply_grid left hU a]
  exact (ringWindowCovarianceFourierPath W L left U-K).norm_coe_le_norm
    (blockCoordinate a : UnitAddCircle)

theorem tendsto_ringWindowGridCovariance_of_interpolation
    (W L : ℕ → ℕ) [∀ n, NeZero (L n)] (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    {K : C(UnitAddCircle, ℂ)}
    (hK : Tendsto (fun n ↦ ringWindowCovarianceFourierPath (W n) (L n) left (U n)) atTop (𝓝 K))
    (a : ∀ n, Fin (L n)) {t : UnitAddCircle}
    (ha : Tendsto (fun n ↦ (blockCoordinate (a n) : UnitAddCircle)) atTop (𝓝 t)) :
    Tendsto (fun n ↦ ∫ x, (((x (a n)-1)*(x 0-1):ℝ):ℂ)
      ∂(ringWindowPhysicalBlockMassProbability (W n) (L n) left (U n) : Measure (Fin (L n) → ℝ)))
      atTop (𝓝 (K t)) := by
  have h := (tendsto_iff_dist_tendsto_zero.mp hK).add
    (tendsto_iff_dist_tendsto_zero.mp ((K.continuous.tendsto t).comp ha))
  rw [add_zero] at h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) h
  calc
    _ ≤ dist (∫ x, (((x (a n)-1)*(x 0-1):ℝ):ℂ)
        ∂(ringWindowPhysicalBlockMassProbability (W n) (L n) left (U n) : Measure (Fin (L n) → ℝ)))
        (K (blockCoordinate (a n) : UnitAddCircle)) +
      dist (K (blockCoordinate (a n) : UnitAddCircle)) (K t) := dist_triangle _ _ _
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      rw [dist_eq_norm,dist_eq_norm]
      exact norm_ringWindowGridCovariance_sub_le left (hU n) (a n) K

end NHBandPoisson
