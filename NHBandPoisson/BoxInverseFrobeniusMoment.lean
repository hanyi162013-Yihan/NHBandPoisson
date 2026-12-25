module

public import NHBandPoisson.BlockDecaySum

/-! Summed Green block decay gives a moment bound on the full inverse. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem matrixSquareMass_eq_sum_blocks (A : BandMatrix W ℓ) :
    matrixSquareMass A = ∑ b : Fin ℓ, ∑ c : Fin ℓ, matrixSquareMass (extractBlock A b c) := by
  unfold matrixSquareMass
  rw [Fintype.sum_prod_type]
  have h (c : Fin ℓ) (j : Fin W) :
      (∑ u : Site W ℓ, ‖A u (c,j)‖^2)=∑ b : Fin ℓ, ∑ i : Fin W, ‖A (b,i) (c,j)‖^2 :=
    Fintype.sum_prod_type _
  simp_rw [h,extractBlock,Matrix.of_apply]
  calc
    _ = ∑ c : Fin ℓ, ∑ b : Fin ℓ, ∑ j : Fin W, ∑ i : Fin W, ‖A (b,i) (c,j)‖^2 := by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem squareMassPower_le_sum_blocks (A : BandMatrix W ℓ) {p : ℝ} (hp : 0<p) (hp' : p≤1) :
    squareMassPower p A≤∑ b : Fin ℓ, ∑ c : Fin ℓ, squareMassPower p (extractBlock A b c) := by
  let f (b c : Fin ℓ) := matrixSquareMass (extractBlock A b c)
  unfold squareMassPower
  rw [matrixSquareMass_eq_sum_blocks]
  have hS (b : Fin ℓ) : 0≤∑ c, f b c := Finset.sum_nonneg fun _ _ ↦ matrixSquareMass_nonneg _
  refine (ENNReal.ofReal_le_ofReal (real_finset_sum_rpow_le Finset.univ
    (fun b ↦ ∑ c, f b c) (fun b _ ↦ hS b) hp hp')).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ Real.rpow_nonneg (hS b) _)]
  apply Finset.sum_le_sum
  intro b _
  refine (ENNReal.ofReal_le_ofReal (real_finset_sum_rpow_le Finset.univ (f b)
    (fun _ _ ↦ matrixSquareMass_nonneg _) hp hp')).trans_eq ?_
  exact ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (matrixSquareMass_nonneg _) _)

theorem lintegral_boxResolventSquareMassPower_le_sum (μ : Measure (BandMatrix W ℓ)) (z : ℂ)
    {p : ℝ} (hp : 0<p) (hp' : p≤1) :
    (∫⁻ A, squareMassPower p (shiftedBandMatrix A z)⁻¹ ∂μ) ≤
      ∑ b : Fin ℓ, ∑ c : Fin ℓ, boxResolventBlockMoment μ b c z p := by
  let f (b c : Fin ℓ) (A : BandMatrix W ℓ) := squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ b c)
  have hf (b c : Fin ℓ) : Measurable (f b c) := measurable_boxResolventBlockFactor W b c z p
  calc
    _ ≤ ∫⁻ A, ∑ b : Fin ℓ, ∑ c : Fin ℓ, f b c A ∂μ :=
      lintegral_mono fun A ↦ squareMassPower_le_sum_blocks _ hp hp'
    _ = _ := by
      rw [lintegral_finsetSum _ (fun b _ ↦ Finset.measurable_fun_sum _ fun c _ ↦ hf b c)]
      exact Finset.sum_congr rfl fun b _ ↦ lintegral_finsetSum _ (fun c _ ↦ hf b c)

theorem lintegral_boxResolventSquareMassPower_le_decay (μ : Measure (BandMatrix W ℓ)) (z : ℂ)
    {p : ℝ} (hp : 0<p) (hp' : p≤1) (d : Fin ℓ → Fin ℓ → ℕ) (C t M : ℝ) (hC : 0≤C)
    (hDecay : ∀ b c, boxResolventBlockMoment μ b c z p≤ENNReal.ofReal (C*Real.exp (-t*(d b c : ℝ))))
    (hS : ∀ b, (∑ c, Real.exp (-t*(d b c : ℝ)))≤M) :
    (∫⁻ A, squareMassPower p (shiftedBandMatrix A z)⁻¹ ∂μ)≤ENNReal.ofReal (C*(ℓ : ℝ)*M) := by
  have hSum (b : Fin ℓ) : (∑ c, boxResolventBlockMoment μ b c z p)≤ENNReal.ofReal (C*M) := by
    calc
      _ ≤ ∑ c, ENNReal.ofReal (C*Real.exp (-t*(d b c : ℝ))) :=
        Finset.sum_le_sum fun c _ ↦ hDecay b c
      _ = ENNReal.ofReal (C*∑ c, Real.exp (-t*(d b c : ℝ))) := by
        rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hS b) hC)
  refine (lintegral_boxResolventSquareMassPower_le_sum μ z hp hp').trans ?_
  calc
    _ ≤ ∑ _b : Fin ℓ, ENNReal.ofReal (C*M) := Finset.sum_le_sum fun b _ ↦ hSum b
    _ = (ℓ : ℝ≥0∞)*ENNReal.ofReal (C*M) := by simp [nsmul_eq_mul]
    _ = _ := by
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

theorem lintegral_ringResolventSquareMassPower_largeWidth {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C>0, ∃ W₀ : ℕ, ∀ W≥W₀, 2≤W → ∀ z : ℂ, ‖z‖^2≤1-δ → ∀ m : ℕ,
      (∫⁻ A, squareMassPower (3/4) (shiftedBandMatrix A z)⁻¹ ∂matrixLaw W (m+3)) ≤
        ENNReal.ofReal (C*(W : ℝ)^17*(m+3 : ℕ)* min (↑(m+3 : ℕ)) (2*(1+64*(W : ℝ)))) := by
  obtain ⟨C,hC,W₀,h⟩ := ringBoxResolventBlockMoment_spatialDecay_largeWidth hδ hδ'
  refine ⟨C,hC,W₀,?_⟩
  intro W hW hW2 z hz m
  let t := (64*(W : ℝ))⁻¹
  have ht : 0<t := by unfold t; positivity
  have hI : t⁻¹=64*(W : ℝ) := inv_inv _
  have hDecay (b c : Fin (m+3)) : boxResolventBlockMoment (matrixLaw W (m+3)) b c z (3/4) ≤
      ENNReal.ofReal ((C*(W : ℝ)^17)*Real.exp (-t*(cyclicBlockDistance b c : ℝ))) := by
    have he : -t*(cyclicBlockDistance b c : ℝ) =
        -(cyclicBlockDistance b c : ℝ)/(64*(W : ℝ)) := by unfold t; ring
    rw [he]
    exact h W hW hW2 z hz m b c
  refine lintegral_boxResolventSquareMassPower_le_decay _ z (by norm_num) (by norm_num)
    cyclicBlockDistance (C*(W : ℝ)^17) t _ (by positivity) hDecay ?_
  intro b
  simpa only [hI] using sum_cyclicBlockDecay_le b ht

theorem lintegral_openResolventSquareMassPower_largeWidth {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ C>0, ∃ W₀ : ℕ, ∀ W≥W₀, 2≤W → ∀ z : ℂ, ‖z‖^2≤1-δ → ∀ ℓ : ℕ,
      (∫⁻ A, squareMassPower (3/4) (shiftedBandMatrix A z)⁻¹ ∂openMatrixLaw W ℓ) ≤
        ENNReal.ofReal (C*(W : ℝ)^14*(ℓ : ℝ)*min (ℓ : ℝ) (2*(1+64*(W : ℝ)))) := by
  obtain ⟨C,hC,W₀,h⟩ := openBoxResolventBlockMoment_spatialDecay_largeWidth hδ hδ'
  refine ⟨C,hC,W₀,?_⟩
  intro W hW hW2 z hz ℓ
  let t := (64*(W : ℝ))⁻¹
  have ht : 0<t := by unfold t; positivity
  have hI : t⁻¹=64*(W : ℝ) := inv_inv _
  have hDecay (b c : Fin ℓ) : boxResolventBlockMoment (openMatrixLaw W ℓ) b c z (3/4) ≤
      ENNReal.ofReal ((C*(W : ℝ)^14)*Real.exp (-t*(openBlockDistance b c : ℝ))) := by
    have he : -t*(openBlockDistance b c : ℝ)=
        -(openBlockDistance b c : ℝ)/(64*(W : ℝ)) := by unfold t; ring
    rw [he]
    exact h W hW hW2 z hz ℓ b c
  refine lintegral_boxResolventSquareMassPower_le_decay _ z (by norm_num) (by norm_num)
    openBlockDistance (C*(W : ℝ)^14) t _ (by positivity) hDecay ?_
  intro b
  simpa only [hI] using sum_openBlockDecay_le b ht

end NHBandPoisson
