module

public import NHBandPoisson.RevisedCoreResponse

/-! Average the conditional response estimate on the open chain.
Its normalized Hilbert–Schmidt norm is controlled by the mean of
the 2W normalized columns with source at a physical end. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

def revisedCoreEndNorm (hn : 2 ≤ n) (k : Fin n) (w : ℂ) (i : Site W 2) (X : BandMatrix W n) :=
  ENNReal.ofReal (revisedCoreNorm (Function.Embedding.refl _) (revisedCoreEnds W hn i) k 0
    (revisedCoreCompletion w X))

theorem measurable_revisedCoreEndNorm (hn : 2 ≤ n) (k : Fin n) (w : ℂ) (i : Site W 2) :
    Measurable (revisedCoreEndNorm hn k w i) :=
  ((measurable_revisedCoreNorm _ _ _ _).comp
    (show Continuous (revisedCoreCompletion (W:=W) (n:=n) w) from
      continuous_id.add continuous_const).measurable).ennreal_ofReal

theorem ae_revisedCoreRefill_det (hW : 0 < W) (hn : 2 ≤ n) (w : ℂ) :
    ∀ᵐ x ∂openSampleLaw W n, ∀ᵐ Z ∂revisedCoreEndLaw W,
      (revisedCoreCompletion w (revisedCoreRefill hn x Z)).det ≠ 0 :=
  Measure.ae_ae_of_ae_prod ((revisedCoreRefill_preserving W hn).quasiMeasurePreserving.ae
    (ae_revisedCoreCompletion_det hW w))

theorem ae_revisedCoreEndMap_eq (hW : 0 < W) (hn : 2 ≤ n) (k : Fin n) (w : ℂ) :
    ∀ᵐ X ∂openMatrixLaw W n, ∀ v : BandVector W n,
    (∀ i : Site W n, ¬ revisedCoreEnd i.1 → (shiftedBandMatrix X w *ᵥ v) i = 0) →
    revisedCoreWindow k v =
      (revisedCoreEndMap hn k w 0 X).toEuclideanLin
        (WithLp.toLp 2 (v ∘ revisedCorePair W hn 0)) +
      (revisedCoreEndMap hn k w 1 X).toEuclideanLin
        (WithLp.toLp 2 (v ∘ revisedCorePair W hn 1)) := by
  have hD := ae_revisedCoreDirichlet_det (n:=n) hW w
  rw [openMatrixLaw,(measurableEmbedding_assembleOpen W n).ae_map_iff] at hD ⊢
  filter_upwards [hD,ae_revisedCoreRefill_det hW hn w] with x hx hZ
  obtain ⟨Z,hY⟩ := hZ.exists
  have hu := revisedCoreRefill_right_inverse hn w x hx Z hY
  exact revisedCoreEndMap_eq hn k w _ hx
    (revisedCoreGram_unit _ Z (Matrix.isUnit_det_of_right_inverse hu).ne_zero)

theorem revisedCoreEndMap_conditional (hW : 0 < W) (hn : 2 ≤ n) (k : Fin n) (w : ℂ)
    (b : Fin 2) (x : OpenDirectedEntry W n → ℂ)
    (hx : (revisedCoreDirichlet w (assembleOpen x)).det ≠ 0)
    (hZ : ∀ᵐ Z ∂revisedCoreEndLaw W, (revisedCoreCompletion w (revisedCoreRefill hn x Z)).det ≠ 0) :
    ENNReal.ofReal ((W:ℝ)/16) *
      ENNReal.ofReal (revisedCoreHS W (revisedCoreEndMap hn k w b (assembleOpen x))) ≤
      ENNReal.ofReal 8 * ∑ i, ∫⁻ Z, revisedCoreEndNorm hn k w i (revisedCoreRefill hn x Z)
        ∂revisedCoreEndLaw W := by
  let V := revisedCoreTraces hn w (assembleOpen x)
  let P := revisedCoreTarget hn k w (assembleOpen x)
  let t := (Real.sqrt W)⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  have hdet : ∀ᵐ Z ∂revisedCoreEndLaw W, (revisedCoreRestrict V Z).det ≠ 0 := by
    filter_upwards [hZ] with Z hY
    exact (Matrix.isUnit_det_of_right_inverse
      (revisedCoreRefill_right_inverse hn w x hx Z hY)).ne_zero
  have hm := mul_le_mul_of_nonneg_left (revisedCoreEvaluator_mean hW P V hdet b)
    (show 0 ≤ ENNReal.ofReal t from zero_le)
  rw [mul_comm _ (ENNReal.ofReal ((W:ℝ)/16)),mul_left_comm,
    ← ENNReal.ofReal_mul ht,mul_left_comm _ (ENNReal.ofReal 8),Finset.mul_sum] at hm
  unfold revisedCoreHS
  rw [div_eq_inv_mul _ (Real.sqrt W)]
  refine hm.trans_eq ?_
  apply congrArg (ENNReal.ofReal 8 * ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [hZ] with Z hY
  rw [← ENNReal.ofReal_mul ht,mul_comm]
  exact congrArg ENNReal.ofReal ((div_eq_mul_inv _ _).symm.trans
    (revisedCoreRefill_response hn k w x hx Z hY i))

theorem revisedCoreEndMap_average (hW : 0 < W) (hn : 2 ≤ n) (k : Fin n) (w : ℂ)
    (b : Fin 2) :
    ENNReal.ofReal ((W:ℝ)/16) *
      (∫⁻ X, ENNReal.ofReal (revisedCoreHS W (revisedCoreEndMap hn k w b X)) ∂openMatrixLaw W n) ≤
      ENNReal.ofReal 8 * ∑ i, ∫⁻ X, revisedCoreEndNorm hn k w i X ∂openMatrixLaw W n := by
  let F (X : BandMatrix W n) := ENNReal.ofReal (revisedCoreHS W (revisedCoreEndMap hn k w b X))
  let G (X : BandMatrix W n) := ENNReal.ofReal 8 * ∑ i, revisedCoreEndNorm hn k w i X
  have mF : Measurable F := ((measurable_matrixSquareMass.comp
    (measurable_revisedCoreEndMap W hn k w b)).sqrt.div_const _).ennreal_ofReal
  have mG : Measurable G := measurable_const.mul
    (Finset.measurable_fun_sum _ fun i _ ↦ measurable_revisedCoreEndNorm hn k w i)
  have hG : (∫⁻ X, G X ∂openMatrixLaw W n) =
      ENNReal.ofReal 8 * ∑ i, ∫⁻ X, revisedCoreEndNorm hn k w i X ∂openMatrixLaw W n := by
    unfold G
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ (fun i _ ↦ measurable_revisedCoreEndNorm hn k w i)]
  have hA : MeasurePreserving assembleOpen (openSampleLaw W n) (openMatrixLaw W n) :=
    ⟨(continuous_assembleOpen W n).measurable,rfl⟩
  have hR := revisedCoreRefill_preserving W hn
  change ENNReal.ofReal ((W:ℝ)/16) * (∫⁻ X, F X ∂openMatrixLaw W n) ≤ _
  rw [← hG,← hA.lintegral_comp mF,← hR.lintegral_comp mG,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_prod _ (show Measurable (fun p ↦ G (Function.uncurry (revisedCoreRefill hn) p)) from
      mG.comp hR.measurable).aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [hA.quasiMeasurePreserving.ae (ae_revisedCoreDirichlet_det hW w),
    ae_revisedCoreRefill_det hW hn w] with x hx hZ
  have mR : Measurable (revisedCoreRefill hn x) :=
    hR.measurable.comp (measurable_const.prodMk measurable_id)
  simp only [G,Function.uncurry]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun i _ ↦ show Measurable (fun Z ↦ revisedCoreEndNorm hn k w i (revisedCoreRefill hn x Z)) from
      (measurable_revisedCoreEndNorm hn k w i).comp mR)]
  exact revisedCoreEndMap_conditional hW hn k w b x hx hZ

theorem revisedCoreEndMap_mean_le (hW : 0 < W) (hn : 2 ≤ n) (k : Fin n) (w : ℂ)
    (b : Fin 2) {C : ℝ}
    (h : ∀ i : Site W 2, (∫⁻ X, revisedCoreEndNorm hn k w i X ∂openMatrixLaw W n) ≤
      ENNReal.ofReal C) :
    (∫⁻ X, ENNReal.ofReal (revisedCoreHS W (revisedCoreEndMap hn k w b X)) ∂openMatrixLaw W n) ≤
      ENNReal.ofReal (256*C) := by
  apply (ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal ((W:ℝ)/16) ≠ 0)
    ENNReal.ofReal_ne_top).mp
  refine (revisedCoreEndMap_average hW hn k w b).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h i) zero_le).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

end NHBandPoisson
