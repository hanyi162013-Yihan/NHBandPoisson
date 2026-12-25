module

public import NHBandPoisson.RevisedCoreCompletion

/-! Integrate the independent end row of the actual completed matrix.
The only remaining path input for (6.8) is the half-power mass ratio
with the spectral shift set to zero at both physical ends. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

set_option maxHeartbeats 950000 in
theorem revisedCore_diagonal_window_le_ratios (hW : 0 < W) (i : Site W n)
    (b : Fin n) (d : Site W n → ℂ) :
    (∫⁻ X, ENNReal.ofReal (revisedCoreNorm (Function.Embedding.refl _) i b 0
      (X + Matrix.diagonal d)) ∂openMatrixLaw W n) ≤
    ENNReal.ofReal (3 * Real.sqrt 3) * ∑ a ∈ revisedCoreBlocks b,
      ∫⁻ X, ENNReal.ofReal (probeMassRatio i a (pinnedRowCandidate (X + Matrix.diagonal d) 0 i))
        ∂openMatrixLaw W n := by
  let P : BoxEntrySupport W n := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let μ := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)
  let ν := Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)
  let Z := assembleSplitBoxRow P i
  let Q (X : BandMatrix W n) := X + Matrix.diagonal d
  let e := Function.Embedding.subtype (fun j ↦ P (i,j))
  let R (x : BoxRowExterior P i → ℂ) := Q (assembleBoxRowExterior P i x)
  let F (X : BandMatrix W n) := ENNReal.ofReal
    (revisedCoreNorm (Function.Embedding.refl _) i b 0 (Q X))
  let f a (X : BandMatrix W n) :=
    ENNReal.ofReal (probeMassRatio i a (pinnedRowCandidate (Q X) 0 i))
  let c := ENNReal.ofReal (3 * Real.sqrt 3)
  let G (X : BandMatrix W n) := c * ∑ a ∈ revisedCoreBlocks b, f a X
  have hQ : Continuous Q := continuous_id.add continuous_const
  have mZ : Measurable Z := (continuous_assembleSplitBoxRow P i).measurable
  have mF : Measurable F := ((measurable_revisedCoreNorm (Function.Embedding.refl _)
    i b 0).comp hQ.measurable).ennreal_ofReal
  have mf (a : Fin n) : Measurable (f a) :=
    (((continuous_blockMass a).measurable.div (continuous_blockMass i.1).measurable).sqrt.comp
      ((measurable_pinnedRowCandidate_fixedParameter 0 i).comp hQ.measurable)).ennreal_ofReal
  have mG : Measurable G := measurable_const.mul (Finset.measurable_fun_sum _ (fun a _ ↦ mf a))
  have hm : MeasurePreserving Z (μ.prod ν) (openMatrixLaw W n) :=
    ⟨mZ,(openMatrixLaw_eq_map_splitBoxRow W n i).symm⟩
  have hz (x y) : Q (Z (x,y)) = addGaussianRow (R x) i e y := by
    unfold Q Z R assembleSplitBoxRow addGaussianRow
    dsimp only [Q,e]
    abel
  have hminor : ∀ᵐ x ∂μ, (principalMinor (R x) i).det ≠ 0 := by
    have h := ae_revisedCore_diagonal_det hW d (Function.Embedding.subtype (fun j ↦ j ≠ i))
    have hh : ∀ᵐ p ∂μ.prod ν, (principalMinor (Q (Z p)) i).det ≠ 0 :=
      hm.quasiMeasurePreserving.ae h
    filter_upwards [Measure.ae_ae_of_ae_prod hh] with x hx
    obtain ⟨y,hy⟩ := hx.exists
    have he := shiftedPrincipalMinor_addGaussianRow (R x) 0 i e y
    simp only [shiftedBandMatrix,zero_smul,sub_zero] at he
    change (principalMinor (Q (Z (x,y))) i).det ≠ 0 at hy
    rwa [hz,he] at hy
  have he : (∫⁻ X, G X ∂openMatrixLaw W n) =
      c * ∑ a ∈ revisedCoreBlocks b, ∫⁻ X, f a X ∂openMatrixLaw W n := by
    unfold G
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun a _ ↦ mf a)),
      lintegral_finsetSum _ (fun a _ ↦ mf a)]
  change (∫⁻ X, F X ∂openMatrixLaw W n) ≤
    c * ∑ a ∈ revisedCoreBlocks b, ∫⁻ X, f a X ∂openMatrixLaw W n
  rw [← he,← hm.lintegral_comp mF,← hm.lintegral_comp mG,
    lintegral_prod _ (show Measurable (fun p ↦ F (Z p)) from mF.comp mZ).aemeasurable,
    lintegral_prod _ (show Measurable (fun p ↦ G (Z p)) from mG.comp mZ).aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [hminor] with x hx
  simp only [F,G,f,hz,pinnedRowCandidate_addGaussianRow,
    lintegral_const,measure_univ,mul_one]
  exact revisedCore_conditional hW i b (R x) hx

/-- The endpoint special case of (4.4). The deleted row lies in an
unshifted block. The other end is unshifted too. -/
def RevisedCoreEndpointRatio : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C > 0, ∃ c > 0, ∃ M : ℕ,
    ∀ W n : ℕ, M ≤ W → 1 ≤ W → W ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ,
    ∀ i : Site W n, revisedCoreEnd i.1 → ∀ a : Fin n,
    (∫⁻ X, ENNReal.ofReal (probeMassRatio i a (pinnedRowCandidate (revisedCoreCompletion w X) 0 i))
      ∂openMatrixLaw W n) ≤ ENNReal.ofReal (C * Real.exp (-(c/W)*(openBlockDistance i.1 a:ℝ)))

/-- The normalized version of the end-source column bound (6.8). -/
def RevisedCoreEndpointColumn : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C > 0, ∃ c > 0, ∃ M : ℕ,
    ∀ W n : ℕ, M ≤ W → 1 ≤ W → W ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ,
    ∀ i : Site W n, revisedCoreEnd i.1 → ∀ b : Fin n, ∀ l : ℕ,
    (∀ a ∈ revisedCoreBlocks b, l ≤ openBlockDistance i.1 a) →
    (∫⁻ X, ENNReal.ofReal (revisedCoreNorm (Function.Embedding.refl _) i b 0
      (revisedCoreCompletion w X)) ∂openMatrixLaw W n) ≤
      ENNReal.ofReal (C * Real.exp (-(c/W)*(l:ℝ)))

theorem revisedCoreEndpointColumn_of_ratio (h : RevisedCoreEndpointRatio) :
    RevisedCoreEndpointColumn := by
  intro δ hδ hδ'
  obtain ⟨C,hC,c,hc,M,hM⟩ := h δ hδ hδ'
  refine ⟨9 * Real.sqrt 3 * C,by positivity,c,hc,M,?_⟩
  intro W n hw hW hn hn' w hw' i hi b l hl
  let D := C * Real.exp (-(c/W)*(l:ℝ))
  have hD : 0 ≤ D := by unfold D; positivity
  have he (a : Fin n) (ha : a ∈ revisedCoreBlocks b) :
      (∫⁻ X, ENNReal.ofReal (probeMassRatio i a (pinnedRowCandidate
        (revisedCoreCompletion w X) 0 i)) ∂openMatrixLaw W n) ≤ ENNReal.ofReal D := by
    refine (hM W n hw hW hn hn' w hw' i hi a).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (hl a ha)) (neg_nonpos.mpr (by positivity)))) hC.le
  refine (revisedCore_diagonal_window_le_ratios hW i b (revisedCoreShift W n w)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum he) zero_le).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hD),← ENNReal.ofReal_mul (by positivity),
    Finset.sum_const,nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  have hcard : ((revisedCoreBlocks b).card:ℝ) ≤ 3 := by exact_mod_cast card_revisedCoreBlocks_le b
  calc
    _ ≤ 3 * Real.sqrt 3 * (3 * D) := by gcongr
    _ = _ := by unfold D; ring

end NHBandPoisson
