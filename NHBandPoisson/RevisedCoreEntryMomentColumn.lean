module

public import NHBandPoisson.RevisedCoreEntryMomentRatio
public import NHBandPoisson.OpenResolventEndpointColumn

/-! Section 6.2. Condition on the exterior of an arbitrary source row.
The active variance dominates the mass of its source block, giving a
three-halves moment estimate on the norm of any target block. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem revisedCore_open_block_pinned (hW : 0<W) (i : Site W n) (b : Fin n)
    (v : BandVector W n) (hp : 0<blockMass v i.1) :
    let s : ℝ := 2 * (((6 * (W:ℝ≥0))⁻¹ : ℝ≥0) : ℝ)
    let U := ∑ j : BoxRowColumns (fun p : Site W n × Site W n ↦ OpenAdjacent p.1.1 p.2.1) i,
      ‖v j.val‖^2
    (1 + (1 - (3/4:ℝ))⁻¹) * (restrictedMass (boxBlockSites W b) v / (s*U)) ^ (3/4:ℝ) ≤
      (5 * (3*(W:ℝ))^(3/4:ℝ)) * (probeMassRatio i b v)^(3/2:ℝ) := by
  intro s U
  have hs : 0<s := by unfold s; positivity
  have hsInv : s⁻¹=3*(W:ℝ) := by
    unfold s
    push_cast
    field_simp
    ring
  have hu : blockMass v i.1 ≤ U := blockMass_le_activeOpenRow v i
  have hb : 0 ≤ blockMass v b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd : blockMass v b / (s*U) ≤ (3*(W:ℝ)) * (blockMass v b / blockMass v i.1) := by
    refine (div_le_div_of_nonneg_left hb (mul_pos hs hp)
      (mul_le_mul_of_nonneg_left hu hs.le)).trans_eq ?_
    rw [← hsInv]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [restrictedMass_boxBlockSites,show 1+(1-(3/4:ℝ))⁻¹ = 5 by norm_num,
    revisedCore_ratio_pow,mul_assoc (5:ℝ),← Real.mul_rpow (by positivity) (div_nonneg hb hp.le)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hb
    (mul_nonneg hs.le (hp.le.trans hu))) hd (by norm_num)) (by norm_num)

theorem revisedCore_open_block_moment_le (hW : 0<W) (w : ℂ) (i : Site W n) (b : Fin n) :
    (∫⁻ X, ENNReal.ofReal ((blockMass ((shiftedBandMatrix X w)⁻¹.col i) b) ^ (3/4:ℝ))
      ∂openMatrixLaw W n) ≤
    ENNReal.ofReal (5 * (3*(W:ℝ))^(3/4:ℝ)) *
      ∫⁻ X, ENNReal.ofReal ((probeMassRatio i b (pinnedRowCandidate X w i)) ^ (3/2:ℝ))
        ∂openMatrixLaw W n := by
  let P : BoxEntrySupport W n := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let F (v : BandVector W n) := ENNReal.ofReal ((probeMassRatio i b v) ^ (3/2:ℝ))
  have hF : Measurable F := ((measurable_realRpow_const (3/2)).comp
    ((continuous_blockMass b).measurable.div
      (continuous_blockMass i.1).measurable).sqrt).ennreal_ofReal
  have hExt : ∀ᵐ x ∂Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W),
      (principalMinor (shiftedBandMatrix (assembleBoxRowExterior P i x) w) i).det ≠ 0 := by
    apply ae_boxRowExterior_minor_ne_zero
    unfold P
    rw [← openMatrixLaw_eq_map_splitBoxRow]
    exact ae_openShiftedPrincipalMinor_ne_zero hW w i
  have h := lintegral_boxResolventColumn_le P hW w i (Or.inl rfl) (boxBlockSites W b)
    (by norm_num : (0:ℝ) < 3/4) (by norm_num) hExt
  unfold P at h
  rw [← openMatrixLaw_eq_map_splitBoxRow] at h
  simp_rw [restrictedMass_boxBlockSites] at h
  refine h.trans ?_
  change _ ≤ ENNReal.ofReal (5 * (3*(W:ℝ))^(3/4:ℝ)) *
    ∫⁻ X, F (pinnedRowCandidate X w i) ∂openMatrixLaw W n
  rw [lintegral_openPinnedRowCandidate_eq_exterior w i F hF,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only [F]
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hp := revisedCore_open_block_pinned hW i b
    (pinnedRowCandidate (assembleBoxRowExterior P i x) w i) (blockMass_pinnedRowCandidate_pos _ w i)
  rwa [restrictedMass_boxBlockSites] at hp

/-- Retain both the geometric decay and the natural power of the bandwidth. -/
theorem revisedCore_open_block_moment {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C>0, ∀ᶠ W:ℕ in atTop, ∀ n:ℕ, W≤n → n≤W^2 → ∀ w∈bulk δ,
    ∀ i : Site W n, ∀ b : Fin n,
      (∫⁻ X, ENNReal.ofReal ((blockMass ((shiftedBandMatrix X w)⁻¹.col i) b) ^ (3/4:ℝ))
        ∂openMatrixLaw W n) ≤
      ENNReal.ofReal (C*(W:ℝ)^(3/4:ℝ) * Real.exp (-(openBlockDistance i.1 b:ℝ)/(32*W))) := by
  obtain ⟨C,hC,h⟩ := revisedCore_ratio_moment hδ hδ'
  refine ⟨5*(3:ℝ)^(3/4:ℝ)*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with W h hw n hn hn' w hw' i b
  refine (revisedCore_open_block_moment_le hw w i b).trans
    ((mul_le_mul_of_nonneg_left (h n hn hn' w hw' i b) zero_le).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity),Real.mul_rpow (by norm_num : (0:ℝ)≤3) (by positivity)]
  congr 1
  ring

end NHBandPoisson
