module

public import NHBandPoisson.RevisedCoreMoments
public import NHBandPoisson.PoissonDerivativeRatio
public import NHBandPoisson.FractionalSum

/-! Section 6.2, ordinary path. The half-power in the deleted-row
estimate is enough to bound the first moment of an entire three-block
window. Conditioning on the source row cancels the square root of W. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Matrix Topology

namespace NHBandPoisson

variable {W L n : ℕ}

def revisedCoreBlocks (b : Fin n) := Finset.univ.filter (OpenAdjacent b)

theorem card_revisedCoreBlocks_le (b : Fin n) : (revisedCoreBlocks b).card ≤ 3 := by
  let f : Fin n → ℕ := Fin.val
  rw [← Finset.card_image_of_injective _ (show Function.Injective f from Fin.val_injective)]
  refine (Finset.card_le_card (t := {b.val, b.val+1, b.val-1}) ?_).trans Finset.card_le_three
  intro u hu
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  obtain h | h | h := (Finset.mem_filter.mp ha).2
  · subst a
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h.symm))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton.mpr (show a.val=b.val-1 by omega)))

theorem restrictedMass_revisedCoreSites_open (i : Site W n) (v : BandVector W n) :
    restrictedMass (revisedCoreSites (Function.Embedding.refl _) i) v =
      ∑ b ∈ revisedCoreBlocks i.1, blockMass v b := by
  have hs : revisedCoreSites (Function.Embedding.refl _) i =
      (revisedCoreBlocks i.1) ×ˢ Finset.univ := by
    ext x
    rw [revisedCoreSites,Finset.mem_map,Finset.mem_product,revisedCoreBlocks,
      Finset.mem_filter]
    constructor
    · rintro ⟨a,_,rfl⟩
      exact ⟨⟨Finset.mem_univ _,a.property⟩,Finset.mem_univ _⟩
    · intro h
      exact ⟨⟨x,h.1.2⟩,Finset.mem_univ _,rfl⟩
  rw [restrictedMass,hs,Finset.sum_product]
  rfl

theorem revisedCorePath_pinned (hW : 0 < W) (i : Site W n) (b : Fin n)
    (v : BandVector W n) (hp : 0 < blockMass v i.1) :
    let S := revisedCoreSites (Function.Embedding.refl _) (b,i.2)
    let s : ℝ := 2 * (((6 * (W : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)
    let U := ∑ j : AdjacentRowColumns OpenAdjacent i, ‖v j.val‖ ^ 2
    (1 + (1 - (1/2 : ℝ))⁻¹) * (restrictedMass S v / (s*U)) ^ (1/2 : ℝ) ≤
      (3 * Real.sqrt (3 * W)) * ∑ a ∈ revisedCoreBlocks b, probeMassRatio i a v := by
  intro S s U
  have hs : 0 < s := by unfold s; positivity
  have hsInv : s⁻¹ = 3 * (W:ℝ) := by
    unfold s
    push_cast
    field_simp
    ring
  have hu : blockMass v i.1 ≤ U := blockMass_le_activeOpenRow v i
  have hv (a : Fin n) : 0 ≤ blockMass v a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd : restrictedMass S v / (s * U) ≤
      (3 * (W:ℝ)) * (restrictedMass S v / blockMass v i.1) := by
    refine (div_le_div_of_nonneg_left (restrictedMass_nonneg _ _)
      (mul_pos hs hp) (mul_le_mul_of_nonneg_left hu hs.le)).trans_eq ?_
    rw [← hsInv]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hb : (restrictedMass S v / blockMass v i.1) ^ (1/2:ℝ) ≤
      ∑ a ∈ revisedCoreBlocks b, probeMassRatio i a v := by
    unfold S probeMassRatio
    rw [restrictedMass_revisedCoreSites_open,Finset.sum_div]
    simp only [Real.sqrt_eq_rpow]
    exact real_finset_sum_rpow_le _ _ (fun a _ ↦ div_nonneg (hv a) hp.le)
      (by norm_num) (by norm_num)
  rw [show 1 + (1 - (1/2:ℝ))⁻¹ = 3 by norm_num, mul_assoc 3 (Real.sqrt _)]
  refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (div_nonneg (restrictedMass_nonneg _ _)
    (mul_nonneg hs.le (hp.le.trans hu))) hd (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_)
    (by norm_num : (0:ℝ) ≤ 3)
  rw [Real.mul_rpow (by positivity) (div_nonneg (restrictedMass_nonneg _ _) hp.le),
    Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

set_option maxHeartbeats 650000 in
theorem revisedCorePath_window_le_ratios (hW : 0 < W) (i : Site W n)
    (b : Fin n) (w : ℂ) :
    (∫⁻ Q, ENNReal.ofReal (revisedCoreNorm (Function.Embedding.refl _) i b w Q)
      ∂openMatrixLaw W n) ≤
    ENNReal.ofReal (3 * Real.sqrt 3) *
      ∑ a ∈ revisedCoreBlocks b, ∫⁻ Q, ENNReal.ofReal
        (probeMassRatio i a (pinnedRowCandidate Q w i)) ∂openMatrixLaw W n := by
  let P : BoxEntrySupport W n := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let S := revisedCoreSites (Function.Embedding.refl _) (b,i.2)
  let H (a : Fin n) (v : BandVector W n) := ENNReal.ofReal (probeMassRatio i a v)
  let F (v : BandVector W n) := ∑ a ∈ revisedCoreBlocks b, H a v
  have hH (a : Fin n) : Measurable (H a) :=
    ((continuous_blockMass a).measurable.div
      (continuous_blockMass i.1).measurable).sqrt.ennreal_ofReal
  have hF : Measurable F := Finset.measurable_fun_sum _ (fun a _ ↦ hH a)
  have hExt : ∀ᵐ x ∂Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W),
      (principalMinor (shiftedBandMatrix (assembleBoxRowExterior P i x) w) i).det ≠ 0 := by
    apply ae_boxRowExterior_minor_ne_zero
    unfold P
    rw [← openMatrixLaw_eq_map_splitBoxRow]
    exact ae_openShiftedPrincipalMinor_ne_zero hW w i
  have h := lintegral_boxResolventColumn_le P hW w i (Or.inl rfl) S
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) hExt
  unfold P at h
  rw [← openMatrixLaw_eq_map_splitBoxRow] at h
  have he (Q : BandMatrix W n) :
      ENNReal.ofReal (revisedCoreNorm (Function.Embedding.refl _) i b w Q) =
        ENNReal.ofReal (Real.sqrt W)⁻¹ * ENNReal.ofReal
          ((restrictedMass S ((shiftedBandMatrix Q w)⁻¹.col i)) ^ (1/2 : ℝ)) := by
    rw [← ENNReal.ofReal_mul (by positivity),← Real.sqrt_eq_rpow,
      ← Real.sqrt_sq (revisedCoreNorm_nonneg (Function.Embedding.refl _) i b w Q),
      revisedCoreNorm_sq,Real.sqrt_div (restrictedMass_nonneg _ _),div_eq_inv_mul]
    rfl
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left h zero_le).trans ?_
  have hm (a : Fin n) : Measurable fun Q ↦ H a (pinnedRowCandidate Q w i) :=
    (hH a).comp (measurable_pinnedRowCandidate_fixedParameter w i)
  have hsum : (∑ a ∈ revisedCoreBlocks b, ∫⁻ Q, H a (pinnedRowCandidate Q w i)
      ∂openMatrixLaw W n) =
      ∫⁻ Q, F (pinnedRowCandidate Q w i) ∂openMatrixLaw W n :=
    (lintegral_finsetSum _ (fun a _ ↦ hm a)).symm
  change _ ≤ ENNReal.ofReal (3 * Real.sqrt 3) *
    ∑ a ∈ revisedCoreBlocks b, ∫⁻ Q, H a (pinnedRowCandidate Q w i) ∂openMatrixLaw W n
  rw [hsum,lintegral_openPinnedRowCandidate_eq_exterior w i F hF,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  let v := pinnedRowCandidate (assembleBoxRowExterior P i x) w i
  have hs : F v = ENNReal.ofReal (∑ a ∈ revisedCoreBlocks b, probeMassRatio i a v) :=
    (ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)).symm
  change _ ≤ ENNReal.ofReal (3 * Real.sqrt 3) * F v
  dsimp only
  rw [hs,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (revisedCorePath_pinned hW i b v
    (blockMass_pinnedRowCandidate_pos _ w i)) (by positivity : 0 ≤ (Real.sqrt W)⁻¹)).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  have hw : 0 < Real.sqrt W := by positivity
  field_simp

theorem revisedCorePath_window (hW : 0 < W) (i : Site W n) (b : Fin n) (w : ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a ∈ revisedCoreBlocks b, (∫⁻ Q, ENNReal.ofReal
      (probeMassRatio i a (pinnedRowCandidate Q w i)) ∂openMatrixLaw W n) ≤
        ENNReal.ofReal C) :
    (∫⁻ Q, ENNReal.ofReal (revisedCoreNorm (Function.Embedding.refl _) i b w Q)
      ∂openMatrixLaw W n) ≤ ENNReal.ofReal (9 * Real.sqrt 3 * C) := by
  refine (revisedCorePath_window_le_ratios hW i b w).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) zero_le).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hC),← ENNReal.ofReal_mul (by positivity),
    Finset.sum_const,nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  have hcard : ((revisedCoreBlocks b).card:ℝ) ≤ 3 := by exact_mod_cast card_revisedCoreBlocks_le b
  calc
    _ ≤ 3 * Real.sqrt 3 * (3 * C) := by gcongr
    _ = _ := by ring

theorem revisedCoreLeaf_window (hW : 0 < W) (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (b : Fin (P.leafLength j)) (w : ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a ∈ revisedCoreBlocks b, (∫⁻ Q, ENNReal.ofReal
      (probeMassRatio i a (pinnedRowCandidate Q w i)) ∂openMatrixLaw W (P.leafLength j)) ≤
        ENNReal.ofReal C) :
    (∫⁻ X, ENNReal.ofReal (revisedCoreNorm (Function.Embedding.refl _) i b w
      (revisedCoreLeaf P j X)) ∂matrixLaw W L) ≤ ENNReal.ofReal (9 * Real.sqrt 3 * C) :=
  ((measurePreserving_revisedCoreLeaf W P j).lintegral_comp
    (measurable_revisedCoreNorm (Function.Embedding.refl _) i b w).ennreal_ofReal).trans_le
    (revisedCorePath_window hW i b w hC h)

end NHBandPoisson
