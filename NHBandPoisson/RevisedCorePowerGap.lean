module

public import NHBandPoisson.RevisedCorePowerRingInterval

/-! Cut the periodic wrap first to obtain an ordinary ambient path.
Its column differs from the column in a subpath by at most the two
differences from the common ring. Restricting the full column to the
smaller window does not increase its norm. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L s : ℕ}

theorem measurable_revisedCoreWindowGap (e : Site W n ↪ Site W L) (i : Site W n)
    (w : ℂ) {Q : BandMatrix W L → BandMatrix W n} (hq : Measurable Q) :
    Measurable (fun X ↦ revisedCoreWindowGap e i w X (Q X)) :=
  ((measurable_directionColumn e i i.1 w).sub
    ((measurable_directionColumn (Function.Embedding.refl _) i i.1 w).comp hq)).norm.div_const _

theorem revisedCore_window_norm_le (hs : s+n ≤ L) (i : Site W n) (v : BandVector W L) :
    let e := boxIntervalSiteEmbedding W s hs
    ‖revisedCoreWindow i.1 (v ∘ e)‖ ≤ ‖revisedCoreWindow (e i).1 v‖ := by
  intro e
  let f : RevisedCoreIndex W i.1 ↪ RevisedCoreIndex W (e i).1 :=
    ⟨fun j ↦ ⟨e j.val,(openAdjacent_boxInterval_iff s hs i.1 j.val.1).mpr j.property⟩,
      fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun j : RevisedCoreIndex W (e i).1 ↦ ‖v j.val‖^2)
    (Finset.subset_univ (Finset.univ.map f)) (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.sum_map] at h
  exact h

theorem revisedCoreWindowGap_triangle (hs : s+n ≤ L) (i : Site W n) (w : ℂ)
    (X Y : BandMatrix W L) (Q : BandMatrix W n) :
    let e := boxIntervalSiteEmbedding W s hs
    revisedCoreWindowGap e i w Y Q ≤
      revisedCoreWindowGap (Function.Embedding.refl _) (e i) w X Y +
        revisedCoreWindowGap e i w X Q := by
  intro e
  let x := revisedCoreColumn X w (e i)
  let y := revisedCoreColumn Y w (e i)
  let z := revisedCoreColumn Q w i
  unfold revisedCoreWindowGap
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have he : revisedCoreWindow i.1 (y ∘ e - z) =
      revisedCoreWindow i.1 (x ∘ e - z) - revisedCoreWindow i.1 ((x-y) ∘ e) := by
    ext j
    change y (e j.val) - z j.val = x (e j.val) - z j.val - (x (e j.val) - y (e j.val))
    abel
  change ‖revisedCoreWindow i.1 (y ∘ e - z)‖ ≤ ‖revisedCoreWindow (e i).1 (x-y)‖ +
    ‖revisedCoreWindow i.1 (x ∘ e - z)‖
  rw [he,add_comm]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (revisedCore_window_norm_le hs i _))

theorem revisedCore_full_embedding (W L : ℕ) :
    boxIntervalSiteEmbedding W 0 (by omega : 0+L ≤ L) = Function.Embedding.refl _ := by
  ext i
  · exact Nat.zero_add _
  · rfl

theorem revisedCoreWindowGap_open (hs : s+n ≤ L) (i : Site W n) (w : ℂ) :
    let e := boxIntervalSiteEmbedding W s hs
    (∫⁻ Y, ENNReal.ofReal (revisedCoreWindowGap e i w Y (Y.submatrix e e)) ∂openMatrixLaw W L) ≤
      (∫⁻ X, ENNReal.ofReal (revisedCoreWindowGap (Function.Embedding.refl _)
        (e i) w X (cutPeriodicWrap X)) ∂matrixLaw W L) +
      ∫⁻ X, ENNReal.ofReal (revisedCoreWindowGap e i w X
        ((cutPeriodicWrap X).submatrix e e)) ∂matrixLaw W L := by
  intro e
  have hQ : Measurable (fun Y ↦ revisedCoreWindowGap e i w Y (Y.submatrix e e)) :=
    measurable_revisedCoreWindowGap e i w (continuous_id.matrix_submatrix e e).measurable
  have hF := measurable_revisedCoreWindowGap (Function.Embedding.refl _) (e i) w
    (continuous_cutPeriodicWrap W L).measurable
  have hp : MeasurePreserving (cutPeriodicWrap (W:=W) (ℓ:=L))
      (matrixLaw W L) (openMatrixLaw W L) :=
    ⟨(continuous_cutPeriodicWrap W L).measurable,matrixLaw_map_cutPeriodicWrap W L⟩
  rw [← hp.lintegral_comp hQ.ennreal_ofReal,← lintegral_add_left hF.ennreal_ofReal]
  apply lintegral_mono
  intro X
  exact (ENNReal.ofReal_le_ofReal
    (revisedCoreWindowGap_triangle hs i w X (cutPeriodicWrap X) _)).trans
      ENNReal.ofReal_add_le

end NHBandPoisson
