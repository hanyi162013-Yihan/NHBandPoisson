module

public import NHBandPoisson.PoissonDirectionRate
public import NHBandPoisson.PoissonDirectionEndRegularity

/-! Read the vertex margin from a resolvent column. The deleted-row candidate
and the resolvent are scalar multiples off a null set, so the central
fraction can be evaluated in either chart. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem directionWindow_sq (v : BandVector W n) (a : Fin n) :
    ‖revisedCoreWindow a v‖^2 = openKernelNeighborMass v a := by
  let E : RevisedCoreIndex W a ≃ OpenNeighborBlock a × Fin W :=
    ⟨fun j ↦ (⟨j.val.1,j.property⟩,j.val.2),fun t ↦ ⟨(t.1.val,t.2),t.1.property⟩,
      fun _ ↦ rfl,fun _ ↦ rfl⟩
  rw [EuclideanSpace.norm_sq_eq]
  have h := E.sum_comp (fun t ↦ ‖v (t.1.val,t.2)‖^2)
  rw [Fintype.sum_prod_type] at h
  exact h

theorem directionWindow_energy (w : ℂ) (v : BandVector W n) (a : Fin n) :
    directionEnergy w (revisedCoreWindow a v) =
      3*‖w‖^2 * blockMass v a / openKernelNeighborMass v a := by
  rw [directionEnergy,directionWindow_sq]
  rfl

theorem directionWindow_margin (w : ℂ) (v : BandVector W (n+1)) (a : Fin (n+1))
    (hv : ∀ j,0 < blockMass v j) :
    openPathVertexMargin (fun _ ↦ ‖w‖^2) (openKernelLogMassIncrements v) a =
      1 - directionEnergy w (revisedCoreWindow a v) := by
  have he : openKernelLogMassIncrements v = pathLogMassIncrements (blockMass v) :=
    funext fun j ↦ Real.log_div (hv _).ne' (hv _).ne'
  rw [directionWindow_energy,he,openPathVertexMargin,← openKernelNeighborMass_div_eq_openPathVertexRatio v hv,
    div_div_eq_mul_div]

theorem ae_directionWindow_margin (hW : 0<W) (w : ℂ) (i : Site W (n+1)) (a : Fin (n+1)) :
    ∀ᵐ X ∂openMatrixLaw W (n+1),
    openPathVertexMargin (fun _ ↦ ‖w‖^2)
      (openKernelLogMassIncrements (pinnedRowCandidate X w i)) a =
      1 - directionEnergy w (revisedCoreOpenWindow i a w X) := by
  have hn : ∀ᵐ X ∂openMatrixLaw W (n+1), ∀ j, (shiftedBandMatrix X w)⁻¹ j i ≠ 0 :=
    ae_all_iff.mpr fun j ↦ ae_openResolventEntry_ne_zero hW w j i
  filter_upwards [ae_openShiftedPrincipalMinor_ne_zero hW w i,
    ae_open_shiftedBandMatrix_det_ne_zero hW w,hn] with X hm hd hx
  have hv : ∀ j, pinnedRowCandidate X w i j ≠ 0 := by
    intro j
    rw [← resolvent_entry_div_diagonal_eq_pinnedRowCandidate X w i j hm hd]
    exact div_ne_zero (hx j) (hx i)
  let t := ((shiftedBandMatrix X w)⁻¹ i i)⁻¹
  have he : revisedCoreWindow a (pinnedRowCandidate X w i) = t • revisedCoreOpenWindow i a w X := by
    ext j
    change pinnedRowCandidate X w i j.val = t * (shiftedBandMatrix X w)⁻¹ j.val i
    rw [← resolvent_entry_div_diagonal_eq_pinnedRowCandidate X w i j.val hm hd,div_eq_mul_inv,mul_comm]
  rw [directionWindow_margin w _ a (blockMass_pos_of_coords_ne_zero hW _ hv),he,
    directionEnergy_smul _ _ (inv_ne_zero (hx i))]

theorem directionWindow_bad_le (k : ℕ) (z : ℂ) (i : Site (k+2) (n+1)) (a : Fin (n+1))
    (c : ℝ) {δ : ℝ} (hδ : 0<δ) (hq : ‖z‖^2 ∈ Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k:ℝ)+2)) :
    openMatrixLaw (k+2) (n+1) {X | 1-c < directionEnergy z (revisedCoreOpenWindow i a z X)} ≤
      growingDensityPinnedMarginalMeasure k i.1 (‖z‖^2) (directionBad n (‖z‖^2) c) := by
  let S := {X | 1-c < directionEnergy z (revisedCoreOpenWindow i a z X)}
  let A := directionBad n (‖z‖^2) c
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    ((measurable_directionEnergy z).comp
      (measurable_directionColumn (Function.Embedding.refl _) i a z))
  have hA : MeasurableSet A := measurableSet_directionBad _ _ _
  rw [← lintegral_indicator_one hA,← lintegral_indicator_one hS,
    ← probeKernelIncrement_law k z i.1 i.2 hδ hq hWide (measurable_one.indicator hA)]
  apply lintegral_mono_ae
  filter_upwards [ae_directionWindow_margin (by omega : 0<k+2) z i a] with X h
  by_cases hx : X ∈ S
  · have ha : openKernelLogMassIncrements (pinnedRowCandidate X z i) ∈ A := by
      refine ⟨a,?_⟩
      rw [h]
      exact sub_lt_comm.mp hx
    simp only [Prod.mk.eta,indicator_of_mem ha,indicator_of_mem hx,Pi.one_apply,le_refl]
  · rw [indicator_of_notMem hx]
    exact bot_le

end NHBandPoisson

