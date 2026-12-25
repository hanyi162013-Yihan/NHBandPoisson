module

public import NHBandPoisson.PoissonAnnulusDirectionArray
public import NHBandPoisson.PoissonRadialOrdering

/-! The radial ordering is a measurable function of the radial
areas and annulus counts alone. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped Classical

namespace NHBandPoisson.PlanarPoissonSample

theorem radialLabel_eq_of_count_and_radius {x y : State}
    (hCount : ∀ m, (x m).1 = (y m).1)
    (hNorm : ∀ m j : ℕ, labelRadius x (m, j) = labelRadius y (m, j))
    (r : ℕ) : radialLabel x r = radialLabel y r := by
  have hPrefix (m : ℕ) : prefixCount x m = prefixCount y m :=
    Finset.sum_congr rfl fun j _ ↦ hCount j
  have hLocal (m j : ℕ) :
      PlanarPoissonWindow.localRadiusRank (x m) j = PlanarPoissonWindow.localRadiusRank (y m) j := by
    rw [PlanarPoissonWindow.localRadiusRank, PlanarPoissonWindow.localRadiusRank, hCount m]
    apply Finset.sum_congr rfl
    intro i _
    change (if labelRadius x (m, i) < labelRadius x (m, j) then 1 else 0) =
      (if labelRadius y (m, i) < labelRadius y (m, j) then 1 else 0)
    rw [hNorm m i, hNorm m j]
  have hRank (p : ℕ × ℕ) : isRadialRankedLabel x r p ↔ isRadialRankedLabel y r p := by
    simp only [isRadialRankedLabel, radialLabelRank, hCount, hPrefix, hLocal]
  have hSet : x ∈ radialLabelExists r ↔ y ∈ radialLabelExists r :=
    exists_congr (fun i ↦ hRank (Nat.unpair i))
  by_cases hx : x ∈ radialLabelExists r
  · have hy := hSet.mp hx
    rw [radialLabel, radialLabel, dite_eq_left hx, dite_eq_left hy]
    apply congrArg Nat.unpair
    exact le_antisymm
      (Nat.find_min' hx ((hRank _).mpr (Nat.find_spec hy)))
      (Nat.find_min' hy ((hRank _).mp (Nat.find_spec hx)))
  · have hy : y ∉ radialLabelExists r := mt hSet.mpr hx
    rw [radialLabel, radialLabel, dite_eq_right hx, dite_eq_right hy]

def clampedAnnulusRadius (m : ℕ) (a : ℝ) : ℝ :=
  max (m : ℝ) (min ((m : ℝ) + 1) (Real.sqrt (a / Real.pi)))

theorem continuous_clampedAnnulusRadius (m : ℕ) : Continuous (clampedAnnulusRadius m) :=
  continuous_const.max (continuous_const.min (Real.continuous_sqrt.comp (continuous_id.div_const _)))

theorem clampedAnnulusRadius_mem (m : ℕ) (a : ℝ) :
    (m : ℝ) ≤ clampedAnnulusRadius m a ∧ clampedAnnulusRadius m a ≤ (m : ℝ) + 1 := by
  unfold clampedAnnulusRadius
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

def areaStateRepresentative (a : AreaState) : State :=
  fun m ↦ ((a m).1, fun j ↦
    ⟨(clampedAnnulusRadius m ((a m).2 j) : ℂ), by
      have h := clampedAnnulusRadius_mem m ((a m).2 j)
      change (m : ℝ) ≤ ‖(clampedAnnulusRadius m ((a m).2 j) : ℂ)‖ ∧
        ‖(clampedAnnulusRadius m ((a m).2 j) : ℂ)‖ ≤ (m : ℝ) + 1
      rwa [Complex.norm_real, Real.norm_of_nonneg ((Nat.cast_nonneg m).trans h.1)]⟩)

theorem measurable_areaStateRepresentative : Measurable areaStateRepresentative := by
  apply Measurable.of_eval
  intro m
  refine (measurable_fst.comp (measurable_pi_apply m)).prodMk ?_
  apply Measurable.of_eval
  intro j
  apply Measurable.subtype_mk
  exact Complex.continuous_ofReal.measurable.comp ((continuous_clampedAnnulusRadius m).measurable.comp
    ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply m))))

theorem labelRadius_areaStateRepresentative (x : State) (m j : ℕ) :
    labelRadius (areaStateRepresentative (areaState x)) (m, j) = labelRadius x (m, j) := by
  let w := (x m).2 j
  change ‖(clampedAnnulusRadius m (radialArea w.val) : ℂ)‖ = ‖w.val‖
  have h : radialArea w.val / Real.pi = ‖w.val‖ ^ 2 := by
    unfold radialArea
    exact mul_div_cancel_left₀ _ Real.pi_ne_zero
  rw [Complex.norm_real, Real.norm_of_nonneg ((Nat.cast_nonneg m).trans (clampedAnnulusRadius_mem m _).1),
    clampedAnnulusRadius, h, Real.sqrt_sq (norm_nonneg _), min_eq_right w.property.2, max_eq_right w.property.1]

def areaStateRadialLabel (a : AreaState) (r : ℕ) : ℕ × ℕ :=
  radialLabel (areaStateRepresentative a) r

theorem measurable_areaStateRadialLabel (r : ℕ) : Measurable (fun a : AreaState ↦ areaStateRadialLabel a r) :=
  (measurable_radialLabel r).comp measurable_areaStateRepresentative

theorem areaStateRadialLabel_eq (x : State) (r : ℕ) :
    areaStateRadialLabel (areaState x) r = radialLabel x r :=
  radialLabel_eq_of_count_and_radius (x := areaStateRepresentative (areaState x)) (y := x)
    (fun _ ↦ rfl) (labelRadius_areaStateRepresentative x) r

theorem ae_areaStateRadialLabel_injective : ∀ᵐ a ∂areaStateLaw, Injective (areaStateRadialLabel a) := by
  let E := {a : AreaState | Injective (areaStateRadialLabel a)}
  have hE : MeasurableSet E := by
    have he : E = ⋂ i : ℕ, ⋂ j : ℕ, {a | areaStateRadialLabel a i = areaStateRadialLabel a j → i = j} := by
      ext a
      simp [E, Injective]
    rw [he]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases h : i = j
    · simp [h]
    · simp only [h, imp_false]
      change MeasurableSet ({a : AreaState | areaStateRadialLabel a i = areaStateRadialLabel a j}ᶜ)
      exact (measurableSet_eq_fun (measurable_areaStateRadialLabel i) (measurable_areaStateRadialLabel j)).compl
  have hMapped : ∀ᵐ a ∂law.map areaState, a ∈ E := by
    apply (ae_map_iff measurable_areaState.aemeasurable hE).mpr
    exact ae_radialLabel_injective.mono fun x h ↦ by
      change Injective (areaStateRadialLabel (areaState x))
      intro i j he
      exact h (by simpa only [areaStateRadialLabel_eq] using he)
  rwa [map_law_areaState] at hMapped

end NHBandPoisson.PlanarPoissonSample
