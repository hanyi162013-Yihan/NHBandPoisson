module

public import NHBandPoisson.PoissonJointRadialArrivalDensity
public import NHBandPoisson.MarkedRadialAreaConfiguration

/-! The first finitely many planar points ordered by radius have a
Lebesgue density given by the probability of an empty remaining disk. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal

namespace NHBandPoisson

def pointFromRadialDirection (x : PlanarDirection × ℝ) : ℂ :=
  Real.sqrt (x.2 / Real.pi) • (x.1 : ℂ)

theorem continuous_pointFromRadialDirection : Continuous pointFromRadialDirection :=
  (Real.continuous_sqrt.comp (continuous_snd.div_const _)).smul
    (continuous_subtype_val.comp continuous_fst)

theorem pointFromRadialDirection_radialDirectionCoordinates (z : ℂ) :
    pointFromRadialDirection (radialDirectionCoordinates z) = z := by
  change Real.sqrt (radialArea z / Real.pi) • (planarDirection z : ℂ) = z
  have hR : Real.sqrt (radialArea z / Real.pi) = ‖z‖ := by
    rw [radialArea, mul_div_cancel_left₀ _ Real.pi_pos.ne', Real.sqrt_sq (norm_nonneg z)]
  rw [hR]
  by_cases hz : z = 0
  · simp [hz]
  · rw [coe_planarDirection_of_ne_zero hz, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hz).ne', one_smul]

namespace PlanarPoissonSample

def orderedPlanarPrefixDensity {k : ℕ} (z : Fin (k + 1) → ℂ) : ℝ≥0∞ :=
  radialArrivalPrefixDensity (fun j ↦ radialArea (z j))

theorem orderedPlanarPrefixDensity_eq {k : ℕ} (z : Fin (k + 1) → ℂ) :
    orderedPlanarPrefixDensity z =
      if Monotone (fun j ↦ ‖z j‖) then ENNReal.ofReal (Real.exp (-(Real.pi * ‖z (Fin.last k)‖ ^ 2))) else 0 := by
  classical
  have h : Monotone (fun j ↦ radialArea (z j)) ↔ Monotone (fun j ↦ ‖z j‖) := by
    constructor <;> intro h i j hij
    · have hArea := h hij
      change Real.pi * ‖z i‖ ^ 2 ≤ Real.pi * ‖z j‖ ^ 2 at hArea
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((mul_le_mul_iff_of_pos_left Real.pi_pos).mp hArea)
    · exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h hij)) Real.pi_pos.le
  unfold orderedPlanarPrefixDensity radialArrivalPrefixDensity
  by_cases hOrder : Monotone (fun j ↦ ‖z j‖)
  · have hA : 0 ≤ radialArea (z 0) ∧ Monotone (fun j ↦ radialArea (z j)) :=
      ⟨radialArea_nonneg _, h.mpr hOrder⟩
    rw [ite_eq_left hOrder, ite_eq_left hA]
    rfl
  · have hA : ¬ (0 ≤ radialArea (z 0) ∧ Monotone (fun j ↦ radialArea (z j))) :=
      fun h₀ ↦ hOrder (h.mp h₀.2)
    rw [ite_eq_right hOrder, ite_eq_right hA]

theorem withDensity_radialAreaLebesgue_radialArrivalPrefixDensity (k : ℕ) :
    (Measure.pi (fun _ : Fin (k + 1) ↦ radialAreaLebesgue)).withDensity radialArrivalPrefixDensity =
      (volume : Measure (Fin (k + 1) → ℝ)).withDensity radialArrivalPrefixDensity := by
  let B := (univ : Set (Fin (k + 1))).pi (fun _ ↦ Ici (0 : ℝ))
  have hB : MeasurableSet B := MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ici)
  have hRestrict : (volume : Measure (Fin (k + 1) → ℝ)).restrict B =
      Measure.pi (fun _ : Fin (k + 1) ↦ radialAreaLebesgue) :=
    Measure.restrict_pi_pi (fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)) (fun _ ↦ Ici (0 : ℝ))
  have hInd : B.indicator (radialArrivalPrefixDensity (k := k)) = radialArrivalPrefixDensity := by
    funext x
    by_cases h : 0 ≤ x 0 ∧ Monotone x
    · have hX : x ∈ B := mem_univ_pi.mpr fun i ↦ h.1.trans (h.2 (Fin.zero_le i))
      exact indicator_of_mem hX _
    · have hZero : radialArrivalPrefixDensity x = 0 := ite_eq_right h
      by_cases hX : x ∈ B
      · exact indicator_of_mem hX _
      · rw [indicator_of_notMem hX, hZero]
  rw [← hRestrict, ← withDensity_indicator hB, hInd]

set_option maxHeartbeats 9000000 in
theorem map_law_radialSpectralPoint_prefix_density (k : ℕ) :
    law.map (fun x (j : Fin (k + 1)) ↦ radialSpectralPoint x j.val) =
      (volume : Measure (Fin (k + 1) → ℂ)).withDensity orderedPlanarPrefixDensity := by
  let I := Fin (k + 1)
  let Z := I → ℂ
  let D := I → PlanarDirection
  let A := I → ℝ
  let μ : Measure Z := volume
  let ρ := (Measure.pi (fun _ : I ↦ uniformPlanarDirectionLaw)).prod
    (Measure.pi (fun _ : I ↦ radialAreaLebesgue))
  let T (z : Z) := ((fun j : I ↦ planarDirection (z j)), fun j : I ↦ radialArea (z j))
  let R (p : D × A) (j : I) := pointFromRadialDirection (p.1 j, p.2 j)
  let F (x : State) (j : I) := radialSpectralPoint x j.val
  let w (p : D × A) := radialArrivalPrefixDensity p.2
  have hW : Measurable w := (measurable_radialArrivalPrefixDensity k).comp measurable_snd
  have hT : Measurable T := (measurable_pi_iff.mpr fun j : I ↦ measurable_planarDirection.comp (measurable_pi_apply j)).prodMk
    (measurable_pi_iff.mpr fun j : I ↦ continuous_radialArea.measurable.comp (measurable_pi_apply j))
  have hR : Measurable R := measurable_pi_iff.mpr fun j ↦ continuous_pointFromRadialDirection.measurable.comp
    (((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hF : Measurable F := measurable_pi_iff.mpr fun j ↦ measurable_radialSpectralPoint j.val
  have hInv : R ∘ T = id := funext fun z ↦ funext fun j ↦ pointFromRadialDirection_radialDirectionCoordinates (z j)
  have hTV : μ.map T = ρ := by
    let P (z : Z) (j : I) := radialDirectionCoordinates (z j)
    let e := MeasurableEquiv.arrowProdEquivProdArrow PlanarDirection ℝ I
    have hP : Measurable P := measurable_pi_iff.mpr fun j ↦ measurable_radialDirectionCoordinates.comp (measurable_pi_apply j)
    change μ.map (e ∘ P) = ρ
    rw [← Measure.map_map e.measurable hP]
    have hPi : μ.map P = Measure.pi (fun _ : I ↦ uniformPlanarDirectionLaw.prod radialAreaLebesgue) := by
      have hFinite : SigmaFinite ((volume : Measure ℂ).map radialDirectionCoordinates) := by
        rw [volume_map_radialDirectionCoordinates]
        infer_instance
      rw [show μ = Measure.pi (fun _ : I ↦ (volume : Measure ℂ)) from rfl]
      calc
        _ = Measure.pi (fun _ : I ↦ (volume : Measure ℂ).map radialDirectionCoordinates) :=
          Measure.pi_map_pi (μ := fun _ : I ↦ (volume : Measure ℂ))
            (f := fun _ : I ↦ radialDirectionCoordinates) (hμ := fun _ ↦ hFinite)
            (fun _ ↦ measurable_radialDirectionCoordinates.aemeasurable)
        _ = _ := by simp_rw [volume_map_radialDirectionCoordinates]
    rw [hPi]
    exact (measurePreserving_arrowProdEquivProdArrow PlanarDirection ℝ I
      (fun _ ↦ uniformPlanarDirectionLaw) (fun _ ↦ radialAreaLebesgue)).map_eq
  have hReference : ((μ.withDensity orderedPlanarPrefixDensity).map T) = ρ.withDensity w :=
    map_withDensity_comp_of_measurePreserving ⟨hT, hTV⟩ hW
  have hActual : (law.map F).map T = ρ.withDensity w := by
    rw [Measure.map_map hT hF]
    change law.map (fun x ↦ ((fun j : I ↦ nearestDirections x j.val), fun j : I ↦ radialAreaArrival x j.val)) =
      ρ.withDensity w
    rw [map_law_nearestDirections_radialAreaArrival_prefix,
      ← withDensity_radialAreaLebesgue_radialArrivalPrefixDensity k]
    exact prod_withDensity_right (measurable_radialArrivalPrefixDensity k)
  have hBoth := congrArg (Measure.map R) (hActual.trans hReference.symm)
  rw [Measure.map_map hR hT, Measure.map_map hR hT, hInv, Measure.map_id, Measure.map_id] at hBoth
  exact hBoth

end PlanarPoissonSample

end NHBandPoisson
