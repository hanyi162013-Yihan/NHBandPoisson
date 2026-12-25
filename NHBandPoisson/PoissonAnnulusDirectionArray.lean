module

public import NHBandPoisson.PoissonRadialDirectionMarks
public import NHBandPoisson.InfiniteProductColumns

/-! The annulus model splits into radial areas and an independent array
of uniform angular directions. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonWindow

def radialAreaAnnulusInterval (m : ℕ) : Set ℝ :=
  Ico (Real.pi * (m : ℝ) ^ 2) (Real.pi * ((m : ℝ) + 1) ^ 2)

theorem radialArea_preimage_annulusInterval (m : ℕ) :
    radialArea ⁻¹' radialAreaAnnulusInterval m = region m := by
  ext z
  change Real.pi * (m : ℝ) ^ 2 ≤ Real.pi * ‖z‖ ^ 2 ∧
    Real.pi * ‖z‖ ^ 2 < Real.pi * ((m : ℝ) + 1) ^ 2 ↔
      (m : ℝ) ≤ ‖z‖ ∧ ‖z‖ < (m : ℝ) + 1
  rw [mul_le_mul_iff_right₀ Real.pi_pos, mul_lt_mul_iff_right₀ Real.pi_pos,
    sq_le_sq₀ (Nat.cast_nonneg _) (norm_nonneg _), sq_lt_sq₀ (norm_nonneg _) (by positivity)]

theorem radialAreaLebesgue_annulusInterval (m : ℕ) :
    radialAreaLebesgue (radialAreaAnnulusInterval m) = volume (region m) := by
  rw [← radialArea_preimage_annulusInterval]
  exact radialAreaLebesgue_apply (show MeasurableSet (radialAreaAnnulusInterval m) from measurableSet_Ico)

def annulusAreaLaw (m : ℕ) : Measure ℝ :=
  (radialAreaLebesgue (radialAreaAnnulusInterval m))⁻¹ •
    radialAreaLebesgue.restrict (radialAreaAnnulusInterval m)

instance (m : ℕ) : IsProbabilityMeasure (annulusAreaLaw m) := by
  constructor
  rw [annulusAreaLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    radialAreaLebesgue_annulusInterval, ENNReal.inv_mul_cancel (area_ne_zero _) (area_ne_top _)]

def positionAreaDirection {m : ℕ} (z : support m) : ℝ × PlanarDirection :=
  (radialArea z.val, planarDirection z.val)

theorem measurable_positionAreaDirection (m : ℕ) :
    Measurable (positionAreaDirection (m := m)) :=
  (continuous_radialArea.measurable.comp measurable_subtype_coe).prodMk
    (measurable_planarDirection.comp measurable_subtype_coe)

theorem map_positions_areaDirection (m : ℕ) :
    (positions m).map positionAreaDirection = (annulusAreaLaw m).prod uniformPlanarDirectionLaw := by
  let B := radialAreaAnnulusInterval m
  have hB : MeasurableSet B := measurableSet_Ico
  have hMass : radialAreaLebesgue B ≠ 0 := by rw [radialAreaLebesgue_annulusInterval]; exact area_ne_zero m
  have hNorm : (positions m).map Subtype.val = FinitePlanarPoisson.positions (radialAreaWindowCountIntensity B) := by
    rw [map_positions, FinitePlanarPoisson.positions, radialAreaWindowCountIntensity_univ hB,
      ite_eq_right hMass, radialAreaLebesgue_annulusInterval, radialAreaWindowCountIntensity,
      radialArea_preimage_annulusInterval]
  change (positions m).map (Prod.swap ∘ (radialDirectionCoordinates ∘ Subtype.val)) = _
  rw [← Measure.map_map measurable_swap (measurable_radialDirectionCoordinates.comp measurable_subtype_coe),
    ← Measure.map_map measurable_radialDirectionCoordinates measurable_subtype_coe, hNorm,
    radialArea_markedPositions hB hMass, Measure.prod_swap]
  rfl

abbrev AreaState := ℕ × (ℕ → ℝ)

def areaStateLaw (m : ℕ) : Measure AreaState :=
  (poissonMeasure (rate m)).prod (Measure.infinitePi (fun _ : ℕ ↦ annulusAreaLaw m))

instance (m : ℕ) : IsProbabilityMeasure (areaStateLaw m) :=
  inferInstanceAs (IsProbabilityMeasure ((poissonMeasure (rate m)).prod
    (Measure.infinitePi (fun _ : ℕ ↦ annulusAreaLaw m))))

def directionArrayLaw : Measure (ℕ → PlanarDirection) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformPlanarDirectionLaw)

instance : IsProbabilityMeasure directionArrayLaw :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ uniformPlanarDirectionLaw)))

def separateAreaDirection {m : ℕ} (a : State m) : AreaState × (ℕ → PlanarDirection) :=
  ((a.1, fun j ↦ radialArea (a.2 j).val), fun j ↦ planarDirection (a.2 j).val)

theorem measurable_separateAreaDirection (m : ℕ) : Measurable (separateAreaDirection (m := m)) := by
  have h (j : ℕ) : Measurable (fun a : State m ↦ positionAreaDirection (a.2 j)) :=
    (measurable_positionAreaDirection m).comp ((measurable_pi_apply j).comp measurable_snd)
  exact (measurable_fst.prodMk (Measurable.of_eval fun j ↦ measurable_fst.comp (h j))).prodMk
    (Measurable.of_eval fun j ↦ measurable_snd.comp (h j))

theorem map_law_separateAreaDirection (m : ℕ) :
    (law m).map separateAreaDirection = (areaStateLaw m).prod directionArrayLaw := by
  let μ := poissonMeasure (rate m)
  let ν := Measure.infinitePi (fun _ : ℕ ↦ positions m)
  let P := Measure.infinitePi (fun _ : ℕ ↦ annulusAreaLaw m)
  let Q := directionArrayLaw
  let c (x : ℕ → support m) (j : ℕ) := positionAreaDirection (x j)
  let e : ((ℕ → ℝ) × (ℕ → PlanarDirection)) ≃ᵐ (ℕ → ℝ × PlanarDirection) := pairColumnsEquiv
  let g : (ℕ × ((ℕ → ℝ) × (ℕ → PlanarDirection))) ≃ᵐ (AreaState × (ℕ → PlanarDirection)) :=
    MeasurableEquiv.prodAssoc.symm
  have hC : Measurable c :=
    Measurable.of_eval fun j ↦ (measurable_positionAreaDirection m).comp (measurable_pi_apply j)
  have hCol : ν.map (e.symm ∘ c) = P.prod Q := by
    rw [← Measure.map_map e.symm.measurable hC]
    have hU : ν.map c = Measure.infinitePi (fun _ : ℕ ↦ (annulusAreaLaw m).prod uniformPlanarDirectionLaw) := by
      change (Measure.infinitePi (fun _ : ℕ ↦ positions m)).map c = _
      rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_positionAreaDirection m)]
      simp_rw [map_positions_areaDirection]
    rw [hU]
    exact map_infinitePi_prod_columns (fun _ : ℕ ↦ annulusAreaLaw m) (fun _ : ℕ ↦ uniformPlanarDirectionLaw)
  change (μ.prod ν).map (g ∘ Prod.map id (e.symm ∘ c)) = (μ.prod P).prod Q
  rw [← Measure.map_map g.measurable (measurable_id.prodMap (e.symm.measurable.comp hC)),
    ← Measure.map_prod_map _ _ measurable_id (e.symm.measurable.comp hC), Measure.map_id, hCol]
  exact (measurePreserving_prodAssoc μ P Q).symm.map_eq

end NHBandPoisson.PlanarPoissonWindow

namespace NHBandPoisson.PlanarPoissonSample

abbrev AreaState := ℕ → PlanarPoissonWindow.AreaState

def areaState (x : State) (m : ℕ) : PlanarPoissonWindow.AreaState :=
  (PlanarPoissonWindow.separateAreaDirection (x m)).1

def directionArray (x : State) (m j : ℕ) : PlanarDirection :=
  planarDirection ((x m).2 j).val

def areaStateLaw : Measure AreaState := Measure.infinitePi PlanarPoissonWindow.areaStateLaw

instance : IsProbabilityMeasure areaStateLaw :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi PlanarPoissonWindow.areaStateLaw))

def directionArrayLaw : Measure (ℕ → ℕ → PlanarDirection) :=
  Measure.infinitePi (fun _ : ℕ ↦ PlanarPoissonWindow.directionArrayLaw)

instance : IsProbabilityMeasure directionArrayLaw :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ PlanarPoissonWindow.directionArrayLaw)))

theorem measurable_areaState : Measurable areaState :=
  Measurable.of_eval fun m ↦ (measurable_fst.comp
    (PlanarPoissonWindow.measurable_separateAreaDirection m)).comp (measurable_pi_apply m)

theorem measurable_directionArray : Measurable directionArray :=
  Measurable.of_eval fun m ↦ (measurable_snd.comp
    (PlanarPoissonWindow.measurable_separateAreaDirection m)).comp (measurable_pi_apply m)

theorem map_law_separateAreaDirection :
    law.map (fun x ↦ (areaState x, directionArray x)) = areaStateLaw.prod directionArrayLaw := by
  let F (x : State) (m : ℕ) := PlanarPoissonWindow.separateAreaDirection (x m)
  let e : (AreaState × (ℕ → ℕ → PlanarDirection)) ≃ᵐ
      ((m : ℕ) → PlanarPoissonWindow.AreaState × (ℕ → PlanarDirection)) := pairColumnsEquiv
  have hF : Measurable F := Measurable.of_eval fun m ↦
    (PlanarPoissonWindow.measurable_separateAreaDirection m).comp (measurable_pi_apply m)
  have hLaw : law.map F =
      Measure.infinitePi (fun m ↦ (PlanarPoissonWindow.areaStateLaw m).prod PlanarPoissonWindow.directionArrayLaw) := by
    change (Measure.infinitePi PlanarPoissonWindow.law).map F = _
    rw [show (Measure.infinitePi PlanarPoissonWindow.law).map F =
        Measure.infinitePi (fun m ↦ (PlanarPoissonWindow.law m).map PlanarPoissonWindow.separateAreaDirection)
      from Measure.infinitePi_map_pi _ PlanarPoissonWindow.measurable_separateAreaDirection]
    simp_rw [PlanarPoissonWindow.map_law_separateAreaDirection]
  change law.map (e.symm ∘ F) = _
  rw [← Measure.map_map e.symm.measurable hF, hLaw]
  exact map_infinitePi_prod_columns PlanarPoissonWindow.areaStateLaw
    (fun _ : ℕ ↦ PlanarPoissonWindow.directionArrayLaw)

theorem map_law_areaState : law.map areaState = areaStateLaw := by
  have h := congrArg (fun μ : Measure (AreaState × (ℕ → ℕ → PlanarDirection)) ↦ μ.map Prod.fst)
    map_law_separateAreaDirection
  rw [Measure.map_map measurable_fst (measurable_areaState.prodMk measurable_directionArray),
    Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h

end NHBandPoisson.PlanarPoissonSample
