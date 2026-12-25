module

public import NHBandPoisson.FamilyAnchorDirectionVariation
public import NHBandPoisson.PeriodicSampledFamilyAnchorLimit
public import NHBandPoisson.PoissonRadialFamilyMarkProduct

/-! Distinct fixed spectral ranks have distinct sampled maximizing
blocks with probability tending to one in the Poisson regime. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Function Topology
open scoped ENNReal Topology

namespace NHBandPoisson

variable {k : ℕ}

def radialFamilyLocationCollision (k : ℕ) : Set (RadialFamilyMarks k) :=
  {p | ¬Injective fun i ↦ (p i).2}

theorem radialFamilyLocationCollision_eq_iUnion :
    radialFamilyLocationCollision k =
      ⋃ i : {p : Fin k × Fin k // p.1 ≠ p.2}, {p : RadialFamilyMarks k | (p i.val.1).2 = (p i.val.2).2} := by
  ext p
  simp only [radialFamilyLocationCollision, mem_ofPred_eq, mem_iUnion, Injective, not_forall]
  constructor
  · rintro ⟨i, j, h, hne⟩
    exact ⟨⟨(i, j), hne⟩, h⟩
  · rintro ⟨i, h⟩
    exact ⟨i.val.1, i.val.2, h, i.property⟩

theorem isClosed_radialFamilyLocationCollision : IsClosed (radialFamilyLocationCollision k) := by
  rw [radialFamilyLocationCollision_eq_iUnion]
  exact isClosed_iUnion_of_finite fun i ↦ isClosed_eq
    (continuous_snd.comp (continuous_apply i.val.1)) (continuous_snd.comp (continuous_apply i.val.2))

theorem uniformBlockLocationLaw_singleton (x : ℝ) : uniformBlockLocationLaw {x} = 0 := by
  have h : uniformBlockLocationLaw ≤ (volume : Measure ℝ) := Measure.restrict_le_self
  exact le_antisymm ((h {x}).trans_eq (measure_singleton x)) zero_le

theorem pi_uniformBlockLocationLaw_equal_coordinates_zero {i j : Fin k} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin k ↦ uniformBlockLocationLaw) {a | a i = a j} = 0 := by
  let μ := Measure.pi (fun _ : Fin k ↦ uniformBlockLocationLaw)
  let D : Set (ℝ × ℝ) := {x | x.1 = x.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hInd : iIndepFun (fun i (a : Fin k → ℝ) ↦ a i) μ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hi : Measurable (fun a : Fin k → ℝ ↦ a i) := measurable_pi_apply i
  have hj : Measurable (fun a : Fin k → ℝ ↦ a j) := measurable_pi_apply j
  have hMap := (hInd.indepFun hij).map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable
  change μ.map (fun a ↦ (a i, a j)) = (μ.map (fun a ↦ a i)).prod (μ.map (fun a ↦ a j)) at hMap
  rw [(measurePreserving_eval (fun _ : Fin k ↦ uniformBlockLocationLaw) i).map_eq,
    (measurePreserving_eval (fun _ : Fin k ↦ uniformBlockLocationLaw) j).map_eq] at hMap
  change μ ((fun a : Fin k → ℝ ↦ (a i, a j)) ⁻¹' D) = _
  rw [← Measure.map_apply (hi.prodMk hj) hD, hMap, Measure.prod_apply hD]
  have hZero (x : ℝ) : uniformBlockLocationLaw (Prod.mk x ⁻¹' D) = 0 := by
    rw [show Prod.mk x ⁻¹' D = {x} by ext y; simp [D, eq_comm], uniformBlockLocationLaw_singleton]
  simp_rw [hZero, lintegral_zero]

theorem poissonRadialFamilyMarkLaw_locationCollision_zero (q : Fin k → ℕ) (hq : Injective q) :
    (poissonRadialFamilyMarkLaw q : Measure (RadialFamilyMarks k)) (radialFamilyLocationCollision k) = 0 := by
  let S (p : RadialFamilyMarks k) := (separateRadialFamilyMarks p).2
  let μ : Measure (RadialFamilyMarks k) := poissonRadialFamilyMarkLaw q
  have hS : Measurable S := measurable_snd.comp measurable_separateRadialFamilyMarks
  have hMap : μ.map S = Measure.pi (fun _ : Fin k ↦ uniformBlockLocationLaw) := by
    change μ.map (Prod.snd ∘ separateRadialFamilyMarks) = _
    rw [← Measure.map_map measurable_snd measurable_separateRadialFamilyMarks,
      show μ.map separateRadialFamilyMarks = _ from map_poissonRadialFamilyMarkLaw_separate q hq,
      Measure.map_snd_prod, Measure.map_apply _ MeasurableSet.univ, preimage_univ, measure_univ, one_smul]
    exact Measurable.of_eval fun i ↦ PlanarPoissonSample.measurable_radialSpectralPoint (q i)
  rw [radialFamilyLocationCollision_eq_iUnion]
  refine le_antisymm ((measure_iUnion_le _).trans ?_) zero_le
  have hTerm (i : {p : Fin k × Fin k // p.1 ≠ p.2}) :
      μ {p : RadialFamilyMarks k | (p i.val.1).2 = (p i.val.2).2} = 0 := by
    have hE : MeasurableSet {a : Fin k → ℝ | a i.val.1 = a i.val.2} :=
      measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
    change μ (S ⁻¹' {a | a i.val.1 = a i.val.2}) = _
    rw [← Measure.map_apply hS hE, hMap, pi_uniformBlockLocationLaw_equal_coordinates_zero i.property]
  change (∑' i : {p : Fin k × Fin k // p.1 ≠ p.2},
    μ {p : RadialFamilyMarks k | (p i.val.1).2 = (p i.val.2).2}) ≤ 0
  simp_rw [hTerm, tsum_zero]
  exact le_rfl

theorem blockCoordinate_injective {L : ℕ} (hL : 0 < L) : Injective (blockCoordinate (L := L)) := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  intro a b h
  apply Fin.ext
  have hE : (a.val : ℝ) / (L : ℝ) = (b.val : ℝ) / (L : ℝ) := h
  exact_mod_cast (div_left_inj' hL').mp hE

theorem periodicSampledRadialFamilyMarkLaw_locationCollision_real {W L : ℕ} [NeZero L]
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Fin (Fintype.card (Site W L))) :
    (periodicSampledRadialFamilyMarkLaw left s z r : Measure (RadialFamilyMarks k)).real (radialFamilyLocationCollision k) =
      (familyLineAnchorLaw left (fun i ↦ periodicRadialRankLineIndex (left i) s z (r i))).real
        (distinctFamilyAnchors (I := Fin k) (W := W) (L := L))ᶜ := by
  let F := periodicSampledRadialFamilyMarks left s z r
  let μ := familyLineAnchorLaw left (fun i ↦ periodicRadialRankLineIndex (left i) s z (r i))
  change (μ.map F).real (radialFamilyLocationCollision k) = _
  rw [measureReal_def, Measure.map_apply (measurable_periodicSampledRadialFamilyMarks left s z r)
    isClosed_radialFamilyLocationCollision.measurableSet, ← measureReal_def]
  congr 1
  ext p
  change ¬Injective (blockCoordinate ∘ p.2) ↔ ¬Injective p.2
  exact not_congr ⟨Injective.of_comp, (blockCoordinate_injective (NeZero.pos L)).comp⟩

theorem tendsto_zero_radialFamilyLocationCollision_of_weak {Q : ℕ → ProbabilityMeasure (RadialFamilyMarks k)}
    {q : Fin k → ℕ} (hq : Injective q)
    (h : Tendsto Q atTop (𝓝 (poissonRadialFamilyMarkLaw q))) :
    Tendsto (fun n ↦ (Q n : Measure (RadialFamilyMarks k)).real (radialFamilyLocationCollision k)) atTop (𝓝 0) := by
  have hLimit := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h isClosed_radialFamilyLocationCollision
  rw [poissonRadialFamilyMarkLaw_locationCollision_zero q hq] at hLimit
  apply tendsto_order.mpr
  refine ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le measureReal_nonneg, ?_⟩
  intro ε hε
  have hBound := eventually_lt_of_limsup_lt (hLimit.trans_lt (ENNReal.ofReal_pos.mpr hε))
  exact hBound.mono fun n hn ↦
    ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hn).trans_eq
      (ENNReal.toReal_ofReal hε.le)

end NHBandPoisson
