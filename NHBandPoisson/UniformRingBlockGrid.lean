module

public import NHBandPoisson.PeriodicRadialRankAnchor
public import NHBandPoisson.WeakObservationLawStability

/-! A uniform block index is obtained by rounding a uniform point
of the unit interval down to the finite ring grid. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

def ringBlockGridIndex (L : ℕ) [NeZero L] (u : ℝ) : Fin L :=
  if h : ⌊(L : ℝ) * u⌋₊ < L then ⟨⌊(L : ℝ) * u⌋₊, h⟩ else 0

theorem measurable_ringBlockGridIndex (L : ℕ) [NeZero L] : Measurable (ringBlockGridIndex L) := by
  let F (j : ℕ) : Fin L := if h : j < L then ⟨j, h⟩ else 0
  exact (Measurable.of_discrete : Measurable F).comp ((measurable_const.mul measurable_id).nat_floor)

theorem ringBlockGridIndex_val_eq_floor {L : ℕ} [NeZero L] {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    (ringBlockGridIndex L u).val = ⌊(L : ℝ) * u⌋₊ := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hLt : (⌊(L : ℝ) * u⌋₊ : ℝ) < L :=
    (Nat.floor_le (mul_nonneg hL.le hu.1)).trans_lt (by simpa using mul_lt_mul_of_pos_left hu.2 hL)
  have h : ⌊(L : ℝ) * u⌋₊ < L := by exact_mod_cast hLt
  rw [ringBlockGridIndex, dite_eq_left h]

theorem ae_mem_Ico_uniformBlockLocationLaw :
    ∀ᵐ u ∂uniformBlockLocationLaw, u ∈ Ico (0 : ℝ) 1 := by
  rw [uniformBlockLocationLaw, Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
  exact ae_restrict_mem measurableSet_Ico

theorem map_uniformBlockLocationLaw_ringBlockGridIndex (L : ℕ) [NeZero L] :
    uniformBlockLocationLaw.map (ringBlockGridIndex L) = uniformOn (univ : Set (Fin L)) := by
  have : Nonempty (Fin L) := ⟨0⟩
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  apply Measure.ext_of_singleton
  intro j
  let U := Ico ((j.val : ℝ) / L) (((j.val : ℝ) + 1) / L)
  have hU : MeasurableSet U := measurableSet_Ico
  have hSub : U ⊆ Icc (0 : ℝ) 1 := by
    intro u hu
    have hj : (j.val : ℝ) + 1 ≤ L := by exact_mod_cast j.isLt
    refine ⟨(by positivity : 0 ≤ (j.val : ℝ) / L).trans hu.1, hu.2.le.trans ?_⟩
    exact (div_le_one hL).mpr hj
  have hEq : (ringBlockGridIndex L) ⁻¹' {j} =ᵐ[uniformBlockLocationLaw] U := by
    filter_upwards [ae_mem_Ico_uniformBlockLocationLaw] with u hu
    apply propext
    change ringBlockGridIndex L u = j ↔ (j.val : ℝ) / L ≤ u ∧ u < ((j.val : ℝ) + 1) / L
    rw [← Fin.val_inj, ringBlockGridIndex_val_eq_floor hu, Nat.floor_eq_iff (mul_nonneg hL.le hu.1)]
    rw [div_le_iff₀ hL, lt_div_iff₀ hL, mul_comm u]
  rw [Measure.map_apply (measurable_ringBlockGridIndex L) (measurableSet_singleton j),
    measure_congr hEq, uniformBlockLocationLaw, Measure.restrict_apply hU, inter_eq_left.mpr hSub,
    Real.volume_Ico, uniformOn_univ, Fintype.card_fin, Measure.count_singleton]
  rw [show ((j.val : ℝ) + 1) / L - (j.val : ℝ) / L = (L : ℝ)⁻¹ by rw [← sub_div]; ring,
    ENNReal.ofReal_inv_of_pos hL, ENNReal.ofReal_natCast, one_div]

theorem abs_blockCoordinate_ringBlockGridIndex_sub_le {L : ℕ} [NeZero L] {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) :
    |blockCoordinate (ringBlockGridIndex L u) - u| ≤ (L : ℝ)⁻¹ := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  rw [blockCoordinate, ringBlockGridIndex_val_eq_floor hu]
  have h₀ : (⌊(L : ℝ) * u⌋₊ : ℝ) / L ≤ u :=
    (div_le_iff₀ hL).mpr (by simpa only [mul_comm u] using Nat.floor_le (mul_nonneg hL.le hu.1))
  have h₁ : (L : ℝ) * u < (⌊(L : ℝ) * u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_of_nonpos (sub_nonpos.mpr h₀), neg_sub, ← one_div]
  apply (le_div_iff₀ hL).mpr
  rw [sub_mul, div_mul_cancel₀ _ hL.ne', mul_comm u]
  linarith only [h₁]

def uniformRingBlockCoordinateLaw (L : ℕ) [NeZero L] : ProbabilityMeasure ℝ :=
  let : Nonempty (Fin L) := ⟨0⟩
  observationLaw (uniformOn (univ : Set (Fin L))) (Measurable.of_discrete : Measurable (blockCoordinate (L := L)))

theorem tendsto_uniformRingBlockCoordinateLaw (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun n ↦ uniformRingBlockCoordinateLaw (L n)) atTop
      (𝓝 (⟨uniformBlockLocationLaw, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  let F n := blockCoordinate ∘ ringBlockGridIndex (L n)
  have hF n : Measurable (F n) := Measurable.of_discrete.comp (measurable_ringBlockGridIndex (L n))
  have hInv : Tendsto (fun n ↦ (L n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hL)
  have hAS : ∀ᵐ u ∂uniformBlockLocationLaw, Tendsto (fun n ↦ F n u) atTop (𝓝 (id u)) := by
    filter_upwards [ae_mem_Ico_uniformBlockLocationLaw] with u hu
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(tendsto_order.mp hInv).2 ε hε] with n hn
    exact (abs_blockCoordinate_ringBlockGridIndex_sub_le hu).trans_lt hn
  have hT := tendsto_observationLaw_of_ae_tendsto uniformBlockLocationLaw hF measurable_id hAS
  have hLaw n : observationLaw uniformBlockLocationLaw (hF n) = uniformRingBlockCoordinateLaw (L n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change uniformBlockLocationLaw.map (blockCoordinate ∘ ringBlockGridIndex (L n)) = _
    rw [← Measure.map_map (Measurable.of_discrete : Measurable (blockCoordinate (L := L n)))
      (measurable_ringBlockGridIndex (L n)), map_uniformBlockLocationLaw_ringBlockGridIndex]
    rfl
  have hZ : observationLaw uniformBlockLocationLaw measurable_id =
      (⟨uniformBlockLocationLaw, inferInstance⟩ : ProbabilityMeasure ℝ) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id
  simpa only [hLaw, hZ] using hT

end NHBandPoisson
