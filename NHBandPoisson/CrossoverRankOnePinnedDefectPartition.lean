module

public import NHBandPoisson.CrossoverRankOnePinnedSignedTest

/-! The exact defect indices partition the principal angular
chart into measurable sets subordinate to the defect estimates. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => Fin l → ℝ × ℝ
local notation "P" => C(unitInterval,ℝ)

def crossoverPinnedRankOneDefectIndices (m : ℤ) (ε : ℝ) (z : V) : Finset J :=
  Finset.univ.filter fun i ↦ ε < |crossoverPinnedRankOnePositive m z i| ∨
    ε < |crossoverPinnedRankOneAngle m z i|

theorem measurableSet_crossoverPinnedRankOneDefectIndices_eq (m : ℤ) (ε : ℝ) (D : Finset J) :
    MeasurableSet {z : V | crossoverPinnedRankOneDefectIndices m ε z=D} := by
  let S (i : J) : Set V := {z | ε < |crossoverPinnedRankOnePositive m z i| ∨
    ε < |crossoverPinnedRankOneAngle m z i|}
  have hS (i : J) : MeasurableSet (S i) := by
    change MeasurableSet ({z : V | ε < |crossoverPinnedRankOnePositive m z i|} ∪
      {z : V | ε < |crossoverPinnedRankOneAngle m z i|})
    exact (measurableSet_lt measurable_const (((continuous_apply i).comp
      (continuous_crossoverPinnedRankOnePositive m)).abs.measurable)).union
      (measurableSet_lt measurable_const (((continuous_apply i).comp
        (continuous_crossoverPinnedRankOneAngle m)).abs.measurable))
  have hEq : {z : V | crossoverPinnedRankOneDefectIndices m ε z=D}=
      ⋂ i : J, if i∈D then S i else (S i)ᶜ := by
    ext z
    rw [mem_ofPred_eq,mem_iInter]
    constructor
    · intro h i
      have hi : i∈crossoverPinnedRankOneDefectIndices m ε z ↔ z∈S i := by
        simp only [crossoverPinnedRankOneDefectIndices,Finset.mem_filter,Finset.mem_univ,true_and,S,mem_ofPred_eq]
      rw [h] at hi
      by_cases hD : i∈D
      · exact (if_pos hD).symm ▸ hi.mp hD
      · exact (if_neg hD).symm ▸ (mt hi.mpr hD)
    · intro h
      apply Finset.ext
      intro i
      have hi := h i
      by_cases hD : i∈D
      · rw [if_pos hD] at hi
        exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) hD
      · rw [if_neg hD] at hi
        exact iff_of_false (fun h ↦ hi (Finset.mem_filter.mp h).2) hD
  rw [hEq]
  exact MeasurableSet.iInter fun i ↦ by split_ifs <;> first | exact hS i | exact (hS i).compl

theorem mem_crossoverPinnedRankOneDefectSet_of_indices (m : ℤ) (ε : ℝ) {z : V}
    (hz : z∈crossoverPinnedRankOnePrincipalChart m) :
    z∈crossoverPinnedRankOneDefectSet (2*Real.pi*(m:ℝ)) ε (crossoverPinnedRankOneDefectIndices m ε z) := by
  refine ⟨?_,?_,hz⟩
  · intro i hi
    have h : ¬(ε < |crossoverPinnedRankOnePositive m z i| ∨ ε < |crossoverPinnedRankOneAngle m z i|) :=
      fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact ⟨le_of_not_gt (fun h₁ ↦ h (.inl h₁)),le_of_not_gt (fun h₁ ↦ h (.inr h₁))⟩
  · intro i hi
    exact ((Finset.mem_filter.mp hi).2).imp le_of_lt le_of_lt

theorem crossoverPinnedRankOneDefectIndices_ne_empty {m : ℤ} {ε ρ : ℝ}
    (hρ : 2*ε≤ρ) {z : V} (hz : z∉crossoverPinnedRankOneRegularChart m ρ) :
    crossoverPinnedRankOneDefectIndices m ε z≠∅ := by
  intro h
  apply hz
  intro i
  have hi : ¬(ε < |crossoverPinnedRankOnePositive m z i| ∨ ε < |crossoverPinnedRankOneAngle m z i|) :=
    fun hi ↦ (Finset.notMem_empty i) (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  have hsum := add_le_add (le_of_not_gt (fun hb ↦ hi (.inl hb))) (le_of_not_gt (fun hy ↦ hi (.inr hy)))
  exact hsum.trans (by linarith only [hρ])

theorem crossoverPinnedRankOneIndicator_eq_defectSum (m : ℤ) (ε : ℝ)
    (S : Finset (Finset J)) (U : Set V) (hU : ∀ z ∈ U, crossoverPinnedRankOneDefectIndices m ε z∈S)
    (F : V → ℂ) :
    U.indicator F = fun z ↦ ∑ D ∈ S,
      (U∩{z | crossoverPinnedRankOneDefectIndices m ε z=D}).indicator F z := by
  funext z
  by_cases hz : z∈U
  · rw [indicator_of_mem hz,Finset.sum_eq_single_of_mem (crossoverPinnedRankOneDefectIndices m ε z) (hU z hz)]
    · exact (indicator_of_mem
        (show z∈U∩{u | crossoverPinnedRankOneDefectIndices m ε u=crossoverPinnedRankOneDefectIndices m ε z}
          from ⟨hz,rfl⟩) F).symm
    · intro D hD hne
      exact indicator_of_notMem (fun h ↦ hne h.2.symm) _
  · rw [indicator_of_notMem hz,Finset.sum_eq_zero]
    exact fun D _ ↦ indicator_of_notMem (fun h ↦ hz h.1) _

set_option maxHeartbeats 1500000 in
theorem integrable_norm_integral_crossoverPinnedRankOneDefectTest_le
    (hL : 3≤l+1) (m : ℤ) (k : ℕ) (a : ℂ) {g : P → ℂ} (hg : Measurable g)
    {M ε : ℝ} (hM : 0≤M) (hBd : ∀ p, ‖g p‖≤M)
    (D : Finset J) {U : Set V} (hU : MeasurableSet U)
    (hSub : U ⊆ crossoverPinnedRankOneDefectSet (2*Real.pi*(m:ℝ)) ε D)
    (hTop : (∫⁻ z, crossoverPinnedPhysicalRankOneDefectDensity m ε D k a z)≠⊤) :
    Integrable (U.indicator (crossoverPinnedRankOneSignedTest m k a g)) volume ∧
      ‖∫ z, U.indicator (crossoverPinnedRankOneSignedTest m k a g) z‖ ≤
        M*(∫⁻ z, crossoverPinnedPhysicalRankOneDefectDensity m ε D k a z).toReal := by
  let F := U.indicator (crossoverPinnedRankOneSignedTest m k a g)
  let Y := crossoverPinnedPhysicalRankOneDefectDensity m ε D k a
  have h (z : V) : ENNReal.ofReal ‖F z‖ ≤ ENNReal.ofReal M*Y z := by
    by_cases hz : z∈U
    · unfold F
      rw [indicator_of_mem hz]
      exact ofReal_norm_crossoverPinnedRankOneSignedTest_le_defectDensity m k a g hBd D (hSub hz)
    · simp only [F,indicator_of_notMem hz,norm_zero,ENNReal.ofReal_zero,zero_le]
  have hInt : (∫⁻ z, ENNReal.ofReal ‖F z‖) ≤ ENNReal.ofReal M*(∫⁻ z, Y z) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono h
  have hFin : ENNReal.ofReal M*(∫⁻ z, Y z) < ⊤ :=
    lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTop)
  have hF : Integrable F volume :=
    ⟨((measurable_crossoverPinnedRankOneSignedTest hL m k a hg).indicator hU).aestronglyMeasurable,
      (hasFiniteIntegral_iff_norm _).mpr (hInt.trans_lt hFin)⟩
  refine ⟨hF,(norm_integral_le_integral_norm F).trans ?_⟩
  have hR := ENNReal.toReal_mono hFin.ne hInt
  rw [← ofReal_integral_eq_lintegral_ofReal hF.norm (ae_of_all _ fun _ ↦ norm_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg (fun _ ↦ norm_nonneg _)),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hM] at hR
  exact hR

end NHBandPoisson
