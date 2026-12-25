module

public import NHBandPoisson.ProfileIntensity
public import NHBandPoisson.TheoremOneOne
public import NHBandPoisson.ConditionedEigenlineParticipationJointCLT
public import NHBandPoisson.ConditionedPolynomialFailure

/-! The simultaneous block equidistribution bound transfers to a
sampled bulk eigenline after conditioning on an event of polynomially
bounded below probability. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {W L : ℕ}

def markedBlockFlatnessFailure (ε : ℝ) (W L : ℕ) : Set (EigenpairMark W L) :=
  {e | ∃ b : Fin L, ε < |(L : ℝ) * markedBlockMass e.2 b - 1|}

theorem measurableSet_markedBlockFlatnessFailure (ε : ℝ) :
    MeasurableSet (markedBlockFlatnessFailure ε W L) := by
  unfold markedBlockFlatnessFailure
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro b
  have h : Measurable (fun e : EigenpairMark W L ↦ (L : ℝ) * markedBlockMass e.2 b - 1) :=
    (((continuous_markedBlockMass b).measurable.comp measurable_snd).const_mul (L : ℝ)).sub_const 1
  simpa only [Real.norm_eq_abs] using (measurableSet_lt (measurable_const (a := ε)) h.norm)

theorem rightEigenpairIntensity_bulkFlatnessFailure_le (hW : 0 < W) (hL : 0 < L)
    (δ ε : ℝ) (hε : 0 ≤ ε) :
    rightEigenpairIntensity W L (Prod.fst ⁻¹' bulk δ ∩ markedBlockFlatnessFailure ε W L) ≤
      matrixLaw W L (bad δ relativeBlockError ε) := by
  let E := Prod.fst ⁻¹' bulk δ ∩ markedBlockFlatnessFailure ε W L
  let F := bad δ (relativeBlockError (W := W) (ℓ := L)) ε
  have hE : MeasurableSet E := (measurable_fst (measurableSet_bulk δ)).inter
    (measurableSet_markedBlockFlatnessFailure ε)
  have hT (j : Fin (Fintype.card (Site W L))) :
      (matrixLaw W L).map (indexedRightEigenpair j) E ≤ matrixLaw W L F := by
    rw [Measure.map_apply (measurable_indexedRightEigenpair j) hE]
    apply measure_mono_ae
    filter_upwards [ae_charpoly_separable (ℓ := L) hW] with A hA hBad
    obtain ⟨v, hv, he, hP⟩ := orderedRightLine_spec hA j
    rcases hBad with ⟨hz, b, hb⟩
    change orderedEigenvalues A j ∈ bulk δ at hz
    change ε < |(L : ℝ) * markedBlockMass (orderedRightLine A j) b - 1| at hb
    rw [hP, markedBlockMass_lineProjector] at hb
    have hV : ε < relativeBlockError v := by
      apply lt_of_not_ge
      intro hn
      exact (not_lt_of_ge ((relativeBlockError_le_iff hε).mp hn b)) hb
    exact mem_bad_iff.mpr ⟨orderedEigenvalues A j, hz, v, hv, Or.inl he, hV⟩
  unfold rightEigenpairIntensity rightEigenpairCountingMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  calc
    _ ≤ ((W * L : ℕ) : ℝ≥0∞)⁻¹ * ∑ _j : Fin (Fintype.card (Site W L)), matrixLaw W L F :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hT j) zero_le
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_site, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.mul_pos hW hL).ne')
          (ENNReal.natCast_ne_top _), one_mul]

theorem theorem1_1_relativeBlockError_tail (W L : ℕ → ℕ) (δ D : ℝ)
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop) (hδ : 0 < δ) (hδ' : δ < 1) (hD : 0 < D)
    (hScale : Tendsto (fun n ↦ (W n : ℝ) ^ 2 /
      (((W n * L n : ℕ) : ℝ) * Real.log ((W n * L n : ℕ) : ℝ))) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    HasPolynomialTail W L D (fun _ ↦ bad δ relativeBlockError ε) := by
  obtain ⟨C, hC, hTail⟩ := (theorem1_1 W L δ D hW hL hN hδ hδ' hD).2 hScale ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hTail] with n hn
  refine (measure_mono fun A hA ↦ ?_).trans hn
  obtain ⟨z, hz, v, hv, he, herr⟩ := mem_bad_iff.mp hA
  exact mem_bad_iff.mpr ⟨z, hz, v, hv, he, lt_max_of_lt_right (sub_pos.mpr herr)⟩

set_option maxHeartbeats 1800000 in
theorem tendsto_conditionedRingEigenlineBlockFlatness (W L : ℕ → ℕ)
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hScale : Tendsto (fun n ↦ (W n : ℝ) ^ 2 /
      (((W n * L n : ℕ) : ℝ) * Real.log ((W n * L n : ℕ) : ℝ))) atTop atTop)
    {E : ∀ n, Set (ℂ × (Fin (L n) → ℝ))} (hE : ∀ n, MeasurableSet (E n))
    (hBulk : ∀ n, E n ⊆ Prod.fst ⁻¹' bulk δ)
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hFloor : ∀ᶠ n in atTop, c * ((W n * L n : ℕ) : ℝ) ^ (-A) ≤
      (rightEigenpairIntensity (W n) (L n)).real (spectralAndBlockMasses ⁻¹' E n))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ (cond (rightEigenpairIntensity (W n) (L n)) (spectralAndBlockMasses ⁻¹' E n)).real
      (markedBlockFlatnessFailure ε (W n) (L n))) atTop (𝓝 0) := by
  obtain ⟨C, hC, hTail⟩ := theorem1_1_relativeBlockError_tail W L δ (A + 1) hW hL hN hδ hδ'
    (by linarith) hScale ε hε
  let N (n : ℕ) := ((W n * L n : ℕ) : ℝ)
  have hAtTop : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hPos n : 0 < N n := by
    dsimp [N]
    exact_mod_cast Nat.mul_pos (hW n) (by have := hL n; omega : 0 < L n)
  apply tendsto_cond_real_zero_of_polynomial_bounds (fun n ↦ rightEigenpairIntensity (W n) (L n)) N hAtTop hPos
    (fun n ↦ measurable_spectralAndBlockMasses (hE n)) hC.le hc _ hFloor
  filter_upwards [hTail] with n hn
  let S := spectralAndBlockMasses (W := W n) (L := L n) ⁻¹' E n
  let B := markedBlockFlatnessFailure ε (W n) (L n)
  have hSub : S ∩ B ⊆ Prod.fst ⁻¹' bulk δ ∩ B := fun e he ↦ ⟨hBulk n he.1, he.2⟩
  have hT := (measure_mono hSub).trans ((rightEigenpairIntensity_bulkFlatnessFailure_le
    (hW n) (by have := hL n; omega) δ ε hε.le).trans hn)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hT).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end NHBandPoisson
